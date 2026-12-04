/-
The rels file image.

The main file is pages of 4096, 8192, 16384, or 32768 bytes. Page 0 starts
with `RELS\0DB\x01`, format version 1, and the little-endian marker
`0x01020304`. Every page ends with a CRC32C of its page id and its bytes,
then the page id. The log starts with `RELSWAL\x01`. A frame starts with
`RLFR`. A commit frame is the atomic point: recovery installs page frames
up to the last commit and drops the tail. A salt mismatch with no commit
drops the log and keeps the main file. `commitSnapshot` stores relvar
bytes in those pages and commits them.
-/

import Std.Tactic.BVDecide
import Init.Data.Nat.Bitwise.Lemmas

namespace Web.Persist.Format

inductive FormatError where
  | type (message : String)
  | corruption (message : String)
  | wrongEndian
  | unsupportedVersion (found : UInt32)
  deriving BEq, Repr

def pageFlag : UInt32 := 1

def commitFlag : UInt32 := 2

def checkpointFlag : UInt32 := 4

def allowedPage (n : Nat) : Bool :=
  n == 4096 || n == 8192 || n == 16384 || n == 32768

private def crcByte (i : UInt32) : UInt32 :=
  let rec go : Nat → UInt32 → UInt32
    | 0, crc => crc
    | bit + 1, crc =>
      let crc :=
        if crc &&& 1 == 1 then (crc >>> 1) ^^^ 0x82F63B78 else crc >>> 1
      go bit crc
  go 8 i

private def crcTable : Array UInt32 :=
  Array.ofFn (n := 256) fun i => crcByte i.val.toUInt32

private def crcFeed (crc : UInt32) (bytes : ByteArray) : UInt32 :=
  bytes.foldl (fun crc byte =>
    let index := ((crc ^^^ byte.toUInt32) &&& 0xFF).toNat
    crcTable[index]! ^^^ (crc >>> 8)) crc

/-- CRC32C, Castagnoli, initialized to `0xFFFFFFFF` and finalized by complement. -/
def crc32c (bytes : ByteArray) : UInt32 :=
  ~~~ (crcFeed 0xFFFFFFFF bytes)

private def u32le (value : UInt32) : ByteArray :=
  [ (value &&& 0xFF).toUInt8
  , ((value >>> 8) &&& 0xFF).toUInt8
  , ((value >>> 16) &&& 0xFF).toUInt8
  , ((value >>> 24) &&& 0xFF).toUInt8 ].toByteArray

private def u64le (value : UInt64) : ByteArray :=
  u32le value.toUInt32 ++ u32le (value >>> 32).toUInt32

private def zeros (n : Nat) : ByteArray :=
  (List.replicate n 0).toByteArray

private def readU32? (bytes : ByteArray) (offset : Nat) : Option UInt32 :=
  if offset + 4 ≤ bytes.size then
    let b0 := (bytes.get! offset).toUInt32
    let b1 := (bytes.get! (offset + 1)).toUInt32
    let b2 := (bytes.get! (offset + 2)).toUInt32
    let b3 := (bytes.get! (offset + 3)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else
    none

private def readU64? (bytes : ByteArray) (offset : Nat) : Option UInt64 :=
  match readU32? bytes offset, readU32? bytes (offset + 4) with
  | some lo, some hi => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32))
  | _, _ => none

private def writeU32 (bytes : ByteArray) (offset : Nat) (value : UInt32) : ByteArray :=
  let bytes := bytes.set! offset (value &&& 0xFF).toUInt8
  let bytes := bytes.set! (offset + 1) ((value >>> 8) &&& 0xFF).toUInt8
  let bytes := bytes.set! (offset + 2) ((value >>> 16) &&& 0xFF).toUInt8
  bytes.set! (offset + 3) ((value >>> 24) &&& 0xFF).toUInt8

private def writeU64 (bytes : ByteArray) (offset : Nat) (value : UInt64) : ByteArray :=
  writeU32 (writeU32 bytes offset value.toUInt32) (offset + 4) (value >>> 32).toUInt32

private def writeList (bytes : ByteArray) (offset : Nat) (src : List UInt8) : ByteArray :=
  (src.foldl (fun acc byte => (acc.1.set! acc.2 byte, acc.2 + 1)) (bytes, offset)).1

private def writeAll (dest : ByteArray) (pos : Nat) (src : ByteArray) : ByteArray :=
  (List.range src.size).foldl (fun dest i => dest.set! (pos + i) (src.get! i)) dest

private def startsWith (bytes : ByteArray) (magic : List UInt8) : Bool :=
  magic.length ≤ bytes.size &&
    (magic.foldl (fun acc byte =>
      (acc.1 && bytes.get! acc.2 == byte, acc.2 + 1)) (true, 0)).1

/-- CRC of a page image. The stored CRC field is treated as zero. -/
def pageCrc (pageId : UInt32) (page : ByteArray) : UInt32 :=
  ~~~ (crcFeed
        (crcFeed
          (crcFeed (crcFeed 0xFFFFFFFF (u32le pageId)) (page.extract 0 (page.size - 8)))
          (u32le 0))
        (page.extract (page.size - 8 + 4) page.size))

def sealPage (pageId : UInt32) (page : ByteArray) : Except FormatError ByteArray :=
  if !allowedPage page.size then
    .error (.corruption "page image has an illegal size")
  else
    let cleared := writeU32 page (page.size - 8) 0
    let marked := writeU32 cleared (page.size - 8 + 4) pageId
    .ok (writeU32 marked (page.size - 8) (pageCrc pageId marked))

def verify (pageId : UInt32) (page : ByteArray) : Except FormatError Unit :=
  if !allowedPage page.size then
    .error (.corruption "page image has an illegal size")
  else
    match readU32? page (page.size - 8 + 4) with
    | none => .error (.corruption "page id is truncated")
    | some storedId =>
      if storedId != pageId then
        .error (.corruption "page id does not match its offset")
      else
        match readU32? page (page.size - 8) with
        | none => .error (.corruption "page checksum is truncated")
        | some stored =>
          if stored != pageCrc pageId page then
            .error (.corruption "page checksum does not match")
          else
            .ok ()

/-- B+tree roots stored in page 0. Zero means the tree does not exist yet. -/
structure CatalogRoots where
  relations : UInt32
  attributes : UInt32
  scalarTypes : UInt32
  typeConstraints : UInt32
  keys : UInt32
  keyAttrs : UInt32
  indexes : UInt32
  indexAttrs : UInt32
  constraints : UInt32
  views : UInt32
  variants : UInt32
  variantFields : UInt32
  typeParams : UInt32
  typeArgs : UInt32
  deriving BEq, Repr

def CatalogRoots.zero : CatalogRoots where
  relations := 0
  attributes := 0
  scalarTypes := 0
  typeConstraints := 0
  keys := 0
  keyAttrs := 0
  indexes := 0
  indexAttrs := 0
  constraints := 0
  views := 0
  variants := 0
  variantFields := 0
  typeParams := 0
  typeArgs := 0

private def rootWords (roots : CatalogRoots) : Array UInt32 :=
  #[ roots.relations, roots.attributes, roots.scalarTypes, roots.typeConstraints
   , roots.keys, roots.keyAttrs, roots.indexes, roots.indexAttrs
   , roots.constraints, roots.views, roots.variants, roots.variantFields
   , roots.typeParams, roots.typeArgs ]

/-- Page 0. The bytes after `nextTxnId` are zero until the trailer. -/
structure Page0 where
  pageSize : UInt32
  pageCount : UInt32
  freelistHead : UInt32
  cleanlyClosed : Bool
  checkpointCoversWal : Bool
  schemaVersion : UInt64
  userVersion : UInt64
  nextRelId : UInt32
  nextTypeId : UInt32
  nextIndexId : UInt32
  nextConstraintId : UInt32
  roots : CatalogRoots
  walSalt : UInt64
  nextTxnId : UInt64
  deriving BEq, Repr

def Page0.fresh (pageSize : Nat) : Except FormatError Page0 :=
  if !allowedPage pageSize then
    .error (.type "page size must be 4096, 8192, 16384, or 32768")
  else
    .ok {
      pageSize := pageSize.toUInt32
      pageCount := 1
      freelistHead := 0
      cleanlyClosed := false
      checkpointCoversWal := false
      schemaVersion := 0
      userVersion := 0
      nextRelId := 1
      nextTypeId := 1
      nextIndexId := 1
      nextConstraintId := 1
      roots := CatalogRoots.zero
      walSalt := 0
      nextTxnId := 1
    }

private def flagBits (header : Page0) : UInt32 :=
  let closed : UInt32 := if header.cleanlyClosed then 1 else 0
  let checkpoint : UInt32 := if header.checkpointCoversWal then 2 else 0
  closed ||| checkpoint

private def encodeBody (header : Page0) : ByteArray :=
  let magic : List UInt8 := [0x52, 0x45, 0x4C, 0x53, 0x00, 0x44, 0x42, 0x01]
  let page := writeList (zeros header.pageSize.toNat) 0 magic
  let page := writeU32 page 8 1
  let page := writeU32 page 12 header.pageSize
  let page := writeU32 page 16 header.pageCount
  let page := writeU32 page 20 header.freelistHead
  let page := writeU32 page 24 0x01020304
  let page := writeU32 page 28 (flagBits header)
  let page := writeU64 page 32 header.schemaVersion
  let page := writeU64 page 40 header.userVersion
  let page := writeU32 page 48 header.nextRelId
  let page := writeU32 page 52 header.nextTypeId
  let page := writeU32 page 56 header.nextIndexId
  let page := writeU32 page 60 header.nextConstraintId
  let page := (List.range 14).foldl (fun page index =>
    writeU32 page (64 + index * 4) (rootWords header.roots)[index]!) page
  let page := writeU64 page 168 header.walSalt
  writeU64 page 176 header.nextTxnId

def Page0.encode (header : Page0) : Except FormatError ByteArray := do
  if !allowedPage header.pageSize.toNat then
    .error (.type "page size must be 4096, 8192, 16384, or 32768")
  else if header.pageCount == 0 then
    .error (.corruption "page_count is zero")
  else
    sealPage 0 (encodeBody header)

private def readRootsGo (page : ByteArray) :
    Nat → Nat → Array UInt32 → Except FormatError (Array UInt32)
  | 0, _, acc => pure acc
  | fuel + 1, index, acc =>
    match readU32? page (64 + index * 4) with
    | none => .error (.corruption "header is truncated")
    | some word => readRootsGo page fuel (index + 1) (acc.push word)

private def readRoots (page : ByteArray) : Except FormatError (Array UInt32) :=
  readRootsGo page 14 0 #[]

private def wordsZero (page : ByteArray) (offset : Nat) : Nat → Except FormatError Unit
  | 0 => pure ()
  | fuel + 1 =>
    match readU32? page offset with
    | none => .error (.corruption "header is truncated")
    | some word =>
      if word != 0 then
        .error (.corruption "reserved header field is not zero")
      else
        wordsZero page (offset + 4) fuel

def Page0.decode (page : ByteArray) : Except FormatError Page0 := do
  let () ← verify 0 page
  let some marker := readU32? page 24 | .error (.corruption "endian marker is truncated")
  if marker == 0x04030201 then
    .error .wrongEndian
  else if marker != 0x01020304 then
    .error (.corruption "endian marker is not recognized")
  else if !startsWith page [0x52, 0x45, 0x4C, 0x53, 0x00, 0x44, 0x42, 0x01] then
    .error (.corruption "magic is not RELS")
  else
    let some version := readU32? page 8 | .error (.corruption "header is truncated")
    if version != 1 then
      .error (.unsupportedVersion version)
    else
      let some pageSize := readU32? page 12 | .error (.corruption "header is truncated")
      if pageSize.toNat != page.size || !allowedPage pageSize.toNat then
        .error (.corruption "page size does not match the image")
      else
        let some pageCount := readU32? page 16 | .error (.corruption "header is truncated")
        if pageCount == 0 then
          .error (.corruption "page_count is zero")
        else
          let some bits := readU32? page 28 | .error (.corruption "header is truncated")
          if bits &&& ~~~(1 ||| 2) != 0 then
            .error (.corruption "unknown page 0 flag")
          else
            let roots ← readRoots page
            let () ← wordsZero page 120 12
            let some freelist := readU32? page 20 | .error (.corruption "header is truncated")
            let some schema := readU64? page 32 | .error (.corruption "header is truncated")
            let some user := readU64? page 40 | .error (.corruption "header is truncated")
            let some nextRel := readU32? page 48 | .error (.corruption "header is truncated")
            let some nextType := readU32? page 52 | .error (.corruption "header is truncated")
            let some nextIndex := readU32? page 56 | .error (.corruption "header is truncated")
            let some nextConstraint := readU32? page 60 | .error (.corruption "header is truncated")
            let some salt := readU64? page 168 | .error (.corruption "header is truncated")
            let some nextTxn := readU64? page 176 | .error (.corruption "header is truncated")
            pure {
              pageSize
              pageCount
              freelistHead := freelist
              cleanlyClosed := bits &&& 1 != 0
              checkpointCoversWal := bits &&& 2 != 0
              schemaVersion := schema
              userVersion := user
              nextRelId := nextRel
              nextTypeId := nextType
              nextIndexId := nextIndex
              nextConstraintId := nextConstraint
              roots := {
                relations := roots[0]!
                attributes := roots[1]!
                scalarTypes := roots[2]!
                typeConstraints := roots[3]!
                keys := roots[4]!
                keyAttrs := roots[5]!
                indexes := roots[6]!
                indexAttrs := roots[7]!
                constraints := roots[8]!
                views := roots[9]!
                variants := roots[10]!
                variantFields := roots[11]!
                typeParams := roots[12]!
                typeArgs := roots[13]!
              }
              walSalt := salt
              nextTxnId := nextTxn
            }

/-- The main file and its write-ahead log. -/
structure Image where
  main : ByteArray
  wal : ByteArray
  deriving BEq

def fresh (pageSize : Nat) : Except FormatError Image := do
  let header ← Page0.fresh pageSize
  let page ← header.encode
  pure { main := page, wal := ByteArray.empty }

structure WalHeader where
  pageSize : UInt32
  salt : UInt64
  headerCrc : UInt32
  deriving BEq, Repr

structure Frame where
  offset : Nat
  pageId : UInt32
  txnId : UInt64
  flags : UInt32
  pageCount : UInt32
  image : ByteArray
  chain : UInt32
  deriving BEq

structure Scan where
  header : WalHeader
  frames : List Frame
  deriving BEq

def encodeWalHeader (pageSize : UInt32) (salt : UInt64) : ByteArray :=
  let magic : List UInt8 := [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01]
  let bytes := writeList (zeros 64) 0 magic
  let bytes := writeU32 bytes 8 1
  let bytes := writeU32 bytes 12 pageSize
  let bytes := writeU64 bytes 16 salt
  writeU32 bytes 24 (crc32c bytes)

private def storedHeaderCrc (header : ByteArray) : UInt32 :=
  (readU32? header 24).getD 0

structure FrameSpec where
  pageId : UInt32
  txnId : UInt64
  flags : UInt32
  pageCount : UInt32

private def frameCrc (prev : UInt32) (header image : ByteArray) : UInt32 :=
  let crc := crcFeed 0xFFFFFFFF (u32le prev)
  let crc := crcFeed crc header
  ~~~ (crcFeed crc image)

def encodeFrame (prev : UInt32) (spec : FrameSpec) (image : ByteArray) :
    Except FormatError (ByteArray × UInt32) := do
  if spec.flags == pageFlag && !allowedPage image.size then
    .error (.corruption "page image has an illegal size")
  else if spec.flags != pageFlag && image.size != 0 then
    .error (.corruption "a commit frame has no page")
  else if spec.flags != pageFlag && spec.flags != commitFlag && spec.flags != checkpointFlag then
    .error (.corruption "unknown frame flag")
  else
    let magic : List UInt8 := [0x52, 0x4C, 0x46, 0x52]
    let header := writeList (zeros 32) 0 magic
    let header := writeU32 header 8 spec.pageId
    let header := writeU64 header 12 spec.txnId
    let header := writeU32 header 20 spec.flags
    let header := writeU32 header 24 spec.pageCount
    let chain := frameCrc prev header image
    pure (writeU32 header 4 chain ++ image, chain)

private def oneFlag (flags : UInt32) : Bool :=
  flags == pageFlag || flags == commitFlag || flags == checkpointFlag

private def scanFrames (fuel : Nat) (pageSize : Nat) (bytes : ByteArray)
    (offset : Nat) (prev : UInt32) (acc : List Frame) : List Frame :=
  match fuel with
  | 0 => acc.reverse
  | fuel + 1 =>
    if offset + 32 > bytes.size then
      acc.reverse
    else
      let raw := bytes.extract offset (offset + 32)
      let reserved := (readU32? raw 28).getD 1
      let flags := (readU32? raw 20).getD 0
      let imageLen := if flags &&& pageFlag != 0 then pageSize else 0
      let imageEnd := offset + 32 + imageLen
      if imageEnd > bytes.size || !oneFlag flags || reserved != 0 then
        acc.reverse
      else
        let image := bytes.extract (offset + 32) imageEnd
        let zeroed := writeU32 raw 4 0
        let chain := frameCrc prev zeroed image
        let stored := (readU32? raw 4).getD 0
        if chain != stored then
          acc.reverse
        else
          let frame : Frame := {
            offset
            pageId := (readU32? raw 8).getD 0
            txnId := (readU64? raw 12).getD 0
            flags
            pageCount := (readU32? raw 24).getD 0
            image
            chain := stored
          }
          scanFrames fuel pageSize bytes imageEnd stored (frame :: acc)

def scan (bytes : ByteArray) : Except FormatError Scan := do
  if bytes.size < 64 then
    .error (.corruption "WAL header is truncated")
  else if !startsWith bytes [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01] then
    .error (.corruption "WAL magic is not RELSWAL")
  else
    let some version := readU32? bytes 8 | .error (.corruption "WAL header is truncated")
    if version != 1 then
      .error (.unsupportedVersion version)
    else
      let some pageSize := readU32? bytes 12 | .error (.corruption "WAL header is truncated")
      if !allowedPage pageSize.toNat then
        .error (.corruption "WAL page size is not supported")
      else
        let some salt := readU64? bytes 16 | .error (.corruption "WAL header is truncated")
        let some stored := readU32? bytes 24 | .error (.corruption "WAL header is truncated")
        let zeroed := writeU32 (bytes.extract 0 64) 24 0
        if stored != crc32c zeroed then
          .error (.corruption "WAL header checksum does not match")
        else if !(List.range 36).all fun i => bytes.get! (28 + i) == 0 then
          .error (.corruption "WAL header reserved bytes are not zero")
        else
          pure {
            header := { pageSize, salt, headerCrc := stored }
            frames := scanFrames bytes.size pageSize.toNat bytes 64 stored []
          }

def chainCrc (scanned : Scan) : UInt32 :=
  scanned.frames.foldl (fun _ frame => frame.chain) scanned.header.headerCrc

/-- A sealed data page. Byte 0 carries `mark`. Page 0 is the header, not a payload. -/
def dataPage (pageSize : Nat) (pageId : UInt32) (mark : UInt8) : Except FormatError ByteArray := do
  if pageId == 0 then
    .error (.type "page 0 is the header")
  else if !allowedPage pageSize then
    .error (.type "page size must be 4096, 8192, 16384, or 32768")
  else
    sealPage pageId ((zeros pageSize).set! 0 mark)

private def overlay (main page : ByteArray) (pageId : Nat) (pageSize : Nat) : ByteArray :=
  let pos := pageId * pageSize
  let need := pos + pageSize
  let base :=
    if main.size ≥ need then main
    else main ++ zeros (need - main.size)
  writeAll base pos page

private def page0Of (main : ByteArray) : Except FormatError Page0 := do
  let some size := readU32? main 12 | .error (.corruption "page 0 is truncated")
  if !allowedPage size.toNat || main.size < size.toNat then
    .error (.corruption "page 0 is truncated")
  else
    Page0.decode (main.extract 0 size.toNat)

private def checkGo (pages : Array ByteArray) (pageSize : Nat) : Nat → Nat → Except FormatError Unit
  | 0, _ => pure ()
  | fuel + 1, index =>
    if index ≥ pages.size then
      pure ()
    else
      match pages[index]? with
      | none => .error (.corruption "page is missing")
      | some page =>
        if page.size != pageSize then
          .error (.corruption "page size does not match the image")
        else do
          let () ← verify index.toUInt32 page
          checkGo pages pageSize fuel (index + 1)

private def checkPages (pages : Array ByteArray) (pageSize : Nat) : Except FormatError Unit :=
  checkGo pages pageSize pages.size 1

private def openWal (wal : ByteArray) (pageSize : UInt32) (salt : UInt64) :
    Except FormatError (ByteArray × UInt32) := do
  if wal.size == 0 then
    let encoded := encodeWalHeader pageSize salt
    pure (encoded, storedHeaderCrc encoded)
  else
    let scanned ← scan wal
    if scanned.header.salt != salt || scanned.header.pageSize != pageSize then
      .error (.corruption "WAL salt does not match page 0")
    else
      pure (wal, chainCrc scanned)

private def appendGo (pages : Array ByteArray) (page0 : ByteArray) (txnId : UInt64) :
    Nat → Nat → ByteArray → UInt32 → Except FormatError (ByteArray × UInt32)
  | 0, _, wal, prev => pure (wal, prev)
  | fuel + 1, index, wal, prev =>
    if index ≥ pages.size then
      pure (wal, prev)
    else
      match (if index == 0 then some page0 else pages[index]?) with
      | none => .error (.corruption "page is missing")
      | some page => do
        let (frame, chain) ← encodeFrame prev
          { pageId := index.toUInt32, txnId, flags := pageFlag,
            pageCount := pages.size.toUInt32 } page
        appendGo pages page0 txnId fuel (index + 1) (wal ++ frame) chain

private def appendPages (wal : ByteArray) (prev : UInt32) (page0 : ByteArray)
    (pages : Array ByteArray) (txnId : UInt64) : Except FormatError (ByteArray × UInt32) :=
  appendGo pages page0 txnId pages.size 0 wal prev

/-- Append page frames and one commit frame. Page 0 is stamped with the log salt. -/
def commit (image : Image) (pages : Array ByteArray) (txnId : UInt64) : Except FormatError Image := do
  if pages.size == 0 then
    .error (.corruption "commit page_count is zero")
  else if txnId + 1 == 0 then
    .error (.type "txn id overflow")
  else
    let header ← page0Of image.main
    let pageSize := header.pageSize.toNat
    if image.main.size % pageSize != 0 then
      .error (.corruption "file length does not match page_count")
    else
      let () ← checkPages pages pageSize
      let salt := if header.walSalt == 0 then 1 else header.walSalt
      let stamped : Page0 := {
        header with
        walSalt := salt
        checkpointCoversWal := false
        pageCount := pages.size.toUInt32
        nextTxnId := txnId + 1
      }
      let page0 ← stamped.encode
      let (wal, prev) ← openWal image.wal header.pageSize salt
      let (wal, prev) ← appendPages wal prev page0 pages txnId
      let (commitFrame, _) ← encodeFrame prev
        { pageId := 0, txnId, flags := commitFlag, pageCount := pages.size.toUInt32 }
        ByteArray.empty
      pure { main := overlay image.main page0 0 pageSize, wal := wal ++ commitFrame }

/-- Append one page frame and do not commit it. -/
def logPage (image : Image) (pageId : UInt32) (page : ByteArray) (txnId : UInt64) :
    Except FormatError Image := do
  let scanned ← scan image.wal
  let (frame, _) ← encodeFrame (chainCrc scanned)
    { pageId, txnId, flags := pageFlag, pageCount := 0 } page
  pure { image with wal := image.wal ++ frame }

/-- Frames through the last commit. A log with no commit yields `[]`. -/
def committedPrefix : List Frame → List Frame → List Frame → List Frame
  | [], _, kept => kept
  | frame :: rest, acc, kept =>
    let acc := acc ++ [frame]
    if frame.flags == commitFlag then
      committedPrefix rest acc acc
    else
      committedPrefix rest acc kept

private def latestPages (frames : List Frame) : List (UInt32 × ByteArray) :=
  frames.foldl (fun acc frame =>
    if frame.flags == pageFlag then
      (frame.pageId, frame.image) :: acc.filter fun item => item.1 != frame.pageId
    else
      acc) []

private def applyPages (main : ByteArray) (pageSize count : Nat)
    (pages : List (UInt32 × ByteArray)) : Except FormatError ByteArray := do
  let need := count * pageSize
  let base := if main.size ≥ need then main.extract 0 need else main ++ zeros (need - main.size)
  pages.foldlM (fun main (id, image) => do
    let idNat := id.toNat
    if idNat == 0 || idNat ≥ count then
      pure main
    else do
      let () ← verify id image
      pure (writeAll main (idNat * pageSize) image)) base

private def laterTxn (current commit : UInt64) : UInt64 :=
  if current < commit + 1 then commit + 1 else current

/-- Install the committed prefix. A frame after the last commit is absent. -/
def recover (image : Image) : Except FormatError Image := do
  if image.wal.size == 0 then
    let _ ← page0Of image.main
    pure image
  else if image.wal.size < 64 then
    .error (.corruption "WAL header is truncated")
  else
    let header ← page0Of image.main
    let scanned ← scan image.wal
    let kept := committedPrefix scanned.frames [] []
    let saltOk := header.walSalt != 0 && header.walSalt == scanned.header.salt
    match kept.getLast? with
    | none =>
      pure { image with wal := ByteArray.empty }
    | some commit =>
      if !saltOk then
        .error (.corruption "WAL salt does not match page 0")
      else if commit.pageCount == 0 then
        .error (.corruption "commit page_count is zero")
      else
        let pages := latestPages kept
        match List.lookup 0 pages with
        | none => .error (.corruption "commit has no page 0")
        | some raw => do
          let stamped ← Page0.decode raw
          let page0 ← Page0.encode
            { stamped with
              pageCount := commit.pageCount
              nextTxnId := laterTxn stamped.nextTxnId commit.txnId }
          let main ← applyPages image.main header.pageSize.toNat commit.pageCount.toNat pages
          pure { main := writeAll main 0 page0, wal := ByteArray.empty }

/-- A fresh database. Page 0 is sealed and the log is empty. -/
def blank : Image :=
  (fresh 4096).toOption.getD { main := ByteArray.empty, wal := ByteArray.empty }

private def appendU32 (bytes : ByteArray) (value : UInt32) : ByteArray :=
  bytes ++ u32le value

/-- Length-prefixed relvar records: `u32 nameLen | name | u32 dataLen | data`. -/
def snapshotBlob (records : List (String × List UInt8)) : ByteArray :=
  records.foldl (fun acc (name, payload) =>
    let nameBytes := name.toByteArray
    let data := payload.toByteArray
    let acc := appendU32 acc nameBytes.size.toUInt32
    let acc := acc ++ nameBytes
    let acc := appendU32 acc data.size.toUInt32
    acc ++ data) ByteArray.empty

private def fillPage (pageSize : Nat) (pageId : UInt32) (chunk : ByteArray) :
    Except FormatError ByteArray := do
  if pageSize < 12 + chunk.size then
    .error (.corruption "snapshot page is too small")
  else
    let page := writeU32 (zeros pageSize) 0 chunk.size.toUInt32
    sealPage pageId (writeAll page 4 chunk)

private def snapshotGo (pageSize cap : Nat) (blob : ByteArray) :
    Nat → Nat → Nat → Array ByteArray → Except FormatError (Array ByteArray)
  | 0, _, _, acc => pure acc
  | fuel + 1, offset, pageId, acc =>
    if offset ≥ blob.size then
      pure acc
    else
      let len := min cap (blob.size - offset)
      let chunk := blob.extract offset (offset + len)
      match fillPage pageSize pageId.toUInt32 chunk with
      | .error e => .error e
      | .ok page => snapshotGo pageSize cap blob fuel (offset + len) (pageId + 1) (acc.push page)

private def snapshotPages (blob : ByteArray) (pageSize : Nat) : Except FormatError (Array ByteArray) :=
  snapshotGo pageSize (pageSize - 12) blob (blob.size + 1) 0 1 #[]

private def chunkGo (main : ByteArray) (pageSize count : Nat) :
    Nat → Nat → ByteArray → Except FormatError ByteArray
  | 0, _, acc => pure acc
  | fuel + 1, id, acc =>
    if id ≥ count then
      pure acc
    else
      let page := main.extract (id * pageSize) ((id + 1) * pageSize)
      match verify id.toUInt32 page with
      | .error e => .error e
      | .ok () =>
        match readU32? page 0 with
        | none => .error (.corruption "snapshot page is truncated")
        | some len =>
          let chunk := page.extract 4 (4 + len.toNat)
          if chunk.size != len.toNat then
            .error (.corruption "snapshot page is truncated")
          else
            chunkGo main pageSize count fuel (id + 1) (acc ++ chunk)

private def readChunks (main : ByteArray) (pageSize count : Nat) : Except FormatError ByteArray :=
  chunkGo main pageSize count count 1 ByteArray.empty

private def parseGo (blob : ByteArray) :
    Nat → Nat → List (String × List UInt8) → Except FormatError (List (String × List UInt8))
  | 0, offset, acc =>
    if offset == blob.size then pure acc.reverse
    else .error (.corruption "snapshot is truncated")
  | fuel + 1, offset, acc =>
    if offset == blob.size then
      pure acc.reverse
    else
      match readU32? blob offset with
      | none => .error (.corruption "snapshot is truncated")
      | some nameLen =>
        let nameAt := offset + 4
        let nameEnd := nameAt + nameLen.toNat
        let nameBytes := blob.extract nameAt nameEnd
        if nameBytes.size != nameLen.toNat then
          .error (.corruption "snapshot is truncated")
        else
          match readU32? blob nameEnd with
          | none => .error (.corruption "snapshot is truncated")
          | some dataLen =>
            let dataAt := nameEnd + 4
            let dataEnd := dataAt + dataLen.toNat
            let data := blob.extract dataAt dataEnd
            if data.size != dataLen.toNat then
              .error (.corruption "snapshot is truncated")
            else
              match String.fromUTF8? nameBytes with
              | none => .error (.corruption "snapshot name is not UTF-8")
              | some name => parseGo blob fuel dataEnd ((name, data.toList) :: acc)

private def parseSnapshot (blob : ByteArray) : Except FormatError (List (String × List UInt8)) :=
  parseGo blob (blob.size + 1) 0 []

/-- Commit `records` into `image`. Page frames hold the bytes. The commit frame is the atomic point. -/
def commitSnapshot (image : Image) (records : List (String × List UInt8)) : Except FormatError Image := do
  let header ← page0Of image.main
  let pageSize := header.pageSize.toNat
  if pageSize ≤ 12 then
    .error (.corruption "page size does not match the image")
  else
    let pages ← snapshotPages (snapshotBlob records) pageSize
    commit image (pages.foldl (fun acc page => acc.push page) #[ByteArray.empty]) header.nextTxnId

/-- Relvar bytes installed by the last commit. -/
def readSnapshot (image : Image) : Except FormatError (List (String × List UInt8)) := do
  let image ← recover image
  let header ← page0Of image.main
  let count := header.pageCount.toNat
  if count ≤ 1 then
    pure []
  else
    let blob ← readChunks image.main header.pageSize.toNat count
    parseSnapshot blob

private def markOf (image : Image) (pageId : Nat) : Except FormatError UInt8 := do
  let header ← page0Of image.main
  let pageSize := header.pageSize.toNat
  let pos := pageId * pageSize
  let page := image.main.extract pos (pos + pageSize)
  let () ← verify pageId.toUInt32 page
  pure (page.get! 0)

/-!
The bytes below are the rels layout: page magic, the Castagnoli check value,
a WAL header, and recovery that keeps only the committed prefix.
-/

#guard crc32c "123456789".toUTF8 == (0xE3069283 : UInt32)

#guard
  match fresh 4096 with
  | .ok image =>
    startsWith image.main [0x52, 0x45, 0x4C, 0x53, 0x00, 0x44, 0x42, 0x01] &&
      image.wal.size == 0 &&
      match Page0.decode image.main with
      | .ok header => header.pageCount == 1 && header.walSalt == 0 && header.nextTxnId == 1
      | _ => false
  | _ => false

#guard
  match Page0.fresh 4096 with
  | .ok header =>
    match Page0.encode { header with
        pageCount := 3, freelistHead := 2, checkpointCoversWal := true,
        schemaVersion := 4, userVersion := 9, nextRelId := 8,
        roots := { CatalogRoots.zero with relations := 1 },
        walSalt := 0x1111222233334444, nextTxnId := 12 } with
    | .ok page =>
      match Page0.decode page with
      | .ok back =>
        back.pageCount == 3 && back.freelistHead == 2 && back.checkpointCoversWal &&
          back.schemaVersion == 4 && back.userVersion == 9 && back.nextRelId == 8 &&
          back.roots.relations == 1 && back.walSalt == 0x1111222233334444 &&
          back.nextTxnId == 12
      | _ => false
    | _ => false
  | _ => false

#guard
  match commitSnapshot blank [("notes", [98, 117, 121])] with
  | .ok image =>
    image.wal.get! 0 == 0x52 && image.wal.get! 1 == 0x45 && image.wal.get! 2 == 0x4C &&
        image.wal.get! 3 == 0x53 && image.wal.get! 4 == 0x57 && image.wal.get! 5 == 0x41 &&
        image.wal.get! 6 == 0x4C && image.wal.get! 7 == 0x01 &&
      match readSnapshot image with
      | .ok records => records == [("notes", [98, 117, 121])]
      | _ => false
  | _ => false

#guard
  match fresh 4096 with
  | .ok image =>
    match dataPage 4096 1 0x11 with
    | .ok page =>
      match commit image #[page, page] 1 with
      | .ok logged =>
        startsWith logged.wal [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01] &&
          (logged.wal.extract 64 68 == [0x52, 0x4C, 0x46, 0x52].toByteArray) &&
          match recover logged with
          | .ok restored =>
            restored.wal.size == 0 &&
              match page0Of restored.main with
              | .ok header =>
                header.pageCount == 2 && header.walSalt == 1 &&
                  match markOf restored 1 with
                  | .ok mark => mark == 0x11
                  | _ => false
              | _ => false
          | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard
  match fresh 4096 with
  | .ok image =>
    match dataPage 4096 1 0x11 with
    | .ok page =>
      match commit image #[page, page] 1 with
      | .ok logged =>
        match dataPage 4096 2 0x22 with
        | .ok extra =>
          match logPage logged 2 extra 2 with
          | .ok dirty =>
            match recover dirty with
            | .ok restored =>
              match page0Of restored.main with
              | .ok header => header.pageCount == 2 && restored.main.size == 8192
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

private theorem get!_data (b : ByteArray) (i : Nat) : b.get! i = b.data[i]! := by
  cases b
  rfl

private theorem getElem!_data (b : ByteArray) (i : Nat) : b[i]! = b.data[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h, getElem!_pos b.data i h]
    rfl
  · rw [getElem!_neg b i h, getElem!_neg b.data i h]

private theorem get!_eq (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  rw [get!_data, getElem!_data]

private theorem get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v := by
  rw [get!_eq]
  exact ByteArray.getElem!_set!_self b i v h

private theorem get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hij : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  rw [get!_eq, get!_eq]
  exact ByteArray.getElem!_set!_ne b i j v hij

private theorem size_writeU32 (b : ByteArray) (offset : Nat) (value : UInt32) :
    (writeU32 b offset value).size = b.size := by
  unfold writeU32
  simp [ByteArray.size_set!]

private theorem u32_of_bytes (value : UInt32) :
    ((value &&& 0xFF).toUInt8.toUInt32 |||
        (((value >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
        (((value >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
        (((value >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24)) = value := by
  bv_decide

private theorem get!_writeU32_0 (b : ByteArray) (offset : Nat) (value : UInt32)
    (h : offset + 4 ≤ b.size) :
    (writeU32 b offset value).get! offset = (value &&& 0xFF).toUInt8 := by
  have h0 : offset < b.size := by omega
  unfold writeU32
  rw [get!_set!_ne _ _ _ _ (by omega : offset + 3 ≠ offset)]
  rw [get!_set!_ne _ _ _ _ (by omega : offset + 2 ≠ offset)]
  rw [get!_set!_ne _ _ _ _ (by omega : offset + 1 ≠ offset)]
  exact get!_set!_self _ _ _ h0

private theorem lt_after_set (b : ByteArray) (i j : Nat) (v : UInt8) (h : j < b.size) :
    j < (b.set! i v).size := by
  rwa [ByteArray.size_set!]

private theorem get!_writeU32_1 (b : ByteArray) (offset : Nat) (value : UInt32)
    (h : offset + 4 ≤ b.size) :
    (writeU32 b offset value).get! (offset + 1) = ((value >>> 8) &&& 0xFF).toUInt8 := by
  have h1 : offset + 1 < b.size := by omega
  unfold writeU32
  rw [get!_set!_ne _ _ _ _ (by omega : offset + 3 ≠ offset + 1)]
  rw [get!_set!_ne _ _ _ _ (by omega : offset + 2 ≠ offset + 1)]
  exact get!_set!_self _ _ _ (lt_after_set _ _ _ _ h1)

private theorem get!_writeU32_2 (b : ByteArray) (offset : Nat) (value : UInt32)
    (h : offset + 4 ≤ b.size) :
    (writeU32 b offset value).get! (offset + 2) = ((value >>> 16) &&& 0xFF).toUInt8 := by
  have h2 : offset + 2 < b.size := by omega
  unfold writeU32
  rw [get!_set!_ne _ _ _ _ (by omega : offset + 3 ≠ offset + 2)]
  exact get!_set!_self _ _ _
    (lt_after_set _ _ _ _ (lt_after_set _ _ _ _ h2))

private theorem get!_writeU32_3 (b : ByteArray) (offset : Nat) (value : UInt32)
    (h : offset + 4 ≤ b.size) :
    (writeU32 b offset value).get! (offset + 3) = ((value >>> 24) &&& 0xFF).toUInt8 := by
  have h3 : offset + 3 < b.size := by omega
  unfold writeU32
  exact get!_set!_self _ _ _
    (lt_after_set _ _ _ _ (lt_after_set _ _ _ _ (lt_after_set _ _ _ _ h3)))

private theorem readU32?_writeU32 (b : ByteArray) (offset : Nat) (value : UInt32)
    (h : offset + 4 ≤ b.size) :
    readU32? (writeU32 b offset value) offset = some value := by
  unfold readU32?
  rw [size_writeU32, ite_eq_left h]
  rw [get!_writeU32_0 b offset value h, get!_writeU32_1 b offset value h,
    get!_writeU32_2 b offset value h, get!_writeU32_3 b offset value h]
  exact congrArg some (u32_of_bytes value)

private theorem toNat_toUInt32_of_lt (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  exact UInt32.toNat_ofNat_of_lt (n := n) (by simpa [UInt32.size] using h)

private theorem get!_writeU32_out (b : ByteArray) (offset i : Nat) (value : UInt32)
    (hout : i < offset ∨ offset + 4 ≤ i) :
    (writeU32 b offset value).get! i = b.get! i := by
  unfold writeU32
  rw [get!_set!_ne _ _ _ _ (by cases hout <;> omega : offset + 3 ≠ i)]
  rw [get!_set!_ne _ _ _ _ (by cases hout <;> omega : offset + 2 ≠ i)]
  rw [get!_set!_ne _ _ _ _ (by cases hout <;> omega : offset + 1 ≠ i)]
  rw [get!_set!_ne _ _ _ _ (by cases hout <;> omega : offset ≠ i)]

private theorem readU32?_writeU32_out (b : ByteArray) (offset j : Nat) (value : UInt32)
    (hj : j + 4 ≤ b.size) (hout : j + 4 ≤ offset ∨ offset + 4 ≤ j) :
    readU32? (writeU32 b offset value) j = readU32? b j := by
  unfold readU32?
  rw [size_writeU32, ite_eq_left hj, ite_eq_left hj]
  rw [get!_writeU32_out b offset j value (by cases hout <;> omega)]
  rw [get!_writeU32_out b offset (j + 1) value (by cases hout <;> omega)]
  rw [get!_writeU32_out b offset (j + 2) value (by cases hout <;> omega)]
  rw [get!_writeU32_out b offset (j + 3) value (by cases hout <;> omega)]

private theorem getElem_writeU32_out (b : ByteArray) (offset i : Nat) (value : UInt32)
    (hi : i < b.size) (hout : i < offset ∨ offset + 4 ≤ i) :
    (writeU32 b offset value)[i]'(by rw [size_writeU32]; exact hi) = b[i] := by
  unfold writeU32
  rw [ByteArray.getElem_set!_ne _ _ _ _ (by cases hout <;> omega)
    (by simp only [ByteArray.size_set!]; exact hi)]
  rw [ByteArray.getElem_set!_ne _ _ _ _ (by cases hout <;> omega)
    (by simp only [ByteArray.size_set!]; exact hi)]
  rw [ByteArray.getElem_set!_ne _ _ _ _ (by cases hout <;> omega)
    (by simp only [ByteArray.size_set!]; exact hi)]
  rw [ByteArray.getElem_set!_ne _ _ _ _ (by cases hout <;> omega) hi]

private theorem extract_hi_min (a : ByteArray) (lo hi : Nat) :
    a.extract lo hi = a.extract lo (min hi a.size) := by
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]
    omega
  · intro i _ _
    simp only [ByteArray.getElem_extract]

private theorem extract_writeU32_out (b : ByteArray) (offset : Nat) (value : UInt32)
    (lo hi : Nat) (hout : hi ≤ offset ∨ offset + 4 ≤ lo) :
    (writeU32 b offset value).extract lo hi = b.extract lo hi := by
  rw [extract_hi_min (writeU32 b offset value) lo hi, extract_hi_min b lo hi, size_writeU32]
  by_cases hle : lo ≤ min hi b.size
  · have hend : min hi b.size = lo + (min hi b.size - lo) := by omega
    rw [hend]
    refine (ByteArray.extract_eq_extract_iff_getElem
      (as := writeU32 b offset value) (bs := b) (i := lo) (j := lo)
      (len := min hi b.size - lo) ?_ ?_).mpr ?_
    · rw [size_writeU32, ← hend]
      exact Nat.min_le_right _ _
    · rw [← hend]
      exact Nat.min_le_right _ _
    · intro k hk
      exact getElem_writeU32_out b offset (lo + k) value (by omega) (by
        cases hout with
        | inl hhi => omega
        | inr hlo => omega)
  · have hlt : min hi b.size < lo := Nat.lt_of_not_ge hle
    rw [ByteArray.extract_eq_empty_iff.mpr (by rw [size_writeU32]; omega),
      ByteArray.extract_eq_empty_iff.mpr (by omega)]

private theorem pageCrc_write_crc (page : ByteArray) (pageId value : UInt32) (_h : 8 ≤ page.size) :
    pageCrc pageId (writeU32 page (page.size - 8) value) = pageCrc pageId page := by
  unfold pageCrc
  rw [size_writeU32]
  rw [extract_writeU32_out page (page.size - 8) value 0 (page.size - 8) (by omega)]
  rw [extract_writeU32_out page (page.size - 8) value (page.size - 8 + 4) page.size (by omega)]

private theorem allowed_ge (n : Nat) (h : allowedPage n = true) : 4096 ≤ n := by
  unfold allowedPage at h
  simp only [Bool.or_eq_true_iff, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h <;> subst h <;> decide

private theorem sealPage_eq (pageId : UInt32) (page : ByteArray) (h : allowedPage page.size = true) :
    sealPage pageId page =
      let cleared := writeU32 page (page.size - 8) 0
      let marked := writeU32 cleared (page.size - 4) pageId
      .ok (writeU32 marked (page.size - 8) (pageCrc pageId marked)) := by
  have h8 : 8 ≤ page.size := Nat.le_trans (by decide) (allowed_ge page.size h)
  unfold sealPage
  rw [h, Bool.not_true]
  rw [ite_eq_right Bool.false_ne_true]
  have hoff : page.size - 8 + 4 = page.size - 4 := by omega
  rw [hoff]

private theorem verify_ok (pageId : UInt32) (page : ByteArray)
    (hall : allowedPage page.size = true)
    (hid : readU32? page (page.size - 4) = some pageId)
    (hcrc : readU32? page (page.size - 8) = some (pageCrc pageId page)) :
    verify pageId page = .ok () := by
  have h8 : 8 ≤ page.size := Nat.le_trans (by decide) (allowed_ge page.size hall)
  have hoff : page.size - 8 + 4 = page.size - 4 := by omega
  unfold verify
  rw [hall, Bool.not_true, ite_eq_right Bool.false_ne_true, hoff, hid]
  split
  · cases ‹some pageId = none›
  · rename_i stored heq
    cases heq
    rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true, hcrc]
    split
    · cases ‹some (pageCrc pageId page) = none›
    · rename_i crcVal heq
      cases heq
      rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]

attribute [irreducible] pageCrc verify


private theorem sealPage_verify (pageId : UInt32) (page : ByteArray)
    (h : allowedPage page.size = true) :
    ∃ sealed, sealPage pageId page = .ok sealed ∧ verify pageId sealed = .ok () ∧
      sealed.size = page.size ∧ ∀ i, i < page.size - 8 → sealed.get! i = page.get! i := by
  have h8 : 8 ≤ page.size := Nat.le_trans (by decide) (allowed_ge page.size h)
  let cleared := writeU32 page (page.size - 8) 0
  let marked := writeU32 cleared (page.size - 4) pageId
  let crc := pageCrc pageId marked
  let sealed := writeU32 marked (page.size - 8) crc
  have hsizeM : marked.size = page.size :=
    (size_writeU32 cleared (page.size - 4) pageId).trans (size_writeU32 page (page.size - 8) 0)
  have hsize : sealed.size = page.size := (size_writeU32 marked (page.size - 8) crc).trans hsizeM
  have hall : allowedPage sealed.size = true := by
    rw [hsize]
    exact h
  have hid : readU32? sealed (sealed.size - 4) = some pageId := by
    rw [hsize]
    rw [show sealed = writeU32 marked (page.size - 8) crc from rfl]
    rw [readU32?_writeU32_out marked (page.size - 8) (page.size - 4) crc
      (by rw [hsizeM]; omega) (by omega)]
    rw [show marked = writeU32 cleared (page.size - 4) pageId from rfl]
    rw [readU32?_writeU32 cleared (page.size - 4) pageId (by rw [size_writeU32]; omega)]
  have hcrcEq : pageCrc pageId sealed = crc := by
    have hs : sealed = writeU32 marked (page.size - 8) crc := rfl
    have hoff : page.size - 8 = marked.size - 8 := by rw [hsizeM]
    rw [hs, hoff]
    exact pageCrc_write_crc marked pageId crc (by rw [hsizeM]; exact h8)
  have hcrc : readU32? sealed (sealed.size - 8) = some (pageCrc pageId sealed) := by
    rw [hsize, hcrcEq]
    rw [show sealed = writeU32 marked (page.size - 8) crc from rfl]
    rw [readU32?_writeU32 marked (page.size - 8) crc (by rw [hsizeM]; omega)]
  have hver : verify pageId sealed = .ok () := verify_ok pageId sealed hall hid hcrc
  have hbytes : ∀ i, i < page.size - 8 → sealed.get! i = page.get! i := by
    intro i hi
    rw [show sealed = writeU32 marked (page.size - 8) crc from rfl]
    rw [get!_writeU32_out marked (page.size - 8) i crc (by omega)]
    rw [show marked = writeU32 cleared (page.size - 4) pageId from rfl]
    rw [get!_writeU32_out cleared (page.size - 4) i pageId (by omega)]
    rw [show cleared = writeU32 page (page.size - 8) 0 from rfl]
    rw [get!_writeU32_out page (page.size - 8) i 0 (by omega)]
  refine ⟨sealed, ?_, hver, hsize, hbytes⟩
  exact sealPage_eq pageId page h

private theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ b.size) :
    ByteArray.toList.loop b i r =
      r.reverse ++ (List.range (b.size - i)).map (fun k => b.get! (i + k)) := by
  induction hfuel : b.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop.eq_1]
    have hlt : ¬ i < b.size := by omega
    rw [ite_eq_right hlt, List.range_zero, List.map_nil, List.append_nil]
  | succ n ih =>
    rw [ByteArray.toList.loop.eq_1]
    have hlt : i < b.size := by omega
    rw [ite_eq_left hlt]
    have hi1 : i + 1 ≤ b.size := by omega
    have hn : b.size - (i + 1) = n := by omega
    rw [ih (i + 1) (b.get! i :: r) hi1 hn]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    apply congrArg (fun t => r.reverse ++ (b.get! i :: t))
    apply List.map_congr_left
    intro k _
    have : i + Nat.succ k = i + 1 + k := by omega
    simp [this]

private theorem toList_map (b : ByteArray) :
    b.toList = (List.range b.size).map fun i => b.get! i := by
  have hloop : b.toList = ByteArray.toList.loop b 0 [] := rfl
  rw [hloop, toList_loop b 0 [] (Nat.zero_le _), Nat.sub_zero, List.reverse_nil, List.nil_append]
  apply List.map_congr_left
  intro k _
  simp [Nat.zero_add]

private theorem toByteArray_toList (l : List UInt8) : l.toByteArray.toList = l := by
  rw [toList_map, List.size_toByteArray]
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.getElem_map, List.getElem_range, get!_eq,
      getElem!_pos _ i (by simpa [List.size_toByteArray] using hi)]
    exact List.getElem_toByteArray

private theorem fromUTF8_toByteArray (s : String) : String.fromUTF8? s.toByteArray = some s := by
  have h : s.toByteArray.IsValidUTF8 := s.isValidUTF8
  simp [String.fromUTF8?, String.fromUTF8, h]

private theorem get!_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  have h : i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [get!_eq, get!_eq, getElem!_pos (a ++ b) i h, getElem!_pos a i hi]
  exact ByteArray.getElem_append_left hi

private theorem get!_append_right (a b : ByteArray) (i : Nat) (hi : i < b.size) :
    (a ++ b).get! (a.size + i) = b.get! i := by
  have h : a.size + i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [get!_eq, get!_eq, getElem!_pos (a ++ b) (a.size + i) h, getElem!_pos b i hi]
  have hle : a.size ≤ a.size + i := Nat.le_add_right _ _
  simpa [Nat.add_sub_cancel_left] using
    ByteArray.getElem_append_right (i := a.size + i) hle

private theorem readU32?_append_left (a b : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) :
    readU32? (a ++ b) off = readU32? a off := by
  unfold readU32?
  have h2 : off + 4 ≤ (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [ite_eq_left h, ite_eq_left h2]
  rw [get!_append_left a b off (by omega), get!_append_left a b (off + 1) (by omega),
    get!_append_left a b (off + 2) (by omega), get!_append_left a b (off + 3) (by omega)]

private theorem readU32?_skip (done rest : ByteArray) (h : 4 ≤ rest.size) :
    readU32? (done ++ rest) done.size = readU32? rest 0 := by
  unfold readU32?
  have h1 : done.size + 4 ≤ (done ++ rest).size := by simp [ByteArray.size_append]; omega
  rw [ite_eq_left h, ite_eq_left h1]
  have g0 : (done ++ rest).get! done.size = rest.get! 0 := by
    simpa [Nat.add_zero] using get!_append_right done rest 0 (by omega)
  have g1 : (done ++ rest).get! (done.size + 1) = rest.get! 1 :=
    get!_append_right done rest 1 (by omega)
  have g2 : (done ++ rest).get! (done.size + 2) = rest.get! 2 :=
    get!_append_right done rest 2 (by omega)
  have g3 : (done ++ rest).get! (done.size + 3) = rest.get! 3 :=
    get!_append_right done rest 3 (by omega)
  rw [g0, g1, g2, g3]

private theorem get!_u32le_0 (value : UInt32) :
    (u32le value).get! 0 = (value &&& 0xFF).toUInt8 := by
  rw [get!_eq, u32le, getElem!_pos _ 0 (by simp [List.size_toByteArray])]
  simp [List.getElem_toByteArray]

private theorem get!_u32le_1 (value : UInt32) :
    (u32le value).get! 1 = ((value >>> 8) &&& 0xFF).toUInt8 := by
  rw [get!_eq, u32le, getElem!_pos _ 1 (by simp [List.size_toByteArray])]
  simp [List.getElem_toByteArray]

private theorem get!_u32le_2 (value : UInt32) :
    (u32le value).get! 2 = ((value >>> 16) &&& 0xFF).toUInt8 := by
  rw [get!_eq, u32le, getElem!_pos _ 2 (by simp [List.size_toByteArray])]
  simp [List.getElem_toByteArray]

private theorem get!_u32le_3 (value : UInt32) :
    (u32le value).get! 3 = ((value >>> 24) &&& 0xFF).toUInt8 := by
  rw [get!_eq, u32le, getElem!_pos _ 3 (by simp [List.size_toByteArray])]
  simp [List.getElem_toByteArray]

private theorem readU32?_u32le (value : UInt32) (rest : ByteArray) :
    readU32? (u32le value ++ rest) 0 = some value := by
  rw [readU32?_append_left (u32le value) rest 0 (by simp [u32le, List.size_toByteArray])]
  unfold readU32?
  rw [ite_eq_left (by simp [u32le, List.size_toByteArray])]
  rw [get!_u32le_0, get!_u32le_1, get!_u32le_2, get!_u32le_3]
  exact congrArg some (u32_of_bytes value)

private theorem readU32?_at (done rest : ByteArray) (value : UInt32) :
    readU32? (done ++ (u32le value ++ rest)) done.size = some value := by
  rw [readU32?_skip done (u32le value ++ rest)
    (by simp [u32le, ByteArray.size_append, List.size_toByteArray])]
  exact readU32?_u32le value rest

private def recordBytes (rec : String × List UInt8) : ByteArray :=
  let nameBytes := rec.1.toByteArray
  let data := rec.2.toByteArray
  u32le nameBytes.size.toUInt32 ++ nameBytes ++ u32le data.size.toUInt32 ++ data

private theorem step_append (acc : ByteArray) (rec : String × List UInt8) :
    (let nameBytes := rec.1.toByteArray
      let data := rec.2.toByteArray
      let acc := appendU32 acc nameBytes.size.toUInt32
      let acc := acc ++ nameBytes
      let acc := appendU32 acc data.size.toUInt32
      acc ++ data) =
      acc ++ recordBytes rec := by
  simp [appendU32, recordBytes, ByteArray.append_assoc]

private theorem snapshotBlob_append (acc : ByteArray) (records : List (String × List UInt8)) :
    (records.foldl (fun acc (name, payload) =>
      let nameBytes := name.toByteArray
      let data := payload.toByteArray
      let acc := appendU32 acc nameBytes.size.toUInt32
      let acc := acc ++ nameBytes
      let acc := appendU32 acc data.size.toUInt32
      acc ++ data) acc) =
      acc ++ snapshotBlob records := by
  induction records generalizing acc with
  | nil =>
    simp [snapshotBlob]
  | cons rec rs ih =>
    simp only [snapshotBlob, List.foldl_cons]
    rw [step_append acc rec]
    rw [ih (acc ++ recordBytes rec)]
    have hs :
        (let nameBytes := rec.1.toByteArray
          let data := rec.2.toByteArray
          let acc := appendU32 ByteArray.empty nameBytes.size.toUInt32
          let acc := acc ++ nameBytes
          let acc := appendU32 acc data.size.toUInt32
          acc ++ data) = recordBytes rec := by
      simpa [ByteArray.empty_append] using step_append ByteArray.empty rec
    rw [hs, ih (recordBytes rec), ByteArray.append_assoc]

private theorem snapshotBlob_cons (rec : String × List UInt8) (rs : List (String × List UInt8)) :
    snapshotBlob (rec :: rs) = recordBytes rec ++ snapshotBlob rs := by
  simp only [snapshotBlob, List.foldl_cons]
  have hs :
      (let nameBytes := rec.1.toByteArray
        let data := rec.2.toByteArray
        let acc := appendU32 ByteArray.empty nameBytes.size.toUInt32
        let acc := acc ++ nameBytes
        let acc := appendU32 acc data.size.toUInt32
        acc ++ data) = recordBytes rec := by
    simpa [ByteArray.empty_append] using step_append ByteArray.empty rec
  rw [hs]
  exact snapshotBlob_append (recordBytes rec) rs

private theorem extract_parts (a b c : ByteArray) :
    ((a ++ b) ++ c).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.extract_append]
  rw [ByteArray.extract_append_eq_right (hi := rfl) (hj := rfl)]
  have hempty :
      c.extract (a.size - (a ++ b).size) (a.size + b.size - (a ++ b).size) =
        ByteArray.empty := by
    rw [ByteArray.extract_eq_empty_iff]
    simp [ByteArray.size_append]
  rw [hempty, ByteArray.append_empty]

private theorem recordBytes_size (name : String) (payload : List UInt8) :
    (recordBytes (name, payload)).size =
      4 + name.toByteArray.size + 4 + payload.length := by
  simp [recordBytes, u32le, ByteArray.size_append, List.size_toByteArray]

private theorem recordBytes_layout (rec : String × List UInt8) (rest : ByteArray) :
    recordBytes rec ++ rest =
      u32le rec.1.toByteArray.size.toUInt32 ++
        (rec.1.toByteArray ++
          (u32le rec.2.toByteArray.size.toUInt32 ++
            (rec.2.toByteArray ++ rest))) := by
  simp only [recordBytes, ByteArray.append_assoc]

private theorem layout_done (done : ByteArray) (rec : String × List UInt8) (rest : ByteArray) :
    done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
      (rec.1.toByteArray ++
        (u32le rec.2.toByteArray.size.toUInt32 ++
          (rec.2.toByteArray ++ rest)))) =
      (done ++ recordBytes rec) ++ rest := by
  rw [← recordBytes_layout, ← ByteArray.append_assoc]

private theorem extract_after_u32 (done nameBytes rest : ByteArray) :
    (done ++ (u32le nameBytes.size.toUInt32 ++ (nameBytes ++ rest))).extract
      (done.size + 4) (done.size + 4 + nameBytes.size) = nameBytes := by
  have hassoc :
      done ++ (u32le nameBytes.size.toUInt32 ++ (nameBytes ++ rest)) =
        ((done ++ u32le nameBytes.size.toUInt32) ++ nameBytes) ++ rest := by
    simp only [ByteArray.append_assoc]
  rw [hassoc]
  have hsz : (done ++ u32le nameBytes.size.toUInt32).size = done.size + 4 := by
    simp [ByteArray.size_append, u32le, List.size_toByteArray]
  rw [← hsz]
  exact extract_parts (done ++ u32le nameBytes.size.toUInt32) nameBytes rest

private theorem read_dataLen (done : ByteArray) (rec : String × List UInt8) (rest : ByteArray) :
    readU32? (done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
        (rec.1.toByteArray ++ (u32le rec.2.toByteArray.size.toUInt32 ++
          (rec.2.toByteArray ++ rest)))))
      (done.size + 4 + rec.1.toByteArray.size) =
      some rec.2.toByteArray.size.toUInt32 := by
  have hassoc :
      done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
        (rec.1.toByteArray ++ (u32le rec.2.toByteArray.size.toUInt32 ++
          (rec.2.toByteArray ++ rest)))) =
        ((done ++ u32le rec.1.toByteArray.size.toUInt32) ++ rec.1.toByteArray) ++
          (u32le rec.2.toByteArray.size.toUInt32 ++ (rec.2.toByteArray ++ rest)) := by
    simp only [ByteArray.append_assoc]
  have hoff :
      ((done ++ u32le rec.1.toByteArray.size.toUInt32) ++ rec.1.toByteArray).size =
        done.size + 4 + rec.1.toByteArray.size := by
    simp [ByteArray.size_append, u32le, List.size_toByteArray]
  rw [hassoc, ← hoff]
  exact readU32?_at
    ((done ++ u32le rec.1.toByteArray.size.toUInt32) ++ rec.1.toByteArray)
    (rec.2.toByteArray ++ rest) rec.2.toByteArray.size.toUInt32

private theorem parseGo_ok
    (records : List (String × List UInt8))
    (done : ByteArray) (acc : List (String × List UInt8)) (extra : Nat)
    (hrec : ∀ name payload, (name, payload) ∈ records →
      name.toByteArray.size < 2 ^ 32 ∧ payload.length < 2 ^ 32) :
    parseGo (done ++ snapshotBlob records) (records.length + extra) done.size acc =
      .ok (acc.reverse ++ records) := by
  induction records generalizing done acc extra with
  | nil =>
    simp only [snapshotBlob, List.foldl_nil, ByteArray.append_empty, List.length_nil,
      Nat.zero_add, List.append_nil]
    cases extra with
    | zero =>
      rw [parseGo.eq_1, ite_eq_left (beq_self_eq_true done.size)]
      rfl
    | succ _ =>
      rw [parseGo.eq_2, ite_eq_left (beq_self_eq_true done.size)]
      rfl
  | cons rec rs ih =>
    have hhead : rec.1.toByteArray.size < 2 ^ 32 ∧ rec.2.length < 2 ^ 32 :=
      hrec rec.1 rec.2 List.mem_cons_self
    have hname : rec.1.toByteArray.size < 2 ^ 32 := hhead.1
    have hdata : rec.2.toByteArray.size < 2 ^ 32 := by
      rw [List.size_toByteArray]
      exact hhead.2
    have hfuel : (rec :: rs).length + extra = rs.length + extra + 1 := by
      simp [List.length_cons]
      omega
    have hrest : ∀ n p, (n, p) ∈ rs →
        n.toByteArray.size < 2 ^ 32 ∧ p.length < 2 ^ 32 := by
      intro n p hm
      exact hrec n p (List.mem_cons_of_mem rec hm)
    have hblob :
        done ++ snapshotBlob (rec :: rs) =
          done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
            (rec.1.toByteArray ++
              (u32le rec.2.toByteArray.size.toUInt32 ++
                (rec.2.toByteArray ++ snapshotBlob rs)))) := by
      rw [snapshotBlob_cons, recordBytes_layout]
    have hgrow : done.size < (done ++ snapshotBlob (rec :: rs)).size := by
      rw [snapshotBlob_cons, ByteArray.size_append, ByteArray.size_append, recordBytes_size]
      omega
    have hne : (done.size == (done ++ snapshotBlob (rec :: rs)).size) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hgrow)
    have hreadName :
        readU32? (done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
            (rec.1.toByteArray ++
              (u32le rec.2.toByteArray.size.toUInt32 ++
                (rec.2.toByteArray ++ snapshotBlob rs))))) done.size =
          some rec.1.toByteArray.size.toUInt32 :=
      readU32?_at done
        (rec.1.toByteArray ++
          (u32le rec.2.toByteArray.size.toUInt32 ++
            (rec.2.toByteArray ++ snapshotBlob rs)))
        rec.1.toByteArray.size.toUInt32
    rw [hfuel, parseGo.eq_2]
    rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true)]
    rw [hblob, hreadName]
    split
    · contradiction
    · rename_i nameLen heq
      cases heq
      dsimp only
      rw [toNat_toUInt32_of_lt rec.1.toByteArray.size hname]
      rw [extract_after_u32 done rec.1.toByteArray
        (u32le rec.2.toByteArray.size.toUInt32 ++
          (rec.2.toByteArray ++ snapshotBlob rs))]
      rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
      rw [read_dataLen done rec (snapshotBlob rs)]
      split
      · contradiction
      · rename_i dataLen heq
        cases heq
        rw [toNat_toUInt32_of_lt rec.2.toByteArray.size hdata]
        have hdataEx :
            (done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
              (rec.1.toByteArray ++ (u32le rec.2.toByteArray.size.toUInt32 ++
                (rec.2.toByteArray ++ snapshotBlob rs))))).extract
              (((done.size + 4) + rec.1.toByteArray.size) + 4)
              ((((done.size + 4) + rec.1.toByteArray.size) + 4) + rec.2.toByteArray.size) =
              rec.2.toByteArray := by
          have hassoc :
              done ++ (u32le rec.1.toByteArray.size.toUInt32 ++
                (rec.1.toByteArray ++ (u32le rec.2.toByteArray.size.toUInt32 ++
                  (rec.2.toByteArray ++ snapshotBlob rs)))) =
                ((done ++ u32le rec.1.toByteArray.size.toUInt32) ++ rec.1.toByteArray) ++
                  (u32le rec.2.toByteArray.size.toUInt32 ++
                    (rec.2.toByteArray ++ snapshotBlob rs)) := by
            simp only [ByteArray.append_assoc]
          rw [hassoc]
          have hpre :
              ((done ++ u32le rec.1.toByteArray.size.toUInt32) ++ rec.1.toByteArray).size =
                (done.size + 4) + rec.1.toByteArray.size := by
            simp [ByteArray.size_append, u32le, List.size_toByteArray]
          rw [← hpre]
          exact extract_after_u32
            ((done ++ u32le rec.1.toByteArray.size.toUInt32) ++ rec.1.toByteArray)
            rec.2.toByteArray (snapshotBlob rs)
        rw [hdataEx]
        rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
        rw [fromUTF8_toByteArray]
        split
        · contradiction
        · rename_i got heq
          cases heq
          rw [toByteArray_toList]
          have hend :
              (((done.size + 4) + rec.1.toByteArray.size) + 4) + rec.2.toByteArray.size =
                (done ++ recordBytes rec).size := by
            rw [ByteArray.size_append, recordBytes_size, List.size_toByteArray]
            omega
          rw [layout_done, hend]
          have hIH :=
            ih (done ++ recordBytes rec) ((rec.1, rec.2) :: acc) extra hrest
          rw [hIH, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem snapshotBlob_ge_length (records : List (String × List UInt8)) :
    records.length ≤ (snapshotBlob records).size := by
  induction records with
  | nil =>
    simp [snapshotBlob, List.foldl_nil, List.length_nil, ByteArray.size_empty]
  | cons rec rs ih =>
    rw [snapshotBlob_cons, ByteArray.size_append, recordBytes_size, List.length_cons]
    omega

private theorem parseSnapshot_snapshotBlob
    (records : List (String × List UInt8))
    (hrec : ∀ name payload, (name, payload) ∈ records →
      name.toByteArray.size < 2 ^ 32 ∧ payload.length < 2 ^ 32) :
    parseSnapshot (snapshotBlob records) = .ok records := by
  have hlen : records.length ≤ (snapshotBlob records).size + 1 :=
    Nat.le_trans (snapshotBlob_ge_length records) (Nat.le_succ _)
  unfold parseSnapshot
  have h := parseGo_ok records ByteArray.empty []
    ((snapshotBlob records).size + 1 - records.length) hrec
  have hfuel :
      records.length + ((snapshotBlob records).size + 1 - records.length) =
        (snapshotBlob records).size + 1 := by omega
  simp [ByteArray.empty_append, ByteArray.size_empty, List.reverse_nil, List.nil_append] at h
  rw [hfuel] at h
  exact h

private theorem getElem_of_get! (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i] = b.get! i := by
  rw [get!_eq, getElem!_pos b i h]

private theorem size_zeros (n : Nat) : (zeros n).size = n := by
  simp [zeros, List.size_toByteArray, List.length_replicate]

private theorem get!_zeros (n i : Nat) (hi : i < n) : (zeros n).get! i = 0 := by
  rw [zeros, get!_eq, getElem!_pos _ i (by simpa [List.size_toByteArray, List.length_replicate] using hi),
    List.getElem_toByteArray, List.getElem_replicate]

private theorem writeU32_zero (b : ByteArray) (offset : Nat)
    (h : offset + 4 ≤ b.size)
    (hz : ∀ i, offset ≤ i → i < offset + 4 → b.get! i = 0) :
    writeU32 b offset 0 = b := by
  apply ByteArray.ext_getElem
  · exact size_writeU32 b offset 0
  · intro i hi hi'
    rw [getElem_of_get! _ i hi, getElem_of_get! _ i hi']
    by_cases hin : offset ≤ i ∧ i < offset + 4
    · have hsub : i - offset < 4 := by omega
      match hdelta : i - offset with
      | 0 =>
        have hi0 : i = offset := by omega
        rw [hi0, get!_writeU32_0 b offset 0 h]
        have hb : ((0 : UInt32) &&& 0xFF).toUInt8 = 0 := by decide
        rw [hb]
        exact (hz offset (Nat.le_refl _) (by omega)).symm
      | 1 =>
        have hi1 : i = offset + 1 := by omega
        rw [hi1, get!_writeU32_1 b offset 0 h]
        have hb : (((0 : UInt32) >>> 8) &&& 0xFF).toUInt8 = 0 := by decide
        rw [hb]
        exact (hz (offset + 1) (by omega) (by omega)).symm
      | 2 =>
        have hi2 : i = offset + 2 := by omega
        rw [hi2, get!_writeU32_2 b offset 0 h]
        have hb : (((0 : UInt32) >>> 16) &&& 0xFF).toUInt8 = 0 := by decide
        rw [hb]
        exact (hz (offset + 2) (by omega) (by omega)).symm
      | 3 =>
        have hi3 : i = offset + 3 := by omega
        rw [hi3, get!_writeU32_3 b offset 0 h]
        have hb : (((0 : UInt32) >>> 24) &&& 0xFF).toUInt8 = 0 := by decide
        rw [hb]
        exact (hz (offset + 3) (by omega) (by omega)).symm
      | n + 4 => omega
    · rw [get!_writeU32_out b offset i 0 (by
        by_cases hlt : i < offset
        · exact Or.inl hlt
        · exact Or.inr (by omega))]

private theorem writeU64_zero (b : ByteArray) (offset : Nat)
    (h : offset + 8 ≤ b.size)
    (hz : ∀ i, offset ≤ i → i < offset + 8 → b.get! i = 0) :
    writeU64 b offset 0 = b := by
  unfold writeU64
  have hlo : (0 : UInt64).toUInt32 = 0 := by decide
  have hhi : ((0 : UInt64) >>> 32).toUInt32 = 0 := by decide
  rw [hlo, hhi]
  have h4 : offset + 4 ≤ b.size := by omega
  rw [writeU32_zero b offset h4 (fun i hi1 hi2 => hz i hi1 (by omega))]
  rw [writeU32_zero b (offset + 4) (by omega) (fun i hi1 hi2 => hz i (by omega) (by omega))]

private theorem size_writeList (bytes : ByteArray) (offset : Nat) (src : List UInt8) :
    (writeList bytes offset src).size = bytes.size := by
  unfold writeList
  induction src generalizing bytes offset with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [ByteArray.size_set!]

private theorem get!_writeList_out (bytes : ByteArray) (offset : Nat) (src : List UInt8)
    (i : Nat) (hout : i < offset ∨ offset + src.length ≤ i) :
    (writeList bytes offset src).get! i = bytes.get! i := by
  unfold writeList
  induction src generalizing bytes offset with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    simp only [List.length_cons] at hout
    rw [ih (bytes.set! offset hd) (offset + 1) (by
      cases hout with
      | inl h => exact Or.inl (by omega)
      | inr h => exact Or.inr (by omega))]
    exact get!_set!_ne bytes offset i hd (by
      cases hout with
      | inl h => omega
      | inr h => omega)

private theorem fold_range_write_zero (page : ByteArray) (start n : Nat) (value : Nat → UInt32)
    (h : start + n * 4 ≤ page.size)
    (hz : ∀ i, start ≤ i → i < start + n * 4 → page.get! i = 0)
    (hv : ∀ k, k < n → value k = 0) :
    (List.range n).foldl (fun page index => writeU32 page (start + index * 4) (value index)) page =
      page := by
  induction n generalizing page start value with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have hv0 : value 0 = 0 := hv 0 (by omega)
    rw [hv0, Nat.zero_mul, Nat.add_zero]
    rw [writeU32_zero page start (by omega) (fun i hi1 hi2 => hz i hi1 (by omega))]
    have hfun :
        (fun page index => writeU32 page (start + (index + 1) * 4) (value (index + 1))) =
        (fun page index => writeU32 page ((start + 4) + index * 4) (value (index + 1))) := by
      funext page index
      have : start + (index + 1) * 4 = (start + 4) + index * 4 := by omega
      rw [this]
    rw [hfun]
    exact ih page (start + 4) (fun k => value (k + 1)) (by omega)
      (fun i hi1 hi2 => hz i (by omega) (by omega))
      (fun k hk => hv (k + 1) (by omega))

private def header4096 : Page0 where
  pageSize := 4096
  pageCount := 1
  freelistHead := 0
  cleanlyClosed := false
  checkpointCoversWal := false
  schemaVersion := 0
  userVersion := 0
  nextRelId := 1
  nextTypeId := 1
  nextIndexId := 1
  nextConstraintId := 1
  roots := CatalogRoots.zero
  walSalt := 0
  nextTxnId := 1

private theorem fresh_4096 : Page0.fresh 4096 = .ok header4096 := by
  unfold Page0.fresh
  have h : allowedPage 4096 = true := by decide
  rw [h, Bool.not_true, ite_eq_right Bool.false_ne_true]
  unfold header4096
  rfl

private theorem rootWord_zero (i : Nat) (hi : i < 14) :
    (rootWords CatalogRoots.zero)[i]! = (0 : UInt32) := by
  have hsz : i < (rootWords CatalogRoots.zero).size := by
    unfold rootWords CatalogRoots.zero
    simp
    exact hi
  rw [getElem!_pos _ i hsz]
  unfold rootWords CatalogRoots.zero
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | n + 14 => omega

private theorem wordsZero_zero (page : ByteArray) (offset fuel : Nat)
    (h : ∀ k, k < fuel → readU32? page (offset + k * 4) = some 0) :
    wordsZero page offset fuel = .ok () := by
  induction fuel generalizing offset with
  | zero =>
    rw [wordsZero.eq_1]
    rfl
  | succ n ih =>
    rw [wordsZero.eq_2]
    have h0 := h 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    rw [h0]
    split
    · contradiction
    · rename_i word heq
      cases heq
      rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
      exact ih (offset + 4) (fun k hk => by
        have hread := h (k + 1) (by omega)
        have hoff : offset + 4 + k * 4 = offset + (k + 1) * 4 := by omega
        rw [← hoff] at hread
        exact hread)

private theorem push_zeros (acc : Array UInt32) (n : Nat) :
    acc.push 0 ++ (List.replicate n (0 : UInt32)).toArray =
      acc ++ (List.replicate (n + 1) (0 : UInt32)).toArray := by
  rw [← Array.toList_inj]
  simp only [Array.toList_append, Array.toList_push, List.replicate_succ,
    List.append_assoc, List.singleton_append]

private theorem readRootsGo_zero (page : ByteArray) (fuel index : Nat) (acc : Array UInt32)
    (h : ∀ k, k < fuel → readU32? page (64 + (index + k) * 4) = some 0) :
    readRootsGo page fuel index acc =
      .ok (acc ++ (List.replicate fuel (0 : UInt32)).toArray) := by
  induction fuel generalizing index acc with
  | zero =>
    rw [readRootsGo.eq_1]
    simp [pure, Except.pure, List.replicate, Array.append_empty]
  | succ n ih =>
    rw [readRootsGo.eq_2]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    split
    · contradiction
    · rename_i word heq
      cases heq
      rw [ih (index + 1) (acc.push 0) (fun k hk => by
        have hread := h (k + 1) (by omega)
        have hoff : 64 + (index + 1 + k) * 4 = 64 + (index + (k + 1)) * 4 := by omega
        rw [← hoff] at hread
        exact hread)]
      rw [push_zeros]

private theorem size_writeU64 (b : ByteArray) (offset : Nat) (value : UInt64) :
    (writeU64 b offset value).size = b.size := by
  unfold writeU64
  simp [size_writeU32]

private theorem size_fold_range (page : ByteArray) (start n : Nat) (value : Nat → UInt32) :
    ((List.range n).foldl (fun page index =>
      writeU32 page (start + index * 4) (value index)) page).size = page.size := by
  induction n generalizing page start value with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.zero_mul, Nat.add_zero]
    have hfun :
        (fun page index => writeU32 page (start + (index + 1) * 4) (value (index + 1))) =
        (fun page index => writeU32 page ((start + 4) + index * 4) (value (index + 1))) := by
      funext page index
      have : start + (index + 1) * 4 = (start + 4) + index * 4 := by omega
      rw [this]
    rw [hfun, ih, size_writeU32]

private theorem readU32?_writeU64_out (b : ByteArray) (offset j : Nat) (value : UInt64)
    (hj : j + 4 ≤ b.size) (hout : j + 4 ≤ offset ∨ offset + 8 ≤ j) :
    readU32? (writeU64 b offset value) j = readU32? b j := by
  unfold writeU64
  rw [readU32?_writeU32_out (writeU32 b offset value.toUInt32) (offset + 4) j
    ((value >>> 32).toUInt32) (by rw [size_writeU32]; exact hj) (by omega)]
  exact readU32?_writeU32_out b offset j value.toUInt32 hj (by omega)

private theorem readU32?_fold_out (page : ByteArray) (start n j : Nat) (value : Nat → UInt32)
    (hj : j + 4 ≤ page.size) (hout : j + 4 ≤ start ∨ start + n * 4 ≤ j) :
    readU32? ((List.range n).foldl (fun page index =>
      writeU32 page (start + index * 4) (value index)) page) j = readU32? page j := by
  induction n generalizing page start value with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.zero_mul, Nat.add_zero]
    have hfun :
        (fun page index => writeU32 page (start + (index + 1) * 4) (value (index + 1))) =
        (fun page index => writeU32 page ((start + 4) + index * 4) (value (index + 1))) := by
      funext page index
      have : start + (index + 1) * 4 = (start + 4) + index * 4 := by omega
      rw [this]
    rw [hfun]
    rw [ih (writeU32 page start (value 0)) (start + 4) (fun k => value (k + 1))
      (by rw [size_writeU32]; exact hj) (by
        cases hout with
        | inl h => exact Or.inl (by omega)
        | inr h => exact Or.inr (by omega))]
    exact readU32?_writeU32_out page start j (value 0) hj (by
      cases hout with
      | inl h => exact Or.inl (by omega)
      | inr h => exact Or.inr (by omega))

private theorem readU32?_writeList_out (bytes : ByteArray) (offset j : Nat) (src : List UInt8)
    (hj : j + 4 ≤ bytes.size) (hout : j + 4 ≤ offset ∨ offset + src.length ≤ j) :
    readU32? (writeList bytes offset src) j = readU32? bytes j := by
  unfold readU32?
  rw [size_writeList, ite_eq_left hj, ite_eq_left hj]
  rw [get!_writeList_out bytes offset src j (by
    cases hout with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega))]
  rw [get!_writeList_out bytes offset src (j + 1) (by
    cases hout with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega))]
  rw [get!_writeList_out bytes offset src (j + 2) (by
    cases hout with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega))]
  rw [get!_writeList_out bytes offset src (j + 3) (by
    cases hout with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega))]

private theorem toNat_4096 : (4096 : UInt32).toNat = 4096 := by
  exact UInt32.toNat_ofNat_of_lt (n := 4096) (by simp [UInt32.size])

private theorem le_4096 {_b : ByteArray} (j : Nat) (hs : _b.size = 4096) (hj : j ≤ 4096) :
    j ≤ _b.size := by
  rw [hs]
  exact hj

private theorem read_endian_4096 :
    readU32? (encodeBody header4096) 24 = some 0x01020304 := by
  unfold encodeBody
  dsimp only [header4096, flagBits, rootWords, CatalogRoots.zero]
  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  rw [show (0 : UInt32) ||| 0 = 0 by decide]
  rw [toNat_4096]
  rw [readU32?_writeU64_out _ 176 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_fold_range, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU64_out _ 168 24 _ (le_4096 (24 + 4) (by
    simp [size_fold_range, size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_fold_out _ 64 14 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU32_out _ 60 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU32_out _ 56 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU32_out _ 52 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU32_out _ 48 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU64_out _ 40 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU64, size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU64_out _ 32 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU32_out _ 28 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))
    (Or.inl (by omega))]
  rw [readU32?_writeU32 _ 24 _ (le_4096 (24 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem fourteenZero (k : Nat) (hk : k < 14) :
    (#[(0 : UInt32), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][k]!) = 0 := by
  have hsz : k < (#[(0 : UInt32), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).size := by
    rw [show (#[(0 : UInt32), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).size = 14 by rfl]
    exact hk
  rw [getElem!_pos _ k hsz]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | n + 14 => omega

private theorem get!_core_tail (i : Nat) (hi : 64 ≤ i) (hi' : i < 4096) :
    (writeU32
      (writeU32
        (writeU32
          (writeU32
            (writeU32
              (writeU32
                (writeU32
                  (writeU32
                    (writeList (zeros 4096) 0 [82, 69, 76, 83, 0, 68, 66, 1])
                    8 1)
                  12 4096)
                16 1)
              24 16909060)
            48 1)
          52 1)
        56 1)
      60 1).get! i = 0 := by
  rw [get!_writeU32_out _ 60 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 56 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 52 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 48 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 24 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 16 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 12 i _ (Or.inr (by omega))]
  rw [get!_writeU32_out _ 8 i _ (Or.inr (by omega))]
  rw [get!_writeList_out _ 0 [82, 69, 76, 83, 0, 68, 66, 1] i (Or.inr (by
    simp [List.length_cons]
    omega))]
  exact get!_zeros 4096 i hi'

private def sparse4096 : ByteArray :=
  writeU32 (writeU32 (writeU32 (writeU32 (writeU32 (writeU32 (writeU32 (writeU32 (writeU32 (writeList (zeros 4096) 0 [82, 69, 76, 83, 0, 68, 66, 1]) 8 1) 12 4096) 16 1) 24 16909060) 48 1) 52 1) 56 1) 60 1) 176 1

private theorem body_sparse : encodeBody header4096 = sparse4096 := by
  unfold encodeBody
  dsimp only [header4096, flagBits, rootWords, CatalogRoots.zero]
  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  rw [show (0 : UInt32) ||| 0 = 0 by decide]
  rw [toNat_4096]
  rw [writeU32_zero _ 20
    (le_4096 (20 + 4) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (by
    intro i hi1 hi2
    rw [get!_writeU32_out _ 16 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 12 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 8 i _ (Or.inr (by omega))]
    rw [get!_writeList_out _ 0 [82, 69, 76, 83, 0, 68, 66, 1] i (Or.inr (by
      simp [List.length_cons]
      omega))]
    exact get!_zeros 4096 i (by omega))]
  rw [writeU32_zero _ 28
    (le_4096 (28 + 4) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (by
    intro i hi1 hi2
    rw [get!_writeU32_out _ 24 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 16 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 12 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 8 i _ (Or.inr (by omega))]
    rw [get!_writeList_out _ 0 [82, 69, 76, 83, 0, 68, 66, 1] i (Or.inr (by
      simp [List.length_cons]
      omega))]
    exact get!_zeros 4096 i (by omega))]
  rw [writeU64_zero _ 32
    (le_4096 (32 + 8) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (by
    intro i hi1 hi2
    rw [get!_writeU32_out _ 24 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 16 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 12 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 8 i _ (Or.inr (by omega))]
    rw [get!_writeList_out _ 0 [82, 69, 76, 83, 0, 68, 66, 1] i (Or.inr (by
      simp [List.length_cons]
      omega))]
    exact get!_zeros 4096 i (by omega))]
  rw [writeU64_zero _ 40
    (le_4096 (40 + 8) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (by
    intro i hi1 hi2
    rw [get!_writeU32_out _ 24 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 16 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 12 i _ (Or.inr (by omega))]
    rw [get!_writeU32_out _ 8 i _ (Or.inr (by omega))]
    rw [get!_writeList_out _ 0 [82, 69, 76, 83, 0, 68, 66, 1] i (Or.inr (by
      simp [List.length_cons]
      omega))]
    exact get!_zeros 4096 i (by omega))]
  rw [fold_range_write_zero _ 64 14 _
    (le_4096 (64 + 14 * 4) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide))
    (by
      intro i hi1 hi2
      exact get!_core_tail i hi1 (by omega))
    (fun k hk => fourteenZero k hk)]
  rw [writeU64_zero _ 168
    (le_4096 (168 + 8) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (by
    intro i hi1 hi2
    exact get!_core_tail i (by omega) (by omega))]
  unfold writeU64
  have hlo : ((1 : UInt64).toUInt32) = 1 := by decide
  have hhi : (((1 : UInt64) >>> 32).toUInt32) = 0 := by decide
  rw [hlo, hhi]
  rw [writeU32_zero _ (176 + 4)
    (le_4096 (176 + 4 + 4) (by simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (by
    intro i hi1 hi2
    rw [get!_writeU32_out _ 176 i _ (Or.inr (by omega))]
    exact get!_core_tail i (by omega) (by omega))]
  unfold sparse4096
  rfl

private theorem size_encode_4096 : (encodeBody header4096).size = 4096 := by
  rw [body_sparse]
  unfold sparse4096
  simp [size_writeU32, size_writeList, size_zeros]

private theorem readU32?_zeros (n j : Nat) (hj : j + 4 ≤ n) :
    readU32? (zeros n) j = some 0 := by
  unfold readU32?
  rw [size_zeros, ite_eq_left hj]
  rw [get!_zeros n j (by omega), get!_zeros n (j + 1) (by omega),
    get!_zeros n (j + 2) (by omega), get!_zeros n (j + 3) (by omega)]
  exact congrArg some (by decide)

private theorem read_miss (j : Nat) (hj : j + 4 ≤ 4096)
    (h176 : j + 4 ≤ 176 ∨ 176 + 4 ≤ j)
    (h60 : j + 4 ≤ 60 ∨ 60 + 4 ≤ j)
    (h56 : j + 4 ≤ 56 ∨ 56 + 4 ≤ j)
    (h52 : j + 4 ≤ 52 ∨ 52 + 4 ≤ j)
    (h48 : j + 4 ≤ 48 ∨ 48 + 4 ≤ j)
    (h24 : j + 4 ≤ 24 ∨ 24 + 4 ≤ j)
    (h16 : j + 4 ≤ 16 ∨ 16 + 4 ≤ j)
    (h12 : j + 4 ≤ 12 ∨ 12 + 4 ≤ j)
    (h8 : j + 4 ≤ 8 ∨ 8 + 4 ≤ j)
    (hlist : 8 ≤ j) :
    readU32? (encodeBody header4096) j = some 0 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h176]
  rw [readU32?_writeU32_out _ 60 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h60]
  rw [readU32?_writeU32_out _ 56 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h56]
  rw [readU32?_writeU32_out _ 52 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h52]
  rw [readU32?_writeU32_out _ 48 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h48]
  rw [readU32?_writeU32_out _ 24 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h24]
  rw [readU32?_writeU32_out _ 16 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h16]
  rw [readU32?_writeU32_out _ 12 j _ (le_4096 (j + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) hj) h12]
  rw [readU32?_writeU32_out _ 8 j _ (le_4096 (j + 4) (by
    simp [size_writeList, size_zeros]) hj) h8]
  rw [readU32?_writeList_out _ 0 j [82, 69, 76, 83, 0, 68, 66, 1]
    (le_4096 (j + 4) (by simp [size_zeros]) hj) (Or.inr (by
      simp [List.length_cons]
      omega))]
  exact readU32?_zeros 4096 j hj

private theorem read_high_zero (j : Nat) (hlo : 64 ≤ j) (hhi : j + 4 ≤ 176) :
    readU32? (encodeBody header4096) j = some 0 :=
  read_miss j (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega)

private theorem read_freelist_4096 :
    readU32? (encodeBody header4096) 20 = some 0 :=
  read_miss 20 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_flags_4096 :
    readU32? (encodeBody header4096) 28 = some 0 :=
  read_miss 28 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_schema_lo_4096 :
    readU32? (encodeBody header4096) 32 = some 0 :=
  read_miss 32 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_schema_hi_4096 :
    readU32? (encodeBody header4096) 36 = some 0 :=
  read_miss 36 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_user_lo_4096 :
    readU32? (encodeBody header4096) 40 = some 0 :=
  read_miss 40 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_user_hi_4096 :
    readU32? (encodeBody header4096) 44 = some 0 :=
  read_miss 44 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_txn_hi_4096 :
    readU32? (encodeBody header4096) 180 = some 0 :=
  read_miss 180 (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

private theorem read_root_4096 (k : Nat) (hk : k < 14) :
    readU32? (encodeBody header4096) (64 + k * 4) = some 0 :=
  read_high_zero (64 + k * 4) (by omega) (by omega)

private theorem read_reserved_4096 (k : Nat) (hk : k < 12) :
    readU32? (encodeBody header4096) (120 + k * 4) = some 0 :=
  read_high_zero (120 + k * 4) (by omega) (by omega)

private theorem read_salt_lo_4096 :
    readU32? (encodeBody header4096) 168 = some 0 :=
  read_high_zero 168 (by decide) (by decide)

private theorem read_salt_hi_4096 :
    readU32? (encodeBody header4096) 172 = some 0 :=
  read_high_zero 172 (by decide) (by decide)

private theorem read_txn_lo_4096 :
    readU32? (encodeBody header4096) 176 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32 _ 176 _ (le_4096 (176 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_constraint_4096 :
    readU32? (encodeBody header4096) 60 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 60 _ (le_4096 (60 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 60 _ (le_4096 (60 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_index_4096 :
    readU32? (encodeBody header4096) 56 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 56 _ (le_4096 (56 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 60 56 _ (le_4096 (56 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 56 _ (le_4096 (56 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_type_4096 :
    readU32? (encodeBody header4096) 52 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 52 _ (le_4096 (52 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 60 52 _ (le_4096 (52 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 56 52 _ (le_4096 (52 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 52 _ (le_4096 (52 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_rel_4096 :
    readU32? (encodeBody header4096) 48 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 48 _ (le_4096 (48 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 60 48 _ (le_4096 (48 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 56 48 _ (le_4096 (48 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 52 48 _ (le_4096 (48 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 48 _ (le_4096 (48 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_count_4096 :
    readU32? (encodeBody header4096) 16 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 60 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 56 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 52 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 48 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 24 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 16 _ (le_4096 (16 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_size_4096 :
    readU32? (encodeBody header4096) 12 = some 4096 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 60 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 56 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 52 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 48 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 24 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 16 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 12 _ (le_4096 (12 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide))]

private theorem read_version_4096 :
    readU32? (encodeBody header4096) 8 = some 1 := by
  rw [body_sparse]
  unfold sparse4096
  rw [readU32?_writeU32_out _ 176 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 60 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 56 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 52 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 48 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 24 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 16 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 12 8 _ (le_4096 (8 + 4) (by
    simp [size_writeU32, size_writeList, size_zeros]) (by decide)) (Or.inl (by decide))]
  rw [readU32?_writeU32 _ 8 _ (le_4096 (8 + 4) (by
    simp [size_writeList, size_zeros]) (by decide))]

private theorem readU64?_pair (b : ByteArray) (j : Nat) (lo hi : UInt32)
    (hlo : readU32? b j = some lo) (hhi : readU32? b (j + 4) = some hi) :
    readU64? b j = some (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) := by
  unfold readU64?
  rw [hlo, hhi]

private theorem u64_zero :
    ((0 : UInt32).toUInt64 ||| ((0 : UInt32).toUInt64 <<< 32)) = 0 := by
  decide

private theorem u64_one :
    ((1 : UInt32).toUInt64 ||| ((0 : UInt32).toUInt64 <<< 32)) = 1 := by
  decide

private theorem read_schema_4096 :
    readU64? (encodeBody header4096) 32 = some 0 := by
  rw [readU64?_pair (encodeBody header4096) 32 0 0 read_schema_lo_4096 read_schema_hi_4096,
    u64_zero]

private theorem read_user_4096 :
    readU64? (encodeBody header4096) 40 = some 0 := by
  rw [readU64?_pair (encodeBody header4096) 40 0 0 read_user_lo_4096 read_user_hi_4096, u64_zero]

private theorem read_salt_4096 :
    readU64? (encodeBody header4096) 168 = some 0 := by
  rw [readU64?_pair (encodeBody header4096) 168 0 0 read_salt_lo_4096 read_salt_hi_4096, u64_zero]

private theorem read_txn_4096 :
    readU64? (encodeBody header4096) 176 = some 1 := by
  rw [readU64?_pair (encodeBody header4096) 176 1 0 read_txn_lo_4096 read_txn_hi_4096, u64_one]

private theorem read_roots_4096 :
    readRoots (encodeBody header4096) =
      .ok ((List.replicate 14 (0 : UInt32)).toArray) := by
  unfold readRoots
  rw [readRootsGo_zero (encodeBody header4096) 14 0 #[] (by
    intro k hk
    simp only [Nat.zero_add]
    exact read_root_4096 k hk)]
  simp

private theorem words_4096 :
    wordsZero (encodeBody header4096) 120 12 = .ok () :=
  wordsZero_zero (encodeBody header4096) 120 12 read_reserved_4096

private theorem toNat_1 : (1 : UInt32).toNat = 1 := by
  exact UInt32.toNat_ofNat_of_lt (n := 1) (by simp [UInt32.size])

private theorem get!_writeList_at (bytes : ByteArray) (offset : Nat) (src : List UInt8)
    (k : Nat) (hk : k < src.length) (hs : offset + src.length ≤ bytes.size) :
    (writeList bytes offset src).get! (offset + k) = src[k] := by
  induction src generalizing bytes offset k with
  | nil =>
    simp [List.length_nil] at hk
  | cons hd tl ih =>
    unfold writeList
    simp only [List.foldl_cons]
    have hfold :
        (tl.foldl (fun acc byte => (acc.1.set! acc.2 byte, acc.2 + 1))
          (bytes.set! offset hd, offset + 1)).1 =
        writeList (bytes.set! offset hd) (offset + 1) tl := by
      unfold writeList
      rfl
    rw [hfold]
    simp only [List.length_cons] at hk hs
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      rw [get!_writeList_out (bytes.set! offset hd) (offset + 1) tl offset (Or.inl (by omega))]
      rw [List.getElem_cons_zero]
      exact get!_set!_self bytes offset hd (by omega)
    | succ k =>
      have hk1 : k < tl.length := by omega
      have hoff : offset + (k + 1) = (offset + 1) + k := by omega
      rw [hoff]
      rw [ih (bytes.set! offset hd) (offset + 1) k hk1 (by
        rw [ByteArray.size_set!]
        omega)]
      exact (List.getElem_cons_succ hd tl k (by
        simp [List.length_cons]
        omega)).symm

private theorem get!_magic_4096 (k : Nat) (hk : k < 8) :
    (encodeBody header4096).get! k = [82, 69, 76, 83, 0, 68, 66, 1][k]'hk := by
  rw [body_sparse]
  unfold sparse4096
  rw [get!_writeU32_out _ 176 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 60 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 56 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 52 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 48 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 24 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 16 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 12 k _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 8 k _ (Or.inl (by omega))]
  conv =>
    lhs
    rw [← Nat.zero_add k]
  exact get!_writeList_at (zeros 4096) 0 [82, 69, 76, 83, 0, 68, 66, 1] k hk (by
    rw [size_zeros]
    decide)

private theorem starts_rels (b : ByteArray) (hb : b.size = 4096)
    (hget : ∀ k (hk : k < 8), b.get! k = [82, 69, 76, 83, 0, 68, 66, 1][k]'hk) :
    startsWith b [82, 69, 76, 83, 0, 68, 66, 1] = true := by
  unfold startsWith
  have hle : [82, 69, 76, 83, 0, 68, 66, 1].length ≤ b.size := by
    rw [hb]
    decide
  conv =>
    enter [1, 1]
    tactic => exact decide_eq_true hle
  simp
  repeat constructor
  all_goals exact hget _ (by decide)

private theorem readU32?_bytes (a b : ByteArray) (j : Nat)
    (ha : j + 4 ≤ a.size) (hb : j + 4 ≤ b.size)
    (h : ∀ i, j ≤ i → i < j + 4 → a.get! i = b.get! i) :
    readU32? a j = readU32? b j := by
  unfold readU32?
  rw [ite_eq_left ha, ite_eq_left hb]
  rw [h j (by omega) (by omega), h (j + 1) (by omega) (by omega),
    h (j + 2) (by omega) (by omega), h (j + 3) (by omega) (by omega)]

private theorem seal_header :
    ∃ sealed, sealPage 0 (encodeBody header4096) = .ok sealed ∧
      verify 0 sealed = .ok () ∧ sealed.size = 4096 ∧
      ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody header4096).get! i := by
  have hall : allowedPage (encodeBody header4096).size = true := by
    rw [size_encode_4096]
    decide
  rcases sealPage_verify 0 (encodeBody header4096) hall with ⟨sealed, hseal, hver, hsize, hbytes⟩
  rw [size_encode_4096] at hsize hbytes
  exact ⟨sealed, hseal, hver, hsize, hbytes⟩

private theorem sealed_u32 (sealed : ByteArray) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody header4096).get! i)
    (j : Nat) {v : UInt32} (hj : j + 4 ≤ 4096 - 8)
    (hread : readU32? (encodeBody header4096) j = some v) :
    readU32? sealed j = some v := by
  have hagree := readU32?_bytes sealed (encodeBody header4096) j
    (by rw [hsize]; omega) (by rw [size_encode_4096]; omega) (by
      intro i _ hi2
      exact hbytes i (by omega))
  rw [hagree, hread]

private theorem roots_sealed (sealed : ByteArray) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody header4096).get! i) :
    readRoots sealed = .ok ((List.replicate 14 (0 : UInt32)).toArray) := by
  unfold readRoots
  rw [readRootsGo_zero sealed 14 0 #[] (by
    intro k hk
    simp only [Nat.zero_add]
    exact sealed_u32 sealed hsize hbytes (64 + k * 4) (by omega) (read_root_4096 k hk))]
  simp

private theorem words_sealed (sealed : ByteArray) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody header4096).get! i) :
    wordsZero sealed 120 12 = .ok () :=
  wordsZero_zero sealed 120 12 (fun k hk =>
    sealed_u32 sealed hsize hbytes (120 + k * 4) (by omega) (read_reserved_4096 k hk))

private theorem repZero (i : Nat) (hi : i < 14) :
    ((List.replicate 14 (0 : UInt32)).toArray)[i]! = 0 := by
  have hsz : i < ((List.replicate 14 (0 : UInt32)).toArray).size := by
    simp
    exact hi
  rw [getElem!_pos _ i hsz, List.getElem_toArray, List.getElem_replicate]

private theorem flag_unknown :
    ((0 : UInt32) &&& ~~~(1 ||| 2) != 0) = false := by decide

private theorem flag_closed : ((0 : UInt32) &&& 1 != 0) = false := by decide

private theorem flag_checkpoint : ((0 : UInt32) &&& 2 != 0) = false := by decide

private theorem decode_sealed (sealed : ByteArray)
    (hver : verify 0 sealed = .ok ()) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody header4096).get! i) :
    Page0.decode sealed = .ok header4096 := by
  have hmagic : ∀ k (hk : k < 8),
      sealed.get! k = [82, 69, 76, 83, 0, 68, 66, 1][k]'hk := by
    intro k hk
    rw [hbytes k (by omega)]
    exact get!_magic_4096 k hk
  unfold Page0.decode
  rw [hver]
  simp only [bind, Except.bind]
  rw [sealed_u32 sealed hsize hbytes 24 (by decide) read_endian_4096]
  dsimp only
  rw [show ((0x01020304 : UInt32) == (0x04030201 : UInt32)) = false by decide,
    ite_eq_right Bool.false_ne_true]
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [starts_rels sealed hsize hmagic, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [sealed_u32 sealed hsize hbytes 8 (by decide) read_version_4096]
  dsimp only
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [sealed_u32 sealed hsize hbytes 12 (by decide) read_size_4096]
  dsimp only
  rw [toNat_4096, hsize]
  rw [show (4096 != 4096 || !allowedPage 4096) = false by decide, ite_eq_right Bool.false_ne_true]
  rw [sealed_u32 sealed hsize hbytes 16 (by decide) read_count_4096]
  dsimp only
  rw [show ((1 : UInt32) == 0) = false by decide, ite_eq_right Bool.false_ne_true]
  rw [sealed_u32 sealed hsize hbytes 28 (by decide) read_flags_4096]
  dsimp only
  rw [flag_unknown, ite_eq_right Bool.false_ne_true]
  rw [roots_sealed sealed hsize hbytes]
  rw [words_sealed sealed hsize hbytes]
  rw [sealed_u32 sealed hsize hbytes 20 (by decide) read_freelist_4096]
  dsimp only
  rw [readU64?_pair sealed 32 0 0
    (sealed_u32 sealed hsize hbytes 32 (by decide) read_schema_lo_4096)
    (sealed_u32 sealed hsize hbytes 36 (by decide) read_schema_hi_4096), u64_zero]
  dsimp only
  rw [readU64?_pair sealed 40 0 0
    (sealed_u32 sealed hsize hbytes 40 (by decide) read_user_lo_4096)
    (sealed_u32 sealed hsize hbytes 44 (by decide) read_user_hi_4096), u64_zero]
  dsimp only
  rw [sealed_u32 sealed hsize hbytes 48 (by decide) read_rel_4096]
  dsimp only
  rw [sealed_u32 sealed hsize hbytes 52 (by decide) read_type_4096]
  dsimp only
  rw [sealed_u32 sealed hsize hbytes 56 (by decide) read_index_4096]
  dsimp only
  rw [sealed_u32 sealed hsize hbytes 60 (by decide) read_constraint_4096]
  dsimp only
  rw [readU64?_pair sealed 168 0 0
    (sealed_u32 sealed hsize hbytes 168 (by decide) read_salt_lo_4096)
    (sealed_u32 sealed hsize hbytes 172 (by decide) read_salt_hi_4096), u64_zero]
  dsimp only
  rw [readU64?_pair sealed 176 1 0
    (sealed_u32 sealed hsize hbytes 176 (by decide) read_txn_lo_4096)
    (sealed_u32 sealed hsize hbytes 180 (by decide) read_txn_hi_4096), u64_one]
  dsimp only
  rw [repZero 0 (by decide), repZero 1 (by decide), repZero 2 (by decide),
    repZero 3 (by decide), repZero 4 (by decide), repZero 5 (by decide),
    repZero 6 (by decide), repZero 7 (by decide), repZero 8 (by decide),
    repZero 9 (by decide), repZero 10 (by decide), repZero 11 (by decide),
    repZero 12 (by decide), repZero 13 (by decide)]
  rw [flag_closed, flag_checkpoint]
  unfold header4096 CatalogRoots.zero
  rfl

private theorem encode_header4096 :
    Page0.encode header4096 = sealPage 0 (encodeBody header4096) := by
  unfold Page0.encode
  conv =>
    enter [1, 1]
    unfold header4096
    rw [toNat_4096]
  have hall : allowedPage 4096 = true := by decide
  rw [hall, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hc : (header4096.pageCount == 0) = false := by
    unfold header4096
    decide
  rw [hc, ite_eq_right Bool.false_ne_true]

private theorem bind_ok {α β : Type} (a : α) (f : α → Except FormatError β) :
    (Except.ok a >>= f) = f a := rfl

private theorem fresh_sealed (sealed : ByteArray)
    (hseal : sealPage 0 (encodeBody header4096) = .ok sealed) :
    fresh 4096 = .ok { main := sealed, wal := ByteArray.empty } := by
  have henc : header4096.encode = .ok sealed := encode_header4096.trans hseal
  unfold fresh
  rw [fresh_4096]
  rw [bind_ok]
  rw [henc]
  rw [bind_ok]
  rfl

attribute [irreducible] fresh

private theorem blank_sealed (sealed : ByteArray)
    (hseal : sealPage 0 (encodeBody header4096) = .ok sealed) :
    blank = { main := sealed, wal := ByteArray.empty } := by
  unfold blank
  rw [fresh_sealed sealed hseal]
  rfl

private theorem page0_sealed (sealed : ByteArray) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody header4096).get! i)
    (hdec : Page0.decode sealed = .ok header4096) :
    page0Of sealed = .ok header4096 := by
  unfold page0Of
  rw [sealed_u32 sealed hsize hbytes 12 (by decide) read_size_4096]
  dsimp only
  rw [toNat_4096, hsize]
  rw [show (!allowedPage 4096 || 4096 < 4096) = false by decide,
    ite_eq_right Bool.false_ne_true]
  have hex : sealed.extract 0 4096 = sealed := by
    rw [← hsize]
    exact ByteArray.extract_zero_size
  rw [hex, hdec]

private theorem recover_sealed (sealed : ByteArray)
    (hpage : page0Of sealed = .ok header4096) :
    recover { main := sealed, wal := ByteArray.empty } =
      .ok { main := sealed, wal := ByteArray.empty } := by
  unfold recover
  have h0 : (ByteArray.empty.size == 0) = true := by
    simp [ByteArray.size_empty]
  rw [h0, ite_eq_left rfl]
  rw [hpage]
  simp only [bind, Except.bind]
  rfl

/-- A blank image stores no relvar records. -/
theorem readSnapshot_blank : readSnapshot blank = .ok [] := by
  rcases seal_header with ⟨sealed, hseal, hver, hsize, hbytes⟩
  have hblank := blank_sealed sealed hseal
  have hdec := decode_sealed sealed hver hsize hbytes
  have hpage := page0_sealed sealed hsize hbytes hdec
  have hrec := recover_sealed sealed hpage
  unfold readSnapshot
  rw [hblank, hrec]
  simp only [bind, Except.bind]
  rw [hpage]
  dsimp only [header4096]
  simp only [toNat_1]
  rw [ite_eq_left (by decide : (1 : Nat) ≤ 1)]
  rfl

private theorem set!_comm (b : ByteArray) (i j : Nat) (vi vj : UInt8) (hij : i ≠ j) :
    (b.set! i vi).set! j vj = (b.set! j vj).set! i vi := by
  cases b
  simp only [ByteArray.set!, ByteArray.mk.injEq, Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_comm vi vj hij

private theorem set!_overwrite (b : ByteArray) (i : Nat) (v w : UInt8) :
    (b.set! i v).set! i w = b.set! i w := by
  cases b
  simp only [ByteArray.set!, ByteArray.mk.injEq, Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_setIfInBounds v

private theorem set!_past_write (b : ByteArray) (o i : Nat) (v : UInt32) (byte : UInt8)
    (h : i + 1 ≤ o ∨ o + 4 ≤ i) :
    writeU32 (b.set! i byte) o v = (writeU32 b o v).set! i byte := by
  unfold writeU32
  dsimp only
  rw [set!_comm b i o byte ((v &&& 0xFF).toUInt8) (by omega)]
  rw [set!_comm (b.set! o ((v &&& 0xFF).toUInt8)) i (o + 1) byte
    (((v >>> 8) &&& 0xFF).toUInt8) (by omega)]
  rw [set!_comm ((b.set! o ((v &&& 0xFF).toUInt8)).set! (o + 1) (((v >>> 8) &&& 0xFF).toUInt8))
    i (o + 2) byte (((v >>> 16) &&& 0xFF).toUInt8) (by omega)]
  rw [set!_comm (((b.set! o ((v &&& 0xFF).toUInt8)).set! (o + 1)
      (((v >>> 8) &&& 0xFF).toUInt8)).set! (o + 2) (((v >>> 16) &&& 0xFF).toUInt8))
    i (o + 3) byte (((v >>> 24) &&& 0xFF).toUInt8) (by omega)]

private theorem writeU32_expand (b : ByteArray) (offset : Nat) (value : UInt32) :
    writeU32 b offset value =
      (((b.set! offset ((value &&& 0xFF).toUInt8)).set!
          (offset + 1) (((value >>> 8) &&& 0xFF).toUInt8)).set!
        (offset + 2) (((value >>> 16) &&& 0xFF).toUInt8)).set!
      (offset + 3) (((value >>> 24) &&& 0xFF).toUInt8) := by
  unfold writeU32
  dsimp only

private theorem writeU32_comm (b : ByteArray) (o1 o2 : Nat) (v1 v2 : UInt32)
    (_h1 : o1 + 4 ≤ b.size) (_h2 : o2 + 4 ≤ b.size)
    (hdisj : o1 + 4 ≤ o2 ∨ o2 + 4 ≤ o1) :
    writeU32 (writeU32 b o1 v1) o2 v2 = writeU32 (writeU32 b o2 v2) o1 v1 := by
  rw [writeU32_expand (writeU32 b o1 v1) o2 v2]
  rw [← set!_past_write b o1 o2 v1 ((v2 &&& 0xFF).toUInt8) (by omega)]
  rw [← set!_past_write (b.set! o2 ((v2 &&& 0xFF).toUInt8)) o1 (o2 + 1) v1
    (((v2 >>> 8) &&& 0xFF).toUInt8) (by omega)]
  rw [← set!_past_write ((b.set! o2 ((v2 &&& 0xFF).toUInt8)).set! (o2 + 1)
      (((v2 >>> 8) &&& 0xFF).toUInt8)) o1 (o2 + 2) v1
    (((v2 >>> 16) &&& 0xFF).toUInt8) (by omega)]
  rw [← set!_past_write (((b.set! o2 ((v2 &&& 0xFF).toUInt8)).set! (o2 + 1)
      (((v2 >>> 8) &&& 0xFF).toUInt8)).set! (o2 + 2) (((v2 >>> 16) &&& 0xFF).toUInt8))
    o1 (o2 + 3) v1 (((v2 >>> 24) &&& 0xFF).toUInt8) (by omega)]
  rw [← writeU32_expand b o2 v2]

private theorem writeU32_overwrite (b : ByteArray) (offset : Nat) (v1 v2 : UInt32)
    (_h : offset + 4 ≤ b.size) :
    writeU32 (writeU32 b offset v1) offset v2 = writeU32 b offset v2 := by
  conv =>
    lhs
    unfold writeU32
    dsimp only
  rw [set!_comm _ (offset + 3) offset _ ((v2 &&& 0xFF).toUInt8) (by omega)]
  rw [set!_comm _ (offset + 2) offset _ ((v2 &&& 0xFF).toUInt8) (by omega)]
  rw [set!_comm _ (offset + 1) offset _ ((v2 &&& 0xFF).toUInt8) (by omega)]
  rw [set!_overwrite _ offset _ ((v2 &&& 0xFF).toUInt8)]
  rw [set!_comm _ (offset + 3) (offset + 1) _ (((v2 >>> 8) &&& 0xFF).toUInt8) (by omega)]
  rw [set!_comm _ (offset + 2) (offset + 1) _ (((v2 >>> 8) &&& 0xFF).toUInt8) (by omega)]
  rw [set!_overwrite _ (offset + 1) _ (((v2 >>> 8) &&& 0xFF).toUInt8)]
  rw [set!_comm _ (offset + 3) (offset + 2) _ (((v2 >>> 16) &&& 0xFF).toUInt8) (by omega)]
  rw [set!_overwrite _ (offset + 2) _ (((v2 >>> 16) &&& 0xFF).toUInt8)]
  rw [set!_overwrite _ (offset + 3) _ (((v2 >>> 24) &&& 0xFF).toUInt8)]
  rfl

private theorem pull32 (page : ByteArray) (o : Nat) (v value : UInt32)
    (hs : page.size = 4096) (ho : 20 ≤ o) (ho' : o + 4 ≤ 4096) :
    writeU32 (writeU32 page 16 value) o v = writeU32 (writeU32 page o v) 16 value :=
  writeU32_comm page 16 o value v (by rw [hs]; omega) (by rw [hs]; omega) (Or.inl (by omega))

private theorem pull64 (page : ByteArray) (o : Nat) (v : UInt64) (value : UInt32)
    (hs : page.size = 4096) (ho : 20 ≤ o) (ho' : o + 8 ≤ 4096) :
    writeU64 (writeU32 page 16 value) o v = writeU32 (writeU64 page o v) 16 value := by
  unfold writeU64
  rw [writeU32_comm page 16 o value v.toUInt32 (by rw [hs]; omega) (by rw [hs]; omega)
    (Or.inl (by omega))]
  rw [writeU32_comm (writeU32 page o v.toUInt32) 16 (o + 4) value ((v >>> 32).toUInt32)
    (by rw [size_writeU32, hs]; omega) (by rw [size_writeU32, hs]; omega) (Or.inl (by omega))]

private theorem pull_fold (page : ByteArray) (start n o : Nat) (value : Nat → UInt32)
    (v : UInt32) (hs : page.size = 4096) (ho : o + 4 ≤ start) (hn : start + n * 4 ≤ 4096) :
    (List.range n).foldl (fun page index => writeU32 page (start + index * 4) (value index))
        (writeU32 page o v) =
      writeU32
        ((List.range n).foldl (fun page index =>
          writeU32 page (start + index * 4) (value index)) page) o v := by
  induction n generalizing page start value with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hih := ih page start value hs ho (by omega)
    rw [hih]
    have hsize :
        ((List.range n).foldl (fun page index =>
          writeU32 page (start + index * 4) (value index)) page).size = 4096 := by
      rw [size_fold_range]
      exact hs
    rw [writeU32_comm _ o (start + n * 4) v (value n)
      (by rw [hsize]; omega) (by rw [hsize]; omega) (Or.inl (by omega))]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private def encodeCore (header : Page0) : ByteArray :=
  let magic : List UInt8 := [0x52, 0x45, 0x4C, 0x53, 0x00, 0x44, 0x42, 0x01]
  let page := writeList (zeros header.pageSize.toNat) 0 magic
  let page := writeU32 page 8 1
  let page := writeU32 page 12 header.pageSize
  let page := writeU32 page 16 header.pageCount
  let page := writeU32 page 20 header.freelistHead
  let page := writeU32 page 24 0x01020304
  let page := writeU32 page 28 (flagBits header)
  let page := writeU64 page 32 header.schemaVersion
  let page := writeU64 page 40 header.userVersion
  let page := writeU32 page 48 header.nextRelId
  let page := writeU32 page 52 header.nextTypeId
  let page := writeU32 page 56 header.nextIndexId
  let page := writeU32 page 60 header.nextConstraintId
  (List.range 14).foldl (fun page index =>
    writeU32 page (64 + index * 4) (rootWords header.roots)[index]!) page

private def encodeBeforeCount (header : Page0) : ByteArray :=
  let magic : List UInt8 := [0x52, 0x45, 0x4C, 0x53, 0x00, 0x44, 0x42, 0x01]
  let page := writeList (zeros header.pageSize.toNat) 0 magic
  let page := writeU32 page 8 1
  writeU32 page 12 header.pageSize

private def encodeAfterCount (header : Page0) (page : ByteArray) : ByteArray :=
  let page := writeU32 page 20 header.freelistHead
  let page := writeU32 page 24 0x01020304
  let page := writeU32 page 28 (flagBits header)
  let page := writeU64 page 32 header.schemaVersion
  let page := writeU64 page 40 header.userVersion
  let page := writeU32 page 48 header.nextRelId
  let page := writeU32 page 52 header.nextTypeId
  let page := writeU32 page 56 header.nextIndexId
  let page := writeU32 page 60 header.nextConstraintId
  (List.range 14).foldl (fun page index =>
    writeU32 page (64 + index * 4) (rootWords header.roots)[index]!) page

private theorem encodeBody_core (header : Page0) :
    encodeBody header =
      writeU64 (writeU64 (encodeCore header) 168 header.walSalt) 176 header.nextTxnId := by
  unfold encodeBody encodeCore
  rfl

private theorem encodeCore_split (header : Page0) :
    encodeCore header =
      encodeAfterCount header (writeU32 (encodeBeforeCount header) 16 header.pageCount) := by
  unfold encodeCore encodeBeforeCount encodeAfterCount
  rfl

private theorem size_core_4096 : (encodeCore header4096).size = 4096 := by
  have h := size_encode_4096
  rw [encodeBody_core, size_writeU64, size_writeU64] at h
  exact h

private theorem size_after (header : Page0) (page : ByteArray) :
    (encodeAfterCount header page).size = page.size := by
  unfold encodeAfterCount
  dsimp only
  rw [size_fold_range _ 64 14 (fun index => (rootWords header.roots)[index]!)]
  rw [size_writeU32, size_writeU32, size_writeU32, size_writeU32]
  rw [size_writeU64, size_writeU64, size_writeU32, size_writeU32, size_writeU32]

private theorem size_before_4096 : (encodeBeforeCount header4096).size = 4096 := by
  have h := size_core_4096
  rw [encodeCore_split, size_after, size_writeU32] at h
  exact h

private theorem encodeAfter_comm (header : Page0) (page : ByteArray) (value : UInt32)
    (hs : page.size = 4096) :
    encodeAfterCount header (writeU32 page 16 value) =
      writeU32 (encodeAfterCount header page) 16 value := by
  unfold encodeAfterCount
  dsimp only
  rw [pull32 page 20 header.freelistHead value hs (by decide) (by decide)]
  have s1 : (writeU32 page 20 header.freelistHead).size = 4096 := by
    rw [size_writeU32]; exact hs
  rw [pull32 _ 24 0x01020304 value s1 (by decide) (by decide)]
  have s2 : (writeU32 (writeU32 page 20 header.freelistHead) 24 0x01020304).size = 4096 := by
    rw [size_writeU32]; exact s1
  rw [pull32 _ 28 (flagBits header) value s2 (by decide) (by decide)]
  have s3 :
      (writeU32 (writeU32 (writeU32 page 20 header.freelistHead) 24 0x01020304) 28
        (flagBits header)).size = 4096 := by
    rw [size_writeU32]; exact s2
  rw [pull64 _ 32 header.schemaVersion value s3 (by decide) (by decide)]
  have s4 :
      (writeU64 (writeU32 (writeU32 (writeU32 page 20 header.freelistHead) 24 0x01020304) 28
        (flagBits header)) 32 header.schemaVersion).size = 4096 := by
    rw [size_writeU64]; exact s3
  rw [pull64 _ 40 header.userVersion value s4 (by decide) (by decide)]
  have s5 :
      (writeU64 (writeU64 (writeU32 (writeU32 (writeU32 page 20 header.freelistHead) 24
        0x01020304) 28 (flagBits header)) 32 header.schemaVersion) 40
        header.userVersion).size = 4096 := by
    rw [size_writeU64]; exact s4
  rw [pull32 _ 48 header.nextRelId value s5 (by decide) (by decide)]
  have s6 :
      (writeU32 (writeU64 (writeU64 (writeU32 (writeU32 (writeU32 page 20 header.freelistHead) 24
        0x01020304) 28 (flagBits header)) 32 header.schemaVersion) 40 header.userVersion) 48
        header.nextRelId).size = 4096 := by
    rw [size_writeU32]; exact s5
  rw [pull32 _ 52 header.nextTypeId value s6 (by decide) (by decide)]
  have s7 :
      (writeU32 (writeU32 (writeU64 (writeU64 (writeU32 (writeU32 (writeU32 page 20
        header.freelistHead) 24 0x01020304) 28 (flagBits header)) 32 header.schemaVersion) 40
        header.userVersion) 48 header.nextRelId) 52 header.nextTypeId).size = 4096 := by
    rw [size_writeU32]; exact s6
  rw [pull32 _ 56 header.nextIndexId value s7 (by decide) (by decide)]
  have s8 :
      (writeU32 (writeU32 (writeU32 (writeU64 (writeU64 (writeU32 (writeU32 (writeU32 page 20
        header.freelistHead) 24 0x01020304) 28 (flagBits header)) 32 header.schemaVersion) 40
        header.userVersion) 48 header.nextRelId) 52 header.nextTypeId) 56
        header.nextIndexId).size = 4096 := by
    rw [size_writeU32]; exact s7
  rw [pull32 _ 60 header.nextConstraintId value s8 (by decide) (by decide)]
  have s9 :
      (writeU32 (writeU32 (writeU32 (writeU32 (writeU64 (writeU64 (writeU32 (writeU32
        (writeU32 page 20 header.freelistHead) 24 0x01020304) 28 (flagBits header)) 32
        header.schemaVersion) 40 header.userVersion) 48 header.nextRelId) 52
        header.nextTypeId) 56 header.nextIndexId) 60 header.nextConstraintId).size = 4096 := by
    rw [size_writeU32]; exact s8
  exact pull_fold _ 64 14 16 (fun index => (rootWords header.roots)[index]!) value s9
    (by decide) (by decide)

private def countHeader (c : UInt32) : Page0 :=
  { header4096 with pageCount := c, walSalt := 1, nextTxnId := 2 }

private theorem encodeBefore_count (c : UInt32) :
    encodeBeforeCount (countHeader c) = encodeBeforeCount header4096 := by
  unfold encodeBeforeCount countHeader
  rfl

private theorem encodeAfter_count (c : UInt32) (page : ByteArray) :
    encodeAfterCount (countHeader c) page = encodeAfterCount header4096 page := by
  unfold encodeAfterCount countHeader
  rfl

private theorem encodeCore_count (c : UInt32) :
    encodeCore (countHeader c) = writeU32 (encodeCore header4096) 16 c := by
  rw [encodeCore_split (countHeader c), encodeCore_split header4096]
  rw [encodeBefore_count c, encodeAfter_count c]
  have hpc : (countHeader c).pageCount = c := by
    unfold countHeader
    rfl
  have hone : header4096.pageCount = 1 := by
    unfold header4096
    rfl
  rw [hpc, hone]
  have hover := writeU32_overwrite (encodeBeforeCount header4096) 16 1 c
    (by rw [size_before_4096]; decide)
  rw [← hover]
  exact encodeAfter_comm header4096 (writeU32 (encodeBeforeCount header4096) 16 1) c
    (by rw [size_writeU32]; exact size_before_4096)

private theorem size_body (c : UInt32) : (encodeBody (countHeader c)).size = 4096 := by
  rw [encodeBody_core, size_writeU64, size_writeU64, encodeCore_count, size_writeU32]
  exact size_core_4096

private theorem encodeBody_count (c : UInt32) :
    encodeBody (countHeader c) =
      writeU64 (writeU64 (writeU32 (encodeCore header4096) 16 c) 168 1) 176 2 := by
  rw [encodeBody_core, encodeCore_count]
  unfold countHeader
  rfl

private theorem get!_writeU64_out (b : ByteArray) (offset i : Nat) (value : UInt64)
    (hout : i < offset ∨ offset + 8 ≤ i) :
    (writeU64 b offset value).get! i = b.get! i := by
  unfold writeU64
  rw [get!_writeU32_out _ (offset + 4) i ((value >>> 32).toUInt32) (by omega)]
  exact get!_writeU32_out b offset i value.toUInt32 (by omega)

private theorem readU32?_writeU64_lo (b : ByteArray) (offset : Nat) (value : UInt64)
    (h : offset + 8 ≤ b.size) :
    readU32? (writeU64 b offset value) offset = some value.toUInt32 := by
  unfold writeU64
  rw [readU32?_writeU32_out (writeU32 b offset value.toUInt32) (offset + 4) offset
    ((value >>> 32).toUInt32) (by rw [size_writeU32]; omega) (Or.inl (by omega))]
  exact readU32?_writeU32 b offset value.toUInt32 (by omega)

private theorem readU32?_writeU64_hi (b : ByteArray) (offset : Nat) (value : UInt64)
    (h : offset + 8 ≤ b.size) :
    readU32? (writeU64 b offset value) (offset + 4) = some (value >>> 32).toUInt32 := by
  unfold writeU64
  exact readU32?_writeU32 (writeU32 b offset value.toUInt32) (offset + 4)
    ((value >>> 32).toUInt32) (by rw [size_writeU32]; exact h)

private theorem read_body_out (c : UInt32) (j : Nat) {v : UInt32}
    (hj : j + 4 ≤ 4096) (hout : j + 4 ≤ 16 ∨ 20 ≤ j) (hfar : j + 4 ≤ 168)
    (hread : readU32? (encodeBody header4096) j = some v) :
    readU32? (encodeBody (countHeader c)) j = some v := by
  rw [encodeBody_core]
  rw [readU32?_writeU64_out
      (writeU64 (encodeCore (countHeader c)) 168 (countHeader c).walSalt) 176 j
      (countHeader c).nextTxnId
      (by rw [size_writeU64, encodeCore_count, size_writeU32, size_core_4096]; exact hj)
      (Or.inl (by omega))]
  rw [readU32?_writeU64_out (encodeCore (countHeader c)) 168 j (countHeader c).walSalt
      (by rw [encodeCore_count, size_writeU32, size_core_4096]; exact hj)
      (Or.inl (by omega))]
  rw [encodeCore_count]
  rw [readU32?_writeU32_out (encodeCore header4096) 16 j c (by rw [size_core_4096]; exact hj) hout]
  rw [encodeBody_core] at hread
  rw [readU32?_writeU64_out (writeU64 (encodeCore header4096) 168 header4096.walSalt) 176 j
      header4096.nextTxnId
      (by rw [size_writeU64, size_core_4096]; exact hj) (Or.inl (by omega))] at hread
  rw [readU32?_writeU64_out (encodeCore header4096) 168 j header4096.walSalt
      (by rw [size_core_4096]; exact hj) (Or.inl (by omega))] at hread
  exact hread

private theorem read_count_body (c : UInt32) :
    readU32? (encodeBody (countHeader c)) 16 = some c := by
  rw [encodeBody_count]
  rw [readU32?_writeU64_out _ 176 16 2
    (by rw [size_writeU64, size_writeU32, size_core_4096]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU64_out _ 168 16 1
    (by rw [size_writeU32, size_core_4096]; decide) (Or.inl (by decide))]
  exact readU32?_writeU32 _ 16 c (by rw [size_core_4096]; decide)

private theorem read_salt_lo_count (c : UInt32) :
    readU32? (encodeBody (countHeader c)) 168 = some 1 := by
  rw [encodeBody_count]
  rw [readU32?_writeU64_out _ 176 168 2
    (by rw [size_writeU64, size_writeU32, size_core_4096]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU64_lo _ 168 1
    (by rw [size_writeU32, size_core_4096]; decide)]
  decide

private theorem read_salt_hi_count (c : UInt32) :
    readU32? (encodeBody (countHeader c)) 172 = some 0 := by
  rw [encodeBody_count]
  rw [readU32?_writeU64_out _ 176 172 2
    (by rw [size_writeU64, size_writeU32, size_core_4096]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU64_hi _ 168 1
    (by rw [size_writeU32, size_core_4096]; decide)]
  decide

private theorem read_txn_lo_count (c : UInt32) :
    readU32? (encodeBody (countHeader c)) 176 = some 2 := by
  rw [encodeBody_count]
  rw [readU32?_writeU64_lo _ 176 2
    (by rw [size_writeU64, size_writeU32, size_core_4096]; decide)]
  decide

private theorem read_txn_hi_count (c : UInt32) :
    readU32? (encodeBody (countHeader c)) 180 = some 0 := by
  rw [encodeBody_count]
  rw [readU32?_writeU64_hi _ 176 2
    (by rw [size_writeU64, size_writeU32, size_core_4096]; decide)]
  decide

private theorem get!_body_out (c : UInt32) (i : Nat) (hi : i < 16 ∨ 20 ≤ i) (hfar : i < 168) :
    (encodeBody (countHeader c)).get! i = (encodeBody header4096).get! i := by
  rw [encodeBody_core (countHeader c), encodeBody_core header4096]
  rw [get!_writeU64_out _ 176 i (countHeader c).nextTxnId (Or.inl (by omega))]
  rw [get!_writeU64_out _ 176 i header4096.nextTxnId (Or.inl (by omega))]
  rw [get!_writeU64_out _ 168 i (countHeader c).walSalt (Or.inl (by omega))]
  rw [get!_writeU64_out _ 168 i header4096.walSalt (Or.inl (by omega))]
  rw [encodeCore_count]
  rw [get!_writeU32_out _ 16 i c (by
    cases hi with
    | inl _h => exact Or.inl (by omega)
    | inr _h => exact Or.inr (by omega))]

private theorem u64_two :
    ((2 : UInt32).toUInt64 ||| ((0 : UInt32).toUInt64 <<< 32)) = 2 := by
  decide

private theorem sealed_read (sealed body : ByteArray) (hsize : sealed.size = 4096)
    (hbsize : body.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = body.get! i)
    (j : Nat) {v : UInt32} (hj : j + 4 ≤ 4096 - 8)
    (hread : readU32? body j = some v) :
    readU32? sealed j = some v := by
  have hagree := readU32?_bytes sealed body j (by rw [hsize]; omega) (by rw [hbsize]; omega) (by
    intro i _ hi2
    exact hbytes i (by omega))
  rw [hagree, hread]

private theorem encode_count (c : UInt32) (hc : (c == 0) = false) :
    Page0.encode (countHeader c) = sealPage 0 (encodeBody (countHeader c)) := by
  unfold Page0.encode
  conv =>
    enter [1, 1]
    unfold countHeader header4096
    rw [toNat_4096]
  have hall : allowedPage 4096 = true := by decide
  rw [hall, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hpc : (countHeader c).pageCount = c := by
    unfold countHeader
    rfl
  rw [hpc, hc, ite_eq_right Bool.false_ne_true]

private theorem seal_count (c : UInt32) (hc : (c == 0) = false) :
    ∃ sealed, Page0.encode (countHeader c) = .ok sealed ∧
      verify 0 sealed = .ok () ∧ sealed.size = 4096 ∧
      ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader c)).get! i := by
  rw [encode_count c hc]
  have hall : allowedPage (encodeBody (countHeader c)).size = true := by
    rw [size_body]
    decide
  rcases sealPage_verify 0 (encodeBody (countHeader c)) hall with
    ⟨sealed, hseal, hver, hsize, hbytes⟩
  rw [size_body] at hsize hbytes
  exact ⟨sealed, hseal, hver, hsize, hbytes⟩

private theorem roots_count (sealed : ByteArray) (c : UInt32) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader c)).get! i) :
    readRoots sealed = .ok ((List.replicate 14 (0 : UInt32)).toArray) := by
  unfold readRoots
  rw [readRootsGo_zero sealed 14 0 #[] (by
    intro k hk
    simp only [Nat.zero_add]
    exact sealed_read sealed (encodeBody (countHeader c)) hsize (size_body c) hbytes
      (64 + k * 4) (by omega)
      (read_body_out c (64 + k * 4) (by omega) (Or.inr (by omega)) (by omega)
        (read_root_4096 k hk)))]
  simp

private theorem words_count (sealed : ByteArray) (c : UInt32) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader c)).get! i) :
    wordsZero sealed 120 12 = .ok () :=
  wordsZero_zero sealed 120 12 (fun k hk =>
    sealed_read sealed (encodeBody (countHeader c)) hsize (size_body c) hbytes
      (120 + k * 4) (by omega)
      (read_body_out c (120 + k * 4) (by omega) (Or.inr (by omega)) (by omega)
        (read_reserved_4096 k hk)))

private theorem decode_count (sealed : ByteArray) (c : UInt32) (hc : (c == 0) = false)
    (hver : verify 0 sealed = .ok ()) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader c)).get! i) :
    Page0.decode sealed = .ok (countHeader c) := by
  have hmagic : ∀ k (hk : k < 8),
      sealed.get! k = [82, 69, 76, 83, 0, 68, 66, 1][k]'hk := by
    intro k hk
    rw [hbytes k (by omega), get!_body_out c k (Or.inl (by omega)) (by omega)]
    exact get!_magic_4096 k hk
  unfold Page0.decode
  rw [hver]
  simp only [bind, Except.bind]
  rw [sealed_read sealed _ hsize (size_body c) hbytes 24 (by decide)
    (read_body_out c 24 (by decide) (Or.inr (by decide)) (by decide) read_endian_4096)]
  dsimp only
  rw [show ((0x01020304 : UInt32) == (0x04030201 : UInt32)) = false by decide,
    ite_eq_right Bool.false_ne_true]
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [starts_rels sealed hsize hmagic, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [sealed_read sealed _ hsize (size_body c) hbytes 8 (by decide)
    (read_body_out c 8 (by decide) (Or.inl (by decide)) (by decide) read_version_4096)]
  dsimp only
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [sealed_read sealed _ hsize (size_body c) hbytes 12 (by decide)
    (read_body_out c 12 (by decide) (Or.inl (by decide)) (by decide) read_size_4096)]
  dsimp only
  rw [toNat_4096, hsize]
  rw [show (4096 != 4096 || !allowedPage 4096) = false by decide, ite_eq_right Bool.false_ne_true]
  rw [sealed_read sealed _ hsize (size_body c) hbytes 16 (by decide) (read_count_body c)]
  dsimp only
  rw [hc, ite_eq_right Bool.false_ne_true]
  rw [sealed_read sealed _ hsize (size_body c) hbytes 28 (by decide)
    (read_body_out c 28 (by decide) (Or.inr (by decide)) (by decide) read_flags_4096)]
  dsimp only
  rw [flag_unknown, ite_eq_right Bool.false_ne_true]
  rw [roots_count sealed c hsize hbytes]
  rw [words_count sealed c hsize hbytes]
  rw [sealed_read sealed _ hsize (size_body c) hbytes 20 (by decide)
    (read_body_out c 20 (by decide) (Or.inr (by decide)) (by decide) read_freelist_4096)]
  dsimp only
  rw [readU64?_pair sealed 32 0 0
    (sealed_read sealed _ hsize (size_body c) hbytes 32 (by decide)
      (read_body_out c 32 (by decide) (Or.inr (by decide)) (by decide) read_schema_lo_4096))
    (sealed_read sealed _ hsize (size_body c) hbytes 36 (by decide)
      (read_body_out c 36 (by decide) (Or.inr (by decide)) (by decide) read_schema_hi_4096)),
    u64_zero]
  dsimp only
  rw [readU64?_pair sealed 40 0 0
    (sealed_read sealed _ hsize (size_body c) hbytes 40 (by decide)
      (read_body_out c 40 (by decide) (Or.inr (by decide)) (by decide) read_user_lo_4096))
    (sealed_read sealed _ hsize (size_body c) hbytes 44 (by decide)
      (read_body_out c 44 (by decide) (Or.inr (by decide)) (by decide) read_user_hi_4096)),
    u64_zero]
  dsimp only
  rw [sealed_read sealed _ hsize (size_body c) hbytes 48 (by decide)
    (read_body_out c 48 (by decide) (Or.inr (by decide)) (by decide) read_rel_4096)]
  dsimp only
  rw [sealed_read sealed _ hsize (size_body c) hbytes 52 (by decide)
    (read_body_out c 52 (by decide) (Or.inr (by decide)) (by decide) read_type_4096)]
  dsimp only
  rw [sealed_read sealed _ hsize (size_body c) hbytes 56 (by decide)
    (read_body_out c 56 (by decide) (Or.inr (by decide)) (by decide) read_index_4096)]
  dsimp only
  rw [sealed_read sealed _ hsize (size_body c) hbytes 60 (by decide)
    (read_body_out c 60 (by decide) (Or.inr (by decide)) (by decide) read_constraint_4096)]
  dsimp only
  rw [readU64?_pair sealed 168 1 0
    (sealed_read sealed _ hsize (size_body c) hbytes 168 (by decide) (read_salt_lo_count c))
    (sealed_read sealed _ hsize (size_body c) hbytes 172 (by decide) (read_salt_hi_count c)),
    u64_one]
  dsimp only
  rw [readU64?_pair sealed 176 2 0
    (sealed_read sealed _ hsize (size_body c) hbytes 176 (by decide) (read_txn_lo_count c))
    (sealed_read sealed _ hsize (size_body c) hbytes 180 (by decide) (read_txn_hi_count c)),
    u64_two]
  dsimp only
  rw [repZero 0 (by decide), repZero 1 (by decide), repZero 2 (by decide),
    repZero 3 (by decide), repZero 4 (by decide), repZero 5 (by decide),
    repZero 6 (by decide), repZero 7 (by decide), repZero 8 (by decide),
    repZero 9 (by decide), repZero 10 (by decide), repZero 11 (by decide),
    repZero 12 (by decide), repZero 13 (by decide)]
  rw [flag_closed, flag_checkpoint]
  unfold countHeader header4096 CatalogRoots.zero
  rfl

/-- Each name and payload fits in a `u32`, and the snapshot blob fits in one `u32`. -/
structure SnapshotOk (records : List (String × List UInt8)) : Prop where
  names : ∀ name payload, (name, payload) ∈ records → name.toByteArray.size < 2 ^ 32
  payloads : ∀ name payload, (name, payload) ∈ records → payload.length < 2 ^ 32
  blob : (snapshotBlob records).size < 2 ^ 32

theorem snapshotOk_nil : SnapshotOk [] where
  names := fun _ _ h => nomatch h
  payloads := fun _ _ h => nomatch h
  blob := by
    simp [snapshotBlob, List.foldl_nil, ByteArray.size_empty]

theorem snapshot_records (records : List (String × List UInt8)) (h : SnapshotOk records) :
    ∀ name payload, (name, payload) ∈ records →
      name.toByteArray.size < 2 ^ 32 ∧ payload.length < 2 ^ 32 := by
  intro name payload hmem
  exact ⟨h.names name payload hmem, h.payloads name payload hmem⟩

private theorem size_range_set (dest : ByteArray) (pos : Nat) (src : ByteArray) (n : Nat) :
    ((List.range n).foldl (fun dest i => dest.set! (pos + i) (src.get! i)) dest).size =
      dest.size := by
  induction n generalizing dest with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ByteArray.size_set!]
    exact ih dest

private theorem size_writeAll (dest src : ByteArray) (pos : Nat) :
    (writeAll dest pos src).size = dest.size := by
  unfold writeAll
  exact size_range_set dest pos src src.size

private theorem get!_range_set (dest src : ByteArray) (pos n i : Nat)
    (hn : n ≤ src.size) (hbound : pos + n ≤ dest.size) (hi : i < dest.size) :
    ((List.range n).foldl (fun dest j => dest.set! (pos + j) (src.get! j)) dest).get! i =
      if i ≥ pos ∧ i < pos + n then src.get! (i - pos) else dest.get! i := by
  induction n generalizing dest with
  | zero =>
    rw [List.range_zero, List.foldl_nil]
    rw [ite_eq_right (by
      intro h
      omega)]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hn' : n ≤ src.size := by omega
    have hbound' : pos + n ≤ dest.size := by omega
    by_cases hhit : i = pos + n
    · rw [hhit, get!_set!_self _ _ _ (by
        rw [size_range_set]
        omega)]
      rw [ite_eq_left (by
        refine ⟨by omega, by omega⟩)]
      have : pos + n - pos = n := by omega
      rw [this]
    · rw [get!_set!_ne _ (pos + n) i _ (Ne.symm hhit), ih dest hn' hbound' hi]
      by_cases hin : i ≥ pos ∧ i < pos + (n + 1)
      · have hin' : i ≥ pos ∧ i < pos + n := by
          refine ⟨hin.1, ?_⟩
          omega
        rw [ite_eq_left hin, ite_eq_left hin']
      · have hnot : ¬ (i ≥ pos ∧ i < pos + n) := by
          intro h
          exact hin ⟨h.1, by omega⟩
        rw [ite_eq_right hin, ite_eq_right hnot]

private theorem writeAll_overwrite (dest src : ByteArray) (h : dest.size = src.size) :
    writeAll dest 0 src = src := by
  apply ByteArray.ext_getElem
  · rw [size_writeAll, h]
  · intro i hi hi'
    rw [getElem_of_get! _ i hi, getElem_of_get! _ i hi']
    have hdest : i < dest.size := by
      rw [size_writeAll] at hi
      exact hi
    have hget := get!_range_set dest src 0 src.size i (Nat.le_refl _)
      (by rw [h]; omega) hdest
    unfold writeAll
    rw [hget, Nat.zero_add]
    rw [ite_eq_left (by
      refine ⟨Nat.zero_le _, hi'⟩)]
    have : i - 0 = i := by omega
    rw [this]

private def walMagic : List UInt8 := [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01]

private def walBody (pageSize : UInt32) (salt : UInt64) : ByteArray :=
  let bytes := writeList (zeros 64) 0 walMagic
  let bytes := writeU32 bytes 8 1
  let bytes := writeU32 bytes 12 pageSize
  writeU64 bytes 16 salt

private theorem encodeWal_body (pageSize : UInt32) (salt : UInt64) :
    encodeWalHeader pageSize salt =
      writeU32 (walBody pageSize salt) 24 (crc32c (walBody pageSize salt)) := by
  unfold encodeWalHeader walBody walMagic
  rfl

private theorem size_walBody (pageSize : UInt32) (salt : UInt64) :
    (walBody pageSize salt).size = 64 := by
  unfold walBody
  rw [size_writeU64, size_writeU32, size_writeU32, size_writeList, size_zeros]

private theorem size_wal (pageSize : UInt32) (salt : UInt64) :
    (encodeWalHeader pageSize salt).size = 64 := by
  rw [encodeWal_body, size_writeU32, size_walBody]

private theorem get!_walBody_hi (pageSize : UInt32) (salt : UInt64) (i : Nat)
    (hlo : 24 ≤ i) (hhi : i < 64) : (walBody pageSize salt).get! i = 0 := by
  unfold walBody walMagic
  rw [get!_writeU64_out _ 16 i salt (Or.inr (by omega))]
  rw [get!_writeU32_out _ 12 i pageSize (Or.inr (by omega))]
  rw [get!_writeU32_out _ 8 i 1 (Or.inr (by omega))]
  rw [get!_writeList_out _ 0 [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01] i
    (Or.inr (by
      have hlen : [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01].length = 8 := by decide
      omega))]
  exact get!_zeros 64 i hhi

private theorem wal_crc_clear (pageSize : UInt32) (salt : UInt64) :
    writeU32 (encodeWalHeader pageSize salt) 24 0 = walBody pageSize salt := by
  rw [encodeWal_body, writeU32_overwrite _ 24 _ 0 (by rw [size_walBody]; decide)]
  exact writeU32_zero _ 24 (by rw [size_walBody]; decide)
    (fun i hlo hhi => get!_walBody_hi pageSize salt i hlo (by omega))

private theorem read_wal_version (pageSize : UInt32) (salt : UInt64) :
    readU32? (encodeWalHeader pageSize salt) 8 = some 1 := by
  rw [encodeWal_body]
  rw [readU32?_writeU32_out _ 24 8 _ (by rw [size_walBody]; decide) (Or.inl (by decide))]
  unfold walBody
  rw [readU32?_writeU64_out _ 16 8 salt (by rw [size_writeU32, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 12 8 pageSize
    (by rw [size_writeU32, size_writeList, size_zeros]; decide) (Or.inl (by decide))]
  exact readU32?_writeU32 _ 8 1 (by rw [size_writeList, size_zeros]; decide)

private theorem read_wal_page (pageSize : UInt32) (salt : UInt64) :
    readU32? (encodeWalHeader pageSize salt) 12 = some pageSize := by
  rw [encodeWal_body]
  rw [readU32?_writeU32_out _ 24 12 _ (by rw [size_walBody]; decide) (Or.inl (by decide))]
  unfold walBody
  rw [readU32?_writeU64_out _ 16 12 salt
    (by rw [size_writeU32, size_writeU32, size_writeList, size_zeros]; decide) (Or.inl (by decide))]
  exact readU32?_writeU32 _ 12 pageSize (by rw [size_writeU32, size_writeList, size_zeros]; decide)

private theorem read_wal_salt_lo (pageSize : UInt32) (salt : UInt64) :
    readU32? (encodeWalHeader pageSize salt) 16 = some salt.toUInt32 := by
  rw [encodeWal_body]
  rw [readU32?_writeU32_out _ 24 16 _ (by rw [size_walBody]; decide) (Or.inl (by decide))]
  unfold walBody
  exact readU32?_writeU64_lo _ 16 salt (by rw [size_writeU32, size_writeU32, size_writeList, size_zeros]; decide)

private theorem read_wal_salt_hi (pageSize : UInt32) (salt : UInt64) :
    readU32? (encodeWalHeader pageSize salt) 20 = some (salt >>> 32).toUInt32 := by
  rw [encodeWal_body]
  rw [readU32?_writeU32_out _ 24 20 _ (by rw [size_walBody]; decide) (Or.inl (by decide))]
  unfold walBody
  exact readU32?_writeU64_hi _ 16 salt (by rw [size_writeU32, size_writeU32, size_writeList, size_zeros]; decide)

private theorem u64_parts (value : UInt64) :
    (value.toUInt32.toUInt64 ||| ((value >>> 32).toUInt32.toUInt64 <<< 32)) = value := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  have h32 : (32 : UInt64).toNat = 32 := UInt64.toNat_ofNat_of_lt (by decide)
  simp only [h32]
  have hdiv : (32 : Nat) % 64 = 32 := by decide
  simp only [hdiv]
  have hhi : value.toNat >>> 32 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by
      have := value.toNat_lt
      simpa [Nat.pow_add] using this)
  rw [Nat.mod_eq_of_lt hhi]
  have hshift : (value.toNat >>> 32) <<< 32 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := value.toNat_lt
    have hmul : 2 ^ 32 * (value.toNat / 2 ^ 32) ≤ value.toNat := Nat.mul_div_le _ _
    omega
  rw [Nat.mod_eq_of_lt hshift]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.or_comm, Nat.mul_comm]
  have hlo : value.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [← Nat.two_pow_add_eq_or_of_lt hlo, Nat.add_comm]
  exact Nat.mod_add_div value.toNat (2 ^ 32)

private theorem read_wal_salt (pageSize : UInt32) (salt : UInt64) :
    readU64? (encodeWalHeader pageSize salt) 16 = some salt := by
  rw [readU64?_pair _ 16 salt.toUInt32 (salt >>> 32).toUInt32
    (read_wal_salt_lo pageSize salt) (read_wal_salt_hi pageSize salt), u64_parts]

private theorem read_wal_crc (pageSize : UInt32) (salt : UInt64) :
    readU32? (encodeWalHeader pageSize salt) 24 = some (crc32c (walBody pageSize salt)) := by
  rw [encodeWal_body]
  exact readU32?_writeU32 _ 24 _ (by rw [size_walBody]; decide)

private theorem get!_wal_magic (pageSize : UInt32) (salt : UInt64) (k : Nat) (hk : k < 8) :
    (encodeWalHeader pageSize salt).get! k = walMagic[k]'hk := by
  rw [encodeWal_body]
  rw [get!_writeU32_out _ 24 k _ (Or.inl (by omega))]
  unfold walBody walMagic
  rw [get!_writeU64_out _ 16 k salt (Or.inl (by omega))]
  rw [get!_writeU32_out _ 12 k pageSize (Or.inl (by omega))]
  rw [get!_writeU32_out _ 8 k 1 (Or.inl (by omega))]
  conv =>
    lhs
    rw [← Nat.zero_add k]
  exact get!_writeList_at (zeros 64) 0 [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01] k hk
    (by rw [size_zeros]; decide)

private theorem starts_wal (pageSize : UInt32) (salt : UInt64) :
    startsWith (encodeWalHeader pageSize salt)
      [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01] = true := by
  unfold startsWith
  have hle : [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01].length ≤
      (encodeWalHeader pageSize salt).size := by
    rw [size_wal]
    decide
  have hget : ∀ k (hk : k < 8), (encodeWalHeader pageSize salt).get! k =
      [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01][k]'hk := by
    intro k hk
    rw [get!_wal_magic pageSize salt k hk]
    unfold walMagic
    rfl
  conv =>
    enter [1, 1]
    tactic => exact decide_eq_true hle
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  decide

private theorem wal_reserved (pageSize : UInt32) (salt : UInt64) :
    (List.range 36).all (fun i => (encodeWalHeader pageSize salt).get! (28 + i) == 0) = true := by
  have hget : ∀ i, i < 36 → (encodeWalHeader pageSize salt).get! (28 + i) = 0 := by
    intro i hi
    rw [encodeWal_body, get!_writeU32_out _ 24 (28 + i) _ (Or.inr (by omega))]
    exact get!_walBody_hi pageSize salt (28 + i) (by omega) (by omega)
  suffices ∀ n, n ≤ 36 → (List.range n).all (fun i =>
      (encodeWalHeader pageSize salt).get! (28 + i) == 0) = true from
    this 36 (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.all_append, ih (by omega)]
    simp [hget n (by omega)]

private theorem scan_wal (salt : UInt64) :
    scan (encodeWalHeader 4096 salt) = .ok {
      header := { pageSize := 4096, salt, headerCrc := crc32c (walBody 4096 salt) }
      frames := [] } := by
  unfold scan
  rw [size_wal]
  rw [ite_eq_right (by decide : ¬ ((64 : Nat) < 64))]
  rw [starts_wal 4096 salt, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [read_wal_version]
  dsimp only
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [read_wal_page]
  dsimp only
  rw [toNat_4096]
  rw [show (!allowedPage 4096) = false by decide]
  rw [ite_eq_right Bool.false_ne_true]
  rw [read_wal_salt, read_wal_crc]
  dsimp only
  have hex : (encodeWalHeader 4096 salt).extract 0 64 = encodeWalHeader 4096 salt := by
    rw [← size_wal 4096 salt]
    exact ByteArray.extract_zero_size
  rw [hex, wal_crc_clear, bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [wal_reserved, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [show (64 : Nat) = 63 + 1 by decide, scanFrames.eq_2, size_wal]
  rw [ite_eq_left (by decide : 63 + 1 + 32 > 64)]
  rfl

private def frameMagic : List UInt8 := [0x52, 0x4C, 0x46, 0x52]

private def frameBody (spec : FrameSpec) : ByteArray :=
  let header := writeList (zeros 32) 0 frameMagic
  let header := writeU32 header 8 spec.pageId
  let header := writeU64 header 12 spec.txnId
  let header := writeU32 header 20 spec.flags
  writeU32 header 24 spec.pageCount

private theorem size_frameBody (spec : FrameSpec) : (frameBody spec).size = 32 := by
  unfold frameBody
  rw [size_writeU32, size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]

private theorem read_frame_pageId (spec : FrameSpec) :
    readU32? (frameBody spec) 8 = some spec.pageId := by
  unfold frameBody
  rw [readU32?_writeU32_out _ 24 8 _ (by
    rw [size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 20 8 _ (by
    rw [size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU64_out _ 12 8 _ (by
    rw [size_writeU32, size_writeList, size_zeros]; decide) (Or.inl (by decide))]
  exact readU32?_writeU32 _ 8 spec.pageId (by rw [size_writeList, size_zeros]; decide)

private theorem read_frame_flags (spec : FrameSpec) :
    readU32? (frameBody spec) 20 = some spec.flags := by
  unfold frameBody
  rw [readU32?_writeU32_out _ 24 20 _ (by
    rw [size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  exact readU32?_writeU32 _ 20 spec.flags (by
    rw [size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)

private theorem read_frame_count (spec : FrameSpec) :
    readU32? (frameBody spec) 24 = some spec.pageCount := by
  unfold frameBody
  exact readU32?_writeU32 _ 24 spec.pageCount (by
    rw [size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)

private theorem read_frame_txn_lo (spec : FrameSpec) :
    readU32? (frameBody spec) 12 = some spec.txnId.toUInt32 := by
  unfold frameBody
  rw [readU32?_writeU32_out _ 24 12 _ (by
    rw [size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 20 12 _ (by
    rw [size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  exact readU32?_writeU64_lo _ 12 spec.txnId (by
    rw [size_writeU32, size_writeList, size_zeros]; decide)

private theorem read_frame_txn_hi (spec : FrameSpec) :
    readU32? (frameBody spec) 16 = some (spec.txnId >>> 32).toUInt32 := by
  unfold frameBody
  rw [readU32?_writeU32_out _ 24 16 _ (by
    rw [size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  rw [readU32?_writeU32_out _ 20 16 _ (by
    rw [size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inl (by decide))]
  exact readU32?_writeU64_hi _ 12 spec.txnId (by
    rw [size_writeU32, size_writeList, size_zeros]; decide)

private theorem read_frame_txn (spec : FrameSpec) :
    readU64? (frameBody spec) 12 = some spec.txnId := by
  rw [readU64?_pair _ 12 spec.txnId.toUInt32 (spec.txnId >>> 32).toUInt32
    (read_frame_txn_lo spec) (read_frame_txn_hi spec), u64_parts]

private theorem read_frame_reserved (spec : FrameSpec) :
    readU32? (frameBody spec) 28 = some 0 := by
  unfold frameBody
  rw [readU32?_writeU32_out _ 24 28 _ (by
    rw [size_writeU32, size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inr (by decide))]
  rw [readU32?_writeU32_out _ 20 28 _ (by
    rw [size_writeU64, size_writeU32, size_writeList, size_zeros]; decide)
    (Or.inr (by decide))]
  rw [readU32?_writeU64_out _ 12 28 _ (by
    rw [size_writeU32, size_writeList, size_zeros]; decide) (Or.inr (by decide))]
  rw [readU32?_writeU32_out _ 8 28 _ (by
    rw [size_writeList, size_zeros]; decide) (Or.inr (by decide))]
  rw [readU32?_writeList_out (zeros 32) 0 28 frameMagic (by rw [size_zeros]; decide)
    (Or.inr (by
      have hlen : frameMagic.length = 4 := by unfold frameMagic; decide
      rw [hlen]
      decide))]
  exact readU32?_zeros 32 28 (by decide)

private theorem get!_frameBody_gap (spec : FrameSpec) (i : Nat) (hlo : 4 ≤ i) (hhi : i < 8) :
    (frameBody spec).get! i = 0 := by
  unfold frameBody
  rw [get!_writeU32_out _ 24 i _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 20 i _ (Or.inl (by omega))]
  rw [get!_writeU64_out _ 12 i _ (Or.inl (by omega))]
  rw [get!_writeU32_out _ 8 i _ (Or.inl (by omega))]
  rw [get!_writeList_out _ 0 frameMagic i (Or.inr (by
    have hlen : frameMagic.length = 4 := by unfold frameMagic; decide
    rw [hlen]
    omega))]
  exact get!_zeros 32 i (by omega)

private theorem frame_crc_clear (spec : FrameSpec) (chain : UInt32) :
    writeU32 (writeU32 (frameBody spec) 4 chain) 4 0 = frameBody spec := by
  rw [writeU32_overwrite _ 4 chain 0 (by rw [size_frameBody]; decide)]
  exact writeU32_zero _ 4 (by rw [size_frameBody]; decide)
    (fun i hlo hhi => get!_frameBody_gap spec i hlo (by omega))

private theorem read_frame_chain (spec : FrameSpec) (chain : UInt32) :
    readU32? (writeU32 (frameBody spec) 4 chain) 4 = some chain := by
  exact readU32?_writeU32 _ 4 chain (by rw [size_frameBody]; decide)

private theorem encodeFrame_page (prev pageId pageCount : UInt32) (txnId : UInt64)
    (image : ByteArray) (hsize : image.size = 4096) :
    encodeFrame prev { pageId, txnId, flags := pageFlag, pageCount } image =
      .ok (
        writeU32 (frameBody { pageId, txnId, flags := pageFlag, pageCount }) 4
            (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)
          ++ image,
        frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image) := by
  unfold encodeFrame
  rw [hsize]
  have h1 : (pageFlag == pageFlag && !allowedPage 4096) = false := by decide
  rw [h1, ite_eq_right Bool.false_ne_true]
  have h2 : (pageFlag != pageFlag && 4096 != 0) = false := by decide
  rw [h2, ite_eq_right Bool.false_ne_true]
  have h3 :
      (pageFlag != pageFlag && pageFlag != commitFlag && pageFlag != checkpointFlag) = false := by
    decide
  rw [h3, ite_eq_right Bool.false_ne_true]
  unfold frameBody frameMagic
  rfl

private theorem encodeFrame_commit (prev pageId pageCount : UInt32) (txnId : UInt64) :
    encodeFrame prev { pageId, txnId, flags := commitFlag, pageCount } ByteArray.empty =
      .ok (
        writeU32 (frameBody { pageId, txnId, flags := commitFlag, pageCount }) 4
            (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount })
              ByteArray.empty)
          ++ ByteArray.empty,
        frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount })
          ByteArray.empty) := by
  unfold encodeFrame
  rw [ByteArray.size_empty]
  have h1 : (commitFlag == pageFlag && !allowedPage 0) = false := by decide
  rw [h1, ite_eq_right Bool.false_ne_true]
  have h2 : (commitFlag != pageFlag && 0 != 0) = false := by decide
  rw [h2, ite_eq_right Bool.false_ne_true]
  have h3 :
      (commitFlag != pageFlag && commitFlag != commitFlag &&
        commitFlag != checkpointFlag) = false := by
    decide
  rw [h3, ite_eq_right Bool.false_ne_true]
  unfold frameBody frameMagic
  rfl

private theorem check_pad (pageSize : Nat) :
    checkPages #[ByteArray.empty] pageSize = .ok () := by
  unfold checkPages
  have hsz : (#[ByteArray.empty] : Array ByteArray).size = 1 := by simp
  rw [hsz, show (1 : Nat) = 0 + 1 by decide, checkGo.eq_2, hsz]
  rw [ite_eq_left (by decide : (1 : Nat) ≥ 1)]
  rfl

private theorem snapshotPages_empty (pageSize : Nat) :
    snapshotPages ByteArray.empty pageSize = .ok #[] := by
  unfold snapshotPages
  rw [ByteArray.size_empty, snapshotGo.eq_2, ByteArray.size_empty]
  rw [ite_eq_left (by decide : (0 : Nat) ≥ 0)]
  rfl

private theorem openWal_empty (pageSize : UInt32) (salt : UInt64) :
    openWal ByteArray.empty pageSize salt =
      .ok (encodeWalHeader pageSize salt,
        storedHeaderCrc (encodeWalHeader pageSize salt)) := by
  unfold openWal
  have h0 : (ByteArray.empty.size == 0) = true := by
    simp [ByteArray.size_empty]
  rw [h0, ite_eq_left rfl]
  rfl

private theorem page0_count (sealed : ByteArray) (c : UInt32) (hsize : sealed.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader c)).get! i)
    (hdec : Page0.decode sealed = .ok (countHeader c)) :
    page0Of sealed = .ok (countHeader c) := by
  unfold page0Of
  rw [sealed_read sealed (encodeBody (countHeader c)) hsize (size_body c) hbytes 12 (by decide)
    (read_body_out c 12 (by decide) (Or.inl (by decide)) (by decide) read_size_4096)]
  dsimp only
  rw [toNat_4096, hsize]
  rw [show (!allowedPage 4096 || 4096 < 4096) = false by decide,
    ite_eq_right Bool.false_ne_true]
  have hex : sealed.extract 0 4096 = sealed := by
    rw [← hsize]
    exact ByteArray.extract_zero_size
  rw [hex, hdec]

private theorem overlay_page (main page : ByteArray) (hmain : main.size = 4096)
    (hpage : page.size = 4096) : overlay main page 0 4096 = page := by
  unfold overlay
  rw [hmain]
  dsimp only
  rw [ite_eq_left (by decide : (4096 : Nat) ≥ 4096)]
  exact writeAll_overwrite main page (hmain.trans hpage.symm)

private theorem append_one (wal : ByteArray) (prev : UInt32) (page0 : ByteArray)
    (txnId : UInt64) (hpage : page0.size = 4096) :
    appendPages wal prev page0 #[ByteArray.empty] txnId =
      .ok (wal ++
          (writeU32 (frameBody { pageId := 0, txnId, flags := pageFlag, pageCount := 1 }) 4
              (frameCrc prev
                (frameBody { pageId := 0, txnId, flags := pageFlag, pageCount := 1 }) page0)
            ++ page0),
        frameCrc prev (frameBody { pageId := 0, txnId, flags := pageFlag, pageCount := 1 })
          page0) := by
  unfold appendPages
  have hsz : (#[ByteArray.empty] : Array ByteArray).size = 1 := by simp
  rw [hsz, show (1 : Nat) = 0 + 1 by decide, appendGo.eq_2, hsz]
  rw [ite_eq_right (by decide : ¬ ((0 : Nat) ≥ 1))]
  have hz : ((0 : Nat) == 0) = true := by decide
  rw [hz, ite_eq_left rfl]
  dsimp only
  have hzero : Nat.toUInt32 0 = 0 := by decide
  have hone : (1 : Nat).toUInt32 = 1 := by decide
  rw [hzero, hone, encodeFrame_page prev 0 1 txnId page0 hpage, bind_ok]
  dsimp only
  rw [appendGo.eq_1]
  rfl

private theorem commitSnapshot_blank_nil :
    ∃ sealed, sealPage 0 (encodeBody header4096) = .ok sealed ∧
      commitSnapshot blank [] =
        commit { main := sealed, wal := ByteArray.empty } #[ByteArray.empty] 1 := by
  rcases seal_header with ⟨sealed, hseal, hver, hsize, hbytes⟩
  refine ⟨sealed, hseal, ?_⟩
  have hblank := blank_sealed sealed hseal
  have hdec := decode_sealed sealed hver hsize hbytes
  have hpage := page0_sealed sealed hsize hbytes hdec
  unfold commitSnapshot
  rw [hblank, hpage, bind_ok]
  dsimp only [header4096]
  rw [toNat_4096]
  rw [ite_eq_right (by decide : ¬ ((4096 : Nat) ≤ 12))]
  unfold snapshotBlob
  rw [List.foldl_nil, snapshotPages_empty, bind_ok, Array.foldl_empty]

private theorem commit_empty (sealed0 sealed : ByteArray)
    (hsize0 : sealed0.size = 4096) (hpage : page0Of sealed0 = .ok header4096)
    (henc : Page0.encode (countHeader 1) = .ok sealed) (hsealed : sealed.size = 4096) :
    commit { main := sealed0, wal := ByteArray.empty } #[ByteArray.empty] 1 =
      .ok {
        main := sealed
        wal := encodeWalHeader 4096 1
          ++ (writeU32 (frameBody { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }) 4
              (frameCrc (storedHeaderCrc (encodeWalHeader 4096 1))
                (frameBody { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }) sealed)
            ++ sealed)
          ++ (writeU32
              (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := 1 }) 4
              (frameCrc
                (frameCrc (storedHeaderCrc (encodeWalHeader 4096 1))
                  (frameBody { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }) sealed)
                (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := 1 })
                ByteArray.empty)
            ++ ByteArray.empty) } := by
  unfold commit
  have hsz : (#[ByteArray.empty] : Array ByteArray).size = 1 := by simp
  rw [hsz]
  have hempty : ((1 : Nat) == 0) = false := by decide
  rw [hempty, ite_eq_right Bool.false_ne_true]
  have hov : (((1 : UInt64) + 1) == 0) = false := by decide
  rw [hov, ite_eq_right Bool.false_ne_true]
  rw [hpage, bind_ok]
  have hps : header4096.pageSize = 4096 := by
    unfold header4096
    rfl
  rw [hps, toNat_4096, hsize0]
  dsimp only
  have hmod : (4096 % 4096 != 0) = false := by decide
  rw [hmod, ite_eq_right Bool.false_ne_true]
  rw [check_pad, bind_ok]
  have hsalt : (header4096.walSalt == 0) = true := by
    unfold header4096
    decide
  rw [hsalt, ite_eq_left rfl]
  have hone : (1 : Nat).toUInt32 = 1 := by decide
  have htxn : ((1 : UInt64) + 1) = 2 := by decide
  have hstamp :
      Page0.mk 4096 1 header4096.freelistHead header4096.cleanlyClosed false
        header4096.schemaVersion header4096.userVersion header4096.nextRelId
        header4096.nextTypeId header4096.nextIndexId header4096.nextConstraintId
        header4096.roots 1 2 = countHeader 1 := by
    unfold countHeader header4096
    rfl
  rw [hone, htxn, hstamp, henc, bind_ok]
  rw [openWal_empty, bind_ok]
  rw [append_one _ _ sealed 1 hsealed, bind_ok]
  rw [encodeFrame_commit, bind_ok]
  have hmain : overlay sealed0 sealed 0 4096 = sealed :=
    overlay_page sealed0 sealed hsize0 hsealed
  rw [hmain]
  dsimp only
  rfl

private theorem readU64?_append_left (a b : ByteArray) (j : Nat) (hj : j + 8 ≤ a.size) :
    readU64? (a ++ b) j = readU64? a j := by
  unfold readU64?
  rw [readU32?_append_left a b j (by omega), readU32?_append_left a b (j + 4) (by omega)]

private theorem starts_wal_append (salt : UInt64) (rest : ByteArray) :
    startsWith (encodeWalHeader 4096 salt ++ rest)
      [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01] = true := by
  unfold startsWith
  have hlen : [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01].length = 8 := by decide
  have hle : [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01].length ≤
      (encodeWalHeader 4096 salt ++ rest).size := by
    rw [ByteArray.size_append, size_wal, hlen]
    omega
  have hget : ∀ k (hk : k < 8), (encodeWalHeader 4096 salt ++ rest).get! k =
      [0x52, 0x45, 0x4C, 0x53, 0x57, 0x41, 0x4C, 0x01][k]'hk := by
    intro k hk
    rw [get!_append_left _ _ k (by rw [size_wal]; omega), get!_wal_magic 4096 salt k hk]
    unfold walMagic
    rfl
  conv =>
    enter [1, 1]
    tactic => exact decide_eq_true hle
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  decide

private theorem wal_reserved_append (salt : UInt64) (rest : ByteArray) :
    (List.range 36).all (fun i =>
      (encodeWalHeader 4096 salt ++ rest).get! (28 + i) == 0) = true := by
  have hget : ∀ i, i < 36 → (encodeWalHeader 4096 salt ++ rest).get! (28 + i) = 0 := by
    intro i hi
    rw [get!_append_left _ _ _ (by rw [size_wal]; omega)]
    rw [encodeWal_body, get!_writeU32_out _ 24 (28 + i) _ (Or.inr (by omega))]
    exact get!_walBody_hi 4096 salt (28 + i) (by omega) (by omega)
  suffices ∀ n, n ≤ 36 → (List.range n).all (fun i =>
      (encodeWalHeader 4096 salt ++ rest).get! (28 + i) == 0) = true from
    this 36 (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.all_append, ih (by omega)]
    simp [hget n (by omega)]

private theorem scan_prefix (salt : UInt64) (rest : ByteArray) :
    scan (encodeWalHeader 4096 salt ++ rest) = .ok {
      header := { pageSize := 4096, salt, headerCrc := crc32c (walBody 4096 salt) }
      frames := scanFrames (encodeWalHeader 4096 salt ++ rest).size 4096
        (encodeWalHeader 4096 salt ++ rest) 64 (crc32c (walBody 4096 salt)) [] } := by
  unfold scan
  rw [ByteArray.size_append, size_wal]
  rw [ite_eq_right (by omega : ¬ (64 + rest.size < 64))]
  rw [starts_wal_append salt rest, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [readU32?_append_left _ _ 8 (by rw [size_wal]; decide), read_wal_version]
  dsimp only
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [readU32?_append_left _ _ 12 (by rw [size_wal]; decide), read_wal_page]
  dsimp only
  rw [toNat_4096]
  rw [show (!allowedPage 4096) = false by decide]
  rw [ite_eq_right Bool.false_ne_true]
  rw [readU64?_append_left _ _ 16 (by rw [size_wal]; decide), read_wal_salt]
  rw [readU32?_append_left _ _ 24 (by rw [size_wal]; decide), read_wal_crc]
  dsimp only
  have hex : (encodeWalHeader 4096 salt ++ rest).extract 0 64 = encodeWalHeader 4096 salt := by
    exact ByteArray.extract_append_eq_left (hi := (size_wal 4096 salt).symm)
  rw [hex, wal_crc_clear, bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [wal_reserved_append salt rest, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rfl

private theorem extract_take (a b : ByteArray) (n : Nat) (hn : n ≤ a.size) :
    (a ++ b).extract 0 n = a.extract 0 n := by
  rw [ByteArray.extract_append]
  have hempty : b.extract (0 - a.size) (n - a.size) = ByteArray.empty := by
    rw [show 0 - a.size = 0 by omega, show n - a.size = 0 by omega]
    rw [ByteArray.extract_eq_empty_iff]
    omega
  rw [hempty, ByteArray.append_empty]

private theorem extract_after (a b : ByteArray) (n : Nat) :
    (a ++ b).extract a.size (a.size + n) = b.extract 0 n :=
  ByteArray.extract_append_size_add (i := 0) (j := n)

private theorem readU64?_writeU32_out (b : ByteArray) (offset j : Nat) (value : UInt32)
    (hj : j + 8 ≤ b.size) (hout : j + 8 ≤ offset ∨ offset + 4 ≤ j) :
    readU64? (writeU32 b offset value) j = readU64? b j := by
  unfold readU64?
  rw [readU32?_writeU32_out b offset j value (by omega) (by
    cases hout with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega))]
  rw [readU32?_writeU32_out b offset (j + 4) value (by omega) (by
    cases hout with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega))]

private theorem read_stamped_flags (spec : FrameSpec) (chain : UInt32) :
    readU32? (writeU32 (frameBody spec) 4 chain) 20 = some spec.flags := by
  rw [readU32?_writeU32_out (frameBody spec) 4 20 chain
    (by rw [size_frameBody]; decide) (Or.inr (by decide))]
  exact read_frame_flags spec

private theorem read_stamped_reserved (spec : FrameSpec) (chain : UInt32) :
    readU32? (writeU32 (frameBody spec) 4 chain) 28 = some 0 := by
  rw [readU32?_writeU32_out (frameBody spec) 4 28 chain
    (by rw [size_frameBody]; decide) (Or.inr (by decide))]
  exact read_frame_reserved spec

private theorem read_stamped_pageId (spec : FrameSpec) (chain : UInt32) :
    readU32? (writeU32 (frameBody spec) 4 chain) 8 = some spec.pageId := by
  rw [readU32?_writeU32_out (frameBody spec) 4 8 chain
    (by rw [size_frameBody]; decide) (Or.inr (by decide))]
  exact read_frame_pageId spec

private theorem read_stamped_count (spec : FrameSpec) (chain : UInt32) :
    readU32? (writeU32 (frameBody spec) 4 chain) 24 = some spec.pageCount := by
  rw [readU32?_writeU32_out (frameBody spec) 4 24 chain
    (by rw [size_frameBody]; decide) (Or.inr (by decide))]
  exact read_frame_count spec

private theorem read_stamped_txn (spec : FrameSpec) (chain : UInt32) :
    readU64? (writeU32 (frameBody spec) 4 chain) 12 = some spec.txnId := by
  rw [readU64?_writeU32_out (frameBody spec) 4 12 chain
    (by rw [size_frameBody]; decide) (Or.inr (by decide))]
  exact read_frame_txn spec

private theorem read_stamped_chain (spec : FrameSpec) (chain : UInt32) :
    readU32? (writeU32 (frameBody spec) 4 chain) 4 = some chain :=
  read_frame_chain spec chain

private theorem headerCrc_stored (salt : UInt64) :
    storedHeaderCrc (encodeWalHeader 4096 salt) = crc32c (walBody 4096 salt) := by
  unfold storedHeaderCrc
  rw [read_wal_crc]
  rfl

private abbrev pageFrameSpec : FrameSpec :=
  { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }

private abbrev commitFrameSpec : FrameSpec :=
  { pageId := 0, txnId := 1, flags := commitFlag, pageCount := 1 }

private def emptyPageChain (sealed : ByteArray) : UInt32 :=
  frameCrc (storedHeaderCrc (encodeWalHeader 4096 1)) (frameBody pageFrameSpec) sealed

private def emptyCommitChain (sealed : ByteArray) : UInt32 :=
  frameCrc (emptyPageChain sealed) (frameBody commitFrameSpec) ByteArray.empty

/-- WAL of `commit` on a blank file with one pad page and an empty snapshot. -/
private def emptyCommitWal (sealed : ByteArray) : ByteArray :=
  encodeWalHeader 4096 1 ++
    ((writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) ++ sealed) ++
      (writeU32 (frameBody commitFrameSpec) 4 (emptyCommitChain sealed) ++ ByteArray.empty))

private theorem size_emptyCommitWal (sealed : ByteArray) (h : sealed.size = 4096) :
    (emptyCommitWal sealed).size = 4224 := by
  unfold emptyCommitWal
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_append, ByteArray.size_empty, size_wal, size_writeU32,
    size_frameBody, h, size_writeU32, size_frameBody]

private theorem empty_page_header (sealed : ByteArray) (_h : sealed.size = 4096) :
    (emptyCommitWal sealed).extract 64 96 =
      writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) := by
  unfold emptyCommitWal
  rw [show (64 : Nat) = (encodeWalHeader 4096 1).size by rw [size_wal],
    show (96 : Nat) = (encodeWalHeader 4096 1).size + 32 by rw [size_wal]]
  rw [extract_after]
  rw [extract_take _ _ 32 (by
    rw [ByteArray.size_append, size_writeU32, size_frameBody]
    omega)]
  rw [extract_take _ _ 32 (by rw [size_writeU32, size_frameBody]; decide)]
  have hsz : (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed)).size = 32 := by
    rw [size_writeU32, size_frameBody]
  rw [← hsz]
  exact ByteArray.extract_zero_size

private theorem empty_page_image (sealed : ByteArray) (h : sealed.size = 4096) :
    (emptyCommitWal sealed).extract 96 4192 = sealed := by
  unfold emptyCommitWal
  rw [show (96 : Nat) = (encodeWalHeader 4096 1).size + 32 by rw [size_wal],
    show (4192 : Nat) = (encodeWalHeader 4096 1).size + 4128 by rw [size_wal]]
  rw [ByteArray.extract_append_size_add]
  have hmid : (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) ++ sealed).size = 4128 := by
    rw [ByteArray.size_append, size_writeU32, size_frameBody, h]
  rw [ByteArray.extract_append, hmid]
  have hempty :
      (writeU32 (frameBody commitFrameSpec) 4 (emptyCommitChain sealed) ++ ByteArray.empty).extract
        0 0 = ByteArray.empty := by
    rw [ByteArray.extract_eq_empty_iff]
    omega
  rw [hempty, ByteArray.append_empty]
  rw [show (32 : Nat) =
        (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed)).size + 0 by
      rw [size_writeU32, size_frameBody],
    show (4128 : Nat) =
        (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed)).size + 4096 by
      rw [size_writeU32, size_frameBody]]
  rw [ByteArray.extract_append_size_add]
  rw [← h]
  exact ByteArray.extract_zero_size

private theorem empty_commit_header (sealed : ByteArray) (h : sealed.size = 4096) :
    (emptyCommitWal sealed).extract 4192 4224 =
      writeU32 (frameBody commitFrameSpec) 4 (emptyCommitChain sealed) := by
  unfold emptyCommitWal
  rw [show (4192 : Nat) = (encodeWalHeader 4096 1).size + 4128 by rw [size_wal],
    show (4224 : Nat) = (encodeWalHeader 4096 1).size + 4160 by rw [size_wal]]
  rw [ByteArray.extract_append_size_add]
  have hmid : (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) ++ sealed).size = 4128 := by
    rw [ByteArray.size_append, size_writeU32, size_frameBody, h]
  rw [show (4128 : Nat) =
        (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) ++ sealed).size by rw [hmid],
    show (4160 : Nat) =
        (writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) ++ sealed).size + 32 by
      rw [hmid]]
  rw [extract_after]
  rw [extract_take _ _ 32 (by rw [size_writeU32, size_frameBody]; decide)]
  have hsz : (writeU32 (frameBody commitFrameSpec) 4 (emptyCommitChain sealed)).size = 32 := by
    rw [size_writeU32, size_frameBody]
  rw [← hsz]
  exact ByteArray.extract_zero_size

private theorem empty_extract_nil (sealed : ByteArray) (h : sealed.size = 4096) :
    (emptyCommitWal sealed).extract 4224 4224 = ByteArray.empty := by
  rw [ByteArray.extract_eq_empty_iff, size_emptyCommitWal sealed h]
  decide

private def emptyPageFrame (sealed : ByteArray) : Frame where
  offset := 64
  pageId := 0
  txnId := 1
  flags := pageFlag
  pageCount := 1
  image := sealed
  chain := emptyPageChain sealed

private def emptyCommitFrame (sealed : ByteArray) : Frame where
  offset := 4192
  pageId := 0
  txnId := 1
  flags := commitFlag
  pageCount := 1
  image := ByteArray.empty
  chain := emptyCommitChain sealed

private theorem scan_empty (sealed : ByteArray) (hsealed : sealed.size = 4096) :
    scan (emptyCommitWal sealed) = .ok {
      header := { pageSize := 4096, salt := 1, headerCrc := crc32c (walBody 4096 1) }
      frames := [emptyPageFrame sealed, emptyCommitFrame sealed] } := by
  unfold emptyCommitWal
  rw [scan_prefix]
  have hsize : (emptyCommitWal sealed).size = 4224 := size_emptyCommitWal sealed hsealed
  unfold emptyCommitWal at hsize
  rw [show (encodeWalHeader 4096 1 ++
      ((writeU32 (frameBody pageFrameSpec) 4 (emptyPageChain sealed) ++ sealed) ++
        (writeU32 (frameBody commitFrameSpec) 4 (emptyCommitChain sealed) ++
          ByteArray.empty))).size = 4223 + 1 by rw [hsize]]
  rw [scanFrames.eq_2]
  rw [hsize]
  rw [ite_eq_right (by decide : ¬ ((64 : Nat) + 32 > 4224))]
  have hraw := empty_page_header sealed hsealed
  unfold emptyCommitWal at hraw
  rw [hraw]
  dsimp only
  rw [read_stamped_reserved pageFrameSpec (emptyPageChain sealed)]
  rw [read_stamped_flags pageFrameSpec (emptyPageChain sealed)]
  rw [read_stamped_pageId pageFrameSpec (emptyPageChain sealed)]
  rw [read_stamped_count pageFrameSpec (emptyPageChain sealed)]
  rw [read_stamped_txn pageFrameSpec (emptyPageChain sealed)]
  rw [read_stamped_chain pageFrameSpec (emptyPageChain sealed)]
  have hbit : ((some pageFrameSpec.flags).getD 0 &&& pageFlag != 0) = true := by decide
  rw [hbit, ite_eq_left rfl]
  simp only [Option.getD]
  have hone : oneFlag pageFlag = true := by decide
  rw [hone, Bool.not_true]
  have hcond : (decide ((64 + 32 + 4096 : Nat) > 4224) || false || ((0 : UInt32) != 0)) = false := by
    decide
  rw [hcond, ite_eq_right Bool.false_ne_true]
  have himg := empty_page_image sealed hsealed
  unfold emptyCommitWal at himg
  rw [himg]
  rw [frame_crc_clear pageFrameSpec (emptyPageChain sealed)]
  have hchain : frameCrc (crc32c (walBody 4096 1)) (frameBody pageFrameSpec) sealed =
      emptyPageChain sealed := by
    unfold emptyPageChain
    rw [headerCrc_stored]
  rw [hchain]
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [show (4223 : Nat) = 4222 + 1 by decide, scanFrames.eq_2, hsize]
  rw [ite_eq_right (by decide : ¬ ((64 + 32 + 4096 : Nat) + 32 > 4224))]
  have hraw2 := empty_commit_header sealed hsealed
  unfold emptyCommitWal at hraw2
  rw [hraw2]
  dsimp only
  rw [read_stamped_reserved commitFrameSpec (emptyCommitChain sealed)]
  rw [read_stamped_flags commitFrameSpec (emptyCommitChain sealed)]
  rw [read_stamped_pageId commitFrameSpec (emptyCommitChain sealed)]
  rw [read_stamped_count commitFrameSpec (emptyCommitChain sealed)]
  rw [read_stamped_txn commitFrameSpec (emptyCommitChain sealed)]
  rw [read_stamped_chain commitFrameSpec (emptyCommitChain sealed)]
  have hbit2 : ((some commitFrameSpec.flags).getD 0 &&& pageFlag != 0) = false := by decide
  rw [hbit2, ite_eq_right Bool.false_ne_true]
  simp only [Option.getD]
  have hone2 : oneFlag commitFlag = true := by decide
  rw [hone2, Bool.not_true]
  have hcond2 :
      (decide (((64 + 32 + 4096 : Nat) + 32 + 0) > 4224) || false || ((0 : UInt32) != 0)) = false := by
    decide
  rw [hcond2, ite_eq_right Bool.false_ne_true]
  have hnil := empty_extract_nil sealed hsealed
  unfold emptyCommitWal at hnil
  rw [hnil]
  rw [frame_crc_clear commitFrameSpec (emptyCommitChain sealed)]
  have hchain2 : frameCrc (emptyPageChain sealed) (frameBody commitFrameSpec) ByteArray.empty =
      emptyCommitChain sealed := by
    unfold emptyCommitChain
    rfl
  rw [hchain2]
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  rw [show (4222 : Nat) = 4221 + 1 by decide, scanFrames.eq_2, hsize]
  rw [ite_eq_left (by decide : ((64 + 32 + 4096 : Nat) + 32 + 0) + 32 > 4224)]
  rw [List.reverse_cons, List.reverse_cons, List.reverse_nil, List.nil_append]
  unfold emptyPageFrame emptyCommitFrame
  rfl

private theorem committed_empty (sealed : ByteArray) :
    committedPrefix [emptyPageFrame sealed, emptyCommitFrame sealed] [] [] =
      [emptyPageFrame sealed, emptyCommitFrame sealed] := by
  unfold emptyPageFrame
  rw [committedPrefix.eq_2]
  have hp : (pageFlag == commitFlag) = false := by decide
  rw [hp, ite_eq_right Bool.false_ne_true]
  unfold emptyCommitFrame
  rw [committedPrefix.eq_2]
  have hc : (commitFlag == commitFlag) = true := by decide
  rw [hc, ite_eq_left rfl]
  rw [committedPrefix.eq_1, List.nil_append, List.singleton_append]

private theorem latest_empty (sealed : ByteArray) :
    latestPages [emptyPageFrame sealed, emptyCommitFrame sealed] = [(0, sealed)] := by
  unfold latestPages emptyPageFrame emptyCommitFrame
  rw [List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have hp : (pageFlag == pageFlag) = true := by decide
  rw [hp, ite_eq_left rfl, List.filter_nil]
  have hc : (commitFlag == pageFlag) = false := by decide
  rw [hc, ite_eq_right Bool.false_ne_true]

private theorem last_empty (sealed : ByteArray) :
    List.getLast? [emptyPageFrame sealed, emptyCommitFrame sealed] =
      some (emptyCommitFrame sealed) := by
  rw [List.getLast?_cons_cons, List.getLast?_singleton]

private theorem later_two : laterTxn 2 1 = 2 := by
  unfold laterTxn
  rw [ite_eq_right (by decide : ¬ ((2 : UInt64) < 1 + 1))]

private theorem skip_page0 :
    ((0 : UInt32).toNat == 0 || decide ((0 : UInt32).toNat ≥ 1)) = true := by
  decide

private theorem apply_head (sealed : ByteArray) (h : sealed.size = 4096) :
    applyPages sealed 4096 1 [(0, sealed)] = .ok sealed := by
  unfold applyPages
  rw [h]
  dsimp only
  rw [ite_eq_left (by decide : (4096 : Nat) ≥ 4096)]
  have hex : sealed.extract 0 4096 = sealed := by
    rw [← h]
    exact ByteArray.extract_zero_size
  rw [hex, List.foldlM_cons]
  simp only [List.foldlM_nil]
  have hskip :
      ((((0 : UInt32), sealed).fst.toNat == 0) ||
        decide (((0 : UInt32), sealed).fst.toNat ≥ 1)) = true := by
    show ((0 : UInt32).toNat == 0 || decide ((0 : UInt32).toNat ≥ 1)) = true
    exact skip_page0
  rw [hskip, ite_eq_left rfl, pure_bind]
  rfl

private theorem recover_empty (sealed : ByteArray)
    (henc : Page0.encode (countHeader 1) = .ok sealed) (h : sealed.size = 4096)
    (hdec : Page0.decode sealed = .ok (countHeader 1))
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader 1)).get! i) :
    recover { main := sealed, wal := emptyCommitWal sealed } =
      .ok { main := sealed, wal := ByteArray.empty } := by
  have hpage := page0_count sealed 1 h hbytes hdec
  unfold recover
  have hne : ((emptyCommitWal sealed).size == 0) = false := by
    rw [size_emptyCommitWal sealed h]
    decide
  rw [hne, ite_eq_right Bool.false_ne_true]
  rw [size_emptyCommitWal sealed h]
  rw [ite_eq_right (by decide : ¬ ((4224 : Nat) < 64))]
  rw [hpage, bind_ok]
  rw [scan_empty sealed h, bind_ok]
  dsimp only
  rw [committed_empty, last_empty]
  dsimp only
  have hsalt : ((countHeader 1).walSalt != 0 && (countHeader 1).walSalt == 1) = true := by
    unfold countHeader
    decide
  rw [hsalt, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hpageCount : (emptyCommitFrame sealed).pageCount = 1 := by
    unfold emptyCommitFrame
    rfl
  have hpc : ((emptyCommitFrame sealed).pageCount == 0) = false := by
    rw [hpageCount]
    decide
  rw [hpc, ite_eq_right Bool.false_ne_true]
  rw [latest_empty, List.lookup_cons_self]
  dsimp only
  rw [hdec, bind_ok]
  have htxnId : (emptyCommitFrame sealed).txnId = 1 := by
    unfold emptyCommitFrame
    rfl
  have hnext : (countHeader 1).nextTxnId = 2 := by
    unfold countHeader
    rfl
  have hstamp :
      Page0.mk (countHeader 1).pageSize 1 (countHeader 1).freelistHead
        (countHeader 1).cleanlyClosed (countHeader 1).checkpointCoversWal
        (countHeader 1).schemaVersion (countHeader 1).userVersion
        (countHeader 1).nextRelId (countHeader 1).nextTypeId
        (countHeader 1).nextIndexId (countHeader 1).nextConstraintId
        (countHeader 1).roots (countHeader 1).walSalt 2 = countHeader 1 := by
    unfold countHeader
    rfl
  rw [hpageCount, htxnId, hnext, later_two, hstamp, henc, bind_ok]
  have hps : (countHeader 1).pageSize = 4096 := by
    unfold countHeader header4096
    rfl
  rw [hps, toNat_4096, toNat_1, apply_head sealed h, bind_ok]
  have hwrite : writeAll sealed 0 sealed = sealed := writeAll_overwrite sealed sealed rfl
  rw [hwrite]
  rfl

private theorem emptyCommitWal_left (sealed : ByteArray) :
    emptyCommitWal sealed =
      encodeWalHeader 4096 1
        ++ (writeU32 (frameBody { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }) 4
            (frameCrc (storedHeaderCrc (encodeWalHeader 4096 1))
              (frameBody { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }) sealed)
          ++ sealed)
        ++ (writeU32 (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := 1 }) 4
            (frameCrc
              (frameCrc (storedHeaderCrc (encodeWalHeader 4096 1))
                (frameBody { pageId := 0, txnId := 1, flags := pageFlag, pageCount := 1 }) sealed)
              (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := 1 })
              ByteArray.empty)
          ++ ByteArray.empty) := by
  unfold emptyCommitWal emptyCommitChain emptyPageChain
  rw [← ByteArray.append_assoc]

private theorem read_empty_commit (sealed : ByteArray)
    (henc : Page0.encode (countHeader 1) = .ok sealed) (h : sealed.size = 4096)
    (hdec : Page0.decode sealed = .ok (countHeader 1))
    (hbytes : ∀ i, i < 4096 - 8 → sealed.get! i = (encodeBody (countHeader 1)).get! i) :
    readSnapshot { main := sealed, wal := emptyCommitWal sealed } = .ok [] := by
  have hrec := recover_empty sealed henc h hdec hbytes
  have hpage := page0_count sealed 1 h hbytes hdec
  unfold readSnapshot
  rw [hrec, bind_ok, hpage, bind_ok]
  have hpc : (countHeader 1).pageCount = 1 := by
    unfold countHeader
    rfl
  rw [hpc, toNat_1]
  rw [ite_eq_left (by decide : (1 : Nat) ≤ 1)]
  rfl

/-- Committing no records onto a blank image reads back as no records. -/
theorem readSnapshot_commit_nil :
    commitSnapshot blank [] >>= readSnapshot = .ok [] := by
  rcases seal_header with ⟨sealed0, hseal0, hver0, hsize0, hbytes0⟩
  have hblank := blank_sealed sealed0 hseal0
  have hdec0 := decode_sealed sealed0 hver0 hsize0 hbytes0
  have hpage0 := page0_sealed sealed0 hsize0 hbytes0 hdec0
  have hc : ((1 : UInt32) == 0) = false := by decide
  rcases seal_count 1 hc with ⟨sealed, henc, hver, hsize, hbytes⟩
  have hdec := decode_count sealed 1 hc hver hsize hbytes
  have hcs : commitSnapshot blank [] =
      commit { main := sealed0, wal := ByteArray.empty } #[ByteArray.empty] 1 := by
    unfold commitSnapshot
    rw [hblank, hpage0, bind_ok]
    dsimp only [header4096]
    rw [toNat_4096]
    rw [ite_eq_right (by decide : ¬ ((4096 : Nat) ≤ 12))]
    unfold snapshotBlob
    rw [List.foldl_nil, snapshotPages_empty, bind_ok, Array.foldl_empty]
  rw [hcs, commit_empty sealed0 sealed hsize0 hpage0 henc hsize, bind_ok]
  rw [← emptyCommitWal_left sealed]
  exact read_empty_commit sealed henc hsize hdec hbytes

private theorem allowed_4096 : allowedPage 4096 = true := by
  decide

private theorem cap_4084 : 4096 - 12 = 4084 := by
  decide

private theorem bool_or_false3 :
    (false || false || ((0 : UInt32) != 0)) = false := by
  decide

private theorem decide_gt_false {a b : Nat} (h : ¬ a > b) :
    (decide (a > b) || false || ((0 : UInt32) != 0)) = false := by
  rw [decide_eq_false h]
  exact bool_or_false3

private theorem chunks_step (n : Nat) (hn : 0 < n) :
    (n - min 4084 n + 4083) / 4084 + 1 = (n + 4083) / 4084 := by
  by_cases h : n ≤ 4084
  · rw [Nat.min_eq_right h]
    have hdiv : (n + 4083) / 4084 = 1 :=
      Nat.div_eq_of_lt_le (k := 1) (n := 4084) (m := n + 4083) (by omega) (by omega)
    have hzero : (n - n + 4083) / 4084 = 0 := by
      rw [show n - n = 0 by omega, Nat.zero_add]
    rw [hzero, Nat.zero_add, hdiv]
  · rw [Nat.min_eq_left (by omega : 4084 ≤ n)]
    have hsub : n - 4084 + 4083 = n - 1 := by omega
    rw [hsub]
    have hsum : n + 4083 = n - 1 + 4084 := by omega
    rw [hsum, Nat.add_div_right (n - 1) (by decide : 0 < 4084)]

private theorem page_count_lt (n : Nat) (h : n < 2 ^ 32) :
    1 + (n + 4083) / 4084 < 2 ^ 32 := by
  have hle : (n + 4083) / 4084 ≤ (2 ^ 32 + 4082) / 4084 := by
    refine Nat.div_le_div_right ?_
    omega
  have htop : (2 ^ 32 + 4082) / 4084 < 2 ^ 21 := by
    refine Nat.div_lt_of_lt_mul ?_
    have hmul : 4084 * 2 ^ 21 = 2 ^ 33 - 12 * 2 ^ 21 := by
      have h4084 : (4084 : Nat) = 2 ^ 12 - 12 := by decide
      rw [h4084, Nat.sub_mul, ← Nat.pow_add]
    rw [hmul]
    exact Nat.lt_sub_of_add_lt (by omega : 2 ^ 32 + 4082 + 12 * 2 ^ 21 < 2 ^ 33)
  have hsmall : (n + 4083) / 4084 < 2 ^ 21 := Nat.lt_of_le_of_lt hle htop
  omega

private def prefilled (chunk : ByteArray) : ByteArray :=
  writeAll (writeU32 (zeros 4096) 0 chunk.size.toUInt32) 4 chunk

private theorem size_prefilled (chunk : ByteArray) : (prefilled chunk).size = 4096 := by
  unfold prefilled
  rw [size_writeAll, size_writeU32, size_zeros]

private theorem get!_writeAll (dest src : ByteArray) (pos i : Nat)
    (hbound : pos + src.size ≤ dest.size) (hi : i < dest.size) :
    (writeAll dest pos src).get! i =
      if i ≥ pos ∧ i < pos + src.size then src.get! (i - pos) else dest.get! i := by
  unfold writeAll
  exact get!_range_set dest src pos src.size i (Nat.le_refl _) hbound hi

private theorem extract_writeAll_self (dest src : ByteArray) (pos : Nat)
    (hbound : pos + src.size ≤ dest.size) :
    (writeAll dest pos src).extract pos (pos + src.size) = src := by
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract, size_writeAll]
    omega
  · intro i hi hi'
    rw [ByteArray.getElem_extract]
    rw [getElem_of_get! (writeAll dest pos src) (pos + i) (by
      rw [size_writeAll]
      omega)]
    rw [get!_writeAll dest src pos (pos + i) hbound (by omega)]
    rw [ite_eq_left (by omega : pos + i ≥ pos ∧ pos + i < pos + src.size)]
    rw [show pos + i - pos = i by omega]
    exact (getElem_of_get! src i hi').symm

private theorem extract_agree (a b : ByteArray) (lo n : Nat)
    (ha : lo + n ≤ a.size) (hb : lo + n ≤ b.size)
    (h : ∀ i, i < n → a.get! (lo + i) = b.get! (lo + i)) :
    a.extract lo (lo + n) = b.extract lo (lo + n) := by
  rw [ByteArray.extract_eq_extract_iff_getElem ha hb]
  intro k hk
  rw [getElem_of_get! a (lo + k) (by omega), getElem_of_get! b (lo + k) (by omega)]
  exact h k hk

private theorem read_prefilled (chunk : ByteArray) (hcap : chunk.size ≤ 4084) :
    readU32? (prefilled chunk) 0 = some chunk.size.toUInt32 := by
  have hagree : ∀ i, i < 4 → (prefilled chunk).get! i =
      (writeU32 (zeros 4096) 0 chunk.size.toUInt32).get! i := by
    intro i hi
    unfold prefilled
    rw [get!_writeAll _ _ 4 i (by rw [size_writeU32, size_zeros]; omega) (by
      rw [size_writeU32, size_zeros]
      omega)]
    rw [ite_eq_right (by
      intro h
      omega : ¬ (i ≥ 4 ∧ i < 4 + chunk.size))]
  have hread := readU32?_bytes (prefilled chunk)
    (writeU32 (zeros 4096) 0 chunk.size.toUInt32) 0
    (by rw [size_prefilled]; omega) (by rw [size_writeU32, size_zeros]; omega)
    (by
      intro i _ hi
      exact hagree i (by omega))
  rw [hread]
  exact readU32?_writeU32 (zeros 4096) 0 chunk.size.toUInt32 (by rw [size_zeros]; omega)

private structure SealedChunk (pageId : UInt32) (chunk page : ByteArray) : Prop where
  size : page.size = 4096
  ok : verify pageId page = .ok ()
  len : readU32? page 0 = some chunk.size.toUInt32
  bytes : page.extract 4 (4 + chunk.size) = chunk
  fit : chunk.size ≤ 4084

private theorem fill_sealed (chunk : ByteArray) (pageId : UInt32) (hcap : chunk.size ≤ 4084) :
    ∃ page, fillPage 4096 pageId chunk = .ok page ∧ SealedChunk pageId chunk page := by
  have hall : allowedPage (prefilled chunk).size = true := by
    rw [size_prefilled]
    exact allowed_4096
  rcases sealPage_verify pageId (prefilled chunk) hall with ⟨page, hseal, hver, hsize, hbytes⟩
  have hsize' : page.size = 4096 := by
    rw [hsize, size_prefilled]
  have hread : readU32? page 0 = some chunk.size.toUInt32 := by
    have hagree := readU32?_bytes page (prefilled chunk) 0
      (by rw [hsize']; omega) (by rw [size_prefilled]; omega)
      (by
        intro i _ hi
        exact hbytes i (by omega))
    rw [hagree, read_prefilled chunk hcap]
  have hchunk : page.extract 4 (4 + chunk.size) = chunk := by
    have hpre : (prefilled chunk).extract 4 (4 + chunk.size) = chunk := by
      unfold prefilled
      exact extract_writeAll_self _ chunk 4 (by rw [size_writeU32, size_zeros]; omega)
    have hagree := extract_agree page (prefilled chunk) 4 chunk.size
      (by rw [hsize']; omega) (by rw [size_prefilled]; omega)
      (by
        intro i hi
        exact hbytes (4 + i) (by omega))
    rw [hagree, hpre]
  have hbody : fillPage 4096 pageId chunk = sealPage pageId (prefilled chunk) := by
    unfold fillPage prefilled
    rw [ite_eq_right (by omega : ¬ ((4096 : Nat) < 12 + chunk.size))]
  exact ⟨page, hbody.trans hseal, ⟨hsize', hver, hread, hchunk, hcap⟩⟩

private def chunkOf (page : ByteArray) : ByteArray :=
  match readU32? page 0 with
  | none => ByteArray.empty
  | some len => page.extract 4 (4 + len.toNat)

private theorem chunkOf_sealed {pageId : UInt32} {chunk page : ByteArray}
    (h : SealedChunk pageId chunk page) : chunkOf page = chunk := by
  unfold chunkOf
  rw [h.len]
  dsimp only
  rw [toNat_toUInt32_of_lt chunk.size
    (Nat.lt_of_le_of_lt h.fit (by decide : 4084 < 2 ^ 32)), h.bytes]

private def joinChunks (pages : Array ByteArray) : ByteArray :=
  pages.foldl (fun acc p => acc ++ chunkOf p) ByteArray.empty

private theorem foldl_chunk_list (pages : List ByteArray) (acc : ByteArray) :
    pages.foldl (fun a p => a ++ chunkOf p) acc =
      acc ++ pages.foldl (fun a p => a ++ chunkOf p) ByteArray.empty := by
  induction pages generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ chunkOf p), ih (ByteArray.empty ++ chunkOf p)]
    simp [ByteArray.append_assoc, ByteArray.empty_append]

private theorem foldl_chunk_acc (pages : Array ByteArray) (acc : ByteArray) :
    pages.foldl (fun a p => a ++ chunkOf p) acc =
      acc ++ pages.foldl (fun a p => a ++ chunkOf p) ByteArray.empty := by
  rcases pages with ⟨pages⟩
  simp only [List.foldl_toArray']
  exact foldl_chunk_list pages acc

private theorem join_cons (page : ByteArray) (rest : Array ByteArray) :
    joinChunks (#[page] ++ rest) = chunkOf page ++ joinChunks rest := by
  unfold joinChunks
  rw [Array.foldl_append]
  have hone : (#[page]).foldl (fun acc p => acc ++ chunkOf p) ByteArray.empty = chunkOf page := by
    rw [show (#[page] : Array ByteArray) = (#[]).push page from rfl, Array.foldl_push,
      Array.foldl_empty, ByteArray.empty_append]
  rw [hone]
  exact foldl_chunk_acc rest (chunkOf page)

private inductive SnapFit (blob : ByteArray) : Nat → Nat → Array ByteArray → Prop where
  | done (offset pageId : Nat) (h : blob.size ≤ offset) : SnapFit blob offset pageId #[]
  | more (offset pageId : Nat) (page : ByteArray) (rest : Array ByteArray)
      (hlt : offset < blob.size)
      (hseal : SealedChunk pageId.toUInt32
        (blob.extract offset (offset + min 4084 (blob.size - offset))) page)
      (hrest : SnapFit blob (offset + min 4084 (blob.size - offset)) (pageId + 1) rest) :
      SnapFit blob offset pageId (#[page] ++ rest)

private theorem snap_size {blob : ByteArray} {offset pageId : Nat} {pages : Array ByteArray}
    (h : SnapFit blob offset pageId pages) :
    pages.size = (blob.size - offset + 4083) / 4084 := by
  induction h with
  | done offset pageId hdone =>
    have hzero : blob.size - offset = 0 := by omega
    simp [hzero, show (4083 : Nat) / 4084 = 0 by decide]
  | more offset pageId page rest hlt hseal hrest ih =>
    simp only [Array.size_append, Array.size_singleton]
    rw [ih]
    have hsub : blob.size - (offset + min 4084 (blob.size - offset)) =
        blob.size - offset - min 4084 (blob.size - offset) := by omega
    rw [hsub]
    have hcomm : 1 + (blob.size - offset - min 4084 (blob.size - offset) + 4083) / 4084 =
        (blob.size - offset - min 4084 (blob.size - offset) + 4083) / 4084 + 1 := by omega
    rw [hcomm]
    exact chunks_step (blob.size - offset) (by omega)

private theorem snap_join {blob : ByteArray} {offset pageId : Nat} {pages : Array ByteArray}
    (h : SnapFit blob offset pageId pages) :
    joinChunks pages = blob.extract offset blob.size := by
  induction h with
  | done offset pageId hdone =>
    unfold joinChunks
    rw [Array.foldl_empty]
    exact (ByteArray.extract_eq_empty_iff.mpr (by omega)).symm
  | more offset pageId page rest hlt hseal hrest ih =>
    rw [join_cons, chunkOf_sealed hseal, ih]
    rw [← ByteArray.extract_eq_extract_append_extract
      (offset + min 4084 (blob.size - offset)) (by omega) (by omega)]

private theorem snapshotGo_fit (blob : ByteArray) (offset pageId fuel : Nat)
    (acc : Array ByteArray) (hoff : offset ≤ blob.size) (hfuel : blob.size - offset < fuel)
    (hid : pageId + (blob.size - offset + 4083) / 4084 < 2 ^ 32) :
    ∃ pages, snapshotGo 4096 4084 blob fuel offset pageId acc = .ok (acc ++ pages) ∧
      SnapFit blob offset pageId pages := by
  induction fuel generalizing offset pageId acc with
  | zero => omega
  | succ fuel ih =>
    rw [snapshotGo.eq_2]
    by_cases hdone : blob.size ≤ offset
    · rw [ite_eq_left hdone]
      refine ⟨#[], ?_, SnapFit.done offset pageId hdone⟩
      rw [Array.append_empty]
      rfl
    · rw [ite_eq_right (by omega : ¬ blob.size ≤ offset)]
      dsimp only
      have hlt : offset < blob.size := by omega
      have hcap : (blob.extract offset (offset + min 4084 (blob.size - offset))).size ≤ 4084 := by
        rw [ByteArray.size_extract]
        omega
      rcases fill_sealed (blob.extract offset (offset + min 4084 (blob.size - offset)))
          pageId.toUInt32 hcap with ⟨page, hfill, hseal⟩
      rw [hfill]
      dsimp only
      have hoff' : offset + min 4084 (blob.size - offset) ≤ blob.size := by omega
      have hfuel' : blob.size - (offset + min 4084 (blob.size - offset)) < fuel := by omega
      have hid' : (pageId + 1) +
          (blob.size - (offset + min 4084 (blob.size - offset)) + 4083) / 4084 < 2 ^ 32 := by
        have heq := chunks_step (blob.size - offset) (by omega)
        have hsub : blob.size - (offset + min 4084 (blob.size - offset)) =
            blob.size - offset - min 4084 (blob.size - offset) := by omega
        have hcomm : pageId + 1 +
            (blob.size - offset - min 4084 (blob.size - offset) + 4083) / 4084 =
            pageId + ((blob.size - offset - min 4084 (blob.size - offset) + 4083) / 4084 + 1) := by
          omega
        rw [hsub, hcomm, heq]
        exact hid
      rcases ih (offset + min 4084 (blob.size - offset)) (pageId + 1) (acc.push page)
          hoff' hfuel' hid' with ⟨rest, hrest, hfit⟩
      refine ⟨#[page] ++ rest, ?_, SnapFit.more offset pageId page rest hlt hseal hfit⟩
      rw [hrest, Array.push_eq_append, Array.append_assoc]

private theorem snapshotPages_fit (blob : ByteArray) (h : blob.size < 2 ^ 32) :
    ∃ pages, snapshotPages blob 4096 = .ok pages ∧ SnapFit blob 0 1 pages := by
  unfold snapshotPages
  rw [cap_4084]
  have hid : 1 + (blob.size - 0 + 4083) / 4084 < 2 ^ 32 := by
    rw [show blob.size - 0 = blob.size by omega]
    exact page_count_lt blob.size h
  rcases snapshotGo_fit blob 0 1 (blob.size + 1) #[] (by omega) (by omega) hid with
    ⟨pages, hgo, hfit⟩
  rw [Array.empty_append] at hgo
  exact ⟨pages, hgo, hfit⟩

private theorem scan_page_step (bytes : ByteArray) (offset fuel : Nat)
    (prev pageId pageCount : UInt32) (txnId : UInt64) (image : ByteArray) (acc : List Frame)
    (hfit : offset + 32 + 4096 ≤ bytes.size)
    (hraw : bytes.extract offset (offset + 32) =
      writeU32 (frameBody { pageId, txnId, flags := pageFlag, pageCount }) 4
        (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image))
    (himage : bytes.extract (offset + 32) (offset + 32 + 4096) = image) :
    scanFrames (fuel + 1) 4096 bytes offset prev acc =
      scanFrames fuel 4096 bytes (offset + 32 + 4096)
        (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)
        ({ offset, pageId, txnId, flags := pageFlag, pageCount, image,
           chain := frameCrc prev
             (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image } :: acc) := by
  rw [scanFrames.eq_2]
  rw [ite_eq_right (by omega : ¬ (offset + 32 > bytes.size))]
  rw [hraw]
  dsimp only
  rw [read_stamped_reserved { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  rw [read_stamped_flags { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  rw [read_stamped_pageId { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  rw [read_stamped_count { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  rw [read_stamped_txn { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  rw [read_stamped_chain { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  have hbit : ((some pageFlag).getD 0 &&& pageFlag != 0) = true := by decide
  rw [hbit, ite_eq_left rfl]
  simp only [Option.getD]
  have hone : oneFlag pageFlag = true := by decide
  rw [hone, Bool.not_true]
  rw [decide_gt_false (by omega : ¬ ((offset + 32 + 4096) > bytes.size)),
    ite_eq_right Bool.false_ne_true]
  rw [himage, frame_crc_clear { pageId, txnId, flags := pageFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount }) image)]
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]

private theorem scan_commit_step (bytes : ByteArray) (offset fuel : Nat)
    (prev pageId pageCount : UInt32) (txnId : UInt64) (acc : List Frame)
    (hfit : offset + 32 ≤ bytes.size)
    (hraw : bytes.extract offset (offset + 32) =
      writeU32 (frameBody { pageId, txnId, flags := commitFlag, pageCount }) 4
        (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount })
          ByteArray.empty)) :
    scanFrames (fuel + 1) 4096 bytes offset prev acc =
      scanFrames fuel 4096 bytes (offset + 32)
        (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount })
          ByteArray.empty)
        ({ offset, pageId, txnId, flags := commitFlag, pageCount,
           image := ByteArray.empty,
           chain := frameCrc prev
             (frameBody { pageId, txnId, flags := commitFlag, pageCount })
             ByteArray.empty } :: acc) := by
  rw [scanFrames.eq_2]
  rw [ite_eq_right (by omega : ¬ (offset + 32 > bytes.size))]
  rw [hraw]
  dsimp only
  rw [read_stamped_reserved { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  rw [read_stamped_flags { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  rw [read_stamped_pageId { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  rw [read_stamped_count { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  rw [read_stamped_txn { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  rw [read_stamped_chain { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  have hbit : ((some commitFlag).getD 0 &&& pageFlag != 0) = false := by decide
  rw [hbit, ite_eq_right Bool.false_ne_true]
  simp only [Option.getD]
  have hone : oneFlag commitFlag = true := by decide
  rw [hone, Bool.not_true]
  rw [decide_gt_false (by omega : ¬ ((offset + 32 + 0) > bytes.size)),
    ite_eq_right Bool.false_ne_true]
  have hempty : bytes.extract (offset + 32) (offset + 32 + 0) = ByteArray.empty := by
    rw [ByteArray.extract_eq_empty_iff]
    omega
  rw [hempty, frame_crc_clear { pageId, txnId, flags := commitFlag, pageCount }
    (frameCrc prev (frameBody { pageId, txnId, flags := commitFlag, pageCount }) ByteArray.empty)]
  rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true]

private theorem pure_ok {α : Type} (a : α) : (pure a : Except FormatError α) = .ok a := rfl

private theorem get!_append_index (a b : ByteArray) (i : Nat)
    (hlo : a.size ≤ i) (hhi : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  have hidx : a.size + (i - a.size) = i := by omega
  have hget := get!_append_right a b (i - a.size) (by omega)
  rw [hidx] at hget
  exact hget

private theorem writeAll_replace (pre mid post src : ByteArray) (hmid : mid.size = src.size) :
    writeAll ((pre ++ mid) ++ post) pre.size src = (pre ++ src) ++ post := by
  have hsm : (pre ++ mid).size = pre.size + src.size := by
    simp only [ByteArray.size_append, hmid]
  have hss : (pre ++ src).size = pre.size + src.size := by
    simp only [ByteArray.size_append]
  have hwholeSize : ((pre ++ mid) ++ post).size = pre.size + src.size + post.size := by
    simp only [ByteArray.size_append, hmid]
  have hrightSize : ((pre ++ src) ++ post).size = pre.size + src.size + post.size := by
    simp only [ByteArray.size_append]
  apply ByteArray.ext_getElem
  · rw [size_writeAll, hwholeSize, hrightSize]
  · intro i hi hi'
    rw [getElem_of_get! (writeAll ((pre ++ mid) ++ post) pre.size src) i hi,
      getElem_of_get! ((pre ++ src) ++ post) i hi']
    have hwhole : i < ((pre ++ mid) ++ post).size := by
      rw [size_writeAll] at hi
      exact hi
    rw [get!_writeAll ((pre ++ mid) ++ post) src pre.size i
      (by rw [hwholeSize]; omega) hwhole]
    by_cases hleft : i < pre.size
    · rw [ite_eq_right (by
        intro h
        omega : ¬ (i ≥ pre.size ∧ i < pre.size + src.size))]
      rw [get!_append_left (pre ++ mid) post i (by rw [hsm]; omega),
        get!_append_left pre mid i hleft,
        get!_append_left (pre ++ src) post i (by rw [hss]; omega),
        get!_append_left pre src i hleft]
    · by_cases hmidI : i < pre.size + src.size
      · rw [ite_eq_left (by omega : i ≥ pre.size ∧ i < pre.size + src.size)]
        rw [get!_append_left (pre ++ src) post i (by rw [hss]; omega)]
        exact (get!_append_index pre src i (by omega) (by omega)).symm
      · rw [ite_eq_right (by
          intro h
          omega : ¬ (i ≥ pre.size ∧ i < pre.size + src.size))]
        have hleftGet : ((pre ++ mid) ++ post).get! i =
            post.get! (i - (pre.size + src.size)) := by
          rw [get!_append_index (pre ++ mid) post i (by rw [hsm]; omega) (by
            rw [hwholeSize] at hwhole
            omega)]
          rw [hsm]
        have hrightGet : ((pre ++ src) ++ post).get! i =
            post.get! (i - (pre.size + src.size)) := by
          rw [get!_append_index (pre ++ src) post i (by rw [hss]; omega) (by
            rw [hrightSize] at hi'
            omega)]
          rw [hss]
        rw [hleftGet, hrightGet]

private def blocks : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | p :: ps => p ++ blocks ps

private theorem blocks_append (xs ys : List ByteArray) :
    blocks (xs ++ ys) = blocks xs ++ blocks ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, blocks]
    exact ByteArray.empty_append.symm
  | cons x xs ih =>
    rw [List.cons_append, blocks, blocks, ih, ByteArray.append_assoc]

private theorem size_blocks (pages : List ByteArray) (hs : ∀ p ∈ pages, p.size = 4096) :
    (blocks pages).size = pages.length * 4096 := by
  induction pages with
  | nil =>
    rw [blocks, ByteArray.size_empty, List.length_nil]
  | cons p ps ih =>
    rw [blocks, ByteArray.size_append, hs p (by simp), ih (fun q hq => hs q (by simp [hq])),
      List.length_cons]
    omega

private theorem zeros_add (a b : Nat) : zeros (a + b) = zeros a ++ zeros b := by
  unfold zeros
  rw [← List.toByteArray_append, List.replicate_append_replicate]

private theorem zeros_blocks (n : Nat) :
    zeros (n * 4096) = blocks (List.replicate n (zeros 4096)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, List.replicate_zero, blocks]
    unfold zeros
    rw [List.replicate_zero, List.toByteArray_nil]
  | succ n ih =>
    rw [Nat.succ_mul, zeros_add, ih, List.replicate_succ, blocks]
    rw [← ih, ← zeros_add, Nat.add_comm, zeros_add, ih]

private theorem blocks_replicate_append (k n : Nat) (hk : k ≤ n) :
    blocks (List.replicate n (zeros 4096)) =
      blocks (List.replicate k (zeros 4096)) ++
        blocks (List.replicate (n - k) (zeros 4096)) := by
  have hrep : List.replicate k (zeros 4096) ++ List.replicate (n - k) (zeros 4096) =
      List.replicate n (zeros 4096) := by
    rw [List.replicate_append_replicate, show k + (n - k) = n by omega]
  rw [← hrep, blocks_append]

private theorem extract_blocks (pages : List ByteArray) (i : Nat)
    (hs : ∀ p ∈ pages, p.size = 4096) (hi : i < pages.length) :
    (blocks pages).extract (i * 4096) ((i + 1) * 4096) = pages[i] := by
  induction pages generalizing i with
  | nil =>
    simp at hi
  | cons p ps ih =>
    rw [blocks]
    have hsz : p.size = 4096 := hs p (by simp)
    cases i with
    | zero =>
      rw [Nat.zero_mul, show (0 + 1) * 4096 = p.size by rw [hsz]]
      exact ByteArray.extract_append_eq_left (hi := rfl)
    | succ j =>
      rw [show (j + 1) * 4096 = p.size + j * 4096 by rw [hsz]; omega,
        show (j + 1 + 1) * 4096 = p.size + (j + 1) * 4096 by rw [hsz]; omega,
        ByteArray.extract_append_size_add]
      exact ih j (fun q hq => hs q (List.mem_cons_of_mem p hq)) (by
        rw [List.length_cons] at hi
        omega)

private theorem snap_index {blob : ByteArray} {offset pageId : Nat} {pages : Array ByteArray}
    (h : SnapFit blob offset pageId pages) (i : Nat) (hi : i < pages.size) :
    ∃ chunk, SealedChunk (pageId + i).toUInt32 chunk pages[i] := by
  induction h generalizing i with
  | done offset pageId hdone =>
    simp at hi
  | more offset pageId page rest hlt hseal hrest ih =>
    cases i with
    | zero =>
      have hget : (#[page] ++ rest)[0] = page := by simp
      rw [hget, Nat.add_zero]
      exact ⟨blob.extract offset (offset + min 4084 (blob.size - offset)), hseal⟩
    | succ j =>
      have hget : (#[page] ++ rest)[j + 1] = rest[j]'(by simp at hi; omega) := by
        rw [Array.getElem_append_right (by simp : (#[page] : Array ByteArray).size ≤ j + 1)]
        simp
      rw [hget]
      have hid : pageId + 1 + j = pageId + (j + 1) := by omega
      rcases ih j (by simp at hi; omega) with ⟨chunk, hch⟩
      rw [hid] at hch
      exact ⟨chunk, hch⟩

private theorem chunkGo_from (head data : List ByteArray) (acc : ByteArray) (fuel count : Nat)
    (hs : ∀ p ∈ head ++ data, p.size = 4096)
    (hseal : ∀ i (hi : i < data.length),
      SealedChunk (head.length + i).toUInt32 (chunkOf data[i]) data[i])
    (hfuel : data.length ≤ fuel) (hcount : count = head.length + data.length) :
    chunkGo (blocks (head ++ data)) 4096 count fuel head.length acc =
      .ok (acc ++ data.foldl (fun a p => a ++ chunkOf p) ByteArray.empty) := by
  induction data generalizing head acc fuel with
  | nil =>
    cases fuel with
    | zero =>
      rw [chunkGo.eq_1, List.foldl_nil, ByteArray.append_empty, pure_ok]
    | succ _ =>
      rw [chunkGo.eq_2, hcount, List.length_nil, Nat.add_zero]
      rw [ite_eq_left (by omega : head.length ≥ head.length)]
      rw [List.foldl_nil, ByteArray.append_empty, pure_ok]
  | cons p ps ih =>
    cases fuel with
    | zero =>
      simp [List.length_cons] at hfuel
    | succ fuel =>
      rw [chunkGo.eq_2]
      have hlt : head.length < count := by
        rw [hcount, List.length_cons]
        omega
      rw [ite_eq_right (by omega : ¬ head.length ≥ count)]
      have hi : head.length < (head ++ (p :: ps)).length := by
        simp [List.length_append, List.length_cons]
      have hpage := extract_blocks (head ++ (p :: ps)) head.length hs hi
      have hidx : (head ++ (p :: ps))[head.length] = p := by
        rw [List.getElem_append_right (by omega : head.length ≤ head.length)]
        simp
      rw [hpage, hidx]
      have hp : SealedChunk head.length.toUInt32 (chunkOf p) p := by
        have h0 := hseal 0 (by simp)
        exact h0
      dsimp only
      rw [hp.ok]
      dsimp only
      rw [hp.len]
      dsimp only
      have hnat : (chunkOf p).size.toUInt32.toNat = (chunkOf p).size :=
        toNat_toUInt32_of_lt _ (Nat.lt_of_le_of_lt hp.fit (by decide : 4084 < 2 ^ 32))
      rw [hnat, hp.bytes, bne_self_eq_false, ite_eq_right Bool.false_ne_true]
      have hfuel' : ps.length ≤ fuel := by
        simp [List.length_cons] at hfuel
        omega
      have hcount' : count = (head ++ [p]).length + ps.length := by
        rw [hcount, List.length_append, List.length_cons, List.length_singleton]
        omega
      have hs' : ∀ q ∈ (head ++ [p]) ++ ps, q.size = 4096 := by
        intro q hq
        rw [List.append_assoc, List.singleton_append] at hq
        exact hs q hq
      have hseal' : ∀ i (hi : i < ps.length),
          SealedChunk ((head ++ [p]).length + i).toUInt32 (chunkOf ps[i]) ps[i] := by
        intro i hi
        have hnext := hseal (i + 1) (by
          rw [List.length_cons]
          omega)
        rw [show head.length + (i + 1) = (head ++ [p]).length + i by
          rw [List.length_append, List.length_singleton]
          omega] at hnext
        exact hnext
      have hih := ih (head ++ [p]) (acc ++ chunkOf p) fuel hs' hseal' hfuel' hcount'
      have hblocks : blocks ((head ++ [p]) ++ ps) = blocks (head ++ (p :: ps)) := by
        rw [List.append_assoc, List.singleton_append]
      have hlen : (head ++ [p]).length = head.length + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [← hblocks, ← hlen, hih, List.foldl_cons, ByteArray.empty_append,
        foldl_chunk_list ps (chunkOf p), ByteArray.append_assoc]

private theorem commit_array_size (data : List ByteArray) :
    (#[ByteArray.empty] ++ data.toArray).size = data.length + 1 := by
  simp

private theorem commit_at (data head : List ByteArray) (p : ByteArray) (ps : List ByteArray)
    (hdata : head ++ (p :: ps) = data) :
    (#[ByteArray.empty] ++ data.toArray)[head.length + 1]? = some p := by
  have hsz1 : (#[ByteArray.empty] : Array ByteArray).size = 1 := by simp
  rw [Array.getElem?_append_right (by rw [hsz1]; omega :
    (#[ByteArray.empty] : Array ByteArray).size ≤ head.length + 1)]
  rw [hsz1]
  have hsub : head.length + 1 - 1 = head.length := by omega
  rw [hsub, List.getElem?_toArray, ← hdata, List.getElem?_append_right (Nat.le_refl _)]
  simp

private def pageBytes (prev pageId count : UInt32) (txnId : UInt64) (image : ByteArray) :
    ByteArray :=
  writeU32 (frameBody { pageId, txnId, flags := pageFlag, pageCount := count }) 4
      (frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount := count }) image)
    ++ image

private def pageChain (prev pageId count : UInt32) (txnId : UInt64) (image : ByteArray) :
    UInt32 :=
  frameCrc prev (frameBody { pageId, txnId, flags := pageFlag, pageCount := count }) image

private def frameBytes (prev : UInt32) (pageId : Nat) (count : UInt32) :
    List ByteArray → ByteArray
  | [] => ByteArray.empty
  | p :: ps =>
    pageBytes prev pageId.toUInt32 count 1 p ++
      frameBytes (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1) count ps

private def frameChain (prev : UInt32) (pageId : Nat) (count : UInt32) :
    List ByteArray → UInt32
  | [] => prev
  | p :: ps =>
    frameChain (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1) count ps

private def commitBytes (prev count : UInt32) (txnId : UInt64) : ByteArray :=
  writeU32 (frameBody { pageId := 0, txnId, flags := commitFlag, pageCount := count }) 4
      (frameCrc prev (frameBody { pageId := 0, txnId, flags := commitFlag, pageCount := count })
        ByteArray.empty)
    ++ ByteArray.empty

private theorem encode_pageBytes (prev pageId count : UInt32) (txnId : UInt64)
    (image : ByteArray) (h : image.size = 4096) :
    encodeFrame prev { pageId, txnId, flags := pageFlag, pageCount := count } image =
      .ok (pageBytes prev pageId count txnId image,
        pageChain prev pageId count txnId image) := by
  unfold pageBytes pageChain
  rw [encodeFrame_page prev pageId count txnId image h]

private theorem append_from (data : List ByteArray) (page0 : ByteArray)
    (head tail : List ByteArray) (wal : ByteArray) (prev : UInt32) (fuel : Nat)
    (hdata : head ++ tail = data) (hs : ∀ p ∈ data, p.size = 4096)
    (hfuel : tail.length ≤ fuel) :
    appendGo (#[ByteArray.empty] ++ data.toArray) page0 1 fuel (head.length + 1) wal prev =
      .ok (wal ++ frameBytes prev (head.length + 1) (data.length + 1).toUInt32 tail,
        frameChain prev (head.length + 1) (data.length + 1).toUInt32 tail) := by
  induction tail generalizing head wal prev fuel with
  | nil =>
    have hsz := commit_array_size data
    have hlen : head.length + 1 = (#[ByteArray.empty] ++ data.toArray).size := by
      rw [hsz, ← hdata, List.length_append, List.length_nil]
    cases fuel with
    | zero =>
      rw [appendGo.eq_1, frameBytes, frameChain, ByteArray.append_empty, pure_ok]
    | succ _ =>
      rw [appendGo.eq_2, ite_eq_left (by rw [hlen]; omega : head.length + 1 ≥
        (#[ByteArray.empty] ++ data.toArray).size)]
      rw [frameBytes, frameChain, ByteArray.append_empty, pure_ok]
  | cons p ps ih =>
    cases fuel with
    | zero =>
      simp [List.length_cons] at hfuel
    | succ fuel =>
      have hsz := commit_array_size data
      have hlt : head.length + 1 < (#[ByteArray.empty] ++ data.toArray).size := by
        rw [hsz, ← hdata, List.length_append, List.length_cons]
        omega
      rw [appendGo.eq_2, ite_eq_right (by omega : ¬ head.length + 1 ≥
        (#[ByteArray.empty] ++ data.toArray).size)]
      have hzero : ((head.length + 1) == 0) = false := by simp
      rw [hzero, ite_eq_right Bool.false_ne_true]
      rw [commit_at data head p ps hdata]
      dsimp only
      have hp : p.size = 4096 := hs p (by
        rw [← hdata]
        simp)
      rw [hsz]
      rw [encode_pageBytes prev (head.length + 1).toUInt32 (data.length + 1).toUInt32 1 p hp,
        bind_ok]
      dsimp only
      have hdata' : (head ++ [p]) ++ ps = data := by
        rw [List.append_assoc, List.singleton_append, hdata]
      have hfuel' : ps.length ≤ fuel := by
        simp [List.length_cons] at hfuel
        omega
      have hih := ih (head ++ [p]) (wal ++ pageBytes prev (head.length + 1).toUInt32
        (data.length + 1).toUInt32 1 p) (pageChain prev (head.length + 1).toUInt32
        (data.length + 1).toUInt32 1 p) fuel hdata' hfuel'
      have hlen : (head ++ [p]).length + 1 = head.length + 1 + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hlen] at hih
      rw [hih, ByteArray.append_assoc, frameBytes.eq_2, frameChain.eq_2]

private theorem append_all (data : List ByteArray) (page0 wal : ByteArray) (prev : UInt32)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096) :
    appendPages wal prev page0 (#[ByteArray.empty] ++ data.toArray) 1 =
      .ok (wal ++ pageBytes prev 0 (data.length + 1).toUInt32 1 page0 ++
          frameBytes (pageChain prev 0 (data.length + 1).toUInt32 1 page0) 1
            (data.length + 1).toUInt32 data,
        frameChain (pageChain prev 0 (data.length + 1).toUInt32 1 page0) 1
          (data.length + 1).toUInt32 data) := by
  unfold appendPages
  have hsz := commit_array_size data
  rw [hsz, appendGo.eq_2]
  rw [commit_array_size]
  rw [ite_eq_right (by omega : ¬ ((0 : Nat) ≥ data.length + 1))]
  have hzero : ((0 : Nat) == 0) = true := by decide
  rw [hzero, ite_eq_left rfl]
  dsimp only
  have hz : Nat.toUInt32 0 = 0 := by decide
  rw [hz]
  rw [encode_pageBytes prev 0 (data.length + 1).toUInt32 1 page0 hpage, bind_ok]
  dsimp only
  have hfrom := append_from data page0 [] data
    (wal ++ pageBytes prev 0 (data.length + 1).toUInt32 1 page0)
    (pageChain prev 0 (data.length + 1).toUInt32 1 page0) data.length
    (by rw [List.nil_append]) hs (Nat.le_refl _)
  simp only [List.length_nil, Nat.zero_add] at hfrom
  rw [hfrom, ByteArray.append_assoc]

private theorem check_from (data : List ByteArray) (head tail : List ByteArray) (fuel : Nat)
    (hdata : head ++ tail = data) (hfuel : tail.length ≤ fuel)
    (hok : ∀ i (hi : i < data.length),
      verify (i + 1).toUInt32 data[i] = .ok () ∧ data[i].size = 4096) :
    checkGo (#[ByteArray.empty] ++ data.toArray) 4096 fuel (head.length + 1) = .ok () := by
  induction tail generalizing head fuel with
  | nil =>
    cases fuel with
    | zero =>
      rw [checkGo.eq_1, pure_ok]
    | succ _ =>
      have hsz := commit_array_size data
      have hlen : head.length + 1 = (#[ByteArray.empty] ++ data.toArray).size := by
        rw [hsz, ← hdata, List.length_append, List.length_nil]
      rw [checkGo.eq_2, ite_eq_left (by rw [hlen]; omega :
        head.length + 1 ≥ (#[ByteArray.empty] ++ data.toArray).size), pure_ok]
  | cons p ps ih =>
    cases fuel with
    | zero =>
      simp [List.length_cons] at hfuel
    | succ fuel =>
      have hsz := commit_array_size data
      have hlt : head.length + 1 < (#[ByteArray.empty] ++ data.toArray).size := by
        rw [hsz, ← hdata, List.length_append, List.length_cons]
        omega
      rw [checkGo.eq_2, ite_eq_right (by omega : ¬ head.length + 1 ≥
        (#[ByteArray.empty] ++ data.toArray).size)]
      rw [commit_at data head p ps hdata]
      dsimp only
      have hi : head.length < data.length := by
        rw [← hdata, List.length_append, List.length_cons]
        omega
      have hpair := hok head.length hi
      have hget : data[head.length] = p := by
        cases hdata
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp
      simp only [hget] at hpair
      have hne : (p.size != 4096) = false := by
        rw [hpair.2, bne_self_eq_false]
      rw [hne, ite_eq_right Bool.false_ne_true]
      rw [hpair.1, bind_ok]
      have hdata' : (head ++ [p]) ++ ps = data := by
        rw [List.append_assoc, List.singleton_append, hdata]
      have hfuel' : ps.length ≤ fuel := by
        simp [List.length_cons] at hfuel
        omega
      have hih := ih (head ++ [p]) fuel hdata' hfuel'
      have hlen : (head ++ [p]).length + 1 = head.length + 1 + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hlen] at hih
      exact hih

private theorem check_all (data : List ByteArray)
    (hok : ∀ i (hi : i < data.length),
      verify (i + 1).toUInt32 data[i] = .ok () ∧ data[i].size = 4096) :
    checkPages (#[ByteArray.empty] ++ data.toArray) 4096 = .ok () := by
  unfold checkPages
  rw [commit_array_size]
  exact check_from data [] data (data.length + 1) (by rw [List.nil_append])
    (by omega) hok

private theorem commit_pages (sealed0 page0 : ByteArray) (data : List ByteArray)
    (hsize0 : sealed0.size = 4096) (hpage0 : page0Of sealed0 = .ok header4096)
    (henc : Page0.encode (countHeader (data.length + 1).toUInt32) = .ok page0)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096)
    (hok : ∀ i (hi : i < data.length),
      verify (i + 1).toUInt32 data[i] = .ok () ∧ data[i].size = 4096) :
    commit { main := sealed0, wal := ByteArray.empty }
        (#[ByteArray.empty] ++ data.toArray) 1 =
      .ok {
        main := page0
        wal := encodeWalHeader 4096 1 ++
            pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0
              (data.length + 1).toUInt32 1 page0 ++
            frameBytes
              (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
                (data.length + 1).toUInt32 1 page0)
              1 (data.length + 1).toUInt32 data ++
            commitBytes
              (frameChain
                (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
                  (data.length + 1).toUInt32 1 page0)
                1 (data.length + 1).toUInt32 data)
              (data.length + 1).toUInt32 1 } := by
  unfold commit
  rw [commit_array_size]
  have hempty : ((data.length + 1) == 0) = false := by simp
  rw [hempty, ite_eq_right Bool.false_ne_true]
  have hov : (((1 : UInt64) + 1) == 0) = false := by decide
  rw [hov, ite_eq_right Bool.false_ne_true]
  rw [hpage0, bind_ok]
  have hps : header4096.pageSize = 4096 := by
    unfold header4096
    rfl
  rw [hps, toNat_4096, hsize0]
  dsimp only
  have hmod : (4096 % 4096 != 0) = false := by decide
  rw [hmod, ite_eq_right Bool.false_ne_true]
  rw [check_all data hok, bind_ok]
  have hsalt : (header4096.walSalt == 0) = true := by
    unfold header4096
    decide
  rw [hsalt, ite_eq_left rfl]
  have htxn : ((1 : UInt64) + 1) = 2 := by decide
  have hstamp :
      Page0.mk 4096 (data.length + 1).toUInt32 header4096.freelistHead
        header4096.cleanlyClosed false header4096.schemaVersion header4096.userVersion
        header4096.nextRelId header4096.nextTypeId header4096.nextIndexId
        header4096.nextConstraintId header4096.roots 1 2 =
        countHeader (data.length + 1).toUInt32 := by
    unfold countHeader header4096
    rfl
  rw [htxn, hstamp, henc, bind_ok]
  rw [openWal_empty, bind_ok]
  rw [append_all data page0 (encodeWalHeader 4096 1)
    (storedHeaderCrc (encodeWalHeader 4096 1)) hpage hs, bind_ok]
  unfold commitBytes
  rw [encodeFrame_commit, bind_ok]
  have hmain : overlay sealed0 page0 0 4096 = page0 :=
    overlay_page sealed0 page0 hsize0 hpage
  rw [hmain]
  rfl

private theorem size_pageBytes (prev pageId count : UInt32) (txnId : UInt64)
    (image : ByteArray) (h : image.size = 4096) :
    (pageBytes prev pageId count txnId image).size = 4128 := by
  unfold pageBytes
  rw [ByteArray.size_append, size_writeU32, size_frameBody, h]

private theorem size_commitBytes (prev count : UInt32) (txnId : UInt64) :
    (commitBytes prev count txnId).size = 32 := by
  unfold commitBytes
  rw [ByteArray.size_append, ByteArray.size_empty, size_writeU32, size_frameBody]

private theorem size_frameBytes (prev : UInt32) (pageId : Nat) (count : UInt32)
    (pages : List ByteArray) (hs : ∀ p ∈ pages, p.size = 4096) :
    (frameBytes prev pageId count pages).size = 4128 * pages.length := by
  induction pages generalizing prev pageId with
  | nil =>
    rw [frameBytes, ByteArray.size_empty, List.length_nil, Nat.mul_zero]
  | cons p ps ih =>
    rw [frameBytes.eq_2, ByteArray.size_append,
      size_pageBytes prev pageId.toUInt32 count 1 p (hs p List.mem_cons_self),
      ih (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1)
        (fun q hq => hs q (List.mem_cons_of_mem p hq)),
      List.length_cons]
    omega

private theorem extract_page_header (pre more : ByteArray) (prev pageId count : UInt32)
    (image : ByteArray) (_h : image.size = 4096) :
    (pre ++ pageBytes prev pageId count 1 image ++ more).extract pre.size (pre.size + 32) =
      writeU32 (frameBody { pageId, txnId := 1, flags := pageFlag, pageCount := count }) 4
        (frameCrc prev
          (frameBody { pageId, txnId := 1, flags := pageFlag, pageCount := count }) image) := by
  unfold pageBytes
  rw [ByteArray.append_assoc, ByteArray.append_assoc]
  rw [extract_after]
  have hsz :
      (writeU32 (frameBody { pageId, txnId := 1, flags := pageFlag, pageCount := count }) 4
        (frameCrc prev
          (frameBody { pageId, txnId := 1, flags := pageFlag, pageCount := count }) image)).size =
        32 := by
    rw [size_writeU32, size_frameBody]
  rw [extract_take _ _ 32 (by rw [← hsz]; exact Nat.le_refl _)]
  rw [← hsz]
  exact ByteArray.extract_zero_size

private theorem extract_page_image (pre more : ByteArray) (prev pageId count : UInt32)
    (image : ByteArray) (h : image.size = 4096) :
    (pre ++ pageBytes prev pageId count 1 image ++ more).extract (pre.size + 32)
        (pre.size + 32 + 4096) = image := by
  unfold pageBytes
  rw [ByteArray.append_assoc, ByteArray.append_assoc]
  have hj : pre.size + 32 + 4096 = pre.size + (32 + 4096) := by omega
  rw [hj, ByteArray.extract_append_size_add]
  have hsz :
      (writeU32 (frameBody { pageId, txnId := 1, flags := pageFlag, pageCount := count }) 4
        (frameCrc prev
          (frameBody { pageId, txnId := 1, flags := pageFlag, pageCount := count }) image)).size =
        32 := by
    rw [size_writeU32, size_frameBody]
  rw [← hsz, extract_after]
  rw [extract_take image more 4096 (by rw [← h]; exact Nat.le_refl _), ← h]
  exact ByteArray.extract_zero_size

private theorem scan_one (pre more : ByteArray) (prev pageId count : UInt32)
    (image : ByteArray) (acc : List Frame) (fuel : Nat) (h : image.size = 4096) :
    scanFrames (fuel + 1) 4096 (pre ++ pageBytes prev pageId count 1 image ++ more)
        pre.size prev acc =
      scanFrames fuel 4096 (pre ++ pageBytes prev pageId count 1 image ++ more)
        (pre.size + 4128) (pageChain prev pageId count 1 image)
        ({ offset := pre.size, pageId, txnId := 1, flags := pageFlag, pageCount := count,
           image, chain := pageChain prev pageId count 1 image } :: acc) := by
  have hfit : pre.size + 32 + 4096 ≤
      (pre ++ pageBytes prev pageId count 1 image ++ more).size := by
    rw [ByteArray.size_append, ByteArray.size_append, size_pageBytes prev pageId count 1 image h]
    omega
  have hstep := scan_page_step
    (pre ++ pageBytes prev pageId count 1 image ++ more) pre.size fuel prev pageId count 1 image
    acc hfit (extract_page_header pre more prev pageId count image h)
    (extract_page_image pre more prev pageId count image h)
  have h4128 : pre.size + 32 + 4096 = pre.size + 4128 := by omega
  rw [h4128] at hstep
  unfold pageChain
  exact hstep

private def pageFrames (offset pageId : Nat) (count : UInt32) (prev : UInt32) :
    List ByteArray → List Frame
  | [] => []
  | p :: ps =>
    let chain := pageChain prev pageId.toUInt32 count 1 p
    { offset, pageId := pageId.toUInt32, txnId := 1, flags := pageFlag, pageCount := count,
      image := p, chain := chain } ::
    pageFrames (offset + 4128) (pageId + 1) count chain ps

private theorem scan_pages (pre more : ByteArray) (prev : UInt32) (pageId : Nat)
    (count : UInt32) (pages : List ByteArray) (acc : List Frame) (fuel : Nat)
    (hs : ∀ p ∈ pages, p.size = 4096) :
    scanFrames (pages.length + fuel) 4096
        (pre ++ frameBytes prev pageId count pages ++ more) pre.size prev acc =
      scanFrames fuel 4096 (pre ++ frameBytes prev pageId count pages ++ more)
        (pre.size + 4128 * pages.length) (frameChain prev pageId count pages)
        ((pageFrames pre.size pageId count prev pages).reverse ++ acc) := by
  induction pages generalizing pre prev pageId acc fuel with
  | nil =>
    rw [List.length_nil, Nat.zero_add, frameBytes, frameChain, pageFrames, List.reverse_nil,
      List.nil_append, Nat.mul_zero, Nat.add_zero]
  | cons p ps ih =>
    have hp : p.size = 4096 := hs p List.mem_cons_self
    have hbytes :
        pre ++ frameBytes prev pageId count (p :: ps) ++ more =
        pre ++ pageBytes prev pageId.toUInt32 count 1 p ++
          (frameBytes (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1) count ps ++
            more) := by
      rw [frameBytes.eq_2, ByteArray.append_assoc, ByteArray.append_assoc,
        ← ByteArray.append_assoc]
    rw [hbytes]
    have hfuel : (p :: ps).length + fuel = ps.length + fuel + 1 := by
      rw [List.length_cons]
      omega
    rw [hfuel]
    have hone := scan_one pre
      (frameBytes (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1) count ps ++ more)
      prev pageId.toUInt32 count p acc (ps.length + fuel) hp
    rw [hone]
    have hih := ih (pre ++ pageBytes prev pageId.toUInt32 count 1 p)
      (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1)
      ({ offset := pre.size, pageId := pageId.toUInt32, txnId := 1, flags := pageFlag,
         pageCount := count, image := p,
         chain := pageChain prev pageId.toUInt32 count 1 p } :: acc) fuel
      (fun q hq => hs q (List.mem_cons_of_mem p hq))
    have hsz := size_pageBytes prev pageId.toUInt32 count 1 p hp
    have hoff : (pre ++ pageBytes prev pageId.toUInt32 count 1 p).size = pre.size + 4128 := by
      rw [ByteArray.size_append, hsz]
    rw [hoff] at hih
    have hassoc :
        pre ++ pageBytes prev pageId.toUInt32 count 1 p ++
          (frameBytes (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1) count ps ++ more) =
        (pre ++ pageBytes prev pageId.toUInt32 count 1 p) ++
          frameBytes (pageChain prev pageId.toUInt32 count 1 p) (pageId + 1) count ps ++ more := by
      rw [← ByteArray.append_assoc]
    rw [hassoc, hih, frameChain.eq_2, pageFrames.eq_2, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    have hoff2 : (pre.size + 4128) + 4128 * ps.length =
        pre.size + 4128 * (ps.length + 1) := by omega
    rw [List.length_cons, hoff2]

private theorem scan_stop (bytes : ByteArray) (offset fuel : Nat) (prev : UInt32)
    (acc : List Frame) (h : offset + 32 > bytes.size) :
    scanFrames (fuel + 1) 4096 bytes offset prev acc = acc.reverse := by
  rw [scanFrames.eq_2, ite_eq_left h]

private def commitWal (page0 : ByteArray) (data : List ByteArray) : ByteArray :=
  let count := (data.length + 1).toUInt32
  let prev0 := storedHeaderCrc (encodeWalHeader 4096 1)
  encodeWalHeader 4096 1 ++
    pageBytes prev0 0 count 1 page0 ++
    frameBytes (pageChain prev0 0 count 1 page0) 1 count data ++
    commitBytes (frameChain (pageChain prev0 0 count 1 page0) 1 count data) count 1

private def commitFrames (page0 : ByteArray) (data : List ByteArray) : List Frame :=
  let count := (data.length + 1).toUInt32
  let prev0 := storedHeaderCrc (encodeWalHeader 4096 1)
  let chain0 := pageChain prev0 0 count 1 page0
  { offset := 64, pageId := 0, txnId := 1, flags := pageFlag, pageCount := count,
    image := page0, chain := chain0 } ::
  pageFrames (64 + 4128) 1 count chain0 data ++
  [{ offset := 64 + 4128 * (data.length + 1), pageId := 0, txnId := 1, flags := commitFlag,
     pageCount := count, image := ByteArray.empty,
     chain := frameCrc (frameChain chain0 1 count data)
       (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := count })
       ByteArray.empty }]

private theorem commitWal_split (page0 : ByteArray) (data : List ByteArray) :
    commitWal page0 data =
      encodeWalHeader 4096 1 ++
        pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0 ++
        (frameBytes
            (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
              (data.length + 1).toUInt32 1 page0)
            1 (data.length + 1).toUInt32 data ++
          commitBytes
            (frameChain
              (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
                (data.length + 1).toUInt32 1 page0)
              1 (data.length + 1).toUInt32 data)
            (data.length + 1).toUInt32 1) := by
  unfold commitWal
  rw [ByteArray.append_assoc]

private theorem size_commitWal (page0 : ByteArray) (data : List ByteArray)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096) :
    (commitWal page0 data).size = 64 + 4128 * (data.length + 1) + 32 := by
  unfold commitWal
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, size_wal,
    size_pageBytes _ _ _ _ page0 hpage,
    size_frameBytes _ _ _ data hs, size_commitBytes]
  omega

private theorem extract_commit_header (pre : ByteArray) (prev count : UInt32) :
    (pre ++ commitBytes prev count 1).extract pre.size (pre.size + 32) =
      writeU32 (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := count }) 4
        (frameCrc prev
          (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := count })
          ByteArray.empty) := by
  unfold commitBytes
  rw [extract_after]
  have hsz :
      (writeU32 (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := count }) 4
        (frameCrc prev
          (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := count })
          ByteArray.empty)).size = 32 := by
    rw [size_writeU32, size_frameBody]
  rw [extract_take _ _ 32 (by rw [← hsz]; exact Nat.le_refl _)]
  rw [← hsz]
  exact ByteArray.extract_zero_size

private theorem scan_at (page0 : ByteArray) (data : List ByteArray) (fuel : Nat)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096) :
    scanFrames (data.length + 3 + fuel) 4096 (commitWal page0 data) 64
        (storedHeaderCrc (encodeWalHeader 4096 1)) [] =
      commitFrames page0 data := by
  have h64 := size_wal 4096 1
  rw [commitWal_split, ← h64]
  have hone := scan_one (encodeWalHeader 4096 1)
    (frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
        (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
      commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
        (data.length + 1).toUInt32 1)
    (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 page0 []
    (data.length + 2 + fuel) hpage
  have hfuel1 : data.length + 3 + fuel = data.length + 2 + fuel + 1 := by omega
  rw [hfuel1, hone]
  have hfuel2 : data.length + 2 + fuel = data.length + (2 + fuel) := by omega
  rw [hfuel2]
  have hpages := scan_pages
    (encodeWalHeader 4096 1 ++
      pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0)
    (commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
        (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
      (data.length + 1).toUInt32 1)
    (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0)
    1 (data.length + 1).toUInt32 data
    ([{ offset := (encodeWalHeader 4096 1).size, pageId := 0, txnId := 1, flags := pageFlag,
        pageCount := (data.length + 1).toUInt32, image := page0,
        chain := pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0 }] : List Frame)
    (2 + fuel) hs
  have hpre : (encodeWalHeader 4096 1 ++
      pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
        page0).size =
      (encodeWalHeader 4096 1).size + 4128 := by
    rw [ByteArray.size_append, size_pageBytes _ _ _ _ page0 hpage]
  rw [hpre] at hpages
  have hassoc :
      encodeWalHeader 4096 1 ++
        pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0 ++
        (frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
            (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
          commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
              (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
            (data.length + 1).toUInt32 1) =
      (encodeWalHeader 4096 1 ++
          pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
            page0) ++
        frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
        commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
            (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
          (data.length + 1).toUInt32 1 := by
    rw [← ByteArray.append_assoc]
  rw [hassoc, hpages]
  have hpre2 : (encodeWalHeader 4096 1).size + 4128 + 4128 * data.length =
      (encodeWalHeader 4096 1 ++
          pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
            page0 ++
        frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data).size := by
    rw [ByteArray.size_append, ByteArray.size_append, h64,
      size_pageBytes _ _ _ _ page0 hpage, size_frameBytes _ _ _ data hs]
  have hfit : (encodeWalHeader 4096 1).size + 4128 + 4128 * data.length + 32 ≤
      ((encodeWalHeader 4096 1 ++
            pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
              page0) ++
          frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
            (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
        commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
            (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
          (data.length + 1).toUInt32 1).size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, h64,
      size_pageBytes _ _ _ _ page0 hpage, size_frameBytes _ _ _ data hs, size_commitBytes]
    omega
  have hraw := extract_commit_header
    (encodeWalHeader 4096 1 ++
      pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0 ++
      frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
        (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
    (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
      (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
    (data.length + 1).toUInt32
  have hcomm := scan_commit_step
    ((encodeWalHeader 4096 1 ++
        pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0) ++
      frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
        (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
      commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
        (data.length + 1).toUInt32 1)
    ((encodeWalHeader 4096 1).size + 4128 + 4128 * data.length) (fuel + 1) 
    (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
      (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
    0 (data.length + 1).toUInt32 1
    ((pageFrames ((encodeWalHeader 4096 1).size + 4128) 1 (data.length + 1).toUInt32
      (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0)
      data).reverse ++
      [{ offset := (encodeWalHeader 4096 1).size, pageId := 0, txnId := 1, flags := pageFlag,
         pageCount := (data.length + 1).toUInt32, image := page0,
         chain := pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
           (data.length + 1).toUInt32 1 page0 }])
    hfit (by rw [← hpre2] at hraw; exact hraw)
  have hfuel3 : 2 + fuel = fuel + 1 + 1 := by omega
  rw [hfuel3, hcomm]
  have hstop : (encodeWalHeader 4096 1).size + 4128 + 4128 * data.length + 32 + 32 >
      ((encodeWalHeader 4096 1 ++
          pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
            page0) ++
        frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
        commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
            (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
          (data.length + 1).toUInt32 1).size := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, h64,
      size_pageBytes _ _ _ _ page0 hpage, size_frameBytes _ _ _ data hs, size_commitBytes]
    omega
  have hdone := scan_stop
    ((encodeWalHeader 4096 1 ++
        pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0) ++
      frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
        (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
      commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
        (data.length + 1).toUInt32 1)
    ((encodeWalHeader 4096 1).size + 4128 + 4128 * data.length + 32) fuel
    (frameCrc
      (frameChain
        (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0)
        1 (data.length + 1).toUInt32 data)
      (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := (data.length + 1).toUInt32 })
      ByteArray.empty)
    ({ offset := (encodeWalHeader 4096 1).size + 4128 + 4128 * data.length, pageId := 0,
       txnId := 1, flags := commitFlag, pageCount := (data.length + 1).toUInt32,
       image := ByteArray.empty,
       chain := frameCrc (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
           (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
         (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := (data.length + 1).toUInt32 })
           ByteArray.empty } ::
      ((pageFrames ((encodeWalHeader 4096 1).size + 4128) 1 (data.length + 1).toUInt32
        (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0) data).reverse ++
        [{ offset := (encodeWalHeader 4096 1).size, pageId := 0, txnId := 1, flags := pageFlag,
           pageCount := (data.length + 1).toUInt32, image := page0,
           chain := pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
             (data.length + 1).toUInt32 1 page0 }]))
    hstop
  rw [hdone, h64]
  unfold commitFrames
  dsimp only
  rw [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.reverse_singleton,
    List.singleton_append, List.cons_append]
  have hoff : 64 + 4128 + 4128 * data.length = 64 + 4128 * (data.length + 1) := by omega
  rw [hoff, List.cons_append]

private theorem u32_eq_false (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a ≠ b) :
    (a.toUInt32 == b.toUInt32) = false := by
  simp only [beq_eq_false_iff_ne]
  intro hab
  apply h
  rw [← toNat_toUInt32_of_lt a ha, ← toNat_toUInt32_of_lt b hb]
  exact congrArg UInt32.toNat hab

private theorem u32_bne_of_ne (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a ≠ b) :
    (a.toUInt32 != b.toUInt32) = true := by
  have hbeq := u32_eq_false a b ha hb h
  unfold bne
  rw [hbeq]
  decide

private theorem committed_reset (pages : List Frame) (commit : Frame) (acc kept : List Frame)
    (hc : (commit.flags == commitFlag) = true)
    (hp : ∀ f ∈ pages, (f.flags == commitFlag) = false) :
    committedPrefix (pages ++ [commit]) acc kept = acc ++ pages ++ [commit] := by
  induction pages generalizing acc kept with
  | nil =>
    rw [List.nil_append, committedPrefix.eq_2, hc, ite_eq_left rfl, committedPrefix.eq_1,
      List.append_nil]
  | cons f fs ih =>
    rw [List.cons_append, committedPrefix.eq_2]
    have hf := hp f List.mem_cons_self
    rw [hf, ite_eq_right Bool.false_ne_true]
    rw [ih (acc ++ [f]) kept (fun g hg => hp g (List.mem_cons_of_mem f hg))]
    have hre : (acc ++ [f]) ++ fs = acc ++ (f :: fs) := by
      rw [List.append_assoc, List.singleton_append]
    rw [hre]

private theorem pageFrames_not_commit (offset pageId : Nat) (count prev : UInt32)
    (ps : List ByteArray) (f : Frame) (hf : f ∈ pageFrames offset pageId count prev ps) :
    (f.flags == commitFlag) = false := by
  induction ps generalizing offset pageId prev f with
  | nil =>
    simp [pageFrames] at hf
  | cons p ps ih =>
    rw [pageFrames.eq_2, List.mem_cons] at hf
    rcases hf with rfl | hf
    · change (pageFlag == commitFlag) = false
      decide
    · exact ih (offset + 4128) (pageId + 1) (pageChain prev pageId.toUInt32 count 1 p) f hf

private theorem committed_frames (page0 : ByteArray) (data : List ByteArray) :
    committedPrefix (commitFrames page0 data) [] [] = commitFrames page0 data := by
  unfold commitFrames
  dsimp only
  apply committed_reset
  · change (commitFlag == commitFlag) = true
    decide
  · intro f hf
    rw [List.mem_cons] at hf
    rcases hf with rfl | hf
    · change (pageFlag == commitFlag) = false
      decide
    · exact pageFrames_not_commit (64 + 4128) 1 (data.length + 1).toUInt32
        (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0) data f hf

private def keepPage (acc : List (UInt32 × ByteArray)) (frame : Frame) :
    List (UInt32 × ByteArray) :=
  if frame.flags == pageFlag then
    (frame.pageId, frame.image) :: acc.filter fun item => item.1 != frame.pageId
  else
    acc

private theorem latestPages_fold (frames : List Frame) :
    latestPages frames = frames.foldl keepPage [] := by
  unfold latestPages
  rfl

private def pageImages (pageId : Nat) : List ByteArray → List (UInt32 × ByteArray)
  | [] => []
  | p :: ps => (pageId.toUInt32, p) :: pageImages (pageId + 1) ps

private theorem pageImages_mem (pageId : Nat) (ps : List ByteArray) (item : UInt32 × ByteArray)
    (h : item ∈ pageImages pageId ps) :
    ∃ i, i < ps.length ∧ item.1 = (pageId + i).toUInt32 := by
  induction ps generalizing pageId item with
  | nil =>
    simp [pageImages] at h
  | cons p ps ih =>
    rw [pageImages.eq_2, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by rw [List.length_cons]; omega, by rw [Nat.add_zero]⟩
    · rcases ih (pageId + 1) item h with ⟨i, hi, hid⟩
      refine ⟨i + 1, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · have hidx : (pageId + 1) + i = pageId + (i + 1) := by omega
        rw [hid, hidx]

private theorem latest_range (pageId : Nat) (ps : List ByteArray)
    (acc : List (UInt32 × ByteArray)) (offset : Nat) (count prev : UInt32)
    (hbound : pageId + ps.length < 2 ^ 32)
    (hfresh : ∀ item ∈ acc, ∀ i, i < ps.length → (item.1 == (pageId + i).toUInt32) = false) :
    (pageFrames offset pageId count prev ps).foldl keepPage acc =
      (pageImages pageId ps).reverse ++ acc := by
  induction ps generalizing pageId prev offset acc with
  | nil =>
    rw [pageFrames, List.foldl_nil, pageImages, List.reverse_nil, List.nil_append]
  | cons p ps ih =>
    rw [pageFrames.eq_2, List.foldl_cons]
    have hflag : (pageFlag == pageFlag) = true := by decide
    have hfilt : acc.filter (fun item => item.1 != pageId.toUInt32) = acc := by
      rw [List.filter_eq_self]
      intro item hmem
      have heq := hfresh item hmem 0 (by rw [List.length_cons]; omega)
      rw [Nat.add_zero] at heq
      unfold bne
      rw [heq]
      decide
    have hstep : keepPage acc { offset := offset, pageId := pageId.toUInt32, txnId := 1, flags := pageFlag, pageCount := count, image := p, chain := pageChain prev pageId.toUInt32 count 1 p } = (pageId.toUInt32, p) :: acc := by
      unfold keepPage
      dsimp only
      rw [hflag, ite_eq_left rfl, hfilt]
    have hbound' : (pageId + 1) + ps.length < 2 ^ 32 := by
      rw [List.length_cons] at hbound
      omega
    have hfresh' : ∀ item ∈ (pageId.toUInt32, p) :: acc, ∀ i, i < ps.length →
        (item.1 == ((pageId + 1) + i).toUInt32) = false := by
      intro item hmem i hi
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have ha : pageId < 2 ^ 32 := by
          rw [List.length_cons] at hbound
          omega
        have hb : (pageId + 1) + i < 2 ^ 32 := by omega
        exact u32_eq_false pageId ((pageId + 1) + i) ha hb (by omega)
      · have hidx : pageId + (i + 1) = (pageId + 1) + i := by omega
        rw [← hidx]
        exact hfresh item hmem (i + 1) (by rw [List.length_cons]; omega)
    have hih := ih (pageId + 1) ((pageId.toUInt32, p) :: acc) (offset + 4128)
      (pageChain prev pageId.toUInt32 count 1 p) hbound' hfresh'
    rw [hstep, hih, pageImages.eq_2, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem latest_commit (page0 : ByteArray) (data : List ByteArray)
    (hcount : data.length + 1 < 2 ^ 32) :
    latestPages (commitFrames page0 data) = (pageImages 1 data).reverse ++ [(0, page0)] := by
  rw [latestPages_fold]
  unfold commitFrames
  dsimp only
  rw [List.cons_append, List.foldl_cons]
  have hflag : (pageFlag == pageFlag) = true := by decide
  have hhead : keepPage [] { offset := 64, pageId := 0, txnId := 1, flags := pageFlag, pageCount := (data.length + 1).toUInt32, image := page0, chain := pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0 } = [(0, page0)] := by
    unfold keepPage
    rw [hflag, ite_eq_left rfl, List.filter_nil]
  rw [hhead, List.foldl_append]
  have hfresh : ∀ item ∈ [(0, page0)], ∀ i, i < data.length →
      (item.1 == (1 + i).toUInt32) = false := by
    intro item hmem i hi
    rw [List.mem_singleton] at hmem
    cases hmem
    have hb : 1 + i < 2 ^ 32 := by omega
    exact u32_eq_false 0 (1 + i) (by decide) hb (by omega)
  have hbound : 1 + data.length < 2 ^ 32 := by omega
  have hrange := latest_range 1 data [(0, page0)] (64 + 4128) (data.length + 1).toUInt32
    (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0)
    hbound hfresh
  rw [hrange, List.foldl_cons, List.foldl_nil]
  have hc : (commitFlag == pageFlag) = false := by decide
  have hskip : keepPage ((pageImages 1 data).reverse ++ [(0, page0)]) { offset := 64 + 4128 * (data.length + 1), pageId := 0, txnId := 1, flags := commitFlag, pageCount := (data.length + 1).toUInt32, image := ByteArray.empty, chain := frameCrc (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data) (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := (data.length + 1).toUInt32 }) ByteArray.empty } = (pageImages 1 data).reverse ++ [(0, page0)] := by
    unfold keepPage
    rw [hc, ite_eq_right Bool.false_ne_true]
  rw [hskip]

private theorem lookup_page0 (page0 : ByteArray) (data : List ByteArray)
    (hcount : data.length + 1 < 2 ^ 32) :
    ((pageImages 1 data).reverse ++ [(0, page0)]).lookup 0 = some page0 := by
  rw [List.lookup_append]
  have hnone : ((pageImages 1 data).reverse).lookup 0 = none := by
    rw [List.lookup_eq_none_iff]
    intro item hmem
    rw [List.mem_reverse] at hmem
    rcases pageImages_mem 1 data item hmem with ⟨i, _hi, hid⟩
    rw [hid]
    have hb : 1 + i < 2 ^ 32 := by omega
    exact u32_bne_of_ne 0 (1 + i) (by decide) hb (by omega)
  rw [hnone, List.lookup_cons_self, Option.none_or]

private theorem scan_commit (page0 : ByteArray) (data : List ByteArray)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096) :
    scan (commitWal page0 data) = .ok { header := { pageSize := 4096, salt := 1, headerCrc := storedHeaderCrc (encodeWalHeader 4096 1) }, frames := commitFrames page0 data } := by
  have hscan := scan_prefix 1
    (pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1 page0 ++
      (frameBytes (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
          (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data ++
        commitBytes (frameChain (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0
            (data.length + 1).toUInt32 1 page0) 1 (data.length + 1).toUInt32 data)
          (data.length + 1).toUInt32 1))
  rw [commitWal_split, ByteArray.append_assoc, hscan, ← ByteArray.append_assoc,
    ← commitWal_split, ← headerCrc_stored 1]
  have hsz := size_commitWal page0 data hpage hs
  have hfuel : data.length + 3 + ((commitWal page0 data).size - (data.length + 3)) =
      (commitWal page0 data).size := by
    rw [hsz]
    omega
  have hat := scan_at page0 data ((commitWal page0 data).size - (data.length + 3)) hpage hs
  rw [hfuel] at hat
  rw [hat]

private theorem page0_front (page0 rest : ByteArray) (c : UInt32) (hsize : page0.size = 4096)
    (hbytes : ∀ i, i < 4096 - 8 → page0.get! i = (encodeBody (countHeader c)).get! i)
    (hdec : Page0.decode page0 = .ok (countHeader c)) :
    page0Of (page0 ++ rest) = .ok (countHeader c) := by
  unfold page0Of
  rw [readU32?_append_left page0 rest 12 (by rw [hsize]; decide)]
  rw [sealed_read page0 (encodeBody (countHeader c)) hsize (size_body c) hbytes 12 (by decide)
    (read_body_out c 12 (by decide) (Or.inl (by decide)) (by decide) read_size_4096)]
  dsimp only
  rw [toNat_4096]
  have hlt : ¬ (page0 ++ rest).size < 4096 := by
    rw [ByteArray.size_append, hsize]
    omega
  have hcond : (!allowedPage 4096 || decide ((page0 ++ rest).size < 4096)) = false := by
    rw [show allowedPage 4096 = true from allowed_4096, Bool.not_true, decide_eq_false hlt]
    decide
  rw [hcond, ite_eq_right Bool.false_ne_true]
  have hex : (page0 ++ rest).extract 0 4096 = page0 := by
    rw [← hsize]
    exact ByteArray.extract_append_eq_left (hi := rfl)
  rw [hex, hdec]

private def install (count : Nat) (main : ByteArray) : UInt32 × ByteArray → Except FormatError ByteArray :=
  fun (id, image) => do
    let idNat := id.toNat
    if idNat == 0 || idNat ≥ count then
      pure main
    else do
      let () ← verify id image
      pure (writeAll main (idNat * 4096) image)

private theorem install_zero (count : Nat) (main page0 : ByteArray) :
    install count main (0, page0) = pure main := by
  unfold install
  dsimp only
  have hzero : ((0 : UInt32).toNat == 0) = true := by decide
  rw [hzero, Bool.true_or, ite_eq_left rfl]

private theorem install_write (count start : Nat) (pre post src : ByteArray)
    (hstart : 0 < start) (hlt : start < count) (hbound : start < 2 ^ 32)
    (hsz : src.size = 4096) (hpre : pre.size = start * 4096)
    (hver : verify start.toUInt32 src = .ok ()) :
    install count ((pre ++ zeros 4096) ++ post) (start.toUInt32, src) =
      pure ((pre ++ src) ++ post) := by
  unfold install
  dsimp only
  rw [toNat_toUInt32_of_lt start hbound]
  have hzero : (start == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hge : decide (start ≥ count) = false := decide_eq_false (by omega)
  have hor : (start == 0 || decide (start ≥ count)) = false := by
    rw [hzero, hge]
    decide
  rw [hor, ite_eq_right Bool.false_ne_true, hver, bind_ok, ← hpre,
    writeAll_replace pre (zeros 4096) post src (by rw [size_zeros, hsz])]

private theorem blocks_hole (lead ps : List ByteArray) :
    blocks ((lead ++ [zeros 4096]) ++ ps) = (blocks lead ++ zeros 4096) ++ blocks ps := by
  rw [blocks_append, blocks_append]
  have hone : blocks [zeros 4096] = zeros 4096 := by
    rw [blocks, blocks, ByteArray.append_empty]
  rw [hone]

private theorem blocks_cons_page (lead : List ByteArray) (p : ByteArray) (ps : List ByteArray) :
    (blocks lead ++ p) ++ blocks ps = blocks (lead ++ (p :: ps)) := by
  have hone : blocks lead ++ p = blocks (lead ++ [p]) := by
    rw [blocks_append, blocks, blocks, ByteArray.append_empty]
  rw [hone, ← blocks_append, List.append_assoc, List.singleton_append]

private theorem commit_base (page0 : ByteArray) (data : List ByteArray) (hpage : page0.size = 4096) :
    (if page0.size ≥ (data.length + 1) * 4096 then page0.extract 0 ((data.length + 1) * 4096)
      else page0 ++ zeros ((data.length + 1) * 4096 - page0.size)) =
      blocks (page0 :: List.replicate data.length (zeros 4096)) := by
  by_cases hdata : data.length = 0
  · have hnil : data = [] := List.eq_nil_of_length_eq_zero hdata
    rw [hnil, List.length_nil, Nat.zero_add, Nat.one_mul, hpage, List.replicate_zero,
      ite_eq_left (by decide : (4096 : Nat) ≥ 4096), blocks, blocks]
    rw [← hpage]
    rw [ByteArray.extract_zero_size, ByteArray.append_empty]
  · have hlt : ¬ page0.size ≥ (data.length + 1) * 4096 := by
      rw [hpage]
      omega
    rw [ite_eq_right hlt]
    have hneed : (data.length + 1) * 4096 - page0.size = data.length * 4096 := by
      rw [hpage]
      omega
    rw [hneed, zeros_blocks, blocks]

private theorem apply_pending (start : Nat) (lead pending : List ByteArray) (count : Nat)
    (hstart : 0 < start) (hpre : lead.length = start)
    (hsz : ∀ p ∈ lead, p.size = 4096) (hs : ∀ p ∈ pending, p.size = 4096)
    (hcount : start + pending.length ≤ count) (hbound : start + pending.length < 2 ^ 32)
    (hverify : ∀ i (hi : i < pending.length),
      verify (start + i).toUInt32 (pending[i]'hi) = .ok ()) :
    ((pageImages start pending).reverse).foldlM (install count)
        (blocks (lead ++ List.replicate pending.length (zeros 4096))) =
      .ok (blocks (lead ++ pending)) := by
  induction pending generalizing start lead with
  | nil =>
    rw [pageImages, List.reverse_nil, List.foldlM_nil, List.length_nil, List.replicate_zero,
      List.append_nil, pure_ok]
  | cons p ps ih =>
    rw [pageImages.eq_2, List.reverse_cons, List.foldlM_append]
    have hrep : lead ++ List.replicate (ps.length + 1) (zeros 4096) =
        (lead ++ [zeros 4096]) ++ List.replicate ps.length (zeros 4096) := by
      rw [List.replicate_succ, List.append_assoc, List.singleton_append]
    have hlen : (p :: ps).length = ps.length + 1 := by
      rw [List.length_cons]
    rw [hlen, hrep]
    have hsz' : ∀ q ∈ lead ++ [zeros 4096], q.size = 4096 := by
      intro q hq
      rw [List.mem_append] at hq
      rcases hq with hq | hq
      · exact hsz q hq
      · rw [List.mem_singleton] at hq
        rw [hq]
        exact size_zeros _
    have hih := ih (start + 1) (lead ++ [zeros 4096]) (by omega)
      (by rw [List.length_append, List.length_singleton, hpre]) hsz'
      (fun q hq => hs q (List.mem_cons_of_mem p hq))
      (by rw [List.length_cons] at hcount; omega)
      (by rw [List.length_cons] at hbound; omega)
      (by
        intro i hi
        have hv := hverify (i + 1) (by rw [List.length_cons]; omega)
        have hidx : start + (i + 1) = start + 1 + i := by omega
        rw [hidx] at hv
        exact hv)
    rw [hih, bind_ok, List.foldlM_cons]
    simp only [List.foldlM_nil, bind_pure]
    have hshape := blocks_hole lead ps
    rw [hshape]
    have hp : p.size = 4096 := hs p List.mem_cons_self
    have hpreSize : (blocks lead).size = start * 4096 := by
      rw [size_blocks lead hsz, hpre]
    have hver : verify start.toUInt32 p = .ok () := by
      have hv := hverify 0 (by rw [List.length_cons]; omega)
      rw [Nat.add_zero] at hv
      exact hv
    have hwrite := install_write count start (blocks lead) (blocks ps) p hstart
      (by rw [List.length_cons] at hcount; omega) (by omega) hp hpreSize hver
    rw [hwrite, blocks_cons_page, pure_ok]

private theorem applyPages_install (main : ByteArray) (count : Nat)
    (pages : List (UInt32 × ByteArray)) :
    applyPages main 4096 count pages =
      pages.foldlM (install count)
        (if main.size ≥ count * 4096 then main.extract 0 (count * 4096)
          else main ++ zeros (count * 4096 - main.size)) := by
  unfold applyPages install
  rfl

private theorem apply_commit (page0 : ByteArray) (data : List ByteArray)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096)
    (hbound : data.length + 1 < 2 ^ 32)
    (hverify : ∀ i (hi : i < data.length),
      verify (1 + i).toUInt32 (data[i]'hi) = .ok ()) :
    applyPages page0 4096 (data.length + 1)
        ((pageImages 1 data).reverse ++ [(0, page0)]) =
      .ok (blocks (page0 :: data)) := by
  rw [applyPages_install, commit_base page0 data hpage]
  have hcons : page0 :: List.replicate data.length (zeros 4096) =
      [page0] ++ List.replicate data.length (zeros 4096) := by
    rw [List.singleton_append]
  rw [hcons, List.foldlM_append]
  have hsz0 : ∀ q ∈ [page0], q.size = 4096 := by
    intro q hq
    rw [List.mem_singleton] at hq
    rw [hq]
    exact hpage
  have hpend := apply_pending 1 [page0] data (data.length + 1) (by decide)
    (by rw [List.length_singleton]) hsz0 hs (by omega) (by omega) hverify
  have hjoin : [page0] ++ data = page0 :: data := by
    rw [List.singleton_append]
  rw [hjoin] at hpend
  rw [hpend, bind_ok, List.foldlM_cons]
  simp only [List.foldlM_nil, bind_pure]
  rw [install_zero, pure_ok]

private def commitTail (page0 : ByteArray) (data : List ByteArray) : Frame :=
  let count := (data.length + 1).toUInt32
  let prev0 := storedHeaderCrc (encodeWalHeader 4096 1)
  let chain0 := pageChain prev0 0 count 1 page0
  { offset := 64 + 4128 * (data.length + 1), pageId := 0, txnId := 1, flags := commitFlag, pageCount := count, image := ByteArray.empty, chain := frameCrc (frameChain chain0 1 count data) (frameBody { pageId := 0, txnId := 1, flags := commitFlag, pageCount := count }) ByteArray.empty }

private theorem commit_last (page0 : ByteArray) (data : List ByteArray) :
    (commitFrames page0 data).getLast? = some (commitTail page0 data) := by
  unfold commitFrames commitTail
  dsimp only
  rw [List.getLast?_concat]

private theorem recover_commit (page0 : ByteArray) (data : List ByteArray)
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096)
    (hbound : data.length + 1 < 2 ^ 32)
    (hverify : ∀ i (hi : i < data.length),
      verify (1 + i).toUInt32 (data[i]'hi) = .ok ())
    (hbytes : ∀ i, i < 4096 - 8 →
      page0.get! i = (encodeBody (countHeader (data.length + 1).toUInt32)).get! i)
    (hdec : Page0.decode page0 = .ok (countHeader (data.length + 1).toUInt32))
    (henc : Page0.encode (countHeader (data.length + 1).toUInt32) = .ok page0) :
    recover { main := page0, wal := commitWal page0 data } =
      .ok { main := blocks (page0 :: data), wal := ByteArray.empty } := by
  have hpage0 := page0_count page0 (data.length + 1).toUInt32 hpage hbytes hdec
  unfold recover
  have hne : ((commitWal page0 data).size == 0) = false := by
    rw [size_commitWal page0 data hpage hs]
    simp only [beq_eq_false_iff_ne]
    omega
  rw [hne, ite_eq_right Bool.false_ne_true]
  have hlt : ¬ (commitWal page0 data).size < 64 := by
    rw [size_commitWal page0 data hpage hs]
    omega
  rw [ite_eq_right hlt, hpage0, bind_ok, scan_commit page0 data hpage hs, bind_ok]
  dsimp only
  rw [committed_frames page0 data, commit_last page0 data]
  dsimp only
  have hsalt : ((countHeader (data.length + 1).toUInt32).walSalt != 0 &&
      (countHeader (data.length + 1).toUInt32).walSalt == 1) = true := by
    unfold countHeader
    change (((1 : UInt64) != 0) && ((1 : UInt64) == 1)) = true
    decide
  rw [hsalt, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hpageCount : (commitTail page0 data).pageCount = (data.length + 1).toUInt32 := by
    unfold commitTail
    rfl
  have hpc : ((commitTail page0 data).pageCount == 0) = false := by
    rw [hpageCount]
    exact u32_eq_false (data.length + 1) 0 hbound (by decide) (by omega)
  rw [hpc, ite_eq_right Bool.false_ne_true]
  rw [latest_commit page0 data hbound, lookup_page0 page0 data hbound]
  dsimp only
  rw [hdec, bind_ok]
  have htxnId : (commitTail page0 data).txnId = 1 := by
    unfold commitTail
    rfl
  have hnext : (countHeader (data.length + 1).toUInt32).nextTxnId = 2 := by
    unfold countHeader
    rfl
  have hstamp :
      Page0.mk (countHeader (data.length + 1).toUInt32).pageSize (data.length + 1).toUInt32
        (countHeader (data.length + 1).toUInt32).freelistHead
        (countHeader (data.length + 1).toUInt32).cleanlyClosed
        (countHeader (data.length + 1).toUInt32).checkpointCoversWal
        (countHeader (data.length + 1).toUInt32).schemaVersion
        (countHeader (data.length + 1).toUInt32).userVersion
        (countHeader (data.length + 1).toUInt32).nextRelId
        (countHeader (data.length + 1).toUInt32).nextTypeId
        (countHeader (data.length + 1).toUInt32).nextIndexId
        (countHeader (data.length + 1).toUInt32).nextConstraintId
        (countHeader (data.length + 1).toUInt32).roots
        (countHeader (data.length + 1).toUInt32).walSalt 2 =
        countHeader (data.length + 1).toUInt32 := by
    unfold countHeader
    rfl
  rw [hpageCount, htxnId, hnext, later_two, hstamp, henc, bind_ok]
  have hps : (countHeader (data.length + 1).toUInt32).pageSize = 4096 := by
    unfold countHeader header4096
    rfl
  rw [hps, toNat_4096, toNat_toUInt32_of_lt (data.length + 1) hbound,
    apply_commit page0 data hpage hs hbound hverify, bind_ok]
  have hshape : blocks (page0 :: data) = (ByteArray.empty ++ page0) ++ blocks data := by
    rw [blocks, ByteArray.empty_append]
  have hrep := writeAll_replace ByteArray.empty page0 (blocks data) page0 rfl
  rw [ByteArray.size_empty] at hrep
  rw [hshape, hrep, ← hshape]
  rfl

private theorem snap_chunks {blob : ByteArray} {pages : Array ByteArray}
    (h : SnapFit blob 0 1 pages) :
    (∀ p ∈ pages.toList, p.size = 4096) ∧
    (∀ i (hi : i < pages.toList.length),
      verify (i + 1).toUInt32 (pages.toList[i]'hi) = .ok () ∧
        (pages.toList[i]'hi).size = 4096) ∧
    (∀ i (hi : i < pages.toList.length),
      SealedChunk (1 + i).toUInt32 (chunkOf (pages.toList[i]'hi)) (pages.toList[i]'hi)) ∧
    pages.toList.foldl (fun acc p => acc ++ chunkOf p) ByteArray.empty =
      blob.extract 0 blob.size := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    rcases snap_index h i (by rw [Array.length_toList] at hi; exact hi) with ⟨_chunk, hch⟩
    exact hch.size
  · intro i hi
    rcases snap_index h i (by rw [Array.length_toList] at hi; exact hi) with ⟨_chunk, hch⟩
    refine ⟨?_, hch.size⟩
    have hidx : (1 + i).toUInt32 = (i + 1).toUInt32 := by
      rw [show 1 + i = i + 1 by omega]
    rw [← hidx]
    exact hch.ok
  · intro i hi
    rcases snap_index h i (by rw [Array.length_toList] at hi; exact hi) with ⟨chunk, hch⟩
    have hc := chunkOf_sealed hch
    rw [← hc] at hch
    exact hch
  · have hj := snap_join h
    unfold joinChunks at hj
    rw [← Array.foldl_toList] at hj
    exact hj

private theorem commit_wal (page0 : ByteArray) (data : List ByteArray) :
    encodeWalHeader 4096 1 ++
        pageBytes (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
          page0 ++
        frameBytes
          (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
            page0)
          1 (data.length + 1).toUInt32 data ++
        commitBytes
          (frameChain
            (pageChain (storedHeaderCrc (encodeWalHeader 4096 1)) 0 (data.length + 1).toUInt32 1
              page0)
            1 (data.length + 1).toUInt32 data)
          (data.length + 1).toUInt32 1 =
      commitWal page0 data := by
  unfold commitWal
  rfl

private theorem read_blocks (page0 : ByteArray) (data : List ByteArray)
    (records : List (String × List UInt8))
    (hpage : page0.size = 4096) (hs : ∀ p ∈ data, p.size = 4096)
    (hbound : data.length + 1 < 2 ^ 32)
    (hbytes : ∀ i, i < 4096 - 8 →
      page0.get! i = (encodeBody (countHeader (data.length + 1).toUInt32)).get! i)
    (hdec : Page0.decode page0 = .ok (countHeader (data.length + 1).toUInt32))
    (henc : Page0.encode (countHeader (data.length + 1).toUInt32) = .ok page0)
    (hverify : ∀ i (hi : i < data.length),
      verify (1 + i).toUInt32 (data[i]'hi) = .ok ())
    (hseal : ∀ i (hi : i < data.length),
      SealedChunk (1 + i).toUInt32 (chunkOf (data[i]'hi)) (data[i]'hi))
    (hjoin : data.foldl (fun acc p => acc ++ chunkOf p) ByteArray.empty = snapshotBlob records)
    (hparse : ∀ name payload, (name, payload) ∈ records →
      name.toByteArray.size < 2 ^ 32 ∧ payload.length < 2 ^ 32)
    (hempty : data.length = 0 → records = []) :
    readSnapshot { main := page0, wal := commitWal page0 data } = .ok records := by
  unfold readSnapshot
  rw [recover_commit page0 data hpage hs hbound hverify hbytes hdec henc, bind_ok]
  dsimp only
  have hmain : blocks (page0 :: data) = page0 ++ blocks data := by
    rw [blocks]
  rw [hmain]
  have hfront := page0_front page0 (blocks data) (data.length + 1).toUInt32 hpage hbytes hdec
  rw [hfront, bind_ok]
  have hpc : (countHeader (data.length + 1).toUInt32).pageCount = (data.length + 1).toUInt32 := by
    unfold countHeader
    rfl
  rw [hpc, toNat_toUInt32_of_lt (data.length + 1) hbound]
  by_cases hdata : data.length = 0
  · rw [ite_eq_left (by omega : data.length + 1 ≤ 1), pure_ok, hempty hdata]
  · rw [ite_eq_right (by omega : ¬ data.length + 1 ≤ 1)]
    unfold readChunks
    have hps : (countHeader (data.length + 1).toUInt32).pageSize = 4096 := by
      unfold countHeader header4096
      rfl
    rw [hps, toNat_4096]
    have hlist : blocks ([page0] ++ data) = page0 ++ blocks data := by
      rw [List.singleton_append, blocks]
    rw [← hlist]
    have hsall : ∀ p ∈ [page0] ++ data, p.size = 4096 := by
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rw [List.mem_singleton] at hp
        rw [hp]
        exact hpage
      · exact hs p hp
    have hseal1 : ∀ i (hi : i < data.length),
        SealedChunk ([page0].length + i).toUInt32 (chunkOf (data[i]'hi)) (data[i]'hi) := by
      intro i hi
      rw [List.length_singleton]
      exact hseal i hi
    have hgo := chunkGo_from [page0] data ByteArray.empty (data.length + 1) (data.length + 1)
      hsall hseal1 (by omega) (by rw [List.length_singleton]; omega)
    rw [List.length_singleton] at hgo
    rw [hgo, bind_ok, ByteArray.empty_append, hjoin, parseSnapshot_snapshotBlob records hparse]

/-- A snapshot committed from a blank image is one readable page file. -/
theorem commitSnapshot_image (records : List (String × List UInt8)) (h : SnapshotOk records) :
    ∃ image, commitSnapshot blank records = .ok image ∧ readSnapshot image = .ok records := by
  rcases seal_header with ⟨sealed0, hseal0, _hver0, hsize0, hbytes0⟩
  have hblank := blank_sealed sealed0 hseal0
  have hdec0 := decode_sealed sealed0 _hver0 hsize0 hbytes0
  have hpage0 := page0_sealed sealed0 hsize0 hbytes0 hdec0
  rcases snapshotPages_fit (snapshotBlob records) h.blob with ⟨pages, hpages, hfit⟩
  rcases snap_chunks hfit with ⟨hs, hok, hseal, hjoinRaw⟩
  have hjoin : pages.toList.foldl (fun acc p => acc ++ chunkOf p) ByteArray.empty =
      snapshotBlob records := by
    rw [hjoinRaw, ByteArray.extract_zero_size]
  have hsz := snap_size hfit
  have hsz' : pages.size = ((snapshotBlob records).size + 4083) / 4084 := by
    rw [show (snapshotBlob records).size - 0 = (snapshotBlob records).size by omega] at hsz
    exact hsz
  have hbound : pages.toList.length + 1 < 2 ^ 32 := by
    have hlt := page_count_lt (snapshotBlob records).size h.blob
    rw [← hsz', ← Array.length_toList] at hlt
    omega
  have hc : ((pages.toList.length + 1).toUInt32 == 0) = false :=
    u32_eq_false (pages.toList.length + 1) 0 hbound (by decide) (by omega)
  rcases seal_count (pages.toList.length + 1).toUInt32 hc with ⟨page0, henc, hver, hpage, hbytes⟩
  have hdec := decode_count page0 (pages.toList.length + 1).toUInt32 hc hver hpage hbytes
  have hempty : pages.toList.length = 0 → records = [] := by
    intro hlen
    have hdiv : ((snapshotBlob records).size + 4083) / 4084 = 0 := by
      rw [← hsz', ← Array.length_toList, hlen]
    have hlt : (snapshotBlob records).size + 4083 < 4084 := by
      rcases Nat.div_eq_zero_iff.mp hdiv with hzero | hlt
      · omega
      · exact hlt
    have hblob : (snapshotBlob records).size = 0 := by omega
    have hle := snapshotBlob_ge_length records
    rw [hblob] at hle
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hcs : commitSnapshot blank records =
      commit { main := sealed0, wal := ByteArray.empty }
        (pages.foldl (fun acc page => acc.push page) #[ByteArray.empty]) 1 := by
    unfold commitSnapshot
    rw [hblank, hpage0, bind_ok]
    dsimp only [header4096]
    rw [toNat_4096, ite_eq_right (by decide : ¬ ((4096 : Nat) ≤ 12)), hpages, bind_ok]
  have hpush : pages.foldl (fun acc page => acc.push page) #[ByteArray.empty] =
      #[ByteArray.empty] ++ pages := rfl
  have hverify : ∀ i (hi : i < pages.toList.length),
      verify (1 + i).toUInt32 (pages.toList[i]'hi) = .ok () := by
    intro i hi
    have hv := hseal i hi
    exact hv.ok
  have hcommit : commitSnapshot blank records =
      .ok { main := page0, wal := commitWal page0 pages.toList } := by
    rw [hcs, hpush, commit_pages sealed0 page0 pages.toList hsize0 hpage0 henc hpage hs hok,
      commit_wal page0 pages.toList]
  refine ⟨{ main := page0, wal := commitWal page0 pages.toList }, hcommit, ?_⟩
  exact read_blocks page0 pages.toList records hpage hs hbound hbytes hdec henc hverify hseal hjoin
    (snapshot_records records h) hempty

/-- A snapshot committed from a blank image reads back as the same records. -/
theorem readSnapshot_commit (records : List (String × List UInt8)) (h : SnapshotOk records) :
    commitSnapshot blank records >>= readSnapshot = .ok records := by
  rcases commitSnapshot_image records h with ⟨image, hcommit, hread⟩
  rw [hcommit, bind_ok]
  exact hread

/-- The page file, as the catalog may use it. -/
structure Roundtrip where
  blank : readSnapshot Web.Persist.Format.blank = .ok []
  image : ∀ records, SnapshotOk records →
    ∃ image, commitSnapshot Web.Persist.Format.blank records = .ok image ∧
      readSnapshot image = .ok records
  commit : ∀ records, SnapshotOk records →
    commitSnapshot Web.Persist.Format.blank records >>= readSnapshot = .ok records

/-- A blank image reads as no records, and a commit from blank reads back. -/
theorem roundtrip : Roundtrip where
  blank := readSnapshot_blank
  image := commitSnapshot_image
  commit := readSnapshot_commit

