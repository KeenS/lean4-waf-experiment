# Persistence

Storage is a stack of pure functions. A codec round-trips bytes. A sequence shares the nodes an edit does not touch. A relational catalog evaluates a typed query and commits a page file. The todo application stores its rows in that catalog.

`Web/Persist.lean` is the import root.

| Module | Namespace | Role |
| --- | --- | --- |
| `Web/Seq.lean` | `Web` | A counted tree used as a sequence. |
| `Persist/Codec.lean` | `Web` | `load (save a ++ rest) = some (a, rest)`. |
| `Persist/Log.lean` | `Web` | An append-only edit log, and a checkpoint of requests. |
| `Persist/Algebra.lean` | `Web.Rel.Algebra` | The relation algebra, following rels. |
| `Persist/Txn.lean` | `Web.Rel` | One open transaction. `committed` is what a crash keeps. |
| `Persist/Rel.lean` | `Web.Rel` | `Query`, `Catalog`, and the byte image. |
| `Persist/Index.lean` | `Web.Rel` | Dense keys on `(Nat × α)` rows. |
| `Persist/Crud.lean` | `Web.Crud` | Create, read, update, and delete for one named collection. |
| `Persist/Format.lean` | `Web.Persist.Format` | Pages, CRC32C, and the write-ahead log. |
| `Persist/Script.lean` | `Web.Rel.Algebra` | The rels script parser and printer. |
| `Persist/Engine.lean` | `Web.Rel.Engine` | The database handle over an in-memory image. |
| `Persist/Tree.lean` | `Web.Rel.Algebra` | An ordered tree for index probes. It is not the page layout. |

## Codecs

```lean
structure Codec (α : Type) where
  save : α → List UInt8
  load : List UInt8 → Option (α × List UInt8)
  round : ∀ a rest, load (save a ++ rest) = some (a, rest)
```

The leftover bytes are part of the contract, so codecs concatenate. `loadExact` asks the value to occupy the whole list.

## Sequences

`Seq α` is a balanced tree of leaves. Each node stores the count of leaves under it, so `get?` walks by count. `push`, `set`, and `erase` rebuild the path to the edit and leave every other node in place.

`Inv` says every stored count is the number of leaves under that node. The operations preserve it.

```lean
theorem card_len (s : Seq α) (h : s.Inv) : s.card = s.toList.length
theorem get?_eq (s) (i) (h : s.Inv) : s.get? i = s.toList[i]?
theorem toList_push (s) (a) (h : s.Inv) : (s.push a).toList = s.toList ++ [a]
theorem toList_set (s) (i) (a) (h : s.Inv) : …
theorem toList_erase (s) (i) (h : s.Inv) : …
theorem ofList_toList (xs) : (ofList xs).toList = xs
```

`get?_set_self` and `get?_set_ne` are the usual update laws. An index at or past `card` leaves `set` and `erase` unchanged.

## The edit log

`Durable S` pairs an `App S` with a `Codec S`. `snapshot` is `save`. `restore` is `loadExact`. `restore_snapshot` is the codec law on that pair.

An `Edit` of a `Seq` is `push`, `set`, or `erase`. The tag byte is `0`, `1`, or `2`. `Record` stores the bytes of each edit, newest first. `recover` rebuilds the sequence from the oldest edit. A recovered sequence satisfies `Inv`.

`Trace` stores one origin checkpoint and the requests since, newest first. Restoring runs the origin, then the requests from oldest to newest. The next step from a restored snapshot is the step from the state that was saved.

## Relations

`Web.Rel.Algebra` follows rels. A relation is a set of tuples under a heading. A heading is a set of attribute name and type pairs: equality compares names and types, and attribute order is not part of equality. There is no SQL `NULL` and no bag semantics. `UNION` drops duplicate tuples. `INSERT` rejects a key that is already present, even when the rest of the tuple matches. Assignment of `name UNION expr` or `name MINUS expr`, where `name` is that relvar, is the idempotent update. Any other assignment replaces the relvar. A multiple assignment evaluates every right-hand side against the catalog from before the statement, then installs every left-hand side, or installs nothing if any arm fails.

Values are a boolean, an `i64`, text, bytes, a decimal, a possrep, a sum, a tuple, or a relation. Text and byte order are unsigned UTF-8 bytes.

`Query` is the typed row language an application embeds. Combinators build a `Query`. They do not return row lists. A missing attribute is `Option`: `none` equals `none`, and it does not equal `some a`. `Catalog.eval` interprets an expression. `Catalog.assign` stores it. `Catalog.write` also commits the bytes into `Catalog.file`. `Query.insert` adds one row to a set; it is the typed-row operation, distinct from rels `INSERT`.

## Transactions

`committed` is the catalog a crash keeps. `txn` is the one open transaction. A statement updates `txn` only after its writes and its inclusion dependencies succeed. A failed statement leaves `txn` as it was, so earlier statements of that transaction stay. `script` is autocommit: any failure restores `committed`. `transaction` commits when its body returns ok and restores `committed` when the body returns an error. `rollbackTxn` and `crash` drop `txn`. `durable` does not read `txn`, so an open transaction is not visible outside it. A second `beginTxn` is `busy`.

This machine's durability is the commit boundary. `Web.Rel.Engine` is what writes pages.

## CRUD

An application declares a `Relvar` and builds the four queries.

```lean
structure Relvar (α : Type) where
  name : String
  codec : Codec α
```

| Operation | Effect |
| --- | --- |
| `create` | Appends one payload. The key is one past every key still stored. |
| `read` | Keeps the row at one key. |
| `setAt` | Replaces the payload at one key. The key stays. |
| `update` | Rewrites the rows a predicate selects. The application proves the key stays. |
| `delete` | Drops one key. |
| `whenOne` | Runs a child query only when that key is a single row. |
| `whenSingle` | Runs a query only when a restriction is a single row. |

A stored row stays in `create`. It stays in `delete` of a different key. A key that is absent is an empty `read` and an unchanged `delete`. `payload` of one row is that row. Assigning one relvar leaves every other name alone. A live relvar denotes the same rows as the closed `ofList` of what it stores. The application supplies the predicate, the key fact, and the inequalities of its names.

`Relvar.rows` is `[]` when the name is missing or the bytes do not decode. `Relvar.rows_nodup` says the decoded list has no duplicates.

`Index.lean` is the theory those proofs use on `(Nat × α)`. A list is `indexedFrom s` when its keys are `s, s + 1, …` in order. Restricting an indexed list to one key yields that row, or nothing. A property of the payload at one key survives append, a map that fixes that row, and a filter that drops a different key.

## The file image

`Format` is the rels page file. Pages are 4096, 8192, 16384, or 32768 bytes. Page 0 starts with `RELS\0DB\x01`, format version 1, and the little-endian marker `0x01020304`. Every page ends with a CRC32C of its page id and its bytes, then the page id. The log starts with `RELSWAL\x01`. A frame starts with `RLFR`. A commit frame is the atomic point: recovery installs page frames up to the last commit and drops the tail. A salt mismatch with no commit drops the log and keeps the main file. `commitSnapshot` stores relvar bytes in those pages and commits them. `Format.readSnapshot` reads that commit back.

`Script` parses a rels script. Keywords are case-insensitive. `:name` stays a named parameter. `$n` is positional and `$1` is index 0. A script longer than 1 MiB is `Limits(ScriptBytes)`.

## The engine

`Web.Rel.Engine` keeps two images. `image` is the working `Format` image. `durable` is what `crash` reloads. A commit writes the catalog text with `commitSnapshot`. There is no operating-system file; both images are values.

`SyncMode` says when a commit is copied onto `durable`:

| Mode | When `durable` updates |
| --- | --- |
| `full` | On the commit. |
| `normal` | After `checkpointFrames` commits. |
| `off` | On `sync`, `checkpoint`, or `close`. |

The in-memory `Tree` answers `CHECK DATABASE`. It is rebuilt from tuples when a catalog is loaded. It does not replace page frames.
