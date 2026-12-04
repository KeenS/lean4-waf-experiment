/-
Persistent layer.

`Web.Persist.Codec` saves a value as bytes.
`Web.Persist.Log` is the edit log of a `Seq`.
`Web.Persist.Rel` is a relational store. `Web.Rel.Algebra` is the rels
relation layer: named headings, sets, assignment, and the transaction
boundary (`committed`, one open transaction, statement undo). `Query` is
the typed row language the application embeds, and a missing attribute
there is `Option`.
`Web.Persist.Index` is the dense-key theory for `(Nat × α)` rows.
`Web.Persist.Crud` is the keyed create, read, update, and delete interface.
`Web.Persist.Format` is the rels file image: page 0, the CRC32C trailer,
and the write-ahead log. `Catalog.write` commits that image.
`Web.Rel.Algebra` parses a script and prints a catalog. `Web.Rel.Engine`
commits that catalog through `Format.commitSnapshot`.
-/

import Web.One
import Web.Persist.Codec
import Web.Persist.Log
import Web.Persist.Rel
import Web.Persist.Index
import Web.Persist.Crud
import Web.Persist.Format
import Web.Persist.Script
import Web.Persist.Engine
