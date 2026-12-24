/-
Trusted Go model of `github.com/iasakura/verified-simple-db/simpledb/disk` (namespace of
the generated package; `simpledb/disk/disk.go`, configured by
`VerifiedSimpleDB/Code/github_com/iasakura/verified_simple_db/simpledb/disk.toml`).

**Placeholder.** The bodies are `opaque`: uninterpreted constants, about which
nothing is claimed. They are to be replaced by models in terms of a disk
extension of GooseLang (`VerifiedSimpleDB/Ext/Disk`, to be written, after
Perennial's `GooseLang/Ext/Fs` and the trusted model of
`crashfs/fsext`): a node's durable state is a map from file names to lists of
blocks of `BlockSize` bytes; `Read`, `Write` and `Size` are each one atomic
step that cannot fail; a written block is durable; a crash keeps the files.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.verified_simple_db.simpledb.disk
section code

/-- `Read(name string, blk uint64) []byte`. Placeholder: an `opaque` body. -/
opaque Read.impl [GooseExts] [GoGlobalContext] : val

/-- `Write(name string, blk uint64, data []byte)`. Placeholder: an `opaque` body. -/
opaque Write.impl [GooseExts] [GoGlobalContext] : val

/-- `Size(name string) uint64`. Placeholder: an `opaque` body. -/
opaque Size.impl [GooseExts] [GoGlobalContext] : val

end code
end github_com.iasakura.verified_simple_db.simpledb.disk

end Perennial
