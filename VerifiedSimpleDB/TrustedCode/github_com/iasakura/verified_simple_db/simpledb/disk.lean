/-
Trusted Go model of `github.com/iasakura/verified-simple-db/simpledb/disk` (namespace of
the generated package), in terms of the disk extension of `VerifiedSimpleDB.Ext.Disk.Impl`
(`diskExt`), for any program whose extensions include it. The header of that file says what
the operations do and what is assumed about the real machine.

* `Read` and `Write` convert between the extension's strings and Go's byte slices, so
  `Read` returns a new slice and `Write` reads `data` as the caller's memory gives it,
  before the write takes effect.
* The model is less defined than Go: `Read` of a block beyond the end of the file (zeros in
  Go), `Write` leaving a gap (filled with zero blocks in Go) and `Write` of a slice that is
  not one block (a panic in Go) have no step.
* An operation that Go retries forever because of a persistent I/O error succeeds in the
  model, which only needs to cover the executions in which the Go operation returns.
-/
module

public import Perennial.Golang.Defn
public import VerifiedSimpleDB.Ext.Disk.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.verified_simple_db.simpledb.disk
section disk
variable [GooseExts] [GoGlobalContext]

/-- Type: func(string, uint64) []byte -/
def Read.impl : val :=
  λ: "name" "blk",
    Convert go.string (go.GoType.SliceType go.byte) (ExternalOp diskExt.name "Read" ("name", "blk"))

/-- Type: func(string, uint64, []byte) -/
def Write.impl : val :=
  λ: "name" "blk" "data",
    let: "s" := Convert (go.GoType.SliceType go.byte) go.string "data" in
    ExternalOp diskExt.name "Write" ("name", "blk", "s")

/-- Type: func(string) uint64 -/
def Size.impl : val :=
  λ: "name", ExternalOp diskExt.name "Size" "name"

end disk
end github_com.iasakura.verified_simple_db.simpledb.disk

end Perennial
