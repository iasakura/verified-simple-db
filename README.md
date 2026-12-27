# verified-simple-db

Verifying SimpleDB (E. Sciore, *Database Design and Implementation*, 2nd ed.)
with [Perennial](https://github.com/mit-pdos/perennial)'s Lean 4 development
(the `lean` branch, on top of
[iris-lean](https://github.com/leanprover-community/iris-lean)).

## Setup

* Lean: [elan](https://github.com/leanprover/elan); the toolchain is pinned in
  `lean-toolchain` (the one Perennial's pinned revision uses).
* Go: go1.26.11, pinned in `mise.toml` with `GOTOOLCHAIN=local` (Perennial's
  standard-library translations are generated with that toolchain).
  `mise install` installs it.

```
lake update        # fetches perennial, iris, batteries, Qq (lake-manifest.json)
lake build         # builds the Perennial modules we import, then VerifiedSimpleDB
```

The Perennial revision is pinned in `lakefile.toml`; `batteries` and `Qq` are
required there at the versions Perennial pins, so that lake picks them over
iris-lean's.

## Layout

| Path | Contents |
|:--|:--|
| `go.mod` | the Go module `github.com/iasakura/verified-simple-db` |
| `simpledb/disk/` | the block device: the trusted boundary (not translated; modelled by hand) |
| `simpledb/{file,log,buffer,tx,tx/recovery,tx/concurrency}/` | the Go port of SimpleDB (Sciore, ch. 3–5), to verify |
| `smoke/` | a minimal package checking the pipeline |
| `VerifiedSimpleDB/Code/**` | **generated** by goose (and the goose configs, `<pkg>.toml`) |
| `VerifiedSimpleDB/GeneratedProof/**` | **generated** by proofgen |
| `VerifiedSimpleDB/TrustedCode/**` | hand-written models of the trusted functions (`disk`) |
| `VerifiedSimpleDB/Ext/Disk/` | the disk as an extension of GooseLang: its trusted semantics (`Impl`), with what is assumed of the real disk, and the specs proved from it (`Specs`) |
| `VerifiedSimpleDB/ManualProof/**` | proof support the generated proofs of a package with trusted code import |
| `VerifiedSimpleDB/Proof/**` | hand-written specs and proofs |
| `etc/goose.sh` | runs goose and proofgen |
| `etc/check-axioms.sh` | checks that our Lean modules use no `sorry` and no non-standard axiom |
| `.github/workflows/ci.yml` | CI, see below |

A Go package `github.com/iasakura/verified-simple-db/<p>` is translated to the
module `VerifiedSimpleDB.Code.github_com.iasakura.verified_simple_db.<p>` (namespace
`Perennial.github_com.iasakura.verified_simple_db.<p>`); imports of other packages
(the standard library) stay `Perennial.Code.*`.

## Translating Go code

```
etc/goose.sh            # every package (./...)
etc/goose.sh ./smoke    # some packages
```

It builds goose and proofgen from the pinned Perennial
(`.lake/packages/perennial`) into `bin/`, and runs them with
`-lean-root github.com/iasakura/verified-simple-db=VerifiedSimpleDB`. A package's goose
config is `VerifiedSimpleDB/Code/<path>.toml` (see Perennial's
`docs/PERENNIAL_PROOF_TUTORIAL.md`, "Configuration"). Never edit the generated
files by hand.

`smoke/` is a minimal package whose proofs
(`VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/smoke.lean`) check the
pipeline end to end.

## Writing proofs

A proof section takes the variables of Perennial's current proof files (the
tutorial's `docs/TutorialExamples.lean` is not built and lacks the first line):

```lean
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : <pkg>.Assumptions]
```

and each package needs its `IsPkgInit` instance (`define_is_pkg_init`, see
`smoke.lean`). Check that a theorem is fully proved with `#print axioms` (no
`sorryAx`), or every declaration at once with `etc/check-axioms.sh`.

## CI

On every pull request and push to `main`, GitHub Actions runs two jobs:

* **Go and goose translation**: `gofmt`, `go vet`, `go test -race`, and
  `etc/goose.sh`, whose output must equal the committed files.
* **Lean proofs**: `lake build`, then `etc/check-axioms.sh`.

The Perennial modules we import are built from source (Perennial publishes no
build cache) and kept in a GitHub Actions cache. They are rebuilt when
`lean-toolchain` or `lake-manifest.json` changes; when a proof imports another
Perennial module, only what is missing is built. `main` cannot read a cache made
by a pull request, so the first run on `main` after such a change builds them
once more.

## Perennial documentation

In `.lake/packages/perennial`: `README.md` (design, trusted base),
`docs/PERENNIAL_PROOF_TUTORIAL.md`, `docs/PERENNIAL_PROOF_REFERENCE.md`,
`docs/IRIS_PROOF_MODE.md`, `docs/KNOWN_LIMITATIONS.md`.

Note: the Lean development has a crash semantics and a crash adequacy theorem
but no crash program logic (no `wpc`).
