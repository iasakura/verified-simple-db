#!/usr/bin/env bash
# Translate this repository's Go packages to Lean with the goose of the pinned
# Perennial (.lake/packages/perennial, see lakefile.toml):
#
#   etc/goose.sh               # every package (./...)
#   etc/goose.sh ./smoke       # some packages
#
# The output goes to VerifiedSimpleDB/Code (goose) and VerifiedSimpleDB/GeneratedProof
# (proofgen); a package's goose config is VerifiedSimpleDB/Code/<path>.toml. goose
# and proofgen are built into bin/ (rebuilt when the Perennial revision
# changes), with the Go toolchain of mise.toml (go1.26.11, the one Perennial's
# standard-library translations come from).
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

module="github.com/iasakura/verified-simple-db"
lean_root="VerifiedSimpleDB"
perennial="$root/.lake/packages/perennial"
want_go="go1.26.11"

[ -d "$perennial" ] || { echo "goose.sh: $perennial is missing; run 'lake update' first" >&2; exit 1; }

goroot="$(mise where go)"
export GOROOT="$goroot" PATH="$goroot/bin:$PATH" GOTOOLCHAIN=local
have_go="$(go env GOVERSION)"
[ "$have_go" = "$want_go" ] || { echo "goose.sh: go is $have_go, want $want_go (see mise.toml)" >&2; exit 1; }

rev="$(git -C "$perennial" rev-parse HEAD)"
if [ ! -x bin/goose ] || [ ! -x bin/proofgen ] || [ "$(cat bin/.perennial-rev 2>/dev/null)" != "$rev" ]; then
  echo "goose.sh: building goose and proofgen at perennial $rev" >&2
  (cd "$perennial" && GOBIN="$root/bin" go install ./goose/cmd/goose ./goose/cmd/proofgen)
  echo "$rev" > bin/.perennial-rev
fi

pkgs=("$@")
[ ${#pkgs[@]} -gt 0 ] || pkgs=("./...")

common=(-configdir "$lean_root/Code" -dir . -lean-root "$module=$lean_root")
bin/goose -out "$lean_root/Code" "${common[@]}" "${pkgs[@]}"
bin/proofgen -out "$lean_root/GeneratedProof" "${common[@]}" "${pkgs[@]}"
