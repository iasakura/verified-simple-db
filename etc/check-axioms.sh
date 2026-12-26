#!/usr/bin/env bash
# Check that no declaration of this repository's Lean modules (every module
# under VerifiedSimpleDB/) depends on an axiom other than Lean's three standard
# ones. This catches `sorry` (sorryAx), `native_decide` and `axiom`s, our own
# or reached through Perennial. Run after `lake build`.
#
# An `opaque` is not an axiom, so the placeholder models of
# VerifiedSimpleDB/TrustedCode are not reported.
set -euo pipefail

cd "$(dirname "$0")/.."

{
  find VerifiedSimpleDB VerifiedSimpleDB.lean -name '*.lean' | sort |
    sed -e 's/\.lean$//' -e 's,/,.,g' -e 's/^/import /'
  cat <<'LEAN'

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let moduleOf (n : Name) := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
  let ours := env.constants.fold (init := #[]) fun acc n _ =>
    match moduleOf n with
    | some m => if m.getRoot == `VerifiedSimpleDB then acc.push (m, n) else acc
    | none => acc
  let mut failed : Nat := 0
  for (m, n) in ours do
    let axs := (← collectAxioms n).filter (!allowed.contains ·)
    unless axs.isEmpty do
      failed := failed + 1
      logError m!"{m}: {privateToUserName n} depends on {axs.toList}"
  if ours.isEmpty then
    throwError "no declaration of VerifiedSimpleDB was found"
  logInfo m!"{ours.size} declarations checked, {failed} with non-standard axioms"
LEAN
} | lake env lean --stdin
