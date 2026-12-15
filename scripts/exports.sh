#!/usr/bin/env bash
# Produce matched inputs for Lake's comparator from a trusted, already built checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
lake build CellularAutomata.Challenge CellularAutomata.Solution
mapfile -t names < <(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"], sep="\n")')
test "${#names[@]}" -gt 0
# Same kernel primitives as Lake.CLI.Check.primitiveTargets in our pinned toolchain.
for part in Challenge Solution; do
  lake env leanexport "CellularAutomata.$part" -- "${names[@]}" \
    propext Quot.sound Classical.choice Quot Quot.mk Quot.ind Quot.lift \
    Nat.{add,sub,mul,pow,gcd,div,mod,beq,ble,land,lor,xor,shiftLeft,shiftRight} \
    String.ofList Char.ofNat List eagerReduce Nat String String.mk Char \
    optParam autoParam semiOutParam outParam > "build/$part.ndjson"
done
