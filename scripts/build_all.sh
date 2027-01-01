#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# The standalone decay example is outside the FormalChem import graph.
lake env lean Examples/TwoComponentDecay.lean
(
  cat Examples/TwoComponentDecay.lean
  for decl in determinant coefficients identify coalescence three_insufficient; do
    echo "#print axioms Examples.TwoComponentDecay.$decl"
  done
) | lake env lean --stdin

# The accompanying papers, conjectures and comparator challenges (and the
# GACPersistence base) now live in the companion repository FormalChem-Research;
# this core library builds a single target.
exec lake build FormalChem
