/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.ChemicalEngineering.FilmThicknessDesign

/-! Worked checks for the choice of film thicknesses. The threefold ranges are illustrative. -/

namespace FormalChemTest.FilmThicknessDesign

open FormalChem.ChemicalEngineering.FilmTheory

variable {m ε p q : ℝ}

/-- If each film can be made up to three times thicker, the best design guarantees `2 * ε`. -/
example (hm : 0 < m) (hε : 0 ≤ ε) (hp : 0 < p) (hq : 0 < q) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ × ℝ),
      (∀ i, x i ∈ Set.Icc p (3 * p) ×ˢ Set.Icc q (3 * q)) ∧ B ∈ filmDesignError m ε x}
      (2 * ε) := by
  convert isLeast_filmDesignError_box hm hε hp hq (r := 3) (s := 3) (by norm_num) (by norm_num)
    using 1
  norm_num [mul_comm]

/-- In the same ranges, changing one film at a time guarantees only `3 * ε`. -/
example (hm : 0 < m) (hε : 0 ≤ ε) (hp : 0 < p) (hq : 0 < q) :
    IsLeast (filmDesignError m ε ![(p, q), (3 * p, q), (p, 3 * q)]) (3 * ε) := by
  convert isLeast_filmDesignError_axis hm hε hp hq (r := 3) (s := 3) (by norm_num) (by norm_num)
    using 1
  norm_num [mul_comm]

end FormalChemTest.FilmThicknessDesign
