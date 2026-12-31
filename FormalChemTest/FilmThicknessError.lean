/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.ChemicalEngineering.FilmThicknessError

/-! Worked checks for interfacial resistance with uncertain film thicknesses. -/

namespace FormalChemTest.FilmThicknessError

open FormalChem.ChemicalEngineering.FilmTheory

/-- Three runs that change one film at a time guarantee nothing once the gas-film thickness has a
one percent independent error and the gas diffusivity is unknown, even with exact readings. -/
example : filmThicknessError 1 0 (1 / 100) 0 0 0 ![(1, 1), (3, 1), (1, 3)] = ∅ :=
  filmThicknessError_eq_empty_gas one_pos le_rfl (by norm_num) (by norm_num) le_rfl one_pos
    (by simp [Fin.forall_fin_succ])

/-- One percent thickness error and threefold ranges: the runs `(1, 1)` and `(3, 3)` have least
error `67 / 34` times the reading error plus `1 / 34` of the two thin-film resistances. -/
example : IsLeast (filmBoxError 1 (1 / 100) (1 / 100) 1 1 1 1 3 3)
    (67 / 34 * (1 / 100) + 1 / 34 * (1 + 1)) := by
  convert (isLeast_filmThicknessError_scaled (m := 1) (ε := 1 / 100) (δ := 1 / 100) (DG₀ := 1)
    (DL₀ := 1) (p := 1) (q := 1) (r := 3) (s := 3) one_pos (by norm_num) (by norm_num)
    (by norm_num) one_pos one_pos one_pos one_pos (by norm_num) le_rfl (by norm_num)).1 using 1
  norm_num

/-- With exact thicknesses the scaled-run value is the known `ε * ((r + 1) / (r - 1))`. -/
example (ε r a : ℝ) : ε * ((r * (1 + 0) + (1 - 0)) / (r * (1 + 0) - (1 - 0))) +
    2 * 0 * r / (r * (1 + 0) - (1 - 0)) * a = ε * ((r + 1) / (r - 1)) := by
  norm_num

end FormalChemTest.FilmThicknessError
