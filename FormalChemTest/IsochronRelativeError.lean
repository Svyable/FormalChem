/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.NuclearAndRadiochemistry.IsochronRelativeError

/-! Worked checks for isochron ages with relative errors in both ratios. The isotope ratios and
error sizes are illustrative. -/

namespace FormalChemTest.IsochronRelativeError

open Set
open FormalChem.Foundations.RelativeLineRecovery
open FormalChem.NuclearAndRadiochemistry.IsochronRelativeError

/-- Overlapping parent ranges: measured ratios between `1` and `12 / 10` with true values within ten
percent, daughter readings up to one percent high, initial ratio in `[7 / 10, 71 / 100]`. -/
example {rate : ℝ} (hr : 0 < rate) :
    IsLeast (relativeAgeDesignError rate (9 / 10) (11 / 10) 1 (101 / 100) (7 / 10) (71 / 100)
      (Icc 1 (12 / 10))) (Real.log (1111 / 900) / (2 * rate)) := by
  convert isLeast_relativeAgeError_overlap (δ := 9 / 10) (γ := 11 / 10) (α := 1)
    (β := 101 / 100) (b₀ := 7 / 10) (b₁ := 71 / 100) (p := 1) (q := 12 / 10) hr (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 3
  norm_num [max_def]

/-- Exact parent ratios `1` and `2`, daughter readings up to twice the true value, initial ratio in
`[1, 2]`: the two lines that limit the slopes. -/
example : relPoints 1 1 2 1 2 1 2 = {((1 : ℝ), (3 / 2 : ℝ)), (5 / 2, 3)} := by
  ext w
  have h₁ : farPoint 1 1 2 1 2 2 = ((1 : ℝ), (3 / 2 : ℝ)) := by norm_num [farPoint]
  have h₂ : bothPoint 1 1 2 2 1 2 = ((5 / 2 : ℝ), (3 : ℝ)) := by norm_num [bothPoint]
  simp [relPoints, h₁, h₂]

end FormalChemTest.IsochronRelativeError
