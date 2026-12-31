/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Kinetics.EnzymeRateError

/-! Worked checks for worst-case errors of the maximum enzyme rate and the Michaelis constant.
Concentrations, caps and error sizes are illustrative. -/

namespace FormalChemTest.EnzymeRateError

open Set
open FormalChem.Foundations.IntervalReadingRecovery
open FormalChem.Foundations.SaturatingRateRecovery
open FormalChem.Kinetics.EnzymeInhibition FormalChem.Kinetics.EnzymeRateError
open FormalChem.Biochemistry.QSSA (MMParams)

/-- Relative error one third, concentrations between `1` and `3`, Michaelis constant at most `1`:
the guaranteed factor of the maximum rate is `sqrt (8 / 3)`. -/
example : IsLeast (assayDesignError (fun v => 1 / 3 * v) (Iic 1) (Icc 1 3)
    fun P => Real.log (vmax P)) (Real.log (8 / 3) / 2) := by
  convert isLeast_logVmaxError (r := 1 / 3) (C := 1) (p := 1) (q := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3
  norm_num [min_def]

/-- Relative error `1 / 21`, concentrations between `1` and `9`, Michaelis constant at most `1`: here
both concentrations matter, and the factor is `101 / 88` instead of `11 / 9` from `9` alone. -/
example : IsLeast (assayDesignError (fun v => 1 / 21 * v) (Iic 1) (Icc 1 9)
    fun P => Real.log (vmax P)) (Real.log (101 / 88) / 2) := by
  convert isLeast_logVmaxError (r := 1 / 21) (C := 1) (p := 1) (q := 9) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3
  norm_num [min_def]

/-- The Michaelis constant for the same concentrations and error: least error `21 / 101`. -/
example : IsLeast (assayDesignError (fun v => 1 / 21 * v) (Iic 1) (Icc 1 9) MMParams.K_M)
    (21 / 101) := by
  convert isLeast_michaelisConstantError (r := 1 / 21) (C := 1) (p := 1) (q := 9) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num [min_def]

/-- Without reading errors the formula gives an exact maximum rate. -/
example : IsLeast (assayDesignError (fun v => 0 * v) (Iic 1) (Icc 1 3)
    fun P => Real.log (vmax P)) 0 := by
  convert isLeast_logVmaxError (r := 0) (C := 1) (p := 1) (q := 3) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num [min_def]

/-- Absolute error: with the cap `4`, the concentrations `1 / 10` and `4` leave the error
`1841 / 39` times the reading error, while `1` and `4` leave `41 / 3` times. -/
example {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLeast (recoveryError (AssayReading (fun _ _ => δ) (Iic 4) ![1 / 10, 4]) vmax)
        (δ * (1841 / 39)) ∧
      IsLeast (recoveryError (AssayReading (fun _ _ => δ) (Iic 4) ![1, 4]) vmax)
        (δ * (41 / 3)) := by
  constructor
  · convert isLeast_vmaxError_absolute_two (C := 4) (p := 1 / 10) (q := 4) (by norm_num)
      (by norm_num) (by norm_num) hδ using 2
    norm_num [scaleRadius]
  · convert isLeast_vmaxError_absolute_two (C := 4) (p := 1) (q := 4) (by norm_num)
      (by norm_num) (by norm_num) hδ using 2
    norm_num [scaleRadius]

/-- So a concentration strictly inside `[1 / 10, 4]` is a better partner of `4` than `1 / 10`. -/
example : 1 / 10 < bestLow 4 4 :=
  (interior_setting_helps_iff (by norm_num) (by norm_num) (by norm_num)).1
    ⟨1, by norm_num, by norm_num, by norm_num [scaleRadius]⟩

/-- No cap on the Michaelis constant, one percent relative error, any ten positive
concentrations: no guarantee. -/
example {x : Fin 10 → ℝ} (hx : ∀ i, 0 < x i) :
    recoveryError (AssayReading (fun _ v => 1 / 100 * v) univ x) vmax = ∅ :=
  vmaxError_eq_empty hx (by norm_num) (by norm_num)

end FormalChemTest.EnzymeRateError
