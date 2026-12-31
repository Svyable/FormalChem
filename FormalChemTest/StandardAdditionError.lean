/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.AnalyticalChemistry.StandardAdditionError

/-! Worked checks for the worst-case error of standard addition. Amounts, caps and error sizes are
illustrative. -/

namespace FormalChemTest.StandardAdditionError

open Set FormalChem.Foundations.WorstCaseRecovery
open FormalChem.AnalyticalChemistry.StandardAdditionError

/-- Reading error one third, exact spikes up to `1`, amount at most `1`: the guaranteed factor is
`sqrt 7` and the guaranteed absolute error is `3 / 7`. -/
example : IsLeast (spikeDesignError 1 0 (1 / 3) 0 1 (Iic 1) Real.log) (Real.log 7 / 2) ∧
    IsLeast (spikeDesignError 1 0 (1 / 3) 0 1 (Iic 1) fun c => c) (3 / 7) := by
  constructor
  · convert isLeast_logAmountError (k := 1) (b := 0) (r := 1 / 3) (e := 0) (q := 1) (C := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 3
    norm_num [amountFactor]
  · convert isLeast_amountError (k := 1) (b := 0) (r := 1 / 3) (e := 0) (q := 1) (C := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1
    norm_num [amountFactor]

/-- The same with spikes known to one third, a sensitivity of `2` and a blank of `5`: the squared
factor grows from `7` to `25 / 2`. -/
example : IsLeast (spikeDesignError 2 5 (1 / 3) (1 / 3) 1 (Iic 1) Real.log)
    (Real.log (25 / 2) / 2) := by
  convert isLeast_logAmountError (k := 2) (b := 5) (r := 1 / 3) (e := 1 / 3) (q := 1) (C := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) using 3
  norm_num [amountFactor]

/-- Without errors the amount is determined. -/
example : IsLeast (spikeDesignError 1 0 0 0 1 univ Real.log) 0 := by
  convert isLeast_logAmountError_exact_readings (k := 1) (b := 0) (e := 0) (q := 1)
    (by norm_num) le_rfl (by norm_num) (by norm_num) using 1
  norm_num

/-- One percent reading error, exact spikes, no cap: ten spikes of any size guarantee nothing. -/
example {x : Fin 10 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    recoveryError (SpikeReading 1 0 (1 / 100) 0 univ x) (fun θ => θ.2) = ∅ :=
  amountError_eq_empty hx (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)

end FormalChemTest.StandardAdditionError
