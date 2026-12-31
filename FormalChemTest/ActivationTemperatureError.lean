/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Kinetics.ActivationTemperatureError

/-! Worked checks for activation entropy and prefactor with uncertain temperatures. Entropies are in
`J / (mol K)`, energies in `J / mol`, temperatures in kelvin and `R = 8.314`. -/

namespace FormalChemTest.ActivationTemperatureError

open FormalChem.Foundations.ReciprocalReadingRecovery
open FormalChem.Foundations.SharedOffsetRecovery
open FormalChem.Kinetics.ActivationTemperatureError

variable {kB h : ℝ}

/-- Between 298 and 348 K with exact temperatures and five percent error in `log k`, the least
error of the activation entropy is `5.371 J / (mol K)`, rounded. -/
example (hk : 0 < kB) (hh : 0 < h) :
    IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc 298 348) ∧
      B ∈ eyringError kB h (8314 / 1000) 0 (1 / 20) (Set.Ici 0) x} (5370844 / 1000000) := by
  convert isLeast_eyringExactError (ε := 1 / 20) (T₁ := 298) (T₂ := 348) hk hh
    (show (0 : ℝ) < 8314 / 1000 by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

/-- The same window with independent temperature errors of one kelvin and no bound on the enthalpy:
no number of runs guarantees anything. -/
example (hk : 0 < kB) (hh : 0 < h) {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, 298 ≤ x i) :
    eyringError kB h (8314 / 1000) 1 (1 / 20) (Set.Ici 0) x = ∅ :=
  eyringError_eq_empty hk hh (by norm_num) one_pos (by norm_num) fun i => by linarith [hx i]

/-- Two temperatures and one shared offset of up to one kelvin: nothing is guaranteed. -/
example (hk : 0 < kB) (hh : 0 < h) :
    eyringOffsetError kB h (8314 / 1000) 1 (1 / 20) ![298, 348] = ∅ :=
  eyringOffsetError_eq_empty (T₁ := 298) (T₂ := 348) hk hh (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by simp [Fin.forall_fin_two])

/-- With a third temperature near 321 K a shared offset leaves a finite least error of
`139.2 J / (mol K)`, rounded: about 26 times the value for exact temperatures. -/
example (hk : 0 < kB) (hh : 0 < h) :
    IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc 298 348) ∧
      B ∈ eyringOffsetError kB h (8314 / 1000) 1 (1 / 20) x} (8314 / 1000 * (209327 / 12500)) := by
  convert (isLeast_eyringOffsetError (δ := 1) (ε := 1 / 20) (T₁ := 298) (T₂ := 348) hk hh
    (show (0 : ℝ) < 8314 / 1000 by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 using 2
  norm_num [offsetRadius]

example : middleSetting 1 298 348 = 321 + 23 / 324 := by norm_num [middleSetting]

/-- **A third temperature beats the two extremes.** Between 300 and 1000 K with one kelvin error in
each temperature, one percent error in `log k` and an activation energy of at most 100 kJ/mol,
adding a run at 350 K improves on every error that the runs at 300 and 1000 K can guarantee. -/
example {B : ℝ} (hB : B ∈ arrheniusError (8314 / 1000) 1 (1 / 100) (Set.Icc 0 100000)
    ![300, 1000]) :
    ∃ B' ∈ arrheniusError (8314 / 1000) 1 (1 / 100) (Set.Icc 0 100000) ![300, 350, 1000],
      B' < B := by
  have hs : {b : ℝ | 8314 / 1000 * b ∈ Set.Icc (0 : ℝ) 100000} =
      Set.Icc 0 (100000 / (8314 / 1000)) := by
    ext b
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, le_div_iff₀ (show (0 : ℝ) < 8314 / 1000 by norm_num)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [arrheniusError_eq (by norm_num), hs] at hB ⊢
  refine exists_lt_of_coldFloor_lt le_rfl one_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (max_lt ?_ ?_) hB <;> norm_num [coldFloor]

/-- For the activation entropy on the same window the two extremes are not best for every bound on
the enthalpy. -/
example (hk : 0 < kB) (hh : 0 < h) :
    ¬ ∀ H₁, 0 ≤ H₁ → ∃ B ∈ eyringError kB h (8314 / 1000) 1 (1 / 100) (Set.Icc 0 H₁) ![300, 1000],
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc 300 1000) ∧
        B ∈ eyringError kB h (8314 / 1000) 1 (1 / 100) (Set.Icc 0 H₁) x} B := by
  rw [eyring_ends_best_iff hk hh (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
    le_rfl]
  norm_num

end FormalChemTest.ActivationTemperatureError
