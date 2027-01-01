import FormalChem.ChemicalEngineering.FilmResponseResidual

open FormalChem.ChemicalEngineering.FilmTheory

#print axioms series_residual_bound
#print axioms seriesResponse_secant_iff
#print axioms seriesResponse_uniform_bound_iff
#print axioms NonlinearInterface.residual_bound
#print axioms NonlinearInterface.surface_nonneg
#print axioms sinhResponse_strict_bound
#print axioms sinhJump_small_secant
#print axioms sinhResponse_global_bound_iff

-- The law is flat on the interval between the trial flux and the solution.
example : |(2 : ℝ) - 1| = |3 * 2 + min (2 : ℝ) 1 - 4| / 3 := by
  have hm : Monotone (fun x : ℝ => min x 1) := fun _ _ h => min_le_min h le_rfl
  exact (series_residual_bound (a := 3) (N := 1) (D := 4)
    (by norm_num) hm (by norm_num) 2).2.mpr (by norm_num)

-- Even a one-sided strict jump makes the residual bound strict at this trial flux.
example : |(-2 : ℝ) - 1| < |3 * (-2) + min (-2 : ℝ) 1 - 4| / 3 := by
  have hm : Monotone (fun x : ℝ => min x 1) := fun _ _ h => min_le_min h le_rfl
  have hp := series_residual_bound (a := 3) (N := 1) (D := 4)
    (by norm_num) hm (by norm_num) (-2)
  exact lt_of_le_of_ne hp.1 (mt hp.2.mp (by norm_num))

-- The best coefficient is exactly 1/5 for film resistance 2 and lower secant 3.
example (C : ℝ) :
    (∀ Ψ : ℝ → ℝ, Monotone Ψ → Continuous Ψ → Ψ 0 = 0 →
      (∀ x y, 3 * |x - y| ≤ |Ψ x - Ψ y|) →
        ∀ d e, |seriesResponse 2 Ψ d - seriesResponse 2 Ψ e| ≤ C * |d - e|) ↔
      1 / 5 ≤ C := by
  simpa only [show (2 : ℝ) + 3 = 5 by norm_num] using
    seriesResponse_uniform_bound_iff (a := 2) (r := 3) (by norm_num) (by norm_num) C

-- A reverse-transfer witness realizes two nonnegative surface values.
example : 0 ≤ (13 / 2 : ℝ) ∧ 0 ≤ (3 : ℝ) := by
  have h : NonlinearInterface 2 4 2 (fun n => 5 * n) 2 7 (13 / 2) 3 (-2) := by
    constructor <;> norm_num
  exact h.surface_nonneg (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hxy => mul_le_mul_of_nonneg_left hxy (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num)

-- Unit scales have positive small-signal resistance and no global half-unit gain.
example : ¬ ∀ d e, |seriesResponse 1 (sinhJump 1 1) d - seriesResponse 1 (sinhJump 1 1) e| ≤
    |d - e| / (1 + 1 / 2) := by
  rw [sinhResponse_global_bound_iff (a := 1) (k := 1) (β := 1) (r := 1 / 2)
    one_pos one_pos one_pos (by norm_num)]
  norm_num
