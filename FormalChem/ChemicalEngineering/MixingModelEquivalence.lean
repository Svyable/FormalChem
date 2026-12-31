module

public import FormalChem.ChemicalEngineering.ResidenceTimeDistribution
public import FormalChem.ChemicalEngineering.AxialDispersion

/-!
# Variance matching for two ideal mixing models

The tanks-in-series and closed-closed axial-dispersion models use a common
dimensionless residence-time variance. For positive Péclet number `p`, the
dispersion variance is strictly below `2 / p` and approaches it in ratio.
The stage-count approximation `p / 2` is therefore asymptotic, not an exact
finite-Péclet identification of the two models.

References: P. V. Danckwerts, *Chemical Engineering Science* 2 (1953), 1–13;
H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed. (2016),
chapter 16 and companion web chapter 18, §18.4.

## Physical Scope
- The upstream closed-closed (Danckwerts) boundary conditions, unit mean
  residence time, and positive Péclet number are retained.
- Tanks-in-series use identical ideal mixed tanks, positive total space time,
  and a positive integer number of stages; variance is normalized by the
  square of total space time.
- The real stage counts below compare second moments only. They do not
  assert equality of residence-time densities or integer tank realizability.
- No assertion is made about open boundaries or the fit of either model to
  a particular reactor.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingModelEquivalence

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
open AxialDispersion (closedVariance closedVariance_eq closedVariance_mem_Ioo)
open ResidenceTimeDistribution (residenceMeasure seriesDensity)

noncomputable section

/-- Finite positive Péclet numbers have strictly smaller variance than the
    leading high-Péclet approximation. -/
theorem closedVariance_lt_two_div {p : ℝ} (hp : 0 < p) :
    closedVariance p < 2 / p := by
  have he : exp (-p) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.mpr (neg_lt_zero.mpr hp)
  have hpos : 0 < 1 - exp (-p) := sub_pos.mpr he
  rw [closedVariance_eq hp]
  exact sub_lt_self _ (div_pos (mul_pos (by norm_num) hpos) (by positivity))

/-- Upper bound requested by the variance comparison. -/
theorem closedVariance_le_two_div {p : ℝ} (hp : 0 < p) :
    closedVariance p ≤ 2 / p :=
  (closedVariance_lt_two_div hp).le

/-- Multiplication by Péclet number isolates the nonzero leading coefficient. -/
theorem peclet_mul_closedVariance_atTop :
    Tendsto (fun p : ℝ => p * closedVariance p) atTop (𝓝 2) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2).mul hi)
  apply (show Tendsto _ _ (𝓝 (2 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [closedVariance_eq hp]
  field_simp [hp.ne'] <;> ring

/-- Leading-order real stage count, not a physical integer stage number. -/
def n_eq (p : ℝ) : ℝ := p / 2

/-- Exact real variance-matching count at finite positive Péclet number. -/
def exactStageCount (p : ℝ) : ℝ := 1 / closedVariance p

/-- Dimensionless variance for the native tanks-in-series residence measure. -/
theorem normalized_series_variance {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    variance id (residenceMeasure (seriesDensity τ n)) / τ ^ 2 = 1 / (n : ℝ) := by
  rw [ResidenceTimeDistribution.series_variance hτ hn]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  field_simp [hτ.ne', hn0]

/-- Native PFR and CSTR moments bound the finite dispersion model. -/
theorem ideal_variance_order {p : ℝ} (hp : 0 < p) :
    variance id (Measure.dirac (1 : ℝ)) < closedVariance p ∧
      closedVariance p < variance id
        (residenceMeasure (ResidenceTimeDistribution.cstrDensity 1)) :=
  AxialDispersion.closedVariance_ideal_bounds hp

/-- Strict ordering in dimensionless units. -/
theorem finite_variance_order {p : ℝ} (hp : 0 < p) :
    0 < closedVariance p ∧ closedVariance p < 1 :=
  closedVariance_mem_Ioo hp

/-- The approximation undercounts the real finite-Péclet variance match. -/
theorem n_eq_lt_exactStageCount {p : ℝ} (hp : 0 < p) :
    n_eq p < exactStageCount p := by
  have hv := (closedVariance_mem_Ioo hp).1
  have h := (lt_div_iff₀ hp).mp (closedVariance_lt_two_div hp)
  rw [n_eq, exactStageCount, lt_div_iff₀ hv]
  calc
    p / 2 * closedVariance p = (closedVariance p * p) / 2 := by ring
    _ < 1 := by linarith

/-- The inverse leading count matches the dispersion variance asymptotically
    in relative (rather than absolute) error. -/
theorem n_eq_mul_closedVariance_atTop :
    Tendsto (fun p : ℝ => n_eq p * closedVariance p) atTop (𝓝 1) := by
  have h := peclet_mul_closedVariance_atTop.div_const 2
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) by simpa using h).congr
  intro p
  unfold n_eq
  ring

/-- The exact real variance-matching count equals its leading approximation
    asymptotically in ratio. -/
theorem exactStageCount_div_n_eq_atTop :
    Tendsto (fun p : ℝ => exactStageCount p / n_eq p) atTop (𝓝 1) := by
  have h := n_eq_mul_closedVariance_atTop.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hv := (closedVariance_mem_Ioo hp).1
  unfold exactStageCount n_eq
  field_simp [hp.ne', hv.ne'] <;> ring

/-- At Péclet number two the approximation predicts one tank, but the
    dispersion variance is strictly below the dimensionless single-tank
    variance. Thus finite equality cannot replace the limit theorem. -/
theorem one_tank_approximation_not_exact :
    n_eq 2 = 1 ∧ closedVariance 2 <
      variance id (residenceMeasure (seriesDensity 1 1)) := by
  constructor
  · norm_num [n_eq]
  · rw [ResidenceTimeDistribution.series_variance one_pos le_rfl]
    norm_num
    exact (closedVariance_mem_Ioo (by norm_num : (0 : ℝ) < 2)).2

end

end FormalChem.ChemicalEngineering.MixingModelEquivalence
