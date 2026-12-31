module

public import FormalChem.ChemicalEngineering.MixingVarianceContraction
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Robust inverse identifiability from a normalized variance interval

The reciprocal-variance coordinate has sharp global secant constants two thirds
and one on the positive Péclet domain. A positive variance interval strictly below
one therefore identifies a closed interval of positive Péclet numbers, with
explicit width bounds and a finite certified outer bracket. In contrast, raw
variance error has unbounded inverse amplification near zero.

## Physical Scope
- The normalized variance is the native ideal closed-closed Danckwerts variance.
- The input interval is a deterministic constraint on that model variance,
  not a confidence interval or a distribution of observation noise.
- All Péclet numbers and admissible variance endpoints are strictly positive.
  The upper variance endpoint is strictly below one.
- The calibration concerns a second moment, not identification of an arbitrary
  residence-time distribution or applicability of the ideal model.
- Bracketing error and input variance uncertainty are accounted for separately.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingVarianceIdentifiability

open Set Filter Real
open scoped Topology
open AxialDispersion (closedVariance closedVariance_strictAnti)
open MixingModelEquivalence (exactStageCount nEq)
open MixingVarianceCalibration (exactStageCount_additive_bounds peclet_of_variance_unique)
open MixingVarianceIteration (stageGap inverseStep inverseStep_derivative
  inverseStep_mem_Ioo inverseStep_fixed_iff inverseBracket inverseBracket_contains)
open MixingVarianceContraction (inverseSlope inverseSlope_mem_Ioo inverseSlope_at_zero
  inverseBracket_width_le)

noncomputable section

/-- Reciprocal normalized variance, the stable inverse coordinate. -/
def reciprocalVariance (p : ℝ) : ℝ := 2 / closedVariance p

theorem reciprocalVariance_eq (p : ℝ) :
    reciprocalVariance p = p + 2 * stageGap p := by
  unfold reciprocalVariance stageGap exactStageCount nEq
  ring

/-- Exact derivative of the reciprocal coordinate in the physical regime. -/
theorem reciprocalVariance_derivative {p : ℝ} (hp : 0 < p) :
    HasDerivAt reciprocalVariance (1 - inverseSlope p) p := by
  have he : reciprocalVariance = fun x => x + 2 - inverseStep 1 x := by
    funext x
    rw [reciprocalVariance_eq]
    unfold inverseStep
    ring
  rw [he]
  simpa only [id_eq, inverseSlope] using
    ((hasDerivAt_id p).add_const (2 : ℝ)).fun_sub (inverseStep_derivative 1 hp).1

private theorem reciprocalVariance_continuousOn : ContinuousOn reciprocalVariance (Ioi 0) :=
  fun _ hp => (reciprocalVariance_derivative hp).continuousAt.continuousWithinAt

private theorem reciprocalVariance_differentiableOn :
    DifferentiableOn ℝ reciprocalVariance (interior (Ioi 0)) :=
  fun _ hp => (reciprocalVariance_derivative
    (interior_subset hp)).differentiableAt.differentiableWithinAt

/-- Uniform strict secant bounds in reciprocal variance; both constants
are optimal on the entire positive Péclet domain. -/
theorem reciprocalVariance_secant {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (2 / 3 : ℝ) * (q - p) < reciprocalVariance q - reciprocalVariance p ∧
    reciprocalVariance q - reciprocalVariance p < q - p := by
  have hq := hp.trans hpq
  constructor
  · apply (convex_Ioi (0 : ℝ)).mul_sub_lt_image_sub_of_lt_deriv
      reciprocalVariance_continuousOn reciprocalVariance_differentiableOn ?_ p hp q hq hpq
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(reciprocalVariance_derivative hx').deriv]
    linarith [(inverseSlope_mem_Ioo hx').2]
  · have h := (convex_Ioi (0 : ℝ)).image_sub_lt_mul_sub_of_deriv_lt
      reciprocalVariance_continuousOn reciprocalVariance_differentiableOn
      (C := (1 : ℝ)) ?_ p hp q hq hpq
    · simpa only [one_mul] using h
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      rw [(reciprocalVariance_derivative hx').deriv]
      linarith [(inverseSlope_mem_Ioo hx').1]

/-- The lower secant constant cannot be improved: take right derivatives
at positive p and then send p down to zero. -/
theorem lower_secant_constant_le {c : ℝ}
    (h : ∀ p q : ℝ, 0 < p → p < q →
      c * (q - p) ≤ reciprocalVariance q - reciprocalVariance p) : c ≤ 2 / 3 := by
  have hlim : Tendsto (fun p => 1 - inverseSlope p) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) := by
    simpa only [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub inverseSlope_at_zero
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  apply ge_of_tendsto (reciprocalVariance_derivative hp').tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hs := h p (p + t) hp' (by linarith)
  have hct : c * t ≤ reciprocalVariance (p + t) - reciprocalVariance p := by
    simpa only [add_sub_cancel_left] using hs
  rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ ht').mpr hct

/-- The upper secant constant cannot be improved: the additive stage gap
has bounded range, while the separation of two Péclet numbers is unbounded. -/
theorem upper_secant_constant_ge {c : ℝ}
    (h : ∀ p q : ℝ, 0 < p → p < q →
      reciprocalVariance q - reciprocalVariance p ≤ c * (q - p)) : 1 ≤ c := by
  by_contra! hc
  have hd : 0 < 1 - c := sub_pos.mpr hc
  let q : ℝ := 1 + 1 / (1 - c)
  have hq : 1 < q := by unfold q; linarith [div_pos one_pos hd]
  have hs := h 1 q one_pos hq
  rw [reciprocalVariance_eq, reciprocalVariance_eq] at hs
  unfold stageGap nEq at hs
  have h1 := (exactStageCount_additive_bounds (p := 1) one_pos).2
  have h2 := (exactStageCount_additive_bounds (p := q) (one_pos.trans hq)).1
  have hprod : (1 - c) * (q - 1) = 1 := by
    unfold q
    field_simp
    ring
  nlinarith only [hs, h1, h2, hprod]

/-- Every observation strictly between zero and one has a unique positive
consistent Péclet number. Existence follows from the already verified
forward-invariant bracket and the real interval fixed-point theorem. -/
theorem peclet_exists_unique {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    ∃! p : ℝ, 0 < p ∧ closedVariance p = v := by
  have hL' : (2 : ℝ) < 2 / v := (lt_div_iff₀ hv).mpr (by linarith)
  have hL : 0 < 2 / v - 2 := by linarith
  have hU : 0 < 2 / v - 1 := by linarith
  have hle : 2 / v - 2 ≤ 2 / v - 1 := by linarith
  have hc : ContinuousOn (inverseStep v) (Icc (2 / v - 2) (2 / v - 1)) :=
    fun p hp => (inverseStep_derivative v (hL.trans_le hp.1)).1.continuousAt.continuousWithinAt
  obtain ⟨p, hp, hfix⟩ := exists_mem_Icc_isFixedPt hc hle
    (inverseStep_mem_Ioo v hL).1.le (inverseStep_mem_Ioo v hU).2.le
  have hp' := hL.trans_le hp.1
  change inverseStep v p = p at hfix
  have hV := (inverseStep_fixed_iff hv hp').mp hfix
  refine ⟨p, ⟨hp', hV⟩, ?_⟩
  intro q hq
  exact peclet_of_variance_unique hq.1 hp' hq.2 hV

/-- Exactly those positive Péclet numbers whose variance lies in the input
interval. -/
def compatible (vLo vHi : ℝ) : Set ℝ :=
  {p | 0 < p ∧ vLo ≤ closedVariance p ∧ closedVariance p ≤ vHi}

/-- Exact endpoint description, with endpoint existence and uniqueness supplied
by the preceding theorem rather than assumed. -/
theorem compatible_eq_interval {vLo vHi : ℝ} (hLo : 0 < vLo)
    (hord : vLo ≤ vHi) (hHi : vHi < 1) :
    ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ closedVariance p = vHi ∧
      closedVariance q = vLo ∧ compatible vLo vHi = Icc p q := by
  obtain ⟨p, hp, -⟩ := peclet_exists_unique (hLo.trans_le hord) hHi
  obtain ⟨q, hq, -⟩ := peclet_exists_unique hLo (hord.trans_lt hHi)
  have hpq : p ≤ q := by
    by_contra! hlt
    have hh := closedVariance_strictAnti hq.1 hp.1 hlt
    linarith [hp.2, hq.2]
  refine ⟨p, q, hp.1, hpq, hp.2, hq.2, ?_⟩
  ext r
  constructor
  · intro hr
    change 0 < r ∧ vLo ≤ closedVariance r ∧ closedVariance r ≤ vHi at hr
    constructor
    · by_contra! hlt
      have hh := closedVariance_strictAnti hr.1 hp.1 hlt
      linarith [hp.2, hr.2.2]
    · by_contra! hlt
      have hh := closedVariance_strictAnti hq.1 hr.1 hlt
      linarith [hq.2, hr.2.1]
  · intro hr
    have hr' : 0 < r := hp.1.trans_le hr.1
    change 0 < r ∧ vLo ≤ closedVariance r ∧ closedVariance r ≤ vHi
    refine ⟨hr', ?_, ?_⟩
    · rw [← hq.2]
      exact closedVariance_strictAnti.antitoneOn hr' hq.1 hr.2
    · rw [← hp.2]
      exact closedVariance_strictAnti.antitoneOn hp.1 hr' hr.1

/-- The nondegenerate compatible interval has strict lower and upper widths
in inverse-variance units. -/
theorem compatible_width_strict {vLo vHi p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hord : vLo < vHi) (hpv : closedVariance p = vHi) (hqv : closedVariance q = vLo) :
    2 * (1 / vLo - 1 / vHi) < q - p ∧ q - p < 3 * (1 / vLo - 1 / vHi) := by
  have hpq : p < q := by
    by_contra! hle
    have hh := closedVariance_strictAnti.antitoneOn hq hp hle
    linarith
  have h := reciprocalVariance_secant hp hpq
  unfold reciprocalVariance at h
  rw [hpv, hqv] at h
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The same non-strict width bounds include the zero-width input interval. -/
theorem compatible_width {vLo vHi p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hord : vLo ≤ vHi) (hpv : closedVariance p = vHi) (hqv : closedVariance q = vLo) :
    2 * (1 / vLo - 1 / vHi) ≤ q - p ∧ q - p ≤ 3 * (1 / vLo - 1 / vHi) := by
  rcases eq_or_lt_of_le hord with he | hlt
  · have hpq := peclet_of_variance_unique hp hq hpv (hqv.trans he)
    rw [he, hpq]
    norm_num
  · have h := compatible_width_strict hp hq hlt hpv hqv
    exact ⟨h.1.le, h.2.le⟩

/-- Exact finite outer bracket from the two endpoint solves. Its excess width
over the true interval is at most twice the certified single-endpoint rate. -/
theorem compatible_outer_bracket {vLo vHi p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpv : closedVariance p = vHi) (hqv : closedVariance q = vLo) (n : ℕ) :
    Icc p q ⊆ Icc (inverseBracket vHi n).1 (inverseBracket vLo n).2 ∧
    (inverseBracket vLo n).2 - (inverseBracket vHi n).1 - (q - p) ≤
      2 * (1 / 3 : ℝ) ^ n := by
  have hpb := inverseBracket_contains hp hpv n
  have hqb := inverseBracket_contains hq hqv n
  have hpw := inverseBracket_width_le hp hpv n
  have hqw := inverseBracket_width_le hq hqv n
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ⟨hpb.2.1.le.trans hx.1, hx.2.trans hqb.2.2.le⟩
  · linarith [hpb.2.2, hqb.2.1]

/-- The raw-variance coordinate has unbounded amplification at zero:
halving any positive variance below one forces a Péclet gap whose ratio
to the input variance gap exceeds four divided by the squared variance. -/
theorem raw_variance_halving_amplification {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ closedVariance p = v ∧
      closedVariance q = v / 2 ∧ 4 / v ^ 2 < (q - p) / (v - v / 2) := by
  have hvh : 0 < v / 2 := half_pos hv
  have hvh' : v / 2 < v := by linarith
  obtain ⟨p, hp, -⟩ := peclet_exists_unique hv hv'
  obtain ⟨q, hq, -⟩ := peclet_exists_unique hvh (hvh'.trans hv')
  refine ⟨p, q, hp.1, hq.1, hp.2, hq.2, ?_⟩
  have hw := (compatible_width_strict hp.1 hq.1 hvh' hp.2 hq.2).1
  apply (lt_div_iff₀ (show 0 < v - v / 2 by linarith)).mpr
  have he : 4 / v ^ 2 * (v - v / 2) = 2 * (1 / (v / 2) - 1 / v) := by
    field_simp
    ring
  rw [he]
  exact hw

end

end FormalChem.ChemicalEngineering.MixingVarianceIdentifiability
