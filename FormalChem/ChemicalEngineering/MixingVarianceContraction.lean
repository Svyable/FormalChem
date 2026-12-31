module

public import FormalChem.ChemicalEngineering.MixingVarianceIteration
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Sharp contraction of inverse mixing-variance calibration

The positive derivative of the ideal-model inverse update is uniformly
strictly smaller than one third. The constant is sharp at zero Péclet number.
The nested interval width is consequently bounded by three to the negative
iteration count. The proof uses a finite derivative chain for one exponential
polynomial, and the right-hand derivative limit uses the same polynomial
derivative mechanism and L'Hôpital's rule.

## Physical Scope
- Positive Péclet numbers and the normalized closed-closed variance of the
  native Danckwerts model are retained.
- The bracket rate concerns exact model-consistent observations, not noisy
  data or empirical model validity.
- Real variance-matching stages need not be integer physical tanks.
- Only the scalar inverse update is controlled. Equality of residence-time
  distributions, other boundary conditions and reactor design are not implied.
- The sharp constant is an endpoint supremum, not an attained finite-Péclet
  derivative or experimental uncertainty estimate.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.MixingVarianceContraction

open Set Filter Real
open scoped Topology
open AxialDispersion (closedVariance)
open MixingVarianceIteration (inverseStep inverseStep_derivative inverseBracket
  inverseBracket_contains)

noncomputable section

/-- The slope already identified by the native inverse-update derivative. -/
def inverseSlope (p : ℝ) : ℝ :=
  ((1 - exp (-p)) ^ 2 - p ^ 2 * exp (-p)) / (p - 1 + exp (-p)) ^ 2

private def polyExp (k a b c : ℝ) (x : ℝ) : ℝ :=
  (a * x ^ 2 + b * x + c) * exp (k * x)

private theorem polyExp_deriv (k a b c x : ℝ) :
    HasDerivAt (polyExp k a b c) (polyExp k (k * a) (2 * a + k * b) (b + k * c) x) x := by
  have hq := ((((hasDerivAt_id x).pow 2).const_mul a).fun_add
    ((hasDerivAt_id x).const_mul b)).add_const c
  have he := ((hasDerivAt_id x).const_mul k).exp
  unfold polyExp
  apply (hq.fun_mul he).congr_deriv
  dsimp
  ring

private def expSum (a b c d e f z : ℝ) (x : ℝ) : ℝ :=
  polyExp 2 a b c x + polyExp 1 d e f x + z

private theorem expSum_deriv (a b c d e f z x : ℝ) :
    HasDerivAt (expSum a b c d e f z)
      (expSum (2 * a) (2 * a + 2 * b) (b + 2 * c) d (2 * d + e) (e + f) 0 x) x := by
  unfold expSum
  simpa only [one_mul, add_zero] using
    ((polyExp_deriv 2 a b c x).fun_add (polyExp_deriv 1 d e f x)).add_const z

private theorem expSum_at_zero (a b c d e f z : ℝ) : expSum a b c d e f z 0 = c + f + z := by
  simp [expSum, polyExp]

private theorem expSum_pos_of_next (a b c d e f z : ℝ) (hz : 0 ≤ c + f + z)
    (hnext : ∀ p : ℝ, 0 < p → 0 <
      expSum (2 * a) (2 * a + 2 * b) (b + 2 * c) d (2 * d + e) (e + f) 0 p) :
    ∀ p : ℝ, 0 < p → 0 < expSum a b c d e f z p := by
  have hm : StrictMonoOn (expSum a b c d e f z) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
      (expSum_deriv a b c d e f z x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(expSum_deriv a b c d e f z x).deriv]
    exact hnext x hx
  intro p hp
  have h0 : 0 ≤ expSum a b c d e f z 0 := by rw [expSum_at_zero]; exact hz
  exact h0.trans_lt (hm (self_mem_Ici (a := (0 : ℝ))) hp.le hp)

/-- Clearing the positive denominator in the proposed one-third bound reduces
to an exponential polynomial. Its first five derivatives vanish at zero,
the next two have positive initial values, and the seventh is positive. -/
private theorem contraction_exp_pos {p : ℝ} (hp : 0 < p) :
    0 < expSum 1 (-2) (-2) 3 2 4 (-2) p := by
  have h7 : ∀ x : ℝ, 0 < x → 0 < expSum 128 640 192 3 44 144 0 x := by
    intro x hx
    unfold expSum polyExp
    positivity
  have h6 := expSum_pos_of_next 64 256 (-32) 3 38 106 0 (by norm_num)
    (by norm_num; exact h7)
  have h5 := expSum_pos_of_next 32 96 (-64) 3 32 74 0 (by norm_num)
    (by norm_num; exact h6)
  have h4 := expSum_pos_of_next 16 32 (-48) 3 26 48 0 (by norm_num)
    (by norm_num; exact h5)
  have h3 := expSum_pos_of_next 8 8 (-28) 3 20 28 0 (by norm_num)
    (by norm_num; exact h4)
  have h2 := expSum_pos_of_next 4 0 (-14) 3 14 14 0 (by norm_num)
    (by norm_num; exact h3)
  have h1 := expSum_pos_of_next 2 (-2) (-6) 3 8 6 0 (by norm_num)
    (by norm_num; exact h2)
  exact expSum_pos_of_next 1 (-2) (-2) 3 2 4 (-2) (by norm_num)
    (by norm_num; exact h1) p hp

private theorem denominator_pos {p : ℝ} (hp : 0 < p) :
    0 < p - 1 + exp (-p) := by
  have hv := (AxialDispersion.closedVariance_mem_Ioo hp).1
  have h : p * p * closedVariance p = 2 * p - 2 * (1 - exp (-p)) := by
    rw [AxialDispersion.closedVariance_eq hp]
    field_simp
  linarith [h, mul_pos (mul_pos hp hp) hv]

/-- The inverse update has a strictly positive slope below one third for every
positive Péclet number. -/
theorem inverseSlope_mem_Ioo {p : ℝ} (hp : 0 < p) : inverseSlope p ∈ Ioo 0 (1 / 3 : ℝ) := by
  have hpos := (inverseStep_derivative 0 hp).2
  have hd := denominator_pos hp
  have he := contraction_exp_pos hp
  have hex : exp (2 * p) = exp p ^ 2 := by rw [two_mul, exp_add, pow_two]
  have hid : ((p - 1 + exp (-p)) ^ 2 - 3 * ((1 - exp (-p)) ^ 2 -
      p ^ 2 * exp (-p))) * exp p ^ 2 = expSum 1 (-2) (-2) 3 2 4 (-2) p := by
    unfold expSum polyExp
    rw [one_mul, hex, exp_neg]
    field_simp [(exp_pos p).ne']
    ring
  have hg : 0 < (p - 1 + exp (-p)) ^ 2 - 3 * ((1 - exp (-p)) ^ 2 -
      p ^ 2 * exp (-p)) := by
    by_contra! hn
    have hm := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (exp p))
    rw [hid] at hm
    linarith
  refine ⟨hpos, ?_⟩
  unfold inverseSlope
  apply (div_lt_iff₀ (pow_pos hd 2)).mpr
  linarith

/-- The inverse update's actual derivative satisfies the same sharp bound,
not merely an auxiliary expression. -/
theorem inverseStep_deriv_mem_Ioo (v : ℝ) {p : ℝ} (hp : 0 < p) :
    deriv (inverseStep v) p ∈ Ioo 0 (1 / 3 : ℝ) := by
  rw [(inverseStep_derivative v hp).1.deriv]
  exact inverseSlope_mem_Ioo hp

private theorem expSum_tendsto_zero (a b c d e f z : ℝ) :
    Tendsto (expSum a b c d e f z) (𝓝[>] 0) (𝓝 (c + f + z)) := by
  have h : Continuous (expSum a b c d e f z) := by unfold expSum polyExp; fun_prop
  rw [← expSum_at_zero a b c d e f z]
  exact h.continuousAt.continuousWithinAt

private theorem expSum_ratio_step (a b c d e f z A B C D E F Z : ℝ)
    (hz : c + f + z = 0) (hz' : C + F + Z = 0)
    (hpos : ∀ x : ℝ, 0 < x → 0 <
      expSum (2 * A) (2 * A + 2 * B) (B + 2 * C) D (2 * D + E) (E + F) 0 x)
    (hlim : Tendsto (fun x =>
      expSum (2 * a) (2 * a + 2 * b) (b + 2 * c) d (2 * d + e) (e + f) 0 x /
      expSum (2 * A) (2 * A + 2 * B) (B + 2 * C) D (2 * D + E) (E + F) 0 x)
      (𝓝[>] 0) (𝓝 (1 / 3 : ℝ))) :
    Tendsto (fun x => expSum a b c d e f z x / expSum A B C D E F Z x)
      (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT
    (Filter.Eventually.of_forall (expSum_deriv a b c d e f z))
    (Filter.Eventually.of_forall (expSum_deriv A B C D E F Z))
    ?_ ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with x hx using (hpos x hx).ne'
  · simpa only [hz] using expSum_tendsto_zero a b c d e f z
  · simpa only [hz'] using expSum_tendsto_zero A B C D E F Z

/-- The upper contraction constant is approached as Péclet number tends
to zero from the physical side. Four finite L'Hôpital steps suffice. -/
theorem inverseSlope_at_zero : Tendsto inverseSlope (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
  have hD4 : ∀ x : ℝ, 0 < x → 0 < expSum 16 32 0 0 2 6 0 x := by
    intro x hx
    unfold expSum polyExp
    positivity
  have hD3 := expSum_pos_of_next 8 8 (-4) 0 2 4 0 (by norm_num)
    (by norm_num; exact hD4)
  have hD2 := expSum_pos_of_next 4 0 (-2) 0 2 2 0 (by norm_num)
    (by norm_num; exact hD3)
  have hD1 := expSum_pos_of_next 2 (-2) 0 0 2 0 0 (by norm_num)
    (by norm_num; exact hD2)
  have hN4 : Tendsto (expSum 0 0 16 (-1) (-8) (-14) 0) (𝓝[>] 0) (𝓝 2) := by
    convert expSum_tendsto_zero 0 0 16 (-1) (-8) (-14) 0 using 1 <;> norm_num
  have hG4 : Tendsto (expSum 16 32 0 0 2 6 0) (𝓝[>] 0) (𝓝 6) := by
    convert expSum_tendsto_zero 16 32 0 0 2 6 0 using 1 <;> norm_num
  have h4 : Tendsto (fun x => expSum 0 0 16 (-1) (-8) (-14) 0 x /
      expSum 16 32 0 0 2 6 0 x) (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
    convert hN4.div hG4 (by norm_num : (6 : ℝ) ≠ 0) using 1 <;> norm_num
  have h3 := expSum_ratio_step 0 0 8 (-1) (-6) (-8) 0 8 8 (-4) 0 2 4 0
    (by norm_num) (by norm_num) (by norm_num; exact hD4) (by norm_num; exact h4)
  have h2 := expSum_ratio_step 0 0 4 (-1) (-4) (-4) 0 4 0 (-2) 0 2 2 0
    (by norm_num) (by norm_num) (by norm_num; exact hD3) (by norm_num; exact h3)
  have h1 := expSum_ratio_step 0 0 2 (-1) (-2) (-2) 0 2 (-2) 0 0 2 0 0
    (by norm_num) (by norm_num) (by norm_num; exact hD2) (by norm_num; exact h2)
  have h0 := expSum_ratio_step 0 0 1 (-1) 0 (-2) 1 1 (-2) 1 0 2 (-2) 1
    (by norm_num) (by norm_num) (by norm_num; exact hD1) (by norm_num; exact h1)
  apply h0.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  have hd := denominator_pos hp'
  have he : exp (2 * p) = exp p ^ 2 := by rw [two_mul, exp_add, pow_two]
  have hD : expSum 1 (-2) 1 0 2 (-2) 1 p =
      (p - 1 + exp (-p)) ^ 2 * exp p ^ 2 := by
    unfold expSum polyExp
    rw [one_mul, he, exp_neg]
    field_simp [(exp_pos p).ne']
    ring
  have hN : expSum 0 0 1 (-1) 0 (-2) 1 p =
      ((1 - exp (-p)) ^ 2 - p ^ 2 * exp (-p)) * exp p ^ 2 := by
    unfold expSum polyExp
    rw [one_mul, he, exp_neg]
    field_simp [(exp_pos p).ne']
    ring
  rw [hN, hD, inverseSlope]
  field_simp [hd.ne', (exp_pos p).ne']

/-- A uniform upper slope bound cannot be any smaller than one third. -/
theorem sharp_contraction_constant {c : ℝ} (h : ∀ p : ℝ, 0 < p → inverseSlope p ≤ c) :
    1 / 3 ≤ c := by
  apply le_of_tendsto inverseSlope_at_zero
  filter_upwards [self_mem_nhdsWithin] with p hp using h p hp

/-- Monotone inverse updates contract ordered positive intervals by at least
the factor one third. -/
theorem inverseStep_sub_le (v : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    inverseStep v y - inverseStep v x ≤ (1 / 3 : ℝ) * (y - x) := by
  apply (convex_Ioi (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    (fun p hp => (inverseStep_derivative v hp).1.continuousAt.continuousWithinAt)
    (fun p hp => (inverseStep_derivative v (interior_subset hp)).1.differentiableAt.differentiableWithinAt)
    ?_ x hx y hy hxy
  intro p hp
  exact (inverseStep_deriv_mem_Ioo v (interior_subset hp)).2.le

/-- At every finite iteration the exact bracket has width at most three to the
negative step count, starting from width one. -/
theorem inverseBracket_width_le {v p : ℝ} (hp : 0 < p) (hv : closedVariance p = v) :
    ∀ n : ℕ, (inverseBracket v n).2 - (inverseBracket v n).1 ≤ (1 / 3 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
    change (2 / v - 1) - (2 / v - 2) ≤ (1 / 3 : ℝ) ^ 0
    simp only [pow_zero]
    linarith
  | succ n ih =>
    change inverseStep v (inverseBracket v n).2 - inverseStep v (inverseBracket v n).1 ≤
      (1 / 3 : ℝ) ^ (n + 1)
    have hb := inverseBracket_contains hp hv n
    calc
      _ ≤ (1 / 3 : ℝ) * ((inverseBracket v n).2 - (inverseBracket v n).1) :=
        inverseStep_sub_le v hb.1 (hp.trans hb.2.2) (hb.2.1.trans hb.2.2).le
      _ ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ, mul_comm]

end

end FormalChem.ChemicalEngineering.MixingVarianceContraction
