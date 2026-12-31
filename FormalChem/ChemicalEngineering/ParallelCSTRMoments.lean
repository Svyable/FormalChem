module

public import FormalChem.ChemicalEngineering.MixingThirdMoment
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Parallel mixed-tank identification by finitely many moments

This is the ideal parallel mixture of positive-weight single CSTRs with
distinct positive mean times; each branch has the native exponential law.
It is not a general phase-type topology identification theorem. In particular,
phase-type representations beyond this declared class need not be unique:
B. H. Lindqvist (2022), §2.2, DOI 10.1007/s10985-022-09547-7.

The single-branch moment integral uses the same Gamma identity as the
native residence-time series module. Identification is classical finite
support moment matching; the sharp examples use Mathlib's forward differences.
No empirical mixture fitting or noisy moment recovery is claimed.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.ParallelCSTRMoments

open Set MeasureTheory Filter Finset Real
open ResidenceTimeDistribution (cstrDensity residenceMeasure)
open scoped BigOperators

noncomputable section

/-- Moment data in factorial-normalized units for a finite weighted mixture. -/
def momentData {ι : Type*} (S : Finset ι) (w τ : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ S, w i * τ i ^ k

/-- The density of parallel ideal mixed-tank branches. -/
def mixtureDensity {ι : Type*} (S : Finset ι) (w τ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, w i * cstrDensity (τ i) t

/-- The native single-tank density has the factorial raw moment on the positive half-line. -/
theorem cstr_raw_density_moment {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ k * cstrDensity τ t) = (k.factorial : ℝ) * τ ^ k := by
  have hr : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at h
  have h' : (∫ t : ℝ in Ioi 0, t ^ k * exp (-(τ⁻¹ * t))) =
      τ ^ (k + 1) * k.factorial := by
    simpa only [Real.rpow_natCast, one_div, inv_inv] using h
  calc
    _ = ∫ t : ℝ in Ioi 0, τ⁻¹ * (t ^ k * exp (-(τ⁻¹ * t))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      unfold cstrDensity
      dsimp only
      rw [show -t / τ = -(τ⁻¹ * t) by ring]
      ring
    _ = _ := by
      rw [integral_const_mul, h', pow_succ]
      field_simp

/-- Actual raw moment of the finite parallel mixture, using the native residence measure.
Nonnegative weights suffice for this identity; normalization is not hidden in its hypotheses. -/
theorem mixture_raw_moment {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hτ : ∀ i ∈ S, 0 < τ i) (k : ℕ) :
    (∫ t : ℝ, t ^ k ∂residenceMeasure (mixtureDensity S w τ)) =
      (k.factorial : ℝ) * momentData S w τ k := by
  have hm : Measurable (mixtureDensity S w τ) := by
    unfold mixtureDensity cstrDensity
    fun_prop
  have hn (t : ℝ) : 0 ≤ mixtureDensity S w τ t := by
    unfold mixtureDensity
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i hi) (div_nonneg (exp_nonneg _) (hτ i hi).le)
  have hi (i : ι) (hi : i ∈ S) :
      Integrable (fun t : ℝ => w i * (t ^ k * cstrDensity (τ i) t))
        (volume.restrict (Ioi 0)) := by
    have h0 : Integrable (fun t : ℝ => t ^ k * cstrDensity (τ i) t)
        (volume.restrict (Ioi 0)) := by
      apply Integrable.of_integral_ne_zero
      rw [cstr_raw_density_moment (hτ i hi)]
      exact (mul_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos (hτ i hi) k)).ne'
    exact h0.const_mul _
  unfold residenceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑ i ∈ S, w i * (t ^ k * cstrDensity (τ i) t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [ENNReal.toReal_ofReal (hn t), smul_eq_mul, mixtureDensity, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i ∈ S, ∫ t : ℝ in Ioi 0, w i * (t ^ k * cstrDensity (τ i) t) :=
      integral_finsetSum S hi
    _ = (k.factorial : ℝ) * momentData S w τ k := by
      rw [momentData, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i his
      rw [integral_const_mul, cstr_raw_density_moment (hτ i his)]
      ring

/-- Known total mixing weight one supplies the zeroth raw moment. -/
theorem mixture_zeroth_moment {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hτ : ∀ i ∈ S, 0 < τ i)
    (hs : ∑ i ∈ S, w i = 1) :
    (∫ _ : ℝ, (1 : ℝ) ∂residenceMeasure (mixtureDensity S w τ)) = 1 := by
  simpa [momentData, hs] using mixture_raw_moment S w τ hw hτ 0

private theorem weighted_product_zero (S T : Finset ℝ) (z : ℝ → ℝ) (n : ℕ)
    (hz : ∀ k ≤ n + T.card, ∑ x ∈ S, z x * x ^ k = 0) :
    ∑ x ∈ S, z x * x ^ n * ∏ b ∈ T, (x - b) = 0 := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simpa using hz n (by simp)
  | @insert b T hb ih =>
    have hcard : (insert b T).card = T.card + 1 := Finset.card_insert_of_notMem hb
    have h₀ := ih n (fun k hk => hz k (by omega))
    have h₁ := ih (n + 1) (fun k hk => hz k (by omega))
    calc
      _ = (∑ x ∈ S, z x * x ^ (n + 1) * ∏ c ∈ T, (x - c)) -
          b * (∑ x ∈ S, z x * x ^ n * ∏ c ∈ T, (x - c)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.prod_insert hb, pow_succ]
        ring
      _ = 0 := by rw [h₀, h₁]; ring

/-- Power moments through degree card(S)-1 isolate each weight on known distinct support S. -/
theorem weights_eq_of_moments (S : Finset ℝ) (w v : ℝ → ℝ)
    (hm : ∀ k ≤ S.card - 1, momentData S w id k = momentData S v id k) :
    ∀ a ∈ S, w a = v a := by
  classical
  intro a ha
  let z (x : ℝ) := w x - v x
  have hT : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
  have hz : ∀ k ≤ 0 + (S.erase a).card, ∑ x ∈ S, z x * x ^ k = 0 := by
    intro k hk
    have hh := hm k (by omega)
    simp only [momentData, id_eq] at hh
    simp only [z, sub_mul, Finset.sum_sub_distrib, hh, sub_self]
  have h := weighted_product_zero S (S.erase a) z 0 hz
  simp only [pow_zero, mul_one] at h
  have hsingle : (∑ x ∈ S, z x * ∏ b ∈ S.erase a, (x - b)) =
      z a * ∏ b ∈ S.erase a, (a - b) := by
    apply Finset.sum_eq_single a
    · intro x hx hxa
      have hx' : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [Finset.prod_eq_zero hx' (sub_self x), mul_zero]
    · intro hn
      exact False.elim (hn ha)
  rw [hsingle] at h
  have hp : ∏ b ∈ S.erase a, (a - b) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp)

/-- Weight function extended by zero outside its finite set of distinct means. -/
def supportWeight (S : Finset ℝ) (w : ℝ → ℝ) (a : ℝ) : ℝ := by
  classical
  exact if a ∈ S then w a else 0

private theorem moment_union (S U : Finset ℝ) (hSU : S ⊆ U) (w : ℝ → ℝ) (k : ℕ) :
    momentData U (supportWeight S w) id k = momentData S w id k := by
  classical
  unfold momentData
  rw [← Finset.sum_subset hSU (fun x _ hx => by simp [supportWeight, hx])]
  apply Finset.sum_congr rfl
  intro x hx
  simp [supportWeight, hx]

/-- At most d distinct mean times per mixture: moments 0 through 2d-1 determine
the complete weight at every mean. This upper bound is valid even for signed weights. -/
theorem identify_at_most_d {d : ℕ} (S T : Finset ℝ) (w v : ℝ → ℝ)
    (hS : S.card ≤ d) (hT : T.card ≤ d)
    (hm : ∀ k ≤ 2 * d - 1, momentData S w id k = momentData T v id k) :
    ∀ a : ℝ, supportWeight S w a = supportWeight T v a := by
  classical
  let U := S ∪ T
  have hU : U.card ≤ 2 * d := by
    have h := Finset.card_union_le S T
    dsimp [U]
    omega
  have hSU : S ⊆ U := Finset.subset_union_left
  have hTU : T ⊆ U := Finset.subset_union_right
  have hh := weights_eq_of_moments U (supportWeight S w) (supportWeight T v)
    (fun k hk => by
      rw [moment_union S U hSU, moment_union T U hTU]
      exact hm k (by omega))
  intro a
  by_cases ha : a ∈ U
  · exact hh a ha
  · have hs : a ∉ S := fun hx => ha (hSU hx)
    have ht : a ∉ T := fun hx => ha (hTU hx)
    simp [supportWeight, hs, ht]

/-- The upper bound applies directly to measured raw moments of positive parallel CSTR laws. -/
theorem identify_from_raw_moments {d : ℕ} (S T : Finset ℝ) (w v : ℝ → ℝ)
    (hS : S.card ≤ d) (hT : T.card ≤ d)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ T, 0 ≤ v i)
    (hposS : ∀ i ∈ S, 0 < i) (hposT : ∀ i ∈ T, 0 < i)
    (hs : ∑ i ∈ S, w i = 1) (ht : ∑ i ∈ T, v i = 1)
    (hm : ∀ k, 1 ≤ k → k ≤ 2 * d - 1 →
      (∫ t : ℝ, t ^ k ∂residenceMeasure (mixtureDensity S w id)) =
        ∫ t : ℝ, t ^ k ∂residenceMeasure (mixtureDensity T v id)) :
    ∀ a : ℝ, supportWeight S w a = supportWeight T v a := by
  apply identify_at_most_d S T w v hS hT
  intro k hk
  by_cases h0 : k = 0
  · subst k
    simp [momentData, hs, ht]
  · have he := hm k (by omega) hk
    rw [mixture_raw_moment S w id hw hposS k, mixture_raw_moment T v id hv hposT k] at he
    exact mul_left_cancel₀ (by positivity : (k.factorial : ℝ) ≠ 0) he

/-- Even indices of the odd binomial row 2n+1. -/
def evenIndices (n : ℕ) : Finset ℕ := (range (2 * n + 1 + 1)).filter (fun i => i % 2 = 0)
/-- Odd indices of the same row. -/
def oddIndices (n : ℕ) : Finset ℕ := (range (2 * n + 1 + 1)).filter (fun i => i % 2 ≠ 0)

/-- Positive distinct mean times indexed by one plus the binomial column. -/
def parityMean (i : ℕ) : ℝ := 1 + (i : ℝ)

/-- The normalized binomial weight in each parity mixture. -/
def parityWeight (n i : ℕ) : ℝ := ((2 * n + 1).choose i : ℝ) / (2 : ℝ) ^ (2 * n)

private theorem parity_indices_card (n : ℕ) :
    (evenIndices n).card = n + 1 ∧ (oddIndices n).card = n + 1 := by
  have he : evenIndices n = (range (n + 1)).image (fun i : ℕ => 2 * i) := by
    ext i
    simp only [evenIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro h
      refine ⟨i / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨j, hj, rfl⟩
      omega
  have ho : oddIndices n = (range (n + 1)).image (fun i : ℕ => 2 * i + 1) := by
    ext i
    simp only [oddIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro h
      refine ⟨i / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨j, hj, rfl⟩
      omega
  have hei : Function.Injective (fun i : ℕ => 2 * i) := by
    intro x y h
    change 2 * x = 2 * y at h
    omega
  have hoi : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro x y h
    change 2 * x + 1 = 2 * y + 1 at h
    omega
  rw [he, ho, Finset.card_image_of_injective _ hei,
    Finset.card_image_of_injective _ hoi, Finset.card_range]
  exact ⟨rfl, rfl⟩

/-- Signed binomial sum of powers, with a positive coefficient on the odd columns. -/
def alternatingPowerSum (m k : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * parityMean i ^ k

theorem alternatingPowerSum_zero {m k : ℕ} (hk : k < m) : alternatingPowerSum m k = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hk) (1 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [alternatingPowerSum, parityMean, zsmul_eq_mul, nsmul_eq_mul, mul_assoc] using h

theorem alternatingPowerSum_diagonal (m : ℕ) :
    alternatingPowerSum m m = (m.factorial : ℝ) := by
  have h := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := m)) (1 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [alternatingPowerSum, parityMean, zsmul_eq_mul, nsmul_eq_mul, mul_assoc] using h

private theorem parity_sign {n i : ℕ} (hi : i < 2 * n + 1 + 1) :
    (-1 : ℝ) ^ (2 * n + 1 - i) = if i % 2 = 0 then -1 else 1 := by
  by_cases he : i % 2 = 0
  · have hodd : Odd (2 * n + 1 - i) := ⟨(2 * n + 1 - i) / 2, by omega⟩
    rw [ite_eq_left he, hodd.neg_one_pow]
  · have heven : Even (2 * n + 1 - i) := ⟨(2 * n + 1 - i) / 2, by omega⟩
    rw [ite_eq_right he, heven.neg_one_pow]

private theorem alternating_split (n k : ℕ) :
    alternatingPowerSum (2 * n + 1) k =
      (∑ i ∈ oddIndices n, ((2 * n + 1).choose i : ℝ) * parityMean i ^ k) -
        ∑ i ∈ evenIndices n, ((2 * n + 1).choose i : ℝ) * parityMean i ^ k := by
  unfold alternatingPowerSum
  rw [← Finset.sum_filter_add_sum_filter_not (range (2 * n + 1 + 1)) (fun i => i % 2 = 0)]
  change (∑ i ∈ evenIndices n, _) + (∑ i ∈ oddIndices n, _) = _
  have he : (∑ i ∈ evenIndices n,
      (-1 : ℝ) ^ (2 * n + 1 - i) * ((2 * n + 1).choose i : ℝ) * parityMean i ^ k) =
      -(∑ i ∈ evenIndices n, ((2 * n + 1).choose i : ℝ) * parityMean i ^ k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := mem_filter.mp hi
    rw [parity_sign (mem_range.mp h.1), ite_eq_left h.2]
    ring
  have ho : (∑ i ∈ oddIndices n,
      (-1 : ℝ) ^ (2 * n + 1 - i) * ((2 * n + 1).choose i : ℝ) * parityMean i ^ k) =
      ∑ i ∈ oddIndices n, ((2 * n + 1).choose i : ℝ) * parityMean i ^ k := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := mem_filter.mp hi
    rw [parity_sign (mem_range.mp h.1), ite_eq_right h.2, one_mul]
  rw [he, ho]
  ring

private theorem parity_normalized (S : Finset ℕ) (n k : ℕ) :
    momentData S (parityWeight n) parityMean k =
      (∑ i ∈ S, ((2 * n + 1).choose i : ℝ) * parityMean i ^ k) / (2 : ℝ) ^ (2 * n) := by
  rw [momentData, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold parityWeight
  ring

/-- Sharp equal measured normalized moments below order 2n+1. -/
theorem parity_lower_moments (n : ℕ) {k : ℕ} (hk : k < 2 * n + 1) :
    momentData (evenIndices n) (parityWeight n) parityMean k =
      momentData (oddIndices n) (parityWeight n) parityMean k := by
  have h := alternatingPowerSum_zero hk
  rw [alternating_split] at h
  rw [parity_normalized, parity_normalized, sub_eq_zero.mp h]

/-- At the first unmatched order the odd mixture has the positive factorial gap. -/
theorem parity_normalized_gap (n : ℕ) :
    momentData (oddIndices n) (parityWeight n) parityMean (2 * n + 1) -
      momentData (evenIndices n) (parityWeight n) parityMean (2 * n + 1) =
      ((2 * n + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * n) := by
  rw [parity_normalized, parity_normalized, ← sub_div, ← alternating_split,
    alternatingPowerSum_diagonal]

/-- Each parity is a normalized, strictly positive mixture with n+1 distinct means. -/
theorem parity_mixtures_admissible (n : ℕ) :
    (evenIndices n).card = n + 1 ∧ (oddIndices n).card = n + 1 ∧
      Function.Injective parityMean ∧
      (∀ i, 0 < parityMean i) ∧
      (∀ i ∈ evenIndices n, 0 < parityWeight n i) ∧
      (∀ i ∈ oddIndices n, 0 < parityWeight n i) ∧
      (∑ i ∈ evenIndices n, parityWeight n i) = 1 ∧
      (∑ i ∈ oddIndices n, parityWeight n i) = 1 := by
  have hc := parity_indices_card n
  have hpos (i : ℕ) (hi : i < 2 * n + 1 + 1) : 0 < parityWeight n i := by
    unfold parityWeight
    exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : i ≤ 2 * n + 1))
      (by positivity)
  have hequal := parity_lower_moments n (k := 0) (by omega)
  simp only [momentData, pow_zero, mul_one] at hequal
  have hsumNat := Nat.sum_range_choose (2 * n + 1)
  have hsum : (∑ i ∈ range (2 * n + 1 + 1), parityWeight n i) = 2 := by
    unfold parityWeight
    rw [← Finset.sum_div]
    have hcast : (∑ i ∈ range (2 * n + 1 + 1), ((2 * n + 1).choose i : ℝ)) =
        (2 : ℝ) ^ (2 * n + 1) := by exact_mod_cast hsumNat
    rw [hcast, pow_succ]
    field_simp
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => i % 2 = 0)] at hsum
  change (∑ i ∈ evenIndices n, parityWeight n i) +
    (∑ i ∈ oddIndices n, parityWeight n i) = 2 at hsum
  refine ⟨hc.1, hc.2, ?_, ?_, ?_, ?_, by linarith only [hsum, hequal],
    by linarith only [hsum, hequal]⟩
  · intro i j hij
    unfold parityMean at hij
    exact_mod_cast (add_left_cancel hij)
  · intro i
    unfold parityMean
    positivity
  · intro i hi
    exact hpos i (mem_range.mp (mem_filter.mp hi).1)
  · intro i hi
    exact hpos i (mem_range.mp (mem_filter.mp hi).1)

/-- Sharpness in actual measured raw moments: n+1 positive tanks per mixture,
same first 2n measured moments, first difference exactly ((2n+1)!)²/2^(2n). -/
theorem parity_raw_moments_sharp (n : ℕ) :
    (∀ k < 2 * n + 1,
      (∫ t : ℝ, t ^ k ∂residenceMeasure (mixtureDensity (evenIndices n)
        (parityWeight n) parityMean)) =
      ∫ t : ℝ, t ^ k ∂residenceMeasure (mixtureDensity (oddIndices n)
        (parityWeight n) parityMean)) ∧
    (∫ t : ℝ, t ^ (2 * n + 1) ∂residenceMeasure (mixtureDensity (oddIndices n)
      (parityWeight n) parityMean)) -
      (∫ t : ℝ, t ^ (2 * n + 1) ∂residenceMeasure (mixtureDensity (evenIndices n)
        (parityWeight n) parityMean)) =
        ((2 * n + 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n) := by
  obtain ⟨_, _, _, hτ, he, ho, _, _⟩ := parity_mixtures_admissible n
  have hE (k : ℕ) := mixture_raw_moment (evenIndices n) (parityWeight n) parityMean
    (fun i hi => (he i hi).le) (fun i _ => hτ i) k
  have hO (k : ℕ) := mixture_raw_moment (oddIndices n) (parityWeight n) parityMean
    (fun i hi => (ho i hi).le) (fun i _ => hτ i) k
  constructor
  · intro k hk
    rw [hE, hO, parity_lower_moments n hk]
  · rw [hO, hE, ← mul_sub, parity_normalized_gap]
    ring

/-- Explicit two-tank counterexample: means (1,3) and (2,4), with respective
weights (1/4,3/4) and (3/4,1/4), agree in first two raw moments. -/
theorem two_tank_raw_witness :
    let E := residenceMeasure (mixtureDensity (evenIndices 1) (parityWeight 1) parityMean)
    let O := residenceMeasure (mixtureDensity (oddIndices 1) (parityWeight 1) parityMean)
    (∫ t : ℝ, t ∂E) = 5 / 2 ∧ (∫ t : ℝ, t ∂O) = 5 / 2 ∧
      (∫ t : ℝ, t ^ 2 ∂E) = 14 ∧ (∫ t : ℝ, t ^ 2 ∂O) = 14 ∧
      (∫ t : ℝ, t ^ 3 ∂E) = 123 ∧ (∫ t : ℝ, t ^ 3 ∂O) = 132 := by
  obtain ⟨_, _, _, hτ, he, ho, _, _⟩ := parity_mixtures_admissible 1
  have hE (k : ℕ) := mixture_raw_moment (evenIndices 1) (parityWeight 1) parityMean
    (fun i hi => (he i hi).le) (fun i _ => hτ i) k
  have hO (k : ℕ) := mixture_raw_moment (oddIndices 1) (parityWeight 1) parityMean
    (fun i hi => (ho i hi).le) (fun i _ => hτ i) k
  have hEven : evenIndices 1 = {0, 2} := by decide
  have hOdd : oddIndices 1 = {1, 3} := by decide
  dsimp
  rw [← show (fun t : ℝ => t ^ 1) = (fun t : ℝ => t) by simp, hE, hO, hE, hO, hE, hO,
    hEven, hOdd]
  norm_num [momentData, parityWeight, parityMean, Nat.choose]

end

end FormalChem.ChemicalEngineering.ParallelCSTRMoments
