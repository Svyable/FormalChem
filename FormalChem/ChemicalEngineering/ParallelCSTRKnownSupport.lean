module

public import FormalChem.ChemicalEngineering.ParallelCSTRMoments
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Known-support parallel CSTR weight calibration

When the distinct positive component mean times are known, the inverse
transpose Vandermonde matrix converts factorial-normalized moment errors
into weight errors. Each row gives an exact sharp error amplification,
attainable near uniform positive weights with fixed total probability.

Classical interpolation; native Vandermonde inverse recipe inspired by
Jiyuan Tan, CausalSmith, SymmetricAtomSolve.lean at
409b01f06872ff7e2e298f9f46bc1c7d811d5966 (Apache-2.0). No donor package
or alternate measure representation is required.

This is a deterministic finite known-support inverse problem, not general
phase-type topology recovery or a statistical confidence statement.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.ParallelCSTRKnownSupport

open Finset Matrix Polynomial MeasureTheory
open ParallelCSTRMoments (momentData mixtureDensity mixture_raw_moment)
open ResidenceTimeDistribution (residenceMeasure)

noncomputable section

/-- Rows are measured moment orders, columns are distinct mean times. -/
def momentMatrix {n : ℕ} (τ : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.vandermonde τ).transpose

/-- Factorial-normalized moment vector on a known finite support. -/
def momentVec {n : ℕ} (τ w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (momentMatrix τ).mulVec w

/-- Exact inverse moment-to-weight matrix. -/
def inverseMoment {n : ℕ} (τ : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (momentMatrix τ)⁻¹

/-- Weight recovery by the inverse transpose Vandermonde matrix. -/
def recoverWeights {n : ℕ} (τ b : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (inverseMoment τ).mulVec b

/-- Nonnegative and normalized finite mixing weights. -/
def probabilityWeights {n : ℕ} (w : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

theorem momentVec_eq_data {n : ℕ} (τ w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    momentVec τ w k = momentData univ w τ k.val := by
  simp [momentVec, momentMatrix, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
    momentData, mul_comm]

theorem momentVec_zero {n : ℕ} (τ w : Fin (n + 1) → ℝ) :
    momentVec τ w 0 = ∑ j, w j := by
  rw [momentVec_eq_data]
  simp [momentData]

/-- Actual raw moment of the existing native parallel CSTR law. -/
theorem raw_moment_of_known_support {n : ℕ} (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ j, 0 < τ j) (hw : ∀ j, 0 ≤ w j) (k : Fin (n + 1)) :
    (∫ t : ℝ, t ^ k.val ∂residenceMeasure (mixtureDensity univ w τ)) =
      (k.val.factorial : ℝ) * momentVec τ w k := by
  rw [momentVec_eq_data]
  exact mixture_raw_moment univ w τ (fun j _ => hw j) (fun j _ => hτ j) k.val

private theorem momentMatrix_det_unit {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) : IsUnit (momentMatrix τ).det := by
  unfold momentMatrix
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hτ)

theorem recover_moments {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (w : Fin (n + 1) → ℝ) : recoverWeights τ (momentVec τ w) = w := by
  unfold recoverWeights inverseMoment momentVec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (momentMatrix_det_unit hτ),
    Matrix.one_mulVec]

theorem moments_of_recover {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (b : Fin (n + 1) → ℝ) : momentVec τ (recoverWeights τ b) = b := by
  unfold recoverWeights inverseMoment momentVec
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (momentMatrix_det_unit hτ),
    Matrix.one_mulVec]

/-- Error identity for every individual weight. -/
theorem weight_error_identity {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (w v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    w i - v i = ∑ k, inverseMoment τ i k * (momentVec τ w k - momentVec τ v k) := by
  calc
    _ = recoverWeights τ (momentVec τ w) i - recoverWeights τ (momentVec τ v) i := by
      simp only [recover_moments hτ]
    _ = _ := by
      simp only [recoverWeights, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- Exact row norm for a coordinatewise moment error box with given scales. -/
def boxAmplification {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (budget : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k, |inverseMoment τ i k| * budget k

/-- Generic box noise bound. The zeroth-coordinate budget may be set to zero. -/
theorem weight_error_bound {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (w v budget : Fin (n + 1) → ℝ) (i : Fin (n + 1)) {ε : ℝ}
    (herr : ∀ k, |momentVec τ w k - momentVec τ v k| ≤ ε * budget k) :
    |w i - v i| ≤ ε * boxAmplification τ i budget := by
  rw [weight_error_identity hτ]
  calc
    _ ≤ ∑ k, |inverseMoment τ i k * (momentVec τ w k - momentVec τ v k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ε * boxAmplification τ i budget := by
      rw [boxAmplification, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      calc
        _ ≤ |inverseMoment τ i k| * (ε * budget k) :=
          mul_le_mul_of_nonneg_left (herr k) (abs_nonneg _)
        _ = _ := by ring

/-- A sign-aligned corner of the moment error box for a selected row. -/
def signedBudget {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (budget : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if 0 ≤ inverseMoment τ i k then budget k else -budget k

private theorem signedBudget_abs {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (budget : Fin (n + 1) → ℝ) (hb : ∀ k, 0 ≤ budget k) (k : Fin (n + 1)) :
    |signedBudget τ i budget k| = budget k := by
  unfold signedBudget
  split <;> simp [abs_of_nonneg (hb k)]

private theorem signedBudget_recover {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (budget : Fin (n + 1) → ℝ) :
    recoverWeights τ (signedBudget τ i budget) i = boxAmplification τ i budget := by
  simp only [recoverWeights, Matrix.mulVec, dotProduct, boxAmplification]
  apply Finset.sum_congr rfl
  intro k _
  unfold signedBudget
  by_cases h : 0 ≤ inverseMoment τ i k
  · simp [h, abs_of_nonneg h]
  · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
    ring

/-- Every sufficiently small scaled error box has an exact attaining pair of
normalized nonnegative mixing weights near the uniform law. This is actual
probability attainment, not unrestricted signed perturbations. -/
theorem sharp_probability_box {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (i : Fin (n + 1)) (budget : Fin (n + 1) → ℝ) (hb : ∀ k, 0 ≤ budget k)
    (hzero : budget 0 = 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ w v : Fin (n + 1) → ℝ, probabilityWeights w ∧ probabilityWeights v ∧
        (∀ k, |momentVec τ w k - momentVec τ v k| = ε * budget k) ∧
        w i - v i = ε * boxAmplification τ i budget := by
  let e := signedBudget τ i budget
  let z := recoverWeights τ e
  have he0 : e 0 = 0 := by simp [e, signedBudget, hzero]
  have hz : momentVec τ z = e := moments_of_recover hτ e
  have hzsum : ∑ j, z j = 0 := by
    rw [← momentVec_zero τ z, hz, he0]
  let u : ℝ := 1 / (n + 1 : ℕ)
  have hu : 0 < u := by dsimp [u]; positivity
  let v : Fin (n + 1) → ℝ := fun _ => u
  have hvsum : ∑ j, v j = 1 := by
    simp [v, u, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  let B : ℝ := ∑ j, |z j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => abs_nonneg (z j))
  let ε₀ : ℝ := u / (B + 1)
  have hD : 0 < B + 1 := by linarith
  have hε₀ : 0 < ε₀ := div_pos hu hD
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεle
  let w := v + ε • z
  have hbudget : ε * (B + 1) ≤ u := (le_div_iff₀ hD).mp hεle
  have hwnon (j : Fin (n + 1)) : 0 ≤ w j := by
    have hbz : |z j| ≤ B := Finset.single_le_sum (fun k _ => abs_nonneg (z k)) (mem_univ j)
    have hez := mul_le_mul_of_nonneg_left hbz hε.le
    have hneg := mul_le_mul_of_nonneg_left ((abs_le.mp (le_refl (|z j|))).1) hε.le
    change 0 ≤ u + ε * z j
    nlinarith only [hbudget, hez, hneg, hε]
  have hwsum : ∑ j, w j = 1 := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvsum, hzsum, mul_zero, add_zero]
  have hmw : momentVec τ w = momentVec τ v + ε • e := by
    change (momentMatrix τ).mulVec (v + ε • z) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change momentVec τ v + ε • momentVec τ z = _
    rw [hz]
  refine ⟨w, v, ⟨hwnon, hwsum⟩, ⟨fun _ => hu.le, hvsum⟩, ?_, ?_⟩
  · intro k
    rw [hmw]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_pos hε, e, signedBudget_abs τ i budget hb]
  · change v i + ε * z i - v i = _
    rw [add_sub_cancel_left, show z i = _ from signedBudget_recover τ i budget]

/-- Coordinatewise normalized moment uncertainty with known total mass. -/
def normalizedBudget {n : ℕ} (k : Fin (n + 1)) : ℝ := if k = 0 then 0 else 1

/-- Coordinatewise raw moment uncertainty: factorial scaling is load-bearing. -/
def rawBudget {n : ℕ} (k : Fin (n + 1)) : ℝ :=
  if k = 0 then 0 else 1 / (k.val.factorial : ℝ)

/-- Sharp normalized-moment row norm (zeroth order not charged). -/
def normalizedRowNorm {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  boxAmplification τ i normalizedBudget

/-- Sharp raw-moment row norm with factorial-adjusted coefficients. -/
def rawRowNorm {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  boxAmplification τ i rawBudget

theorem normalized_row_bound {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    {w v : Fin (n + 1) → ℝ} (hw : probabilityWeights w) (hv : probabilityWeights v)
    (i : Fin (n + 1)) {ε : ℝ} (herr : ∀ k ≠ 0, |momentVec τ w k - momentVec τ v k| ≤ ε) :
    |w i - v i| ≤ ε * normalizedRowNorm τ i := by
  apply weight_error_bound hτ w v normalizedBudget i
  intro k
  by_cases hk : k = 0
  · subst k
    rw [momentVec_zero, momentVec_zero, hw.2, hv.2]
    simp [normalizedBudget]
  · simpa [normalizedBudget, hk] using herr k hk

theorem raw_row_bound {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (hpos : ∀ j, 0 < τ j) {w v : Fin (n + 1) → ℝ}
    (hw : probabilityWeights w) (hv : probabilityWeights v) (i : Fin (n + 1)) {ε : ℝ}
    (herr : ∀ k : Fin (n + 1), k ≠ 0 →
      |(∫ t : ℝ, t ^ k.val ∂residenceMeasure (mixtureDensity univ w τ)) -
        (∫ t : ℝ, t ^ k.val ∂residenceMeasure (mixtureDensity univ v τ))| ≤ ε) :
    |w i - v i| ≤ ε * rawRowNorm τ i := by
  apply weight_error_bound hτ w v rawBudget i
  intro k
  by_cases hk : k = 0
  · subst k
    rw [momentVec_zero, momentVec_zero, hw.2, hv.2]
    simp [rawBudget]
  · have he := herr k hk
    have hfac : 0 < (k.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [raw_moment_of_known_support τ w hpos hw.1, raw_moment_of_known_support τ v hpos hv.1,
      ← mul_sub, abs_mul, abs_of_pos hfac] at he
    rw [rawBudget, ite_eq_right hk, ← mul_div_assoc, mul_one]
    apply (le_div_iff₀ hfac).mpr
    simpa only [mul_comm] using he

/-- The normalized-moment row bound is sharp for positive sufficiently small noise. -/
theorem normalized_row_sharp {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (i : Fin (n + 1)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ w v : Fin (n + 1) → ℝ, probabilityWeights w ∧ probabilityWeights v ∧
        (∀ k ≠ 0, |momentVec τ w k - momentVec τ v k| = ε) ∧
        w i - v i = ε * normalizedRowNorm τ i := by
  obtain ⟨ε₀, hε₀, h⟩ := sharp_probability_box hτ i normalizedBudget
    (by intro k; unfold normalizedBudget; split <;> norm_num) (by simp [normalizedBudget])
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hle
  obtain ⟨w, v, hw, hv, he, hi⟩ := h ε hε hle
  exact ⟨w, v, hw, hv, fun k hk => by simpa [normalizedBudget, hk] using he k, hi⟩

/-- Separate sharpness of the raw-moment error norm in the actual native CSTR laws. -/
theorem raw_row_sharp {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (hpos : ∀ j, 0 < τ j) (i : Fin (n + 1)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ w v : Fin (n + 1) → ℝ, probabilityWeights w ∧ probabilityWeights v ∧
        (∀ k : Fin (n + 1), k ≠ 0 →
          |(∫ t : ℝ, t ^ k.val ∂residenceMeasure (mixtureDensity univ w τ)) -
            (∫ t : ℝ, t ^ k.val ∂residenceMeasure (mixtureDensity univ v τ))| = ε) ∧
        w i - v i = ε * rawRowNorm τ i := by
  have hb (k : Fin (n + 1)) : 0 ≤ rawBudget k := by
    unfold rawBudget
    split <;> positivity
  obtain ⟨ε₀, hε₀, h⟩ := sharp_probability_box hτ i rawBudget hb (by simp [rawBudget])
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hle
  obtain ⟨w, v, hw, hv, he, hi⟩ := h ε hε hle
  refine ⟨w, v, hw, hv, ?_, hi⟩
  intro k hk
  have hfac : 0 < (k.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [raw_moment_of_known_support τ w hpos hw.1, raw_moment_of_known_support τ v hpos hv.1,
    ← mul_sub, abs_mul, abs_of_pos hfac, he k, rawBudget, ite_eq_right hk]
  field_simp

/-- Monic Lagrange numerator for the selected mean. -/
def isolator {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ[X] :=
  ∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (X - C (τ j))

/-- Product of node separations in that Lagrange denominator. -/
def nodeDenominator {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (τ i - τ j)

private theorem nodeDenominator_ne {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) (i : Fin (n + 1)) : nodeDenominator τ i ≠ 0 := by
  unfold nodeDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hτ h).symm)

private theorem isolator_degree {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (isolator τ i).natDegree = n := by
  unfold isolator
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem isolator_eval {n : ℕ} (τ : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    (isolator τ i).eval (τ j) = if j = i then nodeDenominator τ i else 0 := by
  unfold isolator
  rw [Polynomial.eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  by_cases h : j = i
  · subst j
    simp [nodeDenominator]
  · rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, mem_univ _⟩) (sub_self _)

private theorem isolator_eval_sum {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    (∑ k : Fin (n + 1), (isolator τ i).coeff k.val * x ^ k.val) = (isolator τ i).eval x := by
  rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by rw [isolator_degree]; omega),
    Fin.sum_univ_eq_sum_range]

private theorem isolator_moment {n : ℕ} (τ w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∑ k, (isolator τ i).coeff k.val * momentVec τ w k) = w i * nodeDenominator τ i := by
  calc
    _ = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
        (isolator τ i).coeff k.val * (w j * τ j ^ k.val) := by
      simp only [momentVec_eq_data, momentData, Finset.mul_sum]
    _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (isolator τ i).coeff k.val * (w j * τ j ^ k.val) := Finset.sum_comm
    _ = ∑ j, w j * (isolator τ i).eval (τ j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← isolator_eval_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [isolator_eval, mul_ite, mul_zero]
      simp

/-- Each entry of the exact inverse is its classical Lagrange coefficient. -/
theorem inverse_entry_lagrange {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ)
    (i k : Fin (n + 1)) :
    inverseMoment τ i k = (isolator τ i).coeff k.val / nodeDenominator τ i := by
  let b : Fin (n + 1) → ℝ := fun l => if l = k then 1 else 0
  have h := isolator_moment τ (recoverWeights τ b) i
  rw [moments_of_recover hτ] at h
  have hl : (∑ l : Fin (n + 1), (isolator τ i).coeff l.val * b l) =
      (isolator τ i).coeff k.val := by simp [b, mul_ite]
  have hr : recoverWeights τ b i = inverseMoment τ i k := by
    simp [recoverWeights, Matrix.mulVec, dotProduct, b, mul_ite]
  rw [hl, hr] at h
  exact (eq_div_iff (nodeDenominator_ne hτ i)).mpr h.symm

private theorem positive_poly_degree {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (X + C (τ j))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

/-- Positive roots make the absolute Lagrange numerator coefficients equal to the
corresponding coefficients of the positive-sign polynomial. -/
private theorem abs_isolator_coeff {n : ℕ} (τ : Fin (n + 1) → ℝ) (i k : Fin (n + 1))
    (hτ : ∀ j, 0 < τ j) :
    |(isolator τ i).coeff k.val| =
      (∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (X + C (τ j))).coeff k.val := by
  let S := (univ.erase i : Finset (Fin (n + 1)))
  have hc : S.card = n := by simp [S]
  have hk : k.val ≤ S.card := by rw [hc]; omega
  have he := Finset.prod_X_add_C_coeff S (fun j => -τ j) hk
  simp only [map_neg, ← sub_eq_add_neg] at he
  change |(∏ j ∈ S, (X - C (τ j))).coeff k.val| = _
  rw [he, Finset.prod_X_add_C_coeff _ τ hk]
  have hsum : (∑ t ∈ S.powersetCard (S.card - k.val), ∏ j ∈ t, -τ j) =
      (-1 : ℝ) ^ (S.card - k.val) *
        (∑ t ∈ S.powersetCard (S.card - k.val), ∏ j ∈ t, τ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
  rw [hsum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_nonneg (Finset.sum_nonneg (fun t _ =>
    Finset.prod_nonneg (fun j _ => (hτ j).le)))

/-- Explicit sharp normalized-coordinate row amplification in terms of products
of the other positive means and the distances between distinct means. -/
theorem normalized_row_product {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hinj : Function.Injective τ) (hτ : ∀ j, 0 < τ j) (i : Fin (n + 1)) :
    normalizedRowNorm τ i =
      ((∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (1 + τ j)) -
        ∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), τ j) /
      (∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), |τ i - τ j|) := by
  let Q : ℝ[X] := ∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (X + C (τ j))
  have hdeg : Q.natDegree < n + 1 := by dsimp [Q]; rw [positive_poly_degree]; omega
  have hsum : (∑ k : Fin (n + 1), Q.coeff k.val) = Q.eval 1 := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Fin.sum_univ_eq_sum_range]
    simp
  have hzero : Q.coeff 0 = ∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), τ j := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Q, Polynomial.eval_prod]
  have hone : Q.eval 1 = ∏ j ∈ (univ.erase i : Finset (Fin (n + 1))), (1 + τ j) := by
    simp [Q, Polynomial.eval_prod]
  have htail : (∑ k : Fin (n + 1), if k = 0 then 0 else Q.coeff k.val) =
      (∑ k : Fin (n + 1), Q.coeff k.val) - Q.coeff 0 := by
    calc
      _ = ∑ k : Fin (n + 1), (Q.coeff k.val - (if k = 0 then Q.coeff k.val else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp_all
      _ = _ := by rw [Finset.sum_sub_distrib]; simp
  calc
    _ = ∑ k : Fin (n + 1), (if k = 0 then 0 else Q.coeff k.val) / |nodeDenominator τ i| := by
      unfold normalizedRowNorm boxAmplification
      apply Finset.sum_congr rfl
      intro k _
      rw [inverse_entry_lagrange hinj, abs_div, abs_isolator_coeff τ i k hτ]
      by_cases hk : k = 0 <;> simp [normalizedBudget, hk, Q]
    _ = _ := by
      rw [← Finset.sum_div, htail, hsum, hzero, hone, nodeDenominator, Finset.abs_prod]

/-- No nonzero-order moments are needed for a single known branch of mass one. -/
theorem single_known_branch_norm (τ : Fin 1 → ℝ) (i : Fin 1) : normalizedRowNorm τ i = 0 := by
  unfold normalizedRowNorm boxAmplification normalizedBudget
  apply Finset.sum_eq_zero
  intro k _
  have hk : k = 0 := by
    apply Fin.ext
    change k.val = 0
    have := k.isLt
    omega
  simp [hk]

/-- For two known means 1 and 3, the exact row gain is one-half. -/
theorem two_known_branch_norm :
    normalizedRowNorm (![1, 3] : Fin 2 → ℝ) 0 = 1 / 2 := by
  have hinj : Function.Injective (![1, 3] : Fin 2 → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at *
  have hp : ∀ j : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j <;> norm_num
  rw [normalized_row_product hinj hp]
  have hS : (univ.erase (0 : Fin 2)) = {1} := by decide
  rw [hS]
  norm_num

end

end FormalChem.ChemicalEngineering.ParallelCSTRKnownSupport
