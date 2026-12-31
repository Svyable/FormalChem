module

public import FormalChem.ChemicalEngineering.ParallelCSTRMoments

/-!
# Sharp noise obstruction for parallel CSTR mixtures

The finite parity construction is robustly hard to distinguish after scaling.
A positive shift and spacing δ make the highest necessary raw moment differ by
a multiple of δ^(2d−1), while the optimal finite mixing-law transport cost is
exactly δ. These are deterministic bounded-error statements, not statistical
confidence bounds, general phase-type recovery, or transport of the physical
residence-time distributions.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.ParallelCSTRNoise

open Set Finset MeasureTheory
open ParallelCSTRMoments (momentData mixtureDensity mixture_raw_moment evenIndices
  oddIndices parityWeight parity_mixtures_admissible)
open ResidenceTimeDistribution (residenceMeasure)

noncomputable section

/-- Positive shifted and scaled mean times, indexed by the binomial column. -/
def affineMean (a δ : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * δ

/-- Factorial-scaled raw moment of a parity-indexed mixing law. -/
def affineRawMoment (S : Finset ℕ) (n : ℕ) (a δ : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * momentData S (parityWeight n) (affineMean a δ) k

/-- The shifted mean remains positive throughout the calibrated domain. -/
theorem affineMean_pos {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (i : ℕ) :
    0 < affineMean a δ i := by
  unfold affineMean
  positivity

/-- Positive spacing preserves distinct means. -/
theorem affineMean_injective {a δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (affineMean a δ) := by
  intro i j h
  unfold affineMean at h
  have hh : (i : ℝ) * δ = (j : ℝ) * δ := add_left_cancel h
  exact_mod_cast (mul_right_cancel₀ hδ.ne' hh)

/-- The algebraic shifted raw moment is the true native mixture integral. -/
theorem affine_raw_moment_eq (S : Finset ℕ) (n : ℕ) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (k : ℕ) :
    (∫ t : ℝ, t ^ k ∂residenceMeasure (mixtureDensity S (parityWeight n)
      (affineMean a δ))) = affineRawMoment S n a δ k := by
  exact mixture_raw_moment S (parityWeight n) (affineMean a δ)
    (fun i _ => by unfold parityWeight; positivity) (fun i _ => affineMean_pos ha hδ i) k

private def signedPower (m k : ℕ) (a δ : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * affineMean a δ i ^ k

private theorem shifted_power_zero {m k : ℕ} (hk : k < m) (y : ℝ) :
    (∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * (y + i) ^ k) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hk) y
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul, nsmul_eq_mul, mul_assoc] using h

private theorem shifted_power_diagonal (m : ℕ) (y : ℝ) :
    (∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * (y + i) ^ m) =
      (m.factorial : ℝ) := by
  have h := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := m)) y
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul, nsmul_eq_mul, mul_assoc] using h

private theorem signedPower_scale (m k : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    signedPower m k a δ = δ ^ k *
      (∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * (a / δ + i) ^ k) := by
  unfold signedPower
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : affineMean a δ i = δ * (a / δ + i) := by
    unfold affineMean
    field_simp [hδ.ne']
  rw [h, mul_pow]
  ring

private theorem parity_sign {n i : ℕ} (hi : i < 2 * n + 1 + 1) :
    (-1 : ℝ) ^ (2 * n + 1 - i) = if i % 2 = 0 then -1 else 1 := by
  by_cases he : i % 2 = 0
  · have hodd : Odd (2 * n + 1 - i) := ⟨(2 * n + 1 - i) / 2, by omega⟩
    rw [ite_eq_left he, hodd.neg_one_pow]
  · have heven : Even (2 * n + 1 - i) := ⟨(2 * n + 1 - i) / 2, by omega⟩
    rw [ite_eq_right he, heven.neg_one_pow]

private theorem signed_split (n k : ℕ) (a δ : ℝ) :
    signedPower (2 * n + 1) k a δ =
      (∑ i ∈ oddIndices n, ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k) -
        ∑ i ∈ evenIndices n, ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k := by
  unfold signedPower
  rw [← Finset.sum_filter_add_sum_filter_not (range (2 * n + 1 + 1)) (fun i => i % 2 = 0)]
  change (∑ i ∈ evenIndices n, _) + (∑ i ∈ oddIndices n, _) = _
  have he : (∑ i ∈ evenIndices n,
      (-1 : ℝ) ^ (2 * n + 1 - i) * ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k) =
      -(∑ i ∈ evenIndices n, ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_filter.mp hi
    rw [parity_sign (Finset.mem_range.mp h.1), ite_eq_left h.2]
    ring
  have ho : (∑ i ∈ oddIndices n,
      (-1 : ℝ) ^ (2 * n + 1 - i) * ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k) =
      ∑ i ∈ oddIndices n, ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_filter.mp hi
    rw [parity_sign (Finset.mem_range.mp h.1), ite_eq_right h.2, one_mul]
  rw [he, ho]
  ring

private theorem affine_normalized (S : Finset ℕ) (n k : ℕ) (a δ : ℝ) :
    momentData S (parityWeight n) (affineMean a δ) k =
      (∑ i ∈ S, ((2 * n + 1).choose i : ℝ) * affineMean a δ i ^ k) / (2 : ℝ) ^ (2 * n) := by
  rw [momentData, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold parityWeight
  ring

/-- Highest-order raw moment gap of the shifted and scaled parity mixture pair. -/
def rawGap (n : ℕ) (δ : ℝ) : ℝ :=
  ((2 * n + 1).factorial : ℝ) ^ 2 * δ ^ (2 * n + 1) / (2 : ℝ) ^ (2 * n)

/-- The first 2n measured raw moments still agree exactly after translation and dilation. -/
theorem affine_lower_moments (n : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : k < 2 * n + 1) :
    affineRawMoment (evenIndices n) n a δ k = affineRawMoment (oddIndices n) n a δ k := by
  have h : signedPower (2 * n + 1) k a δ = 0 := by
    rw [signedPower_scale _ _ _ hδ, shifted_power_zero hk, mul_zero]
  rw [signed_split] at h
  unfold affineRawMoment
  rw [affine_normalized, affine_normalized, sub_eq_zero.mp h]

/-- Exact highest-order raw moment gap, valid at every positive shift and spacing. -/
theorem affine_raw_gap (n : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    affineRawMoment (oddIndices n) n a δ (2 * n + 1) -
      affineRawMoment (evenIndices n) n a δ (2 * n + 1) = rawGap n δ := by
  unfold affineRawMoment
  rw [← mul_sub, affine_normalized, affine_normalized, ← sub_div, ← signed_split,
    signedPower_scale _ _ _ hδ, shifted_power_diagonal]
  unfold rawGap
  ring

/-- Independent absolute errors bounded by ε admit a common report through order 2n+1. -/
def commonMomentReport (n : ℕ) (a δ ε : ℝ) : Prop :=
  ∃ y : ℕ → ℝ, ∀ k ≤ 2 * n + 1,
    |y k - affineRawMoment (evenIndices n) n a δ k| ≤ ε ∧
      |y k - affineRawMoment (oddIndices n) n a δ k| ≤ ε

/-- Exact deterministic noise threshold, with the midpoint report attaining equality. -/
theorem common_report_iff (n : ℕ) (a : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) :
    commonMomentReport n a δ ε ↔ rawGap n δ ≤ 2 * ε := by
  constructor
  · rintro ⟨y, hy⟩
    have h := hy (2 * n + 1) le_rfl
    have he := abs_le.mp h.1
    have ho := abs_le.mp h.2
    linarith only [he.2, ho.1, affine_raw_gap n a hδ]
  · intro hg
    refine ⟨fun k => (affineRawMoment (evenIndices n) n a δ k +
      affineRawMoment (oddIndices n) n a δ k) / 2, ?_⟩
    intro k hk
    by_cases hlt : k < 2 * n + 1
    · have he := affine_lower_moments n a hδ hlt
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [he, hε]
    · have hk' : k = 2 * n + 1 := by omega
      subst k
      have hfac : 0 < ((2 * n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hpos : 0 < rawGap n δ := by
        unfold rawGap
        exact div_pos (mul_pos (pow_pos hfac 2) (pow_pos hδ _)) (by positivity)
      have he := affine_raw_gap n a hδ
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [he, hg, hpos, hε]

/-- A finite nonnegative coupling of the two indexed mixing laws.
This couples the distributions of component means, not the residence measures. -/
def IsParityCoupling (n : ℕ) (γ : ℕ → ℕ → ℝ) : Prop :=
  (∀ i ∈ evenIndices n, ∀ j ∈ oddIndices n, 0 ≤ γ i j) ∧
  (∀ i ∈ evenIndices n, ∑ j ∈ oddIndices n, γ i j = parityWeight n i) ∧
  (∀ j ∈ oddIndices n, ∑ i ∈ evenIndices n, γ i j = parityWeight n j)

/-- Finite absolute-distance cost of a coupling of component means. -/
def transportCost (n : ℕ) (a δ : ℝ) (γ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ evenIndices n, ∑ j ∈ oddIndices n, γ i j * |affineMean a δ i - affineMean a δ j|

private theorem distance_eq (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (i j : ℕ) :
    |affineMean a δ i - affineMean a δ j| = δ * |(i : ℝ) - (j : ℝ)| := by
  rw [show affineMean a δ i - affineMean a δ j = δ * ((i : ℝ) - (j : ℝ)) by
    unfold affineMean; ring, abs_mul, abs_of_pos hδ]

private theorem distance_ge {n i j : ℕ} (hi : i ∈ evenIndices n) (hj : j ∈ oddIndices n)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    δ ≤ |affineMean a δ i - affineMean a δ j| := by
  have hne : i ≠ j := by
    intro h
    subst j
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have h : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
      rw [abs_of_nonpos (by linarith only [hc])]
      linarith only [hc]
    · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
      rw [abs_of_nonneg (by linarith only [hc])]
      linarith only [hc]
  rw [distance_eq a hδ]
  exact le_mul_of_one_le_right hδ.le h

/-- Every coupling of the two mixing laws costs at least one mean spacing. -/
theorem transport_lower (n : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {γ : ℕ → ℕ → ℝ} (hγ : IsParityCoupling n γ) : δ ≤ transportCost n a δ γ := by
  have hm := (parity_mixtures_admissible n).2.2.2.2.2.2.1
  calc
    δ = δ * (∑ i ∈ evenIndices n, parityWeight n i) := by rw [hm, mul_one]
    _ = ∑ i ∈ evenIndices n, ∑ j ∈ oddIndices n, γ i j * δ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hγ.2.1 i hi, mul_comm δ, Finset.sum_mul]
    _ ≤ transportCost n a δ γ := by
      unfold transportCost
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (distance_ge hi hj a hδ) (hγ.1 i hi j hj)

/-- Mass assigned to a single adjacent edge j ↔ j+1. -/
def edgeMass (n j : ℕ) : ℝ := ((2 * n).choose j : ℝ) / (2 : ℝ) ^ (2 * n)

/-- The explicit adjacent-edge coupling, directed from even to odd columns. -/
def adjacentCoupling (n i j : ℕ) : ℝ :=
  (if j = i + 1 then edgeMass n i else 0) + (if i = j + 1 then edgeMass n j else 0)

private theorem edgeMass_nonneg (n j : ℕ) : 0 ≤ edgeMass n j := by
  unfold edgeMass
  positivity

private theorem pascal_edge (n i : ℕ) (hi : 0 < i) :
    edgeMass n i + edgeMass n (i - 1) = parityWeight n i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  unfold edgeMass parityWeight
  rw [Nat.succ_sub_one, Nat.choose_succ_succ]
  push_cast
  ring

private theorem row_right_mem {n i : ℕ} (hi : i ∈ evenIndices n) : i + 1 ∈ oddIndices n := by
  have h := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h.1; omega),
    by omega⟩

private theorem row_left_mem {n i : ℕ} (hi : i ∈ evenIndices n) (h0 : 0 < i) :
    i - 1 ∈ oddIndices n := by
  have h := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h.1; omega),
    by omega⟩

private theorem col_left_mem {n j : ℕ} (hj : j ∈ oddIndices n) :
    j - 1 ∈ evenIndices n := by
  have h := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h.1; omega),
    by omega⟩

private theorem col_right_mem {n j : ℕ} (hj : j ∈ oddIndices n) (hmax : j < 2 * n + 1) :
    j + 1 ∈ evenIndices n := by
  have h := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩

private theorem sum_weight_single (S : Finset ℕ) (b : ℕ) (w : ℕ → ℝ) (hb : b ∈ S) :
    (∑ x ∈ S, if x = b then w x else 0) = w b := by
  rw [Finset.sum_eq_single b (fun x _ hx => ite_eq_right hx) (fun hn => (hn hb).elim)]
  simp

private theorem adjacent_row {n i : ℕ} (hi : i ∈ evenIndices n) :
    (∑ j ∈ oddIndices n, adjacentCoupling n i j) = parityWeight n i := by
  simp only [adjacentCoupling, Finset.sum_add_distrib]
  have hr : (∑ j ∈ oddIndices n, if j = i + 1 then edgeMass n i else 0) = edgeMass n i := by
    rw [Finset.sum_eq_single (i + 1) (fun j _ hj => ite_eq_right hj)
      (fun hn => (hn (row_right_mem hi)).elim)]
    simp
  rw [hr]
  by_cases h0 : i = 0
  · subst i
    simp [edgeMass, parityWeight]
  · have hip : 0 < i := Nat.pos_of_ne_zero h0
    have hl : (∑ j ∈ oddIndices n, if i = j + 1 then edgeMass n j else 0) =
        edgeMass n (i - 1) := by
      calc
        _ = ∑ j ∈ oddIndices n, if j = i - 1 then edgeMass n j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [show (i = j + 1) ↔ j = i - 1 by omega]
        _ = _ := sum_weight_single _ _ _ (row_left_mem hi hip)
    rw [hl, pascal_edge n i hip]

private theorem adjacent_col {n j : ℕ} (hj : j ∈ oddIndices n) :
    (∑ i ∈ evenIndices n, adjacentCoupling n i j) = parityWeight n j := by
  have h := Finset.mem_filter.mp hj
  have hjp : 0 < j := by omega
  simp only [adjacentCoupling, Finset.sum_add_distrib]
  have hl : (∑ i ∈ evenIndices n, if j = i + 1 then edgeMass n i else 0) =
      edgeMass n (j - 1) := by
    calc
      _ = ∑ i ∈ evenIndices n, if i = j - 1 then edgeMass n i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [show (j = i + 1) ↔ i = j - 1 by omega]
      _ = _ := sum_weight_single _ _ _ (col_left_mem hj)
  have hr : (∑ i ∈ evenIndices n, if i = j + 1 then edgeMass n j else 0) = edgeMass n j := by
    by_cases hmax : j < 2 * n + 1
    · rw [Finset.sum_eq_single (j + 1) (fun i _ hi => ite_eq_right hi)
        (fun hn => (hn (col_right_mem hj hmax)).elim)]
      simp
    · have hj' : 2 * n < j := by omega
      simp [edgeMass, Nat.choose_eq_zero_of_lt hj']
  rw [hl, hr, add_comm, pascal_edge n j hjp]

/-- Pascal's identity supplies precisely the required row and column marginals. -/
theorem adjacent_is_coupling (n : ℕ) : IsParityCoupling n (adjacentCoupling n) := by
  refine ⟨?_, fun _ hi => adjacent_row hi, fun _ hj => adjacent_col hj⟩
  intro i _ j _
  unfold adjacentCoupling
  exact add_nonneg (by split <;> first | exact edgeMass_nonneg n i | exact le_rfl)
    (by split <;> first | exact edgeMass_nonneg n j | exact le_rfl)

private theorem adjacent_distance (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {i j : ℕ}
    (h : j = i + 1 ∨ i = j + 1) :
    |affineMean a δ i - affineMean a δ j| = δ := by
  rw [distance_eq a hδ]
  rcases h with rfl | rfl
  · rw [Nat.cast_add, Nat.cast_one, show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring]
    simp
  · rw [Nat.cast_add, Nat.cast_one, show (j : ℝ) + 1 - (j : ℝ) = 1 by ring]
    simp

/-- The explicit adjacent coupling attains the transport lower bound exactly. -/
theorem adjacent_cost (n : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    transportCost n a δ (adjacentCoupling n) = δ := by
  have hγ := adjacent_is_coupling n
  have hm := (parity_mixtures_admissible n).2.2.2.2.2.2.1
  unfold transportCost
  calc
    _ = ∑ i ∈ evenIndices n, ∑ j ∈ oddIndices n, adjacentCoupling n i j * δ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h₁ : j = i + 1
      · rw [adjacent_distance a hδ (Or.inl h₁)]
      by_cases h₂ : i = j + 1
      · rw [adjacent_distance a hδ (Or.inr h₂)]
      simp [adjacentCoupling, h₁, h₂]
    _ = ∑ i ∈ evenIndices n, parityWeight n i * δ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul, hγ.2.1 i hi]
    _ = δ := by rw [← Finset.sum_mul, hm, one_mul]

/-- No uniform Lipschitz inverse can bound the transport spacing by the moment gap
when the number of branches exceeds one. This is a lower obstruction, not an upper
stability theorem on arbitrary mixtures. -/
theorem no_uniform_lipschitz (n : ℕ) (hn : 0 < n) (L : ℝ) (hL : 0 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ L * rawGap n δ < δ := by
  let C : ℝ := ((2 * n + 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n)
  have hfac : 0 < ((2 * n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hC : 0 < C := div_pos (pow_pos hfac 2) (by positivity)
  let δ : ℝ := 1 / (1 + L * C)
  have hden : 0 < 1 + L * C := by positivity
  have hδ : 0 < δ := div_pos one_pos hden
  have hδ1 : δ ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hL hC.le]
  have hp : δ ^ (2 * n + 1) ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
  have hscale : L * C * δ < 1 := by
    dsimp [δ]
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one hden).mpr (by linarith)
  refine ⟨δ, hδ, ?_⟩
  have hg : rawGap n δ = C * δ ^ (2 * n + 1) := by unfold rawGap; dsimp [C]; ring
  rw [hg, ← mul_assoc]
  calc
    _ ≤ L * C * δ ^ 2 := mul_le_mul_of_nonneg_left hp (mul_nonneg hL hC.le)
    _ = (L * C * δ) * δ := by ring
    _ < 1 * δ := mul_lt_mul_of_pos_right hscale hδ
    _ = δ := one_mul δ

/-- Two-tank numerical boundary: exact gap 0.009 and transport spacing 0.1. -/
theorem two_tank_noise_control :
    rawGap 1 (1 / 10) = 9 / 1000 ∧
      commonMomentReport 1 1 (1 / 10) (9 / 2000) ∧
      transportCost 1 1 (1 / 10) (adjacentCoupling 1) = 1 / 10 := by
  have h : rawGap 1 (1 / 10) = 9 / 1000 := by norm_num [rawGap, Nat.factorial]
  exact ⟨h, (common_report_iff 1 1 (by norm_num) (by norm_num)).mpr
    (by rw [h]; norm_num), adjacent_cost 1 1 (by norm_num)⟩

end

end FormalChem.ChemicalEngineering.ParallelCSTRNoise
