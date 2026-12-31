module

public import FormalChem.Foundations.BoundedErrorRecovery
public import Mathlib.Algebra.BigOperators.Field

/-!
# Recovering an offset when the settings themselves are uncertain

A reading is `∑ j, a j * t i j + R` to within `ε`, where the slopes `a j` and the offset `R` are
unknown and the true setting `t i j` is only known to within `d j * x i j` of its nominal value
`x i j`. The target is the offset `R`, the value at setting zero.

* **Independent errors, unlimited slope.** No design guarantees any finite error for `R`, however
  many runs are made and even if every reading is exact (`uncertainError_eq_empty`). Inside a known
  range `0 ≤ R ≤ D` no design beats the midpoint guess (`half_range_le_of_mem_uncertainError`).
* **Shared errors.** One unknown relative error per coordinate, the same in every run, costs
  nothing (`sharedScaleError_eq`). One unknown additive error per coordinate, the same in every
  run, is as harmful as independent errors (`sharedOffsetError_eq_empty`).
* **Independent errors, capped slopes.** If `0 < a j ≤ A j` and settings are chosen in
  `p j ≤ x i j ≤ r j * p j`, the least worst-case error over all finite designs and all estimators
  is the minimum over `μ ≥ 0` of the convex function `cappedError`, reached at `μ = 0` or at one of
  the numbers `1 / (ρ j - 1)` with `ρ j = r j * (1 + d) / (1 - d)`
  (`exists_isLeast_cappedDesignError`). One or two runs attain it.

## Provenance
That errors in the settings can rule out every finite guarantee is classical in statistics: Gleser
and Hwang (1987) prove that errors-in-variables models have no confidence set of finite expected
diameter. `uncertainError_eq_empty` is a deterministic, finite-design relative of that fact. The
lower bounds use the two-point argument of optimal recovery (Smolyak; Micchelli and Rivlin), and
the choice of `μ` is a one-multiplier duality argument. The proofs here are self-contained.

## Physical Scope
- Quantities are dimensionless real coordinates; clients supply units.
- Errors are deterministic bounds; no distribution is assumed.
- Within the bounds, errors may differ from run to run and between coordinates unless a statement
  says that they are shared.
-/

@[expose] public section

namespace FormalChem.Foundations.UncertainSettingRecovery

open Finset

noncomputable section

variable {ι κ : Type*} [Fintype κ]

/-- The errors `B` that some estimator guarantees for the offset `θ.2`, for every pair `θ` of
slopes and offset in `K`, every true setting within the relative errors `d` of the nominal
settings `x`, and every record within `ε` of the exact readings at the true settings. -/
def uncertainError (x : ι → κ → ℝ) (K : Set ((κ → ℝ) × ℝ)) (d : κ → ℝ) (ε : ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ θ ∈ K, ∀ t : ι → κ → ℝ, (∀ i j, |t i j - x i j| ≤ d j * x i j) →
    ∀ z : ι → ℝ, (∀ i, |z i - (∑ j, θ.1 j * t i j + θ.2)| ≤ ε) → |est z - θ.2| ≤ B}

variable {x : ι → κ → ℝ} {K : Set ((κ → ℝ) × ℝ)} {d : κ → ℝ} {ε : ℝ}

/-- Two parameters that can produce the same record have offsets at most `2 * B` apart. -/
theorem sub_le_of_shared_record {B : ℝ} (hB : B ∈ uncertainError x K d ε) {θ θ' : (κ → ℝ) × ℝ}
    (hθ : θ ∈ K) (hθ' : θ' ∈ K) {t t' : ι → κ → ℝ} (ht : ∀ i j, |t i j - x i j| ≤ d j * x i j)
    (ht' : ∀ i j, |t' i j - x i j| ≤ d j * x i j) {z : ι → ℝ}
    (hz : ∀ i, |z i - (∑ j, θ.1 j * t i j + θ.2)| ≤ ε)
    (hz' : ∀ i, |z i - (∑ j, θ'.1 j * t' i j + θ'.2)| ≤ ε) : θ.2 - θ'.2 ≤ 2 * B := by
  obtain ⟨est, hest⟩ := hB
  linarith [(abs_le.1 (hest θ hθ t ht z hz)).1, (abs_le.1 (hest θ' hθ' t' ht' z hz')).2]

section Unlimited

variable [DecidableEq κ]

/-- **No design helps without a cap.** Suppose coordinate `j₀` has a positive relative error and
its slope can be any positive number, all other slopes being known. If the offset may be anywhere
in `[0, D]`, every design whose settings in that coordinate stay above some `c > 0` leaves an error
of at least `D / 2`, which the guess `D / 2` achieves with no readings. The number of runs may be
infinite and the readings may be exact. -/
theorem half_range_le_of_mem_uncertainError {j₀ : κ} {b : κ → ℝ} {c D : ℝ} (hc : 0 < c)
    (hD : 0 < D) (hx : ∀ i j, 0 ≤ x i j) (hcx : ∀ i, c ≤ x i j₀) (hd : ∀ j, 0 ≤ d j)
    (hd₀ : 0 < d j₀) (hε : 0 ≤ ε)
    (hK : ∀ a R, 0 < a → 0 ≤ R → R ≤ D → (Function.update b j₀ a, R) ∈ K) {B : ℝ}
    (hB : B ∈ uncertainError x K d ε) : D / 2 ≤ B := by
  set a := D / (2 * (d j₀ * c)) with ha
  have ha0 : 0 < a := by positivity
  have hshift : D / (2 * a) = d j₀ * c := by rw [ha]; field_simp
  -- true settings that differ from the nominal ones by `σ * d * c` in coordinate `j₀` only
  let t : ℝ → ι → κ → ℝ := fun σ i => Function.update (x i) j₀ (x i j₀ + σ * (d j₀ * c))
  have ht : ∀ σ, |σ| = 1 → ∀ i j, |t σ i j - x i j| ≤ d j * x i j := by
    intro σ hσ i j
    by_cases hj : j = j₀
    · subst hj
      simp only [t, Function.update_self, add_sub_cancel_left, abs_mul, hσ, one_mul,
        abs_of_pos hd₀, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hcx i) hd₀.le
    · simpa [t, hj] using mul_nonneg (hd j) (hx i j)
  have hsum : ∀ σ i, ∑ j, Function.update b j₀ a j * t σ i j =
      a * (x i j₀ + σ * (d j₀ * c)) + ∑ j ∈ univ.erase j₀, b j * x i j := by
    intro σ i
    rw [← add_sum_erase _ _ (mem_univ j₀)]
    simp only [t, Function.update_self]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
  have haD : a * (d j₀ * c) = D / 2 := by rw [← hshift]; field_simp
  have key := sub_le_of_shared_record hB (hK a D ha0 hD.le le_rfl) (hK a 0 ha0 le_rfl hD.le)
    (ht (-1) (by simp)) (ht 1 (by simp))
    (z := fun i => a * x i j₀ + ∑ j ∈ univ.erase j₀, b j * x i j + D / 2)
    (fun i => by
      rw [hsum, show ∀ u v : ℝ, a * u + v + D / 2 - (a * (u + -1 * (d j₀ * c)) + v + D) =
        a * (d j₀ * c) - D / 2 from fun u v => by ring, haD]
      simpa using hε)
    (fun i => by
      rw [hsum, show ∀ u v : ℝ, a * u + v + D / 2 - (a * (u + 1 * (d j₀ * c)) + v + 0) =
        D / 2 - a * (d j₀ * c) from fun u v => by ring, haD]
      simpa using hε)
  simp only at key
  linarith

/-- **No finite guarantee.** For finitely many runs at positive settings, independent relative
errors in one coordinate with an unlimited slope rule out every finite worst-case error, even with
exact readings and all other slopes known. -/
theorem uncertainError_eq_empty [Finite ι] {j₀ : κ} {b : κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (hx₀ : ∀ i, 0 < x i j₀) (hd : ∀ j, 0 ≤ d j) (hd₀ : 0 < d j₀) (hε : 0 ≤ ε)
    (hK : ∀ a R, 0 < a → 0 ≤ R → (Function.update b j₀ a, R) ∈ K) :
    uncertainError x K d ε = ∅ := by
  obtain ⟨c, hc, hcx⟩ : ∃ c, 0 < c ∧ ∀ i, c ≤ x i j₀ := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => x i j₀
      exact ⟨x i j₀, hx₀ i, hi⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun B hB => ?_
  have := half_range_le_of_mem_uncertainError (D := 2 * (|B| + 1)) hc (by positivity) hx hcx hd hd₀
    hε (fun a R ha hR _ => hK a R ha hR) hB
  linarith [le_abs_self B]

end Unlimited

section Shared

/-- Guaranteed errors when every run has the same unknown relative error in each coordinate. -/
def sharedScaleError (x : ι → κ → ℝ) (K : Set ((κ → ℝ) × ℝ)) (d : κ → ℝ) (ε : ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ θ ∈ K, ∀ u : κ → ℝ, (∀ j, |u j| ≤ d j) →
    ∀ z : ι → ℝ, (∀ i, |z i - (∑ j, θ.1 j * ((1 + u j) * x i j) + θ.2)| ≤ ε) → |est z - θ.2| ≤ B}

/-- Guaranteed errors when every run has the same unknown additive error in each coordinate. -/
def sharedOffsetError (x : ι → κ → ℝ) (K : Set ((κ → ℝ) × ℝ)) (δ : κ → ℝ) (ε : ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ θ ∈ K, ∀ c : κ → ℝ, (∀ j, |c j| ≤ δ j) →
    ∀ z : ι → ℝ, (∀ i, |z i - (∑ j, θ.1 j * (x i j + c j) + θ.2)| ≤ ε) → |est z - θ.2| ≤ B}

/-- **A shared scale error is free.** If the slopes may be rescaled inside `K`, one unknown
relative error per coordinate leaves the guaranteed errors for the offset exactly as they are with
exact settings, because it only rescales the slopes. -/
theorem sharedScaleError_eq (hd : ∀ j, 0 ≤ d j) (hd₁ : ∀ j, d j < 1)
    (hK : ∀ θ ∈ K, ∀ s : κ → ℝ, (∀ j, 0 < s j) → (fun j => θ.1 j * s j, θ.2) ∈ K) :
    sharedScaleError x K d ε = uncertainError x K 0 ε := by
  ext B
  refine exists_congr fun est => ⟨fun h θ hθ t ht z hz => ?_, fun h θ hθ u hu z hz => ?_⟩
  · have htx : t = x := by
      ext i j
      simpa [sub_eq_zero] using ht i j
    exact h θ hθ 0 (by simpa using hd) z (by simpa [htx] using hz)
  · have := h _ (hK θ hθ (fun j => 1 + u j) fun j => by
      linarith [(abs_le.1 (hu j)).1, hd₁ j]) x (by simp) z (by simpa [mul_assoc] using hz)
    simpa using this

/-- **A shared zero error is fatal.** One unknown additive error in a coordinate with an unlimited
slope, the same in every run, rules out every finite worst-case error for any family of runs. -/
theorem sharedOffsetError_eq_empty [DecidableEq κ] {j₀ : κ} {b δ : κ → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hδ₀ : 0 < δ j₀) (hε : 0 ≤ ε) (hK : ∀ a R, 0 < a → 0 ≤ R → (Function.update b j₀ a, R) ∈ K) :
    sharedOffsetError x K δ ε = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun B ⟨est, hest⟩ => ?_
  set D := |B| + 1
  have hD0 : 0 < D := by positivity
  set a := D / δ j₀ with ha
  have ha0 : 0 < a := by positivity
  have haδ : a * δ j₀ = D := by rw [ha]; field_simp
  let c : ℝ → κ → ℝ := fun σ => Function.update 0 j₀ (σ * δ j₀)
  have hc : ∀ σ, |σ| = 1 → ∀ j, |c σ j| ≤ δ j := by
    intro σ hσ j
    by_cases hj : j = j₀
    · subst hj
      simp [c, abs_mul, hσ, abs_of_pos hδ₀]
    · simpa [c, hj] using hδ j
  have hsum : ∀ σ i, ∑ j, Function.update b j₀ a j * (x i j + c σ j) =
      ∑ j, Function.update b j₀ a j * x i j + σ * D := by
    intro σ i
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    rw [sum_eq_single j₀ (fun j _ hj => by simp [c, hj]) (by simp)]
    simp only [c, Function.update_self]
    rw [← haδ]
    ring
  let z : ι → ℝ := fun i => ∑ j, Function.update b j₀ a j * x i j + D
  have h₁ := hest _ (hK a (2 * D) ha0 (by positivity)) (c (-1)) (hc _ (by simp)) z fun i => by
    rw [hsum]
    simpa [z, show ∀ u : ℝ, u + D - (u + -D + 2 * D) = 0 from fun u => by ring] using hε
  have h₂ := hest _ (hK a 0 ha0 le_rfl) (c 1) (hc _ (by simp)) z fun i => by
    rw [hsum]
    simpa [z] using hε
  simp only at h₁ h₂
  linarith [(abs_le.1 h₁).1, (abs_le.1 h₂).2, le_abs_self B]

end Shared

section Capped

/-- Slopes in `(0, A j]` and a nonnegative offset. -/
def cappedSet (A : κ → ℝ) : Set ((κ → ℝ) × ℝ) :=
  {θ | (∀ j, 0 < θ.1 j ∧ θ.1 j ≤ A j) ∧ 0 ≤ θ.2}

/-- **Weighted readings with capped slopes.** Weights that sum to one, corrected by a constant,
guarantee `ε * ∑ |w i|` plus, for each coordinate, half the length of the range of the slope term.
Here `S = ∑ w i * x i j` is the setting left after weighting and `T = ∑ |w i| * x i j`. -/
theorem mem_uncertainError_of_weights [Fintype ι] {A : κ → ℝ} {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    ε * ∑ i, |w i| + ∑ j, A j * ((max 0 (∑ i, w i * x i j + d j * ∑ i, |w i| * x i j) +
      max 0 (d j * ∑ i, |w i| * x i j - ∑ i, w i * x i j)) / 2) ∈
      uncertainError x (cappedSet A) d ε := by
  set S : κ → ℝ := fun j => ∑ i, w i * x i j
  set T : κ → ℝ := fun j => ∑ i, |w i| * x i j
  refine ⟨fun z => ∑ i, w i * z i -
    ∑ j, A j * ((max 0 (S j + d j * T j) - max 0 (d j * T j - S j)) / 2), ?_⟩
  rintro ⟨a, R⟩ ⟨ha, -⟩ t ht z hz
  simp only at ha hz ⊢
  let y : κ → ℝ := fun j => ∑ i, w i * t i j
  have hy : ∀ j, |y j - S j| ≤ d j * T j := fun j => by
    simp only [y, S, T]
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    calc |w i| * |t i j - x i j| ≤ |w i| * (d j * x i j) :=
          mul_le_mul_of_nonneg_left (ht i j) (abs_nonneg _)
      _ = d j * (|w i| * x i j) := by ring
  have hsplit : ∑ i, w i * z i - R =
      ∑ i, w i * (z i - (∑ j, a j * t i j + R)) + ∑ j, a j * y j := by
    have h₁ : ∑ j, a j * y j = ∑ i, w i * ∑ j, a j * t i j := by
      simp only [y, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h₁, ← sum_add_distrib]
    calc ∑ i, w i * z i - R = ∑ i, w i * z i - (∑ i, w i) * R := by rw [hw, one_mul]
      _ = ∑ i, (w i * z i - w i * R) := by rw [sum_mul, ← sum_sub_distrib]
      _ = _ := sum_congr rfl fun i _ => by ring
  have hread : |∑ i, w i * (z i - (∑ j, a j * t i j + R))| ≤ ε * ∑ i, |w i| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
  have hslope : |∑ j, (a j * y j - A j * ((max 0 (S j + d j * T j) -
      max 0 (d j * T j - S j)) / 2))| ≤ ∑ j, A j * ((max 0 (S j + d j * T j) +
      max 0 (d j * T j - S j)) / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    obtain ⟨h0, hA⟩ := ha j
    obtain ⟨hl, hu⟩ := abs_le.1 (hy j)
    have hup : a j * y j ≤ A j * max 0 (S j + d j * T j) :=
      (mul_le_mul_of_nonneg_left ((by linarith : y j ≤ S j + d j * T j).trans (le_max_right 0 _))
        h0.le).trans (mul_le_mul_of_nonneg_right hA (le_max_left _ _))
    have hlo : -(a j * y j) ≤ A j * max 0 (d j * T j - S j) := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left ((by linarith : -y j ≤ d j * T j - S j).trans
        (le_max_right 0 _)) h0.le).trans (mul_le_mul_of_nonneg_right hA (le_max_left _ _))
    rw [abs_le]
    constructor <;> linarith
  rw [sum_sub_distrib] at hslope
  rw [abs_le] at hread hslope ⊢
  constructor <;> linarith [hread.1, hread.2, hslope.1, hslope.2]

/-- A number between the extreme readings of a term `(1 + s) * V` with `|s| ≤ δ`, widened by the
reading error `ε`, is within `ε` of one of these readings. -/
theorem exists_scale {δ V z : ℝ} (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hε : 0 ≤ ε)
    (h₁ : (1 - δ) * V - ε ≤ z) (h₂ : z ≤ (1 + δ) * V + ε) :
    ∃ s, |s| ≤ δ ∧ |z - (1 + s) * V| ≤ ε := by
  rcases le_total z ((1 - δ) * V) with h | h
  · exact ⟨-δ, by rw [abs_neg, abs_of_nonneg hδ], by rw [abs_le]; constructor <;> linarith⟩
  rcases le_total ((1 + δ) * V) z with h' | h'
  · exact ⟨δ, (abs_of_nonneg hδ).le, by rw [abs_le]; constructor <;> linarith⟩
  rcases hV.eq_or_lt with rfl | hV
  · exact ⟨0, by simpa using hδ, by rw [abs_le]; constructor <;> linarith⟩
  · refine ⟨z / V - 1, abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ hV).2 h
      linarith
    · have := (div_le_iff₀ hV).2 h'
      linarith
    · rw [show z - (1 + (z / V - 1)) * V = 0 by field_simp; ring, abs_zero]
      exact hε

/-- **Lower bound for every design.** Compare slopes `α` with the caps `A`. If `slack` below is
nonnegative, the two offsets `0` and `2 * ε + ∑ ((1 + d) * A j - (1 - d) * α j) * p j` can share a
record at every design in the box. -/
theorem le_of_mem_of_slack {A α p r : κ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hε : 0 ≤ ε)
    (hp : ∀ j, 0 < p j) (hα : ∀ j, 0 < α j) (hαA : ∀ j, (1 + δ) * α j ≤ (1 - δ) * A j)
    (hslack : ∑ j, ((1 - δ) * A j - (1 + δ) * α j) * (r j * p j) ≤
      4 * ε + ∑ j, ((1 + δ) * A j - (1 - δ) * α j) * p j)
    (hx : ∀ i j, p j ≤ x i j ∧ x i j ≤ r j * p j) {B : ℝ}
    (hB : B ∈ uncertainError x (cappedSet A) (fun _ => δ) ε) :
    (2 * ε + ∑ j, ((1 + δ) * A j - (1 - δ) * α j) * p j) / 2 ≤ B := by
  set D := 2 * ε + ∑ j, ((1 + δ) * A j - (1 - δ) * α j) * p j
  have hAα : ∀ j, α j ≤ A j := fun j => by
    have := hα j
    by_contra! h
    nlinarith [hαA j]
  have hA : ∀ j, 0 < A j := fun j => (hα j).trans_le (hAα j)
  have hP : ∀ j, 0 ≤ (1 + δ) * A j - (1 - δ) * α j := fun j => by
    nlinarith [hAα j, hα j, hA j]
  have hD : 0 ≤ D := add_nonneg (by positivity)
    (sum_nonneg fun j _ => mul_nonneg (hP j) (hp j).le)
  -- the two states meet if the record is chosen at a common point of the two intervals
  have hlow : ∀ i, D ≤ 2 * ε + (∑ j, A j * ((1 + δ) * x i j) - ∑ j, α j * ((1 - δ) * x i j)) :=
    fun i => by
      rw [← sum_sub_distrib]
      refine add_le_add_right (sum_le_sum fun j _ => ?_) _
      calc _ ≤ ((1 + δ) * A j - (1 - δ) * α j) * x i j :=
            mul_le_mul_of_nonneg_left (hx i j).1 (hP j)
        _ = _ := by ring
  have hhigh : ∀ i, ∑ j, A j * ((1 - δ) * x i j) - ∑ j, α j * ((1 + δ) * x i j) ≤ 2 * ε + D :=
    fun i => by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ j, ((1 - δ) * A j - (1 + δ) * α j) * (r j * p j) :=
            sum_le_sum fun j _ => by
              calc _ = ((1 - δ) * A j - (1 + δ) * α j) * x i j := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (hx i j).2 (by linarith [hαA j])
        _ ≤ _ := by linarith
  have e₁ : ∀ (β : κ → ℝ) (s : ℝ) i, ∑ j, β j * ((1 + s) * x i j) = (1 + s) * ∑ j, β j * x i j :=
    fun β s i => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e₂ : ∀ (β : κ → ℝ) i, ∑ j, β j * ((1 - δ) * x i j) = (1 - δ) * ∑ j, β j * x i j :=
    fun β i => by simpa [sub_eq_add_neg] using e₁ β (-δ) i
  have hx0 : ∀ i j, 0 < x i j := fun i j => (hp j).trans_le (hx i j).1
  have hU : ∀ i, 0 ≤ ∑ j, A j * x i j := fun i =>
    sum_nonneg fun j _ => (mul_pos (hA j) (hx0 i j)).le
  have hV : ∀ i, 0 ≤ ∑ j, α j * x i j := fun i =>
    sum_nonneg fun j _ => (mul_pos (hα j) (hx0 i j)).le
  let z : ι → ℝ := fun i =>
    max ((1 - δ) * ∑ j, A j * x i j - ε) ((1 - δ) * ∑ j, α j * x i j + D - ε)
  have hz₁ : ∀ i, ∃ s, |s| ≤ δ ∧ |z i - D - (1 + s) * ∑ j, α j * x i j| ≤ ε := fun i => by
    refine exists_scale hδ (hV i) hε ?_ ?_
    · linarith [le_max_right ((1 - δ) * ∑ j, A j * x i j - ε)
        ((1 - δ) * ∑ j, α j * x i j + D - ε)]
    · have h := hhigh i
      rw [e₁, e₂] at h
      have h' : z i ≤ (1 + δ) * ∑ j, α j * x i j + D + ε :=
        max_le (by linarith) (by nlinarith [hV i])
      linarith
  have hz₂ : ∀ i, ∃ s, |s| ≤ δ ∧ |z i - (1 + s) * ∑ j, A j * x i j| ≤ ε := fun i => by
    refine exists_scale hδ (hU i) hε (le_max_left _ _) ?_
    have h := hlow i
    rw [e₁, e₂] at h
    exact max_le (by nlinarith [hU i]) (by linarith)
  choose s hs hs' using hz₁
  choose u hu hu' using hz₂
  have hscale : ∀ v : ι → ℝ, (∀ i, |v i| ≤ δ) → ∀ i j, |(1 + v i) * x i j - x i j| ≤ δ * x i j :=
    fun v hv i j => by
      rw [show (1 + v i) * x i j - x i j = v i * x i j by ring, abs_mul, abs_of_pos (hx0 i j)]
      exact mul_le_mul_of_nonneg_right (hv i) (hx0 i j).le
  have key := sub_le_of_shared_record hB (θ := (α, D)) (θ' := (A, 0))
    ⟨fun j => ⟨hα j, hAα j⟩, hD⟩ ⟨fun j => ⟨hA j, le_rfl⟩, le_rfl⟩ (hscale s hs) (hscale u hu)
    (z := z) (fun i => by rw [e₁]; convert hs' i using 2; ring)
    (fun i => by rw [e₁]; simpa using hu' i)
  simp only at key
  linarith

/-- The error that weights `μ + 1` and `-μ` on two runs guarantee, for relative setting error `δ`,
reading error `ε`, slope caps `A` and settings in `[p j, r j * p j]`. It is convex in `μ`. -/
def cappedError (A p r : κ → ℝ) (δ ε μ : ℝ) : ℝ :=
  ε * (2 * μ + 1) + ∑ j, A j * p j *
    max (2 * δ * (μ + 1) / (1 + δ)) (((1 + δ) * (μ + 1) - (1 - δ) * r j * μ) / 2)

/-- The multiplier at which the largest and smallest true settings of a coordinate with range `k`
are weighted to cancel: `1 / (ρ - 1)` with `ρ = k * (1 + δ) / (1 - δ)`. -/
def rangeMultiplier (δ k : ℝ) : ℝ := 1 / (k * (1 + δ) / (1 - δ) - 1)

/-- Room left in the lower-bound argument when coordinate `j` compares the cap `A j` with the slope
`l j * ((1 - δ) / (1 + δ)) * A j`. -/
def designSlack (A p r : κ → ℝ) (δ ε : ℝ) (l : κ → ℝ) : ℝ :=
  4 * ε + ∑ j, A j * p j *
    ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ)) - r j * (1 - δ) * (1 - l j))

variable {A p r : κ → ℝ} {δ : ℝ}

theorem rangeMultiplier_pos {k : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hk : 1 < k) :
    0 < rangeMultiplier δ k := by
  have h₁ : 0 < 1 - δ := sub_pos.2 hδ₁
  refine one_div_pos.2 (sub_pos.2 ((one_lt_div h₁).2 ?_))
  nlinarith

/-- The defining relation of `rangeMultiplier` without divisions. -/
theorem rangeMultiplier_mul {k : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hk : 1 < k) :
    rangeMultiplier δ k * (k * (1 + δ)) = (rangeMultiplier δ k + 1) * (1 - δ) := by
  have h₂ : k * (1 + δ) - (1 - δ) ≠ 0 := by nlinarith
  rw [rangeMultiplier]
  field_simp
  ring

/-- One run at the smallest settings guarantees `cappedError` at `μ = 0`. -/
theorem mem_oneRun (hp : ∀ j, 0 < p j) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) :
    cappedError A p r δ ε 0 ∈
      uncertainError (fun _ : Fin 1 => p) (cappedSet A) (fun _ => δ) ε := by
  convert mem_uncertainError_of_weights (x := fun _ : Fin 1 => p) (A := A) (d := fun _ => δ)
    (ε := ε) (w := fun _ => 1) (by simp) using 1
  simp only [cappedError, univ_unique, sum_const, card_singleton, one_smul, abs_one, one_mul,
    mul_zero, zero_add, mul_one, sub_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hpj := hp j
  have h₁ : 2 * δ / (1 + δ) ≤ (1 + δ) / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [sq_nonneg (1 - δ)]
  rw [max_eq_right h₁, max_eq_right (by positivity), max_eq_left (by nlinarith)]
  ring

/-- Two runs, at the smallest settings and at `min (r j) k` times these, guarantee `cappedError`
at the multiplier of the range `k`. -/
theorem mem_twoRun (hp : ∀ j, 0 < p j) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) {k : ℝ} (hk : 1 < k) :
    cappedError A p r δ ε (rangeMultiplier δ k) ∈
      uncertainError ![p, fun j => min (r j) k * p j] (cappedSet A) (fun _ => δ) ε := by
  have hμ := rangeMultiplier_pos hδ hδ₁ hk
  have hμk := rangeMultiplier_mul hδ hδ₁ hk
  set μ := rangeMultiplier δ k
  convert mem_uncertainError_of_weights (x := ![p, fun j => min (r j) k * p j]) (A := A)
    (d := fun _ => δ) (ε := ε) (w := ![μ + 1, -μ]) (by simp) using 1
  simp only [cappedError, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, abs_neg, abs_of_pos hμ, abs_of_pos (by linarith : 0 < μ + 1)]
  congr 1
  · ring
  refine sum_congr rfl fun j _ => ?_
  have hpj := hp j
  have h₁ : (μ + 1) * ((1 - δ) ^ 2 / (1 + δ)) = μ * k * (1 - δ) := by
    field_simp
    linear_combination -hμk
  have h₂ : 2 * δ * (μ + 1) / (1 + δ) =
      ((μ + 1) * (1 + δ) - (μ + 1) * ((1 - δ) ^ 2 / (1 + δ))) / 2 := by
    field_simp
    ring
  have h₃ : (μ + 1) * (1 - δ) = μ * k * (1 + δ) := by linarith
  rw [h₂, h₁, mul_assoc]
  congr 1
  rcases le_total k (r j) with h | h
  · have hm : 0 ≤ μ * (1 - δ) := by nlinarith
    rw [min_eq_right h, max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h hm]),
      show δ * ((μ + 1) * p j + μ * (k * p j)) - ((μ + 1) * p j + -μ * (k * p j)) = 0 by
        linear_combination (-p j) * h₃,
      show (μ + 1) * p j + -μ * (k * p j) + δ * ((μ + 1) * p j + μ * (k * p j)) =
        p j * ((μ + 1) * (1 + δ) - μ * k * (1 - δ)) by ring, max_self, max_eq_right]
    · ring
    · refine mul_nonneg hpj.le ?_
      nlinarith [mul_pos hμ (zero_lt_one.trans hk)]
  · have hm : 0 ≤ μ * (1 - δ) := by nlinarith
    have hm' : 0 ≤ μ * (1 + δ) := by nlinarith
    rw [min_eq_left h, max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h hm]),
      show (μ + 1) * p j + -μ * (r j * p j) + δ * ((μ + 1) * p j + μ * (r j * p j)) =
        p j * ((μ + 1) * (1 + δ) - μ * r j * (1 - δ)) by ring,
      show δ * ((μ + 1) * p j + μ * (r j * p j)) - ((μ + 1) * p j + -μ * (r j * p j)) =
        -(p j * ((μ + 1) * (1 - δ) - μ * r j * (1 + δ))) by ring, max_eq_right, max_eq_left]
    · ring
    · refine neg_nonpos.2 (mul_nonneg hpj.le ?_)
      nlinarith [mul_le_mul_of_nonneg_left h hm']
    · refine mul_nonneg hpj.le ?_
      nlinarith [mul_le_mul_of_nonneg_left h hm, mul_pos hμ (zero_lt_one.trans hk)]

/-- `cappedError` as a value of the lower-bound argument plus `μ / 2` times its slack. -/
theorem value_add_slack (hδ : 0 ≤ δ) (l : κ → ℝ) (μ : ℝ) :
    (2 * ε + ∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ)))) / 2 +
        μ / 2 * designSlack A p r δ ε l =
      ε * (2 * μ + 1) + ∑ j, A j * p j * (l j * (2 * δ * (μ + 1) / (1 + δ)) +
        (1 - l j) * (((1 + δ) * (μ + 1) - (1 - δ) * r j * μ) / 2)) := by
  rw [designSlack, add_div, mul_add, sum_div, mul_sum, add_add_add_comm, ← sum_add_distrib]
  congr 1
  · ring
  · refine sum_congr rfl fun j _ => ?_
    field_simp
    ring

/-- Lower bound for every design in the box from one choice of `l` with nonnegative slack. -/
theorem value_le_of_mem (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hε : 0 ≤ ε) {l : κ → ℝ} (hl : ∀ j, 0 ≤ l j ∧ l j ≤ 1) (hs : 0 ≤ designSlack A p r δ ε l)
    (hx : ∀ i j, p j ≤ x i j ∧ x i j ≤ r j * p j) {B : ℝ}
    (hB : B ∈ uncertainError x (cappedSet A) (fun _ => δ) ε) :
    (2 * ε + ∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ)))) / 2 ≤ B := by
  have h₀ : (0 : ℝ) < 1 + δ := by linarith
  have h₁ : 0 < 1 - δ := sub_pos.2 hδ₁
  -- positive slopes first: every coordinate strictly positive
  have hposi : ∀ l : κ → ℝ, (∀ j, 0 < l j ∧ l j ≤ 1) → 0 ≤ designSlack A p r δ ε l →
      (2 * ε + ∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ)))) / 2 ≤ B := by
    intro l hl hs
    have e₁ : ∑ j, ((1 + δ) * A j - (1 - δ) * (l j * ((1 - δ) / (1 + δ)) * A j)) * p j =
        ∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ))) :=
      sum_congr rfl fun j _ => by ring
    have e₂ : ∑ j, ((1 - δ) * A j - (1 + δ) * (l j * ((1 - δ) / (1 + δ)) * A j)) * (r j * p j) =
        ∑ j, A j * p j * (r j * (1 - δ) * (1 - l j)) :=
      sum_congr rfl fun j _ => by field_simp
    rw [← e₁]
    refine le_of_mem_of_slack hδ hδ₁ hε hp (α := fun j => l j * ((1 - δ) / (1 + δ)) * A j)
      (fun j => mul_pos (mul_pos (hl j).1 (div_pos h₁ h₀)) (hA j)) (fun j => ?_) ?_ hx hB
    · rw [show (1 + δ) * (l j * ((1 - δ) / (1 + δ)) * A j) = l j * ((1 - δ) * A j) by field_simp]
      exact mul_le_of_le_one_left (mul_pos h₁ (hA j)).le (hl j).2
    · rw [e₁, e₂]
      have : designSlack A p r δ ε l =
          4 * ε + (∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ))) -
            ∑ j, A j * p j * (r j * (1 - δ) * (1 - l j))) := by
        rw [designSlack, ← sum_sub_distrib]
        congr 1
        exact sum_congr rfl fun j _ => by ring
      linarith
  -- then move `l` slightly towards one
  have hone : 0 ≤ designSlack A p r δ ε 1 := by
    refine add_nonneg (by positivity) (sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (hA j) (hp j)).le ?_)
    simp only [Pi.one_apply, one_mul, sub_self, mul_zero, sub_zero]
    rw [sub_nonneg, div_le_iff₀ h₀]
    nlinarith
  set v : (κ → ℝ) → ℝ :=
    fun l => (2 * ε + ∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ)))) / 2 with hv
  have hmix : ∀ η : ℝ, 0 < η → η ≤ 1 → v l + η * (v 1 - v l) ≤ B := by
    intro η h0 h1
    have := hposi (fun j => l j + η * (1 - l j))
      (fun j => ⟨by nlinarith [(hl j).1, (hl j).2], by nlinarith [(hl j).1, (hl j).2]⟩) (by
        have : designSlack A p r δ ε (fun j => l j + η * (1 - l j)) =
            (1 - η) * designSlack A p r δ ε l + η * designSlack A p r δ ε 1 := by
          simp only [designSlack, mul_add, mul_sum, Pi.one_apply]
          rw [add_add_add_comm, ← sum_add_distrib]
          congr 1
          · ring
          · exact sum_congr rfl fun j _ => by ring
        rw [this]
        exact add_nonneg (mul_nonneg (by linarith) hs) (mul_nonneg h0.le hone))
    refine le_trans (le_of_eq ?_) this
    have : ∀ w : κ → ℝ, v w = ε + ∑ j, A j * p j * ((1 + δ) - w j * ((1 - δ) ^ 2 / (1 + δ))) / 2 :=
      fun w => by rw [hv, ← sum_div]; ring
    rw [show (2 * ε + ∑ j, A j * p j * ((1 + δ) - (l j + η * (1 - l j)) *
      ((1 - δ) ^ 2 / (1 + δ)))) / 2 = v fun j => l j + η * (1 - l j) from rfl]
    simp only [this, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum, Pi.one_apply]
    rw [add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  by_contra! hlt
  have hg : 0 < v l - B := sub_pos.2 hlt
  have hden : 0 < v l - B + |v 1 - v l| + 1 := by positivity
  have := hmix ((v l - B) / (v l - B + |v 1 - v l| + 1)) (div_pos hg hden)
    ((div_le_one hden).2 (by linarith [abs_nonneg (v 1 - v l)]))
  have h₂ : -|v 1 - v l| ≤ v 1 - v l := neg_abs_le _
  have h₃ : (v l - B) / (v l - B + |v 1 - v l| + 1) * |v 1 - v l| < v l - B := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [abs_nonneg (v 1 - v l)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (div_pos hg hden).le]

/-- Errors guaranteed by some finite design with settings `p j ≤ x i j ≤ r j * p j`, when slopes
are capped by `A`, settings have independent relative errors up to `δ`, and readings have errors
up to `ε`. -/
def cappedDesignError (A p r : κ → ℝ) (δ ε : ℝ) : Set ℝ :=
  {B | ∃ (n : ℕ) (x : Fin n → κ → ℝ), (∀ i j, p j ≤ x i j ∧ x i j ≤ r j * p j) ∧
    B ∈ uncertainError x (cappedSet A) (fun _ => δ) ε}

/-- A choice of `l` that certifies the multiplier `μ` makes `cappedError` at `μ` both a lower bound
for every design and the minimum of `cappedError`. -/
theorem lowerBound_of_certificate (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j) (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hε : 0 ≤ ε) {l : κ → ℝ} (hl : ∀ j, 0 ≤ l j ∧ l j ≤ 1)
    (hs : 0 ≤ designSlack A p r δ ε l) {μ : ℝ} (hμs : μ * designSlack A p r δ ε l = 0)
    (hμ : ∀ j, max (2 * δ * (μ + 1) / (1 + δ)) (((1 + δ) * (μ + 1) - (1 - δ) * r j * μ) / 2) =
      l j * (2 * δ * (μ + 1) / (1 + δ)) +
        (1 - l j) * (((1 + δ) * (μ + 1) - (1 - δ) * r j * μ) / 2)) :
    cappedError A p r δ ε μ ∈ lowerBounds (cappedDesignError A p r δ ε) ∧
      ∀ μ', 0 ≤ μ' → cappedError A p r δ ε μ ≤ cappedError A p r δ ε μ' := by
  have hval : cappedError A p r δ ε μ =
      (2 * ε + ∑ j, A j * p j * ((1 + δ) - l j * ((1 - δ) ^ 2 / (1 + δ)))) / 2 := by
    have := value_add_slack (A := A) (p := p) (r := r) (ε := ε) hδ l μ
    rw [show μ / 2 * designSlack A p r δ ε l = 0 by linear_combination hμs / 2, add_zero] at this
    rw [this, cappedError]
    simp_rw [hμ]
  refine ⟨?_, fun μ' hμ' => ?_⟩
  · rintro B ⟨n, x, hx, hB⟩
    rw [hval]
    exact value_le_of_mem hA hp hδ hδ₁ hε hl hs hx hB
  · rw [hval]
    refine (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ μ' / 2) hs)).trans ?_
    rw [value_add_slack hδ, cappedError]
    refine add_le_add_right (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_pos (hA j) (hp j)).le) _
    obtain ⟨h0, h1⟩ := hl j
    have e₁ := mul_le_mul_of_nonneg_left (le_max_left (2 * δ * (μ' + 1) / (1 + δ))
      (((1 + δ) * (μ' + 1) - (1 - δ) * r j * μ') / 2)) h0
    have e₂ := mul_le_mul_of_nonneg_left (le_max_right (2 * δ * (μ' + 1) / (1 + δ))
      (((1 + δ) * (μ' + 1) - (1 - δ) * r j * μ') / 2)) (sub_nonneg.2 h1)
    linarith

/-- **Tight caps: one run is best.** If the slack is nonnegative at `l = 0`, a single run at the
smallest settings has the least worst-case error over all finite designs and estimators. -/
theorem isLeast_oneRun (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j) (hr : ∀ j, 1 < r j) (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hε : 0 ≤ ε) (hs : 0 ≤ designSlack A p r δ ε 0) :
    IsLeast (cappedDesignError A p r δ ε) (cappedError A p r δ ε 0) ∧
      ∀ μ, 0 ≤ μ → cappedError A p r δ ε 0 ≤ cappedError A p r δ ε μ := by
  have h := lowerBound_of_certificate hA hp hδ hδ₁ hε (l := 0) (by simp) hs (zero_mul _)
    fun j => by
      have h₁ : 2 * δ / (1 + δ) ≤ (1 + δ) / 2 := by
        rw [div_le_div_iff₀ (by linarith) two_pos]
        nlinarith [sq_nonneg (1 - δ)]
      simpa using h₁
  exact ⟨⟨⟨1, _, fun _ j => ⟨le_rfl, le_mul_of_one_le_left (hp j).le (hr j).le⟩,
    mem_oneRun hp hδ hδ₁⟩, h.1⟩, h.2⟩

/-- **Two runs are best** at the multiplier of coordinate `j₀` when the slack changes sign as the
coordinates with the same range as `j₀` are switched on. The second run is `min (r j) (r j₀)`
times the first. -/
theorem isLeast_twoRun (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j) (hr : ∀ j, 1 < r j) (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hε : 0 ≤ ε) (j₀ : κ)
    (hlo : designSlack A p r δ ε (fun j => if r j₀ < r j then 1 else 0) ≤ 0)
    (hhi : 0 ≤ designSlack A p r δ ε (fun j => if r j₀ ≤ r j then 1 else 0)) :
    IsLeast (cappedDesignError A p r δ ε) (cappedError A p r δ ε (rangeMultiplier δ (r j₀))) ∧
      ∀ μ, 0 ≤ μ →
        cappedError A p r δ ε (rangeMultiplier δ (r j₀)) ≤ cappedError A p r δ ε μ := by
  have hμ := rangeMultiplier_pos hδ hδ₁ (hr j₀)
  have hμk := rangeMultiplier_mul hδ hδ₁ (hr j₀)
  set μ := rangeMultiplier δ (r j₀)
  have h₁ : 0 < 1 - δ := sub_pos.2 hδ₁
  let l : ℝ → κ → ℝ := fun s j => if r j₀ < r j then 1 else if r j₀ ≤ r j then s else 0
  have hl0 : l 0 = fun j => if r j₀ < r j then 1 else 0 := by
    ext j; simp [l]
  have hl1 : l 1 = fun j => if r j₀ ≤ r j then 1 else 0 := by
    ext j
    by_cases h : r j₀ < r j
    · simp [l, h, h.le]
    · simp [l, h]
  have hcont : Continuous fun s => designSlack A p r δ ε (l s) := by
    have : ∀ j, Continuous fun s => l s j := fun j => by
      simp only [l]
      split_ifs <;> fun_prop
    unfold designSlack
    fun_prop
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn
    ⟨by simpa only [hl0] using hlo, by simpa only [hl1] using hhi⟩
  simp only at hs
  have h := lowerBound_of_certificate hA hp hδ hδ₁ hε (l := l s) (μ := μ)
    (fun j => by simp only [l]; split_ifs <;> simp [hs0, hs1]) hs.ge (by rw [hs, mul_zero])
    fun j => by
      have hdiff : 2 * δ * (μ + 1) / (1 + δ) -
          ((1 + δ) * (μ + 1) - (1 - δ) * r j * μ) / 2 = μ * (1 - δ) * (r j - r j₀) / 2 := by
        field_simp
        linear_combination (1 - δ) * hμk
      have hm : 0 < μ * (1 - δ) := mul_pos hμ h₁
      rcases lt_trichotomy (r j₀) (r j) with hj | hj | hj
      · have : 0 ≤ μ * (1 - δ) * (r j - r j₀) := mul_nonneg hm.le (by linarith)
        rw [max_eq_left (by linarith)]
        simp [l, hj]
      · have : 2 * δ * (μ + 1) / (1 + δ) = ((1 + δ) * (μ + 1) - (1 - δ) * r j * μ) / 2 := by
          rw [← sub_eq_zero, hdiff, hj, sub_self, mul_zero, zero_div]
        rw [this, max_self]
        ring
      · have : 0 ≤ μ * (1 - δ) * (r j₀ - r j) := mul_nonneg hm.le (by linarith)
        rw [max_eq_right (by linarith)]
        simp [l, hj.not_gt, hj.not_ge]
  refine ⟨⟨⟨2, _, ?_, mem_twoRun hp hδ hδ₁ (hr j₀)⟩, h.1⟩, h.2⟩
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ⟨fun j => ⟨le_rfl, le_mul_of_one_le_left (hp j).le (hr j).le⟩, fun j =>
    ⟨le_mul_of_one_le_left (hp j).le (le_min (hr j).le (hr j₀).le),
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hp j).le⟩⟩

/-- **Exact least error with uncertain settings.** With slopes capped by `A`, settings in the box
`[p, r * p]`, independent relative setting errors up to `δ < 1` and reading errors up to `ε`, the
least worst-case error over all finite designs and all estimators is the minimum of `cappedError`
over `μ ≥ 0`. It is reached at `μ = 0` or at the multiplier of one of the ranges `r j`. -/
theorem exists_isLeast_cappedDesignError (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j)
    (hr : ∀ j, 1 < r j) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hε : 0 ≤ ε) :
    ∃ μ, (μ = 0 ∨ ∃ j, μ = rangeMultiplier δ (r j)) ∧
      IsLeast (cappedDesignError A p r δ ε) (cappedError A p r δ ε μ) ∧
      ∀ μ', 0 ≤ μ' → cappedError A p r δ ε μ ≤ cappedError A p r δ ε μ' := by
  classical
  by_cases h0 : 0 ≤ designSlack A p r δ ε 0
  · exact ⟨0, Or.inl rfl, isLeast_oneRun hA hp hr hδ hδ₁ hε h0⟩
  push Not at h0
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp only [designSlack, univ_eq_empty, sum_empty] at h0
    linarith
  have h₀ : (0 : ℝ) < 1 + δ := by linarith
  have hone : 0 ≤ designSlack A p r δ ε fun _ => 1 := by
    refine add_nonneg (by positivity) (sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (hA j) (hp j)).le ?_)
    simp only [one_mul, sub_self, mul_zero, sub_zero]
    rw [sub_nonneg, div_le_iff₀ h₀]
    nlinarith
  let f : κ → ℝ := fun j => designSlack A p r δ ε fun i => if r j ≤ r i then 1 else 0
  obtain ⟨jm, hjm⟩ := Finite.exists_min r
  have hG : (univ.filter fun j => 0 ≤ f j).Nonempty := ⟨jm, by simpa [f, hjm] using hone⟩
  obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image _ r hG
  refine ⟨_, Or.inr ⟨j₀, rfl⟩, isLeast_twoRun hA hp hr hδ hδ₁ hε j₀ ?_ (mem_filter.1 hj₀).2⟩
  rcases (univ.filter fun j => r j₀ < r j).eq_empty_or_nonempty with he | hn
  · have : ∀ j, ¬ r j₀ < r j := fun j hj => by
      have : j ∈ univ.filter fun j => r j₀ < r j := by simpa using hj
      simp [he] at this
    simp only [this, ite_false]
    exact h0.le
  · obtain ⟨j₁, hj₁, hmin⟩ := exists_min_image _ r hn
    have hlt : r j₀ < r j₁ := (mem_filter.1 hj₁).2
    have hfun : (fun j => if r j₀ < r j then (1 : ℝ) else 0) =
        fun j => if r j₁ ≤ r j then 1 else 0 := by
      ext j
      by_cases hj : r j₀ < r j
      · simp [hj, hmin j (by simpa using hj)]
      · simp [hj, (not_lt.1 hj).trans_lt hlt]
    rw [hfun]
    by_contra! hc
    exact absurd (hmax j₁ (by simpa [f] using hc.le)) (not_le.2 hlt)

/-- **Loose caps: scale every setting together.** If `j₀` has the smallest range and the slack is
not positive before `j₀` is switched on, the runs `p` and `r j₀ • p` have the least error. -/
theorem isLeast_scaledRuns (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j) (hr : ∀ j, 1 < r j)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hε : 0 ≤ ε) {j₀ : κ} (hmin : ∀ j, r j₀ ≤ r j)
    (hlo : designSlack A p r δ ε (fun j => if r j₀ < r j then 1 else 0) ≤ 0) :
    IsLeast (cappedDesignError A p r δ ε) (cappedError A p r δ ε (rangeMultiplier δ (r j₀))) ∧
      cappedError A p r δ ε (rangeMultiplier δ (r j₀)) ∈
        uncertainError ![p, r j₀ • p] (cappedSet A) (fun _ => δ) ε := by
  have h₀ : (0 : ℝ) < 1 + δ := by linarith
  refine ⟨(isLeast_twoRun hA hp hr hδ hδ₁ hε j₀ hlo ?_).1, ?_⟩
  · simp only [hmin, ite_true]
    refine add_nonneg (by positivity) (sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (hA j) (hp j)).le ?_)
    simp only [one_mul, sub_self, mul_zero, sub_zero]
    rw [sub_nonneg, div_le_iff₀ h₀]
    nlinarith
  · have := mem_twoRun (A := A) (r := r) (ε := ε) hp hδ hδ₁ (hr j₀)
    simp only [min_eq_right (hmin _)] at this
    exact this

end Capped

end

end FormalChem.Foundations.UncertainSettingRecovery
