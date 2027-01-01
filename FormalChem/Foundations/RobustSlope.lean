module

public import FormalChem.Foundations.OutlierRecovery
public import FormalChem.Foundations.RobustSpacing
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact calibration design with a bounded number of arbitrary outliers

A fixed design measures an affine response with unknown slope and intercept.
If all but at most `k` readings have absolute error at most `ε`, the exact
test for an error budget `B > 0` is that every deletion of at most `2*k` runs
leaves two settings at distance at least `2*ε/B`. For necessity, tilt two lines
about the midpoint of the surviving interval. Both may have positive coefficients.

## Physical Scope
- The settings are known exactly and fixed before observation. Repetition is allowed.
- The state is (slope, intercept). For sharpness the admissible set must contain
  every pair of strictly positive coefficients. No upper caps are imposed.
- Good readings have deterministic absolute error at most `ε` on the response scale.
  Bad readings have unknown locations and unrestricted magnitudes.
- The optimum over designs assumes all scalar settings in a closed interval are available.
  A discrete instrument may only use the fixed-design criterion and the lower bound.
- No stochastic, kinetic, or raw intensity error model is inferred.
-/

@[expose] public section

namespace FormalChem.Foundations.RobustSlope

open WorstCaseRecovery OutlierRecovery RobustSpacing

variable {n k : ℕ} {x : Fin n → ℝ} {K : Set (ℝ × ℝ)} {ε B L H : ℝ}

/-- Clean readings at settings `x`, for slope `p.1` and intercept `p.2`. -/
def lineRecord (x : Fin n → ℝ) (K : Set (ℝ × ℝ)) (ε : ℝ)
    (p : ℝ × ℝ) (z : Fin n → ℝ) : Prop :=
  p ∈ K ∧ ∀ i, |z i - (p.1 * x i + p.2)| ≤ ε

/-- Feasible errors for an arbitrary estimator seeing only the possibly corrupted vector. -/
def slopeError (x : Fin n → ℝ) (K : Set (ℝ × ℝ)) (ε : ℝ) (k : ℕ) : Set ℝ :=
  recoveryError (corrupted (lineRecord x K ε) (atMost k)) Prod.fst

/-- Feasible errors when both the design and estimator may be chosen. -/
def designError (n k : ℕ) (K : Set (ℝ × ℝ)) (L H ε : ℝ) : Set ℝ :=
  {B | ∃ x : Fin n → ℝ, (∀ i, L ≤ x i ∧ x i ≤ H) ∧ B ∈ slopeError x K ε k}

/-- The upper bound needs no richness assumption on the admissible coefficients. -/
theorem mem_of_spaced (hε : 0 < ε) (hB : 0 < B) (hs : Spaced x k (2 * ε / B)) :
    B ∈ slopeError x K ε k := by
  apply mem_atMost_iff.mpr
  rintro p q u v E ⟨_, hu⟩ ⟨_, hv⟩ hE heq
  obtain ⟨i, hi, j, hj, hgap⟩ := hs E hE
  have hw := (div_le_iff₀ hB).mp hgap
  have hd : 0 < x j - x i := lt_of_lt_of_le (by positivity) hgap
  apply (mul_le_mul_iff_left₀ hd).mp
  linarith only [hw, (abs_le.mp (hu i)).1, (abs_le.mp (hv i)).2,
    (abs_le.mp (hu j)).2, (abs_le.mp (hv j)).1, heq i hi, heq j hj]

variable (hK : ∀ a b : ℝ, 0 < a → 0 < b → (a, b) ∈ K)

include hK

/-- A feasible guarantee is nonnegative, even when there are no readings. -/
theorem nonneg_of_mem (hε : 0 ≤ ε) (hm : B ∈ slopeError x K ε k) : 0 ≤ B := by
  obtain ⟨est, hest⟩ := hm
  have he := hest (1, 1) (fun i => 1 * x i + 1)
    ⟨_, ⟨hK 1 1 one_pos one_pos, fun i => by simpa using hε⟩, ∅,
      by simp [atMost], fun _ _ => rfl⟩
  exact (abs_nonneg _).trans he

/-- Tilt about the surviving midpoint. The larger intercept can absorb the shift,
so the obstruction persists for strictly positive slope and intercept. -/
theorem tilt_le (hm : B ∈ slopeError x K ε k) (hε : 0 ≤ ε)
    (E : Finset (Fin n)) (hE : E.card ≤ 2 * k)
    (hx : ∀ i ∉ E, L ≤ x i ∧ x i ≤ H) {t : ℝ} (ht : 0 ≤ t)
    (htw : t * (H - L) ≤ 2 * ε) : t ≤ B := by
  let c := |t * (L + H)| + 1
  let a := t * (L + H)
  have hc : 0 < c := by unfold c; positivity
  have hca : 0 < c + a := by
    unfold c a
    linarith [neg_le_abs (t * (L + H))]
  let p : ℝ × ℝ := (1, c + a)
  let q : ℝ × ℝ := (1 + 2 * t, c)
  let f := fun (r : ℝ × ℝ) (i : Fin n) => r.1 * x i + r.2
  let mid := fun i => (f p i + f q i) / 2
  have hdiff (i : Fin n) (hi : i ∉ E) : |f q i - f p i| ≤ 2 * ε := by
    have hl := mul_le_mul_of_nonneg_left (hx i hi).1 ht
    have hh := mul_le_mul_of_nonneg_left (hx i hi).2 ht
    dsimp [f, p, q, a]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let z := fun r i => if i ∈ E then f r i else mid i
  have hp : lineRecord x K ε p (z p) := by
    refine ⟨hK 1 _ one_pos hca, fun i => ?_⟩
    change |(if i ∈ E then f p i else mid i) - f p i| ≤ ε
    split
    · simpa using hε
    · next hi =>
      dsimp [mid]
      obtain ⟨hl, hh⟩ := abs_le.mp (hdiff i hi)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hq : lineRecord x K ε q (z q) := by
    refine ⟨hK _ _ (by positivity) hc, fun i => ?_⟩
    change |(if i ∈ E then f q i else mid i) - f q i| ≤ ε
    split
    · simpa using hε
    · next hi =>
      dsimp [mid]
      obtain ⟨hl, hh⟩ := abs_le.mp (hdiff i hi)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := mem_atMost_iff.mp hm p q _ _ E hp hq hE (fun i hi => by simp [z, hi])
  change 1 + 2 * t - 1 ≤ 2 * B at h
  linarith

/-- The surviving interval must be wide enough. This also rules out exact
estimation at positive noise without dividing by a possibly zero span. -/
theorem width_bound (hm : B ∈ slopeError x K ε k) (hε : 0 < ε)
    (E : Finset (Fin n)) (hE : E.card ≤ 2 * k) (hLH : L ≤ H)
    (hx : ∀ i ∉ E, L ≤ x i ∧ x i ≤ H) : 2 * ε ≤ B * (H - L) := by
  have hb := nonneg_of_mem hK hε.le hm
  by_contra! h
  have hp : 0 < H - L + 1 := by linarith
  let t := (B + 2 * ε) / (H - L + 1)
  have ht : B < t := (lt_div_iff₀ hp).mpr (by linarith)
  have he : t * (H - L + 1) = B + 2 * ε := div_mul_cancel₀ _ hp.ne'
  exact ht.not_ge (tilt_le hK hm hε.le E hE hx (hb.trans ht.le) (by linarith))

omit hK in
private theorem surviving_bounds (x : Fin n → ℝ) (E : Finset (Fin n)) :
    ∃ l h : ℝ, l ≤ h ∧ (∀ i ∉ E, l ≤ x i ∧ x i ≤ h) ∧
      (l < h → ∃ i ∉ E, ∃ j ∉ E, x j - x i = h - l) := by
  by_cases h : Eᶜ.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Eᶜ x h
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Eᶜ x h
    refine ⟨x i, x j, hmin _ hj, ?_, fun _ =>
      ⟨i, Finset.mem_compl.mp hi, j, Finset.mem_compl.mp hj, rfl⟩⟩
    exact fun a ha => ⟨hmin a (Finset.mem_compl.mpr ha), hmax a (Finset.mem_compl.mpr ha)⟩
  · refine ⟨0, 0, le_rfl, fun i hi => ?_, fun hlt => (lt_irrefl _ hlt).elim⟩
    exact (h ⟨i, Finset.mem_compl.mpr hi⟩).elim

/-- A fixed design works exactly when every doubled deletion leaves sufficient span. -/
theorem mem_slopeError_iff (hε : 0 < ε) :
    B ∈ slopeError x K ε k ↔ 0 < B ∧ Spaced x k (2 * ε / B) := by
  constructor
  · intro hm
    have hb := nonneg_of_mem hK hε.le hm
    have hb' : 0 < B := by
      obtain ⟨l, h, hlh, hx, _⟩ := surviving_bounds x ∅
      have hw := width_bound hK hm hε ∅ (by simp) hlh hx
      exact lt_of_le_of_ne hb fun hz => by rw [← hz, zero_mul] at hw; linarith
    refine ⟨hb', fun E hE => ?_⟩
    obtain ⟨l, h, hlh, hx, pair⟩ := surviving_bounds x E
    have hw := width_bound hK hm hε E hE hlh hx
    have hg : 2 * ε / B ≤ h - l := (div_le_iff₀ hb').mpr (by linarith)
    obtain ⟨i, hi, j, hj, he⟩ := pair (by linarith [show 0 < 2 * ε / B by positivity])
    exact ⟨i, hi, j, hj, he.symm ▸ hg⟩
  · rintro ⟨hb, hs⟩
    exact mem_of_spaced hε hb hs

/-- Below the two-survivor threshold, no finite error guarantee exists. -/
theorem slopeError_eq_empty (hε : 0 < ε) (hn : n ≤ 2 * k + 1) :
    slopeError x K ε k = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨hp, hs⟩ := (mem_slopeError_iff hK hε).mp hb
  exact hn.not_gt (hs.lt_runs (by positivity))

/-- Exact minimax error over all fixed designs and all estimators. -/
theorem isLeast_designError (hε : 0 < ε) (hLH : L < H) (hn : 2 * k + 1 < n) :
    IsLeast (designError n k K L H ε) (steps n k * (2 * ε) / (H - L)) := by
  have hw := sub_pos.mpr hLH
  have hq : 0 < (steps n k : ℝ) := Nat.cast_pos.mpr (steps_pos hn)
  let b := (steps n k : ℝ) * (2 * ε) / (H - L)
  have hb : 0 < b := by unfold b; positivity
  constructor
  · have hd : 0 ≤ 2 * ε / b := by positivity
    have hfit : (steps n k : ℝ) * (2 * ε / b) ≤ H - L := by
      rw [← mul_div_assoc, div_le_iff₀ hb, mul_comm (H - L)]
      exact le_of_eq (div_mul_cancel₀ _ hw.ne').symm
    obtain ⟨x, hx, hs⟩ := (exists_spaced_iff hn hd).mpr hfit
    exact ⟨x, hx, mem_of_spaced hε hb hs⟩
  · rintro B ⟨x, hx, hm⟩
    obtain ⟨hp, hs⟩ := (mem_slopeError_iff hK hε).mp hm
    have he := hs.bound hn hx
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm (H - L)] at he
    exact (div_le_iff₀ hw).mpr he

/-- Full clean precision forces enough runs at each endpoint, even if the settings
are drawn from a discrete instrument menu. Extra interior readings are unrestricted. -/
theorem clean_iff_endpoints (hε : 0 < ε) (hLH : L < H)
    (hx : ∀ i, L ≤ x i ∧ x i ≤ H) :
    2 * ε / (H - L) ∈ slopeError x K ε k ↔
      2 * k < (Finset.univ.filter fun i => x i = L).card ∧
      2 * k < (Finset.univ.filter fun i => x i = H).card := by
  have hw := sub_pos.mpr hLH
  have hpos : 0 < 2 * ε / (H - L) := div_pos (mul_pos zero_lt_two hε) hw
  have hid : 2 * ε / (2 * ε / (H - L)) = H - L := by field_simp
  rw [mem_slopeError_iff hK hε, hid, and_iff_right hpos, spaced_full_iff hx]

/-- Recovering the clean two-endpoint benchmark costs exactly four extra runs per outlier. -/
theorem clean_iff_runs (hε : 0 < ε) (hLH : L < H) :
    2 * ε / (H - L) ∈ designError n k K L H ε ↔ 4 * k + 2 ≤ n := by
  have hw := sub_pos.mpr hLH
  have hpos : 0 < 2 * ε / (H - L) := div_pos (mul_pos zero_lt_two hε) hw
  have hid : 2 * ε / (2 * ε / (H - L)) = H - L := by field_simp
  change (∃ x : Fin n → ℝ, (∀ i, L ≤ x i ∧ x i ≤ H) ∧
    2 * ε / (H - L) ∈ slopeError x K ε k) ↔ _
  simp only [mem_slopeError_iff hK hε, hid, and_iff_right hpos]
  exact exists_full_iff hLH

end FormalChem.Foundations.RobustSlope
