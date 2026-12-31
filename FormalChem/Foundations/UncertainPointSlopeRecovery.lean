module

public import FormalChem.Foundations.IntervalReadingRecovery
public import Mathlib.Data.Finset.DenselyOrdered

/-!
# Recovering the slope of a line when both coordinates are uncertain

A state is an intercept `b` and a slope `m ≥ 0`. Sample `i` sits at an unknown abscissa in
`[l i, u i]`, and its ordinate is read with error at most `e i`. Two samples whose abscissa ranges
are disjoint form a *separated pair* with two coordinates: total width over gap, and twice the total
ordinate error over gap (`pairPoint`). All results below depend on the samples only
through the finite set `pairPoints`.

* `mem_slopeError_iff`: exact guaranteed errors for the slope when it is capped by `M`. The best
  two samples are always as good as the whole set.
* `slopeError_nonempty_iff`: without a cap, a finite error exists exactly when two separated
  samples have exactly known abscissas.
* `isLeast_logError`: exact least error for `log (1 + m)`, with no cap on `m`, for any finite set.
* `logError_nonempty_iff`: that error is finite exactly when some pair is separated.
* `three_samples_suffice`: for `log (1 + m)` some three samples are as good as the whole set.
* `isLeast_logError_of_forall_le`: if one pair has both the least relative width and the least
  relative error, only that pair matters; `isLeast_logError_capped_of_forall_le` is the version
  with a cap.

## Provenance
"Least error is half the diameter of the set of targets sharing a record" is classical (Smolyak;
Micchelli and Rivlin; Traub, Wasilkowski and Wozniakowski) and is reused from
`IntervalReadingRecovery`. Interval hulls of all lines through given boxes, with uncertainty in both
coordinates, are also known (for example arXiv:math/0108163). The passage from the whole set to a
few samples is a one-dimensional Helly-type argument.

## Physical Scope
- All quantities are real numbers; clients supply units.
- Errors are deterministic bounds, conditional on the abscissa ranges; no distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Foundations.UncertainPointSlopeRecovery

open Set IntervalReadingRecovery

noncomputable section

variable {ι κ : Type*} {l u e : ι → ℝ} {J K : Set ℝ} {B M c : ℝ}

/-- The state `θ = (b, m)` has its intercept in `J` and slope in `K`, and can produce the ordinate
readings `z`: the abscissa of sample `i` is somewhere in `[l i, u i]`. -/
def Reading (l u e : ι → ℝ) (J K : Set ℝ) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  θ.1 ∈ J ∧ θ.2 ∈ K ∧ ∀ i, ∃ t ∈ Icc (l i) (u i), |z i - (θ.1 + θ.2 * t)| ≤ e i

/-- The ranges are nonempty and the errors are nonnegative. -/
structure IsDesign (l u e : ι → ℝ) : Prop where
  /-- Each abscissa range is nonempty. -/
  le : ∀ i, l i ≤ u i
  /-- Each ordinate error is nonnegative. -/
  err : ∀ i, 0 ≤ e i

/-- A sub-design of a design is a design. -/
theorem IsDesign.comp (h : IsDesign l u e) (f : κ → ι) : IsDesign (l ∘ f) (u ∘ f) (e ∘ f) :=
  ⟨fun i => h.le (f i), fun i => h.err (f i)⟩

/-- Any prescribed difference occurs between two allowed intercepts. -/
def IsFree (J : Set ℝ) : Prop := ∀ d, ∃ b ∈ J, b + d ∈ J

/-- Positive intercepts are free. -/
theorem isFree_Ioi : IsFree (Ioi 0) := fun d =>
  ⟨|d| + 1, by simp only [mem_Ioi]; positivity, by
    simp only [mem_Ioi]; linarith [neg_abs_le d]⟩

/-- For a nonnegative slope the possible readings of one sample form an interval. -/
theorem exists_reading_iff {a b x y m z : ℝ} (hm : 0 ≤ m) (hxy : x ≤ y) (ha : 0 ≤ a) :
    (∃ t ∈ Icc x y, |z - (b + m * t)| ≤ a) ↔ b + m * x - a ≤ z ∧ z ≤ b + m * y + a := by
  constructor
  · rintro ⟨t, ht, h⟩
    have h₁ := mul_le_mul_of_nonneg_left ht.1 hm
    have h₂ := mul_le_mul_of_nonneg_left ht.2 hm
    have := abs_le.1 h
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    by_cases hx : z ≤ b + m * x + a
    · exact ⟨x, ⟨le_rfl, hxy⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    by_cases hy : b + m * y - a ≤ z
    · exact ⟨y, ⟨hxy, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    push Not at hx hy
    have hm' : 0 < m := by
      rcases hm.lt_or_eq with h | rfl
      · exact h
      · linarith
    refine ⟨(z - b) / m, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hm']; linarith
    · rw [div_le_iff₀ hm']; linarith
    · rw [mul_div_cancel₀ _ hm'.ne']; simpa using ha

/-- Slopes `k ≤ m` can produce a common record exactly when no two samples rule it out. -/
theorem mem_targetError_iff_forall (h : IsDesign l u e) (hJ : IsFree J) (hK : ∀ m ∈ K, 0 ≤ m)
    {τ : ℝ → ℝ} (hτ : MonotoneOn τ K) :
    B ∈ recoveryError (Reading l u e J K) (fun θ => τ θ.2) ↔ ∀ k ∈ K, ∀ m ∈ K, k ≤ m →
      (∀ i j, m * (l i - u j) ≤ k * (u i - l j) + 2 * (e i + e j)) → τ m - τ k ≤ 2 * B := by
  rw [mem_recoveryError_iff]
  constructor
  · intro H k hk m hm _ hc
    -- a common shift of the intercept exists because all pairwise conditions hold
    obtain ⟨d, hd⟩ : ∃ d, ∀ i, m * l i - k * u i - 2 * e i ≤ d ∧
        d ≤ m * u i - k * l i + 2 * e i := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · exact ⟨0, fun i => (hι.false i).elim⟩
      · have key : ∀ i j, m * l i - k * u i - 2 * e i ≤ m * u j - k * l j + 2 * e j :=
          fun i j => by linarith [hc i j]
        refine ⟨⨆ i, (m * l i - k * u i - 2 * e i), fun i => ⟨?_, ciSup_le fun j => key j i⟩⟩
        exact le_ciSup (f := fun i => m * l i - k * u i - 2 * e i)
          ⟨_, by rintro _ ⟨j, rfl⟩; exact key j i⟩ i
    obtain ⟨b, hb, hb'⟩ := hJ d
    have h₁ := fun i => mul_le_mul_of_nonneg_left (h.le i) (hK k hk)
    have h₂ := fun i => mul_le_mul_of_nonneg_left (h.le i) (hK m hm)
    refine H (b + d, k) (b, m) (fun i => max (b + m * l i - e i) (b + d + k * l i - e i))
      ⟨hb', hk, fun i => ?_⟩ ⟨hb, hm, fun i => ?_⟩
    · exact (exists_reading_iff (hK k hk) (h.le i) (h.err i)).2 ⟨le_max_right _ _, max_le
        (by linarith [(hd i).1]) (by linarith [h₁ i, h.err i])⟩
    · exact (exists_reading_iff (hK m hm) (h.le i) (h.err i)).2 ⟨le_max_left _ _, max_le
        (by linarith [h₂ i, h.err i]) (by linarith [(hd i).2])⟩
  · intro H θ θ' z hz hz'
    have hr := fun i => (exists_reading_iff (hK _ hz.2.1) (h.le i) (h.err i)).1 (hz.2.2 i)
    have hr' := fun i => (exists_reading_iff (hK _ hz'.2.1) (h.le i) (h.err i)).1 (hz'.2.2 i)
    rcases le_total θ.2 θ'.2 with hle | hle
    · refine H _ hz.2.1 _ hz'.2.1 hle fun i j => ?_
      linarith [(hr i).1, (hr i).2, (hr' i).1, (hr j).1, (hr j).2, (hr' j).2]
    · have h₀ := H _ hz.2.1 _ hz.2.1 le_rfl fun i j => by
        have := mul_le_mul_of_nonneg_left (show l i - u j ≤ u i - l j by
          linarith [h.le i, h.le j]) (hK _ hz.2.1)
        linarith [h.err i, h.err j]
      linarith [hτ hz'.2.1 hz.2.1 hle]

/-- The coordinates of an ordered pair of samples: total width of the two abscissa ranges, and
twice the total ordinate error, both divided by the gap between the ranges. -/
def pairPoint (l u e : ι → ℝ) (i j : ι) : ℝ × ℝ :=
  ((u i - l i + (u j - l j)) / (l i - u j), 2 * (e i + e j) / (l i - u j))

/-- The points of all separated pairs. -/
def pairPoints (l u e : ι → ℝ) : Set (ℝ × ℝ) := {p | ∃ i j, u j < l i ∧ p = pairPoint l u e i j}

theorem finite_pairPoints [Finite ι] : (pairPoints l u e).Finite :=
  (finite_range fun q : ι × ι => pairPoint l u e q.1 q.2).subset
    fun _ ⟨i, j, _, h⟩ => ⟨(i, j), h.symm⟩

/-- Both coordinates of a separated pair are nonnegative. -/
theorem pairPoints_nonneg (h : IsDesign l u e) {p : ℝ × ℝ} (hp : p ∈ pairPoints l u e) :
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  obtain ⟨i, j, hij, rfl⟩ := hp
  exact ⟨div_nonneg (by linarith [h.le i, h.le j]) (by linarith),
    div_nonneg (by linarith [h.err i, h.err j]) (by linarith)⟩

theorem pair_iff {i j : ι} (hij : u j < l i) {k m : ℝ} :
    m * (l i - u j) ≤ k * (u i - l j) + 2 * (e i + e j) ↔
      m ≤ k * (1 + (pairPoint l u e i j).1) + (pairPoint l u e i j).2 := by
  have hG : 0 < l i - u j := by linarith
  have : k * (1 + (pairPoint l u e i j).1) + (pairPoint l u e i j).2 =
      (k * (u i - l j) + 2 * (e i + e j)) / (l i - u j) := by
    simp only [pairPoint]; field_simp; ring
  rw [this, le_div_iff₀ hG]

/-- Only separated pairs restrict the slopes that share a record. -/
theorem forall_pair_iff (h : IsDesign l u e) {k m : ℝ} (hk : 0 ≤ k) (hkm : k ≤ m) :
    (∀ i j, m * (l i - u j) ≤ k * (u i - l j) + 2 * (e i + e j)) ↔
      ∀ p ∈ pairPoints l u e, m ≤ k * (1 + p.1) + p.2 := by
  constructor
  · rintro H _ ⟨i, j, hij, rfl⟩
    exact (pair_iff hij).1 (H i j)
  · intro H i j
    rcases lt_or_ge (u j) (l i) with hij | hij
    · exact (pair_iff hij).2 (H _ ⟨i, j, hij, rfl⟩)
    · have h₁ := mul_le_mul_of_nonneg_right hkm (sub_nonneg.2 hij)
      have h₂ := mul_le_mul_of_nonneg_left (show l i - u j ≤ u i - l j by
        linarith [h.le i, h.le j]) hk
      linarith [h.err i, h.err j]

/-- Guaranteed errors for a nondecreasing function of the slope, in terms of the pair points. -/
theorem mem_targetError_iff (h : IsDesign l u e) (hJ : IsFree J) (hK : ∀ m ∈ K, 0 ≤ m)
    {τ : ℝ → ℝ} (hτ : MonotoneOn τ K) :
    B ∈ recoveryError (Reading l u e J K) (fun θ => τ θ.2) ↔ ∀ k ∈ K, ∀ m ∈ K, k ≤ m →
      (∀ p ∈ pairPoints l u e, m ≤ k * (1 + p.1) + p.2) → τ m - τ k ≤ 2 * B := by
  rw [mem_targetError_iff_forall h hJ hK hτ]
  exact forall₂_congr fun k hk => forall₂_congr fun m _ => forall_congr' fun hkm => by
    rw [forall_pair_iff h (hK k hk) hkm]

/-! ### The slope itself -/

/-- The errors guaranteed for the slope `m ∈ K` by an arbitrary estimator. -/
def slopeError (l u e : ι → ℝ) (J K : Set ℝ) : Set ℝ := recoveryError (Reading l u e J K) Prod.snd

/-- The largest slope difference that a pair leaves open below the cap `M`. -/
def slopeGap (M : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 * M + p.2) / (1 + p.1)

/-- **Exact guaranteed errors for a slope in `[0, M]`.** An error is guaranteed by the whole finite
set exactly when it is trivial or guaranteed by a single separated pair. -/
theorem mem_slopeError_iff [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) (hM : 0 ≤ M) :
    B ∈ slopeError l u e J (Icc 0 M) ↔
      M ≤ 2 * B ∨ ∃ p ∈ pairPoints l u e, slopeGap M p ≤ 2 * B := by
  have hmain := mem_targetError_iff (B := B) h hJ (K := Icc 0 M) (fun m hm => hm.1) (τ := id)
    monotoneOn_id
  simp only [id] at hmain
  rw [slopeError, show (Prod.snd : ℝ × ℝ → ℝ) = fun θ => θ.2 from rfl, hmain]
  constructor
  · intro H
    by_contra! hcon
    have hB : 0 ≤ 2 * B := by
      have := H 0 ⟨le_rfl, hM⟩ 0 ⟨le_rfl, hM⟩ le_rfl fun p hp => by
        simpa using (pairPoints_nonneg h hp).2
      simpa using this
    obtain ⟨D, hD, hD'⟩ := Finset.exists_between' (s := {2 * B})
      (t := insert M ((finite_pairPoints (l := l) (u := u) (e := e)).toFinset.image (slopeGap M)))
      (by simpa using hcon)
    simp only [Finset.mem_singleton, forall_eq, Finset.mem_insert, Finset.mem_image,
      Finite.mem_toFinset, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hD hD'
    have := H (M - D) ⟨by linarith [hD'.1], by linarith⟩ M ⟨hM, le_rfl⟩ (by linarith)
      fun p hp => by
        have h₁ := (pairPoints_nonneg h hp).1
        have := (lt_div_iff₀ (by linarith)).1 (hD'.2 p hp)
        linarith
    linarith
  · rintro (hB | ⟨p, hp, hB⟩) k hk m hm _ H
    · linarith [hk.1, hm.2]
    · have h₁ := (pairPoints_nonneg h hp).1
      have h₂ := (div_le_iff₀ (by linarith)).1 hB
      have h₃ := H p hp
      have h₄ := mul_le_mul_of_nonneg_left hm.2 h₁
      refine le_of_mul_le_mul_right (?_ : _ ≤ 2 * B * (1 + p.1)) (by linarith)
      linarith

/-- **Exact least slope error.** If `D` is the smaller of the cap and the least `slopeGap` of a
separated pair, the least error over all estimators is `D / 2`. -/
theorem isLeast_slopeError [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) (hM : 0 ≤ M) {D : ℝ}
    (hD : D ≤ M) (hD' : ∀ p ∈ pairPoints l u e, D ≤ slopeGap M p)
    (hatt : D = M ∨ ∃ p ∈ pairPoints l u e, D = slopeGap M p) :
    IsLeast (slopeError l u e J (Icc 0 M)) (D / 2) := by
  constructor
  · rw [mem_slopeError_iff h hJ hM]
    rcases hatt with rfl | ⟨p, hp, rfl⟩
    · exact .inl (by linarith)
    · exact .inr ⟨p, hp, by linarith⟩
  · intro B hB
    rcases (mem_slopeError_iff h hJ hM).1 hB with hB | ⟨p, hp, hB⟩
    · linarith
    · linarith [hD' p hp]

/-- **Two samples suffice for the slope.** -/
theorem two_samples_suffice_slope [Finite ι] [Nonempty ι] (h : IsDesign l u e) (hJ : IsFree J)
    (hM : 0 ≤ M) (hB : B ∈ slopeError l u e J (Icc 0 M)) :
    ∃ f : Fin 2 → ι, B ∈ slopeError (l ∘ f) (u ∘ f) (e ∘ f) J (Icc 0 M) := by
  rcases (mem_slopeError_iff h hJ hM).1 hB with hB | ⟨_, ⟨i, j, hij, rfl⟩, hB⟩
  · exact ⟨fun _ => Classical.arbitrary ι, (mem_slopeError_iff (h.comp _) hJ hM).2 (.inl hB)⟩
  · exact ⟨![i, j], (mem_slopeError_iff (h.comp _) hJ hM).2 (.inr ⟨_, ⟨0, 1, hij, rfl⟩, hB⟩)⟩

/-- **Without a cap the slope is almost never recoverable.** Some finite error is guaranteed
exactly when a separated pair has zero total width: two different, exactly known abscissas. -/
theorem slopeError_nonempty_iff [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) :
    (slopeError l u e J (Ici 0)).Nonempty ↔ ∃ i j, l i = u i ∧ l j = u j ∧ l j < l i := by
  have hmain := fun B => mem_targetError_iff (B := B) h hJ (K := Ici 0) (fun m hm => hm) (τ := id)
    monotoneOn_id
  simp only [id] at hmain
  have hw : (∃ i j, l i = u i ∧ l j = u j ∧ l j < l i) ↔ ∃ p ∈ pairPoints l u e, p.1 ≤ 0 := by
    constructor
    · rintro ⟨i, j, hi, hj, hij⟩
      exact ⟨_, ⟨i, j, by linarith, rfl⟩, by simp [pairPoint, hi, hj]⟩
    · rintro ⟨_, ⟨i, j, hij, rfl⟩, hp⟩
      have := (div_le_iff₀ (by linarith)).1 hp
      exact ⟨i, j, by linarith [h.le i, h.le j], by linarith [h.le i, h.le j],
        by linarith [h.le j]⟩
  rw [hw]
  constructor
  · rintro ⟨B, hB⟩
    by_contra! hcon
    rw [slopeError, show (Prod.snd : ℝ × ℝ → ℝ) = fun θ => θ.2 from rfl, hmain] at hB
    obtain ⟨k, hk⟩ := ((finite_pairPoints (l := l) (u := u) (e := e)).image
      fun p => (2 * |B| + 1) / p.1).bddAbove
    have hk' : ∀ p ∈ pairPoints l u e, (2 * |B| + 1) / p.1 ≤ max k 0 := fun p hp =>
      (hk ⟨p, hp, rfl⟩).trans (le_max_left _ _)
    have := hB (max k 0) (le_max_right _ _) (max k 0 + (2 * |B| + 1))
      (add_nonneg (le_max_right _ _) (by positivity)) (by linarith [abs_nonneg B]) fun p hp => by
        have := (div_le_iff₀ (hcon p hp)).1 (hk' p hp)
        linarith [(pairPoints_nonneg h hp).2]
    linarith [le_abs_self B]
  · rintro ⟨p, hp, hp'⟩
    refine ⟨p.2 / 2, ?_⟩
    rw [slopeError, show (Prod.snd : ℝ × ℝ → ℝ) = fun θ => θ.2 from rfl, hmain]
    intro k _ m _ _ H
    have h₁ : p.1 = 0 := le_antisymm hp' (pairPoints_nonneg h hp).1
    have := H p hp
    rw [h₁] at this
    linarith

/-! ### The logarithm of one plus the slope -/

/-- The errors guaranteed for `log (1 + m)`, `m ∈ K`, by an arbitrary estimator. -/
def logError (l u e : ι → ℝ) (J K : Set ℝ) : Set ℝ :=
  recoveryError (Reading l u e J K) fun θ => Real.log (1 + θ.2)

/-- The points `C` express the slope range `K` in the same form as a separated pair. -/
structure IsCap (K : Set ℝ) (C : Set (ℝ × ℝ)) : Prop where
  /-- Slopes are nonnegative. -/
  nonneg : ∀ m ∈ K, 0 ≤ m
  /-- There are finitely many points. -/
  finite : C.Finite
  /-- Ordinates of the points are nonnegative. -/
  snd : ∀ p ∈ C, 0 ≤ p.2
  /-- The points cut out `K`. -/
  mem_iff : ∀ k m, 0 ≤ k → k ≤ m → ((k ∈ K ∧ m ∈ K) ↔ ∀ p ∈ C, m ≤ k * (1 + p.1) + p.2)

/-- No cap needs no point. -/
theorem isCap_Ici : IsCap (Ici 0) ∅ :=
  ⟨fun _ h => h, finite_empty, by simp, fun k m hk hkm => by simp [hk, hk.trans hkm]⟩

/-- A cap `M` acts as one more pair, at the point `(-1, M)`. -/
theorem isCap_Icc (hM : 0 ≤ M) : IsCap (Icc 0 M) {(-1, M)} :=
  ⟨fun _ h => h.1, finite_singleton _, by simpa using hM, fun k m hk hkm => by
    have h₀ : k * (1 + -1) + M = M := by ring
    simp only [mem_Icc, mem_singleton_iff, forall_eq, h₀]
    exact ⟨fun h => h.2.2, fun h => ⟨⟨hk, hkm.trans h⟩, hk.trans hkm, h⟩⟩⟩

variable {C : Set (ℝ × ℝ)}

/-- The factor `1 + c` between two values of `1 + m` is guaranteed exactly when at every slope `k`
some separated pair, or the cap, enforces it. -/
theorem mem_logError_iff_forall [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) (hC : IsCap K C)
    (hc : 0 ≤ c) : Real.log (1 + c) / 2 ∈ logError l u e J K ↔
      ∀ k, 0 ≤ k → ∃ p ∈ pairPoints l u e ∪ C, p.1 * k + p.2 ≤ c * (k + 1) := by
  rw [logError, mem_targetError_iff h hJ hC.nonneg (τ := fun m => Real.log (1 + m))
    fun a ha b _ hab => Real.log_le_log (by linarith [hC.nonneg a ha]) (by linarith)]
  constructor
  · intro H k hk
    by_contra! hcon
    obtain ⟨m, hm, hm'⟩ := Finset.exists_between' (s := {(1 + c) * (1 + k) - 1})
      (t := ((finite_pairPoints (l := l) (u := u) (e := e)).union hC.finite).toFinset.image
        fun p => k * (1 + p.1) + p.2) (by
        simp only [Finset.mem_singleton, forall_eq, Finset.mem_image, Finite.mem_toFinset,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro p hp
        linarith [hcon p hp])
    simp only [Finset.mem_singleton, forall_eq, Finset.mem_image, Finite.mem_toFinset,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hm hm'
    have hkm : k ≤ m := by nlinarith
    obtain ⟨hkK, hmK⟩ := (hC.mem_iff k m hk hkm).2 fun p hp => (hm' p (.inr hp)).le
    have := H k hkK m hmK hkm fun p hp => (hm' p (.inl hp)).le
    have h₁ : Real.log (1 + c) + Real.log (1 + k) < Real.log (1 + m) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_lt_log (by positivity) (by linarith)
    linarith
  · intro H k hk m hm hkm hp
    have hk0 := hC.nonneg k hk
    obtain ⟨p, hpP, hpc⟩ := H k hk0
    have h₁ : m ≤ k * (1 + p.1) + p.2 := by
      rcases hpP with hpP | hpP
      · exact hp p hpP
      · exact (hC.mem_iff k m hk0 hkm).1 ⟨hk, hm⟩ p hpP
    have h₂ : Real.log (1 + m) ≤ Real.log (1 + c) + Real.log (1 + k) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    linarith

/-- The least larger coordinate of a point on the segment from `p` to `q`, when `p` lies below the
diagonal and `q` above it; otherwise the larger coordinate of `p`. -/
def pairValue (p q : ℝ × ℝ) : ℝ :=
  if p.2 < p.1 ∧ q.1 < q.2 then (p.1 * q.2 - p.2 * q.1) / (p.1 - p.2 + (q.2 - q.1))
  else max p.1 p.2

theorem pairValue_self (p : ℝ × ℝ) : pairValue p p = max p.1 p.2 := by
  rw [pairValue, ite_eq_right]
  rintro ⟨h₁, h₂⟩
  linarith

theorem pairValue_nonneg {p q : ℝ × ℝ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) : 0 ≤ pairValue p q := by
  unfold pairValue
  split_ifs with h
  · refine div_nonneg ?_ (by linarith [h.1, h.2])
    have h₁ := mul_nonneg (sub_nonneg.2 h.1.le) hq
    have h₂ := mul_nonneg hp (sub_nonneg.2 h.2.le)
    linarith
  · exact hp.trans (le_max_right _ _)

/-- A family of lines that covers the half-line does so with two of its members, and the two-member
condition is `pairValue p q ≤ c`. -/
theorem forall_exists_line_iff {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    (∀ k, 0 ≤ k → ∃ p ∈ P, p.1 * k + p.2 ≤ c * (k + 1)) ↔
      ∃ p ∈ P, ∃ q ∈ P, pairValue p q ≤ c := by
  constructor
  · intro H
    by_contra! hcon
    have hself : ∀ p ∈ P, p.1 ≤ c → c < p.2 := fun p hp h₁ => by
      have := hcon p hp p hp
      rw [pairValue_self, lt_max_iff] at this
      exact this.resolve_left h₁.not_gt
    -- lines of the first kind work only up to a point, lines of the second kind only after one
    obtain ⟨k, hk, hk'⟩ := Finset.exists_between'
      (s := insert 0 ((hP.subset (sep_subset P fun p => c < p.1 ∧ p.2 ≤ c)).toFinset.image
        fun p => (c - p.2) / (p.1 - c)))
      (t := (hP.subset (sep_subset P fun q => q.1 < c ∧ c < q.2)).toFinset.image
        fun q => (q.2 - c) / (c - q.1)) (by
        simp only [Finset.mem_insert, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq,
          forall_eq_or_imp, forall_exists_index, and_imp]
        refine ⟨by rintro _ q _ h₁ h₂ rfl; exact div_pos (by linarith) (by linarith), ?_⟩
        rintro _ p hp h₁ h₂ rfl _ q hq h₃ h₄ rfl
        have hv := hcon p hp q hq
        rw [pairValue, ite_eq_left ⟨by linarith, by linarith⟩, lt_div_iff₀ (by linarith)] at hv
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        linarith)
    simp only [Finset.mem_insert, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq,
      forall_eq_or_imp, forall_exists_index, and_imp] at hk hk'
    obtain ⟨p, hp, hpk⟩ := H k hk.1.le
    rcases le_or_gt p.1 c with h₁ | h₁
    · have h₂ := hself p hp h₁
      rcases h₁.lt_or_eq with h₃ | h₃
      · have := (lt_div_iff₀ (by linarith)).1 (hk' _ p hp h₃ h₂ rfl)
        linarith
      · rw [h₃] at hpk
        linarith
    · rcases le_or_gt p.2 c with h₂ | h₂
      · have := (div_lt_iff₀ (by linarith)).1 (hk.2 _ p hp h₁ h₂ rfl)
        linarith
      · have := mul_lt_mul_of_pos_right h₁ hk.1
        linarith
  · rintro ⟨p, hp, q, hq, hv⟩ k hk
    unfold pairValue at hv
    split_ifs at hv with h
    · rw [div_le_iff₀ (by linarith [h.1, h.2])] at hv
      by_contra! hcon
      have h₁ := mul_lt_mul_of_pos_left (hcon p hp) (sub_pos.2 h.2)
      have h₂ := mul_lt_mul_of_pos_left (hcon q hq) (sub_pos.2 h.1)
      have h₃ := mul_le_mul_of_nonneg_right hv (show 0 ≤ k + 1 by linarith)
      linarith
    · have h₁ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hv) hk
      exact ⟨p, hp, by linarith [(le_max_right p.1 p.2).trans hv]⟩

/-- **Exact guaranteed errors for `log (1 + m)`.** The factor `1 + c` is guaranteed exactly when
`pairValue p q ≤ c` for two points, each a separated pair or the cap. -/
theorem mem_logError_iff [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) (hC : IsCap K C)
    (hc : 0 ≤ c) : Real.log (1 + c) / 2 ∈ logError l u e J K ↔
      ∃ p ∈ pairPoints l u e ∪ C, ∃ q ∈ pairPoints l u e ∪ C, pairValue p q ≤ c := by
  rw [mem_logError_iff_forall h hJ hC hc,
    forall_exists_line_iff (finite_pairPoints.union hC.finite)]

/-- Guaranteed errors are nonnegative. -/
theorem nonneg_of_mem_logError (h : IsDesign l u e) (hJ : IsFree J) (hC : IsCap K C)
    (hK : K.Nonempty) (hB : B ∈ logError l u e J K) : 0 ≤ B := by
  rw [logError, mem_targetError_iff h hJ hC.nonneg (τ := fun m => Real.log (1 + m))
    fun a ha b _ hab => Real.log_le_log (by linarith [hC.nonneg a ha]) (by linarith)] at hB
  obtain ⟨k, hk⟩ := hK
  have := hB k hk k hk le_rfl fun p hp => by
    have := pairPoints_nonneg h hp
    linarith [mul_nonneg (hC.nonneg k hk) this.1, this.2]
  linarith

/-- Every guaranteed error comes from two points. -/
theorem exists_pairValue_le [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) (hC : IsCap K C)
    (hK : K.Nonempty) (hB : B ∈ logError l u e J K) :
    ∃ p ∈ pairPoints l u e ∪ C, ∃ q ∈ pairPoints l u e ∪ C,
      Real.log (1 + pairValue p q) / 2 ≤ B := by
  have h₀ := nonneg_of_mem_logError h hJ hC hK hB
  have h₁ : 0 ≤ Real.exp (2 * B) - 1 := by linarith [Real.add_one_le_exp (2 * B)]
  have h₂ : Real.log (1 + (Real.exp (2 * B) - 1)) / 2 = B := by
    rw [add_sub_cancel, Real.log_exp]; ring
  rw [← h₂, mem_logError_iff h hJ hC h₁] at hB
  obtain ⟨p, hp, q, hq, hv⟩ := hB
  have hs : ∀ r ∈ pairPoints l u e ∪ C, 0 ≤ r.2 := fun r hr =>
    hr.elim (fun hr => (pairPoints_nonneg h hr).2) (hC.snd r)
  have h₃ := pairValue_nonneg (hs p hp) (hs q hq)
  refine ⟨p, hp, q, hq, ?_⟩
  rw [← h₂]
  linarith [Real.log_le_log (by linarith) (show 1 + pairValue p q ≤ 1 + (Real.exp (2 * B) - 1) by
    linarith)]

/-- **Exact least error for `log (1 + m)`.** For a finite set of samples, with at least one
separated pair or a cap, the least error over all estimators is `log (1 + v) / 2`, where `v` is the
least `pairValue` of two points. -/
theorem isLeast_logError [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) (hC : IsCap K C)
    (hK : K.Nonempty) (hP : (pairPoints l u e ∪ C).Nonempty) :
    ∃ p ∈ pairPoints l u e ∪ C, ∃ q ∈ pairPoints l u e ∪ C,
      (∀ p' ∈ pairPoints l u e ∪ C, ∀ q' ∈ pairPoints l u e ∪ C,
        pairValue p q ≤ pairValue p' q') ∧
      IsLeast (logError l u e J K) (Real.log (1 + pairValue p q) / 2) := by
  have hfin := (finite_pairPoints (l := l) (u := u) (e := e)).union hC.finite
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmin⟩ := exists_min_image _ (fun r => pairValue r.1 r.2)
    (hfin.prod hfin) (hP.prod hP)
  have hmin' : ∀ p' ∈ pairPoints l u e ∪ C, ∀ q' ∈ pairPoints l u e ∪ C,
      pairValue p q ≤ pairValue p' q' := fun p' hp' q' hq' => hmin (p', q') ⟨hp', hq'⟩
  have hs : ∀ r ∈ pairPoints l u e ∪ C, 0 ≤ r.2 := fun r hr =>
    hr.elim (fun hr => (pairPoints_nonneg h hr).2) (hC.snd r)
  have h₀ := pairValue_nonneg (hs p hp) (hs q hq)
  refine ⟨p, hp, q, hq, hmin', (mem_logError_iff h hJ hC h₀).2 ⟨p, hp, q, hq, le_rfl⟩, ?_⟩
  intro B hB
  obtain ⟨p', hp', q', hq', hv⟩ := exists_pairValue_le h hJ hC hK hB
  linarith [Real.log_le_log (by linarith) (show 1 + pairValue p q ≤ 1 + pairValue p' q' by
    linarith [hmin' p' hp' q' hq'])]

/-- **When a guarantee exists without a cap.** Some finite error for `log (1 + m)` is guaranteed
exactly when two samples have disjoint abscissa ranges. -/
theorem logError_nonempty_iff [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) :
    (logError l u e J (Ici 0)).Nonempty ↔ ∃ i j, u j < l i := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨p, hp, -⟩ := exists_pairValue_le h hJ isCap_Ici ⟨0, le_rfl⟩ hB
    rw [union_empty] at hp
    obtain ⟨i, j, hij, -⟩ := hp
    exact ⟨i, j, hij⟩
  · rintro ⟨i, j, hij⟩
    obtain ⟨p, -, q, -, -, hB⟩ := isLeast_logError h hJ isCap_Ici ⟨0, le_rfl⟩
      ⟨_, .inl ⟨i, j, hij, rfl⟩⟩
    exact ⟨_, hB.1⟩

/-- A point below all others in both coordinates bounds every `pairValue` from below. -/
theorem max_le_pairValue {w p q : ℝ × ℝ} (hp : w.1 ≤ p.1 ∧ w.2 ≤ p.2)
    (hq : w.1 ≤ q.1 ∧ w.2 ≤ q.2) : max w.1 w.2 ≤ pairValue p q := by
  unfold pairValue
  split_ifs with h
  · have h₁ := sub_pos.2 h.1
    have h₂ := sub_pos.2 h.2
    rw [le_div_iff₀ (by linarith)]
    rcases max_choice w.1 w.2 with hw | hw <;> rw [hw]
    · linarith [mul_le_mul_of_nonneg_left hp.1 h₂.le, mul_le_mul_of_nonneg_left hq.1 h₁.le]
    · linarith [mul_le_mul_of_nonneg_left hp.2 h₂.le, mul_le_mul_of_nonneg_left hq.2 h₁.le]
  · exact max_le_max hp.1 hp.2

/-- Lower bound from a point below all points of the design. -/
theorem le_of_mem_logError [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) {w : ℝ × ℝ}
    (hw : 0 ≤ w.2) (hdom : ∀ p ∈ pairPoints l u e, w.1 ≤ p.1 ∧ w.2 ≤ p.2)
    (hB : B ∈ logError l u e J (Ici 0)) : Real.log (1 + max w.1 w.2) / 2 ≤ B := by
  obtain ⟨p, hp, q, hq, hv⟩ := exists_pairValue_le h hJ isCap_Ici ⟨0, le_rfl⟩ hB
  rw [union_empty] at hp hq
  linarith [Real.log_le_log (by linarith [le_max_right w.1 w.2])
    (show 1 + max w.1 w.2 ≤ 1 + pairValue p q by
      linarith [max_le_pairValue (hdom p hp) (hdom q hq)])]

/-- **One best pair.** If one separated pair has both the least relative width and the least
relative error, the least error is `log (1 + max width error) / 2`. This covers any two samples. -/
theorem isLeast_logError_of_forall_le [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) {w : ℝ × ℝ}
    (hw : w ∈ pairPoints l u e) (hdom : ∀ p ∈ pairPoints l u e, w.1 ≤ p.1 ∧ w.2 ≤ p.2) :
    IsLeast (logError l u e J (Ici 0)) (Real.log (1 + max w.1 w.2) / 2) := by
  have h₀ := (pairPoints_nonneg h hw).2
  refine ⟨?_, fun B hB => le_of_mem_logError h hJ h₀ hdom hB⟩
  rw [mem_logError_iff h hJ isCap_Ici (h₀.trans (le_max_right _ _))]
  exact ⟨w, .inl hw, w, .inl hw, (pairValue_self w).le⟩

/-- The factor, less one, left open by a pair at `w` when slopes are at most `M`. -/
def cappedValue (M : ℝ) (w : ℝ × ℝ) : ℝ := max w.2 ((w.1 * M + w.2) / (1 + M + w.1 - w.2))

/-- Lower bound below the cap `M`, from a point below all points of the design. -/
theorem le_of_mem_logError_capped [Finite ι] (h : IsDesign l u e) (hJ : IsFree J) {w : ℝ × ℝ}
    (hw₁ : 0 ≤ w.1) (hw₂ : 0 ≤ w.2) (hM : w.2 ≤ M)
    (hdom : ∀ p ∈ pairPoints l u e, w.1 ≤ p.1 ∧ w.2 ≤ p.2)
    (hB : B ∈ logError l u e J (Icc 0 M)) : Real.log (1 + cappedValue M w) / 2 ≤ B := by
  have hC := isCap_Icc (hw₂.trans hM)
  have hne : (Icc 0 M).Nonempty := ⟨0, le_rfl, hw₂.trans hM⟩
  have h₀ := nonneg_of_mem_logError h hJ hC hne hB
  have h₁ : 0 ≤ Real.exp (2 * B) - 1 := by linarith [Real.add_one_le_exp (2 * B)]
  have h₂ : Real.log (1 + (Real.exp (2 * B) - 1)) / 2 = B := by
    rw [add_sub_cancel, Real.log_exp]; ring
  rw [← h₂, mem_logError_iff_forall h hJ hC h₁] at hB
  -- compare every point with `w`, at a slope where `w` and the cap leave the same freedom
  have key : ∀ k, 0 ≤ k → k * (1 + w.1) ≤ M - w.2 →
      w.1 * k + w.2 ≤ (Real.exp (2 * B) - 1) * (k + 1) := by
    intro k hk hkM
    obtain ⟨p, hp | hp, hpk⟩ := hB k hk
    · have := hdom p hp
      linarith [mul_le_mul_of_nonneg_right this.1 hk]
    · rw [mem_singleton_iff.1 hp] at hpk
      simp only at hpk
      linarith
  have h₃ : cappedValue M w ≤ Real.exp (2 * B) - 1 := by
    refine max_le ?_ ?_
    · have := key 0 le_rfl (by linarith)
      linarith
    · have h₄ : (0 : ℝ) < 1 + w.1 := by linarith
      have h₅ := key ((M - w.2) / (1 + w.1)) (div_nonneg (by linarith) h₄.le)
        (div_mul_cancel₀ _ h₄.ne').le
      have h₆ := mul_le_mul_of_nonneg_right h₅ h₄.le
      have h₇ := div_mul_cancel₀ (M - w.2) h₄.ne'
      set k := (M - w.2) / (1 + w.1)
      rw [div_le_iff₀ (by linarith)]
      have h₈ : w.1 * (k * (1 + w.1)) = w.1 * (M - w.2) := by rw [h₇]
      have h₉ : (Real.exp (2 * B) - 1) * (k * (1 + w.1)) =
        (Real.exp (2 * B) - 1) * (M - w.2) := by rw [h₇]
      linarith
  have h₄ : 0 ≤ cappedValue M w := hw₂.trans (le_max_left _ _)
  rw [← h₂]
  linarith [Real.log_le_log (by linarith)
    (show 1 + cappedValue M w ≤ 1 + (Real.exp (2 * B) - 1) by linarith)]

/-- **One best pair below a cap.** With slopes in `[0, M]`, if one separated pair has both the
least relative width and the least relative error `w.2 ≤ M`, the least error is
`log (1 + cappedValue M w) / 2`. -/
theorem isLeast_logError_capped_of_forall_le [Finite ι] (h : IsDesign l u e) (hJ : IsFree J)
    {w : ℝ × ℝ} (hw : w ∈ pairPoints l u e) (hM : w.2 ≤ M)
    (hdom : ∀ p ∈ pairPoints l u e, w.1 ≤ p.1 ∧ w.2 ≤ p.2) :
    IsLeast (logError l u e J (Icc 0 M)) (Real.log (1 + cappedValue M w) / 2) := by
  obtain ⟨h₁, h₂⟩ := pairPoints_nonneg h hw
  refine ⟨?_, fun B hB => le_of_mem_logError_capped h hJ h₁ h₂ hM hdom hB⟩
  rw [mem_logError_iff h hJ (isCap_Icc (h₂.trans hM))
    (show 0 ≤ cappedValue M w from h₂.trans (le_max_left _ _))]
  rcases le_or_gt w.1 w.2 with hle | hlt
  · refine ⟨w, .inl hw, w, .inl hw, ?_⟩
    rw [pairValue_self, max_eq_right hle]
    exact le_max_left _ _
  · refine ⟨w, .inl hw, (-1, M), .inr rfl, ?_⟩
    rw [pairValue, ite_eq_left ⟨hlt, by simp only; linarith⟩]
    refine le_of_eq_of_le ?_ (le_max_right _ _)
    simp only
    congr 1 <;> ring

/-- **Three samples suffice.** For `log (1 + m)`, with or without a cap, some three samples
guarantee whatever the whole finite set guarantees. Two need not. -/
theorem three_samples_suffice [Finite ι] [Nonempty ι] (h : IsDesign l u e) (hJ : IsFree J)
    (hC : IsCap K C) (hc : 0 ≤ c) (hB : Real.log (1 + c) / 2 ∈ logError l u e J K) :
    ∃ f : Fin 3 → ι, Real.log (1 + c) / 2 ∈ logError (l ∘ f) (u ∘ f) (e ∘ f) J K := by
  suffices H : ∃ f : Fin 3 → ι, ∀ k, 0 ≤ k →
      ∃ p ∈ pairPoints (l ∘ f) (u ∘ f) (e ∘ f) ∪ C, p.1 * k + p.2 ≤ c * (k + 1) by
    obtain ⟨f, hf⟩ := H
    exact ⟨f, (mem_logError_iff_forall (h.comp f) hJ hC hc).2 hf⟩
  obtain ⟨p, hp, q, hq, hv⟩ := (mem_logError_iff h hJ hC hc).1 hB
  -- if the two points only involve the samples of one `f`, we are done
  have two : ∀ f : Fin 3 → ι, p ∈ pairPoints (l ∘ f) (u ∘ f) (e ∘ f) ∪ C →
      q ∈ pairPoints (l ∘ f) (u ∘ f) (e ∘ f) ∪ C → ∃ f : Fin 3 → ι, ∀ k, 0 ≤ k →
      ∃ p ∈ pairPoints (l ∘ f) (u ∘ f) (e ∘ f) ∪ C, p.1 * k + p.2 ≤ c * (k + 1) :=
    fun f hp hq => ⟨f, (forall_exists_line_iff (finite_pairPoints.union hC.finite)).2
      ⟨p, hp, q, hq, hv⟩⟩
  rcases hp with ⟨i, j, hij, hpe⟩ | hp
  swap
  · rcases hq with ⟨i, j, hij, hqe⟩ | hq
    · exact two ![i, j, j] (.inr hp) (.inl ⟨0, 1, hij, hqe⟩)
    · exact two (fun _ => Classical.arbitrary ι) (.inr hp) (.inr hq)
  rcases hq with ⟨i', j', hij', hqe⟩ | hq
  swap
  · exact two ![i, j, j] (.inl ⟨0, 1, hij, hpe⟩) (.inr hq)
  by_cases hp₁ : max p.1 p.2 ≤ c
  · refine ⟨![i, j, j], fun k hk => ⟨p, .inl ⟨0, 1, hij, hpe⟩, ?_⟩⟩
    linarith [mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hp₁) hk,
      (le_max_right _ _).trans hp₁]
  by_cases hq₁ : max q.1 q.2 ≤ c
  · refine ⟨![i', j', j'], fun k hk => ⟨q, .inl ⟨0, 1, hij', hqe⟩, ?_⟩⟩
    linarith [mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hq₁) hk,
      (le_max_right _ _).trans hq₁]
  unfold pairValue at hv
  split_ifs at hv with hx
  swap
  · exact absurd hv hp₁
  obtain ⟨hx₁, hx₂⟩ := hx
  rw [max_eq_left hx₁.le, not_le] at hp₁
  rw [max_eq_right hx₂.le, not_le] at hq₁
  rw [div_le_iff₀ (by linarith)] at hv
  have hp₂ : p.2 < c := by
    by_contra! hcon
    have h₁ := mul_lt_mul_of_pos_left hq₁ (sub_pos.2 hx₁)
    have h₂ := mul_le_mul_of_nonneg_left hcon (sub_pos.2 hx₂).le
    linarith
  have hq₂ : q.1 < c := by
    by_contra! hcon
    have h₁ := mul_lt_mul_of_pos_left hp₁ (sub_pos.2 hx₂)
    have h₂ := mul_le_mul_of_nonneg_left hcon (sub_pos.2 hx₁).le
    linarith
  -- the slope `k` up to which the pair `p` works; there the pair `q` works too
  set k := (c - p.2) / (p.1 - c)
  have hk₀ : 0 < k := div_pos (by linarith) (by linarith)
  have hpk : p.1 * k + p.2 = c * (k + 1) := by
    have : k * (p.1 - c) = c - p.2 := div_mul_cancel₀ _ (by linarith)
    linarith
  have hqk : q.1 * k + q.2 ≤ c * (k + 1) := by
    refine le_of_mul_le_mul_right (?_ : _ ≤ c * (k + 1) * (p.1 - c)) (by linarith)
    have : k * (p.1 - c) = c - p.2 := div_mul_cancel₀ _ (by linarith)
    have h₁ : q.1 * (k * (p.1 - c)) = q.1 * (c - p.2) := by rw [this]
    have h₂ : c * (k * (p.1 - c)) = c * (c - p.2) := by rw [this]
    linarith
  -- the slack of a pair at `k` adds up along pairs
  let D : ι → ι → ℝ := fun a b =>
    ((1 + c) * (1 + k) - 1) * (l a - u b) - k * (u a - l b) - 2 * (e a + e b)
  have hD : ∀ a b, u b < l a → (0 ≤ D a b ↔
      (pairPoint l u e a b).1 * k + (pairPoint l u e a b).2 ≤ c * (k + 1)) := fun a b hab => by
    have := pair_iff (l := l) (u := u) (e := e) hab (k := k) (m := (1 + c) * (1 + k) - 1)
    simp only [D]
    constructor
    · intro h'
      by_contra! hcon
      have h₁ := mul_lt_mul_of_pos_right hcon (sub_pos.2 hab)
      have h₂ : ((pairPoint l u e a b).1 * k + (pairPoint l u e a b).2) * (l a - u b) =
          k * (u a - l a + (u b - l b)) + 2 * (e a + e b) := by
        have : l a - u b ≠ 0 := by linarith
        simp only [pairPoint]; field_simp
      linarith
    · intro h'
      have h₁ := mul_le_mul_of_nonneg_right h' (sub_pos.2 hab).le
      have h₂ : ((pairPoint l u e a b).1 * k + (pairPoint l u e a b).2) * (l a - u b) =
          k * (u a - l a + (u b - l b)) + 2 * (e a + e b) := by
        have : l a - u b ≠ 0 := by linarith
        simp only [pairPoint]; field_simp
      linarith
  have hD' : ∀ a b, l a ≤ u b → D a b ≤ 0 := fun a b hab => by
    have h₁ := mul_nonneg hc (show 0 ≤ 1 + k by linarith)
    have h₂ := mul_nonneg h₁ (sub_nonneg.2 hab)
    have h₃ := mul_nonneg hk₀.le (show 0 ≤ (u a - l b) - (l a - u b) by
      linarith [h.le a, h.le b])
    simp only [D]
    linarith [h.err a, h.err b]
  have hsum : 0 ≤ D i j' + D i' j := by
    have h₁ := (hD i j hij).2 (hpe ▸ hpk.le)
    have h₂ := (hD i' j' hij').2 (hqe ▸ hqk)
    simp only [D] at h₁ h₂ ⊢
    linarith
  -- a mixed pair that is separated and still works at `k` replaces one of the two pairs
  have key : ∀ s : ℝ × ℝ, s.1 * k + s.2 ≤ c * (k + 1) →
      (∀ k', 0 ≤ k' → ∃ r ∈ ({p, s} : Set (ℝ × ℝ)), r.1 * k' + r.2 ≤ c * (k' + 1)) ∨
      (∀ k', 0 ≤ k' → ∃ r ∈ ({q, s} : Set (ℝ × ℝ)), r.1 * k' + r.2 ≤ c * (k' + 1)) := by
    intro s hs
    rcases le_total s.1 c with h₁ | h₁
    · refine .inl fun k' _ => ?_
      rcases le_total k' k with hk' | hk'
      · exact ⟨p, by simp, by linarith [mul_nonneg (sub_nonneg.2 hp₁.le) (sub_nonneg.2 hk')]⟩
      · exact ⟨s, by simp, by linarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hk')]⟩
    · refine .inr fun k' _ => ?_
      rcases le_total k' k with hk' | hk'
      · exact ⟨s, by simp, by linarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hk')]⟩
      · exact ⟨q, by simp, by linarith [mul_nonneg (sub_nonneg.2 hq₂.le) (sub_nonneg.2 hk')]⟩
  have finish : ∀ a b, u b < l a → 0 ≤ D a b → ∀ f g : Fin 3 → ι,
      ({p, pairPoint l u e a b} : Set (ℝ × ℝ)) ⊆ pairPoints (l ∘ f) (u ∘ f) (e ∘ f) →
      ({q, pairPoint l u e a b} : Set (ℝ × ℝ)) ⊆ pairPoints (l ∘ g) (u ∘ g) (e ∘ g) →
      ∃ f : Fin 3 → ι, ∀ k, 0 ≤ k →
        ∃ p ∈ pairPoints (l ∘ f) (u ∘ f) (e ∘ f) ∪ C, p.1 * k + p.2 ≤ c * (k + 1) := by
    intro a b hab h₀ f g hf hg
    rcases key _ ((hD a b hab).1 h₀) with H | H
    · exact ⟨f, fun k' hk' => (H k' hk').imp fun r hr => ⟨.inl (hf hr.1), hr.2⟩⟩
    · exact ⟨g, fun k' hk' => (H k' hk').imp fun r hr => ⟨.inl (hg hr.1), hr.2⟩⟩
  rcases lt_or_ge (u j') (l i) with h₁ | h₁
  · by_cases h₂ : 0 ≤ D i j'
    · exact finish i j' h₁ h₂ ![i, j, j'] ![i', j', i]
        (pair_subset ⟨0, 1, hij, hpe⟩ ⟨0, 2, h₁, rfl⟩)
        (pair_subset ⟨0, 1, hij', hqe⟩ ⟨2, 1, h₁, rfl⟩)
    · have h₃ : 0 < D i' j := by linarith
      have h₄ : u j < l i' := by
        by_contra! hcon
        linarith [hD' i' j hcon]
      exact finish i' j h₄ h₃.le ![i, j, i'] ![i', j', j]
        (pair_subset ⟨0, 1, hij, hpe⟩ ⟨2, 1, h₄, rfl⟩)
        (pair_subset ⟨0, 1, hij', hqe⟩ ⟨0, 2, h₄, rfl⟩)
  · have h₄ : u j < l i' := by linarith
    have h₃ : 0 ≤ D i' j := by linarith [hD' i j' h₁]
    exact finish i' j h₄ h₃ ![i, j, i'] ![i', j', j]
      (pair_subset ⟨0, 1, hij, hpe⟩ ⟨2, 1, h₄, rfl⟩)
      (pair_subset ⟨0, 1, hij', hqe⟩ ⟨0, 2, h₄, rfl⟩)

end

end FormalChem.Foundations.UncertainPointSlopeRecovery
