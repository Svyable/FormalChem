module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Spacing after arbitrary deletions

For a design with repeated settings, ask how far apart two surviving settings can be
guaranteed to be after any `2 * k` deletions. A half-open interval of length `d` can
contain at most `n - 2 * k - 1` settings if the guaranteed separation is `d`.
Packing such intervals gives the exact bound, even for unsorted designs.
Blocks of repeated settings attain it.

## Physical Scope
- The coordinates are scalar settings with known bounds. Repeated settings are allowed.
- Deletions are deterministic and are counted by index, so repeated runs count separately.
- No response law, units, or distribution of measurement errors is assumed.
- Attainment uses a continuous interval of available settings.
- A restricted set of admissible settings still obeys the upper bound.
-/

@[expose] public section

namespace FormalChem.Foundations.RobustSpacing

variable {n k : ℕ} {L H d : ℝ} {x : Fin n → ℝ}

/-- After deleting any `2 * k` indices or fewer, two surviving settings span at least `d`. -/
def Spaced (x : Fin n → ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ∀ E : Finset (Fin n), E.card ≤ 2 * k → ∃ i ∉ E, ∃ j ∉ E, d ≤ x j - x i

/-- Positive guaranteed spacing requires at least two surviving indices. -/
theorem Spaced.lt_runs (hs : Spaced x k d) (hd : 0 < d) : 2 * k + 1 < n := by
  obtain ⟨a, _, _⟩ := hs ∅ (by simp)
  by_contra hn
  have hc : ({a}ᶜ : Finset (Fin n)).card ≤ 2 * k := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := hs _ hc
  have hi' : i = a := by simpa using hi
  have hj' : j = a := by simpa using hj
  rw [hi', hj', sub_self] at hij
  exact hd.not_ge hij

/-- Retaining the full span requires and suffices to have more than the entire deletion
budget at each endpoint. The statement also applies to discrete sets of available settings. -/
theorem spaced_full_iff (hx : ∀ i, L ≤ x i ∧ x i ≤ H) :
    Spaced x k (H - L) ↔
      2 * k < (Finset.univ.filter fun i => x i = L).card ∧
      2 * k < (Finset.univ.filter fun i => x i = H).card := by
  constructor
  · intro hs
    constructor
    · by_contra h
      obtain ⟨i, hi, j, _, hij⟩ := hs _ (le_of_not_gt h)
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith [(hx i).1, (hx j).2]⟩)
    · by_contra h
      obtain ⟨i, _, j, hj, hij⟩ := hs _ (le_of_not_gt h)
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith [(hx i).1, (hx j).2]⟩)
  · rintro ⟨hL, hH⟩ E hE
    obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hE.trans_lt hL)
    obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hE.trans_lt hH)
    refine ⟨i, hi', j, hj', ?_⟩
    rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

/-- Number of gaps between the blocks in the optimal replicated design. -/
def steps (n k : ℕ) : ℕ := (n - 1) / (n - 2 * k - 1)

/-- At least one gap is required when at least two runs must survive. -/
theorem steps_pos (hn : 2 * k + 1 < n) : 0 < steps n k := by
  unfold steps
  exact Nat.div_pos (by omega) (by omega)

/-- Two endpoint blocks suffice exactly at and above this replication threshold. -/
theorem steps_eq_one_iff (hn : 2 * k + 1 < n) : steps n k = 1 ↔ 4 * k + 2 ≤ n := by
  have hp := steps_pos hn
  have hh : 0 < n - 2 * k - 1 := by omega
  have he : steps n k < 2 ↔ n - 1 < 2 * (n - 2 * k - 1) := Nat.div_lt_iff_lt_mul hh
  omega

/-- No set of indices with all settings in one half-open interval of width `d`
can contain all the required survivors. -/
theorem Spaced.card_le (hs : Spaced x k d) (S : Finset (Fin n)) {a : ℝ}
    (hS : ∀ i ∈ S, a ≤ x i ∧ x i < a + d) : S.card ≤ n - 2 * k - 1 := by
  by_contra h
  have hc : Sᶜ.card ≤ 2 * k := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := hs Sᶜ hc
  have hi' : i ∈ S := by simpa using hi
  have hj' : j ∈ S := by simpa using hj
  linarith [(hS i hi').1, (hS j hj').2]

/-- Counting successive half-open bins gives a prefix bound without sorting the design. -/
theorem Spaced.count_lt (hs : Spaced x k d) (hx : ∀ i, L ≤ x i) (t : ℕ) :
    (Finset.univ.filter fun i => x i < L + t * d).card ≤ t * (n - 2 * k - 1) := by
  induction t with
  | zero => simp [fun i => not_lt.mpr (hx i)]
  | succ t ih =>
    let a := L + t * d
    let S := Finset.univ.filter fun i => a ≤ x i ∧ x i < a + d
    have hS : S.card ≤ n - 2 * k - 1 :=
      hs.card_le S (a := a) fun _ hi => (Finset.mem_filter.mp hi).2
    have hsub : (Finset.univ.filter fun i => x i < L + (↑(t + 1 : ℕ) : ℝ) * d) ⊆
        (Finset.univ.filter fun i => x i < a) ∪ S := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hi'
      rcases lt_or_ge (x i) a with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, by unfold a; linarith⟩)
    rw [Nat.succ_mul]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ih hS))

/-- Upper bound on the guaranteed spacing for any design, in any order. -/
theorem Spaced.bound (hs : Spaced x k d) (hn : 2 * k + 1 < n)
    (hx : ∀ i, L ≤ x i ∧ x i ≤ H) : (steps n k : ℝ) * d ≤ H - L := by
  by_contra h
  have hg : H < L + (steps n k : ℝ) * d := by linarith
  have hcount := hs.count_lt (fun i => (hx i).1) (steps n k)
  have hall : ∀ i, x i < L + (steps n k : ℝ) * d := fun i => (hx i).2.trans_lt hg
  rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_fin] at hcount
  have hu : steps n k * (n - 2 * k - 1) ≤ n - 1 := Nat.div_mul_le_self _ _
  omega

/-- Equally spaced settings repeated in blocks of size `n - 2 * k - 1`,
with the final block possibly shorter. -/
noncomputable def replicated (n k : ℕ) (L d : ℝ) (i : Fin n) : ℝ :=
  L + ((i.val / (n - 2 * k - 1) : ℕ) : ℝ) * d

/-- The replicated design lies within the specified interval whenever the gaps fit. -/
theorem replicated_bounds (hd : 0 ≤ d) (hbound : (steps n k : ℝ) * d ≤ H - L)
    (i : Fin n) : L ≤ replicated n k L d i ∧ replicated n k L d i ≤ H := by
  have hi : i.val / (n - 2 * k - 1) ≤ steps n k :=
    Nat.div_le_div_right (show i.val ≤ n - 1 by omega)
  unfold replicated
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd)
  · have hle := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hi) hd
    linarith

/-- Any surviving set larger than a block meets two distinct blocks. -/
theorem exists_block_pair (hn : 2 * k + 1 < n) {E : Finset (Fin n)} (hE : E.card ≤ 2 * k) :
    ∃ i ∉ E, ∃ j ∉ E, i.val / (n - 2 * k - 1) < j.val / (n - 2 * k - 1) := by
  let h := n - 2 * k - 1
  have hh : 0 < h := by unfold h; omega
  have hc : (Finset.range h).card < Eᶜ.card := by
    rw [Finset.card_range, Finset.card_compl, Fintype.card_fin]
    unfold h
    omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := fun i : Fin n => i.val % h)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i.val hh))
  have hi' := Finset.mem_compl.mp hi
  have hj' := Finset.mem_compl.mp hj
  change i.val % h = j.val % h at heq
  rcases lt_trichotomy (i.val / h) (j.val / h) with hlt | he | hgt
  · exact ⟨i, hi', j, hj', hlt⟩
  · exfalso
    apply hne
    apply Fin.ext
    have hi'' := Nat.mod_add_div i.val h
    rw [heq, he, Nat.mod_add_div] at hi''
    exact hi''.symm
  · exact ⟨j, hj', i, hi', hgt⟩

/-- The replicated design preserves the requested spacing after arbitrary deletions. -/
theorem replicated_spaced (hn : 2 * k + 1 < n) (hd : 0 ≤ d) :
    Spaced (replicated n k L d) k d := by
  intro E hE
  obtain ⟨i, hi, j, hj, hij⟩ := exists_block_pair hn hE
  refine ⟨i, hi, j, hj, ?_⟩
  have hg := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hij)
  rw [Nat.cast_succ] at hg
  have hm := mul_le_mul_of_nonneg_right hg hd
  rw [add_mul, one_mul] at hm
  unfold replicated
  linarith

/-- Exact design criterion for a prescribed guaranteed spacing and deletion budget. -/
theorem exists_spaced_iff (hn : 2 * k + 1 < n) (hd : 0 ≤ d) :
    (∃ x : Fin n → ℝ, (∀ i, L ≤ x i ∧ x i ≤ H) ∧ Spaced x k d) ↔
      (steps n k : ℝ) * d ≤ H - L := by
  constructor
  · rintro ⟨x, hx, hs⟩
    exact hs.bound hn hx
  · intro hb
    exact ⟨replicated n k L d, replicated_bounds hd hb, replicated_spaced hn hd⟩

/-- An optimal design attains this exact spacing. -/
theorem isGreatest_spacing (hn : 2 * k + 1 < n) (hLH : L ≤ H) :
    IsGreatest {d : ℝ | ∃ x : Fin n → ℝ, (∀ i, L ≤ x i ∧ x i ≤ H) ∧ Spaced x k d}
      ((H - L) / steps n k) := by
  have hq : 0 < (steps n k : ℝ) := Nat.cast_pos.mpr (steps_pos hn)
  constructor
  · apply (exists_spaced_iff hn (div_nonneg (sub_nonneg.mpr hLH) hq.le)).mpr
    rw [mul_div_cancel₀ _ hq.ne']
  · rintro d ⟨x, hx, hs⟩
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    exact hs.bound hn hx

/-- The exact threshold to keep the full span in a nondegenerate interval. -/
theorem exists_full_iff (hLH : L < H) :
    (∃ x : Fin n → ℝ, (∀ i, L ≤ x i ∧ x i ≤ H) ∧ Spaced x k (H - L)) ↔
      4 * k + 2 ≤ n := by
  have hpos := sub_pos.mpr hLH
  constructor
  · rintro ⟨x, hx, hs⟩
    have hn := hs.lt_runs hpos
    have hq : (steps n k : ℝ) ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hpos).mp
      rw [one_mul]
      exact hs.bound hn hx
    apply (steps_eq_one_iff hn).mp
    have hp := steps_pos hn
    have hq' : steps n k ≤ 1 := by simpa using hq
    omega
  · intro hr
    have hn : 2 * k + 1 < n := by omega
    apply (exists_spaced_iff hn hpos.le).mpr
    rw [(steps_eq_one_iff hn).mpr hr, Nat.cast_one, one_mul]

end FormalChem.Foundations.RobustSpacing
