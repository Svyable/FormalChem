module

public import Std

/-!
# Locating one shifted calibration standard from capped binary readings

A panel has a reference response for each standard. The instrument only
reports whether a pooled sum differs from the sum of its references.
Each round has a specified cap on how many distinct labels can be read
together. This is the single-defect group testing model. We give an
executable decision tree and a matching converse for arbitrary cap schedules.

## ModelAssumptions

* Quantities are exact signed counts on a common calibrated signal scale.
* Contributions add without interactions, saturation or measurement error.
* At most one standard has shifted. Its signed displacement must be nonzero.
* The clean panel can be included as an additional hypothesis. Repeated
  readings across rounds are allowed and leave the responses unchanged.
* There is no claim about dilution, detection limits or any particular
  instrument. A zero displacement or cancellation between shifts invalidates
  the membership inference.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.PooledCalibration

variable {α : Type} [DecidableEq α]

/-- Difference between the observed and reference sums. -/
def residual (base shift : α → Int) (fault : Option α) (pool : List α) : Int :=
  (pool.map fun i => base i + if fault = some i then shift i else 0).sum -
    (pool.map base).sum

/-- Only the equality test is released to the decision tree. -/
def changed (base shift : α → Int) (fault : Option α) (pool : List α) : Bool :=
  decide (residual base shift fault pool ≠ 0)

theorem residual_single (base shift : α → Int) (i : α) (pool : List α)
    (hp : pool.Nodup) :
    residual base shift (some i) pool = if i ∈ pool then shift i else 0 := by
  induction pool with
  | nil => simp [residual]
  | cons j js ih =>
    obtain ⟨hne, tail⟩ := List.nodup_cons.mp hp
    have h := ih tail
    unfold residual at h ⊢
    by_cases e : i = j
    · subst j
      simp [hne] at h ⊢
      omega
    · simp [e] at h ⊢
      omega

theorem changed_single (base shift : α → Int) (i : α) (hi : shift i ≠ 0)
    (pool : List α) (hp : pool.Nodup) :
    changed base shift (some i) pool = decide (i ∈ pool) := by
  by_cases h : i ∈ pool <;> simp [changed, residual_single base shift i pool hp, h, hi]

theorem changed_clean (base shift : α → Int) (pool : List α) :
    changed base shift none pool = false := by
  simp [changed, residual]

/-- The positive branch can contain at most the current cap and must also
fit in the capacity of the remaining rounds. -/
def capacity : List Nat → Nat
  | [] => 1
  | k :: rest => capacity rest + min k (capacity rest)

/-- An adjacent larger cap is at least as useful in the earlier round. -/
theorem larger_first (a b : Nat) (h : a ≤ b) (rest : List Nat) :
    capacity (a :: b :: rest) ≤ capacity (b :: a :: rest) := by
  simp only [capacity]
  omega

theorem capacity_positive (cs : List Nat) : 0 < capacity cs := by
  induction cs with
  | nil => decide
  | cons k rest ih => rw [capacity]; omega

private theorem clipped (d k : Nat) :
    min k (capacity (List.replicate d k)) = min k (2 ^ d) := by
  induction d with
  | zero => simp [capacity]
  | succ d ih =>
    rw [List.replicate_succ, capacity, Nat.pow_succ]
    omega

/-- Closed summation formula for a constant pool cap, including zero. -/
theorem constant_capacity (d k : Nat) :
    capacity (List.replicate d k) =
      1 + ((List.range d).map fun j => min k (2 ^ j)).sum := by
  induction d with
  | zero => simp [capacity]
  | succ d ih =>
    rw [List.replicate_succ, capacity, clipped, ih, List.range_succ,
      List.map_append, List.sum_append]
    simp [Nat.add_assoc]

/-- Each internal node must meet its round's cap, on both possible histories.
Empty pools allow padding a shorter strategy. -/
inductive Plan (α : Type) : List Nat → Type where
  | report (result : Option α) : Plan α []
  | ask {k : Nat} {rest : List Nat} (pool : List α) (distinct : pool.Nodup)
      (bounded : pool.length ≤ k) (yes no : Plan α rest) : Plan α (k :: rest)

variable {caps : List Nat}

/-- Evaluate a policy against a binary readout. -/
def run (readout : List α → Bool) : {cs : List Nat} → Plan α cs → Option α
  | _, .report result => result
  | _, .ask pool _ _ yes no =>
    if readout pool then run readout yes else run readout no

/-- The candidate labels are distinct. The clean case, when required,
must lead to an explicit report of no shift. -/
def Locates (base shift : α → Int) (candidates : List α) (clean : Bool)
    (plan : Plan α caps) : Prop :=
  (∀ i ∈ candidates, run (changed base shift (some i)) plan = some i) ∧
    (clean = true → run (changed base shift none) plan = none)

/-- Test a prefix no larger than one continuation can resolve. The labels
can be in any order. This policy needs neither the offsets nor their signs. -/
def design : (cs : List Nat) → (xs : List α) → xs.Nodup → Plan α cs
  | [], xs, _ => .report xs.head?
  | k :: rest, xs, hx =>
    let n := min k (capacity rest)
    .ask (xs.take n) ((List.take_sublist n xs).nodup hx)
      (by rw [List.length_take]; dsimp [n]; omega)
      (design rest (xs.take n) ((List.take_sublist n xs).nodup hx))
      (design rest (xs.drop n) ((List.drop_sublist n xs).nodup hx))

omit [DecidableEq α] in
private theorem filter_count (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

variable {base shift : α → Int} {xs : List α} {clean : Bool}

/-- Necessity allows arbitrary adaptive pools, even labels outside the
candidate list. Only candidate shifts must be nonzero. -/
theorem capacity_bound (plan : Plan α caps) (hx : xs.Nodup)
    (hs : ∀ i ∈ xs, shift i ≠ 0) (hit : Locates base shift xs clean plan) :
    xs.length + clean.toNat ≤ capacity caps := by
  induction plan generalizing xs clean with
  | report result =>
    obtain ⟨found, blank⟩ := hit
    simp only [run] at found blank
    cases xs with
    | nil => cases clean <;> simp [capacity]
    | cons i tail =>
      have hi := found i (by simp)
      cases tail with
      | nil =>
        cases clean
        · simp [capacity]
        · exact False.elim (by rw [blank rfl] at hi; contradiction)
      | cons j js =>
        have hj := found j (by simp)
        have ne := (List.nodup_cons.mp hx).1
        exact False.elim (ne (by simp [Option.some.inj (hi.symm.trans hj)]))
  | @ask k rest pool hp hk yes no iy ino =>
    let p := fun i => decide (i ∈ pool)
    let inside := xs.filter p
    let outside := xs.filter fun i => !(p i)
    have inner (i : α) : i ∈ inside ↔ i ∈ xs ∧ i ∈ pool := by simp [inside, p]
    have outer (i : α) : i ∈ outside ↔ i ∈ xs ∧ i ∉ pool := by simp [outside, p]
    have ni : inside.Nodup := List.filter_sublist.nodup hx
    have nout : outside.Nodup := List.filter_sublist.nodup hx
    have small : inside.length ≤ k :=
      Nat.le_trans (ni.length_le_of_subset (fun i h => ((inner i).mp h).2)) hk
    have left : Locates base shift inside false yes := by
      refine ⟨fun i hi => ?_, by simp⟩
      obtain ⟨mem, pos⟩ := (inner i).mp hi
      simpa [run, changed_single base shift i (hs i mem) pool hp, pos] using hit.1 i mem
    have right : Locates base shift outside clean no := by
      constructor
      · intro i hi
        obtain ⟨mem, neg⟩ := (outer i).mp hi
        simpa [run, changed_single base shift i (hs i mem) pool hp, neg] using hit.1 i mem
      · intro h
        simpa [run, changed_clean] using hit.2 h
    have li := iy ni (fun i hi => hs i ((inner i).mp hi).1) left
    have lo := ino nout (fun i hi => hs i ((outer i).mp hi).1) right
    have len : inside.length + outside.length = xs.length := filter_count xs p
    rw [capacity]
    simp only [Bool.toNat_false, Nat.add_zero] at li
    omega

/-- Sufficiency by a concrete tree, with a possible clean panel travelling
only down the negative branches. -/
theorem design_correct (hx : xs.Nodup) (hs : ∀ i ∈ xs, shift i ≠ 0)
    (budget : xs.length + clean.toNat ≤ capacity caps) :
    Locates base shift xs clean (design caps xs hx) := by
  induction caps generalizing xs clean with
  | nil =>
    cases xs with
    | nil => simp [Locates, design, run]
    | cons i tail =>
      simp only [List.length_cons, capacity] at budget
      have ht : tail = [] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      cases clean
      · simp [Locates, design, run]
      · simp at budget
  | cons k rest ih =>
    let n := min k (capacity rest)
    have nt := (List.take_sublist n xs).nodup hx
    have nd := (List.drop_sublist n xs).nodup hx
    have left : Locates base shift (xs.take n) false (design rest (xs.take n) nt) :=
      ih nt (fun i hi => hs i (List.mem_of_mem_take hi))
        (by simp only [List.length_take, Bool.toNat_false, n]; omega)
    have spare : clean.toNat ≤ capacity rest := by
      have h := capacity_positive rest
      cases clean <;> simp <;> omega
    have right : Locates base shift (xs.drop n) clean (design rest (xs.drop n) nd) :=
      ih nd (fun i hi => hs i (List.mem_of_mem_drop hi))
        (by rw [List.length_drop]; rw [capacity] at budget; dsimp [n]; omega)
    rw [design]
    constructor
    · intro i hi
      rw [run, changed_single base shift i (hs i hi) _ nt]
      by_cases pos : i ∈ xs.take n
      · simpa only [decide_eq_true pos, ite_true] using left.1 i pos
      · have hd : i ∈ xs.drop n := by
          rw [← List.take_append_drop n xs] at hi
          exact (List.mem_append.mp hi).resolve_left pos
        simpa only [decide_eq_false pos, Bool.false_eq_true, ite_false] using right.1 i hd
    · intro h
      rw [run, changed_clean]
      exact right.2 h

/-- Exact capacity for a prescribed sequence of pool caps. Counting the
clean panel consumes one place, regardless of the number of rounds. -/
theorem locates_iff (caps : List Nat) (base : α → Int) (clean : Bool) (hx : xs.Nodup)
    (hs : ∀ i ∈ xs, shift i ≠ 0) :
    (∃ plan : Plan α caps, Locates base shift xs clean plan) ↔
      xs.length + clean.toNat ≤ capacity caps :=
  ⟨fun ⟨plan, success⟩ => capacity_bound plan hx hs success,
    fun h => ⟨design caps xs hx, design_correct hx hs h⟩⟩

private theorem silent (base shift : α → Int) (i : α) (hi : shift i = 0)
    (plan : Plan α caps) :
    run (changed base shift (some i)) plan = run (changed base shift none) plan := by
  induction plan with
  | report => rfl
  | ask pool hp _ _ _ _ ih =>
    have eq : changed base shift (some i) pool = false := by
      simp [changed, residual_single base shift i pool hp, hi]
    rw [run, run, eq, changed_clean]
    exact ih

/-- With the clean panel included, every candidate displacement must be
detectable. This condition and the numerical bound are jointly sufficient. -/
theorem clean_locates_iff (caps : List Nat) (base shift : α → Int) (hx : xs.Nodup) :
    (∃ plan : Plan α caps, Locates base shift xs true plan) ↔
      (∀ i ∈ xs, shift i ≠ 0) ∧ xs.length < capacity caps := by
  constructor
  · rintro ⟨plan, h⟩
    have hs : ∀ i ∈ xs, shift i ≠ 0 := by
      intro i hi hz
      have e := silent base shift i hz plan
      rw [h.1 i hi, h.2 rfl] at e
      contradiction
    exact ⟨hs, capacity_bound plan hx hs h⟩
  · rintro ⟨hs, bound⟩
    exact (locates_iff caps base true hx hs).mpr bound

/-- Eight readings capped at seventeen distinguish 82 single shifts and
a clean panel. Lowering the cap by one or using one fewer reading fails. -/
theorem panel82 :
    let feasible (d k : Nat) := ∃ plan : Plan Nat (List.replicate d k),
      Locates (fun _ => 0) (fun _ => 1) (List.range 82) true plan
    feasible 8 17 ∧ ¬ feasible 8 16 ∧ ¬ feasible 7 17 := by
  have h (d k : Nat) := locates_iff (List.replicate d k) (fun _ : Nat => 0) true
    (List.nodup_range (n := 82)) (shift := fun _ => 1) (by simp)
  dsimp only
  rw [h, h, h, List.length_range]
  decide +kernel

end FormalChem.AnalyticalChemistry.PooledCalibration
