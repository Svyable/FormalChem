module

public import FormalChem.Foundations.WorstCaseRecovery
public import Mathlib.Data.Finset.Card

/-!
# Unknown bad readings and known erasures

Two states can produce the same corrupted record exactly when some clean records coincide
off the union of two allowed sets. Scalar worst-case recovery eliminates the estimator.

## Physical Scope
- The clean record relation can include coupled uncertainty and feasibility conditions.
- A bad reading may take any value of its usual type. Its location is unknown.
- Loss is absolute error in a real target. There is no claim for general vector loss.
-/

@[expose] public section

namespace FormalChem.Foundations.OutlierRecovery

open WorstCaseRecovery

variable {Θ ι Z : Type*} {R : Θ → (ι → Z) → Prop} {τ : Θ → ℝ} {B : ℝ}
  {F : Finset ι → Prop} {k : ℕ}

/-- The record agrees with a clean record outside some allowed set of bad indices. -/
def corrupted (R : Θ → (ι → Z) → Prop) (F : Finset ι → Prop) (θ : Θ) (z : ι → Z) : Prop :=
  ∃ u, R θ u ∧ ∃ S, F S ∧ ∀ i ∉ S, z i = u i

/-- The uniform count budget for bad readings. -/
def atMost (k : ℕ) (S : Finset ι) : Prop := S.card ≤ k

/-- Exact two-pattern test, including restrictions such as contiguous runs of bad readings. -/
theorem mem_corrupted_iff [DecidableEq ι] :
    B ∈ recoveryError (corrupted R F) τ ↔
      ∀ θ θ' u v S T, R θ u → R θ' v → F S → F T →
        (∀ i ∉ S ∪ T, u i = v i) → τ θ' - τ θ ≤ 2 * B := by
  rw [mem_recoveryError_iff]
  constructor
  · intro h θ θ' u v S T hu hv hS hT huv
    refine h θ θ' (fun i => if i ∈ S then v i else u i)
      ⟨u, hu, S, hS, fun i hi => by simp [hi]⟩ ⟨v, hv, T, hT, ?_⟩
    intro i hi
    change (if i ∈ S then v i else u i) = v i
    split
    · rfl
    · next hs => exact huv i (by simp [hs, hi])
  · rintro h θ θ' z ⟨u, hu, S, hS, huz⟩ ⟨v, hv, T, hT, hvz⟩
    refine h θ θ' u v S T hu hv hS hT fun i hi => ?_
    simp only [Finset.mem_union, not_or] at hi
    exact (huz i hi.1).symm.trans (hvz i hi.2)

/-- An exact test by erasing at most twice as many known indices. -/
theorem mem_atMost_iff :
    B ∈ recoveryError (corrupted R (atMost k)) τ ↔
      ∀ θ θ' u v (E : Finset ι), R θ u → R θ' v → E.card ≤ 2 * k →
        (∀ i ∉ E, u i = v i) → τ θ' - τ θ ≤ 2 * B := by
  classical
  rw [mem_corrupted_iff]
  constructor
  · intro h θ θ' u v E hu hv hE heq
    obtain ⟨S, hS, hcard⟩ :=
      Finset.le_card_iff_exists_subset_card.mp (min_le_right k E.card)
    refine h θ θ' u v S (E \ S) hu hv (by unfold atMost; omega) ?_ ?_
    · unfold atMost
      rw [Finset.card_sdiff_of_subset hS]
      omega
    · rwa [Finset.union_sdiff_of_subset hS]
  · intro h θ θ' u v S T hu hv hS hT heq
    apply h θ θ' u v (S ∪ T) hu hv _ heq
    unfold atMost at hS hT
    exact (Finset.card_union_le S T).trans (by omega)

/-- A known erasure mask permits arbitrary filler values on precisely the erased indices. -/
def erased (R : Θ → (ι → Z) → Prop) (E : Finset ι) : Θ → (ι → Z) → Prop :=
  corrupted R (· = E)

/-- A single robust decoder exists iff each allowed doubled erasure mask admits a decoder.
The decoder on the left does not see the mask. Those on the right may depend on it. -/
theorem mem_atMost_iff_forall_erased :
    B ∈ recoveryError (corrupted R (atMost k)) τ ↔
      ∀ E : Finset ι, E.card ≤ 2 * k → B ∈ recoveryError (erased R E) τ := by
  classical
  rw [mem_atMost_iff]
  constructor
  · intro h E hE
    apply mem_corrupted_iff.mpr
    rintro θ θ' u v _ _ hu hv rfl rfl hmatch
    exact h θ θ' u v _ hu hv hE (by simpa using hmatch)
  · intro h θ θ' u v E hu hv hE hmatch
    exact mem_corrupted_iff.mp (h E hE) θ θ' u v E E hu hv rfl rfl (by simpa using hmatch)

end FormalChem.Foundations.OutlierRecovery
