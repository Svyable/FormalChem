module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Worst-case recovery of a real quantity from a record

A state `θ` of a system can produce several records `z`, because readings are inexact. An estimator
sees only the record and returns a number for the target `τ θ`.

* `recoveryError`: the errors that some estimator guarantees for every state and every record.
* `mem_recoveryError_iff`: an error `B` can be guaranteed exactly when any two states sharing a
  record have targets at most `2 * B` apart.

## Provenance
The statement is the classical identity "least error is half the diameter of the set of targets
sharing a record" of information-based complexity and optimal recovery (Smolyak 1965; Micchelli and
Rivlin 1977; Traub, Wasilkowski and Wozniakowski 1988). The proof here is self-contained.

## Physical Scope
- The statement is about sets and real numbers and involves no physical law.
- Units, admissible states and error laws are supplied by the module that defines the relation.
- Errors are deterministic; no probability distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Foundations.WorstCaseRecovery

variable {Θ Z : Type*}

/-- The errors `B` that some estimator guarantees for the target `τ`, when state `θ` can produce
exactly the records `z` with `Rec θ z`. The estimator is an arbitrary function. -/
def recoveryError (Rec : Θ → Z → Prop) (τ : Θ → ℝ) : Set ℝ :=
  {B | ∃ est : Z → ℝ, ∀ θ z, Rec θ z → |est z - τ θ| ≤ B}

/-- An error `B` can be guaranteed exactly when states sharing a record have targets at most
`2 * B` apart. -/
theorem mem_recoveryError_iff {Rec : Θ → Z → Prop} {τ : Θ → ℝ} {B : ℝ} :
    B ∈ recoveryError Rec τ ↔ ∀ θ θ' z, Rec θ z → Rec θ' z → τ θ' - τ θ ≤ 2 * B := by
  constructor
  · rintro ⟨est, h⟩ θ θ' z hz hz'
    linarith [(abs_le.1 (h θ z hz)).2, (abs_le.1 (h θ' z hz')).1]
  · intro h
    refine ⟨fun z => sSup {t | ∃ θ, Rec θ z ∧ τ θ = t} - B, fun θ z hz => ?_⟩
    have hb : ∀ t ∈ {t | ∃ θ, Rec θ z ∧ τ θ = t}, t ≤ τ θ + 2 * B := by
      rintro _ ⟨θ', hz', rfl⟩
      linarith [h θ θ' z hz hz']
    have hθ : τ θ ∈ {t | ∃ θ, Rec θ z ∧ τ θ = t} := ⟨θ, hz, rfl⟩
    have h₁ := le_csSup ⟨τ θ + 2 * B, hb⟩ hθ
    have h₂ := csSup_le ⟨τ θ, hθ⟩ hb
    exact abs_le.2 ⟨by linarith, by linarith⟩

end FormalChem.Foundations.WorstCaseRecovery
