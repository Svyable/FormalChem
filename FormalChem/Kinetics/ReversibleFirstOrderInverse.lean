module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# CHEM-022 — Reversible first-order relaxation inverse

Registry row `CHEM-022` ("Reversible first-order reaction × relaxation
inverse", Chemistry Molecules registry, snapshot 2026-12-31) pins the
target: for `A ⇌ B` with `kf, kr > 0`, known total `C > 0` and
equilibrium `Aeq ∈ (0, C)`, one non-equilibrium initial `A0` and one
`t > 0` exact sample identify

```
λ = -log ((A(t) - Aeq) / (A0 - Aeq)) / t,   kr = λ * Aeq / C,
kf = λ * (1 - Aeq / C),
```

with `λ = kf + kr`.  The falsifier: starting at equilibrium reveals
the ratio but not `λ`; simultaneously scaling both rates leaves the
equilibrium trajectory unchanged.

## Spec reconciliation (recorded explicitly)

* The registry's `log` is read as `Real.log` (natural log): the pinned
  forward source, `Chemlib/Kinetics/ReversibleFirstOrder.lean`
  (chemlib @ `2ffd3133`), states deviation decay with `Real.exp`, and
  the natural log is the only reading under which the identity holds.
* The physical relations enter **only as named hypotheses** — the
  equilibrium relation `heq : Aeq = kr * C / (kf + kr)` (the donor's
  `equilibrium` first component) and the deviation-decay relation
  `hdev` (the donor's `deviation_decay` first component).  Nothing is
  imported from the donor and no ODE is re-solved here.
* "Identify" is certified as the recovery formulas plus uniqueness
  against the same data.  No network, noise, multi-sample, unknown
  total, or unknown equilibrium claim is made — the registry row's own
  overlap note excludes the network claim.
* Destination module `Chemlib.Kinetics.ReversibleFirstOrderInverse`
  is a staging name for the registry's prose destination ("Chemlib
  reversible kinetics inverse companion").
-/

@[expose] public section

namespace Chemlib.Kinetics.ReversibleFirstOrderInverse

/-- The measured deviation ratio equals the exponential decay factor:
the sample deviation divided by the initial deviation is
`exp (-(kf + kr) * t)`.  This is the division step of the inversion;
it needs the nonzero initial deviation `A0 ≠ Aeq`. -/
theorem ratio_eq_exp {kf kr Aeq A0 t At : ℝ} (hA0 : A0 ≠ Aeq)
    (hdev : At = Aeq + (A0 - Aeq) * Real.exp (-(kf + kr) * t)) :
    (At - Aeq) / (A0 - Aeq) = Real.exp (-(kf + kr) * t) := by
  have h : A0 - Aeq ≠ 0 := sub_ne_zero.mpr hA0
  have h2 : At - Aeq = (A0 - Aeq) * Real.exp (-(kf + kr) * t) := by
    rw [hdev]; ring
  rw [h2, mul_div_cancel_left₀ _ h]

/-- Data consistency: for positive rates and `t > 0`, the measured
deviation ratio lies strictly between `0` and `1`. -/
theorem ratio_mem_Ioo {kf kr Aeq A0 t At : ℝ} (hkf : 0 < kf) (hkr : 0 < kr)
    (ht : 0 < t) (hA0 : A0 ≠ Aeq)
    (hdev : At = Aeq + (A0 - Aeq) * Real.exp (-(kf + kr) * t)) :
    (At - Aeq) / (A0 - Aeq) ∈ Set.Ioo 0 1 := by
  rw [ratio_eq_exp hA0 hdev]
  have hlam : 0 < kf + kr := add_pos hkf hkr
  have hneg : -(kf + kr) * t < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) ht
  refine ⟨Real.exp_pos _, ?_⟩
  have h := Real.exp_lt_exp.mpr hneg
  rwa [Real.exp_zero] at h

/-- Recovery of the relaxation rate: `kf + kr` equals the registry's
`-log ((A(t) - Aeq) / (A0 - Aeq)) / t`. -/
theorem rate_sum_recovery {kf kr Aeq A0 t At : ℝ} (ht : 0 < t) (hA0 : A0 ≠ Aeq)
    (hdev : At = Aeq + (A0 - Aeq) * Real.exp (-(kf + kr) * t)) :
    kf + kr = -Real.log ((At - Aeq) / (A0 - Aeq)) / t := by
  rw [ratio_eq_exp hA0 hdev, Real.log_exp, eq_div_iff ht.ne']
  ring

/-- Recovery of the reverse rate: `kr = (kf + kr) * Aeq / C`. -/
theorem reverse_rate_recovery {kf kr C Aeq : ℝ} (hkf : 0 < kf) (hkr : 0 < kr)
    (hC : 0 < C) (heq : Aeq = kr * C / (kf + kr)) :
    kr = (kf + kr) * Aeq / C := by
  have hlam : (kf + kr) ≠ 0 := (add_pos hkf hkr).ne'
  have key : (kf + kr) * Aeq = kr * C := by
    rw [heq]
    field_simp
  rw [eq_div_iff hC.ne']
  exact key.symm

/-- Recovery of the forward rate: `kf = (kf + kr) * (1 - Aeq / C)`. -/
theorem forward_rate_recovery {kf kr C Aeq : ℝ} (hkf : 0 < kf) (hkr : 0 < kr)
    (hC : 0 < C) (heq : Aeq = kr * C / (kf + kr)) :
    kf = (kf + kr) * (1 - Aeq / C) := by
  have hkr' := reverse_rate_recovery hkf hkr hC heq
  have e : (kf + kr) * (1 - Aeq / C) = (kf + kr) - (kf + kr) * Aeq / C := by ring
  rw [e, ← hkr']; ring

/-- Headline identification, in the registry's form: from one
non-equilibrium initial state and one exact positive-time sample, the
data expression `λ̂ = -log ((A(t) - Aeq) / (A0 - Aeq)) / t` is the
relaxation rate, and `kr = λ̂ * Aeq / C`, `kf = λ̂ * (1 - Aeq / C)`. -/
theorem relaxation_inverse {kf kr C Aeq A0 t At : ℝ} (hkf : 0 < kf) (hkr : 0 < kr)
    (hC : 0 < C) (ht : 0 < t) (hA0 : A0 ≠ Aeq)
    (heq : Aeq = kr * C / (kf + kr))
    (hdev : At = Aeq + (A0 - Aeq) * Real.exp (-(kf + kr) * t)) :
    kf + kr = -Real.log ((At - Aeq) / (A0 - Aeq)) / t ∧
      kr = (-Real.log ((At - Aeq) / (A0 - Aeq)) / t) * Aeq / C ∧
      kf = (-Real.log ((At - Aeq) / (A0 - Aeq)) / t) * (1 - Aeq / C) := by
  have h1 := rate_sum_recovery ht hA0 hdev
  have h2 := reverse_rate_recovery hkf hkr hC heq
  have h3 := forward_rate_recovery hkf hkr hC heq
  refine ⟨h1, ?_, ?_⟩
  · rw [h1] at h2; exact h2
  · rw [h1] at h3; exact h3

/-- Uniqueness: any second positive rate pair satisfying the same
equilibrium relation and the same exact sample, for the same data,
equals the first pair.  This is the "identify" content of the
registry target. -/
theorem relaxation_inverse_unique {kf kr kf' kr' C Aeq A0 t At : ℝ}
    (hkf : 0 < kf) (hkr : 0 < kr) (hkf' : 0 < kf') (hkr' : 0 < kr')
    (hC : 0 < C) (ht : 0 < t) (hA0 : A0 ≠ Aeq)
    (heq : Aeq = kr * C / (kf + kr)) (heq' : Aeq = kr' * C / (kf' + kr'))
    (hdev : At = Aeq + (A0 - Aeq) * Real.exp (-(kf + kr) * t))
    (hdev' : At = Aeq + (A0 - Aeq) * Real.exp (-(kf' + kr') * t)) :
    kf' = kf ∧ kr' = kr := by
  have h1 := rate_sum_recovery ht hA0 hdev
  have h1' := rate_sum_recovery ht hA0 hdev'
  have hlam : kf' + kr' = kf + kr := by rw [h1', h1]
  have h2 := reverse_rate_recovery hkf hkr hC heq
  have h2' := reverse_rate_recovery hkf' hkr' hC heq'
  have hkr_eq : kr' = kr := by rw [h2, h2', hlam]
  refine ⟨?_, hkr_eq⟩
  have h3 : kf' = (kf' + kr') - kr' := by ring
  rw [h3, hlam, hkr_eq]; ring

/-- Realization: for every total `C > 0`, every equilibrium
`Aeq ∈ (0, C)` and every `λ > 0`, the registry's recovered pair
`kf = λ * (1 - Aeq / C)`, `kr = λ * Aeq / C` is a genuine positive
rate pair with rate sum `λ` satisfying the equilibrium relation. -/
theorem relaxation_realization {C Aeq lam : ℝ} (hC : 0 < C) (hAeq0 : 0 < Aeq)
    (hAeqC : Aeq < C) (hlam : 0 < lam) :
    0 < lam * (1 - Aeq / C) ∧ 0 < lam * Aeq / C ∧
      lam * (1 - Aeq / C) + lam * Aeq / C = lam ∧
      Aeq = (lam * Aeq / C) * C / (lam * (1 - Aeq / C) + lam * Aeq / C) := by
  have hC' : C ≠ 0 := hC.ne'
  have hfrac : 0 < 1 - Aeq / C := by
    rw [sub_pos, div_lt_one hC]; exact hAeqC
  have h1 : lam * (1 - Aeq / C) = lam - lam * Aeq / C := by
    rw [mul_sub, mul_one, mul_div_assoc']
  have hsum : lam * (1 - Aeq / C) + lam * Aeq / C = lam := by
    rw [h1]; ring
  refine ⟨mul_pos hlam hfrac, div_pos (mul_pos hlam hAeq0) hC, hsum, ?_⟩
  rw [hsum]
  field_simp

/-- The equilibrium bounds stated in the registry target are forced
by the equilibrium relation itself: `Aeq ∈ (0, C)`. -/
theorem equilibrium_mem_Ioo {kf kr C Aeq : ℝ} (hkf : 0 < kf) (hkr : 0 < kr)
    (hC : 0 < C) (heq : Aeq = kr * C / (kf + kr)) : Aeq ∈ Set.Ioo 0 C := by
  have hlam : 0 < kf + kr := add_pos hkf hkr
  refine ⟨?_, ?_⟩
  · rw [heq]; exact div_pos (mul_pos hkr hC) hlam
  · rw [heq, div_lt_iff₀ hlam]
    nlinarith [mul_pos hkf hC]

/-- The equilibrium relation in ratio form: `Aeq * kf = kr * (C -
Aeq)` — the equilibrium fixes the ratio `kf / kr` (equivalently
`(C - Aeq) / Aeq`).  This is the part of the data an equilibrium
measurement *does* reveal. -/
theorem equilibrium_ratio_condition {kf kr C Aeq : ℝ} (hkf : 0 < kf) (hkr : 0 < kr)
    (heq : Aeq = kr * C / (kf + kr)) : Aeq * kf = kr * (C - Aeq) := by
  have hlam : (kf + kr) ≠ 0 := (add_pos hkf hkr).ne'
  have h : Aeq * (kf + kr) = kr * C := by
    rw [heq]
    field_simp
  linear_combination h

/-- Falsifier, first half: a sample started at equilibrium is the
equilibrium value itself, whatever the rates — it carries no
information about `λ`. -/
theorem equilibrium_start_sample {kf kr Aeq A0 t At : ℝ} (hA0 : A0 = Aeq)
    (hdev : At = Aeq + (A0 - Aeq) * Real.exp (-(kf + kr) * t)) : At = Aeq := by
  rw [hdev, hA0, sub_self, zero_mul, add_zero]

/-- Falsifier, second half (the registry's falsifier): starting at
equilibrium reveals the ratio but not `λ`.  The realization pairs at
`λ = 1` and `λ = 2` — a simultaneous scaling of both rates — share
the same total, the same equilibrium relation, the same ratio
condition, and the same equilibrium-start sample, yet their rate
sums differ. -/
theorem equilibrium_start_not_identified {C Aeq t : ℝ} (hC : 0 < C)
    (hAeq0 : 0 < Aeq) (hAeqC : Aeq < C) :
    ∃ kf₁ kr₁ kf₂ kr₂ : ℝ, 0 < kf₁ ∧ 0 < kr₁ ∧ 0 < kf₂ ∧ 0 < kr₂ ∧
      Aeq = kr₁ * C / (kf₁ + kr₁) ∧ Aeq = kr₂ * C / (kf₂ + kr₂) ∧
      Aeq * kf₁ = kr₁ * (C - Aeq) ∧ Aeq * kf₂ = kr₂ * (C - Aeq) ∧
      Aeq + (Aeq - Aeq) * Real.exp (-(kf₁ + kr₁) * t) = Aeq ∧
      Aeq + (Aeq - Aeq) * Real.exp (-(kf₂ + kr₂) * t) = Aeq ∧
      kf₁ + kr₁ ≠ kf₂ + kr₂ := by
  obtain ⟨hp1, hq1, hsum1, heq1⟩ :=
    relaxation_realization hC hAeq0 hAeqC (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨hp2, hq2, hsum2, heq2⟩ :=
    relaxation_realization hC hAeq0 hAeqC (show (0 : ℝ) < 2 by norm_num)
  refine ⟨1 * (1 - Aeq / C), 1 * Aeq / C, 2 * (1 - Aeq / C), 2 * Aeq / C,
    hp1, hq1, hp2, hq2, heq1, heq2, ?_, ?_, by simp, by simp, ?_⟩
  · exact equilibrium_ratio_condition hp1 hq1 heq1
  · exact equilibrium_ratio_condition hp2 hq2 heq2
  · rw [hsum1, hsum2]; norm_num

end Chemlib.Kinetics.ReversibleFirstOrderInverse
