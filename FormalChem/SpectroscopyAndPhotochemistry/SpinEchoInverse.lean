module

public import FormalChem.SpectroscopyAndPhotochemistry.SpinEcho
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Two-count CPMG inversion

## ModelAssumptions

Use one positive, count-independent amplitude A at fixed duration T.
The uniform gradient and gyromagnetic ratio are calibrated for inversion.
No noise, exchange or count-dependent pulse losses are modeled.

The forward law is SpinEcho.cpmgExponent_closed (ideal equal-spacing CPMG).
-/

@[expose] public section
noncomputable section

namespace FormalChem.SpectroscopyAndPhotochemistry.SpinEchoInverse

open FormalChem.SpectroscopyAndPhotochemistry.SpinEcho

/-- Positive echo amplitude including the shared relaxation factor in A. -/
def signal (A D γ G T : ℝ) (n : ℕ) : ℝ :=
  A * Real.exp (-cpmgExponent D γ G T n)

/-- Diffusion weighting per unit diffusivity. -/
def weight (γ G T : ℝ) (n : ℕ) : ℝ := cpmgExponent 1 γ G T n

/-- Log-linear form derived from the forward exponent. -/
theorem log_signal {A : ℝ} (ha : 0 < A) (D γ G T : ℝ) {n : ℕ} (hn : 0 < n) :
    Real.log (signal A D γ G T n) = Real.log A - D * weight γ G T n := by
  unfold signal weight
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp,
    cpmgExponent_closed D γ G T hn, cpmgExponent_closed 1 γ G T hn]
  ring

/-- Recover diffusivity from two log amplitudes. -/
def recover (x z u v : ℝ) : ℝ := (Real.log v - Real.log u) / (x - z)

/-- Both parameters are recovered without a separate amplitude calibration. -/
theorem recover_both {A γ G T : ℝ} (ha : 0 < A) (hg : 0 < γ) (hG : 0 < G)
    (ht : 0 < T) (D : ℝ) {n m : ℕ} (hn : 0 < n) (hm : n < m) :
    let d := recover (weight γ G T n) (weight γ G T m)
      (signal A D γ G T n) (signal A D γ G T m)
    d = D ∧ Real.exp (Real.log (signal A D γ G T n) + d * weight γ G T n) = A := by
  have hw : weight γ G T m < weight γ G T n :=
    cpmgExponent_strictAnti 1 γ G T one_pos hg hG ht hn hm
  have hd : recover (weight γ G T n) (weight γ G T m)
      (signal A D γ G T n) (signal A D γ G T m) = D := by
    unfold recover
    rw [log_signal ha D γ G T (hn.trans hm), log_signal ha D γ G T hn]
    apply (div_eq_iff (sub_pos.mpr hw).ne').2
    ring
  dsimp only
  refine ⟨hd, ?_⟩
  rw [hd, log_signal ha D γ G T hn, sub_add_cancel, Real.exp_log ha]

/-- A single measurement admits every alternative diffusivity. -/
theorem single_count {A : ℝ} (ha : 0 < A) (D D' γ G T : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ signal B D' γ G T n = signal A D γ G T n := by
  refine ⟨A * Real.exp (cpmgExponent D' γ G T n - cpmgExponent D γ G T n),
    mul_pos ha (Real.exp_pos _), ?_⟩
  unfold signal
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Gradient uncertainty leaves a product invariant at every count. -/
theorem gradient_alias (A D D' γ G G' T : ℝ) (h : D * G ^ 2 = D' * G' ^ 2)
    (n : ℕ) : signal A D γ G T n = signal A D' γ G' T n := by
  have he : cpmgExponent D γ G T n = cpmgExponent D' γ G' T n := by
    unfold cpmgExponent
    rw [show 2 / 3 * D * γ ^ 2 * G ^ 2 = 2 / 3 * (D * G ^ 2) * γ ^ 2 by ring,
      h]
    ring
  unfold signal
  rw [he]

end FormalChem.SpectroscopyAndPhotochemistry.SpinEchoInverse
