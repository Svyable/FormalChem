module

public import FormalChem.Foundations.GainRecovery

/-!
# Joint concentration recovery from a panel of instruments

All instruments observe the same concentration. Each instrument has its own
interval of possible readings. Any combination of admissible readings is
possible. The optimal uniform radius is the infimum of the individual radii.
This includes infinite panels where no single instrument attains the infimum.

## Physical Scope

This is a deterministic model in fixed concentration units. Reading units may
differ across instruments. A shared calibration constraint can exclude the
joint reading used for the lower bound. No stochastic independence, sampling
or averaging assumption is used.
-/

@[expose] public section

namespace FormalChem.Foundations.PanelRecovery

open WorstCaseRecovery GainRecovery

variable {ι : Type*}

/-- Complete record with every coordinate attainable simultaneously. -/
def panel (a b e : ι → ℝ) (C x : ℝ) (z : ι → ℝ) : Prop :=
  ∀ i, reading (a i) (b i) (e i) C x (z i)

/-- Twice the least single-instrument error in concentration units. -/
noncomputable def width (a b e : ι → ℝ) (C : ℝ) (i : ι) : ℝ :=
  min C (((b i - a i) * C + 2 * e i) / b i)

variable {a b e : ι → ℝ} {C : ℝ}

/-- Every nonnegative common lower bound on the widths is realized by a single
pair of concentrations sharing the same entire vector of readings. -/
theorem shared_record [Nonempty ι] (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 ≤ e i) (hC : 0 ≤ C)
    {d : ℝ} (hd : 0 ≤ d) (hi : ∀ i, d ≤ width a b e C i) :
    ∃ z, panel a b e C (C - d) z ∧ panel a b e C C z := by
  have hdc : d ≤ C := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (le_min_iff.mp (hi i)).1
  refine ⟨fun i => a i * C - e i, ?_, ?_⟩
  · intro i
    refine ⟨sub_nonneg.mpr hdc, sub_le_self _ hd, ?_, ?_⟩
    · linarith [mul_nonneg (ha i) hd]
    · have h := (le_div_iff₀ (hb i)).mp (le_min_iff.mp (hi i)).2
      linarith
  · intro i
    refine ⟨hC, le_rfl, le_rfl, ?_⟩
    linarith [mul_le_mul_of_nonneg_right (hab i) hC, he i]

/-- Exact minimax error for a nonempty family, with no compactness assumption. -/
theorem isLeast_panelError [Nonempty ι] (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 ≤ e i) (hC : 0 ≤ C) :
    IsLeast (recoveryError (panel a b e C) id)
      (sInf (Set.range (width a b e C)) / 2) := by
  let S := Set.range (width a b e C)
  have hn : S.Nonempty := Set.range_nonempty _
  have h0 : ∀ w ∈ S, 0 ≤ w := by
    rintro _ ⟨i, rfl⟩
    exact le_min hC (div_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hab i)) hC)
      (mul_nonneg zero_le_two (he i))) (hb i).le)
  have hl (i : ι) : sInf S ≤ width a b e C i :=
    csInf_le ⟨0, h0⟩ (Set.mem_range_self i)
  constructor
  · rw [mem_recoveryError_iff]
    intro x y z hx hy
    change y - x ≤ 2 * (sInf S / 2)
    have hxy : y - x ≤ sInf S := by
      apply le_csInf hn
      rintro _ ⟨i, rfl⟩
      have h := (isLeast_gainError (ha i) (hab i) (hb i) (he i) hC).1
      have hpair := mem_recoveryError_iff.mp h x y (z i) (hx i) (hy i)
      change y - x ≤ 2 * (width a b e C i / 2) at hpair
      linarith
    linarith
  · intro B hB
    obtain ⟨z, hx, hy⟩ := shared_record ha hab hb he hC (le_csInf hn h0) hl
    have h := mem_recoveryError_iff.mp hB _ _ z hx hy
    change C - (C - sInf S) ≤ 2 * B at h
    change sInf S / 2 ≤ B
    linarith

end FormalChem.Foundations.PanelRecovery
