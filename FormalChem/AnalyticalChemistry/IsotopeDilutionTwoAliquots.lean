module

public import FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering an unknown sample isotope ratio from two spike amounts

Use the existing two-isotope mass balance in
`IsotopeDilutionMassSpectrometry` (Gross, *Mass Spectrometry: A Textbook*,
3rd ed., 2017). With identical sample aliquots and two distinct known spike
amounts of the same certified isotope ratio, two exact blend ratios identify
both the sample amount and its unknown isotope ratio. This is the algebra of
two measurements, not the multi-isotope technique called double spiking.

## Physical Scope
- Amounts are positive total amounts of the two analyte isotopes. Ratios are
  numerator/denominator atom ratios. The sample and spike ratios satisfy
  `0 < x < y`; both spike aliquots are positive, and their totals differ.
- The two native blend measurements use identical sample aliquots, complete
  equilibration, equal response/recovery of both isotopes within each run,
  and the same known spike composition. No fractionation or extra isotopes.
- Each denominator isotope inventory is positive. The ratio difference must
  be nonzero; it is proved positive when the second spike is larger.
- A single ratio cannot in general recover both unknowns. Equal spikes and
  composition equality destroy the determinant. No error or precision claim
  is inferred from exact identifiability.
- Algebraic recovery identities use only the explicit mass-balance and
  nonzero-denominator premises; no new chemical premise carrier is needed.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.TwoAliquots

noncomputable section

/-- The native blend ratio, multiplied by its positive denominator, is a linear balance
in numerator and denominator inventories. -/
theorem blend_balance {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hxy : x < y) :
    blendRatio a b x y * denominatorAmount a x =
      x * denominatorAmount a x +
        (y - blendRatio a b x y) * denominatorAmount b y := by
  have hy := hx.trans hxy
  have hden : 0 < denominatorAmount a x + denominatorAmount b y := by
    unfold denominatorAmount
    positivity
  have h : blendRatio a b x y * (denominatorAmount a x + denominatorAmount b y) =
      x * denominatorAmount a x + y * denominatorAmount b y :=
    (eq_div_iff hden.ne').mp rfl
  nlinarith only [h]

/-- The exact determinant scale for two spike amounts of the same certified isotope ratio. -/
theorem blend_difference {a b₁ b₂ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hx : 0 < x) (hxy : x < y) :
    blendRatio a b₂ x y - blendRatio a b₁ x y =
      (y - x) * denominatorAmount a x *
        (denominatorAmount b₂ y - denominatorAmount b₁ y) /
        ((denominatorAmount a x + denominatorAmount b₁ y) *
          (denominatorAmount a x + denominatorAmount b₂ y)) := by
  have hy := hx.trans hxy
  have h₁ : 0 < denominatorAmount a x + denominatorAmount b₁ y := by
    unfold denominatorAmount
    positivity
  have h₂ : 0 < denominatorAmount a x + denominatorAmount b₂ y := by
    unfold denominatorAmount
    positivity
  unfold blendRatio
  field_simp [h₁.ne', h₂.ne']
  ring

/-- Distinct ordered spike totals give strictly ordered exact measurements. -/
theorem blend_spike_strict {a b₁ b₂ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hx : 0 < x) (hxy : x < y) :
    blendRatio a b₁ x y < blendRatio a b₂ x y := by
  have hb₂ := hb₁.trans hb
  have hy := hx.trans hxy
  have hD : 0 < denominatorAmount a x := by unfold denominatorAmount; positivity
  have h₁ : 0 < denominatorAmount b₁ y := by unfold denominatorAmount; positivity
  have h₂ : 0 < denominatorAmount b₂ y := by unfold denominatorAmount; positivity
  have hB : 0 < denominatorAmount b₂ y - denominatorAmount b₁ y := by
    unfold denominatorAmount
    rw [← sub_div]
    exact div_pos (sub_pos.mpr hb) (by positivity)
  apply sub_pos.mp
  rw [blend_difference ha hb₁ hb₂ hx hxy]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hxy) hD) hB)
    (mul_pos (add_pos hD h₁) (add_pos hD h₂))

/-- Reconstructed denominator-isotope inventory from the two exact blend readings. -/
def recoveredDenominator (b₁ b₂ y r₁ r₂ : ℝ) : ℝ :=
  ((y - r₂) * denominatorAmount b₂ y - (y - r₁) * denominatorAmount b₁ y) / (r₂ - r₁)

/-- Reconstructed numerator-isotope inventory, using the first measured balance. -/
def recoveredNumerator (b₁ b₂ y r₁ r₂ : ℝ) : ℝ :=
  r₁ * recoveredDenominator b₁ b₂ y r₁ r₂ - (y - r₁) * denominatorAmount b₁ y

/-- Reconstructed total sample amount. -/
def recoveredAmount (b₁ b₂ y r₁ r₂ : ℝ) : ℝ :=
  recoveredDenominator b₁ b₂ y r₁ r₂ + recoveredNumerator b₁ b₂ y r₁ r₂

/-- Reconstructed unknown sample isotope ratio. -/
def recoveredSampleRatio (b₁ b₂ y r₁ r₂ : ℝ) : ℝ :=
  recoveredNumerator b₁ b₂ y r₁ r₂ / recoveredDenominator b₁ b₂ y r₁ r₂

/-- The two balances identify the original denominator inventory exactly. -/
theorem denominator_recovery {a b₁ b₂ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hx : 0 < x) (hxy : x < y) :
    recoveredDenominator b₁ b₂ y (blendRatio a b₁ x y) (blendRatio a b₂ x y) =
      denominatorAmount a x := by
  have hsep := blend_spike_strict ha hb₁ hb hx hxy
  have h₁ := blend_balance ha hb₁ hx hxy
  have h₂ := blend_balance ha (hb₁.trans hb) hx hxy
  unfold recoveredDenominator
  apply (div_eq_iff (sub_ne_zero.mpr hsep.ne')).2
  nlinarith only [h₁, h₂]

/-- The reconstructed numerator is the original numerator inventory. -/
theorem numerator_recovery {a b₁ b₂ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hx : 0 < x) (hxy : x < y) :
    recoveredNumerator b₁ b₂ y (blendRatio a b₁ x y) (blendRatio a b₂ x y) =
      x * denominatorAmount a x := by
  unfold recoveredNumerator
  rw [denominator_recovery ha hb₁ hb hx hxy]
  linarith only [blend_balance ha hb₁ hx hxy]

/-- Two known spike totals and two exact ratios recover both unknown sample quantities. -/
theorem amount_and_ratio_recovery {a b₁ b₂ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hx : 0 < x) (hxy : x < y) :
    recoveredAmount b₁ b₂ y (blendRatio a b₁ x y) (blendRatio a b₂ x y) = a ∧
    recoveredSampleRatio b₁ b₂ y (blendRatio a b₁ x y) (blendRatio a b₂ x y) = x := by
  have hD : 0 < denominatorAmount a x := by unfold denominatorAmount; positivity
  constructor
  · unfold recoveredAmount
    rw [denominator_recovery ha hb₁ hb hx hxy, numerator_recovery ha hb₁ hb hx hxy]
    unfold denominatorAmount
    field_simp [show 1 + x ≠ 0 by positivity]
    ring
  · unfold recoveredSampleRatio
    rw [numerator_recovery ha hb₁ hb hx hxy, denominator_recovery ha hb₁ hb hx hxy]
    field_simp [hD.ne']

/-- The two-readout map is injective on the stated positive sample domain. -/
theorem two_readouts_identify {a a' b₁ b₂ x x' y : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hb₁ : 0 < b₁) (hb : b₁ < b₂)
    (hx : 0 < x) (hx' : 0 < x') (hxy : x < y) (hx'y : x' < y)
    (hr₁ : blendRatio a b₁ x y = blendRatio a' b₁ x' y)
    (hr₂ : blendRatio a b₂ x y = blendRatio a' b₂ x' y) : a = a' ∧ x = x' := by
  have h := amount_and_ratio_recovery ha hb₁ hb hx hxy
  rw [hr₁, hr₂] at h
  have h' := amount_and_ratio_recovery ha' hb₁ hb hx' hx'y
  exact ⟨h.1.symm.trans h'.1, h.2.symm.trans h'.2⟩

/-- The inferred native ratio can be used directly in the existing IDMS amount formula. -/
theorem native_amount_from_inferred_ratio {a b₁ b₂ x y : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hx : 0 < x) (hxy : x < y) :
    sampleAmount b₁
      (recoveredSampleRatio b₁ b₂ y (blendRatio a b₁ x y) (blendRatio a b₂ x y))
      y (blendRatio a b₁ x y) = a := by
  rw [(amount_and_ratio_recovery ha hb₁ hb hx hxy).2]
  exact isotope_dilution_equation ha hb₁ hx hxy

/-- A concrete positive-domain collision at one spike amount. -/
theorem one_readout_collision :
    blendRatio 6 4 1 3 = blendRatio (9 / 4) 4 (1 / 2) 3 ∧
      (6 : ℝ) ≠ 9 / 4 ∧ (1 : ℝ) ≠ 1 / 2 := by
  norm_num [blendRatio, denominatorAmount]

end

end FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.TwoAliquots
