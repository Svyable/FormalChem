module

public import FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis
public import FormalChem.PolymerAndSoftMatter.SedimentationQuantities

/-!
# Sedimenting depletion attraction: a dimensioned height threshold

The existing synthesis compares DLVO plus Asakura–Oosawa depletion attraction in a
dilute sedimenting bath. Here the typed density and ideal osmotic pressure give an
energy-valued depletion depth. At fixed sphere geometry its height dependence is exactly
the Boltzmann factor. A prescribed positive depth is therefore attainable at precisely
the heights below an explicit logarithmic threshold.

The neutral-buoyancy and non-overlapping exclusion-sphere cases are separate; neither
admits a finite positive decay-height interpretation. The ideal dilute bath, constant
temperature and gravity, fixed geometry and native DLVO approximation are maintained.
No empirical colloid stability or nonideal virial inference is asserted.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis

open Chemlib.Foundations.Units Chemlib.Foundations.DimensionalChemistry
open SedimentationEquilibrium

noncomputable section

/-- Overlap volume of the actual native depletion geometry. -/
def overlapVolumeQ (R σ r : Quantity Length) : Quantity Volume :=
  ⟨DepletionInteraction.overlapVolume (R.value + σ.value) r.value⟩

/-- The positive depletion depth is ideal osmotic pressure times overlap volume. -/
def depletionDepthQ (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (R σ r z : Quantity Length) : Quantity Energy :=
  Quantity.cast pressure_add_volume
    (particleOsmoticPressureQ s (profileQ s dm g n0 z) * overlapVolumeQ R σ r)

/-- The typed depletion depth recovers the native scalar Asakura–Oosawa depth. -/
theorem depletionDepthQ_value (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (R σ r z : Quantity Length) :
    (depletionDepthQ s dm g n0 R σ r z).value =
      DepletionInteraction.depth
        ((thermal s).value * profile n0.value (thermal s).value dm.value g.value z.value)
        R.value σ.value r.value := by
  change (thermal s).value * (profileQ s dm g n0 z).value *
    DepletionInteraction.overlapVolume (R.value + σ.value) r.value = _
  rw [profileQ_value]
  simp [DepletionInteraction.depth, DepletionInteraction.potential]

/-- At fixed overlap geometry the well depth has exactly the Boltzmann height factor. -/
theorem depletionDepthQ_factor (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (R σ r z : Quantity Length) :
    (depletionDepthQ s dm g n0 R σ r z).value =
      (depletionDepthQ s dm g n0 R σ r 0).value *
        Real.exp (-(dm.value * g.value * z.value) / (thermal s).value) := by
  rw [depletionDepthQ_value, depletionDepthQ_value, Quantity.zero_value, profile_zero]
  unfold DepletionInteraction.depth DepletionInteraction.potential profile
  ring

/-- Strict overlap and a positive reference density give positive depth at the reference height. -/
theorem depletionDepthQ_ref_pos (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (R σ r : Quantity Length) (hn : 0 < n0.value) (hR : 0 < R.value)
    (hr : 2 * R.value ≤ r.value) (hlt : r.value < 2 * (R.value + σ.value)) :
    0 < (depletionDepthQ s dm g n0 R σ r 0).value := by
  have hk : 0 < (thermal s).value := mul_pos s.kB_pos s.T_pos
  rw [depletionDepthQ_value, Quantity.zero_value, profile_zero, DepletionInteraction.depth]
  exact neg_pos.mpr (DepletionInteraction.potential_neg (mul_pos hk hn) hR hr hlt)

/-- At a fixed positive geometry, the threshold height for a prescribed depth.
It may be negative if the reference depth is already too small. -/
def criticalDepthHeightQ (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (D0 D : Quantity Energy) : Quantity Length :=
  Real.log (D0.value / D.value) • scaleHeightQ s dm g

/-- The exact height threshold for sustaining a prescribed positive depletion depth. -/
theorem depletionDepthQ_threshold_iff (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (R σ r z : Quantity Length) (D : Quantity Energy)
    (hdm : 0 < dm.value) (hg : 0 < g.value)
    (hD0 : 0 < (depletionDepthQ s dm g n0 R σ r 0).value) (hD : 0 < D.value) :
    D.value ≤ (depletionDepthQ s dm g n0 R σ r z).value ↔
      z.value ≤ (criticalDepthHeightQ s dm g (depletionDepthQ s dm g n0 R σ r 0) D).value := by
  let D0 := (depletionDepthQ s dm g n0 R σ r 0).value
  let F := dm.value * g.value
  let K := (thermal s).value
  have hF : 0 < F := mul_pos hdm hg
  have hK : 0 < K := mul_pos s.kB_pos s.T_pos
  have hp : 0 < D0 := hD0
  rw [depletionDepthQ_factor, criticalDepthHeightQ, Quantity.smul_value, scaleHeightQ_value]
  change D.value ≤ D0 * Real.exp (-(F * z.value) / K) ↔
    z.value ≤ Real.log (D0 / D.value) * (K / F)
  have hlog : Real.log (D.value / D0) = -Real.log (D0 / D.value) := by
    rw [Real.log_div hD.ne' hp.ne', Real.log_div hp.ne' hD.ne']
    ring
  calc
    _ ↔ D.value / D0 ≤ Real.exp (-(F * z.value) / K) := by
      rw [div_le_iff₀ hp, mul_comm D0]
    _ ↔ Real.log (D.value / D0) ≤ -(F * z.value) / K :=
      (Real.log_le_iff_le_exp (div_pos hD hp)).symm
    _ ↔ _ := by
      rw [hlog, neg_div, neg_le_neg_iff, div_le_iff₀ hK,
        mul_comm F z.value, ← le_div_iff₀ hF]
      rw [mul_div_assoc]

/-- With neutral buoyancy the depletion depth is independent of height. -/
theorem depletionDepthQ_neutral (s : ModelAssumptions) (g : Quantity GravitationalAcceleration)
    (n0 : Quantity ParticleNumberDensity) (R σ r z : Quantity Length) :
    depletionDepthQ s 0 g n0 R σ r z = depletionDepthQ s 0 g n0 R σ r 0 := by
  unfold depletionDepthQ
  rw [(neutral_profileQ s g n0 z).1, (neutral_profileQ s g n0 0).1]

/-- At or beyond the exclusion-sphere contact distance, no depletion depth remains. -/
theorem depletionDepthQ_no_overlap (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (R σ r z : Quantity Length) (hr : 2 * (R.value + σ.value) ≤ r.value) :
    depletionDepthQ s dm g n0 R σ r z = 0 := by
  apply Quantity.ext
  rw [depletionDepthQ_value, DepletionInteraction.depth, DepletionInteraction.potential,
    DepletionInteraction.overlapVolume_zero hr, mul_zero, neg_zero, Quantity.zero_value]

/-- Total native attraction, where the DLVO inverse-gap prefactor has energy-length
dimension, its exponential amplitude energy dimension, and screening inverse length. -/
def stratifiedPotentialQ (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (a : Quantity (Energy + Length)) (B : Quantity Energy) (κ : Quantity (-Length))
    (R σ r z : Quantity Length) : Quantity Energy :=
  (⟨DLVOColloids.potential a.value B.value κ.value (r.value - 2 * R.value)⟩ :
    Quantity Energy) - depletionDepthQ s dm g n0 R σ r z

/-- The existing synthesis applies to the typed quantities: subcritical DLVO plus
depletion attraction rises with height while staying strictly negative. -/
theorem stratifiedPotentialQ_strict (s : ModelAssumptions) (dm : Quantity (base .mass))
    (g : Quantity GravitationalAcceleration) (n0 : Quantity ParticleNumberDensity)
    (a : Quantity (Energy + Length)) (B : Quantity Energy) (κ : Quantity (-Length))
    (R σ r x y : Quantity Length)
    (ha : 0 < a.value) (hκ : 0 < κ.value)
    (hc : B.value < Real.exp 1 * a.value * κ.value)
    (hR : 0 < R.value) (hr : 2 * R.value < r.value)
    (hs : r.value < 2 * (R.value + σ.value)) (hn : 0 < n0.value)
    (hdm : 0 < dm.value) (hg : 0 < g.value) (hxy : x.value < y.value) :
    stratifiedPotentialQ s dm g n0 a B κ R σ r x <
      stratifiedPotentialQ s dm g n0 a B κ R σ r y ∧
      stratifiedPotentialQ s dm g n0 a B κ R σ r y < 0 := by
  have hk : 0 < (thermal s).value := mul_pos s.kB_pos s.T_pos
  refine ⟨?_, ?_⟩
  · change (stratifiedPotentialQ s dm g n0 a B κ R σ r x).value <
      (stratifiedPotentialQ s dm g n0 a B κ R σ r y).value
    simpa [stratifiedPotentialQ, depletionDepthQ_value, DepletionInteraction.depth,
      sub_neg_eq_add] using (stratified_attraction ha hκ hc hR hr hs hn hk hdm hg hxy).1
  · change (stratifiedPotentialQ s dm g n0 a B κ R σ r y).value < 0
    simpa [stratifiedPotentialQ, depletionDepthQ_value, DepletionInteraction.depth,
      sub_neg_eq_add] using (stratified_attraction ha hκ hc hR hr hs hn hk hdm hg hxy).2

end
end FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis
