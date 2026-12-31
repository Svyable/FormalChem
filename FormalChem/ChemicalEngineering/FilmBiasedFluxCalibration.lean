module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-calibration of a constant additive film-flux sensor bias

Two positive film thicknesses and a fixed pressure-basis interface resistance
give an affine total resistance. A constant additive sensor offset does not
affect the physical balance, but prevents direct inversion of a single reading.

## Physical Scope

- **Premise structure**: independent real coefficient, thickness and resistance
  positivity assumptions, stated in the relevant theorems; no new physical
  premise structure is required.
- **Physical idealizations**: the steady passive linear two-film/interfacial law,
  constant diffusivities and Henry slope, and one common additive offset.
- **Validity regime**: known signed driving forces and positive thicknesses;
  strictly positive resistance parameters for the underidentification result.
- **Failure modes**: variable or multiplicative sensor bias, change of film
  coefficients between runs, and zero or uncalibrated driving forces invalidate
  the stated inverse formulas. This is a noiseless identifiability result.
- **Regime-independent results**: the algebraic inverse identities themselves
  require only the explicitly nonzero denominators and drive differences.

The physical forward law is the native `resistiveFlux` from the linear
phenomenological two-film model, not a new microscopic kinetic derivation.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory.SensorBias

open Matrix Filter Set Topology

noncomputable section

/-- Resistance with film geometry varied while the coefficients stay fixed. -/
def total (a b R x z : ℝ) : ℝ := a * x + b * z + R

/-- Exact sensor reading with a constant additive offset. -/
def reading (a b R c x z d : ℝ) : ℝ := d / total a b R x z + c

/-- Link to the existing physical law with positive diffusivities, thickness
and the pressure-per-liquid-coordinate Henry slope. -/
theorem reading_eq_native (Dg Dl m R x z pG cL c : ℝ)
    (hg : 0 < Dg) (hl : 0 < Dl) (hx : 0 < x) (hz : 0 < z) :
    reading (1 / Dg) (m / Dl) R c x z (pG - m * cL) =
      resistiveFlux (Dg / x) (Dl / z) m R pG cL + c := by
  have hgas : 1 / (Dg / x) = (1 / Dg) * x := by
    field_simp [hg.ne', hx.ne']
  have hliq : m / (Dl / z) = (m / Dl) * z := by
    field_simp [hl.ne', hz.ne']
  simp only [reading, total, resistiveFlux, resistiveTotal, gasResistance,
    liquidResistance, hgas, hliq]

/-- Positive coefficients and film settings guarantee the inversion domain. -/
theorem total_pos {a b R x z : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    (hx : 0 < x) (hz : 0 < z) : 0 < total a b R x z := by
  unfold total
  exact add_pos_of_pos_of_nonneg (add_pos (mul_pos ha hx) (mul_pos hb hz)) hR

/-- Two drives at one geometry cancel exactly the common offset. -/
theorem reading_sub (a b R c x z d e : ℝ) :
    reading a b R c x z d - reading a b R c x z e =
      (d - e) / total a b R x z := by
  unfold reading
  ring

/-- Two distinct drives at the same geometry recover the total resistance. -/
theorem pair_total {a b R c x z d e : ℝ} (hT : total a b R x z ≠ 0)
    (hde : d ≠ e) :
    (d - e) / (reading a b R c x z d - reading a b R c x z e) =
      total a b R x z := by
  rw [reading_sub]
  field_simp [hT, sub_ne_zero.mpr hde]

/-- Given the exact offset and a nonzero drive, invert one reading. -/
theorem debiased_total {a b R c x z d : ℝ} (hT : total a b R x z ≠ 0)
    (hd : d ≠ 0) : d / (reading a b R c x z d - c) = total a b R x z := by
  rw [reading, add_sub_cancel_right]
  field_simp [hT, hd]

/-- Four-read inverse: two drives at baseline, then one drive for each
of the two independent axis changes. Returns the two coefficients, interface
resistance, and additive offset in this order. -/
def recoverFour (x z x' z' d e dx dz y ye yx yz : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let T := (d - e) / (y - ye)
  let c := y - d / T
  let a := (dx / (yx - c) - T) / (x' - x)
  let b := (dz / (yz - c) - T) / (z' - z)
  (a, b, T - a * x - b * z, c)

/-- Four experiments recover every parameter with known nonzero geometry
changes, distinct baseline drives, and nonzero drives on both axis runs. -/
theorem recoverFour_exact {a b R c x z x' z' d e dx dz : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    (hx : 0 < x) (hz : 0 < z) (hx' : 0 < x') (hz' : 0 < z')
    (hxx : x' ≠ x) (hzz : z' ≠ z) (hde : d ≠ e) (hdx : dx ≠ 0) (hdz : dz ≠ 0) :
    recoverFour x z x' z' d e dx dz
      (reading a b R c x z d) (reading a b R c x z e)
      (reading a b R c x' z dx) (reading a b R c x z' dz) = (a, b, R, c) := by
  have hT : total a b R x z ≠ 0 := (total_pos ha hb hR hx hz).ne'
  have hTx : total a b R x' z ≠ 0 := (total_pos ha hb hR hx' hz).ne'
  have hTz : total a b R x z' ≠ 0 := (total_pos ha hb hR hx hz').ne'
  have hC : reading a b R c x z d - d / total a b R x z = c := by
    unfold reading
    ring
  have hA : (total a b R x' z - total a b R x z) / (x' - x) = a := by
    unfold total
    field_simp [sub_ne_zero.mpr hxx]; ring
  have hB : (total a b R x z' - total a b R x z) / (z' - z) = b := by
    unfold total
    field_simp [sub_ne_zero.mpr hzz]; ring
  have hRem : total a b R x z - a * x - b * z = R := by
    unfold total
    ring
  dsimp only [recoverFour]
  rw [pair_total hT hde, hC, debiased_total hTx hdx, debiased_total hTz hdz, hA, hB, hRem]

/-- A zero-drive reading directly measures the constant offset. -/
theorem zero_drive (a b R c x z : ℝ) : reading a b R c x z 0 = c := by
  simp [reading]

/-- Three fixed settings have rows (gas thickness, liquid thickness, one). -/
def geometry (x z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if j = 0 then x i else if j = 1 then z i else 1

/-- The finite three-reading map on coefficient vector and sensor offset. -/
def reads (x z D θ : Fin 3 → ℝ) (c : ℝ) : Fin 3 → ℝ :=
  fun i ↦ D i / ((geometry x z) *ᵥ θ) i + c

/-- The matrix representation is exactly the scalar resistance. -/
theorem geometry_apply (x z θ : Fin 3 → ℝ) (i : Fin 3) :
    ((geometry x z) *ᵥ θ) i = total (θ 0) (θ 1) (θ 2) (x i) (z i) := by
  simp [geometry, Matrix.mulVec, dotProduct, Fin.sum_univ_three, total, mul_comm]

/-- No loss of fidelity when passing from the scalar to the matrix view. -/
theorem reads_eq_reading (x z D θ : Fin 3 → ℝ) (c : ℝ) (i : Fin 3) :
    reads x z D θ c i = reading (θ 0) (θ 1) (θ 2) c (x i) (z i) (D i) := by
  simp only [reads, geometry_apply, reading]

private theorem geometry_pos (x z θ : Fin 3 → ℝ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) (hθ : ∀ i, 0 < θ i) (i : Fin 3) :
    0 < ((geometry x z) *ᵥ θ) i := by
  rw [geometry_apply]
  exact total_pos (hθ 0) (hθ 1) (hθ 2).le (hx i) (hz i)

/-- A finite strictly positive real vector remains strictly positive
at some parameter distinct from the given base point. -/
private theorem nearby_positive {f : ℝ → Fin 3 → ℝ} {c : ℝ}
    (hc : ∀ i, ContinuousAt (fun t ↦ f t i) c) (hp : ∀ i, 0 < f c i) :
    ∃ t, t ≠ c ∧ ∀ i, 0 < f t i := by
  have h0 : ∀ᶠ t in 𝓝 c, 0 < f t 0 := (hc 0).eventually (Ioi_mem_nhds (hp 0))
  have h1 : ∀ᶠ t in 𝓝 c, 0 < f t 1 := (hc 1).eventually (Ioi_mem_nhds (hp 1))
  have h2 : ∀ᶠ t in 𝓝 c, 0 < f t 2 := (hc 2).eventually (Ioi_mem_nhds (hp 2))
  have hh : ∀ᶠ t in 𝓝 c, ∀ i, 0 < f t i := by
    filter_upwards [h0, h1, h2] with t ht0 ht1 ht2
    intro i
    fin_cases i <;> assumption
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hh
  have hdist : dist (c + ε / 2) c < ε := by
    rw [Real.dist_eq, show c + ε / 2 - c = ε / 2 by ring,
      abs_of_pos (by linarith)]
    linarith
  exact ⟨c + ε / 2, by linarith, he hdist⟩

/-- Zero-drive readings impose no constraint on the three resistance
coordinates. The masked matrix deletes exactly those rows. -/
def masked (x z D : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if D i = 0 then 0 else geometry x z i j

private theorem masked_row (x z D θ : Fin 3 → ℝ) (i : Fin 3) (hd : D i ≠ 0) :
    ((masked x z D) *ᵥ θ) i = ((geometry x z) *ᵥ θ) i := by
  simp [masked, Matrix.mulVec, dotProduct, hd]

/-- A rank-deficient nonzero-drive design always leaves an exact positive
resistance ambiguity at the same sensor offset. -/
theorem ambiguous_of_nonunit (x z D θ : Fin 3 → ℝ) (c : ℝ)
    (hθ : ∀ i, 0 < θ i) (hB : ¬ IsUnit (masked x z D)) :
    ∃ η : Fin 3 → ℝ, η ≠ θ ∧ (∀ i, 0 < η i) ∧ reads x z D η c = reads x z D θ c := by
  classical
  let B := masked x z D
  have hn : ¬ Function.Injective B.mulVec :=
    fun h ↦ hB (Matrix.mulVec_injective_iff_isUnit.mp h)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u, v, hu, huv⟩ := hn
  let q := u - v
  have hq : q ≠ 0 := sub_ne_zero.mpr huv
  have hBq : B *ᵥ q = 0 := by
    rw [show q = u - v from rfl, Matrix.mulVec_sub, hu, sub_self]
  let f : ℝ → Fin 3 → ℝ := fun t j ↦ θ j + t * q j
  have hf : ∀ i, ContinuousAt (fun t ↦ f t i) 0 := by
    intro i
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  obtain ⟨t, ht, hpos⟩ := nearby_positive hf (by simpa [f] using hθ)
  have hη : f t ≠ θ := by
    intro he
    apply hq
    funext i
    have hi := congrFun he i
    change θ i + t * q i = θ i at hi
    exact (mul_eq_zero.mp (by linarith : t * q i = 0)).resolve_left ht
  have hsame : B *ᵥ f t = B *ᵥ θ := by
    change B *ᵥ (θ + t • q) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hBq, smul_zero, add_zero]
  refine ⟨f t, hη, hpos, ?_⟩
  funext i
  by_cases hd : D i = 0
  · simp [reads, hd]
  · have hi := congrFun hsame i
    change ((masked x z D) *ᵥ f t) i = ((masked x z D) *ᵥ θ) i at hi
    rw [masked_row x z D (f t) i hd, masked_row x z D θ i hd] at hi
    simp only [reads, hi]

/-- If the masked matrix is a unit, every drive is nonzero. -/
private theorem drives_nonzero {x z D : Fin 3 → ℝ} (hB : IsUnit (masked x z D)) :
    ∀ i, D i ≠ 0 := by
  intro i hd
  obtain ⟨v, hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hB) (fun _ ↦ 1)
  have he := congrFun hv i
  simp [masked, hd, Matrix.mulVec, dotProduct] at he

/-- A full-rank design with three readings also leaves ambiguity: move the
offset slightly, solve the same linear resistance system, and stay positive. -/
theorem ambiguous_of_unit (x z D θ : Fin 3 → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) (hθ : ∀ i, 0 < θ i)
    (hB : IsUnit (masked x z D)) :
    ∃ η : Fin 3 → ℝ, ∃ t : ℝ, t ≠ c ∧ (∀ i, 0 < η i) ∧
      reads x z D η t = reads x z D θ c := by
  classical
  have hd := drives_nonzero hB
  have he : masked x z D = geometry x z := by
    ext i j
    simp [masked, hd i]
  let A := geometry x z
  have hA : IsUnit A := by
    change IsUnit (geometry x z)
    rw [← he]
    exact hB
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let y := reads x z D θ c
  let g : ℝ → Fin 3 → ℝ := fun t i ↦ D i / (y i - t)
  let f : ℝ → Fin 3 → ℝ := fun t ↦ A⁻¹ *ᵥ g t
  have hy (i : Fin 3) : y i - c = D i / (A *ᵥ θ) i := by
    simp only [y, reads, A, add_sub_cancel_right]
  have hden (i : Fin 3) : y i - c ≠ 0 := by
    rw [hy]
    exact div_ne_zero (hd i) (geometry_pos x z θ hx hz hθ i).ne'
  have hg : g c = A *ᵥ θ := by
    funext i
    change D i / (y i - c) = _
    rw [hy]
    field_simp [hd i, (geometry_pos x z θ hx hz hθ i).ne']
  have hf : f c = θ := by
    change A⁻¹ *ᵥ g c = θ
    rw [hg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hc (i : Fin 3) : ContinuousAt (fun t ↦ g t i) c :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (hden i)
  have hfcont (i : Fin 3) : ContinuousAt (fun t ↦ f t i) c := by
    simp only [f, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact ((continuousAt_const.mul (hc 0)).add (continuousAt_const.mul (hc 1))).add
      (continuousAt_const.mul (hc 2))
  obtain ⟨t, ht, hp⟩ := nearby_positive hfcont (by simpa only [hf] using hθ)
  have hmul : A *ᵥ f t = g t := by
    change A *ᵥ (A⁻¹ *ᵥ g t) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨f t, t, ht, hp, ?_⟩
  funext i
  have htot : 0 < (A *ᵥ f t) i := geometry_pos x z (f t) hx hz hp i
  have hgi : (A *ᵥ f t) i = D i / (y i - t) := congrFun hmul i
  have hne : y i - t ≠ 0 := by
    intro hh
    rw [hh, div_zero] at hgi
    exact htot.ne' hgi
  have hd' : D i / (A *ᵥ f t) i = y i - t := by
    apply (div_eq_iff htot.ne').mpr
    have h := (eq_div_iff hne).mp hgi
    rw [mul_comm]
    exact h.symm
  change D i / (A *ᵥ f t) i + t = y i
  rw [hd', sub_add_cancel]

/-- No three fixed experiments with positive film settings can identify all
strictly positive resistance coefficients and one constant sensor bias.
This includes zero drives, repeated settings and arbitrary signed drives. -/
theorem three_not_identifying (x z D θ : Fin 3 → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) (hθ : ∀ i, 0 < θ i) :
    ∃ η : Fin 3 → ℝ, ∃ t : ℝ, (η ≠ θ ∨ t ≠ c) ∧ (∀ i, 0 < η i) ∧
      reads x z D η t = reads x z D θ c := by
  by_cases hB : IsUnit (masked x z D)
  · obtain ⟨η, t, ht, hp, he⟩ := ambiguous_of_unit x z D θ c hx hz hθ hB
    exact ⟨η, t, Or.inr ht, hp, he⟩
  · obtain ⟨η, hη, hp, he⟩ := ambiguous_of_nonunit x z D θ c hθ hB
    exact ⟨η, c, Or.inl hη, hp, he⟩

/-- A setting records gas thickness, liquid thickness, and signed drive. -/
abbrev Setting := ℝ × ℝ × ℝ

/-- Observation of one setting by the scalar biased-film model. -/
def readAt (θ : Fin 3 → ℝ) (c : ℝ) (e : Setting) : ℝ :=
  reading (θ 0) (θ 1) (θ 2) c e.1 e.2.1 e.2.2

/-- Three sequential readings, with the second and third settings chosen
deterministically from the earlier observations. -/
def transcript (θ : Fin 3 → ℝ) (c : ℝ) (first : Setting)
    (second : ℝ → Setting) (third : ℝ → ℝ → Setting) : ℝ × ℝ × ℝ :=
  let y := readAt θ c first
  let z := readAt θ c (second y)
  (y, z, readAt θ c (third y z))

/-- Even deterministic adaptive choice of three positive-thickness settings
does not identify four unknowns. Apply the fixed-setting ambiguity to the
original observed path; matching each prior reading fixes the next setting. -/
theorem adaptive_three_not_identifying (θ : Fin 3 → ℝ) (c : ℝ) (first : Setting)
    (second : ℝ → Setting) (third : ℝ → ℝ → Setting)
    (hθ : ∀ i, 0 < θ i) (hfirst : 0 < first.1 ∧ 0 < first.2.1)
    (hsecond : ∀ y, 0 < (second y).1 ∧ 0 < (second y).2.1)
    (hthird : ∀ y z, 0 < (third y z).1 ∧ 0 < (third y z).2.1) :
    ∃ η : Fin 3 → ℝ, ∃ t : ℝ, (η ≠ θ ∨ t ≠ c) ∧ (∀ i, 0 < η i) ∧
      transcript η t first second third = transcript θ c first second third := by
  let e₁ := second (readAt θ c first)
  let e₂ := third (readAt θ c first) (readAt θ c e₁)
  let settings : Fin 3 → Setting := fun i ↦ if i = 0 then first else if i = 1 then e₁ else e₂
  have hp (i : Fin 3) : 0 < (settings i).1 ∧ 0 < (settings i).2.1 := by
    fin_cases i
    · simpa [settings] using hfirst
    · simpa [settings, e₁] using hsecond (readAt θ c first)
    · simpa [settings, e₂] using hthird (readAt θ c first) (readAt θ c e₁)
  obtain ⟨η, t, hne, hpos, he⟩ := three_not_identifying
    (fun i ↦ (settings i).1) (fun i ↦ (settings i).2.1) (fun i ↦ (settings i).2.2) θ c
    (fun i ↦ (hp i).1) (fun i ↦ (hp i).2) hθ
  have hr (i : Fin 3) : readAt η t (settings i) = readAt θ c (settings i) := by
    have hi := congrFun he i
    rw [reads_eq_reading, reads_eq_reading] at hi
    exact hi
  have h0 : readAt η t first = readAt θ c first := by simpa [settings] using hr 0
  have h1 : readAt η t e₁ = readAt θ c e₁ := by simpa [settings] using hr 1
  have h2 : readAt η t e₂ = readAt θ c e₂ := by simpa [settings] using hr 2
  refine ⟨η, t, hne, hpos, ?_⟩
  dsimp only [transcript]
  rw [h0]
  change (readAt θ c first, readAt η t e₁,
      readAt η t (third (readAt θ c first) (readAt η t e₁))) =
    (readAt θ c first, readAt θ c e₁, readAt θ c e₂)
  rw [h1]
  exact congrArg (fun r ↦ (readAt θ c first, readAt θ c e₁, r)) h2

/-- A concrete strictly interior full-rank ambiguity with positive drives:
the true (1,1,1,0), and (3/5,3/5,6/5,−1/12), give the same three readings. -/
theorem interior_example :
    reading 1 1 1 0 1 1 1 = reading (3 / 5) (3 / 5) (6 / 5) (-1 / 12) 1 1 1 ∧
    reading 1 1 1 0 2 1 1 = reading (3 / 5) (3 / 5) (6 / 5) (-1 / 12) 2 1 1 ∧
    reading 1 1 1 0 1 2 1 = reading (3 / 5) (3 / 5) (6 / 5) (-1 / 12) 1 2 1 := by
  norm_num [reading, total]

/-- The positive-drive four-run design recovers the same example exactly. -/
theorem four_example :
    recoverFour 1 1 2 2 1 2 1 1 (1 / 3) (2 / 3) (1 / 4) (1 / 4) =
      (1, 1, 1, 0) := by
  norm_num [recoverFour]


end

end FormalChem.ChemicalEngineering.FilmTheory.SensorBias
