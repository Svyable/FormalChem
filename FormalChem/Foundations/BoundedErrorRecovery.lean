module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Recovering one quantity from finitely many bounded-error readings

Finitely many linear readings `A i θ` of an unknown parameter `θ` are each known to within `ε`.
The file answers three questions about a target `τ θ`, with no statistical model.

* **When is it determined?** Exactly when `τ` is a weighted sum of the readings
  (`determined_iff_exists_weights`). For affine functions sampled at points `x i` and a target
  value at `c`, exactly when `c` lies in the affine span of the points
  (`determined_iff_mem_affineSpan`).
* **How well can any estimator do?** The least worst-case error is `ε * ∑ |w i|` for the weights
  of least absolute sum (`exists_isLeast_guaranteedError`), including nonlinear estimators and
  parameters restricted to a set with room in every direction, such as an orthant. When the
  target is not determined no finite error can be guaranteed (`guaranteedError_eq_empty`).
* **Where should the points go?** If `m > 1` is the largest factor by which a point of the convex
  hull of the allowed region can be scaled away from `c` inside that hull, then every finite
  design has error at least `ε * ((m + 1) / (m - 1))`, and two points on one ray from `c`
  attain it (`isLeast_designError`).

## Provenance
The ingredients are classical. Optimality of linear methods for bounded errors is due to Smolyak
and to Micchelli and Rivlin (optimal recovery). Designs minimizing `∑ |w i|` go back to Elfving
(1952) and, for polynomial extrapolation, to Hoel and Levine (1964). The proofs here are
self-contained: Hahn-Banach for the first two questions and a split of the weights by sign for
the third.

The one-variable slope case with an unknown intercept, including its bound for arbitrary
estimators, is formalized for spin echoes in `SpinEchoDesign` (Sven Benson, branch
`research/nmr-design` of `Svyable/formalchem`). That file is not imported here.

## Physical Scope
- Quantities are dimensionless real coordinates; clients supply units.
- Every reading has the same deterministic error bound `ε`; no distribution is assumed.
- The parameter-to-reading map is linear and exact apart from that error.
- Lower bounds need room in the parameter set; a bounded prior can beat them
  (`mem_guaranteedError_of_prior`).
-/

@[expose] public section

namespace FormalChem.Foundations.BoundedErrorRecovery

open Finset

noncomputable section

section Linear

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- The errors `B` that some estimator guarantees for the target `τ`, for every parameter in `K`
and every record within `ε` of the exact readings. The estimator is an arbitrary function. -/
def guaranteedError (A : ι → E →ₗ[ℝ] ℝ) (τ : E →ₗ[ℝ] ℝ) (K : Set E) (ε : ℝ) : Set ℝ :=
  {B | ∃ est : (ι → ℝ) → ℝ, ∀ θ ∈ K, ∀ z : ι → ℝ,
    (∀ i, |z i - A i θ| ≤ ε) → |est z - τ θ| ≤ B}

variable {A : ι → E →ₗ[ℝ] ℝ} {τ : E →ₗ[ℝ] ℝ} {K : Set E} {ε : ℝ}

/-- Exact readings determine the target exactly when it is a weighted sum of them. -/
theorem determined_iff_exists_weights :
    (∀ θ θ' : E, (∀ i, A i θ = A i θ') → τ θ = τ θ') ↔
      ∃ w : ι → ℝ, ∀ θ, ∑ i, w i * A i θ = τ θ := by
  constructor
  · intro h
    have hmem : τ ∈ Submodule.span ℝ (Set.range A) := by
      refine mem_span_of_iInf_ker_le_ker fun θ hθ => ?_
      rw [LinearMap.mem_ker]
      simpa using h θ 0 fun i => by simpa using (Submodule.mem_iInf _).1 hθ i
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    exact ⟨w, fun θ => by simpa using LinearMap.congr_fun hw θ⟩
  · rintro ⟨w, hw⟩ θ θ' h
    rw [← hw θ, ← hw θ']
    exact sum_congr rfl fun i _ => by rw [h i]

/-- Weights that reproduce the target amplify a uniform reading error by at most `∑ |w i|`. -/
theorem abs_weighted_sub_le {w : ι → ℝ} (hw : ∀ θ, ∑ i, w i * A i θ = τ θ) {θ : E} {z : ι → ℝ}
    (hz : ∀ i, |z i - A i θ| ≤ ε) : |∑ i, w i * z i - τ θ| ≤ ε * ∑ i, |w i| := by
  rw [← hw θ, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)

/-- A parameter change `δ` that moves every reading by at most one bounds every weight vector. -/
theorem le_sum_abs_weights {w : ι → ℝ} (hw : ∀ θ, ∑ i, w i * A i θ = τ θ) {δ : E}
    (hδ : ∀ i, |A i δ| ≤ 1) : τ δ ≤ ∑ i, |w i| := by
  rw [← hw δ]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hδ i)

omit [Fintype ι] in
/-- Two parameters `θ ± ε • δ` share the exact record of `θ`, so every guaranteed error is at
least `ε * τ δ`, whatever the estimator. -/
theorem le_of_mem_guaranteedError {δ θ : E} (hε : 0 ≤ ε) (hδ : ∀ i, |A i δ| ≤ 1)
    (hp : θ + ε • δ ∈ K) (hm : θ - ε • δ ∈ K) {B : ℝ} (hB : B ∈ guaranteedError A τ K ε) :
    ε * τ δ ≤ B := by
  obtain ⟨est, hest⟩ := hB
  have hs : ∀ i, |ε * A i δ| ≤ ε := fun i => by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_of_le_one_right hε (hδ i)
  have h₁ := hest _ hp (fun i => A i θ) fun i => by simpa using hs i
  have h₂ := hest _ hm (fun i => A i θ) fun i => by simpa using hs i
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h₁ h₂
  linarith [(abs_le.1 h₁).1, (abs_le.1 h₂).2]

/-- Strong duality: if the target is a weighted sum of the readings, some weights `w` and some
parameter change `δ` moving no reading by more than one satisfy `τ δ = ∑ |w i|`. -/
theorem exists_weights_eq_dual (h : ∃ w : ι → ℝ, ∀ θ, ∑ i, w i * A i θ = τ θ) :
    ∃ (w : ι → ℝ) (δ : E), (∀ θ, ∑ i, w i * A i θ = τ θ) ∧ (∀ i, |A i δ| ≤ 1) ∧
      τ δ = ∑ i, |w i| := by
  classical
  obtain ⟨v, hv⟩ := h
  let R : Submodule ℝ (ι → ℝ) := LinearMap.range (LinearMap.pi A)
  let φ : StrongDual ℝ R :=
    LinearMap.toContinuousLinearMap ((Fintype.linearCombination ℝ v).comp R.subtype)
  have hφ : ∀ y : R, φ y = ∑ i, (y : ι → ℝ) i * v i := fun y => by
    simp [φ, Fintype.linearCombination_apply]
  obtain ⟨g, hg, hnorm⟩ := exists_extension_norm_eq R φ
  -- a unit reading vector attaining the norm of `φ`
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : R) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ φ.continuous.continuousOn
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  have hφy : ‖φ‖ ≤ φ y := by
    have h0 : 0 ≤ φ y := by
      simpa using hmax (Metric.mem_closedBall_self zero_le_one)
    refine φ.opNorm_le_of_unit_norm h0 fun u hu => ?_
    have h₁ : φ u ≤ φ y := hmax (by simp [hu])
    have h₂ : φ (-u) ≤ φ y := hmax (by simp [hu])
    rw [map_neg] at h₂
    exact abs_le.2 ⟨by linarith, h₁⟩
  obtain ⟨δ, hδ⟩ := y.property
  have hgsum : ∀ u : ι → ℝ, g u = ∑ i, g (Pi.single i 1) * u i := fun u => by
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hfeas : ∀ θ, ∑ i, g (Pi.single i 1) * A i θ = τ θ := fun θ => by
    have h₁ := hg ⟨LinearMap.pi A θ, θ, rfl⟩
    rw [hφ, hgsum] at h₁
    simpa [mul_comm, ← hv θ] using h₁
  have hread : ∀ i, |A i δ| ≤ 1 := fun i => by
    have h₁ : (y : ι → ℝ) i = A i δ := by rw [← hδ]; rfl
    rw [← h₁]
    exact (norm_le_pi_norm (y : ι → ℝ) i).trans hy1
  refine ⟨fun i => g (Pi.single i 1), δ, hfeas, hread, le_antisymm
    (le_sum_abs_weights hfeas hread) ?_⟩
  -- the sign vector shows that the weights cost at most the norm of `g`
  let s : ι → ℝ := fun i => SignType.sign (g (Pi.single i 1))
  have hs : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rcases lt_trichotomy (g (Pi.single i 1)) 0 with h | h | h <;> simp [s, h]
  have hτ : φ y = τ δ := by
    rw [hφ, ← hv δ, ← hδ]
    exact sum_congr rfl fun i _ => mul_comm _ _
  calc ∑ i, |g (Pi.single i 1)| = g s := by
        rw [hgsum]
        exact sum_congr rfl fun i _ => (self_mul_sign _).symm
    _ ≤ ‖g‖ * ‖s‖ := (le_abs_self _).trans (g.le_opNorm s)
    _ ≤ ‖φ‖ := by rw [hnorm]; exact mul_le_of_le_one_right (φ.opNorm_nonneg) hs
    _ ≤ τ δ := hτ ▸ hφy

/-- **Sharp worst-case error.** If the target is determined, weights of least absolute sum exist
and `ε * ∑ |w i|` is the least error that any estimator can guarantee. The parameter set only
needs room for every perturbation, as an orthant has. -/
theorem exists_isLeast_guaranteedError (hε : 0 ≤ ε)
    (hK : ∀ δ : E, ∃ θ, θ + δ ∈ K ∧ θ - δ ∈ K)
    (h : ∃ w : ι → ℝ, ∀ θ, ∑ i, w i * A i θ = τ θ) :
    ∃ w : ι → ℝ, (∀ θ, ∑ i, w i * A i θ = τ θ) ∧
      (∀ w' : ι → ℝ, (∀ θ, ∑ i, w' i * A i θ = τ θ) → ∑ i, |w i| ≤ ∑ i, |w' i|) ∧
      IsLeast (guaranteedError A τ K ε) (ε * ∑ i, |w i|) := by
  obtain ⟨w, δ, hw, hδ, hdual⟩ := exists_weights_eq_dual h
  refine ⟨w, hw, fun w' hw' => hdual ▸ le_sum_abs_weights hw' hδ,
    ⟨fun z => ∑ i, w i * z i, fun θ _ z hz => abs_weighted_sub_le hw hz⟩, fun B hB => ?_⟩
  obtain ⟨θ, hp, hm⟩ := hK (ε • δ)
  exact hdual ▸ le_of_mem_guaranteedError hε hδ hp hm hB

/-- If exact readings do not determine the target, no estimator guarantees any finite error. -/
theorem guaranteedError_eq_empty (hε : 0 ≤ ε) (hK : ∀ δ : E, ∃ θ, θ + δ ∈ K ∧ θ - δ ∈ K)
    (h : ¬ ∃ w : ι → ℝ, ∀ θ, ∑ i, w i * A i θ = τ θ) : guaranteedError A τ K ε = ∅ := by
  rw [← determined_iff_exists_weights] at h
  push Not at h
  obtain ⟨θ₁, θ₂, hA, hτ⟩ := h
  refine Set.eq_empty_iff_forall_notMem.2 fun B ⟨est, hest⟩ => ?_
  have hne : τ (θ₁ - θ₂) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.2 hτ
  let δ : E := ((|B| + 1) / τ (θ₁ - θ₂)) • (θ₁ - θ₂)
  have hAδ : ∀ i, A i δ = 0 := fun i => by simp [δ, hA i]
  have hτδ : τ δ = |B| + 1 := by
    simp only [δ, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hne
  obtain ⟨θ, hp, hm⟩ := hK δ
  have h₁ := hest _ hp (fun i => A i θ) fun i => by simpa [hAδ i] using hε
  have h₂ := hest _ hm (fun i => A i θ) fun i => by simpa [hAδ i] using hε
  rw [map_add, hτδ] at h₁
  rw [map_sub, hτδ] at h₂
  linarith [(abs_le.1 h₁).1, (abs_le.1 h₂).2, le_abs_self B]

omit [Fintype ι] in
/-- The room hypothesis cannot be dropped: a prior range of radius `ρ` for the target guarantees
the error `ρ` with no readings used, however large `ε` is. -/
theorem mem_guaranteedError_of_prior {t ρ : ℝ} (h : ∀ θ ∈ K, |t - τ θ| ≤ ρ) :
    ρ ∈ guaranteedError A τ K ε :=
  ⟨fun _ => t, fun θ hθ _ _ => h θ hθ⟩

end Linear

section Affine

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluation of affine functions at a point, as a linear functional. -/
def evalAt (p : V) : (V →ᵃ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun f := f p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalAt_apply (p : V) (f : V →ᵃ[ℝ] ℝ) : evalAt p f = f p := rfl

/-- Weights reproduce every affine function at `c` exactly when they sum to one and average the
points to `c`. -/
theorem forall_weighted_eval_iff [Fintype ι] {x : ι → V} {c : V} {w : ι → ℝ} :
    (∀ f, ∑ i, w i * evalAt (x i) f = evalAt c f) ↔ ∑ i, w i = 1 ∧ ∑ i, w i • x i = c := by
  constructor
  · intro h
    refine ⟨by simpa using h (AffineMap.const ℝ V 1), ?_⟩
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_)
    simpa [sub_eq_zero] using h ℓ.toAffineMap
  · rintro ⟨h1, hc⟩ f
    have hf : ∀ v, f v = f.linear v + f 0 := fun v => by
      simpa using f.map_vadd 0 v
    simp only [evalAt_apply]
    rw [hf c, ← hc, map_sum]
    simp_rw [hf (x _), mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, map_smul, smul_eq_mul]

/-- **Determination criterion.** Exact values of an affine function at the points `x i` determine
its value at `c` exactly when `c` lies in their affine span. -/
theorem determined_iff_mem_affineSpan [Finite ι] {x : ι → V} {c : V} :
    (∀ f g : V →ᵃ[ℝ] ℝ, (∀ i, f (x i) = g (x i)) → f c = g c) ↔
      c ∈ affineSpan ℝ (Set.range x) := by
  have := Fintype.ofFinite ι
  have key := determined_iff_exists_weights (A := fun i => evalAt (x i)) (τ := evalAt c)
  simp only [evalAt_apply] at key
  refine key.trans ((exists_congr fun w => forall_weighted_eval_iff).trans ⟨?_, fun h => ?_⟩)
  · rintro ⟨w, h1, rfl⟩
    rw [← univ.affineCombination_eq_linear_combination x w h1]
    exact affineCombination_mem_affineSpan h1 x
  · obtain ⟨w, h1, h⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h
    exact ⟨w, h1, by rw [h, univ.affineCombination_eq_linear_combination x w h1]⟩

/-- The readings determine the whole affine function exactly when the points span the space. For
two coordinates this says that the settings do not all lie on one line. -/
theorem determined_all_iff_affineSpan_eq_top [Finite ι] {x : ι → V} :
    (∀ f g : V →ᵃ[ℝ] ℝ, (∀ i, f (x i) = g (x i)) → f = g) ↔
      affineSpan ℝ (Set.range x) = ⊤ := by
  rw [← top_le_iff]
  constructor
  · intro h c _
    exact determined_iff_mem_affineSpan.1 fun f g hfg => by rw [h f g hfg]
  · intro h f g hfg
    ext c
    exact determined_iff_mem_affineSpan.2 (h (AffineSubspace.mem_top ℝ V c)) f g hfg

/-- **Design lower bound.** Let `C` be convex, and suppose no point of `C` can be scaled away from
`c` by more than `m` inside `C`. Then weights that extrapolate to `c` from points of `C` have
absolute sum at least `(m + 1) / (m - 1)`. -/
theorem ratio_le_sum_abs_weights [Fintype ι] {C : Set V} (hC : Convex ℝ C) {c : V} {m : ℝ}
    (hm : 1 < m) (hratio : ∀ y ∈ C, ∀ t : ℝ, c + t • (y - c) ∈ C → t ≤ m) {x : ι → V}
    (hx : ∀ i, x i ∈ C) {w : ι → ℝ} (h1 : ∑ i, w i = 1) (hc : ∑ i, w i • x i = c) :
    (m + 1) / (m - 1) ≤ ∑ i, |w i| := by
  have hm0 : 0 < m - 1 := sub_pos.2 hm
  let P := ∑ i, (w i)⁺
  let N := ∑ i, (w i)⁻
  have hN : 0 ≤ N := sum_nonneg fun i _ => negPart_nonneg _
  have hPN : P - N = 1 := by
    rw [← h1, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => posPart_sub_negPart _
  have habs : ∑ i, |w i| = P + N := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (posPart_add_negPart _).symm
  have hP : 0 < P := by linarith
  have hsplit : ∑ i, (w i)⁺ • x i - ∑ i, (w i)⁻ • x i = c := by
    rw [← hc, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_smul, posPart_sub_negPart]
  have hmemP : P⁻¹ • ∑ i, (w i)⁺ • x i ∈ C := by
    simpa [Finset.centerMass, P] using
      hC.centerMass_mem (t := univ) (fun i _ => posPart_nonneg (w i)) hP fun i _ => hx i
  rcases hN.eq_or_lt with hN0 | hN0
  · -- all weights are nonnegative, so `c` itself lies in `C` and can be scaled by anything
    exfalso
    have hz : ∑ i, (w i)⁻ • x i = 0 := sum_eq_zero fun i hi => by
      rw [(sum_eq_zero_iff_of_nonneg fun i _ => negPart_nonneg (w i)).1 hN0.symm i hi, zero_smul]
    have hP1 : P = 1 := by linarith
    have hcC : c ∈ C := by simpa [hP1, ← hsplit, hz] using hmemP
    have := hratio c hcC (m + 1) (by simpa using hcC)
    linarith
  · have hmemN : N⁻¹ • ∑ i, (w i)⁻ • x i ∈ C := by
      simpa [Finset.centerMass, N] using
        hC.centerMass_mem (t := univ) (fun i _ => negPart_nonneg (w i)) hN0 fun i _ => hx i
    have hPN' : P / N ≤ m := by
      by_contra! hlt
      set u := ∑ i, (w i)⁺ • x i
      set v := ∑ i, (w i)⁻ • x i
      have hu : u = c + v := by rw [← hsplit]; abel
      have hP' : P = 1 + N := by linarith
      have hy := hratio _ hmemP (P / N) (by
        convert hmemN using 1
        rw [hu, smul_sub, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hP.ne', smul_add,
          hP', add_div, add_smul, div_self hN0.ne', one_div]
        module)
      exact absurd hy (not_le.2 hlt)
    have hbound : P ≤ m * N := (div_le_iff₀ hN0).1 hPN'
    rw [habs, div_le_iff₀ hm0]
    nlinarith

/-- The two points `y` and `c + m • (y - c)` extrapolate to `c` with weights `m / (m - 1)` and
`-1 / (m - 1)`, whose absolute sum is `(m + 1) / (m - 1)`. -/
theorem two_point_weights {m : ℝ} (hm : 1 < m) (c y : V) :
    (m / (m - 1)) + (-1 / (m - 1)) = 1 ∧
      (m / (m - 1)) • y + (-1 / (m - 1)) • (c + m • (y - c)) = c ∧
      |m / (m - 1)| + |-1 / (m - 1)| = (m + 1) / (m - 1) := by
  have h : 0 < m - 1 := sub_pos.2 hm
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · have h₁ : c = ((m - 1) / (m - 1)) • c := by rw [div_self h.ne', one_smul]
    conv_rhs => rw [h₁]
    module
  · rw [neg_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    ring

/-- **Best design.** Points may be chosen, in any number, from a region `S`. If `m > 1` bounds
the scaling away from `c` inside the convex hull of `S`, and some `y` and `c + m • (y - c)` lie
in `S`, then `ε * ((m + 1) / (m - 1))` is the least error for the value at `c` over all finite
designs and all estimators. -/
theorem isLeast_designError {S : Set V} {c y : V} {m ε : ℝ} (hm : 1 < m) (hε : 0 ≤ ε)
    (hratio : ∀ u ∈ convexHull ℝ S, ∀ t : ℝ, c + t • (u - c) ∈ convexHull ℝ S → t ≤ m)
    (hy : y ∈ S) (hy' : c + m • (y - c) ∈ S) {K : Set (V →ᵃ[ℝ] ℝ)}
    (hK : ∀ δ, ∃ f, f + δ ∈ K ∧ f - δ ∈ K) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → V), (∀ i, x i ∈ S) ∧
      B ∈ guaranteedError (fun i => evalAt (x i)) (evalAt c) K ε}
      (ε * ((m + 1) / (m - 1))) := by
  constructor
  · obtain ⟨h1, h2, h3⟩ := two_point_weights hm c y
    refine ⟨2, ![y, c + m • (y - c)], by simp [Fin.forall_fin_two, hy, hy'],
      fun z => ∑ i, ![m / (m - 1), -1 / (m - 1)] i * z i, fun f _ z hz => ?_⟩
    have hw := forall_weighted_eval_iff (x := ![y, c + m • (y - c)]) (c := c)
      (w := ![m / (m - 1), -1 / (m - 1)])
    have := abs_weighted_sub_le (hw.2 ⟨by simpa using h1, by simpa using h2⟩) hz
    rwa [Fin.sum_univ_two (f := fun i => |_|), Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h3] at this
  · rintro B ⟨n, x, hx, hB⟩
    by_cases h : ∃ w : Fin n → ℝ, ∀ f, ∑ i, w i * evalAt (x i) f = evalAt c f
    · obtain ⟨w, hw, -, hleast⟩ := exists_isLeast_guaranteedError hε hK h
      obtain ⟨h1, h2⟩ := forall_weighted_eval_iff.1 hw
      exact (mul_le_mul_of_nonneg_left (ratio_le_sum_abs_weights (convex_convexHull ℝ S) hm hratio
        (fun i => subset_convexHull ℝ S (hx i)) h1 h2) hε).trans (hleast.2 hB)
    · rw [guaranteedError_eq_empty hε hK h] at hB
      exact absurd hB (Set.notMem_empty B)

end Affine

section Box

variable {κ : Type*}

/-- In the box `p j ≤ x j ≤ r j * p j` with positive `p`, no point can be scaled from the origin
by more than any one of the ratios `r j`. -/
theorem box_ratio_le {p r : κ → ℝ} (hp : ∀ j, 0 < p j) (j : κ) {u : κ → ℝ}
    (hu : u ∈ Set.Icc p (r * p)) {t : ℝ} (ht : 0 + t • (u - 0) ∈ Set.Icc p (r * p)) :
    t ≤ r j := by
  have h₁ := hu.1 j
  have h₂ : t * u j ≤ r j * p j := by simpa using ht.2 j
  by_contra! hlt
  have hpj := hp j
  have hr : 0 < t := by
    by_contra! h0
    have h₃ : p j ≤ t * u j := by simpa using ht.1 j
    nlinarith
  nlinarith

/-- **Best design in a box.** With any number of coordinates `x j ∈ [p j, r j * p j]`, the least
error for the intercept is governed by the smallest ratio `m = r j₀` alone, and the two settings
`p` and `m • p` attain it. -/
theorem isLeast_boxDesignError {p r : κ → ℝ} (hp : ∀ j, 0 < p j) {j₀ : κ} (h1 : 1 < r j₀)
    (hmin : ∀ j, r j₀ ≤ r j) {ε : ℝ} (hε : 0 ≤ ε) {K : Set ((κ → ℝ) →ᵃ[ℝ] ℝ)}
    (hK : ∀ δ, ∃ f, f + δ ∈ K ∧ f - δ ∈ K) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → κ → ℝ), (∀ i, x i ∈ Set.Icc p (r * p)) ∧
      B ∈ guaranteedError (fun i => evalAt (x i)) (evalAt 0) K ε}
      (ε * ((r j₀ + 1) / (r j₀ - 1))) := by
  have hhull : convexHull ℝ (Set.Icc p (r * p)) = Set.Icc p (r * p) :=
    (convex_Icc p (r * p)).convexHull_eq
  have hy : p ∈ Set.Icc p (r * p) :=
    ⟨le_rfl, fun j => le_mul_of_one_le_left (hp j).le (h1.le.trans (hmin j))⟩
  have hy' : (0 : κ → ℝ) + r j₀ • (p - 0) ∈ Set.Icc p (r * p) := by
    rw [sub_zero, zero_add]
    exact ⟨fun j => le_mul_of_one_le_left (hp j).le h1.le,
      fun j => mul_le_mul_of_nonneg_right (hmin j) (hp j).le⟩
  refine isLeast_designError h1 hε ?_ hy hy' hK
  rw [hhull]
  exact fun u hu t ht => box_ratio_le hp j₀ hu ht

end Box

end

end FormalChem.Foundations.BoundedErrorRecovery
