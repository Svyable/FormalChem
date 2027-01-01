module

public import FormalChem.ChemicalEngineering.FilmNonlinearInterface

/-!
# Sharp flux certificates from a pressure residual

An approximate flux can be checked by evaluating the forward pressure balance once.
A lower bound on every kinetic secant gives an improved error coefficient. Conversely,
that improved bound over all pairs of drives forces exactly the same kinetic restriction.
A linear jump attains the least uniform coefficient even if the class allows nonlinear laws.

## Physical Scope

- **Premise structure**. The existing `NonlinearInterface` supplies both film balances
  and the kinetic jump in the pressure convention of `FilmNonlinearInterface`.
- **Physical idealizations**. Two planar, steady, nonreacting films have fixed positive
  conductances, a positive Henry slope and a common signed flux.
- **Validity regime**. The residual bound uses a nondecreasing jump at an attained drive.
  The all-drive results assume continuity. The lower secant resistance is nonnegative.
- **Failure modes**. A tangent resistance at one point need not bound secants elsewhere.
  A pressure residual alone cannot control flux if the kinetic jump cancels the film drop.
- **Regime-independent results**. The scalar certificates use only pressure balance,
  positive series resistance and monotonicity. The residual is deterministic.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

noncomputable section

variable {a r N D : ℝ} {Φ : ℝ → ℝ}

/-- One evaluation at a trial flux bounds its error against any solution.
Equality holds exactly when the kinetic jump is unchanged. -/
theorem series_residual_bound (ha : 0 < a) (hΦ : Monotone Φ) (hb : a * N + Φ N = D)
    (x : ℝ) :
    |x - N| ≤ |a * x + Φ x - D| / a ∧
      (|x - N| = |a * x + Φ x - D| / a ↔ Φ x = Φ N) := by
  have h := series_secant_identity ha.le hΦ x N
  rw [hb] at h
  rw [le_div_iff₀ ha, eq_div_iff ha.ne', h, mul_comm _ a]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _), by simp [sub_eq_zero]⟩

/-- A larger effective resistance is valid for all inverse increments precisely when
the interface provides that additional resistance on every secant. -/
theorem seriesResponse_secant_iff (ha : 0 < a) (hr : 0 ≤ r) (hΦ : Monotone Φ)
    (hc : Continuous Φ) :
    (∀ d e, |seriesResponse a Φ d - seriesResponse a Φ e| ≤ |d - e| / (a + r)) ↔
      ∀ x y, r * |x - y| ≤ |Φ x - Φ y| := by
  have ht := add_pos_of_pos_of_nonneg ha hr
  have test (x y : ℝ) :
      |x - y| ≤ |a * x + Φ x - (a * y + Φ y)| / (a + r) ↔
        r * |x - y| ≤ |Φ x - Φ y| := by
    rw [le_div_iff₀ ht, series_secant_identity ha.le hΦ, mul_comm _ (a + r),
      add_mul, add_le_add_iff_left]
  constructor
  · intro h x y
    have hleft (t : ℝ) : seriesResponse a Φ (a * t + Φ t) = t :=
      Function.leftInverse_invFun (series_strictMono ha hΦ).injective t
    have hp := h (a * x + Φ x) (a * y + Φ y)
    rw [hleft, hleft] at hp
    exact (test x y).mp hp
  · intro h d e
    have hp := (test (seriesResponse a Φ d) (seriesResponse a Φ e)).mpr (h _ _)
    rwa [seriesResponse_balance ha hΦ hc, seriesResponse_balance ha hΦ hc] at hp

/-- Among all passive laws with lower secant resistance `r`, the best universal response
coefficient is exactly `1 / (a + r)`. Taking `r = 0` gives the film-only optimum. -/
theorem seriesResponse_uniform_bound_iff (ha : 0 < a) (hr : 0 ≤ r) (C : ℝ) :
    (∀ Ψ : ℝ → ℝ, Monotone Ψ → Continuous Ψ → Ψ 0 = 0 →
      (∀ x y, r * |x - y| ≤ |Ψ x - Ψ y|) →
        ∀ d e, |seriesResponse a Ψ d - seriesResponse a Ψ e| ≤ C * |d - e|) ↔
      1 / (a + r) ≤ C := by
  constructor
  · intro h
    let Ψ : ℝ → ℝ := fun t => r * t
    have hm : Monotone Ψ := fun _ _ hxy => mul_le_mul_of_nonneg_left hxy hr
    have hc : Continuous Ψ := continuous_const.mul continuous_id
    have hz : Ψ 0 = 0 := mul_zero _
    have hs (x y : ℝ) : r * |x - y| ≤ |Ψ x - Ψ y| := by
      unfold Ψ
      rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    have hp := h Ψ hm hc hz hs (a * 1 + Ψ 1) 0
    have h1 : seriesResponse a Ψ (a * 1 + Ψ 1) = 1 :=
      Function.leftInverse_invFun (series_strictMono ha hm).injective 1
    rw [h1, seriesResponse_zero ha hm hz] at hp
    have ht := add_pos_of_pos_of_nonneg ha hr
    apply (div_le_iff₀ ht).mpr
    simpa [Ψ, abs_of_pos ht] using hp
  · intro h Ψ hm hc _ hs d e
    have hp := (seriesResponse_secant_iff ha hr hm hc).mpr hs d e
    rw [div_eq_inv_mul] at hp
    rw [one_div] at h
    exact hp.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

variable {kG kL m pG cL ci pi : ℝ}

/-- Test a trial flux using the bulk coordinates. No surface data or continuity
assumption is required once a physical solution is given. -/
theorem NonlinearInterface.residual_bound (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (s : NonlinearInterface kG kL m Φ pG cL ci pi N) (x : ℝ) :
    let A := totalResistance kG kL m
    let err := |A * x + Φ x - (pG - m * cL)| / A
    |x - N| ≤ err ∧ (|x - N| = err ↔ Φ x = Φ N) := by
  have ha : 0 < totalResistance kG kL m := by
    rw [← resistiveTotal_zero hg hl hm]
    exact resistiveTotal_pos hg hl hm le_rfl
  exact series_residual_bound ha hΦ ((nonlinearInterface_iff hg hl hm).mp s).1 x

/-- Nonnegative bulk coordinates imply nonnegative surface coordinates in both directions. -/
theorem NonlinearInterface.surface_nonneg (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (hΦ : Monotone Φ) (h0 : Φ 0 = 0) (hp : 0 ≤ pG) (hc : 0 ≤ cL)
    (s : NonlinearInterface kG kL m Φ pG cL ci pi N) : 0 ≤ ci ∧ 0 ≤ pi := by
  obtain ⟨_, hci, hpi⟩ := (nonlinearInterface_iff hg hl hm).mp s
  have hk := s.kinetic
  rcases le_total 0 N with h | h
  · have hdrop := hΦ h
    rw [h0] at hdrop
    have hi : 0 ≤ ci := by
      rw [hci]
      exact add_nonneg hc (div_nonneg h hl.le)
    exact ⟨hi, by linarith only [mul_nonneg hm.le hi, hk, hdrop]⟩
  · have hdrop := hΦ h
    rw [h0] at hdrop
    have hi : 0 ≤ pi := by
      rw [hpi]
      exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg h hg.le).trans hp)
    exact ⟨nonneg_of_mul_nonneg_right (by linarith only [hi, hk, hdrop]) hm, hi⟩

end
end FormalChem.ChemicalEngineering.FilmTheory
