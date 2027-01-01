module

public import FormalChem.SpectroscopyAndPhotochemistry.SpinEcho
public import Mathlib.Tactic

/-! # Arbitrary ideal refocusing trains

One initial gap a followed by one pulse per interior gap plus the first pulse.
In the local slope frame signed time grows at unit speed. Each pulse
replaces q by -q. The final gap is forced by refocusing, so every balanced
train is represented, including coincident pulses. Time and diffusion geometry
are evaluated segment by segment. Scaling to an attenuation assumes free
Gaussian diffusion in a constant gradient and instantaneous perfect pulses.
-/
@[expose] public section
namespace FormalChem.SpectroscopyAndPhotochemistry.PulseTiming
noncomputable section

def legal : ℝ → List ℝ → Prop
  | q, [] => 0 ≤ -q
  | q, d :: ds => 0 ≤ d ∧ legal (-(q + d)) ds

def duration : ℝ → List ℝ → ℝ
  | q, [] => -q
  | q, d :: ds => d + duration (-(q + d)) ds

def energy : ℝ → List ℝ → ℝ
  | q, [] => (-q) ^ 3 / 3
  | q, d :: ds => d ^ 3 / 12 + d * (q + d / 2) ^ 2 + energy (-(q + d)) ds

/-- Reference full spacing h, with half spacing on both ends. -/
def boundary (d h : ℝ) := (2 * d - h) ^ 2 * (2 * d + 2 * h) / 24

def excess (h : ℝ) : ℝ → List ℝ → ℝ
  | q, [] => boundary (-q) h
  | q, d :: ds => (d - h) ^ 2 * (d + 2 * h) / 12 + d * (q + d / 2) ^ 2 + excess h (-(q + d)) ds

def deviation (h : ℝ) : ℝ → List ℝ → ℝ
  | q, [] => (2 * (-q) - h) ^ 2 / 2
  | q, d :: ds => (d - h) ^ 2 + deviation h (-(q + d)) ds

def total (a : ℝ) (ds : List ℝ) := a + duration (-a) ds
def geometry (a : ℝ) (ds : List ℝ) := a ^ 3 / 3 + energy (-a) ds
def penalty (a h : ℝ) (ds : List ℝ) := boundary a h + excess h (-a) ds
def jitter (a h : ℝ) (ds : List ℝ) := (2 * a - h) ^ 2 / 2 + deviation h (-a) ds

lemma tail_identity (h q : ℝ) (ds : List ℝ) :
    energy q ds = excess h q ds + h ^ 2 * duration q ds / 4 -
      (2 * (ds.length : ℝ) + 1) * h ^ 3 / 12 := by
  induction ds generalizing q with
  | nil => simp only [energy, excess, duration, boundary, List.length_nil, Nat.cast_zero]; ring
  | cons d ds ih =>
    rw [energy, excess, duration, ih (-(q + d)), List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma gap_identity (a h : ℝ) (ds : List ℝ)
    (ht : total a ds = ((ds.length : ℝ) + 1) * h) :
    geometry a ds - total a ds ^ 3 / (12 * ((ds.length : ℝ) + 1) ^ 2) = penalty a h ds := by
  have _hn : (ds.length : ℝ) + 1 ≠ 0 := by positivity
  have hd : duration (-a) ds = ((ds.length : ℝ) + 1) * h - a := by
    unfold total at ht
    linarith
  rw [ht, geometry, tail_identity h, hd, penalty, boundary]
  field_simp
  ring

lemma tail_bound (h q : ℝ) (ds : List ℝ) (_hh : 0 < h) (ok : legal q ds) :
    0 ≤ deviation h q ds ∧ h / 6 * deviation h q ds ≤ excess h q ds := by
  induction ds generalizing q with
  | nil =>
    rw [legal] at ok
    rw [deviation, excess, boundary]
    constructor
    · positivity
    · linarith only [mul_nonneg (sq_nonneg (2 * (-q) - h)) ok]
  | cons d ds ih =>
    rw [legal] at ok
    obtain ⟨hd, rest⟩ := ok
    obtain ⟨ha, hb⟩ := ih _ rest
    rw [deviation, excess]
    constructor
    · positivity
    · linarith only [hb, mul_nonneg (sq_nonneg (d - h)) hd, mul_nonneg hd (sq_nonneg (q + d / 2))]

/-- The exact excess dominates a weighted sum of squared gap errors. -/
theorem robustness (a h : ℝ) (ds : List ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (ok : legal (-a) ds) :
    0 ≤ jitter a h ds ∧ h / 6 * jitter a h ds ≤ penalty a h ds := by
  obtain ⟨u,v⟩ := tail_bound h (-a) ds hh ok
  rw [jitter, penalty, boundary]
  constructor
  · positivity
  · linarith only [v, mul_nonneg (sq_nonneg (2 * a - h)) ha]

lemma deviation_zero (h q : ℝ) (ds : List ℝ) (hh : 0 < h) (ok : legal q ds)
    (hz : deviation h q ds = 0) : ∀ d ∈ ds, d = h := by
  induction ds generalizing q with
  | nil => simp
  | cons d ds ih =>
    rw [legal] at ok
    rw [deviation] at hz
    have hn := (tail_bound h _ ds hh ok.2).1
    have hd : d = h := by
      have hs : (d - h) ^ 2 = 0 := by linarith [sq_nonneg (d - h)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    subst d
    have hr : deviation h (-(q + h)) ds = 0 := by simpa using hz
    exact List.forall_mem_cons.mpr ⟨rfl, ih _ ok.2 hr⟩

lemma regular_tail (h : ℝ) (ds : List ℝ) (he : ∀ d ∈ ds, d = h) :
    excess h (-(h / 2)) ds = 0 ∧ duration (-(h / 2)) ds = (ds.length : ℝ) * h + h / 2 := by
  induction ds with
  | nil =>
    rw [excess, boundary, duration, List.length_nil, Nat.cast_zero]
    constructor <;> ring
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := List.forall_mem_cons.mp he
    subst d
    obtain ⟨u,v⟩ := ih hs
    rw [excess, duration, show -(h / 2) + h = h / 2 by ring, u, v, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    constructor <;> ring

/-- Sharp geometry bound at fixed total time, with full equality characterization. -/
theorem optimal (a h : ℝ) (ds : List ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (ok : legal (-a) ds) (ht : total a ds = ((ds.length : ℝ) + 1) * h) :
    total a ds ^ 3 / (12 * ((ds.length : ℝ) + 1) ^ 2) ≤ geometry a ds ∧
    (geometry a ds = total a ds ^ 3 / (12 * ((ds.length : ℝ) + 1) ^ 2) ↔
      a = h / 2 ∧ ∀ d ∈ ds, d = h) := by
  have hi := gap_identity a h ds ht
  obtain ⟨u,v⟩ := robustness a h ds ha hh ok
  refine ⟨by linarith [mul_nonneg (show 0 ≤ h / 6 by positivity) u], ?_⟩
  constructor
  · intro eq
    have hj : jitter a h ds = 0 := by
      by_contra hn
      have hp := mul_pos (show 0 < h / 6 by positivity) (lt_of_le_of_ne u (Ne.symm hn))
      linarith
    rw [jitter] at hj
    have hn := (tail_bound h _ ds hh ok).1
    have hs : (2 * a - h) ^ 2 = 0 := by linarith [sq_nonneg (2 * a - h)]
    exact ⟨by linarith [sq_eq_zero_iff.mp hs], deviation_zero h _ ds hh ok (by linarith)⟩
  · rintro ⟨rfl,he⟩
    rw [penalty, boundary, (regular_tail h ds he).1] at hi
    linarith

lemma regular_legal (h : ℝ) (hh : 0 < h) (ds : List ℝ) (he : ∀ d ∈ ds, d = h) :
    legal (-(h / 2)) ds := by
  induction ds with
  | nil => rw [legal]; linarith
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := List.forall_mem_cons.mp he
    subst d
    rw [legal, show -(h / 2) + h = h / 2 by ring]
    exact ⟨hh.le, ih hs⟩

theorem attained (h : ℝ) (hh : 0 < h) (k : ℕ) :
    let ds := List.replicate k h
    legal (-(h / 2)) ds ∧ total (h / 2) ds = ((k : ℝ) + 1) * h ∧
      geometry (h / 2) ds = (((k : ℝ) + 1) * h) ^ 3 / (12 * ((k : ℝ) + 1) ^ 2) := by
  intro ds
  have he : ∀ d ∈ ds, d = h := by
    intro d hd
    exact (List.mem_replicate.mp hd).2
  have hl : ds.length = k := List.length_replicate
  have ok := regular_legal h hh ds he
  have ht : total (h / 2) ds = ((ds.length : ℝ) + 1) * h := by
    rw [total, (regular_tail h ds he).2]
    ring
  have eq := (optimal (h / 2) h ds (by positivity) hh ok ht).2.mpr ⟨rfl, he⟩
  rw [ht, hl] at eq
  rw [hl] at ht
  exact ⟨ok,ht,eq⟩

/-- Minimum geometry at fixed duration plus a linear charge per pulse, in
geometry units. Index k counts interior gaps, hence k+1 pulses. -/
def charged (T c : ℝ) (k : ℕ) : ℝ :=
  T ^ 3 / (12 * ((k : ℝ) + 1) ^ 2) + c * ((k : ℝ) + 1)

/-- Exact saving from one more pulse before the charge. -/
def saving (T : ℝ) (k : ℕ) := charged T 0 k - charged T 0 (k + 1)

lemma saving_step (T c : ℝ) (k : ℕ) :
    charged T c (k + 1) - charged T c k = c - saving T k := by
  unfold saving charged
  rw [Nat.cast_succ]
  ring

/-- Diminishing returns are strict at every positive duration. -/
lemma saving_strict (T : ℝ) (ht : 0 < T) : StrictAnti (saving T) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  unfold saving charged
  simp only [Nat.cast_succ, zero_mul, add_zero]
  apply sub_pos.mp
  field_simp
  ring_nf
  positivity

/-- The fee interval is necessary and sufficient against *every* legal
refocusing train of the same duration. The one-pulse plan has no upper cap.
The endpoints allow ties. -/
theorem charged_optimal_iff (T c : ℝ) (ht : 0 < T) (k : ℕ) :
    (∀ (a : ℝ) (ds : List ℝ), 0 ≤ a → legal (-a) ds → total a ds = T →
      charged T c k ≤ geometry a ds + c * ((ds.length : ℝ) + 1)) ↔
    saving T k ≤ c ∧ (∀ i, i + 1 = k → c ≤ saving T i) := by
  constructor
  · intro best
    have reg (j : ℕ) : charged T c k ≤ charged T c j := by
      let h := T / ((j : ℝ) + 1)
      have hh : 0 < h := by unfold h; positivity
      have he : ((j : ℝ) + 1) * h = T := mul_div_cancel₀ T (by positivity)
      obtain ⟨ok, dur, geo⟩ := attained h hh j
      rw [he] at dur geo
      have b := best (h / 2) (List.replicate j h) (by positivity) ok dur
      rw [geo, List.length_replicate] at b
      exact b
    constructor
    · linarith [reg (k + 1), saving_step T c k]
    · intro i hi
      have e := saving_step T c i
      rw [hi] at e
      linarith [reg i]
  · rintro ⟨lo, up⟩ a ds ha ok dur
    have mono := (saving_strict T ht).antitone
    have bound (j : ℕ) : charged T c k ≤ charged T c j := by
      rcases le_total k j with hj | hj
      · induction j, hj using Nat.le_induction with
        | base => exact le_rfl
        | succ i hi ih =>
          linarith [(mono hi).trans lo, saving_step T c i]
      · suffices ∀ i, j ≤ i → i ≤ k → charged T c i ≤ charged T c j from
          this k hj le_rfl
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ i _ ih =>
          intro hik
          have he := (up (k - 1) (by omega)).trans (mono (show i ≤ k - 1 by omega))
          linarith [ih (by omega), saving_step T c i]
    let h := T / ((ds.length : ℝ) + 1)
    have hh : 0 < h := by unfold h; positivity
    have he : total a ds = ((ds.length : ℝ) + 1) * h := by
      rw [dur]
      exact (mul_div_cancel₀ T (by positivity)).symm
    have b := (optimal a h ds ha hh ok he).1
    rw [dur] at b
    exact (bound ds.length).trans (add_le_add b le_rfl)

theorem cpmg_bridge (a h D γ G : ℝ) (ds : List ℝ)
    (ht : total a ds = ((ds.length : ℝ) + 1) * h) :
    D * γ ^ 2 * G ^ 2 * geometry a ds -
      FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.cpmgExponent
        D γ G (total a ds) (ds.length + 1) = D * γ ^ 2 * G ^ 2 * penalty a h ds := by
  rw [FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.cpmgExponent_closed
    D γ G _ (Nat.succ_pos ds.length), Nat.cast_succ, ← gap_identity a h ds ht]
  ring

end
end FormalChem.SpectroscopyAndPhotochemistry.PulseTiming
