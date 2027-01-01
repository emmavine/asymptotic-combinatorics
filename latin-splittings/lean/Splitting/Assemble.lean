module

/- The proof of `match_real` is adapted from ProperPlex/Probabilities/LowEnergy.lean. -/

public import Splitting.Interfaces
public import Splitting.RealTransfer

@[expose] public section

/-! # The law of the colours from a balanced weight -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer Colors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w k m : ℕ} {ok : ℕ → Prop} {Γ : Gauges A ok} {C : ℝ}
  {s : Stage V E r} {p : E → ℝ} {φ : V → ℝ}

theorem real_budget (hs : Scale n r) (I J : Finset (Fin r)) :
    I.card * (9 * ((r : ℝ)^3)^2 / (n : ℝ)^20) +
    J.card * (9 * ((r : ℝ)^3)^2 / (n : ℝ)^20) ≤ 1 / (n : ℝ)^10 := by
  have hn := hs.n_pos
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hJ : (J.card : ℝ) ≤ r := by exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin r)
  calc
    _ ≤ r * (9 * ((r : ℝ)^3)^2 / (n : ℝ)^20) +
        r * (9 * ((r : ℝ)^3)^2 / (n : ℝ)^20) := by gcongr
    _ = (18 * (r : ℝ)^7) / (n : ℝ)^20 := by ring
    _ ≤ _ := by
      have hb : 18 * r^7 ≤ n^10 :=
        (hs.pow_budget (by have := hs.large; omega : 18 ≤ r) (by decide : 7 < 1000)).trans
          (Nat.le_self_pow (by decide) _)
      field_simp
      exact_mod_cast hb

/-- Phases of low energy, once the phases of the list are matched. -/
theorem match_real (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (h : s.Final C n q A Γ ((n : ℝ)^20)) (hk : ok k)
    (hm : ∀ i, Fits p k (s.θ i) (s.rows A i) (9 * ((r : ℝ)^3)^2 / (n : ℝ)^20))
    (hp : ∀ v, starSum A p v = (k : ℝ)) (hz : ∀ e ∉ active A s.X, p e = 0)
    (hφ : restrictedEnergy A (active A s.X) φ ≤ (r : ℝ)^4) :
    Fits p k φ (residual A φ) (1 / (n : ℝ)^10) := by
  obtain ⟨I,J,ξ,ht,he⟩ := modeling hs hc hg h hk hφ
  have hI := Fits.sum I (fun i _ => hm i)
  have hJ := Fits.sum J (fun i _ => hm i)
  apply (((hI.sub hJ).mono (real_budget hs I J)).shift hp ξ).congr ht
  intro e
  by_cases ha : e ∈ active A s.X
  · rw [(he e ha).2]
  · simp only [hz e ha, zero_mul]

/-- Mixture of the balanced weight and of the average weight. -/
def blend (A : E → Finset V) (q w ρ : ℕ) (G : Finset E) (W : E → ℝ) (l : ℝ) (e : E) : ℝ :=
  (1 - l) * W e + l * meanWeight A q w ρ G e

theorem mean_scale (A : E → Finset V) (q w k : ℕ) (G : Finset E) (hρ : 0 < ρ) (e : E) :
    meanWeight A q w k G e = ((k : ℝ) / ρ) * meanWeight A q w ρ G e := by
  have : (ρ : ℝ) ≠ 0 := by positivity
  unfold meanWeight
  field_simp

/-- One colour. The weight is proportional to the blend, up to a small correction. -/
theorem colour (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) (hg : Geometry A n ρ q w)
    (ha : ArithmeticLaw A n q w (r ^ 50) ok) (h : s.Final C n q A Γ ((n : ℝ)^20))
    {W : E → ℝ} (hW : Balanced A n ρ q w s W) (l : ℝ) (hk : ok k) :
    ∃ f : E → ℝ, (∀ v, starSum A f v = (k : ℝ)) ∧ (∀ e ∉ active A s.X, f e = 0) ∧
      (∀ e, |f e - ((k : ℝ) / ρ) * blend A q w ρ (retained A s.X s.B) W l e| ≤ 1 / (r : ℝ)^3) ∧
      ∀ φ : V → ℝ, restrictedEnergy A (active A s.X) φ ≤ (r : ℝ)^4 →
        Fits f k φ (residual A φ) (1 / (n : ℝ)^10) := by
  let G := retained A s.X s.B
  have hρ := hg.degree_pos hs.n_pos
  have hρ' : (ρ : ℝ) ≠ 0 := by positivity
  have hG : 0 < G.card := lt_of_le_of_lt (Nat.zero_le _) (h.toValid.many hs hg)
  let g (e : E) : ℝ := ((k : ℝ) / ρ) * blend A q w ρ G W l e
  have gstar (v : V) : starSum A g v = (k : ℝ) := by
    have h₁ := hW.stars v
    have h₂ := meanWeight_star hg.law hG hg.weight_pos ρ v
    unfold starSum at h₁ h₂ ⊢
    simp only [g, blend, mul_add, sum_add_distrib, ← mul_sum, h₁]
    rw [show ∑ e ∈ star A v, meanWeight A q w ρ G e = (ρ : ℝ) from h₂]
    field_simp
    ring
  have gzero (e : E) (he : e ∉ active A s.X) : g e = 0 := by
    have h₁ := hW.support e he
    have h₂ := meanWeight_support (retained_supported hg.three s.X s.B q) w ρ e he
    simp only [g, blend, h₁, G, h₂, mul_zero, add_zero]
  let u (i : Fin r) : ℝ := k * (∑ v, s.θ i v) - ∑ e, g e * s.rows A i e
  have hh := h.toValid.many hs hg
  have hb := h.toValid.letter_bound (by have := hs.large; omega)
  have hcost := hs.reserve_cost hb (reserved_card hg.three hg.linear s.X)
  have hcomp := h.stable.compatible (retained_supported hg.three _ _ _) hh hcost ha
    (s.lifts A) hk
  have compat : Compatible A (active A s.X) (s.rows A) ((r : ℝ)^10) ((n : ℝ)^20) u := by
    intro a hu b hbd
    obtain ⟨z, hz⟩ := hcomp a hu b hbd
    refine ⟨z, ?_⟩
    rw [← hz, target_mix]
    have hmom := hW.moments a hu b hbd
    have e₁ : dot a u = k * (∑ v, mix s.θ a v) - ∑ e, g e * combination (s.rows A) a e := by
      rw [mix_total, ← combination_dual, dot]
      simp only [u, mul_sub, sum_sub_distrib]
      congr 1
      rw [dot, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [e₁]
    congr 1
    have e₂ (e : E) : g e * combination (s.rows A) a e =
        ((k : ℝ) / ρ) * ((1 - l) * (W e * combination (s.rows A) a e) +
          l * (meanWeight A q w ρ G e * combination (s.rows A) a e)) := by
      simp only [g, blend]
      ring
    have e₃ (e : E) : meanWeight A q w k G e * combination (s.rows A) a e =
        ((k : ℝ) / ρ) * (meanWeight A q w ρ G e * combination (s.rows A) a e) := by
      rw [mean_scale A q w k G hρ e]
      ring
    rw [sum_congr rfl fun e _ => e₂ e, sum_congr rfl fun e _ => e₃ e, ← mul_sum, ← mul_sum,
      sum_add_distrib, ← mul_sum, ← mul_sum, hmom]
    ring
  have hn := hs.n_pos
  have hr := hs.r_pos
  let _ : NeZero (n ^ 50) := ⟨by positivity⟩
  have hU : n ^ 20 ≤ n ^ 50 := Nat.pow_le_pow_right hn (by decide)
  have hM : 2 * r * n ^ 20 ≤ n ^ 50 := by
    calc
      _ ≤ n ^ 2 * n ^ 20 := Nat.mul_le_mul_right _ (by
        rw [pow_two]
        exact Nat.mul_le_mul ((show 2 ≤ r by have := hs.large; omega).trans hs.r_le) hs.r_le)
      _ = n ^ 22 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
  have hsize : (n ^ 50) ^ r < 2 ^ (r ^ 3) := by
    have hn' : n ≤ 2 ^ r := by have := hs.upper; omega
    have he : 50 * r * r < r ^ 3 := by
      have hh : 50 < r := by have := hs.large; omega
      calc
        _ < r*r*r := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hh hr) hr
        _ = _ := by ring
    calc
      _ ≤ ((2 ^ r) ^ 50) ^ r := Nat.pow_le_pow_left (Nat.pow_le_pow_left hn' _) _
      _ = 2 ^ (50 * r * r) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ < _ := Nat.pow_lt_pow_right (by decide) he
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := real_correction (M := n ^ 50) (l := r ^ 3)
    (by positivity) (by positivity) (by exact_mod_cast hU)
    (by rw [Fintype.card_fin]; exact_mod_cast hM) (by rw [Fintype.card_fin]; exact hsize) compat
  have hr' : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have stars (v : V) : starSum A (fun e => g e + c e) v = (k : ℝ) := by
    have h₁ := gstar v
    have h₂ := hc₂ v
    unfold starSum at h₁ h₂ ⊢
    rw [sum_add_distrib, h₁, h₂, add_zero]
  have supp (e : E) (he : e ∉ active A s.X) : g e + c e = 0 := by
    rw [gzero e he, hc₁ e he, add_zero]
  refine ⟨fun e => g e + c e, stars, supp, fun e => ?_, fun φ hφ => ?_⟩
  · rw [show g e + c e - ((k : ℝ) / ρ) * blend A q w ρ (retained A s.X s.B) W l e = c e by
      simp [g, G]]
    apply (hc₃ e).trans
    push_cast
    field_simp
    linarith
  · refine match_real hs hc hg h hk (fun i => ?_) stars supp hφ
    obtain ⟨z, hz⟩ := hc₄ i
    apply (turnDist_le_sub _ z).trans
    have he : (∑ e, (g e + c e) * s.rows A i e) - k * ∑ v, s.θ i v =
        (∑ e, c e * s.rows A i e) - u i := by
      simp only [u, add_mul, sum_add_distrib]
      ring
    rw [he]
    apply hz.trans
    push_cast
    gcongr
    have : (1 : ℝ) ≤ ((r : ℝ) ^ 3) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    linarith

end Splitting

end
