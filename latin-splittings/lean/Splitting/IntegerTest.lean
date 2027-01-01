module

public import Splitting.Near

@[expose] public section

/-! # The inequality for an integral combination of the list -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {ok : ℕ → Prop} {Γ : Gauges A ok} {C : ℝ}
  {s : Stage V E r}

/-- Positive part on free cells, absolute value on retained cells. -/
def size (D G : Finset E) (z : E → ℝ) : ℝ := (∑ e ∈ G, |z e|) + ∑ e ∈ D \ G, max (z e) 0

/-- Moment of the best weight with no margin. -/
def peak (D G : Finset E) (z : E → ℝ) : ℝ := (∑ e ∈ G, z e) + ∑ e ∈ D \ G, max (z e) 0

theorem size_nonneg (D G : Finset E) (z : E → ℝ) : 0 ≤ size D G z :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => le_max_right _ _)

/-- Coarse range of the average weight. -/
theorem mean_range (hs : Scale n r) (hg : Geometry A n ρ q w) (h : s.Valid C n q A Γ) :
    (∀ e ∈ active A s.X, 1 / 3 ≤ meanWeight A q w ρ (retained A s.X s.B) e ∧
      meanWeight A q w ρ (retained A s.X s.B) e ≤ 2) ∧
    (∀ e ∈ retained A s.X s.B, |meanWeight A q w ρ (retained A s.X s.B) e - 1| ≤ 1) ∧
    ∀ e ∉ active A s.X, meanWeight A q w ρ (retained A s.X s.B) e = 0 := by
  have hρ := hg.degree_pos hs.n_pos
  have hρ' : (ρ : ℝ) ≠ 0 := by positivity
  have hr : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have small : 75 / (r : ℝ) ^ 3 ≤ 1 / 6 := by
    have h₁ : (1000 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
    rw [div_le_iff₀ (by positivity)]
    linarith
  have mean (e : E) (he : e ∈ active A s.X) :
      |meanWeight A q w ρ (retained A s.X s.B) e - factor A s.X s.B e / 2| ≤ 1 / 6 := by
    have := mean_bound hs hg h le_rfl e he
    rw [div_self hρ', mul_one] at this
    exact this.trans small
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨m₁, m₂⟩ := abs_le.mp (mean e he)
    obtain ⟨f₁, f₂⟩ := active_factor hg.three s.B he
    constructor <;> linarith
  · have := mean e (retained_active hg.three _ _ he)
    rw [retained_factor hg.three he, div_self (by norm_num : (2 : ℝ) ≠ 0)] at this
    linarith
  · exact meanWeight_support (retained_supported hg.three _ _ _) _ _ _ he

/-- Moment of the average weight against an integral remainder. -/
theorem mean_remainder (hg : Geometry A n ρ q w) {G : Finset E} (hG : 0 < G.card)
    {j : E → ℤ} {J : ℤ} (hstar : ∀ v, starSum A j v = J) (hz : ∀ e ∈ G, j e = 0) :
    ∑ e, meanWeight A q w ρ G e * (j e : ℝ) = (3 * ρ / w : ℝ) * J := by
  have hn : (G.card : ℝ) ≠ 0 := by positivity
  rw [meanWeight_eval]
  have he (f : E) (hf : f ∈ G) : psi A q (fun e => (j e : ℝ)) f = 3 * J := by
    rw [psi_expansion, hz f hf, Int.cast_zero, mul_zero, sub_zero, cellSum]
    have (v : V) : starSum A (fun e => (j e : ℝ)) v = J := by
      rw [← hstar v]
      simp [starSum]
    rw [sum_congr rfl fun v _ => this v, sum_const, hg.three f, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  field_simp

theorem mean_potential (hg : Geometry A n ρ q w) {G : Finset E} (hG : 0 < G.card)
    (b : V → ℝ) : ∑ e, meanWeight A q w ρ G e * cellSum A b e = (ρ : ℝ) * ∑ v, b v := by
  simp only [cellSum, mul_sum]
  rw [← swap_stars A (fun e v => meanWeight A q w ρ G e * b v)]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]
  exact congrArg (· * b v) (meanWeight_star hg.law hG hg.weight_pos ρ v)

/-- The inequality for an integral relation, in terms of residuals. -/
theorem integer_test (hs : Scale n r) (hc : C ≤ (r : ℝ) ^ 2) (hg : Geometry A n ρ q w)
    (h0 : ok 0) (h : s.Final C n q A Γ ((n : ℝ) ^ 20)) (core : Core A n r ρ q w)
    (a : Fin r → ℤ) (b : V → ℝ)
    (hrel : ∃ P, ∀ f ∈ retained A s.X s.B, psi A q (combination (s.rows A) a) f = P)
    (hsmall : ∑ e ∈ active A s.X, |combination (s.rows A) a e - cellSum A b e| ≤ (r : ℝ) ^ 40)
    {z : E → ℝ} (hz : ∀ e ∈ active A s.X, z e = combination (s.rows A) a e - cellSum A b e) :
    ∑ e, meanWeight A q w ρ (retained A s.X s.B) e * z e ≤
      peak (active A s.X) (retained A s.X s.B) z +
        1 / (2 * (r : ℝ) ^ 3) * size (active A s.X) (retained A s.X s.B) z := by
  set G := retained A s.X s.B with hGdef
  set D := active A s.X with hDdef
  have hGD : G ⊆ D := retained_active hg.three _ _
  have hcommon : Common A n r s.X G := common hs hc hg h h0
  have many := h.toValid.many hs hg
  have hG : 0 < G.card := lt_of_le_of_lt (Nat.zero_le _) many
  obtain ⟨P, hP⟩ := hrel
  have hl := mix_lifts (s.lifts A) a
  obtain ⟨y, hy, hyD, hcost⟩ := fill_reserved hl b D
  have total : ∑ e, |y e - cellSum A b e| ≤ ((r ^ 50 : ℕ) : ℝ) := by
    have h₁ : ((univ \ D).card : ℝ) ≤ (r : ℝ) ^ 48 := by
      exact_mod_cast reserved_few hs hg hcommon
    have h₂ : r ^ 40 + r ^ 48 ≤ r ^ 50 := by
      have h₃ := hs.le_pow (show 40 ≤ 48 by decide)
      have h₄ := hs.pow_step (show 2 ≤ r by have := hs.large; omega) (show 48 < 50 by decide)
      omega
    have h₂' : (r : ℝ) ^ 40 + (r : ℝ) ^ 48 ≤ ((r ^ 50 : ℕ) : ℝ) := by exact_mod_cast h₂
    linarith
  have psiG (f : E) (hf : f ∈ G) : psi A q y f = P :=
    ((retained_supported hg.three _ _ q).change hf hyD).trans (hP f hf)
  obtain ⟨f₀, hf₀⟩ := card_pos.mp hG
  have hp : Turns P (w * ∑ v, mix s.θ a v) := by
    rw [← psiG f₀ hf₀]
    exact hy.psi_turns hg.law f₀
  have hclose := close_of_frequent hg.law hg.three hg.reg hg.q_le hg.degree_hi total many psiG
  have hV : Nonempty V := by
    obtain ⟨v, _⟩ := card_pos.mp (show 0 < (A f₀).card by rw [hg.three f₀]; decide)
    exact ⟨v⟩
  obtain ⟨j, J, hR⟩ := exists_remainder hg.law hg.three hg.reg hg.q_le hg.degree_hi total
    hy hp hclose hV.some
  have hj0 (e : E) (he : e ∈ G) : j e = 0 := by
    have := hR.value e
    rw [psiG e he, sub_self] at this
    exact_mod_cast this.symm
  have hq : 0 < q := by
    have := hg.q_lo
    have := hg.degree_lo
    have : 1000 ≤ n := hs.large.trans hs.r_le
    omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let β : V → ℝ := fun v => q * (b v - offset A q y P v)
  have key (e : E) (he : e ∈ D) : (j e : ℝ) - cellSum A β e = q * z e := by
    have h₁ := offset_cell hg.three hq y P e
    rw [hR.value e] at h₁
    have h₂ : cellSum A β e = q * (cellSum A b e - cellSum A (offset A q y P) e) := by
      simp [β, cellSum, mul_sum, sum_sub_distrib, mul_sub]
    rw [h₂, h₁, hz e he, hyD e he]
    field_simp
    ring
  have keyG (e : E) (he : e ∈ G) : -cellSum A β e = q * z e := by
    rw [← key e (hGD he), hj0 e he, Int.cast_zero, zero_sub]
  have absorbed := core s.X G hcommon hGD _ y P j J hy hR hj0 β
  have e₁ : ∑ e ∈ G, -cellSum A β e = q * ∑ e ∈ G, z e := by
    rw [mul_sum]
    exact sum_congr rfl keyG
  have e₂ : ∑ e ∈ D \ G, max ((j e : ℝ) - cellSum A β e) 0 =
      q * ∑ e ∈ D \ G, max (z e) 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [key e (mem_sdiff.mp he).1, mul_max_of_nonneg _ _ hq'.le, mul_zero]
  have e₃ : ∑ e ∈ G, |cellSum A β e| = q * ∑ e ∈ G, |z e| := by
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [← abs_neg, keyG e he, abs_mul, abs_of_pos hq']
  have outside := (mean_range hs hg h.toValid).2.2
  have e₄ : (3 * ρ / w : ℝ) * J - ρ * ∑ v, β v =
      q * ∑ e, meanWeight A q w ρ G e * z e := by
    rw [← mean_remainder hg hG hR.same hj0, ← mean_potential hg hG β, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ D
    · rw [← mul_sub, key e he]
      ring
    · rw [outside e he]
      ring
  unfold room at absorbed
  rw [e₁, e₂, e₃, e₄] at absorbed
  apply le_of_mul_le_mul_left _ hq'
  unfold peak size
  linarith

end Splitting

end
