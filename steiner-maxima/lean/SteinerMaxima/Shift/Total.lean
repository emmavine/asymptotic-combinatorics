module

public import SteinerMaxima.Shift.Mass
public import SteinerMaxima.Shift.Pin

@[expose] public section

/-! Total charges for each kind of row. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

variable {P A R G : ℝ} {H S : Site n} {u : Phase n}
  {t : Table n} {g : Fin n → ℝ} {L : ℕ}

lemma Mass.free_price (m : Mass t) (hn : 0 < n) (hp : 1 ≤ P)
    (hr : 0 ≤ R) (hG : 0 ≤ G) (u : Phase n) (H : Site n) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * freePrice P R G u H x y a ≤
      400 * (100000 / (n:ℝ) * ((∑ x, loss u H x) * ∑ x, loss u H x) +
        200000 * (∑ x, loss u H x)/P + n*100000*(R*G/P^2)) +
        (4*P)^4 * 200000 := by
  have hp0 : 0 < P := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have ht : ∑ x, ∑ y, ∑ a, ‖t x y a‖ ≤ (n:ℝ)*100000 := by
    refine (sum_le_sum (s:=univ) (fun x _ => m.total hn x)).trans ?_
    simp
  have hb : ∑ x, ∑ y, ∑ a, ‖t x y a‖ * bad {x} y a ≤ 200000 := by
    refine (sum_le_sum (s:=univ) (fun x _ => m.collision x {x})).trans ?_
    simp only [card_singleton,Nat.cast_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn0.ne']
    norm_num
  have hh := m.cross (loss u H) (loss u H) (loss_nonneg u H) (loss_nonneg u H)
  have hl := m.lateral hn (loss u H) (loss_nonneg u H)
  have fe (x y : Fin n) (a : Tail n) :
      ‖t x y a‖ * freePrice P R G u H x y a =
        400 * (‖t x y a‖ * (loss u H x * loss u H y) +
          ‖t x y a‖ * (loss u H x + loss u H y)/P +
          ‖t x y a‖ * (R*G/P^2)) +
          (4*P)^4 * (‖t x y a‖ * bad {x} y a) := by
    unfold freePrice
    ring
  simp only [fe, sum_add_distrib, ← mul_sum, ← sum_div]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hh
    (div_le_div_of_nonneg_right hl hp0.le)) ?_) (by norm_num))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

lemma Mass.pin_price (m : Mass t) (hn : 0 < n) (hp : 1 ≤ P)
    (hr : 0 ≤ R) (hG : 0 ≤ G) (u : Phase n) (H S : Site n) (x : Fin n)
    (hg : ∑ y, ‖t x y none‖ * g y ≤ g x / 1000000) :
    ∑ y, ∑ a, ‖t x y a‖ * pinPrice P R G g u H S y a ≤
      (4000 * (100000 / (n:ℝ) * ∑ y, loss u H y) + 100000 * (400 * (R*G)/P^2)) +
        (2/P) * R * (g x / 1000000) +
        (4*P)^3 * penalties R G S.card * (100000*(1+(S.card:ℝ))/n) := by
  have hp0 : 0 < P := by linarith
  have hp' : 0 ≤ penalties R G S.card := by unfold penalties; split <;> positivity
  have fe (y : Fin n) (a : Tail n) :
      ‖t x y a‖ * pinPrice P R G g u H S y a =
        (2000 * (‖t x y a‖ * loss u H y + ‖t x y a‖ * loss u H (second y a)) +
          ‖t x y a‖ * (400 * (R*G)/P^2)) +
          (2/P)*R*(if a = none then ‖t x y a‖ * g y else 0) +
          (4*P)^3 * penalties R G S.card * (‖t x y a‖ * bad S y a) := by
    unfold pinPrice
    split <;> ring
  have hl := m.linear x (loss u H) (loss_nonneg u H)
  simp only [fe, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
  refine add_le_add (add_le_add (add_le_add ?_ ?_)
    (mul_le_mul_of_nonneg_left hg (by positivity)))
    (mul_le_mul_of_nonneg_left (m.collision x S) (by positivity))
  · rw [m.second_eq x (loss u H)]
    linarith
  · simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (m.total hn x) (by positivity)

end Shift

end

end SteinerMaxima
