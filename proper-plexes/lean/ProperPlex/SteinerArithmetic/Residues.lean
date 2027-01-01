module

public import ProperPlex.SteinerArithmetic.Exact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A good centre with a residue of order dividing three -/

@[expose] public section

namespace ProperPlex.SteinerArithmetic

open Finset

abbrev Colour := ZMod 18

/-- Partner of a point with the same residue as the centre. -/
def partner (a : Colour) : Colour := -(a + a)

theorem partner_cycle (a : Colour) :
    partner (partner (partner (partner a))) = partner a := by
  calc
    _ = partner a + (18 : Colour) * a := by unfold partner; ring
    _ = _ := by rw [show (18 : Colour) = 0 by decide, zero_mul, add_zero]

theorem exchange (a u w : Colour) (hs : a + (u + w) = 0) :
    (if u = a then 1 else 0) + (if w = a then 1 else 0) =
      (if u = partner a then 1 else 0) + (if w = partner a then 1 else 0) := by
  have he (x y : Colour) (h : a + (x + y) = 0) : x = a ↔ y = partner a := by
    unfold partner
    constructor <;> intro hx <;> linear_combination h - hx
  simp only [he u w hs, he w u (by rw [add_comm w u]; exact hs)]
  rw [add_comm]

/-- Four strict decreases are impossible, since the first and fourth
images under the partner map coincide. -/
theorem descent {n : ℕ} (hn : 10 ^ 12 ≤ n) (c : Colour → ℕ)
    (htotal : (∑ a, c a) = n)
    (hdrop : ∀ a, n < 24 * c a → a ≠ partner a → c (partner a) + 1 = c a) :
    ∃ a, n < 24 * c a ∧ 3 * a = 0 := by
  have hex : ∃ a, n ≤ 18 * c a := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => h a)
    rw [← mul_sum, htotal, sum_const, smul_eq_mul, card_univ, ZMod.card] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨a, ha⟩ := hex
  by_contra! h
  have hd (b : Colour) (hb : n < 24 * c b) : c (partner b) + 1 = c b := by
    refine hdrop b hb ?_
    intro hfix
    apply h b hb
    unfold partner at hfix
    linear_combination hfix
  have h₁ := hd a (by omega)
  have h₂ := hd (partner a) (by omega)
  have h₃ := hd (partner (partner a)) (by omega)
  have h₄ := hd (partner (partner (partner a))) (by omega)
  rw [partner_cycle] at h₄
  omega

namespace Rounding

variable {n K : ℕ} {B : System n} {d : Data B K} (r : Rounding d)

def count (a : Colour) : ℕ := #{v | r.res v = a}

theorem count_sum : (∑ a, r.count a) = n := by
  unfold count
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem good_colour {a : Colour} (ha : n < 24 * r.count a) :
    ∃ v, r.res v = a ∧ d.Good v := by
  obtain ⟨v, hv, hg⟩ := d.good_in _ ha
  exact ⟨v, (mem_filter.mp hv).2, hg⟩

/-- Within every pair on a good star the counts of the centre colour
and its partner agree. The centre contributes the extra point. -/
theorem drop (a : Colour) (ha : n < 24 * r.count a) (hne : a ≠ partner a) :
    r.count (partner a) + 1 = r.count a := by
  obtain ⟨v, hv, hg⟩ := r.good_colour ha
  let f (b : Colour) (u : Fin n) : ℕ := if r.res u = b then 1 else 0
  have hrest : (∑ u ∈ univ.erase v, f a u) = ∑ u ∈ univ.erase v, f (partner a) u := by
    rw [← sum_partners d.hB v (f a), ← sum_partners d.hB v (f (partner a))]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨u, w, huw, hp⟩ := partners d.hB he
    have hs := (r.block_exact hg he).1
    rw [cell_of_partners r.res he huw hp, hv] at hs
    rw [hp, sum_pair huw, sum_pair huw]
    exact exchange _ _ _ hs
  have hsplit (b : Colour) : r.count b = (∑ u ∈ univ.erase v, f b u) + f b v := by
    rw [sum_erase_add _ _ (mem_univ v)]
    exact card_filter _ _
  rw [hsplit (partner a), hsplit a, hrest]
  simp [f, hv, hne]

theorem residue_sum : (∑ v, r.res v) = 0 := by
  obtain ⟨a, ha, hfix⟩ := descent d.order r.count r.count_sum r.drop
  obtain ⟨v, hv, hg⟩ := r.good_colour ha
  have hq : q n • r.res v = 0 := by
    obtain ⟨k, hk⟩ := d.three_dvd_q
    rw [hv, hk, nsmul_eq_mul, Nat.cast_mul, mul_comm (↑(3 : ℕ) : Colour), mul_assoc,
      Nat.cast_ofNat, hfix, mul_zero]
  have he := d.star_cell v r.res
  rw [hq, zero_add] at he
  rw [← he]
  exact sum_eq_zero fun e he => (r.block_exact hg he).1

end Rounding

end ProperPlex.SteinerArithmetic
