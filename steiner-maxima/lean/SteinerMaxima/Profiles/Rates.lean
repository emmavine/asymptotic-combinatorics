module

public import SteinerMaxima.Profiles.Shift

@[expose] public section

/-! The exact conditional equations for lines and planes. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings SteinerMatchings.Laws
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d r : ℕ} {E : System n} {s : Fin n → ℂ} {t a : ℝ}

theorem Pattern.tail (hp : Pattern s d t) (hn : d ≤ n) (hs : Honest E s)
    (hE : IsDesign d E) (hm : ∑ j, s j = -(n:ℂ)*t) (ha : t = 0 → a = 1) (i : Fin n) :
    moment (fixed E i (d-1)) (centered s t a) =
      (n:ℂ)^(d-1) * (rate d n a : ℂ) * conj (centered s t a i) := by
  cases hp with
  | ternary hc =>
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Complex.ofReal_zero,mul_zero] at hm
    have hh : ∑ j, s j^2 = 0 := by simp only [hc,← map_sum,hm,map_zero]
    rw [ha rfl,show centered s 0 1 = s by funext j; simp [centered]]
    change moment (fixed E i 2) s = _
    rw [hs.triple hn hE,hh,hm,hc]
    norm_num [rate]
    field_simp
    ring
  | projective hsq hr =>
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hbal : Balanced (fixed E i 2) := (Design.completion_balanced hn hE).tail i
    have hh : ∑ j, s j^2 = (n:ℂ) := by simp [hsq]
    change moment (fixed E i 2) (fun j => (a:ℂ)*(s j + ((1/n:ℝ):ℂ))) = _
    rw [scale_moment,shift_moment hbal hm,hs.triple hn hE,hh,hm,hsq]
    norm_num [centered,rate,hr]
    field_simp
    ring
  | binary hsq hr =>
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Complex.ofReal_zero,mul_zero] at hm
    rw [ha rfl,show centered s 0 1 = s by funext j; simp [centered]]
    change moment (fixed E i 3) s = _
    rw [hs.quad hn hE hm hsq hr,hr]
    norm_num [rate]
    left
    field_simp

end

end SteinerMaxima.Profiles
