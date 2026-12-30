module

public import SteinerMaxima.Profiles.Conditional

@[expose] public section

/-! Centering the binary directions in the two-place conditional moments. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings SteinerMatchings.Laws
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d r : ℕ} {E : System n} {s : Fin n → ℂ} {t a : ℝ}

theorem power_sum (s : Fin n → ℂ) (r : ℕ) :
    (∑ y : Word r n, ∏ j, s (y j)) = (∑ j, s j)^r := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin r) i => s i)).symm

theorem shift_moment {w : Table 2 n} (hw : Balanced w) (hs : ∑ j, s j = -(n:ℂ)*t) :
    moment w (fun j => s j + t) = moment w s - ((n:ℂ)*t)^2 := by
  let f (y : Word 2 n) := (t:ℂ)*s (y 0)
  let g (y : Word 2 n) := (t:ℂ)*(s (y 1) + t)
  have he (y : Word 2 n) :
      (∏ j, (s (y j) + t)) - ∏ j, s (y j) = f y + g y := by
    rw [Fin.prod_univ_two,Fin.prod_univ_two]
    unfold f g
    ring
  have hf := hw.proper 1 f (fun y z => by simp [f])
  have hg := hw.proper 0 g (fun y z => by simp [g])
  have hh : moment w (fun j => s j + t) - moment w s =
      (∑ j, (s j + t))^2 - (∑ j, s j)^2 := by
    rw [moment,moment,← power_sum (fun j => s j + t),← power_sum s,
      ← sum_sub_distrib,← sum_sub_distrib]
    simp only [← mul_sub,he,mul_add,sum_add_distrib,hf,hg]
  rw [sum_add_distrib,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linear_combination hh

theorem scale_moment (w : Table r n) (s : Fin n → ℂ) (a : ℝ) :
    moment w (fun i => (a:ℂ)*s i) = (a:ℂ)^r * moment w s := by
  simp only [moment,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The order of the character and the mean correction in each family. -/
inductive Pattern (s : Fin n → ℂ) : ℕ → ℝ → Prop where
  | ternary (cube : ∀ i, s i ^ 2 = conj (s i)) : Pattern s 3 0
  | projective (sq : ∀ i, s i ^ 2 = 1) (real : ∀ i, conj (s i) = s i) :
      Pattern s 3 (1/n)
  | binary (sq : ∀ i, s i ^ 2 = 1) (real : ∀ i, conj (s i) = s i) :
      Pattern s 4 0

def centered (s : Fin n → ℂ) (t a : ℝ) (i : Fin n) : ℂ := a * (s i + t)

def rate (d n : ℕ) (a : ℝ) : ℝ :=
  if d = 3 then a*(1-3/n) else (1-2/n)*(1-4/n)

theorem Honest.triple (hs : Honest E s) (hn : 3 ≤ n) (hE : IsDesign 3 E)
    (i : Fin n) :
    Profiles.moment (fixed E i 2) s =
    ((n:ℂ)-1)*(n-2) * conj (s i) + 2*(∑ j, s j)*s i + (∑ j, s j^2) - 2*s i^2 := by
  rw [hs.moment (by decide) hn hE,noRepeat_two,noRepeat_two]
  simp only [sum_erase_eq_sub (mem_univ i),Pi.one_apply,one_pow,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Honest.quad (hs : Honest E s) (hn : 4 ≤ n) (hE : IsDesign 4 E)
    (hm : ∑ i, s i = 0) (hsq : ∀ i, s i ^ 2 = 1) (hr : ∀ i, conj (s i) = s i) (i : Fin n) :
    Profiles.moment (fixed E i 3) s = (n:ℂ)*(n-2)*(n-4)*s i := by
  have hc (j) : s j ^ 3 = s j := by rw [pow_succ,hsq,one_mul]
  rw [hs.moment (by decide) hn hE,noRepeat_three,noRepeat_three]
  simp only [sum_erase_eq_sub (mem_univ i),Pi.one_apply,one_pow,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,hr,hsq,hc,hm,zero_sub]
  linear_combination hc i

end

end SteinerMaxima.Profiles
