module

public import PlexMaximum.Rare.Statement

@[expose] public section

/-! A telescoping product bounds the extra cost by an exponential in the square root. -/

namespace PlexMaximum.Rare

open NearTransversals Finset
open scoped Classical

noncomputable section

open Real

theorem square_bound {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    x^2+a^2 ≤ x^2 * ((x+a)^2 / (x*(x+2*a)))^4 := by
  rw [div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : x^2*(x+a)^(2*4) - (x^2+a^2)*(x*(x+2*a))^4 =
      x^2*(3*a^2*x^6+16*a^3*x^5+30*a^4*x^4+24*a^5*x^3+12*a^6*x^2+8*a^7*x+a^8) := by
    ring
  rw [← sub_nonneg,he]
  positivity

theorem segment (m a : ℕ) :
    ∏ i ∈ range m, ((i:ℝ)+1+a) = ((m+a).factorial:ℝ) / a.factorial := by
  induction m with
  | zero => simp [Nat.factorial_ne_zero]
  | succ m ih =>
    rw [prod_range_succ,ih,Nat.succ_add,Nat.factorial_succ]
    push_cast
    ring

theorem central_bound (m a : ℕ) :
    (∏ i ∈ range m, ((i:ℝ)+1+a)^2 / (((i:ℝ)+1)*((i:ℝ)+1+2*a))) ≤ 2^(2*a) := by
  have hd : (m+a).factorial^2 ≤ m.factorial * (m+(a+a)).factorial := by
    calc
      _ = (m+a).choose a * m.factorial * a.factorial * (m+a).factorial := by
        rw [Nat.add_choose_mul_factorial_mul_factorial,sq]
      _ ≤ (m+a+a).choose a * m.factorial * a.factorial * (m+a).factorial := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose a (Nat.le_add_right (m+a) a))))
      _ = _ := by
        rw [← add_assoc,← Nat.add_choose_mul_factorial_mul_factorial (m+a) a]
        ring
  have hd' : ((m+a).factorial:ℝ)^2 ≤ (m.factorial:ℝ) * (m+(a+a)).factorial := by
    exact_mod_cast hd
  have hf (k : ℕ) : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc : ((a+a).factorial:ℝ) ≤ 2^(2*a)*(a.factorial:ℝ)^2 := by
    have h : (a+a).factorial ≤ 2^(2*a)*a.factorial^2 := by
      conv_lhs => rw [← Nat.add_choose_mul_factorial_mul_factorial a a]
      rw [two_mul,sq,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    exact_mod_cast h
  have hu : ∏ i ∈ range m, ((i:ℝ)+1) = m.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial m
  rw [prod_div_distrib,prod_mul_distrib,prod_pow,segment,hu,
    show 2*(a:ℝ) = ((a+a:ℕ):ℝ) by push_cast; ring,segment]
  have h₁ := hf (a+a)
  have h₂ := hf a
  have h₃ := hf m
  have h₄ := hf (m+(a+a))
  field_simp
  nlinarith only [mul_le_mul hd' hc (hf _).le (by positivity)]

def extra (m : ℕ) : ℕ := ⌈√(6*(m:ℝ))⌉₊

theorem budget_bound {m : ℕ} (hm : 0 < m) :
    budget m ≤ (2/(m:ℝ))^m * (m.factorial:ℝ)^2 * (2^(2*extra m))^4 := by
  let a := extra m
  have ha : 6*(m:ℝ) ≤ (a:ℝ)^2 := (sqrt_le_iff.mp (Nat.le_ceil _)).2
  have hf (i : ℕ) :
      2*(m:ℝ)*(((i:ℝ)+1)/m)^2 + 12 ≤
        2/m * ((i:ℝ)+1)^2 * ((((i:ℝ)+1+a)^2 / (((i:ℝ)+1)*((i:ℝ)+1+2*a)))^4) := by
    calc
      _ = 2/(m:ℝ) * (((i:ℝ)+1)^2+6*m) := by field_simp; ring
      _ ≤ 2/(m:ℝ) * (((i:ℝ)+1)^2+(a:ℝ)^2) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc (2/(m:ℝ)) (((i:ℝ)+1)^2)]
        exact mul_le_mul_of_nonneg_left (square_bound (by positivity) (by positivity)) (by positivity)
  have hh := prod_le_prod₀ (s:=range m) (fun i _ => by positivity) (fun i _ => hf i)
  have hu : ∏ i ∈ range m, ((i:ℝ)+1) = m.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial m
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range,prod_pow,hu,prod_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (central_bound m a) 4) (by positivity))

end

end PlexMaximum.Rare
