module

public import SteinerMaxima.Geometry.Skeleton

@[expose] public section

/-! Uniform comparison of the two main terms after deleting one or two blocks. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

structure Sizes (d n : ℕ) : Prop where
  lower : 3 ≤ d
  upper : d ≤ 4
  large : 16 ≤ n
  divides : d ∣ n

theorem Sizes.full (h : Sizes d n) : d*(n/d) = n := Nat.mul_div_cancel' h.divides

theorem Sizes.two (h : Sizes d n) : 2 ≤ n/d := by
  have hd := h.lower
  exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    (by have := h.upper; have := h.large; omega)

theorem Sizes.first (h : Sizes d n) : d*(n/d-1)+d = n := by
  have hh : d*(n/d-1) + d = d*(n/d) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := h.two; omega : 1 ≤ n/d)]
  exact hh.trans h.full

theorem Sizes.second (h : Sizes d n) : d*(n/d-2)+2*d = n := by
  rw [Nat.mul_comm 2,← Nat.mul_add,Nat.sub_add_cancel h.two,h.full]

theorem Sizes.range (h : Sizes d n) : d ≤ n := by
  have := h.upper
  have := h.large
  omega

theorem Sizes.falling (h : Sizes d n) :
    (n:ℝ)^d ≤ 16*((n-d).descFactorial d:ℝ) := by
  have hd := h.upper
  have hn := h.large
  have hk : n ≤ 2*(n-d+1-d) := by omega
  have h2 : (2:ℕ)^d ≤ 16 := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hd
  have hh : n^d ≤ 16*(n-d).descFactorial d := by
    calc
      _ ≤ (2*(n-d+1-d))^d := Nat.pow_le_pow_left hk _
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul h2 (Nat.pow_sub_le_descFactorial _ _)
  exact_mod_cast hh

def factor (d n : ℕ) : ℝ := d.factorial * ((n+1-d:ℕ):ℝ)

theorem Sizes.factor_bound (h : Sizes d n) :
    ((n/d-1:ℕ):ℝ)*factor d n ≤ 24*(n:ℝ)^2 := by
  have hl := h.lower
  have hk : n/d-1 ≤ n := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have hc : d.factorial ≤ 24 := Nat.factorial_le h.upper
  unfold factor
  exact_mod_cast (calc
    (n/d-1)*(d.factorial*(n+1-d)) ≤ n*(24*n) := Nat.mul_le_mul hk
      (Nat.mul_le_mul hc (by omega))
    _ = 24*n^2 := by ring)

theorem Sizes.ratio_eq (h : Sizes d n) :
    oneCost d n * (((n/d-1:ℕ):ℝ)*factor d n) =
      twoCost d n * ((n-d).descFactorial d:ℝ) := by
  have hd := h.upper
  have hn := h.large
  have h1 : d*(n/d-1) = n-d := by have := h.first; omega
  have h2 : d*(n/d-2) = n-2*d := by have := h.second; omega
  have hh : (n-2*d).factorial*(n-d).descFactorial d = (n-d).factorial := by
    rw [show n-2*d = n-d-d by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  rw [oneCost,twoCost,mainTerm,mainTerm,h1,h2,Nat.descFactorial_self,Nat.descFactorial_self,
    ← hh,show n/d-1=n/d-2+1 by have := h.two; omega,Nat.factorial_succ,pow_succ]
  unfold factor
  have hp : 0 < n+1-d := by omega
  push_cast
  field_simp

theorem ratio : Ratio := by
  intro b m hl hu hm hd
  have h : Sizes b m := ⟨hl,hu,hm,hd⟩
  have h1 : 0 < oneCost b m := mainTerm_pos h.range h.first.le
  have h2 : 0 < twoCost b m := mainTerm_pos h.range h.second.le
  refine ⟨h1,h2,?_⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← mul_assoc,← pow_add,show 2+(b-2)=b by omega]
  have hh := congrArg (fun z : ℝ => 16*z) h.ratio_eq
  linarith only [hh,mul_le_mul_of_nonneg_right h.falling h2.le,
    mul_le_mul_of_nonneg_left h.factor_bound h1.le]

end

end SteinerMaxima.Geometry
