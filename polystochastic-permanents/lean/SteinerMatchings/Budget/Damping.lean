module

public import SteinerMatchings.Budget.Stretch

@[expose] public section

/-! The unselected powers pay for the defect with room to spare. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

def damp (d n : ℕ) (τ : ℝ) := exp (-((n:ℝ)*τ)/(8*d))

theorem damp_pos (d n : ℕ) (τ : ℝ) : 0 < damp d n τ := exp_pos _

theorem damp_le (d n : ℕ) (hτ : 0 ≤ τ) : damp d n τ ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by positivity))

theorem power_bound {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x^m ≤ exp ((m:ℝ)*(x-1)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp (x-1)]) _

theorem allowance_rate (hd : 4 ≤ d) (hb : 0 < β) (ht : 0 ≤ τ)
    (b : Scalar.Ready d H β τ) (n R : ℕ) :
    amount n R H β τ ≤ (n:ℝ)*τ/(8*d) + R := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := allowance hd hb b (le_refl 1) b.one (fun _ : (1:ℕ) = 1 => rfl)
  rw [amount,mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (by positivity) he.small)
  rw [le_div_iff₀ (by positivity)]
  have hh : 64 * d * (H^6 * β) ≤ 1 := by linarith [b.pay]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ)*τ by positivity)]

theorem residual_power (hd : 4 ≤ d) (hv : 0 ≤ τ) {u : ℕ}
    (hu : n ≤ 2*d*u) :
    (u:ℝ)*(-τ) + (n:ℝ)*τ/(8*d) ≤ -((n:ℝ)*τ)/(8*d) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : (n:ℝ) ≤ 2*d*(u:ℝ) := by exact_mod_cast hu
  have hh := mul_le_mul_of_nonneg_right he hv
  field_simp
  nlinarith only [hh,show 0 ≤ (n:ℝ)*τ by positivity]

theorem Valid.remainder (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card = n) (hR : 4*R ≤ n) :
    value w v = 1 ∨ n ≤ 2*(r+2)*(k-j) := by
  rcases hf with ⟨rfl,_⟩|⟨_,rfl⟩
  · left
    rw [value,center_eval g.data.bal g.data.order (by omega),Complex.one_re]
  right
  have hu := g.moment.cube
  have hD := g.deleted
  rw [mul_assoc,Nat.mul_sub]
  have hb : (r+2)*j + p ≤ (r+2+R)*(j+p) := by
    rw [Nat.mul_add]
    refine Nat.add_le_add (Nat.mul_le_mul_right j (by omega)) ?_
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem Valid.discount (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card = n) (hR : 4*R ≤ n) :
    value w v ^ (k-j) * exp (amount n R H β (1-value w v)) ≤
      exp R * damp (r+2) n (1-value w v) := by
  refine (mul_le_mul_of_nonneg_right (power_bound g.data.pos.le _) (exp_pos _).le).trans ?_
  rw [damp,← exp_add,← exp_add,exp_le_exp]
  have hh := allowance_rate g.dimension g.moment.pos (sub_nonneg.mpr g.data.le) g.ready n R
  rcases g.remainder hf hk hR with he|hu
  · rw [he] at hh ⊢
    simpa using hh
  · have hs := residual_power g.dimension (sub_nonneg.mpr g.data.le) hu
    linarith

end Budget

end

end SteinerMatchings
