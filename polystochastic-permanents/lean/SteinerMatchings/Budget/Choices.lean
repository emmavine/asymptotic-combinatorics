module

public import SteinerMatchings.Budget.Profiles

@[expose] public section

/-! The binomial cost of selecting the rows. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

def rowPrice (r R : ℕ) :=
  multiplier (r+2) R * Exposure.constant (r+2) * (((r+2+R:ℕ):ℝ) * exp 1)

def price (r R : ℕ) :=
  max 1 (Fintype.card (Kind r) * rowPrice r R)

theorem rowPrice_pos (r R : ℕ) : 0 < rowPrice r R := by
  have hm := mult_pos (r+2) R
  have hc := Exposure.constant_pos (r+2)
  unfold rowPrice
  positivity

theorem price_one (r R : ℕ) : 1 ≤ price r R := le_max_left _ _

theorem binomial (hk : k ≤ n) (hd : 4 ≤ d) (hb : 0 < β)
    (hs : β^2*n = (((d+R)*(j+p):ℕ):ℝ)) :
    ((k.choose j:ℕ):ℝ) * β^(2*j) ≤ ((((d+R:ℕ):ℝ) * exp 1))^(j+p) := by
  let A : ℝ := ((d+R:ℕ):ℝ)
  let M : ℝ := ((j+p:ℕ):ℝ)
  have hc : ((k.choose j:ℕ):ℝ) ≤ (n:ℝ)^j / j.factorial := by
    refine (Nat.choose_le_pow_div j k).trans ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _) (by positivity)
  have he : (n:ℝ)*β^2 = A*M := by
    rw [mul_comm,hs,Nat.cast_mul]
  have ha : 1 ≤ A := by unfold A; exact_mod_cast (show 1 ≤ d+R by omega)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ β^(2*j))).trans ?_
  rw [div_mul_eq_mul_div,pow_mul,← mul_pow,he,mul_pow,mul_div_assoc,mul_pow]
  have ht := Real.pow_div_factorial_le_exp M (by unfold M; positivity) j
  have hx : exp M = exp 1 ^ (j+p) := by unfold M; rw [← exp_nat_mul,mul_one]
  rw [hx] at ht
  exact mul_le_mul (pow_le_pow_right₀ ha (Nat.le_add_right _ _)) ht
    (by unfold M; positivity) (by positivity)

theorem Valid.single {a : Fin j → ℝ} {u : Choice r j}
    (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (b : Gains w v p H u a) (l : ℕ) :
    (∏ i, a i) * ‖Rows.item w D k p l v u‖ ≤
    rowPrice r R ^ (j+p) * β^p * damp (r+2) n (1-value w v) := by
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < r+2)).trans (by omega)
  have hb := g.moment.pos
  have hm := mult_pos (r+2) R
  have hc := Exposure.constant_pos (r+2)
  have hh := damp_pos (r+2) n (1-value w v)
  have hs := binomial (j := j) (p := p) (R := R) hkn g.dimension hb g.moment.square
  refine (g.item hf hk hR b l).trans ?_
  rw [rowPrice,mul_pow (multiplier _ _ * Exposure.constant _) (_ * exp 1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) hh.le

end Budget

end

end SteinerMatchings
