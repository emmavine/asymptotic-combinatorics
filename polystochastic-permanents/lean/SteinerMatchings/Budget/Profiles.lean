module

public import SteinerMatchings.Budget.Blend

@[expose] public section

/-! Averaging the projected readings with the actual coefficients of a profile. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

open SteinerMatchings.Localization (bracket)
open Exposure (slots readSlot)

variable {a : Fin j → ℝ} {u : Choice r j}

theorem Valid.fold (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (u : Choice r j) :
    let M := bundle w v p u
    value w v ^ (k-j) * ‖bracket (n-D.card) (build (n-D.card) M v) (Laws.test D)‖ ≤
    (multiplier (r+2) R ^ (j+p) * damp (r+2) n (1-value w v)) *
      ∑ x, ‖Rows.coeff M x‖ * Exposure.weight β (light R H β (1-value w v) D v) (masks M) x := by
  intro M
  have he := Sectors.bracket_sum (m := n-D.card) (univ : Finset (Index j p → Word (r+2) n))
    (fun x => Sectors.word (n-D.card) v (slots (masks M)) (readSlot x))
    (Rows.coeff M) (fun _ _ => word_poly _ _ _ _) (Laws.test_poly D)
  unfold build
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg g.data.pos.le _)).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hs : (slots (masks M)).card ≤ (r+2)*(j+p) := by
    simpa only [index_size] using Exposure.slots_upper (masks M)
  rw [norm_mul,mul_left_comm _ ‖Rows.coeff M x‖,mul_left_comm (multiplier _ _ ^ _ * _) ‖Rows.coeff M x‖]
  exact mul_le_mul_of_nonneg_left (g.letters hf hk hR _ _ hs) (norm_nonneg _)

theorem Valid.read (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (b : Gains w v p H u a) :
    let M := bundle w v p u
    (∏ i, a i) * (value w v ^ (k-j) * ‖bracket (n-D.card) (build (n-D.card) M v)
      (Laws.test D)‖) ≤
    (multiplier (r+2) R ^ (j+p) * damp (r+2) n (1-value w v)) *
      (Exposure.constant (r+2) ^ (j+p) * β^(2*j+p)) := by
  intro M
  refine (mul_le_mul_of_nonneg_left (g.fold hf hk hR u) b.pos).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.average b) (mul_nonneg
    (pow_nonneg (mult_pos _ _).le _) (damp_pos _ _ _).le)

theorem Valid.item (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (b : Gains w v p H u a) (l : ℕ) :
    (∏ i, a i) * ‖Rows.item w D k p l v u‖ ≤
    (multiplier (r+2) R * Exposure.constant (r+2)) ^ (j+p) *
      ((k.choose j:ℕ) * β^(2*j)) * β^p * damp (r+2) n (1-value w v) := by
  by_cases hh : degree (bundle w v p u) ≤ l
  · simp only [Rows.item,if_pos hh,norm_mul,prefactor_norm g.data]
    rw [mul_assoc ((k.choose j:ℕ):ℝ),mul_left_comm,mul_pow]
    refine (mul_le_mul_of_nonneg_left (g.read hf hk hR b)
      (Nat.cast_nonneg (α := ℝ) (k.choose j))).trans_eq ?_
    rw [pow_add]
    ring
  · rw [item_zero hh,norm_zero,mul_zero]
    have hm := mult_pos (r+2) R
    have hc := Exposure.constant_pos (r+2)
    have hd := damp_pos (r+2) n (1-value w v)
    have hb := g.moment.pos
    positivity

end Budget

end

end SteinerMatchings
