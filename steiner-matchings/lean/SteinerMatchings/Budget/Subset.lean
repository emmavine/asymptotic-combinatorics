module

public import SteinerMatchings.Budget.Choices

@[expose] public section

/-! An estimate for any family of profiles with a common lower bound on the gain. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

variable {s : Finset (Choice r j)} {G : ℝ}

theorem count_le (s : Finset (Choice r j)) (p : ℕ) :
    (s.card:ℝ) ≤ (Fintype.card (Kind r):ℝ) ^ (j+p) := by
  have he : s.card ≤ Fintype.card (Kind r)^j := by
    simpa [Choice,Fintype.card_fun] using card_le_univ s
  have hp : (1:ℕ) ≤ Fintype.card (Kind r) := Fintype.card_pos
  exact_mod_cast he.trans (Nat.pow_le_pow_right hp (Nat.le_add_right j p))

theorem units_nonneg (n p : ℕ) : 0 ≤ Scalar.units n p := by
  unfold Scalar.units
  split <;> positivity

theorem Valid.sum (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (l : ℕ) (hG : 0 ≤ G)
    (b : ∀ u ∈ s, ∃ a : Fin j → ℝ, Gains w v p H u a ∧ G ≤ ∏ i, a i) :
    G * (Scalar.units n p * ‖∑ u ∈ s, Rows.item w D k p l v u‖) ≤
    Scalar.size (price r R) (r+2) R n j p * damp (r+2) n (1-value w v) := by
  have hu (u) (hu : u ∈ s) :
      G * ‖Rows.item w D k p l v u‖ ≤
      rowPrice r R ^ (j+p) * β^p * damp (r+2) n (1-value w v) := by
    obtain ⟨a,ha,hg⟩ := b u hu
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (g.single hf hk hR ha _)
  rw [mul_left_comm,Scalar.size,← g.scale,mul_assoc (Scalar.units n p) (price r R ^ (j+p)),
    mul_assoc (Scalar.units n p) (_ * β^p)]
  refine mul_le_mul_of_nonneg_left ?_ (units_nonneg _ _)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hG).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  have hb := g.moment.pos
  have he := rowPrice_pos r R
  have hh := damp_pos (r+2) n (1-value w v)
  have hc := mul_le_mul_of_nonneg_right (count_le s p) (pow_nonneg he.le (j+p))
  rw [← mul_pow] at hc
  have ht := hc.trans (pow_le_pow_left₀ (by positivity)
    (show (Fintype.card (Kind r):ℝ) * rowPrice r R ≤ price r R from le_max_right _ _) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hh.le

end Budget

end

end SteinerMatchings
