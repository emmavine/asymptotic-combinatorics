module

public import RainbowMatchings.Local.Pair

@[expose] public section

/-! The four-cycle contraction, including repeated vertices. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {a d u v : Fin n}

def eqCol (χ : Coloring n) (a d u v : Fin n) : ℝ :=
  if χ a d = χ u v then 1 else 0

def repeated (a d u v : Fin n) : ℝ := if a = v ∧ d = u then 1 else 0

lemma eqCol_nonneg (χ : Coloring n) (a d u v : Fin n) : 0 ≤ eqCol χ a d u v := by
  unfold eqCol; split <;> norm_num

lemma repeated_nonneg (a d u v : Fin n) : 0 ≤ repeated a d u v := by
  unfold repeated; split <;> norm_num

lemma cycle_deviation (h : Factorization s χ) (had : a ≠ d) (huv : u ≠ v)
    (hau : a ≠ u) (hdv : d ≠ v) :
    |eqCol χ a d u v * eqCol χ a u d v - cyc χ a d u v| ≤ repeated a d u v := by
  by_cases he : χ a d = χ u v
  · have hi : a = v ↔ d = u := by
      constructor
      · intro hav
        rw [← hav,h.symm u a] at he
        exact (h.row a).injective he
      · intro hdu
        rw [hdu,h.symm a u] at he
        exact (h.row u).injective he
    by_cases hav : a = v
    · have hdu := hi.mp hav
      simp [eqCol,cyc,repeated,hav,hdu,h.symm v u]
    · have hdu := mt hi.mpr hav
      simp [eqCol,cyc,repeated,had,huv,hau,hdv,he,hav,hdu]
  · simp [eqCol,cyc,he,repeated_nonneg]

lemma kernel_active (hn : 4 ≤ n) (h : Factorization s χ) (had : a ≠ d) (huv : u ≠ v) :
    K s χ a d u v = (eqCol χ a d u v - 1 / ((n:ℝ)-1)) / (n:ℝ)^2 := by
  rw [K_eq hn h]
  simp only [kernel,diag_iff h,had,huv,or_self,if_false,eqCol]
  ring

lemma product_deviation {x y z b m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (he : |x*y-z| ≤ b) :
    |(x-1/m)*(y-1/m)-z| ≤ b + (x+y)/m + 1/m^2 := by
  have h₁ : 0 ≤ (x+y)/m := by positivity
  have h₂ : 0 ≤ 1/m^2 := by positivity
  rw [show (x-1/m)*(y-1/m)-z = x*y-z - (x+y)/m + 1/m^2 by ring]
  rw [abs_le] at he ⊢
  constructor <;> linarith

def envelope (χ : Coloring n) (a d u v : Fin n) : ℝ :=
  (repeated a d u v + (eqCol χ a d u v + eqCol χ a u d v) / ((n:ℝ)-1) +
    1 / ((n:ℝ)-1)^2) / (n:ℝ)^4

lemma envelope_nonneg (hn : 4 ≤ n) (χ : Coloring n) (a d u v : Fin n) :
    0 ≤ envelope χ a d u v := by
  have hp := pred_pos hn
  have hr := repeated_nonneg a d u v
  have h₁ := eqCol_nonneg χ a d u v
  have h₂ := eqCol_nonneg χ a u d v
  unfold envelope; positivity

lemma product_cycle (hn : 4 ≤ n) (h : Factorization s χ) (a d u v : Fin n) :
    |K s χ a d u v * K s χ a u d v - cyc χ a d u v / (n:ℝ)^4| ≤
      envelope χ a d u v := by
  by_cases ha : a ≠ d ∧ u ≠ v ∧ a ≠ u ∧ d ≠ v
  · obtain ⟨had,huv,hau,hdv⟩ := ha
    rw [kernel_active hn h had huv,kernel_active hn h hau hdv]
    rw [div_mul_div_comm,show (n:ℝ)^2 * (n:ℝ)^2 = (n:ℝ)^4 by ring,
      ← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^4)]
    exact div_le_div_of_nonneg_right
      (product_deviation (eqCol_nonneg _ _ _ _ _) (eqCol_nonneg _ _ _ _ _)
        (pred_pos hn) (cycle_deviation h had huv hau hdv)) (by positivity)
  have he : cyc χ a d u v = 0 := if_neg fun hp => ha ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
  have hk : K s χ a d u v * K s χ a u d v = 0 := by
    by_cases had : a = d
    · simp [had,K]
    by_cases huv : u = v
    · simp [huv,K]
    by_cases hau : a = u
    · simp [hau,K]
    have hdv : d = v := by by_contra he; exact ha ⟨had,huv,hau,he⟩
    simp [hdv,K]
  rw [hk,he,zero_div,sub_zero,abs_zero]
  exact envelope_nonneg hn χ a d u v

lemma repeated_sum (n : ℕ) :
    ∑ a : Fin n, ∑ d, ∑ u, ∑ v, repeated a d u v = (n:ℝ)^2 := by
  have he (a d u : Fin n) :
      ∑ v, repeated a d u v = if d = u then 1 else 0 := by
    by_cases h : d = u <;> simp [repeated,h]
  simp only [he,sum_ite_eq,mem_univ,if_true,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  ring

lemma eqCol_sum (h : Factorization s χ) (a d u : Fin n) :
    ∑ v, eqCol χ a d u v = 1 := row_test h u (χ a d)

lemma envelope_sum (hn : 4 ≤ n) (h : Factorization s χ) :
    ∑ a, ∑ d, ∑ u, ∑ v, envelope χ a d u v ≤ 9/(n:ℝ)^2 := by
  have ht := n_pos hn
  have hp := pred_pos hn
  simp only [envelope,← sum_div,sum_add_distrib,eqCol_sum h,repeated_sum,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp
  nlinarith [n_four hn,sq_nonneg ((n:ℝ)-4)]

lemma contract_D (s : Fin n) (χ : Coloring n) :
    ∑ a, ∑ d, ∑ c, t s χ a d c * D s χ c a d =
      ∑ a, ∑ d, ∑ u, ∑ v, K s χ a d u v * K s χ a u d v := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  unfold D
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  unfold K
  rw [sum_mul]
  exact sum_congr rfl fun c _ => (mul_assoc _ _ _).symm

lemma cycle_bound (hn : 4 ≤ n) (h : Factorization s χ) :
    |(∑ a, ∑ d, ∑ c, t s χ a d c * D s χ c a d) - 8 * gamma χ / n| ≤ 9/(n:ℝ)^2 := by
  have ht := n_pos hn
  have he : 8 * gamma χ / n = ∑ a, ∑ d, ∑ u, ∑ v, cyc χ a d u v / (n:ℝ)^4 := by
    simp only [← sum_div]
    change 8 * ((∑ a, ∑ d, ∑ u, ∑ v, cyc χ a d u v) / 8 / (n:ℝ)^3) / n = _
    ring
  rw [contract_D,he]
  simp only [← sum_sub_distrib]
  refine le_trans ?_ (envelope_sum hn h)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
    (abs_triple_sum _).trans (sum_le_sum fun d _ => sum_le_sum fun u _ =>
      sum_le_sum fun v _ => product_cycle hn h a d u v))

end

end RainbowMatchings.Local
