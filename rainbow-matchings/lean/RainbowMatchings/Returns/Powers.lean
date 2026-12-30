module

public import RainbowMatchings.Returns.Expansion
public import RainbowMatchings.Returns.Uniform

@[expose] public section

/-! Iterated transitions with a simultaneous bound for every available power of the dimension. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- A common factor for each bounded-size transition. -/
def rate (K : ℕ) : ℝ := 4 + 40*(K:ℝ)

lemma rate_ge (K : ℕ) : 1 ≤ rate K := by
  unfold rate
  linarith [Nat.cast_nonneg (α := ℝ) K]

lemma rate_nonneg (K : ℕ) : 0 ≤ rate K := le_trans zero_le_one (rate_ge K)

/-- Each step consumes at most two available marks and gains one unit in the
    inequality controlling powers. The offset is three for the unit vector and
    four for the nonempty part of the actual sums. -/
def Profile (F : Vec n) (H K ξ i : ℕ) (B : ℝ) : Prop :=
  ∀ d S, marks d S + 2*i ≤ K → ∀ r ≤ H, 4*r ≤ marks d S + ξ+i →
    |F d S| ≤ B / (n:ℝ)^r

variable {F : Vec n} {H K ξ i j : ℕ} {B : ℝ}

lemma unit_profile (H K : ℕ) : Profile (unitVec : Vec n) H K 3 0 1 := by
  intro d S _ r _ hr
  rw [unitVec]
  split
  · rw [show r = 0 by omega, pow_zero, div_one, abs_one]
  · rw [abs_zero]
    positivity

lemma marked_profile (hn : 100000000000*(H+1) ≤ n) (hf : Factorization s χ)
    (hw : window n j K) :
    Profile (marked s χ j) H K 4 0 (major H * (1/16:ℝ)^j) := by
  intro d S hk r hr ht
  exact marked_bound hn hf d S (by unfold window at *; omega) r hr ht

lemma hit_power (hn : 4 ≤ n) (hB : 0 ≤ B) (r : ℕ) :
    B / (n:ℝ)^(r-1) ≤ n * (B / (n:ℝ)^r) := by
  have ht := n_pos hn
  cases r with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, div_one]
    exact le_mul_of_one_le_left hB (by linarith [n_four hn])
  | succ r =>
    rw [Nat.succ_sub_one, pow_succ]
    exact le_of_eq (by field_simp)

lemma row_cost (hn : 4 ≤ n) (hB : 0 ≤ B) {k : ℕ} (hk : k ≤ K) (r : ℕ) :
    4*(B / (n:ℝ)^r) + 40*(k:ℝ)/n*(n * (B / (n:ℝ)^r)) ≤
      rate K * B / (n:ℝ)^r := by
  have ht := n_pos hn
  have he : 40*(k:ℝ)/n*(n * (B / (n:ℝ)^r)) = 40*(k:ℝ)*(B / (n:ℝ)^r) := by
    field_simp
  rw [he, ← add_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : (k:ℝ) ≤ K := by exact_mod_cast hk
  unfold rate
  linarith

lemma Profile.next (hn : 4 ≤ n) (hf : Factorization s χ) (hB : 0 ≤ B)
    (h : Profile F H K ξ i B) : Profile (step s χ F) H K ξ (i+1) (rate K * B) := by
  intro d S hk r hr ht
  refine le_trans ?_ (row_cost hn hB (show marks d S ≤ K by omega) r)
  apply step_bound hn hf (by positivity) (by positivity)
  constructor
  · intro d' T h₁ h₂
    exact h d' T (by omega) r hr (by omega)
  · intro d' T h₁ h₂
    exact (h d' T (by omega) (r-1) (by omega) (by omega)).trans (hit_power hn hB r)

theorem run_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hB : 0 ≤ B)
    (h : Profile F H K ξ 0 B) (i : ℕ) :
    Profile (run s χ i F) H K ξ i ((rate K)^i * B) := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ i ih =>
    rw [run_succ, pow_succ', mul_assoc]
    exact Profile.next hn hf (mul_nonneg (pow_nonneg (rate_nonneg K) _) hB) ih

theorem eval_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hB : 0 ≤ B)
    (h : Profile F H K ξ 0 B) (hk : 3 + 2*i ≤ K)
    (r : ℕ) (hr : r+1 ≤ H) (ht : 4*(r+1) ≤ 3+ξ+i) :
    |evalRow s χ i F| ≤ (rate K)^i * B / (n:ℝ)^r := by
  have hp := run_bound hn hf hB h i
  have hr' := rate_nonneg K
  have hn' := n_pos hn
  refine (readout_bound hn hf (F := run s χ i F)
    (u := (rate K)^i * B / (n:ℝ)^(r+1)) (by positivity) ?_).trans_eq ?_
  · intro d S he
    exact hp d S (by omega) (r+1) hr (by omega)
  · rw [pow_succ]
    field_simp

lemma coeff_bound (hn : 4 ≤ n) (hf : Factorization s χ) (hk : 3 + 2*i ≤ K) :
    |coeff s χ i| ≤ (rate K)^i / (n:ℝ)^((i+2)/4) := by
  have hh := eval_bound hn hf zero_le_one (unit_profile ((i+2)/4+1) K) hk
    ((i+2)/4) le_rfl (by omega)
  rw [mul_one] at hh
  exact hh

lemma remainder_bound {h : ℕ} (hn : 100000000000*(h+2+1) ≤ n) (hf : Factorization s χ)
    (hk : 3 + 2*(4*h+1) ≤ K) (hw : window n j K) :
    |evalRow s χ (4*h+1) (marked s χ j)| ≤
      (rate K)^(4*h+1) * (major (h+2) * (1/16:ℝ)^j) / (n:ℝ)^(h+1) := by
  have hm : 0 ≤ major (h+2) := le_trans zero_le_one (major_ge _)
  exact eval_bound (by omega) hf (by positivity) (marked_profile hn hf hw) hk
    (h+1) le_rfl (by omega)

end

end RainbowMatchings.Returns
