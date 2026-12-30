module

public import SteinerMatchings.Saturation.Reduction

@[expose] public section

/-! Single and double equalities under the independent product law. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

open Function

/-- Swap an extra letter with one prescribed coordinate. -/
def replaceSlot (i : Fin d) : Equiv.Perm (Word d n × Fin n) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem update_sum (i : Fin d) (F : Word d n → ℝ) :
    ∑ x, ∑ z, F (update x i z) = (n : ℝ) * ∑ x, F x := by
  have he := Equiv.sum_comp (replaceSlot (n := n) i) (fun p => F p.1)
  simpa only [Fintype.sum_prod_type, replaceSlot, Equiv.coe_fn_mk, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum] using he

def pairs (d : ℕ) : Finset (Finset (Fin d)) := univ.powersetCard 2

theorem pairs_card (d : ℕ) : ((pairs d).card : ℝ) = pairCount d := by
  simp [pairs, pairCount]

@[simp] theorem mem_pairs {P : Finset (Fin d)} : P ∈ pairs d ↔ P.card = 2 := by
  simp [pairs]

def hit (P : Finset (Fin d)) (x : Word d n) : ℝ :=
  if ∀ i ∈ P, ∀ j ∈ P, x i = x j then 1 else 0

theorem hit_nonneg (P : Finset (Fin d)) (x : Word d n) : 0 ≤ hit P x := by
  unfold hit
  split <;> norm_num

theorem hit_pair (i j : Fin d) (x : Word d n) :
    hit {i, j} x = if x i = x j then 1 else 0 := by
  by_cases h : x i = x j
  · simp [hit, h]
  · simp [hit, h]

theorem hit_unchanged {P : Finset (Fin d)} {i : Fin d} (hi : i ∉ P)
    (x : Word d n) (z : Fin n) : hit P (update x i z) = hit P x := by
  have he {j : Fin d} (hj : j ∈ P) : update x i z j = x j :=
    update_of_ne (by rintro rfl; contradiction) _ _
  have hh : (∀ a ∈ P, ∀ b ∈ P, update x i z a = update x i z b) ↔
      (∀ a ∈ P, ∀ b ∈ P, x a = x b) := by
    constructor
    · intro h a ha b hb
      simpa only [he ha, he hb] using h a ha b hb
    · intro h a ha b hb
      rw [he ha, he hb, h a ha b hb]
  simp only [hit, hh]

theorem hit_sum {P : Finset (Fin d)} (hP : P ∈ pairs d) {i : Fin d} (hi : i ∈ P)
    (F : Word d n → ℝ) (hf : ∀ x t, F (update x i t) = F x) :
    (n : ℝ) * (∑ x, hit P x * F x) = ∑ x, F x := by
  have hc : (P.erase i).card = 1 := by rw [card_erase_of_mem hi, mem_pairs.mp hP]
  obtain ⟨j, hj⟩ := card_eq_one.mp hc
  have hne : j ≠ i := (mem_erase.mp (show j ∈ P.erase i by rw [hj]; simp)).1
  have he : P = {i, j} := by rw [← hj, insert_erase hi]
  rw [← update_sum i, he]
  apply sum_congr rfl
  intro x _
  simp [hit_pair, update_of_ne hne, hf, ite_mul]

theorem single_sum {P : Finset (Fin d)} (hP : P ∈ pairs d) (n : ℕ) :
    (n : ℝ) * (∑ x : Word d n, hit P x) = (n : ℝ)^d := by
  obtain ⟨i, hi⟩ := card_pos.mp (by rw [mem_pairs.mp hP]; norm_num : 0 < P.card)
  simpa using hit_sum hP hi (fun _ : Word d n => 1) (by intros; rfl)

theorem double_sum {P Q : Finset (Fin d)} (hP : P ∈ pairs d) (hQ : Q ∈ pairs d)
    (hne : P ≠ Q) (n : ℕ) :
    (n : ℝ)^2 * (∑ x : Word d n, hit P x * hit Q x) = (n : ℝ)^d := by
  have hnot : ¬ P ⊆ Q := by
    intro hs
    exact hne (eq_of_subset_of_card_le hs (by rw [mem_pairs.mp hP, mem_pairs.mp hQ]))
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hnot
  rw [sq, mul_assoc, hit_sum hP hi (hit Q) (hit_unchanged hi'), single_sum hQ]

theorem row_update_sum (hv : Laws.linear v = 0) (i : Fin d) (x : Word d n) :
    ∑ z, rowValue v (update x i z) = 0 := by
  have he (z : Fin n) : rowValue v (update x i z) =
      (∏ j ∈ univ.erase i, Directions.scaled v (x j)) * Directions.scaled v z := by
    rw [rowValue, ← prod_erase_mul _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp only [he, ← mul_sum, sum_scaled_zero hv, mul_zero]

theorem zero_on_pair (hd : 4 ≤ d) (hn : 0 < n) (hv : Laws.linear v = 0)
    {P : Finset (Fin d)} (hP : P ∈ pairs d) :
    ∑ x : Word d n, hit P x * (rowValue v x).re = 0 := by
  have hc : P.card < (univ : Finset (Fin d)).card := by
    rw [mem_pairs.mp hP, card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hc
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)
  rw [mul_zero, ← update_sum i]
  apply sum_eq_zero
  intro x _
  simp only [hit_unchanged hi, ← mul_sum, ← Complex.re_sum, row_update_sum hv,
    Complex.zero_re, mul_zero]

end

end SteinerMatchings.Saturation
