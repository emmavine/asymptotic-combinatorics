module

public import NearTransversals.PrincipalSums

@[expose] public section

/-! Uniform cost of forbidding intersections with the previously used letters. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]

structure Controlled (n d : ℕ) (a : ℝ) (q : Finset L → ℝ) : Prop where
  pos : 0 < n
  nonneg : ∀ S, 0 ≤ q S
  lo : 0 ≤ a
  hi : a ≤ 6
  total : ∑ S, q S ≤ a / (n:ℝ)^d
  loss : a / (n:ℝ)^d - ∑ S, q S ≤ 6 / ((n:ℝ)^d*n)
  point : ∀ x, ∑ S, q S * flag (x ∈ S) ≤ 108 / ((n:ℝ)^d*n)

structure SupportLaw (n : ℕ) (a b : ℝ) (μ : Finset L → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ μ S
  single : Controlled n 1 a (diagWeight μ)
  double : Controlled n 2 b (pairWeight μ)
  exact_single : (∑ S, diagWeight μ S) = a/n

variable {n d j : ℕ} {a b : ℝ} {μ q : Finset L → ℝ} {A : RowList L j}

theorem SupportLaw.draw_nonneg (h : SupportLaw n a b μ) (A : RowList L j) :
    0 ≤ draw μ A := prod_nonneg fun _ _ => h.nonneg _

theorem Controlled.fresh_pos (h : Controlled n d a q) (A : RowList L j) :
    0 ≤ fresh q A := sum_nonneg fun _ _ => by split <;> simp [h.nonneg]

theorem Controlled.fresh_le (h : Controlled n d a q) (A : RowList L j) :
    fresh q A ≤ a / (n:ℝ)^d := by
  refine le_trans (sum_le_sum (s := univ) ?_) h.total
  exact fun S _ => by split <;> simp [h.nonneg]

theorem fresh_omit (hq : ∀ S, 0 ≤ q S) (A : RowList L j) (S : Finset L) :
    q S - (if Avoid S A then q S else 0) ≤ ∑ i, ∑ x ∈ A i, q S * flag (x ∈ S) := by
  have hh (x : L) : 0 ≤ q S * flag (x ∈ S) := mul_nonneg (hq _) (flag_nonneg _)
  have hl (i : Fin j) : 0 ≤ ∑ x ∈ A i, q S * flag (x ∈ S) := sum_nonneg fun x _ => hh x
  by_cases hd : Avoid S A
  · rw [if_pos hd,sub_self]; exact sum_nonneg fun i _ => hl i
  rw [if_neg hd,sub_zero]
  obtain ⟨i,hi⟩ := not_forall.mp hd
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hi
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ x ∈ A i, q S * flag (x ∈ S))
    (fun i _ => hl i) (mem_univ i))
  refine le_trans ?_ (single_le_sum (f := fun x => q S * flag (x ∈ S)) (fun x _ => hh x) hx')
  rw [flag_pos hx,mul_one]

theorem Controlled.fresh_loss (h : Controlled n d a q) (hp : PureRows A) :
    a / (n:ℝ)^d - fresh q A ≤ 330*((j:ℝ)+1) / ((n:ℝ)^d*n) := by
  have he : (∑ S, q S) - fresh q A ≤
      ∑ i, ∑ x ∈ A i, ∑ S, q S * flag (x ∈ S) := by
    rw [fresh,← sum_sub_distrib]
    refine (sum_le_sum (s := univ) (fun S _ => fresh_omit h.nonneg A S)).trans_eq ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hh (i : Fin j) : ∑ x ∈ A i, ∑ S, q S * flag (x ∈ S) ≤
      3 * (108 / ((n:ℝ)^d*n)) := by
    refine (sum_le_sum fun x _ => h.point x).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.short i) (by positivity)
  have hu := he.trans (sum_le_sum fun i _ => hh i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have ht := add_le_add h.loss hu
  rw [sub_add_sub_cancel] at ht
  refine ht.trans ?_
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

end

end NearTransversals.Reveal
