module

public import PerfectCovers.Stability.Model
public import PerfectCovers.Stability.Core

@[expose] public section

/-! Every disagreement debits at least half the order in two columns. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {U : NormalRows L} {q : ℝ} {R : Fin n → Equiv.Perm (Fin n)}

theorem small_pivot (hn : 0 < n) (ha : AlmostCommuting R q) :
    ∃ t, ∑ p : Cell n, (budget R p.1 p.2 + budget R p.1 t) ≤ 4*q*n*n := by
  let B := fun y => ∑ x, budget R x y
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨t,_,ht⟩ := exists_min_image univ B univ_nonempty
  refine ⟨t, ?_⟩
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ y, (B y + B t) := sum_congr rfl fun y _ => sum_add_distrib
    _ ≤ ∑ y, (B y + B y) := sum_le_sum fun y hy => add_le_add le_rfl (ht y hy)
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h : ∑ y, B y ≤ 2*q*n*n := budget_total ha
      linarith

namespace Core
variable (G : Core U)

theorem working_lower (x y : Fin n) :
    (G.rows.card:ℝ) ≤ (G.working x y).card + budget U.row x y := by
  calc
    _ = ∑ _ ∈ G.rows, (1:ℝ) := by simp
    _ = ∑ z ∈ G.rows,
        ((if U.row x (U.row z y) = U.row z (U.row x y) then (1:ℝ) else 0)
          + miss U.row x z y) := by
      apply sum_congr rfl
      intro z _
      unfold miss
      split <;> norm_num
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun z _ _ => miss_nonneg U.row x z y)

theorem charge (t : Fin n) {p : Cell n} (hp : p ∈ editSet L (G.model t)) :
    (n:ℝ)/2 ≤ budget U.row p.1 p.2 + budget U.row p.1 t := by
  have he : ¬ n < (G.working p.1 p.2).card + (G.working p.1 t).card :=
    fun ht => (mem_filter.mp hp).2 (G.agrees t _ _ ht)
  have he' : ((G.working p.1 p.2).card:ℝ) + (G.working p.1 t).card ≤ n := by
    exact_mod_cast not_lt.mp he
  have hg : (3:ℝ)*n ≤ 4*G.rows.card := by exact_mod_cast G.size
  linarith [G.working_lower p.1 p.2, G.working_lower p.1 t]

include G in
theorem near (hn : 0 < n) (ha : AlmostCommuting U.row q) :
    ∃ A : Square n, Isotope A ∧ (editDistance L A:ℝ) ≤ 8*q*n := by
  obtain ⟨t,h⟩ := small_pivot hn ha
  refine ⟨G.model t,G.isotope t,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)/2)
  calc
    _ = ∑ _ ∈ editSet L (G.model t), (n:ℝ)/2 := by simp [editDistance]
    _ ≤ ∑ p ∈ editSet L (G.model t), (budget U.row p.1 p.2 + budget U.row p.1 t) :=
      sum_le_sum fun _ hp => G.charge t hp
    _ ≤ ∑ p : Cell n, (budget U.row p.1 p.2 + budget U.row p.1 t) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
        add_nonneg (budget_nonneg ..) (budget_nonneg ..)
    _ ≤ _ := h
    _ = _ := by ring

end Core

theorem close_of_rows (hn : 0 < n) (hk : κ ≤ 1/1000000) (h : GoodRows L κ) :
    Close L κ := by
  obtain ⟨U,ha⟩ := h
  obtain ⟨G⟩ := get_core ha (by linarith)
  obtain ⟨A,hA,hL⟩ := G.near hn ha
  exact ⟨A,hA,by linarith⟩

end Stability

end

end PerfectCovers
