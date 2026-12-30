module

public import PerfectCovers.Stability.Regular

@[expose] public section

/-! A large commuting core and a global bound for the exceptional cells. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {U : NormalRows L} {q : ℝ} {R : Fin n → Equiv.Perm (Fin n)}

theorem miss_nonneg (R : Fin n → Equiv.Perm (Fin n)) (x z y : Fin n) : 0 ≤ miss R x z y := by
  unfold miss
  split <;> norm_num

theorem exact_commutation {x z : Fin n} (h : mistakes R x z < 1) :
    R x * R z = R z * R x := by
  ext y : 1
  change R x (R z y) = R z (R x y)
  by_contra ht
  have he := single_le_sum (s := univ) (f := miss R x z)
    (fun t _ => miss_nonneg R x z t) (mem_univ y)
  have he' : miss R x z y < 1 := he.trans_lt h
  simp [miss,ht] at he'

theorem get_core (ha : AlmostCommuting U.row q) (hq : q ≤ 1/16) :
    Nonempty (Core U) := by
  obtain ⟨d,hd,hs,hm⟩ := ha
  let G := univ.filter fun x => d x ≤ 1/4
  have hc : (3:ℝ)*n ≤ 4*G.card := by
    have hg : (n:ℝ) ≤ G.card + 4*(∑ x, d x) := calc
      (n:ℝ) = ∑ _ : Fin n, (1:ℝ) := by simp
      _ ≤ ∑ x, ((if d x ≤ 1/4 then (1:ℝ) else 0) + 4*d x) := by
        apply sum_le_sum
        intro x _
        split <;> linarith [hd x]
      _ = _ := by rw [sum_add_distrib, ← sum_filter, ← mul_sum]; simp [G]
    have hn : (0:ℝ) ≤ n := by positivity
    linarith [mul_le_mul_of_nonneg_right hq hn]
  refine ⟨⟨G, by exact_mod_cast hc, ?_⟩⟩
  intro x hx z hz
  exact exact_commutation ((hm x z).trans_lt (by
    linarith [(mem_filter.mp hx).2,(mem_filter.mp hz).2]))

/-- Total commutation errors in a single cell, before restriction to the core. -/
def budget (R : Fin n → Equiv.Perm (Fin n)) (x y : Fin n) : ℝ :=
  ∑ z, miss R x z y

theorem budget_nonneg (R : Fin n → Equiv.Perm (Fin n)) (x y : Fin n) :
    0 ≤ budget R x y := sum_nonneg fun z _ => miss_nonneg R x z y

theorem budget_total (ha : AlmostCommuting R q) :
    ∑ y, ∑ x, budget R x y ≤ 2*q*n*n := by
  obtain ⟨d,hd,hs,hm⟩ := ha
  calc
    _ = ∑ x, ∑ z, mistakes R x z := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ x, ∑ z, (d x + d z) := sum_le_sum fun x _ => sum_le_sum fun z _ => hm x z
    _ = 2 * n * (∑ x, d x) := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)*n)]

end Stability

end

end PerfectCovers
