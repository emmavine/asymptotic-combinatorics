module

public import ArrayPermanents.Coefficients.CentralWords

@[expose] public section

/-! Exact readings of zero, one and two active rows. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


theorem readToken_sum (hn : 0 < n) (hj : j ≤ n) (f : Fin j → Fin n) :
    readToken f = ∑ t ∈ (univ : Finset (Fin j)).powerset, if Set.InjOn f (t : Set (Fin j))
      then NearTransversals.Moments.weight n t.card * (-1)^(j-t.card) else 0 := by
  rw [readToken_eq hn hj,NearTransversals.Words.projected_formula]
  exact sum_congr rfl fun t _ => by
    simp [prod_const,card_sdiff_of_subset (subset_univ t)]

theorem weight_one (hn : 0 < n) : NearTransversals.Moments.weight n 1 = 1 := by
  simp [NearTransversals.Moments.weight,hn.ne']

theorem weight_two (hn : 2 ≤ n) : NearTransversals.Moments.weight n 2 = (n:ℂ)/((n:ℂ)-1) := by
  have hn' : 0 < n := by omega
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  simp only [NearTransversals.Moments.weight,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
    Nat.cast_sub hn',Nat.cast_one,Nat.sub_zero,Nat.descFactorial_zero,mul_one]
  rw [sq,mul_comm ((n:ℂ)-1),mul_div_mul_left _ _ hh]

theorem read_zero (hn : 0 < n) (f : Fin 0 → Fin n) : readToken f = 1 := by
  rw [readToken_sum hn (by omega)]
  simp [NearTransversals.Moments.weight]

theorem read_one (hn : 0 < n) (f : Fin 1 → Fin n) : readToken f = 0 := by
  have hu : (univ : Finset (Fin 1)) = {0} := by decide
  rw [readToken_sum hn hn,hu,← insert_empty_eq,sum_powerset_insert (by simp)]
  simp [NearTransversals.Moments.weight,hn.ne']

def spike (t u : Fin n) : ℂ := (if t = u then 1 else 0) - 1/(n:ℂ)

theorem read_two (hn : 2 ≤ n) (f : Fin 2 → Fin n) :
    readToken f = (-(n:ℂ)/((n:ℂ)-1))*spike (f 0) (f 1) := by
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  have hn' : 0 < n := by omega
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have ht : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hi : Set.InjOn f (↑({0,1} : Finset (Fin 2)) : Set (Fin 2)) ↔ f 0 ≠ f 1 := by
    rw [← hu,coe_univ,Set.injOn_univ]
    constructor
    · exact fun h => h.ne (by decide)
    intro h i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (h he) | exact False.elim (h he.symm)
  rw [readToken_sum hn' hn,hu,sum_powerset_insert (by decide),← insert_empty_eq,
    sum_powerset_insert (by simp),sum_powerset_insert (by simp)]
  have he : NearTransversals.Moments.weight n 0 = 1 := by simp [NearTransversals.Moments.weight]
  simp only [powerset_empty,sum_singleton,card_empty,insert_empty_eq,card_singleton,
    card_pair (by decide : (0 : Fin 2) ≠ 1),hi,he,weight_one hn',weight_two hn]
  by_cases h : f 0 = f 1 <;> simp [spike,h] <;> field_simp
  ring

theorem mean_zero (hn : 0 < n) (w : Weights d n) : mean w 0 = 1 := by
  simp [mean,sample,read_zero hn]

theorem mean_one (hd : 0 < d) (hn : 0 < n) (w : Weights d n) : mean w 1 = 0 := by
  refine sum_eq_zero fun v _ => ?_
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ ⟨0,hd⟩) (read_one hn (column v _)))

end

end ArrayPermanents.Coefficients
