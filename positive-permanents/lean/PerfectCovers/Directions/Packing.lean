module

public import PerfectCovers.Directions.Bridge

@[expose] public section

/-! A bound approaching the dimension as the threshold approaches one. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox NearTransversals.Geometry

namespace Directions

variable {n : ℕ} {u z q : Point n} {ε : ℝ} {w : Array3 n}

/- The two Gram comparisons refine the two estimates in NearTransversals.PeakCount. -/
variable {I : Type*} [Fintype I] {U : I → Point n}

theorem gram_lower (hp : ∀ a, Peak w ε (U a)) (hw : Polystochastic w) (hn : 0 < n)
    (he : 0 ≤ ε) (hs : ε ≤ 1/10000) (i : Fin 3) :
    (1-4*ε) * mass U i ≤ gram (fun a => doubleLift w i (U a)) := by
  have hh := gram_mono (fun a => projection w i (U a)) (fun a => deviation w i (U a))
    (fun a => doubleLift w i (U a)) (fun a b => split_inner (hp a) (hp b) hw hn i)
  refine le_trans ?_ hh
  rw [mass_eq,gram,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [projected_norm hw hn,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hx : 0 ≤ 1-ε := by linarith
  have ha := mul_le_mul (hp a).1.2 (hp b).1.2 hx (norm_nonneg _)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hx hx) ha 2)
  rw [← sq,← pow_mul]
  rw [show (1-ε)^(2*2) = 1-4*ε + (ε*(ε-2))^2 + 2*ε^2 by ring]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem gram_upper (h : ∀ a, UnitBlocks (U a)) (ha : ∀ a b, a ≠ b → Apart ε (U a) (U b))
    (hw : Polystochastic w) (he : 0 ≤ ε) (hs : ε ≤ 1/10000) (i : Fin 3) :
    gram (fun a => doubleLift w i (U a)) ≤ (Fintype.card I:ℝ) + ε * mass U (i+1) := by
  have hm : (Fintype.card I:ℝ) = ∑ a : I, ∑ b : I, if a=b then (1:ℝ) else 0 := by simp
  rw [gram,hm,mass_eq,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [double_inner hw,norm_mul,mul_pow]
  by_cases hab : a=b
  · subst b
    rw [overlap_self (h a),overlap_self (h a)]
    norm_num
    exact he
  rw [if_neg hab,zero_add,mul_comm ε]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (ha a b hab (i+2)) 2).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hs he])

theorem refined_packing (hp : ∀ a, Peak w ε (U a))
    (ha : ∀ a b, a ≠ b → Apart ε (U a) (U b))
    (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε) (hs : ε ≤ 1/10000) :
    (Fintype.card I:ℝ) ≤ (1+16*ε)*n := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (mass U) univ_nonempty
  have hh := gram_lower hp hw hn he hs i
  have hu := gram_upper (fun a => (hp a).1.1) ha hw he hs i
  have h1 : (1-5*ε)*mass U i ≤ Fintype.card I := by
    linarith only [hh,hu,mul_le_mul_of_nonneg_left (hi (i+1) (mem_univ _)) he]
  have h2 : (1:ℝ) ≤ (1+16*ε)*(1-5*ε) := by
    nlinarith only [mul_le_mul_of_nonneg_left hs he,he]
  have hm : 0 ≤ mass U i := by
    rw [mass_eq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hc : mass U i ≤ (1+16*ε)*Fintype.card I := by
    refine (le_mul_of_one_le_left hm h2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hr := (mass_rank (fun a => (hp a).1.1) i).trans
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  by_contra! h
  have hi' := lt_of_le_of_lt (by positivity : 0 ≤ (1+16*ε)*n) h
  linarith only [hr,mul_lt_mul_of_pos_right h hi']

theorem packing_estimate (hw : Polystochastic w) (hn : 0 < n)
    (he : 0 ≤ ε) (hs : ε ≤ 1/10000) : Packing w ε := by
  intro A hA hB
  have hp (a : A) := hA _ a.property
  have ha (a b : A) (hab : a ≠ b) : Apart ε a.val b.val :=
    hB _ a.property _ b.property (fun e => hab (Subtype.ext e))
  have hh := refined_packing (U := fun a : A => a.val) hp ha hw hn he hs
  simpa only [Fintype.card_coe] using hh

end Directions

end

end PerfectCovers
