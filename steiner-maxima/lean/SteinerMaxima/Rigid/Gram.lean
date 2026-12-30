module

public import SteinerMaxima.Rigid.Skeleton
public import NearTransversals.Gram

@[expose] public section

/-! Packing and the diagonal excess in the Gram identity. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling NearTransversals NearTransversals.Geometry
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {H : Type} [Fintype H] {s : H → Column n}

def rowSq (s : H → Column n) (x y : Fin n) : ℝ :=
  ‖∑ g, conj (s g x)*s g y‖^2

theorem row_diag (hu : ∀ i, UnitCol (s i)) (x : Fin n) :
    rowSq s x x = (Fintype.card H:ℝ)^2 := by
  have hh (i : H) : conj (s i x)*s i x = 1 := by
    rw [Complex.conj_mul',hu i x]
    norm_num
  simp [rowSq,hh]

theorem gram_upper (hu : ∀ i, UnitCol (s i))
    (ha : ∀ i j, i ≠ j → Away (s i) (s j)) :
    ∑ x, ∑ y, rowSq s x y ≤
      (n:ℝ)^2*Fintype.card H + (n:ℝ)*(Fintype.card H:ℝ)^2/10000 := by
  have he (i j : H) : ‖herm (s i) (s j)‖^2 ≤
      (if j = i then (n:ℝ)^2 else 0) + (n:ℝ)/10000 := by
    by_cases h : j = i
    · subst j
      have hh (x : Fin n) : conj (s i x)*s i x = 1 := by
        rw [Complex.conj_mul',hu i x]
        norm_num
      simp only [herm,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        Complex.norm_natCast,if_true]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg h,zero_add]
      simpa only [herm,Away,dotSum,mul_comm (conj _) _] using ha j i h
  change correlation s s ≤ _
  rw [← gram_self,gram]
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => he i j)).trans_eq ?_
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem pack (hn : 0 < (n:ℝ)) (hu : ∀ i, UnitCol (s i))
    (ha : ∀ i j, i ≠ j → Away (s i) (s j)) :
    100*(Fintype.card H:ℝ) ≤ 101*(n:ℝ) := by
  have hl : ∑ _x : Fin n, (Fintype.card H:ℝ)^2 ≤ ∑ x, ∑ y, rowSq s x y := by
    refine sum_le_sum fun x _ => ?_
    rw [← row_diag hu x]
    exact single_le_sum (f := rowSq s x) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hh := hl.trans (gram_upper hu ha)
  by_contra! h
  have hp : 0 < (Fintype.card H:ℝ) := by linarith
  have hc := mul_lt_mul_of_pos_left h (mul_pos hn hp)
  linarith only [hc,hh,mul_pos (sq_pos_of_pos hn) hp]

theorem row_close (hu : ∀ i, UnitCol (s i)) {x y : Fin n}
    (hc : ∀ i, ‖s i y - s i x‖ ≤ 1/2) :
    (Fintype.card H:ℝ)^2/4 ≤ rowSq s x y := by
  let Z := ∑ i, conj (s i x)*s i y
  have he : ‖Z-(Fintype.card H:ℂ)‖ ≤ (Fintype.card H:ℝ)/2 := by
    have hh : Z-(Fintype.card H:ℂ) = ∑ i, conj (s i x)*(s i y - s i x) := by
      have h1 (i) : conj (s i x)*s i x = 1 := by
        rw [Complex.conj_mul',hu i x]
        norm_num
      simp only [mul_sub,h1,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Z]
    rw [hh]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : H, (1:ℝ)/2 := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul,Complex.norm_conj,hu i x,one_mul]
        exact hc i
      _ = _ := by simp [div_eq_mul_inv]
  have hl := norm_le_norm_sub_add (Fintype.card H:ℂ) Z
  rw [Complex.norm_natCast,norm_sub_rev] at hl
  change _ ≤ ‖Z‖^2
  have hg : (Fintype.card H:ℝ)/2 ≤ ‖Z‖ := by linarith
  linarith only [pow_le_pow_left₀ (by positivity) hg 2]

variable {G : Type} [AddCommGroup G] {a : Fin n → G}

theorem gram_lower (hu : ∀ i, UnitCol (s i))
    (hc : ∀ i x y, a y = a x → ‖s i y - s i x‖ ≤ 1/2) :
    (n:ℝ)*(Fintype.card H:ℝ)^2 + (repeated a).card*(Fintype.card H:ℝ)^2/4 ≤
      ∑ x, ∑ y, rowSq s x y := by
  have hl (x : Fin n) : (Fintype.card H:ℝ)^2 +
      (if x ∈ repeated a then (Fintype.card H:ℝ)^2/4 else 0) ≤ ∑ y, rowSq s x y := by
    by_cases hx : x ∈ repeated a
    · obtain ⟨y,hne,he⟩ := (mem_filter.mp hx).2
      have hh := row_close hu (x := x) (y := y) (fun i => hc i x y he)
      rw [if_pos hx]
      calc
        _ ≤ ∑ z ∈ ({x,y} : Finset (Fin n)), rowSq s x z := by
          rw [sum_pair (Ne.symm hne),row_diag hu]
          exact add_le_add le_rfl hh
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    · rw [if_neg hx,add_zero,← row_diag hu x]
      exact single_le_sum (f := rowSq s x) (fun _ _ => sq_nonneg _) (mem_univ _)
  have he := sum_le_sum (s := univ) (fun x _ => hl x)
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun x => x ∈ repeated a) = repeated a
    from by ext; simp,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    nsmul_eq_mul] at he
  exact le_trans (le_of_eq (by ring)) he

theorem repeated_bound (hn : 0 < (n:ℝ)) (hu : ∀ i, UnitCol (s i))
    (ha : ∀ i j, i ≠ j → Away (s i) (s j))
    (hm : 99*(n:ℝ) ≤ 100*(Fintype.card H:ℝ))
    (hc : ∀ i x y, a y = a x → ‖s i y - s i x‖ ≤ 1/2) :
    10*(repeated a).card ≤ n := by
  have hp : 0 < (Fintype.card H:ℝ) := by linarith
  have hh := (gram_lower hu hc).trans (gram_upper hu ha)
  suffices 10*((repeated a).card:ℝ) ≤ (n:ℝ) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hh,mul_le_mul_of_nonneg_right hm (mul_pos hn hp).le,
    mul_pos hn (sq_pos_of_pos hp)]

end

end SteinerMaxima.Rigid
