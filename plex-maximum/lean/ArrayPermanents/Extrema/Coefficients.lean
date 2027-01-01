module

public import ArrayPermanents.Extrema.Reconstruction

@[expose] public section

/-! A uniform bound on the nontrivial Fourier coefficients of each label histogram. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {A B : Finset (Point d n)} {C M : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n} {χ : AddChar G ℂ}

def coeff (a : Labels d n G) (χ : AddChar G ℂ) (i : Fin d) : ℂ := ∑ t, χ (a i t)

theorem coeff_zero (a : Labels d n G) (i : Fin d) : coeff a 0 i = n := by simp [coeff]

theorem coeff_small (hd : 0 < d) (hn : 4*M < n) (hA : Family w C A)
    (hr : Reading w A B M a p) (hχ : χ ≠ 0) (i : Fin d) :
    ‖coeff a χ i‖ ≤ (n:ℝ)/2 := by
  have hp0 : p 0 = 1 := by
    have hh := hr.near 0
    rw [show phase a 0 = 1 by ext; simp [phase]] at hh
    exact rays_unique hd hA (hr.mem 0) hA.center
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hh
  have hp := hA.centered _ (hr.mem χ) (fun h => hχ (hr.inj (h.trans hp0.symm))) i
  obtain ⟨c,hc,he⟩ := hr.near χ i
  let f (t : Fin n) := p χ (i,t) - c * phase a χ (i,t)
  have heq : ‖∑ t, f t‖ = ‖coeff a χ i‖ := by
    unfold f
    rw [sum_sub_distrib,hp,zero_sub,norm_neg,← mul_sum,norm_mul,hc,one_mul]
    rfl
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun t => ‖f t‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hcs
  have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2).trans hcs
  rw [heq] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  nlinarith [Nat.cast_nonneg (α:=ℝ) n,mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)]

theorem phase_distance (a : Labels d n G) (χ : AddChar G ℂ) (x : Cell d n) :
    ‖χ (defect a x) - 1‖ ≤ 2*outside a x := by
  by_cases hx : defect a x = 0
  · simp [hx,outside]
  rw [outside,if_neg hx,mul_one]
  exact (norm_sub_le _ _).trans_eq (by rw [χ.norm_apply,norm_one]; norm_num)

theorem coeff_identity (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (χ : AddChar G ℂ) (i : Fin d) :
    ‖conj (coeff a χ i) / (n:ℂ) - ∏ j ∈ univ.erase i, coeff a χ j / (n:ℂ)‖ ≤
      2 * cost w a / n := by
  let v := phase a χ
  have ht : univ.erase i ≠ univ := by
    intro he
    exact notMem_erase i _ (he.symm ▸ (mem_univ i))
  have hs : ∑ x, (prob w x:ℂ) * conj (v (i,x i)) = conj (coeff a χ i) / (n:ℂ) := by
    rw [hw.one_complex hd hn i (fun t => conj (v (i,t))),coeff,map_sum]
    rfl
  have hp : ∑ x, (prob w x:ℂ) * (∏ j ∈ univ.erase i, v (j,x j)) =
      ∏ j ∈ univ.erase i, coeff a χ j / (n:ℂ) :=
    hw.prod_complex hn ht (fun j t => v (j,t))
  have he (x : Cell d n) :
      ‖conj (v (i,x i)) - ∏ j ∈ univ.erase i, v (j,x j)‖ = ‖χ (defect a x) - 1‖ := by
    have hu : ‖v (i,x i)‖ = 1 := phase_flat _ _ _
    conv_lhs => rw [← one_mul ‖_ - _‖,← hu,← norm_mul]
    rw [mul_sub,Complex.mul_conj',hu,Complex.ofReal_one,one_pow,
      mul_prod_erase _ (fun j => v (j,x j)) (mem_univ i),norm_sub_rev]
    exact congrArg (fun z : ℂ => ‖z-1‖) (phase_defect a χ x)
  rw [← hs,← hp,← sum_sub_distrib,cost_sum hd hn,mul_sum,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.prob_nonneg x),he]
  refine (mul_le_mul_of_nonneg_left (phase_distance a χ x) (hw.prob_nonneg x)).trans_eq ?_
  unfold toss
  field_simp

theorem coeff_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hχ : ∀ i, ‖coeff a χ i‖ ≤ (n:ℝ)/2) (i : Fin d) :
    ‖coeff a χ i‖ ≤ 4 * cost w a := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ‖coeff a χ j‖) univ_nonempty
  have hp : 0 < (n:ℝ) := by positivity
  let b := ‖coeff a χ j‖ / (n:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : b ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [hχ j])
  have he : ‖∏ k ∈ univ.erase j, coeff a χ k / (n:ℂ)‖ ≤ b/2 := by
    rw [norm_prod]
    have ht (k : Fin d) : ‖coeff a χ k / (n:ℂ)‖ ≤ b := by
      rw [norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hj k (mem_univ k)) hp.le
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => ht k)).trans ?_
    rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    exact (pow_le_pow_of_le_one hb (by linarith : b ≤ 1) (show 2 ≤ d-1 by omega)).trans
      (by nlinarith)
  have h := coeff_identity (by omega) hn hw a χ j
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add h he)
  rw [norm_div,Complex.norm_conj,Complex.norm_natCast] at ht
  apply (hj i (mem_univ _)).trans
  unfold b at ht
  field_simp at ht
  linarith

end

end ArrayPermanents.Extrema
