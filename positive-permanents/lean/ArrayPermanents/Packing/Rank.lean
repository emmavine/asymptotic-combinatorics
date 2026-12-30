module

public import ArrayPermanents.Packing.Residual

@[expose] public section

/-! The Gram matrix of a most correlated part bounds every packing. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

open NearTransversals.Geometry (gram gram_mono gram_rank)

variable {I : Type*} [Fintype I] {U : I → Bundle d n}

def mass (U : I → Bundle d n) (i : Fin d) : ℝ := gram (fun a => U a i)

theorem mass_lower (hp : ∀ a, Peak w ε (U a)) (h : Polystochastic w)
    (hn : 0 < n) (hd : 2 ≤ d) (he : small ε) (i : Fin d) :
    (1-ε)^4 * mass U i ≤ gram (fun a => partner w i (U a)) := by
  refine le_trans ?_ (gram_mono (fun a => part w i (U a)) (fun a => rest w i (U a)) _
    (fun a b => split (hp a) (hp b) h hn hd i))
  rw [mass,gram,gram,mul_sum]
  refine sum_le_sum ?_
  intro a _
  rw [mul_sum]
  refine sum_le_sum ?_
  intro b _
  have hx : 0 ≤ 1-ε := by linarith [he.2]
  rw [part_norm h hn hd,mul_pow,show (1-ε)^4 = ((1-ε)*(1-ε))^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hp a).high (hp b).high hx (norm_nonneg _)) 2) (sq_nonneg _)

theorem others_apart {i j : Fin d} (hd : 3 ≤ d) (hj : j ≠ i)
    (huv : ∀ k, corr u v k ≤ 1/4) :
    others u v i ≤ 1/4 * corr u v j := by
  have hn : 0 < ((univ.erase i).erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hj,mem_univ j⟩),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  rw [others,← mul_prod_erase _ _ (mem_erase.mpr ⟨hj,mem_univ j⟩),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _k ∈ (univ.erase i).erase j, (1:ℝ)/4 :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => huv _)
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_of_le_one (by norm_num) (by norm_num) hn.ne'

theorem mass_upper (hp : ∀ a, Peak w ε (U a)) (h : Polystochastic w)
    (hn : 0 < n) (hd : 3 ≤ d) {i j : Fin d} (hj : j ≠ i)
    (hb : ∀ a b, a ≠ b → ∀ k, corr (U a) (U b) k ≤ 1/4) :
    gram (fun a => partner w i (U a)) ≤ (Fintype.card I:ℝ) + (1/4:ℝ)^2 * mass U j := by
  have he (a b) : ‖herm (partner w i (U a)) (partner w i (U b))‖^2 ≤
      (if a = b then 1 else 0) + (1/4:ℝ)^2 * ‖herm (U a j) (U b j)‖^2 := by
    split_ifs with hab
    · subst b
      rw [herm_self,partner_unit h hn _ (hp a).on,Complex.ofReal_one,norm_one,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add,← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [partner_herm h hn,Complex.norm_conj,norm_prod]
      exact others_apart hd hj (hb a b hab)
  refine (sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun b _ => he a b))).trans_eq ?_
  simp [sum_add_distrib,← mul_sum,mass,gram]

theorem rank (hp : ∀ a, Peak w ε (U a)) (h : Polystochastic w)
    (hn : 0 < n) (hd : 3 ≤ d) (he : small ε)
    (hb : ∀ a b, a ≠ b → ∀ k, corr (U a) (U b) k ≤ 1/4) :
    Fintype.card I ≤ 2*n := by
  let t : Fin d := ⟨0,by omega⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (mass U) ⟨t,mem_univ t⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
    have hc : 0 < (univ.erase i).card := by simp; omega
    obtain ⟨j,hj⟩ := card_pos.mp hc
    exact ⟨j,(mem_erase.mp hj).1⟩
  have hl := mass_lower hp h hn (by omega) he i
  have hu := mass_upper hp h hn hd hj hb
  have hr := gram_rank (fun a => U a i) (fun a => (hp a).on i)
  rw [Fintype.card_fin] at hr
  change _ ≤ (n:ℝ) * mass U i at hr
  have hg : 0 ≤ mass U i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hx : (9/10:ℝ)^4 ≤ (1-ε)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [he.2]) 4
  have hv : mass U i ≤ 2*Fintype.card I := by
    linarith only [hl,hu,mul_le_mul_of_nonneg_right hx hg,hg,hi j (mem_univ j)]
  have ht := hr.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  by_contra! hgt
  have hh : 2*(n:ℝ) < Fintype.card I := by exact_mod_cast hgt
  nlinarith [mul_lt_mul_of_pos_right hh (show 0 < (Fintype.card I:ℝ) by linarith)]

end Bundles

end

end ArrayPermanents
