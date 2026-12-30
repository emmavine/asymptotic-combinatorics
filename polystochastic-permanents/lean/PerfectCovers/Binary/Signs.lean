module

public import PerfectCovers.Binary.Skeleton
public import PerfectCovers.Groups.Orders
public import PerfectCovers.Groups.Characters

@[expose] public section

/-! The phase of the product test is the value of the character on the binary generator. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n q : ℕ}

theorem bit_twice (q : ℕ) : bit q + bit q = 0 := by
  apply Prod.ext
  · exact zero_add _
  · exact (show (1:ZMod 2) + 1 = 0 by decide)

theorem neg_bit (q : ℕ) : -bit q = bit q :=
  neg_eq_iff_add_eq_zero.mpr (bit_twice q)

theorem sign (χ : AddChar (Layer q) ℂ) : χ (bit q) = 1 ∨ χ (bit q) = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq,← χ.map_add_eq_mul,bit_twice,χ.map_zero_eq_one]

theorem total_layer [NeZero q] (ho : Odd q) : ∑ t : Layer q, t = bit q := by
  apply Prod.ext
  · change AddMonoidHom.fst (ZMod q) (ZMod 2) (∑ t : Layer q, t) = 0
    rw [map_sum,Fintype.sum_prod_type,sum_comm]
    change (∑ _y : ZMod 2, ∑ x : ZMod q, x) = 0
    rw [sum_const,card_univ,ZMod.card]
    exact Groups.total_twice (ZMod q)
  · change AddMonoidHom.snd (ZMod q) (ZMod 2) (∑ t : Layer q, t) = 1
    rw [map_sum,Fintype.sum_prod_type]
    change (∑ _x : ZMod q, ∑ y : ZMod 2, y) = 1
    rw [sum_const,card_univ,ZMod.card]
    obtain ⟨k,hk⟩ := ho
    rw [hk,add_smul,one_smul,Nat.mul_comm,mul_smul,Groups.total_twice,smul_zero,zero_add]
    decide

theorem phase_test [NeZero q] (hn : 0 < n) (ho : Odd q) (a : Fin n ≃ Layer q)
    (χ : AddChar (Layer q) ℂ) :
    Z (Groups.direction (Groups.phase a a a χ)) = χ (bit q) := by
  have hs : ∑ x, a x = bit q := (a.sum_comp id).trans (total_layer ho)
  change conj (∏ i, ∏ x, scaled (Groups.direction (Groups.phase a a a χ)) (i,x)) = _
  rw [Groups.scale_direction hn,Fin.prod_univ_three]
  change conj ((∏ x, χ (a x)) * (∏ x, χ (a x)) * ∏ x, χ (-a x)) = _
  rw [Groups.product_character,Groups.product_character χ (fun x => -a x),sum_neg_distrib,
    hs,neg_bit]
  rcases sign χ with h | h <;> simp [h]

def eigen (n d : ℕ) (χ : AddChar (Layer q) ℂ) : ℝ :=
  if χ (bit q) = 1 then 1 else level n d

theorem eigen_bounds {d : ℕ} {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2)
    (hd : 4 * (d:ℝ) / n ≤ ε) (χ : AddChar (Layer q) ℂ) :
    0 < eigen n d χ ∧ eigen n d χ ≤ 1 ∧ 1-ε ≤ eigen n d χ := by
  unfold eigen level
  split
  · exact ⟨one_pos,le_rfl,by linarith⟩
  · exact ⟨by linarith,sub_le_self _ (by positivity),by linarith⟩

theorem term_eq (n d : ℕ) (χ : AddChar (Layer q) ℂ) :
    (eigen n d χ : ℂ)^n * χ (bit q) =
      (prediction n d : ℂ) + ((1 + (level n d : ℂ)^n) / 2) * χ (bit q) := by
  unfold eigen prediction
  rcases sign χ with h | h
  · rw [if_pos h,h]
    push_cast
    ring
  · rw [if_neg (show χ (bit q) ≠ 1 by rw [h]; norm_num),h]
    push_cast
    ring

theorem sum_terms [NeZero q] (a : Fin n ≃ Layer q) (d : ℕ) :
    ∑ χ : AddChar (Layer q) ℂ, (eigen n d χ : ℂ)^n * χ (bit q) =
      (n:ℂ) * (prediction n d : ℂ) := by
  have hz : ∑ χ : AddChar (Layer q) ℂ, χ (bit q) = 0 :=
    AddChar.sum_apply_eq_zero_iff_ne_zero.mpr (bit_nonzero _)
  simp only [term_eq,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero,sum_const,nsmul_eq_mul,
    card_univ,AddChar.card_eq,← Fintype.card_congr a,Fintype.card_fin]

end

end PerfectCovers.Binary
