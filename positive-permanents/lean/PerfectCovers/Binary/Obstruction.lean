module

public import PerfectCovers.Binary.Statement
public import PerfectCovers.Groups.Characters

@[expose] public section

/-! A character of order two obstructs a zero group sum when the order is twice an odd number. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

namespace Binary

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem sign_product (f : G → ℂ) (hs : ∀ x, f x = 1 ∨ f x = -1)
    (hz : ∑ x, f x = 0) (hn : Fintype.card G % 4 = 2) :
    ∏ x, f x = -1 := by
  let S := univ.filter fun x => f x = -1
  have he (x : G) : 1 - f x = if f x = -1 then (2:ℂ) else 0 := by
    rcases hs x with h | h <;> norm_num [h]
  have hc : Fintype.card G = S.card * 2 := by
    have hh : (Fintype.card G:ℂ) = (S.card:ℂ)*2 := by
      calc
        _ = ∑ x, (1 - f x) := by rw [sum_sub_distrib,hz]; simp
        _ = ∑ x, if f x = -1 then (2:ℂ) else 0 := sum_congr rfl fun x _ => he x
        _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact_mod_cast hh
  have ho : Odd S.card := ⟨S.card / 2,by omega⟩
  have hp (x : G) : f x = if f x = -1 then (-1:ℂ) else 1 := by
    rcases hs x with h | h <;> norm_num [h]
  calc
    _ = ∏ x, if f x = -1 then (-1:ℂ) else 1 := prod_congr rfl fun x _ => hp x
    _ = (-1:ℂ)^S.card := by rw [← prod_filter,prod_const]
    _ = -1 := ho.neg_one_pow

theorem nonzero_total (hn : Fintype.card G % 4 = 2) : ∑ x : G, x ≠ 0 := by
  have hd : 2 ∣ Fintype.card (AddChar G ℂ) := by rw [AddChar.card_eq]; omega
  obtain ⟨χ,hχ⟩ := exists_prime_addOrderOf_dvd_card 2 hd
  obtain ⟨hh,hne⟩ := addOrderOf_eq_prime_iff.mp hχ
  have hs (x : G) : χ x = 1 ∨ χ x = -1 := by
    apply sq_eq_one_iff.mp
    rw [← AddChar.nsmul_apply,hh]
    rfl
  have hp := sign_product χ hs (AddChar.sum_eq_zero_iff_ne_zero.mpr hne) hn
  intro hz
  rw [Groups.product_character χ (fun x => x) univ,hz,χ.map_zero_eq_one] at hp
  norm_num at hp

end Binary

theorem no_admissible_two_mod_four :
    ∀ n : ℕ, n % 4 = 2 → ∀ A : Square n, ¬ Admissible A := by
  rintro n hn A ⟨G,hG,a,_,_,_,hs⟩
  let _ : AddCommGroup G := hG
  let _ := Fintype.ofEquiv (Fin n) a
  have hc : Fintype.card G = n := (Fintype.card_congr a).symm.trans (Fintype.card_fin _)
  exact Binary.nonzero_total (G := G) (by rwa [hc]) ((a.sum_comp id).symm.trans hs)

end

end PerfectCovers
