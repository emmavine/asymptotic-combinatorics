module

public import PerfectCovers.Groups.Skeleton

@[expose] public section

/-! Admissible abelian groups of odd order and of every order divisible by four. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

theorem total_twice (G : Type) [AddCommGroup G] [Fintype G] :
    (2:ℕ) • (∑ x : G, x) = 0 := by
  have he : ∑ x : G, -x = ∑ x : G, x := Equiv.sum_comp (Equiv.neg G) id
  rw [sum_neg_distrib] at he
  rw [two_nsmul]
  exact (neg_eq_iff_add_eq_zero.mp he)

theorem odd_total (ho : Odd (Fintype.card G)) : ∑ x : G, x = 0 := by
  obtain ⟨k,hk⟩ := ho
  have hc : Fintype.card G • (∑ x : G, x) = 0 := card_nsmul_eq_zero
  rw [hk,add_smul,one_smul,Nat.mul_comm,mul_smul,total_twice G,smul_zero,zero_add] at hc
  exact hc

theorem even_multiple (h : Even n) (G : Type) [AddCommGroup G] [Fintype G] :
    n • (∑ x : G, x) = 0 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,← two_mul,Nat.mul_comm,mul_smul,total_twice G,smul_zero]

theorem paired_total (hg : Even (Fintype.card G)) (hh : Even (Fintype.card H)) :
    ∑ t : G × H, t = 0 := by
  apply Prod.ext
  · change AddMonoidHom.fst G H (∑ t : G × H, t) = 0
    rw [map_sum,Fintype.sum_prod_type,sum_comm]
    change (∑ _y : H, ∑ x : G, x) = 0
    rw [sum_const,card_univ]
    exact even_multiple hh G
  · change AddMonoidHom.snd G H (∑ t : G × H, t) = 0
    rw [map_sum,Fintype.sum_prod_type]
    change (∑ _x : G, ∑ y : H, y) = 0
    rw [sum_const,card_univ]
    exact even_multiple hg H

theorem table_of_group (hc : Fintype.card G = n) (hs : ∑ x : G, x = 0) :
    ∃ A : Square n, Admissible A := by
  let a := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i j => a.symm (a i + a j),G,inferInstance,a,a,a,?_,?_⟩
  · exact fun i j => a.apply_symm_apply _
  · exact (a.sum_comp id).trans hs

theorem available : Available := by
  intro n hn h
  rcases h with ho | hd
  · let _ : NeZero n := ⟨hn.ne'⟩
    exact table_of_group (ZMod.card n) (odd_total (by rwa [ZMod.card]))
  · obtain ⟨k,hk⟩ := hd
    have hp : 0 < 2*k := by omega
    let _ : NeZero (2*k) := ⟨hp.ne'⟩
    have hc : Fintype.card (ZMod 2 × ZMod (2*k)) = n := by
      rw [Fintype.card_prod,ZMod.card,ZMod.card]
      omega
    exact table_of_group hc (paired_total (by rw [ZMod.card]; exact even_two)
      (by rw [ZMod.card]; exact even_two_mul k))

end

end PerfectCovers.Groups
