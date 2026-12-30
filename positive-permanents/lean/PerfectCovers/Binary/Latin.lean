module

public import PerfectCovers.Binary.Skeleton

@[expose] public section

/-! A binary modification preserves the Latin law and has a regular set of affected cells. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n q : ℕ}

theorem square_label (a : Fin n ≃ Layer q) (S : Finset (ZMod q)) (i j : Fin n) :
    a (square a S i j) = a i + a j + step S ((a j).1 - (a i).1) := a.apply_symm_apply _

theorem square_fst (a : Fin n ≃ Layer q) (S : Finset (ZMod q)) (i j : Fin n) :
    (a (square a S i j)).1 = (a i).1 + (a j).1 := by
  rw [square_label,step]
  split <;> simp [bit]

theorem latin_law : LatinLaw := by
  intro n q a S
  constructor
  · intro i
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro j k he
    change square a S i j = square a S i k at he
    have hh := congrArg a he
    have hf := congrArg Prod.fst hh
    rw [square_fst,square_fst] at hf
    rw [square_label,square_label,add_left_cancel hf] at hh
    exact a.injective (add_left_cancel (add_right_cancel hh))
  · intro j
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro i k he
    change square a S i j = square a S k j at he
    have hh := congrArg a he
    have hf := congrArg Prod.fst hh
    rw [square_fst,square_fst] at hf
    rw [square_label,square_label,add_right_cancel hf] at hh
    exact a.injective (add_right_cancel (add_right_cancel hh))

/-- The selected shift read from consecutive coordinates in cyclic order. -/
def shift (i : Fin 3) (x y : ZMod q) : ZMod q := ![y-x,x+x-y,x-(y+y)] i

theorem double_injective [NeZero q] (ho : Odd q) :
    Function.Injective (fun y : ZMod q => y + y) := by
  intro x y he
  change x+x = y+y at he
  have hh : (2:ℕ) • (x-y) = 0 := by
    rw [smul_sub,two_nsmul,two_nsmul,he,sub_self]
  have hz : Fintype.card (ZMod q) • (x-y) = 0 := card_nsmul_eq_zero
  rw [ZMod.card] at hz
  obtain ⟨k,hk⟩ := ho
  have ht : (2*k+1) • (x-y) = 0 := (congrArg (fun t : ℕ => t • (x-y)) hk).symm.trans hz
  rw [add_smul,one_smul,Nat.mul_comm,mul_smul,hh,smul_zero,zero_add] at ht
  exact sub_eq_zero.mp ht

theorem shift_bijective [NeZero q] (ho : Odd q) (i : Fin 3) (x : ZMod q) :
    Function.Bijective (shift i x) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro y z he
  fin_cases i
  · change y-x = z-x at he
    simpa using congrArg (· + x) he
  · change x+x-y = x+x-z at he
    simpa using congrArg (x+x-·) he
  · change x-(y+y) = x-(z+z) at he
    exact double_injective ho (by simpa using congrArg (x-·) he)

theorem shift_support (a : Fin n ≃ Layer q) (S : Finset (ZMod q)) (i : Fin 3)
    (t : Box n) (ht : square a S (t 0) (t 1) = t 2) :
    shift i (a (t i)).1 (a (t (i+1))).1 = (a (t 1)).1 - (a (t 0)).1 := by
  have he : (a (t 2)).1 = (a (t 0)).1 + (a (t 1)).1 := by rw [← ht,square_fst]
  fin_cases i
  · rfl
  · change (a (t 1)).1 + (a (t 1)).1 - (a (t 2)).1 = _
    rw [he]
    abel
  · change (a (t 2)).1 - ((a (t 0)).1 + (a (t 0)).1) = _
    rw [he]
    abel

end

end PerfectCovers.Binary
