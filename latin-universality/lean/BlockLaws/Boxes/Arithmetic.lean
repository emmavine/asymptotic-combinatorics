module

public import BlockLaws.Boxes.Statement
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace BlockLaws.Boxes
open Finset

noncomputable section

abbrev Target (i j k : ℕ) := Block 1 i j k → ℤ
abbrev Period (i j k : ℕ) := Block 1 i j k → ℕ
abbrev Tile {i j k : ℕ} (ℓ : Period i j k) := ∀ b, Fin (ℓ b)

variable {i j k : ℕ} {ℓ : Period i j k} {a x : Target i j k}

def GoodPeriod (ℓ : Period i j k) : Prop := ∀ b, 1 ≤ ℓ b

def Matches (ℓ : Period i j k) (a x : Target i j k) : Prop :=
  ∀ b, a b ≡ x b [ZMOD (ℓ b:ℤ)]

/-- The lower corner of the residue box containing y. -/
def start (ℓ : Period i j k) (a y : Target i j k) : Target i j k :=
  fun b => y b - (y b - a b) % (ℓ b:ℤ)

def offset (h : Tile ℓ) : Target i j k := fun b => (h b).val

theorem card_tile (ℓ : Period i j k) : Fintype.card (Tile ℓ) = volume ℓ := by
  simp [Tile,volume,Fintype.card_pi]

theorem le_peak (ℓ : Period i j k) (b : Block 1 i j k) : ℓ b ≤ peak ℓ :=
  Finset.le_sup (mem_univ b)

theorem GoodPeriod.peak_pos (h : GoodPeriod ℓ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    0 < peak ℓ := by
  let b : Block 1 i j k := ((0,⟨0,hi⟩,⟨0,hj⟩),⟨0,hk⟩)
  exact (h b).trans (le_peak ℓ b)

theorem GoodPeriod.volume_pos (h : GoodPeriod ℓ) : 0 < volume ℓ :=
  Finset.prod_pos fun b _ => h b

theorem volume_le (ℓ : Period i j k) {n : ℕ} (hn : peak ℓ ≤ n) :
    volume ℓ ≤ n^(i*j*k) := by
  calc
    _ ≤ ∏ _b : Block 1 i j k, n :=
      Finset.prod_le_prod' fun b _ => (le_peak ℓ b).trans hn
    _ = _ := by simp [Block,Pair,mul_assoc]

theorem start_matches (ℓ : Period i j k) (a y : Target i j k) :
    Matches ℓ a (start ℓ a y) := by
  intro b
  rw [Int.modEq_iff_dvd,start]
  exact ⟨(y b-a b)/(ℓ b:ℤ),by have := Int.emod_add_mul_ediv (y b-a b) (ℓ b:ℤ); omega⟩

theorem Matches.start_eq (h : Matches ℓ a x) : start ℓ a x = x := by
  funext b
  rw [start,Int.dvd_iff_emod_eq_zero.mp (Int.modEq_iff_dvd.mp (h b)),sub_zero]

theorem Matches.start_add (h : Matches ℓ a x) (t : Tile ℓ) :
    start ℓ a (x+offset t) = x := by
  funext b
  let r : ℤ := (t b).val
  have hr : r ≡ x b + r - a b [ZMOD (ℓ b:ℤ)] := by
    rw [Int.modEq_iff_dvd,show x b+r-a b-r = x b-a b by omega]
    exact Int.modEq_iff_dvd.mp (h b)
  have he : (x b+r-a b) % (ℓ b:ℤ) = r :=
    Eq.trans (show (x b+r-a b) % (ℓ b:ℤ) = r % (ℓ b:ℤ) from hr.symm)
      (Int.emod_eq_of_lt (by unfold r; omega) (by unfold r; omega) :
      r % (ℓ b:ℤ) = r)
  change x b+r - (x b+r-a b) % (ℓ b:ℤ) = x b
  rw [he,add_sub_cancel_right]

theorem remainder_bounds (h : GoodPeriod ℓ) (b : Block 1 i j k) (z : ℤ) :
    0 ≤ z % (ℓ b:ℤ) ∧ z % (ℓ b:ℤ) < (ℓ b:ℤ) := by
  have hh := h b
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem decompose (h : GoodPeriod ℓ) (a y : Target i j k) :
    ∃ t : Tile ℓ, start ℓ a y + offset t = y := by
  refine ⟨fun b => ⟨((y b-a b) % (ℓ b:ℤ)).toNat,?_⟩,?_⟩
  · have := remainder_bounds h b (y b-a b)
    omega
  · funext b
    simp only [Pi.add_apply,offset,start]
    have := remainder_bounds h b (y b-a b)
    omega

end
end BlockLaws.Boxes
