module

public import BlockLaws.Boxes.Arithmetic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace BlockLaws.Boxes
open Finset

noncomputable section

variable {i j k : ℕ}

abbrev Parities (i j k : ℕ) := Block 1 i j k → Fin 2

def halfway (μ : Block 1 i j k → ℝ) (y : Target i j k) : Target i j k :=
  fun b => (y b + ⌊μ b⌋)/2

def parity (y : Target i j k) : Parities i j k :=
  fun b => ⟨(y b % 2).toNat,by omega⟩

theorem halfway_injective (μ : Block 1 i j k → ℝ) :
    Function.Injective (fun y => (halfway μ y,parity y)) := by
  intro x y he
  have hh : halfway μ x = halfway μ y := congrArg Prod.fst he
  have hp : parity x = parity y := congrArg Prod.snd he
  funext b
  have h₁ := congrFun hh b
  have h₂ := congrArg Fin.val (congrFun hp b)
  simp only [halfway,parity] at h₁ h₂
  omega

theorem card_parities (i j k : ℕ) : Fintype.card (Parities i j k) = 2^(i*j*k) := by
  simp [Parities,Fintype.card_fun,Block,Pair,mul_assoc]

/-- At most one preimage for each vector of parities. -/
theorem sum_halfway (μ : Block 1 i j k → ℝ) (S : Finset (Target i j k))
    (p : Target i j k → ℝ) (hp : ∀ x, 0 ≤ p x) (h₁ : ∀ T : Finset _, ∑ x ∈ T, p x ≤ 1) :
    ∑ y ∈ S, p (halfway μ y) ≤ (2:ℝ)^(i*j*k) := by
  let f := fun y => (halfway μ y,parity y)
  let T := S.image (halfway μ)
  have hs : S.image f ⊆ T ×ˢ (univ : Finset (Parities i j k)) := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_image_of_mem _ hy,mem_univ _⟩
  calc
    _ = ∑ w ∈ S.image f, p w.1 := by rw [sum_image (halfway_injective μ).injOn]
    _ ≤ ∑ w ∈ T ×ˢ (univ : Finset (Parities i j k)), p w.1 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hp _)
    _ = (2:ℝ)^(i*j*k) * ∑ x ∈ T, p x := by
      simp only [sum_product,sum_const,card_univ,card_parities,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat,← mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (h₁ _)

theorem halfway_error (v : ℝ) (y : ℤ) :
    |(((y + ⌊v⌋)/2 : ℤ):ℝ) - v - ((y:ℝ)-v)/2| ≤ 1 := by
  have hu : (2:ℝ)*(((y+⌊v⌋)/2 : ℤ):ℝ) ≤ (y:ℝ) + (⌊v⌋:ℝ) := by
    exact_mod_cast (show 2*((y+⌊v⌋)/2) ≤ y+⌊v⌋ by omega)
  have hl : (y:ℝ) + (⌊v⌋:ℝ) ≤ (2:ℝ)*(((y+⌊v⌋)/2 : ℤ):ℝ) + 1 := by
    exact_mod_cast (show y+⌊v⌋ ≤ 2*((y+⌊v⌋)/2)+1 by omega)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le v,Int.lt_floor_add_one v]

end
end BlockLaws.Boxes
