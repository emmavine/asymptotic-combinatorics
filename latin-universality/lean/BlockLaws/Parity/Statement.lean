module

public import BlockLaws.Core
public import BlockLaws.Comparison.Lattice.Variation

@[expose] public section

namespace BlockLaws.Parity

open Finset Matrix Comparison.Lattice

variable {n D i j k : ℕ}

noncomputable section

/-- The arithmetic obstruction with nonnegative counts, for all large orders. -/
def Obstruction : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∃ A B : Array3 n 1,
    (∀ x y z d, 0 ≤ A x y z d ∧ 0 ≤ B x y z d) ∧
    Lines A (fun _ => 6) ∧ Lines B (fun _ => 6) ∧
    gram A = (fun _ _ => 12) ∧ gram B = (fun _ _ => 12) ∧
    ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∃ v : ℝ, SameLawBound A B s t u v ∧
        (∃ E, law A s t u E - law B s t u E = v) ∧
        |(1-v) - 1 / (2:ℝ)^(i*j*k)| ≤
          C / scale n ^ 21 * (1 / (2:ℝ)^(i*j*k))

def standard : Frame 1 where
  map := AddMonoidHom.id _
  basis := 1
  unit := by simp
  cast_map := by simp

def even : Frame 1 where
  map := {
    toFun := fun x d => 2 * x d
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp [mul_add]
  }
  basis := Matrix.diagonal (fun _ => 2)
  unit := by simp [Matrix.det_diagonal]
  cast_map := by
    intro x
    ext d
    change ((2 * x d : ℤ) : ℝ) = _
    simp [Matrix.mulVec_diagonal,realMark]

def twoClasses : Representatives standard even 2 2 where
  pos := by decide
  size := le_rfl
  rep := fun r _ => r.val
  bound := by
    intro r d
    fin_cases r <;> norm_num
  classes := by
    intro x
    let r : Fin 2 := ⟨(x 0 % 2).toNat,by omega⟩
    refine ⟨r,⟨fun _ => x 0 / 2,?_⟩,?_⟩
    · ext d
      change x d - (r.val : ℤ) = 2 * (x 0 / 2)
      rw [Subsingleton.elim d 0]
      dsimp only [r]
      omega
    · rintro a ⟨y,hy⟩
      have hh := congrFun hy 0
      change x 0 - (a.val : ℤ) = 2 * y 0 at hh
      apply Fin.ext
      dsimp only [r]
      omega

def oneClass : Representatives even standard 2 1 where
  pos := by decide
  size := by decide
  rep := fun _ _ => 0
  bound := by norm_num
  classes := fun x => ⟨0,⟨even.map (x-0),rfl⟩,fun a _ => Subsingleton.elim a 0⟩

variable [NeZero n]

def periodic (f : Fin n → ℤ) : Array3 n 1 := fun x y z _ => f (x+y+z)

theorem periodic_lines (f : Fin n → ℤ) :
    Lines (periodic f) (fun _ => ∑ a, f a) := by
  refine ⟨fun y z _ => ?_,fun x z _ => ?_,fun x y _ => ?_⟩
  · exact ((Equiv.addRight y).trans (Equiv.addRight z)).sum_comp f
  · exact ((Equiv.addLeft x).trans (Equiv.addRight z)).sum_comp f
  · exact Equiv.sum_comp (Equiv.addLeft (x+y)) f

theorem periodic_bounded (f : Fin n → ℤ) (hf : ∑ a, |(f a : ℝ)| ≤ 6) :
    Bounded (periodic f) 6 := by
  let g := fun a => |(f a : ℝ)|
  refine ⟨fun y z => ?_,fun x z => ?_,fun x y => ?_⟩ <;>
    simp only [BlockLaws.weight,Fintype.sum_unique,periodic]
  · exact (((Equiv.addRight y).trans (Equiv.addRight z)).sum_comp g).trans_le hf
  · exact (((Equiv.addLeft x).trans (Equiv.addRight z)).sum_comp g).trans_le hf
  · exact (Equiv.sum_comp (Equiv.addLeft (x+y)) g).trans_le hf

theorem periodic_generates (f : Fin n → ℤ) (a : Fin n) (ha : f a = 1) :
    Generates (periodic f) 6 1 := by
  intro d
  refine ⟨1,fun _ _ => 1, fun _ => 1, ?_, by norm_num, ?_⟩
  · intro _
    have hl (x y : Fin n) :
        1 ≤ ∑ z, if periodic f x y z = (fun _ => 1) then 1 else 0 := by
      let z := (Equiv.addLeft (x+y)).symm a
      have hz : x+y+z = a := (Equiv.addLeft (x+y)).apply_symm_apply a
      have he : periodic f x y z = fun _ => 1 := by ext; simp [periodic,hz,ha]
      exact (le_of_eq (if_pos he).symm).trans
        (single_le_sum (f := fun z => if periodic f x y z = (fun _ => 1) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ z))
    have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => hl x y))
    simpa [occurrences,sq] using (Nat.cast_le (α := ℝ)).mpr h
  · intro e
    simp [Subsingleton.elim d e]

theorem periodic_gram (f : Fin n → ℤ) (hf : ∑ a, (f a : ℝ)*f a = 12) :
    gram (periodic f) = fun _ _ => 12 := by
  funext d e
  have hh (x y : Fin n) : ∑ z, (f (x+y+z) : ℝ)*f (x+y+z) = 12 :=
    (Equiv.sum_comp (Equiv.addLeft (x+y)) (fun a => (f a : ℝ)*f a)).trans hf
  simp only [gram,periodic,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn := NeZero.pos n
  field_simp


end
end BlockLaws.Parity
