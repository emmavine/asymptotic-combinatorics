module

public import BlockLaws.Comparison.Statement

@[expose] public section

namespace BlockLaws.Comparison
open Finset

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k}
    {X : Paint n i} {Y : Paint n j} {Z : Paint n k}

theorem count_weighted (X : Paint n i) (a : Colour i) (v : ℤ) :
    (∑ x, if X x = a then v else 0) = (countColour X a : ℤ) * v := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem count_pair (X : Paint n i) (Y : Paint n j) (a : Colour i) (b : Colour j)
    (v : ℤ) :
    (∑ x, ∑ y, if X x = a ∧ Y y = b then v else 0) =
      v * countColour X a * countColour Y b := by
  calc
    _ = ∑ x, if X x = a then (countColour Y b : ℤ) * v else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : X x = a
      · simp only [h,true_and,if_true,count_weighted]
      · simp [h]
    _ = _ := by rw [count_weighted]; ring

theorem push_sum {α : Type} [Fintype α] (f : α → Fin n → Fin n → Fin n → ℤ) :
    (∑ a, ∑ x, ∑ y, ∑ z, f a x y z) = ∑ x, ∑ y, ∑ z, ∑ a, f a x y z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem rotate_sum (f : Fin n → Fin n → Fin n → ℤ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem margin_left (hA : Lines A l) (X : Paint n i) (hY : Fits t Y) (hZ : Fits u Z)
    (d : Fin D) (b : Colour j) (c : Colour k) :
    (∑ a, table A X Y Z (d,a,b,c)) = l d * t b * u c := by
  unfold table
  rw [push_sum,rotate_sum]
  rw [← (show countColour Y = t from hY),← (show countColour Z = u from hZ)]
  apply Eq.trans _ (count_pair Y Z b c (l d))
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  by_cases e : Y y = b <;> by_cases f : Z z = c <;> simp [e,f,hA.1 y z d]

theorem margin_middle (hA : Lines A l) (hX : Fits s X) (Y : Paint n j) (hZ : Fits u Z)
    (d : Fin D) (a : Colour i) (c : Colour k) :
    (∑ b, table A X Y Z (d,a,b,c)) = l d * s a * u c := by
  unfold table
  rw [push_sum,← (show countColour X = s from hX),← (show countColour Z = u from hZ)]
  apply Eq.trans _ (count_pair X Z a c (l d))
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases e : X x = a <;> by_cases f : Z z = c <;> simp [e,f,hA.2.1 x z d]

theorem margin_right (hA : Lines A l) (hX : Fits s X) (hY : Fits t Y) (Z : Paint n k)
    (d : Fin D) (a : Colour i) (b : Colour j) :
    (∑ c, table A X Y Z (d,a,b,c)) = l d * s a * t b := by
  unfold table
  rw [push_sum,← (show countColour X = s from hX),← (show countColour Y = t from hY)]
  apply Eq.trans _ (count_pair X Y a b (l d))
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases e : X x = a <;> by_cases f : Y y = b <;> simp [e,f,hA.2.2 x y d]

theorem complete_at (T : Colour i → ℤ) {r : ℤ} {f : Fin i → ℤ}
    (ht : ∑ a, T a = r) (a : Colour i) (hf : ∀ b, f b = T (some b)) :
    complete r f a = T a := by
  cases a with
  | some b => exact hf b
  | none =>
    rw [Fintype.sum_option] at ht
    simp only [complete, hf]
    omega

theorem rebuild_exact (hA : Lines A l) (hX : Fits s X) (hY : Fits t Y) (hZ : Fits u Z) :
    rebuild l s t u (free A X Y Z) = table A X Y Z := by
  funext w
  rcases w with ⟨d,a,b,c⟩
  rw [rebuild]
  apply complete_at (fun a => table A X Y Z (d,a,b,c)) (margin_left hA X hY hZ d b c)
  intro r
  apply complete_at (fun b => table A X Y Z (d,some r,b,c)) (margin_middle hA hX Y hZ d (some r) c)
  intro w
  apply complete_at (fun c => table A X Y Z (d,some r,some w,c))
    (margin_right hA hX hY Z d (some r) (some w))
  intro v
  rfl

theorem rebuild_injective (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    Function.Injective (rebuild l s t u) := by
  intro x y he
  funext b
  exact congrFun he (inject b)

end BlockLaws.Comparison
