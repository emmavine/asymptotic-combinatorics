module

public import GrayFine.Defs

/-!
# Fields on the edges of the cube: elementary facts
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

lemma flip_comm (i j : Fin d) (v : V d) : bitFlip i (bitFlip j v) = bitFlip j (bitFlip i v) := by
  funext k
  unfold RuskeySavage.flip
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; simp [Function.update_of_ne hj, Function.update_self, Function.update_of_ne (Ne.symm (Ne.symm hj))]
  · subst hj; simp [Function.update_of_ne hi, Function.update_self]
  · simp [Function.update_of_ne hi, Function.update_of_ne hj]

@[simp] lemma flip2 (i : Fin d) (v : V d) : bitFlip i (bitFlip i v) = v := RuskeySavage.flip_flip i v

lemma flip_inj' (i : Fin d) : Function.Injective (bitFlip i) := fun a b h => by
  simpa using congrArg (bitFlip i) h

/-- Sums over the vertices are invariant under a flip. -/
lemma sum_flip {M : Type*} [AddCommMonoid M] (i : Fin d) (f : V d → M) : ∑ v, f (bitFlip i v) = ∑ v, f v :=
  (Gray3.Reflection.flipEquiv i).sum_comp f

lemma Symm.add {x y : Field d} (hx : Symm x) (hy : Symm y) : Symm (x + y) := fun v i => by
  simp [hx v i, hy v i]

lemma Symm.sub {x y : Field d} (hx : Symm x) (hy : Symm y) : Symm (x - y) := fun v i => by
  simp [hx v i, hy v i]

lemma Symm.av {x : Field d} (hx : Symm x) : Symm (av x) := fun v i => by
  simp only [GrayFine.av]
  congr 1
  exact sum_congr rfl fun j _ => by rw [flip_comm, hx]

lemma bd_add (x y : Field d) (v : V d) : bd (x + y) v = bd x v + bd y v := by
  simp [bd, sum_add_distrib]

lemma bd_sub (x y : Field d) (v : V d) : bd (x - y) v = bd x v - bd y v := by
  simp [bd, sum_sub_distrib]

lemma bd_av (x : Field d) (v : V d) : bd (av x) v = avV (bd x) v := by
  simp only [bd, av, avV, ← sum_div]
  rw [sum_comm]

lemma IncLe.nonneg {x : Field d} {a : ℝ} (h : IncLe x a) : 0 ≤ a :=
  (sum_nonneg fun _ _ => abs_nonneg _).trans (h fun _ => false)

lemma IncLe.mono {x : Field d} {a b : ℝ} (h : IncLe x a) (hab : a ≤ b) : IncLe x b := fun v => (h v).trans hab

lemma IncLe.add {x y : Field d} {a b : ℝ} (hx : IncLe x a) (hy : IncLe y b) : IncLe (x + y) (a + b) := fun v => by
  refine (sum_le_sum fun i _ => abs_add_le (x v i) (y v i)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (hx v) (hy v)

lemma IncLe.entry {x : Field d} {a : ℝ} (h : IncLe x a) (v : V d) (i : Fin d) : |x v i| ≤ a :=
  (single_le_sum (f := fun i => |x v i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (h v)

lemma IncLe.of_le {x y : Field d} {a : ℝ} (h : IncLe y a) (hxy : ∀ v i, |x v i| ≤ |y v i|) : IncLe x a := fun v =>
  (sum_le_sum fun i _ => hxy v i).trans (h v)

lemma IncLe.av {x : Field d} {a : ℝ} (h : IncLe x a) : IncLe (av x) a := by
  intro v
  have ha := h.nonneg
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using ha
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  calc ∑ i, |GrayFine.av x v i| ≤ ∑ i, (∑ j, |x (bitFlip j v) i|) / d := by
        refine sum_le_sum fun i _ => ?_
        rw [GrayFine.av, abs_div, abs_of_pos hp]
        gcongr
        exact abs_sum_le_sum_abs _ _
    _ = (∑ j, ∑ i, |x (bitFlip j v) i|) / d := by rw [← sum_div, sum_comm]
    _ ≤ (∑ _j : Fin d, a) / d := by gcongr with j _; exact h _
    _ = a := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

lemma avV_bound {f : V d → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ v, |f v| ≤ a) (v : V d) : |avV f v| ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa [avV] using ha
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [avV, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc |∑ j, f (bitFlip j v)| ≤ ∑ j, |f (bitFlip j v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, a := sum_le_sum fun j _ => h _
    _ = a * d := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The square norm is at most the maximum times the sum. -/
lemma sq_le_of {x : Field d} {a b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ v i, |x v i| ≤ b) (ha : IncLe x a) : sq x ≤ 2 ^ d * (b * a) := by
  unfold sq
  have h : ∀ v, ∑ i, x v i ^ 2 ≤ b * a := by
    intro v
    calc ∑ i, x v i ^ 2 ≤ ∑ i, b * |x v i| := by
          refine sum_le_sum fun i _ => ?_
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hb v i) (abs_nonneg _)
      _ = b * ∑ i, |x v i| := by rw [mul_sum]
      _ ≤ b * a := mul_le_mul_of_nonneg_left (ha v) hb0
  refine (sum_le_sum fun v _ => h v).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card (V d) = 2 ^ d by simp [V]]
  push_cast
  ring

end GrayFine
