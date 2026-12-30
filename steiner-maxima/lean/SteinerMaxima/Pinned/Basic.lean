module

public import SteinerMaxima.Equations.Test

@[expose] public section

/-! The two charges from lines of sizes two and four. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

def FourBound (t : Table n) : Prop :=
  ∀ x y z, ∑ w, ‖four t x y z w‖ ≤ 100000 / (n:ℝ)^2

lemma pair_expand (t : Table n) (x y : Fin n) :
    ∑ a, ‖t x y a‖ =
      ‖two t x y‖ + ((∑ z, ‖three t x y z‖) + ∑ z, ∑ w, ‖four t x y z w‖) := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, sum_add_distrib, two, three, four]

lemma pair_parts (h : Mass t) (x y : Fin n) :
    ‖two t x y‖ ≤ 100000 / (n:ℝ) ∧
    (∑ z, ‖three t x y z‖) ≤ 100000 / (n:ℝ) ∧
    ∑ z, ∑ w, ‖four t x y z w‖ ≤ 100000 / (n:ℝ) := by
  have hp := h.pair x y
  rw [pair_expand] at hp
  have ha := norm_nonneg (two t x y)
  have hb : 0 ≤ ∑ z, ‖three t x y z‖ := by positivity
  have hc : 0 ≤ ∑ z, ∑ w, ‖four t x y z w‖ := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

lemma tail_expand {A : Type*} [AddCommMonoid A] (f : Tail n → A) :
    ∑ a, f a = f none + ((∑ z, f (some (z,none))) + ∑ z, ∑ w, f (some (z,some w))) := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, sum_add_distrib]

def onlyTwo (t : Table n) (p q y : Fin n) (a : Tail n) : ℝ :=
  if a = none then ‖three t p q y‖ else 0

lemma onlyTwo_nonneg (t : Table n) (p q y : Fin n) (a : Tail n) :
    0 ≤ onlyTwo t p q y a := by
  unfold onlyTwo; split <;> positivity

lemma onlyTwo_sum (h : Mass t) (x p q : Fin n) :
    ∑ y, ∑ a, ‖t x y a‖ * onlyTwo t p q y a ≤ 10^10 / (n:ℝ)^2 := by
  calc
    _ = ∑ y, ‖two t x y‖ * ‖three t p q y‖ := by
      exact sum_congr rfl fun y _ => by simp [onlyTwo, two]
    _ ≤ (100000 / (n:ℝ)) * ∑ y, ‖three t p q y‖ := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
        (pair_parts h x y).1 (norm_nonneg _)
    _ ≤ (100000 / (n:ℝ)) * (100000 / n) :=
      mul_le_mul_of_nonneg_left (pair_parts h p q).2.1 (by positivity)
    _ = _ := by ring

def pairAt (p q i j : Fin n) : ℝ := if i = p then (if j = q then 1 else 0) else 0

def doubleAt (p q i j k : Fin n) : ℝ :=
  pairAt p q i j + pairAt p q i k + pairAt p q j k +
  pairAt q p i j + pairAt q p i k + pairAt q p j k

def onlyFour (p q y : Fin n) (a : Tail n) : ℝ :=
  match a with
  | some (z, some w) => doubleAt p q y z w
  | _ => 0

lemma pairAt_nonneg (p q i j : Fin n) : 0 ≤ pairAt p q i j := by
  unfold pairAt; split_ifs <;> norm_num

lemma onlyFour_nonneg (p q y : Fin n) (a : Tail n) :
    0 ≤ onlyFour p q y a := by
  rcases a with _|⟨z, _|w⟩
  · exact le_rfl
  · exact le_rfl
  simp only [onlyFour, doubleAt]
  repeat' first | apply add_nonneg | apply pairAt_nonneg

lemma onlyFour_hit (hd : p ≠ q) (hp : p ∈ y :: suffix a) (hq : q ∈ y :: suffix a)
    (hl : (y :: suffix a).length = 3) : 1 ≤ onlyFour p q y a := by
  rcases a with _|⟨z, _|w⟩ <;> simp [suffix] at hl hp hq
  simp only [onlyFour, doubleAt]
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
    first | contradiction | (simp only [pairAt]; split_ifs <;> norm_num)

end Pinned

end

end SteinerMaxima
