module

public import BlockLaws.Exact.Projection

/-!
# Three successive finite population contractions

The real arrays are indexed in the order of the three position axes.
The averages are evaluated in reverse order.
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n D i j k : ℕ} {s : Sizes i} {t : Sizes j} {u : Sizes k}

abbrev Grid (n : ℕ) := Fin n → Fin n → Fin n → ℝ

/-- Zero line sums in the three directions. -/
def Vanishing (G : Grid n) : Prop :=
  (∀ y z, ∑ x, G x y z = 0) ∧ (∀ x z, ∑ y, G x y z = 0) ∧
  (∀ x y, ∑ z, G x y z = 0)

def twice (s : Sizes i) (t : Sizes j) (a : Fin i) (b : Fin j)
    (X : Paint n i) (Y : Paint n j) (v : Fin n → Fin n → ℝ) : ℝ :=
  project t b Y (fun y => project s a X (fun x => v x y))

def contract (s : Sizes i) (t : Sizes j) (u : Sizes k) (a : Block D i j k) (G : Grid n)
    (X : Paint n i) (Y : Paint n j) (Z : Paint n k) : ℝ :=
  project u a.2 Z (fun z => twice s t a.1.2.1 a.1.2.2 X Y (fun x y => G x y z))

theorem contract_mean (hn : 0 < n) (hu : (∑ a, u a) = n)
    (s : Sizes i) (t : Sizes j) (a : Block D i j k) (G : Grid n) :
    expect n s t u (contract s t u a G) = 0 := by
  unfold expect contract
  simp_rw [project_mean hn hu]
  simp [avg]

/-- First average over the second coloring and then over the first. -/
theorem twice_product (hn : 1 < n) (hs : (∑ a, s a) = n) (ht : (∑ a, t a) = n)
    (a a' : Fin i) (b b' : Fin j) (f g : Fin n → Fin n → ℝ)
    (hx : ∀ y, ∑ x, g x y = 0) (hy : ∀ x, ∑ y, g x y = 0) :
    avg (uniform n s) (fun X => avg (uniform n t) (fun Y =>
      twice s t a b X Y f * twice s t a' b' X Y g)) =
    correction n t b b' * correction n s a a' * ∑ y, ∑ x, f x y * g x y := by
  let F (X : Paint n i) (y : Fin n) := project s a X (fun x => f x y)
  let G (X : Paint n i) (y : Fin n) := project s a' X (fun x => g x y)
  have hz (X : Paint n i) : ∑ y, G X y = 0 :=
    project_sum_zero s a' X (fun y x => g x y) hy
  have he (X : Paint n i) : avg (uniform n t) (fun Y =>
      twice s t a b X Y f * twice s t a' b' X Y g) =
      correction n t b b' * ∑ y, F X y * G X y :=
    project_product hn ht b b' (F X) (G X) (hz X)
  have he' (y : Fin n) : avg (uniform n s) (fun X => F X y * G X y) =
      correction n s a a' * ∑ x, f x y * g x y :=
    project_product hn hs a a' _ _ (hx y)
  simp_rw [he]
  rw [mul_avg, avg_sum]
  simp_rw [he']
  rw [← Finset.mul_sum, mul_assoc]

/-- Contracting in the first two directions preserves the zero sum in the third. -/
theorem twice_sum_zero (s : Sizes i) (t : Sizes j) (a : Fin i) (b : Fin j)
    (X : Paint n i) (Y : Paint n j) {G : Grid n} (hg : Vanishing G) :
    (∑ z, twice s t a b X Y (fun x y => G x y z)) = 0 :=
  project_sum_zero t b Y (fun z y => project s a X (fun x => G x y z))
    (fun y => project_sum_zero s a X (fun z x => G x y z) (fun x => hg.2.2 x y))

/-- Each axis contributes its categorical covariance and one correction n/(n-1). -/
theorem triple_product (hn : 1 < n) (hs : (∑ a, s a) = n) (ht : (∑ a, t a) = n)
    (hu : (∑ a, u a) = n) (a b : Block D i j k) (F G : Grid n) (hg : Vanishing G) :
    expect n s t u (fun X Y Z => contract s t u a F X Y Z * contract s t u b G X Y Z) =
      correction n u a.2 b.2 *
      (correction n t a.1.2.2 b.1.2.2 * correction n s a.1.2.1 b.1.2.1) *
      ∑ z, ∑ y, ∑ x, F x y z * G x y z := by
  let U (X : Paint n i) (Y : Paint n j) (z : Fin n) :=
    twice s t a.1.2.1 a.1.2.2 X Y (fun x y => F x y z)
  let V (X : Paint n i) (Y : Paint n j) (z : Fin n) :=
    twice s t b.1.2.1 b.1.2.2 X Y (fun x y => G x y z)
  have he (X : Paint n i) (Y : Paint n j) :
      avg (uniform n u) (fun Z => contract s t u a F X Y Z * contract s t u b G X Y Z) =
      correction n u a.2 b.2 * ∑ z, U X Y z * V X Y z :=
    project_product hn hu _ _ (U X Y) (V X Y) (twice_sum_zero s t _ _ X Y hg)
  have he' (z : Fin n) : avg (uniform n s) (fun X => avg (uniform n t)
      (fun Y => U X Y z * V X Y z)) =
      correction n t a.1.2.2 b.1.2.2 * correction n s a.1.2.1 b.1.2.1 *
        ∑ y, ∑ x, F x y z * G x y z :=
    twice_product hn hs ht _ _ _ _ _ _ (fun y => hg.1 y z) (fun x => hg.2.1 x z)
  unfold expect
  simp_rw [he, mul_avg, avg_sum, he']
  rw [← Finset.mul_sum, ← mul_assoc]

end
end BlockLaws.Exact
