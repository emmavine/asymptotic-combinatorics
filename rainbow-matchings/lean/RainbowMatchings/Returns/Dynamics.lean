module

public import RainbowMatchings.Local.Operators

@[expose] public section

/-! One step of the marked recurrences with the empty row set to zero. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- An optional colour and a set of vertices index the requirements. -/
abbrev Vec (n : ℕ) := Option (Fin n) → VSet n → ℝ

def marks : Option (Fin n) → VSet n → ℕ
  | none, S => S.card
  | some _, S => S.card + 1

def full (s : Fin n) (χ : Coloring n) (j : ℕ) : Vec n
  | none => X s χ j
  | some c => Y s χ j c

def unitVec : Vec n := fun d S => if marks d S = 0 then 1 else 0

def marked (s : Fin n) (χ : Coloring n) (j : ℕ) : Vec n :=
  fun d S => if marks d S = 0 then 0 else full s χ j d S

def vertex (s : Fin n) (χ : Coloring n) (F : Vec n) (x : Fin n) (S : VSet n) : ℝ :=
  ∑ y, ∑ c, t s χ x y c * (L y (F (some c)) (insert x S) - L y (F (some c)) S)

def colour (s : Fin n) (χ : Coloring n) (F : Vec n) (c : Fin n) (S : VSet n) : ℝ :=
  (∑ u, ∑ v, t s χ u v c * L u (L v (fun T => F none T - F (some c) T)) S) / 2

/-- At each nonempty uncoloured state remove the least required vertex. -/
def step (s : Fin n) (χ : Coloring n) (F : Vec n) : Vec n
  | none, S =>
    if h : S.Nonempty then vertex s χ F (S.min' h) (S.erase (S.min' h)) else 0
  | some c, S => colour s χ F c S

def readout (s : Fin n) (χ : Coloring n) (F : Vec n) : ℝ :=
  -(∑ u, ∑ v, ∑ c, t s χ u v c * F (some c) {u,v}) / 2

lemma full_zero (s : Fin n) (χ : Coloring n) : full s χ 0 = unitVec := by
  funext d S
  cases d <;> simp [full, unitVec, marks, X_zero, Y_zero]

lemma marked_zero (s : Fin n) (χ : Coloring n) : marked s χ 0 = 0 := by
  funext d S
  simp only [marked, full_zero, unitVec, Pi.zero_apply]
  split <;> rfl

lemma step_full (hn : 4 ≤ n) (hf : Factorization s χ) (j : ℕ) :
    step s χ (full s χ j) = marked s χ (j+1) := by
  funext d S
  cases d with
  | none =>
    by_cases h : S.Nonempty
    · have hx := min'_mem S h
      have hh := X_rec hn hf j (S.min' h) (S.erase (S.min' h)) (notMem_erase _ _)
      rw [insert_erase hx] at hh
      simp only [step, dif_pos h, vertex, full, marked, marks, ne_of_gt (card_pos.mpr h),
        if_false, insert_erase hx]
      exact hh.symm
    · simp [not_nonempty_iff_eq_empty.mp h, step, marked, marks]
  | some c =>
    simp only [step, colour, full, marked, marks, Nat.succ_ne_zero, if_false]
    change (∑ u, ∑ v, t s χ u v c * L u (L v (Z s χ j c)) S) / 2 = Y s χ (j+1) c S
    rw [← Y_rec hn hf]
    ring

lemma readout_full (hn : 4 ≤ n) (hf : Factorization s χ) (j : ℕ) :
    readout s χ (full s χ j) = ((j:ℝ)+1) * b s χ (j+1) := by
  simp only [readout, full]
  rw [← b_rec hn hf]
  ring

lemma readout_unit (s : Fin n) (χ : Coloring n) :
    readout s χ unitVec = 0 := by
  simp [readout, unitVec, marks]

/-- A linear combination written pointwise so that both families of sums use the same rule. -/
def combine (F : Vec n) (r : ℝ) (G : Vec n) : Vec n := fun d S => F d S * r + G d S

lemma decompose (s : Fin n) (χ : Coloring n) (j : ℕ) :
    full s χ j = combine unitVec (b s χ j) (marked s χ j) := by
  funext d S
  by_cases hk : marks d S = 0
  · cases d with
    | none =>
      have hS : S = ∅ := card_eq_zero.mp hk
      simp [combine, unitVec, marked, hk, full, hS, marks, X_empty]
    | some c => simp [marks] at hk
  · simp [combine, unitVec, marked, hk]

lemma vertex_combine (s : Fin n) (χ : Coloring n) (F : Vec n) (r : ℝ) (G : Vec n)
    (x : Fin n) (S : VSet n) :
    vertex s χ (combine F r G) x S = vertex s χ F x S * r + vertex s χ G x S := by
  simp only [vertex, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
  simp only [L, A, combine]
  ring

lemma colour_combine (s : Fin n) (χ : Coloring n) (F : Vec n) (r : ℝ) (G : Vec n)
    (c : Fin n) (S : VSet n) :
    colour s χ (combine F r G) c S = colour s χ F c S * r + colour s χ G c S := by
  rw [colour, colour, colour, div_mul_eq_mul_div, ← add_div]
  congr 1
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [L, A, combine]
  ring

lemma step_combine (s : Fin n) (χ : Coloring n) (F : Vec n) (r : ℝ) (G : Vec n) :
    step s χ (combine F r G) = combine (step s χ F) r (step s χ G) := by
  funext d S
  change _ = step s χ F d S * r + step s χ G d S
  cases d with
  | none =>
    simp only [step]
    split
    · exact vertex_combine _ _ _ _ _ _ _
    · ring
  | some c => exact colour_combine _ _ _ _ _ _ _

lemma readout_combine (s : Fin n) (χ : Coloring n) (F : Vec n) (r : ℝ) (G : Vec n) :
    readout s χ (combine F r G) = readout s χ F * r + readout s χ G := by
  unfold readout
  rw [div_mul_eq_mul_div, ← add_div, neg_mul, ← neg_add]
  congr 2
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun c _ => ?_
  simp only [combine]
  ring

end

end RainbowMatchings.Returns
