module

public import HamRows.Statement
public import HamRows.Cycle
public import Intercalates.Assembly.Transfer
public import Intercalates.EdgeProbability
public import Variance.Rate.Main
public import Variance.Laws.Crude
public import Variance.Laws.Donsker
public import Variance.Row.Mgf
public import Spectre.Light.Main
public import Spectre.Net.Main

/-!
# The objects of the proof

Histories (lists of rows), the row by row construction `qKern n`, `ex (hostG h)` (mean over the next row), the uniform law `EU n` and the
first rows `rounds t F` are those of `Intercalates`. `row h r` is the row `r` of the history `h`. New here:

* `hamI σ τ`: the indicator of a Hamiltonian pair; `pH h r`: the conditional probability that the next row and the row `r` form one;
  `Wh h σ`: the number of rows of `h` which form one with `σ`;
* `detL h r`: the determinant of the article (`det_⊥ (I + X) = det (I + X - (t / (j n)) J)`);
* the new row is revealed column by column: `st l`, `bet β l`, `rKern G`;
* `statL u h`: the centred sum over the pairs of rows of `h`, with coefficients `u`; `martL`, `Vu`, `PhiL`.
-/

@[expose] public section

namespace HamRows

open Finset Equiv Intercalates
open Schedules (Kern pathSum)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-! ## Hamiltonian pairs in a history -/

def hamI (σ τ : Perm (Fin n)) : ℝ := if IsHam σ τ then 1 else 0

/-- The conditional probability that the next row and the row `r` form a Hamiltonian pair. -/
def pH (h : List (Perm (Fin n))) (r : ℕ) : ℝ := ex (hostG h) fun σ => hamI (row h r) σ

/-- The number of rows of `h` which form a Hamiltonian pair with `σ`. -/
def Wh (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ := ∑ r ∈ range h.length, hamI (row h r) σ

/-- `∑_{r < s} |p_{r,s} - e / n|` over the first rows. -/
def DeltaL (h : List (Perm (Fin n))) : ℝ := ∑ s ∈ range h.length, ∑ r ∈ range s, |pH (h.take s) r - Real.exp 1 / n|

/-! ## The determinant -/

/-- The number of rows of `h` with the symbol `s` in the column `c`, as a real number. -/
def cnt (h : List (Perm (Fin n))) (c s : Fin n) : ℝ := ((range h.length).filter fun i => row h i c = s).card

/-- `X - (t / (j n)) J`, `X = A M_rᵀ / j`, `j = n - t`: the matrix `X` on the vectors of sum zero, and zero on the constants. -/
def Xz (h : List (Perm (Fin n))) (r : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun c d =>
  (cnt h c (row h r d) - (h.length : ℝ) / n) / ((n : ℝ) - h.length)

def detL (h : List (Perm (Fin n))) (r : ℕ) : ℝ := (1 + Xz h r).det

/-- `A - (t / n) J`. -/
def Ac (h : List (Perm (Fin n))) (c s : Fin n) : ℝ := cnt h c s - (h.length : ℝ) / n

/-- `‖A - (t / n) J‖ ≤ C √n`. -/
def Spec (C : ℝ) (h : List (Perm (Fin n))) : Prop :=
  ∀ y z : Fin n → ℝ, |∑ c, ∑ s, y c * Ac h c s * z s| ≤ C * √n * (Spectre.norm2 y * Spectre.norm2 z)

/-- `T_k = tr ((A° Mᵀ) ^ k)` for the next row `σ` (matrix `M`). -/
def Tr (k : ℕ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ :=
  ((show Matrix (Fin n) (Fin n) ℝ from fun c d => Ac h c (σ d)) ^ k).trace

/-! ## The new row, column by column

A step is `some (x, y)`: the column `x` has the symbol `y`. (`none` never occurs before all the columns are revealed.) The state is the
set of the remaining columns and a permutation which has the revealed values; the remaining symbols are its values on the remaining
columns (`Intercalates.pm`, `rep`). -/

abbrev Stp (n : ℕ) := Option (Fin n × Fin n)

def st (l : List (Stp n)) : Finset (Fin n) × Perm (Fin n) :=
  l.foldl (fun s a => a.elim s fun p => (s.1.erase p.1, rep s.2 p.1 p.2)) (univ, 1)

/-- The ends of the paths: `bet β l x` is the symbol which closes a cycle of `β⁻¹ N` if it is put into the column `x`. -/
def bet (β : Perm (Fin n)) (l : List (Stp n)) : Perm (Fin n) := l.foldl (fun β a => a.elim β fun p => rep β p.1 p.2) β

/-- The process can continue. -/
def Live (G : Fin n → Fin n → Prop) (l : List (Stp n)) : Prop := (st l).1.Nonempty ∧ (pm G (st l).1 (st l).2).Nonempty

theorem sum_prE_all {G : Fin n → Fin n → Prop} {A : Finset (Fin n)} {ρ : Perm (Fin n)} {u : Fin n} (hu : u ∈ A)
    (h : (pm G A ρ).Nonempty) : ∑ v, prE G A ρ u v = 1 := by
  rw [← sum_prE hu h]
  symm
  refine sum_subset (subset_univ _) fun v _ hv => ?_
  unfold prE pmE
  rw [filter_false_of_mem, card_empty, Nat.cast_zero, zero_div]
  intro σ hσ e
  exact hv (mem_nC.2 ⟨e ▸ pm_apply_mem hσ hu, e ▸ (mem_pm.1 hσ).2 u hu⟩)

/-- A uniformly random remaining column, and its symbol in a uniformly random perfect matching of what remains. -/
def rKern (G : Fin n → Fin n → Prop) : Kern (Stp n) where
  p l
    | none => if Live G l then 0 else 1
    | some a => if Live G l then (if a.1 ∈ (st l).1 then prE G (st l).1 (st l).2 a.1 a.2 / (st l).1.card else 0) else 0
  nonneg l a := by
    rcases a with _ | a
    · dsimp only; split_ifs <;> norm_num
    · dsimp only
      split_ifs
      · exact div_nonneg prE_nonneg (Nat.cast_nonneg _)
      · exact le_rfl
      · exact le_rfl
  sum_one l := by
    rw [Fintype.sum_option]
    dsimp only
    split_ifs with h
    · have c0 : ((st l).1.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h.1).ne'
      rw [zero_add, Fintype.sum_prod_type]
      have : ∀ x, ∑ y, (if (x, y).1 ∈ (st l).1 then prE G (st l).1 (st l).2 (x, y).1 (x, y).2 / (st l).1.card else 0) =
          if x ∈ (st l).1 then ((st l).1.card : ℝ)⁻¹ else 0 := by
        intro x
        by_cases hx : x ∈ (st l).1
        · simp only [if_pos hx]
          rw [← sum_div, sum_prE_all hx h.2, one_div]
        · simp only [if_neg hx, sum_const_zero]
      rw [sum_congr rfl fun x _ => this x, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ c0]
    · rw [sum_const_zero, add_zero]

/-- The step `a` closes a cycle for one of the rows of `R`. -/
def Closes (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) (a : Stp n) : Prop :=
  ∃ r ∈ R, ∃ x y, a = some (x, y) ∧ bet (row h r) l x = y

/-- No step closes a cycle. -/
def Open_ (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : Prop :=
  ∀ s, ∀ a, l[s]? = some a → ¬Closes h R (l.take s) a

/-- Every remaining vertex has at most `2 κ M` non-neighbours among the `M` remaining vertices of the other side. -/
def RegAt (κ : ℝ) (G : Fin n → Fin n → Prop) (l : List (Stp n)) : Prop :=
  (∀ c ∈ (st l).1, ((mC G (st l).1 (st l).2 c).card : ℝ) ≤ 2 * κ * (st l).1.card) ∧
    ∀ s ∈ syms (st l).1 (st l).2, ((mS G (st l).1 s).card : ℝ) ≤ 2 * κ * (st l).1.card

/-- The remaining columns `x` for which `bet β l x` is a used symbol. -/
def forb (G : Fin n → Fin n → Prop) (β : Perm (Fin n)) (l : List (Stp n)) : ℕ := ((st l).1.filter fun x => ¬G x (bet β l x)).card

/-- The coincidences between the ends of the paths of the rows of `R`. -/
def coin (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : ℕ :=
  (((st l).1 ×ˢ R).filter fun p => ∃ r ∈ R, r ≠ p.2 ∧ bet (row h r) l p.1 = bet (row h p.2) l p.1).card

/-! ## Sums over pairs of rows, with coefficients -/

/-- The contribution of the next row `σ`. -/
def Yu (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ := ∑ r ∈ range h.length, u r h.length * hamI (row h r) σ

def statL (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ s ∈ range h.length, ∑ r ∈ range s, u r s * (hamI (row h r) (row h s) - Real.exp 1 / n)

/-- The martingale part of `statL u`. -/
def martL (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ := pathSum (fun h σ => Yu u h σ - ex (hostG h) (Yu u h)) h

/-- `V`, the limit variance at finite size. -/
def Vu (u : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ := Real.exp 1 / n * ∑ s ∈ range m, ∑ r ∈ range s, u r s ^ 2

/-- The normalised sum of the squares. -/
def PhiL (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ :=
  (∑ s ∈ range h.length, (Yu u (h.take s) (row h s) - Real.exp 1 / n * ∑ r ∈ range s, u r s) ^ 2) / Vu u h.length n

end

end HamRows
