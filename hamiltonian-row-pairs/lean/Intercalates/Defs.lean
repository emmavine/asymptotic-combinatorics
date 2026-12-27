module

public import Intercalates.Statement
public import Schedules.Martingale

@[expose] public section

/-!
# The objects of the proof

The numbers of lemmas and equations in the comments of this folder are those of a draft of the article.

* a bipartite host is a relation `G : V → V → Prop`, columns first (`V = Fin n`); `F` is its complement: the cells
  already used;
* a perfect matching is a permutation (no involution, no parity), an edge is a pair `(column, symbol)` (no orientation);
* a history is a list of rows; `Schedules.Kern` is a finite process.
-/

namespace Intercalates

open Finset Equiv
open Schedules (Kern pathSum)

/-! ## Uniform perfect matchings of a host -/

section Host

variable {V : Type*} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

/-- The perfect matchings of `G`. -/
def matchings : Finset (Perm V) := univ.filter fun σ => ∀ c, G c (σ c)

/-- Average over the perfect matchings of `G`. -/
noncomputable def ex (f : Perm V → ℝ) : ℝ := (∑ σ ∈ matchings G, f σ) / (matchings G).card

/-- The edges of `G`: pairs (column, symbol). -/
def edges : Finset (V × V) := univ.filter fun e => G e.1 e.2

/-- The symbols already used in the column `c`. -/
def fC (c : V) : Finset V := univ.filter fun s => ¬G c s

/-- The columns in which the symbol `s` is already used. -/
def fS (s : V) : Finset V := univ.filter fun c => ¬G c s

/-- `G` is the complement in `K_{n,n}` of a `t`-regular graph. -/
structure IsHost (n t : ℕ) : Prop where
  card : Fintype.card V = n
  col : ∀ c, (fC G c).card = t
  sym : ∀ s, (fS G s).card = t

/-- The regularity event `Reg(t)`: double and triple codegrees of `F` are concentrated, on both sides. -/
structure Reg (n t : ℕ) (R : ℝ) : Prop where
  col2 : ∀ u v : V, u ≠ v → |((fC G u ∩ fC G v).card : ℝ) - (t : ℝ) ^ 2 / n| ≤ R
  col3 : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
    |((fC G u ∩ fC G v ∩ fC G w).card : ℝ) - (t : ℝ) ^ 3 / n ^ 2| ≤ R
  sym2 : ∀ u v : V, u ≠ v → |((fS G u ∩ fS G v).card : ℝ) - (t : ℝ) ^ 2 / n| ≤ R
  sym3 : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
    |((fS G u ∩ fS G v ∩ fS G w).card : ℝ) - (t : ℝ) ^ 3 / n ^ 2| ≤ R

variable {G}

/-- Two edges without a common vertex. -/
def Apart (e f : V × V) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2

instance : DecidableRel (Apart (V := V)) := fun e f => by unfold Apart; infer_instance

/-- The edges of `S` are pairwise disjoint. -/
def Matched (S : Finset (V × V)) : Prop := ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Apart e f

instance (S : Finset (V × V)) : Decidable (Matched S) := by unfold Matched; infer_instance

/-- `I` consists of edges of `H` which share no vertex with the other edges of `H`. -/
def Isolated (H I : Finset (V × V)) : Prop := I ⊆ H ∧ ∀ i ∈ I, ∀ e ∈ H, e ≠ i → Apart i e

/-- The centred indicator of the edge `e`. -/
noncomputable def me (j : ℝ) (e : V × V) (σ : Perm V) : ℝ := (if σ e.1 = e.2 then 1 else 0) - 1 / j

variable (G)

/-- The probability that a uniform perfect matching contains `S`. -/
noncomputable def PrS (S : Finset (V × V)) : ℝ := ex G fun σ => if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0

/-- `e_F(S)`: the edges of `F` joining two different edges of `S`, among the `k (k - 1)` transverse pairs. -/
def eF (S : Finset (V × V)) : ℕ := ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬G p.1.1 p.2.2).card

/-- The coefficient of `1 / j` in lemma 2: `k (k - 1) (1 + q) / 2 - e_F(S)`. -/
noncomputable def coef (q : ℝ) (S : Finset (V × V)) : ℝ :=
  (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 * (1 + q) - eF G S

end Host

/-! ## Statistics of rows -/

section Rows

variable {n : ℕ}

/-- `X_{στ}`: the intercalates of the rows `σ` and `τ`, counted by their two columns `p.1 < p.2`. -/
def rowX (σ τ : Perm (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.1 = τ p.2 ∧ σ p.2 = τ p.1).card

/-- Pairs of columns whose two cells `(p.1, σ p.2)`, `(p.2, σ p.1)` are in `F`.
For a new row `σ` it is `V*` of lemma 8, for a used row it is `V^i`. -/
def coll (G : Fin n → Fin n → Prop) [DecidableRel G] (σ : Perm (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬G p.1 (σ p.2) ∧ ¬G p.2 (σ p.1)).card

/-- `K_t`: the 4-cycles of `F`. -/
def squares (G : Fin n → Fin n → Prop) [DecidableRel G] : ℕ :=
  (univ.filter fun x : (Fin n × Fin n) × (Fin n × Fin n) => x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 ∧
    ¬G x.1.1 x.2.1 ∧ ¬G x.1.1 x.2.2 ∧ ¬G x.1.2 x.2.1 ∧ ¬G x.1.2 x.2.2).card

/-! ## Histories and the sequential process `Q` -/

/-- The host after the rows `h`: the cells not yet used. -/
def hostG (h : List (Perm (Fin n))) : Fin n → Fin n → Prop := fun c s => ∀ σ ∈ h, σ c ≠ s

instance (h : List (Perm (Fin n))) : DecidableRel (hostG h) := fun c s =>
  inferInstanceAs (Decidable (∀ σ ∈ h, σ c ≠ s))

/-- A valid history: rows which agree nowhere (a Latin rectangle). -/
def Rect (h : List (Perm (Fin n))) : Prop := h.Pairwise fun σ τ => ∀ c, σ c ≠ τ c

/-- The rows available after `h`. -/
def nextSet (h : List (Perm (Fin n))) : Finset (Perm (Fin n)) := matchings (hostG h)

/-- `Q`: the next row is uniform among the available ones (the identity if there is none, which never happens for a
Latin rectangle with fewer than `n` rows). -/
noncomputable def qKern (n : ℕ) : Kern (Perm (Fin n)) where
  p h a := if (nextSet h).Nonempty then (if a ∈ nextSet h then ((nextSet h).card : ℝ)⁻¹ else 0)
    else (if a = 1 then 1 else 0)
  nonneg h a := by split_ifs <;> positivity
  sum_one h := by
    by_cases hne : (nextSet h).Nonempty
    · simp only [if_pos hne]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (by exact_mod_cast (card_pos.2 hne).ne')]
    · simp only [if_neg hne]
      rw [sum_ite_eq' univ (1 : Perm (Fin n)) (fun _ => (1 : ℝ)), if_pos (mem_univ _)]

/-- The row `i` of the history. -/
def row (h : List (Perm (Fin n))) (i : ℕ) : Perm (Fin n) := h.getD i 1

/-- `A_t`: the elements of `A` which are rows of the history. -/
def At (A : Finset ℕ) (t : ℕ) : Finset ℕ := (range t).filter (· ∈ A)

/-- `a_t = |A_t|`. -/
noncomputable def aA (A : Finset ℕ) (t : ℕ) : ℝ := (At A t).card

/-- `V^A_t = ∑_{i ∈ A_t} V^i_t`. -/
noncomputable def VA (A : Finset ℕ) (h : List (Perm (Fin n))) : ℝ := ∑ i ∈ At A h.length, (coll (hostG h) (row h i) : ℝ)

/-- `Y^A_{t+1} = ∑_{i ∈ A_t} X_{i,t+1}`, for the new row `σ`. -/
noncomputable def YA (A : Finset ℕ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ :=
  ∑ i ∈ At A h.length, (rowX (row h i) σ : ℝ)

/-- `B^A_t = E[Y^A_{t+1} | h]`. -/
noncomputable def BA (A : Finset ℕ) (h : List (Perm (Fin n))) : ℝ := ex (hostG h) (YA A h)

/-- `c_A(e)`: the rows `i ∈ A_t` such that the edge opposite to `e = (c, s)` in the 4-cycle of `e` and `M_i`, which joins
the column of `s` to the symbol of `c` in the row `i`, is already used. -/
def cA (A : Finset ℕ) (h : List (Perm (Fin n))) (e : Fin n × Fin n) : ℕ :=
  ((At A h.length).filter fun i => ¬hostG h ((row h i).symm e.2) (row h i e.1)).card

/-- The scale of the fluctuations of the codegrees. -/
noncomputable def Rn (n : ℕ) : ℝ := (n : ℝ) ^ ((3 : ℝ) / 5)

/-! ## Coloured edges -/

/-- A constraint `(i, (c, s))`: the row `i` has the symbol `s` in the column `c`. -/
abbrev Cons (n : ℕ) := ℕ × (Fin n × Fin n)

def Holds (c : Cons n) (h : List (Perm (Fin n))) : Prop := row h c.1 c.2.1 = c.2.2

instance (c : Cons n) (h : List (Perm (Fin n))) : Decidable (Holds c h) := by unfold Holds; infer_instance

/-- Constraints which a Latin rectangle can satisfy together: in one row the edges are disjoint, in two rows they are
distinct. -/
def Compat (H : Finset (Cons n)) : Prop :=
  ∀ c ∈ H, ∀ d ∈ H, c ≠ d → (c.1 = d.1 → Apart c.2 d.2) ∧ (c.1 ≠ d.1 → c.2 ≠ d.2)

instance (H : Finset (Cons n)) : Decidable (Compat H) := by unfold Compat; infer_instance

/-- The number of the motifs `H i`, `i ∈ I`, which the history contains. -/
def motif {ι : Type*} (I : Finset ι) (H : ι → Finset (Cons n)) (h : List (Perm (Fin n))) : ℕ :=
  (I.filter fun i => ∀ c ∈ H i, Holds c h).card

/-! ## Blocks of rows -/

/-- `S_ab`: intercalates with one row in the block `a` and one in the block `b` (each pair of rows once). -/
def blockStat {l : ℕ} (h : List (Perm (Fin n))) (ℓ : Fin l → ℕ) (a b : Fin l) : ℕ :=
  ∑ i ∈ range (ℓ a), ∑ k ∈ range (ℓ b),
    if a < b ∨ i < k then rowX (row h (Schedules.blockStart ℓ a + i)) (row h (Schedules.blockStart ℓ b + k)) else 0

/-- Variance of the limit of `(S_ab - c_ab) / n`. -/
noncomputable def blockVar {l : ℕ} (x : Fin l → ℝ) (a b : Fin l) : ℝ := if a = b then x a ^ 2 / 4 else x a * x b / 2

/-- Main term of the centring `c_ab`. -/
noncomputable def blockMain {l : ℕ} (ℓ : Fin l → ℕ) (a b : Fin l) : ℝ :=
  if a = b then (ℓ a : ℝ) * ((ℓ a : ℝ) - 1) / 4 else (ℓ a : ℝ) * ℓ b / 2

end Rows

end Intercalates
