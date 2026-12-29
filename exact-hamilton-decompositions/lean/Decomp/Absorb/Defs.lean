module

public import Decomp.Sector.Basic
public import Decomp.Color.Defs
public import Decomp.Circuit

@[expose] public section

/-!
# Absorption of an arbitrary balanced oriented graph (Theorem 9.2 of the article): statement

The levels are numbered by `Fin (k + 1)`, in cyclic order. The places are the real vertices `V` and the virtual places `U`.
-/

namespace Decomp.Absorb

open Finset Decomp.Sector Decomp.Color

noncomputable section

section

variable {V U E S κ : Type}

/-- The things which use a physical edge: the arcs of `F`, the skips, the entries of the private sectors between real places. -/
abbrev Item (E S : Type) (Y : κ → V ⊕ U → V ⊕ U → ℝ) : Type := E ⊕ S ⊕ {q : κ × V × V // Y q.1 (.inl q.2.1) (.inl q.2.2) ≠ 0}

/-- The physical edge of an item. -/
def ends (G : OGraph V E) (tl hd : S → V) (Y : κ → V ⊕ U → V ⊕ U → ℝ) : Item E S Y → Sym2 V
  | .inl e => s(G.tail e, G.head e)
  | .inr (.inl s) => s(tl s, hd s)
  | .inr (.inr q) => s(q.1.2.1, q.1.2.2)

/-- The step from the level `i` to the level `i + 1` of the private matrix of one colour. -/
def stepBlk {W : Type} {k : ℕ} (lev : W → Fin (k + 1)) (Y : W → W → ℝ) (i : Fin (k + 1)) (x : {w // lev w = i}) (y : {w // lev w = i + 1}) : ℝ := Y x y

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]

/-- **The hypotheses of the absorption theorem.** `G` is the graph to be absorbed, with all degrees equal to `a`; `tl, hd, sc` are the
tails, the heads and the colours of the skips; `Y c` contains the private sectors of the colour `c`. -/
structure Absorbable (a₂ B D F β θ C₀ : ℝ) (nn : ℕ → ℕ) (n k : ℕ) (lev : V ⊕ U → Fin (k + 1)) (G : OGraph V E) (a : ℕ) (tl hd : S → V)
    (sc : S → κ) (Y : κ → V ⊕ U → V ⊕ U → ℝ) : Prop where
  two : 1 ≤ k
  levels : ((k + 1 : ℕ) : ℝ) ≤ C₀ * (n : ℝ) ^ θ
  virtual : (Fintype.card U : ℝ) ≤ C₀ * (n : ℝ) ^ θ
  out : ∀ x, #{e | G.tail e = x} = a
  inn : ∀ x, #{e | G.head e = x} = a
  colours : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Fintype.card κ ∧ (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ (2 : ℝ)
  density : C₀⁻¹ * (n : ℝ) ^ (-β) * Fintype.card κ ≤ a ∧ (a : ℝ) ≤ C₀ * (n : ℝ) ^ (-β) * Fintype.card κ
  /-- there are many backward arcs between any two consecutive levels -/
  back : ∀ i, (a : ℝ) * Fintype.card {w // lev w = i} ≤ C₀ * #{e | lev (.inl (G.tail e)) = i + 1 ∧ lev (.inl (G.head e)) = i}
  /-- the ends of the skips are all different -/
  skip_inj : Function.Injective (Sum.elim tl hd)
  skip_card : ∀ c, (#{s | sc s = c} : ℝ) ≤ C₀ * (n : ℝ) ^ θ
  /-- the skips compensate the differences of the sizes of the levels -/
  skip_bal : ∀ i, (#{s | lev (.inl (tl s)) = i} : ℤ) - #{s | lev (.inl (hd s)) = i + 1} =
    ((Fintype.card κ : ℤ) - a) * ((#{x : V | lev (.inl x) = i} : ℤ) - #{x : V | lev (.inl x) = i + 1})
  /-- for an even number of levels, the parity of the level is a bipartition into two equal parts -/
  parity : Even (k + 1) → (∀ e, ¬ (lev (.inl (G.tail e)) : ℕ) % 2 = (lev (.inl (G.head e)) : ℕ) % 2) ∧
    (∀ s, ¬ (lev (.inl (tl s)) : ℕ) % 2 = (lev (.inl (hd s)) : ℕ) % 2) ∧
    #{x : V | (lev (.inl x) : ℕ) % 2 = 0} = #{x : V | (lev (.inl x) : ℕ) % 2 = 1}
  support : ∀ c x y, Y c x y ≠ 0 → lev y = lev x + 1
  sector : ∀ c i, IsSector a₂ B D F nn n (stepBlk lev (Y c) i)
  /-- no physical edge occurs twice -/
  phys : Function.Injective (ends G tl hd Y)

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ] in
/-- **The conclusions**: one Hamilton circuit for each colour. -/
structure Absorbed (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (Y : κ → V ⊕ U → V ⊕ U → ℝ) (σ : κ → Equiv.Perm V) : Prop where
  circuit : ∀ c, Decomp.IsCircuit (σ c)
  arcs : ∀ e, ∃ c, σ c (G.tail e) = G.head e
  skips : ∀ s, σ (sc s) (tl s) = hd s
  /-- all other arcs are entries of the private sectors of their colour, between real places -/
  other : ∀ c x, (∃ e, G.tail e = x ∧ G.head e = σ c x) ∨ (∃ s, sc s = c ∧ tl s = x ∧ hd s = σ c x) ∨ Y c (.inl x) (.inl (σ c x)) ≠ 0
  /-- no physical edge is used twice -/
  edges : ∀ c c' x x', s(x, σ c x) = s(x', σ c' x') → c = c' ∧ x = x'

end

/-- **The absorption theorem.** The threshold depends only on the exponents, on `C₀` and on the threshold function `nn` of the sectors. -/
def AbsorptionTheorem : Prop :=
  ∀ a₂ B D F β θ C₀ : ℝ, 0 < a₂ → a₂ ≤ 1 / 4 → 0 ≤ B → 0 < D → 0 ≤ F → 0 < β → β < a₂ / 1000 → 0 ≤ θ → θ < β → 1 ≤ C₀ →
    ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V U E S κ : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E]
      [DecidableEq E] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ] (k : ℕ) (lev : V ⊕ U → Fin (k + 1)) (G : OGraph V E) (a : ℕ)
      (tl hd : S → V) (sc : S → κ) (Y : κ → V ⊕ U → V ⊕ U → ℝ), Absorbable a₂ B D F β θ C₀ nn n k lev G a tl hd sc Y →
        ∃ σ : κ → Equiv.Perm V, Absorbed G tl hd sc Y σ

/-! ## Names of the boxes -/

/-- The names of the boxes: `A j` for the paths which will use a forced arc from the level `j`, `B j` for the paths which have used a forced
arc to the level `j`, `N` for the neutral paths. -/
inductive Name (k : ℕ) : Type
  | A (j : Fin (k + 1))
  | B (j : Fin (k + 1))
  | N
  deriving DecidableEq

/-- The names as a sum type. -/
def Name.equiv (k : ℕ) : Name k ≃ (Fin (k + 1) ⊕ Fin (k + 1)) ⊕ Unit where
  toFun | .A j => .inl (.inl j) | .B j => .inl (.inr j) | .N => .inr ()
  invFun | .inl (.inl j) => .A j | .inl (.inr j) => .B j | .inr _ => .N
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (x | x) | x <;> rfl

instance (k : ℕ) : Fintype (Name k) := Fintype.ofEquiv _ (Name.equiv k).symm

/-- The boxes which exist in the level `i`. -/
def OkAt {k : ℕ} (i : Fin (k + 1)) : Name k → Prop
  | .A j => i ≤ j
  | .B j => j ≤ i
  | .N => True

/-- The boxes of the vertices of the level `i` without a forced arc. -/
def Inner {k : ℕ} (i : Fin (k + 1)) : Name k → Prop
  | .A j => i < j
  | .B j => j < i
  | .N => True

/-- The names which are common to the levels `i` and `i + 1`. -/
def Trans {k : ℕ} (i : Fin (k + 1)) : Name k → Prop
  | .A j => i < j
  | .B j => j ≤ i
  | .N => True

instance {k : ℕ} (i : Fin (k + 1)) : DecidablePred (OkAt i) := fun ν => by cases ν <;> unfold OkAt <;> infer_instance
instance {k : ℕ} (i : Fin (k + 1)) : DecidablePred (Inner i) := fun ν => by cases ν <;> unfold Inner <;> infer_instance
instance {k : ℕ} (i : Fin (k + 1)) : DecidablePred (Trans i) := fun ν => by cases ν <;> unfold Trans <;> infer_instance

lemma card_name (k : ℕ) : Fintype.card (Name k) = 2 * (k + 1) + 1 := by
  rw [Fintype.card_congr (Name.equiv k)]; simp; ring

end

end Decomp.Absorb
