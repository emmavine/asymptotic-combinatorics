module

public import Mathlib
public import ArcMarginals.Common.FiniteProbability

@[expose] public section

/-!
# The random colouring by proposals: definitions

An oriented graph is given by its arcs `E`, with `tail, head : E → V`. Each arc has `R` proposals, which are independent uniform
colours. In the round `i` an arc without a colour proposes `X (e, i)`; the proposal is refused if an adjacent arc has this colour,
or has no colour yet and proposes the same one.
-/

namespace Decomp.Color

open Finset Function ArcMarginals

/-- An oriented graph: no loop, at most one arc between two vertices, whatever the directions are. -/
structure OGraph (V E : Type) where
  tail : E → V
  head : E → V
  ne : ∀ e, tail e ≠ head e
  simple : ∀ e f, (tail e = tail f ∧ head e = head f) ∨ (tail e = head f ∧ head e = tail f) → e = f

variable {V E κ : Type}

namespace OGraph

/-- The arc `e` contains the vertex `x`. -/
def Inc (G : OGraph V E) (e : E) (x : V) : Prop := G.tail e = x ∨ G.head e = x

/-- Two different arcs with a common vertex. -/
def Adj (G : OGraph V E) (e f : E) : Prop := e ≠ f ∧ ∃ x, G.Inc e x ∧ G.Inc f x

/-- All in- and out-degrees are at most `a`. -/
def DegLE [Fintype E] [DecidableEq V] (G : OGraph V E) (a : ℕ) : Prop :=
  ∀ x, #{e | G.tail e = x} ≤ a ∧ #{e | G.head e = x} ≤ a

end OGraph

/-- `Reach r j e f`: a walk of length at most `j` for the relation `r` leads from `e` to `f`. -/
def Reach (r : E → E → Prop) : ℕ → E → E → Prop
  | 0, e, f => e = f
  | j + 1, e, f => Reach r j e f ∨ ∃ g, Reach r j e g ∧ r g f

open Classical in
/-- One round. An arc `f` without a colour stands for the colour that it proposes. -/
noncomputable def step (G : OGraph V E) (x : E → κ) (φ : E → Option κ) (e : E) : Option κ :=
  match φ e with
  | some c => some c
  | none => if ∃ f, G.Adj e f ∧ (φ f).getD (x f) = x e then none else some (x e)

/-- The partial colouring after `i` rounds. -/
noncomputable def run (G : OGraph V E) {R : ℕ} (X : E × Fin R → κ) : ℕ → E → Option κ
  | 0 => fun _ => none
  | i + 1 => if h : i < R then step G (fun e => X (e, ⟨i, h⟩)) (run G X i) else run G X i

/-- The final partial colouring. -/
noncomputable def colour (G : OGraph V E) {R : ℕ} (X : E × Fin R → κ) : E → Option κ := run G X R

/-- The state of a vertex with respect to a colour. -/
inductive State
  | out
  | inn
  | free
  deriving DecidableEq

instance : Fintype State := ⟨{.out, .inn, .free}, fun s => by cases s <;> decide⟩

open Classical in
/-- The state of `x` for the colour `c` in a partial colouring. -/
noncomputable def state (G : OGraph V E) (φ : E → Option κ) (c : κ) (x : V) : State :=
  if ∃ e, G.tail e = x ∧ φ e = some c then .out else if ∃ e, G.head e = x ∧ φ e = some c then .inn else .free

section Space

variable (V E κ) (Λ : Type) (R : ℕ)

/-- The values of the variables: a colour for a proposal, a label for a pair (vertex, colour). -/
abbrev Val : (E × Fin R) ⊕ (V × κ) → Type
  | .inl _ => κ
  | .inr _ => Λ

instance [Fintype κ] [Fintype Λ] : ∀ i, Fintype (Val V E κ Λ R i)
  | .inl _ => inferInstanceAs (Fintype κ)
  | .inr _ => inferInstanceAs (Fintype Λ)

instance [DecidableEq κ] [DecidableEq Λ] : ∀ i, DecidableEq (Val V E κ Λ R i)
  | .inl _ => inferInstanceAs (DecidableEq κ)
  | .inr _ => inferInstanceAs (DecidableEq Λ)

variable {V E κ Λ}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ]

/-- The law of one variable. -/
noncomputable def law (q : V × κ → Λ → ℝ) : ∀ i, Val V E κ Λ R i → ℝ
  | .inl _ => fun _ => (Fintype.card κ : ℝ)⁻¹
  | .inr l => q l

/-- **The probability space**: uniform independent proposals, and one independent label for each vertex and each colour. -/
@[reducible] noncomputable def space (E : Type) [Fintype E] [DecidableEq E] (q : V × κ → Λ → ℝ) (q0 : ∀ l b, 0 ≤ q l b)
    (q1 : ∀ l, ∑ b, q l b = 1) : FinProd where
  ι := (E × Fin R) ⊕ (V × κ)
  Ω := Val V E κ Λ R
  p := law R q
  p_nonneg := by
    rintro (i | l) a
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact q0 l a
  p_sum := by
    rintro (i | l)
    · change ∑ _a : κ, (Fintype.card κ : ℝ)⁻¹ = 1
      simp
    · exact q1 l

variable {R} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

/-- The proposals of an outcome. -/
def props (ω : (space R E q q0 q1).Outcome) (i : E × Fin R) : κ := ω (.inl i)

/-- The labels of an outcome. -/
def label (ω : (space R E q q0 q1).Outcome) (l : V × κ) : Λ := ω (.inr l)

/-- An event on the state and the label of `x` for the colour `c`. -/
def Active (G : OGraph V E) (c : κ) (φ : V → State → Λ → Prop) (x : V) (ω : (space R E q q0 q1).Outcome) : Prop :=
  φ x (state G (colour G (props ω)) c x) (label ω (x, c))

end Space

end Decomp.Color
