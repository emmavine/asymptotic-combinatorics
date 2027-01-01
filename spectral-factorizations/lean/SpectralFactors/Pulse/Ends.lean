module

public import SpectralFactors.Pulse.Neighbors

@[expose] public section

/-! Evaluating an edge function in a fixed order of its endpoints. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

/-- Fix one order of the endpoints for each ordinary edge. -/
def view (e : Finset V) (w : V → V → ℝ) : ℝ :=
  if h : ∃ x y, x ≠ y ∧ e = link x y then w h.choose h.choose_spec.choose else 0

lemma view_eq (hg : Simple G) (he : e ∈ G) :
    ∃ x y, x ≠ y ∧ e = link x y ∧ ∀ w : V → V → ℝ, view e w = w x y := by
  have h := hg.pair he
  exact ⟨_,_,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2,fun w => dif_pos h⟩

lemma view_link (hne : x ≠ y) (w : V → V → ℝ) (hw : w x y = w y x) :
    view (link x y) w = w x y := by
  have h : ∃ a b, a ≠ b ∧ link x y = link a b := ⟨x,y,hne,rfl⟩
  rw [view,dif_pos h]
  let a := h.choose
  let b := h.choose_spec.choose
  have hh : link x y = link a b := h.choose_spec.choose_spec.2
  change w a b = w x y
  have hx : x = a ∨ x = b := mem_link.mp (hh ▸ (show x ∈ link x y by simp))
  have hy : y = a ∨ y = b := mem_link.mp (hh ▸ (show y ∈ link x y by simp))
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (hne (hx.trans hy.symm)).elim
  · rw [← hx,← hy]
  · rw [← hx,← hy,hw]
  · exact (hne (hx.trans hy.symm)).elim

/-- An edge observable depending on both endpoint symbols. -/
def value (w : V → V → X → X → ℝ) (f : V → X) (e : Finset V) :=
  view e fun x y => w x y (f x) (f y)

def ideal (μ : V → X → ℝ) (w : V → V → X → X → ℝ) (e : Finset V) :=
  view e fun x y => second μ x y (w x y)

def support (R : Code P B μ η) (e : Finset V) := e.biUnion R.loc

lemma support_size (R : Code P B μ η) (hg : Simple G) (he : e ∈ G) :
    (support R e).card ≤ 4 := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (s:=e) (fun x _ => R.size x)).trans ?_
  simp [hg _ he]

lemma support_read (R : Code P B μ η) {c : P.ι} :
    c ∈ support R e ↔ ∃ x ∈ e, x ∈ readers R c := by simp [support,readers]

lemma observation (R : Code P B μ η) (hg : Simple G) (he : e ∈ G)
    (w : V → V → X → X → ℝ) :
    P.DependsOn (fun ω => value w (fun x => R.word x ω) e) (support R e) := by
  intro ω ω' ha
  obtain ⟨x,y,hne,he,hr⟩ := view_eq hg he
  have hb (z : V) (hz : z ∈ e) : R.word z ω = R.word z ω' :=
    R.dep z ω ω' (fun c hc => ha c (mem_biUnion.mpr ⟨z,hz,hc⟩))
  simp only [value,hr,hb x (by simp [he]),hb y (by simp [he])]

end Pulse

end

end SpectralFactors
