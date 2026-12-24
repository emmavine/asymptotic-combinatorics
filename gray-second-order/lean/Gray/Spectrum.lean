module

public import Gray.ConditionalTheorem
public import RS.Defs

/-!
# Directions of the edges of a Gray code
-/

@[expose] public section

open Finset Equiv SimpleGraph CycleLists Splicing
open RuskeySavage (V IsDir)
open RuskeySavage renaming flip → bitFlip

noncomputable section

namespace Gray3

variable {α : Type*} [Fintype α] [DecidableEq α]

structure Tour (G : SimpleGraph α) (σ : Perm α) : Prop where
  adj : ∀ x, G.Adj x (σ x)
  all : ∀ x y, σ.SameCycle x y
  noTwo : ∀ x, σ (σ x) ≠ x

theorem formPerm_tour {G : SimpleGraph α} {l : List α} (hl : IsCycOn G Set.univ l) :
    Tour G l.formPerm := by
  have hh : l.formPerm.IsCycleOn (↑(univ : Finset α) : Set α) := by
    have hu : {a | a ∈ l} = (↑(univ : Finset α) : Set α) := by ext a; simp [hl.mem]
    rw [← hu]
    exact hl.nodup.isCycleOn_formPerm
  refine ⟨fun x => adj_formPerm hl.nodup hl.chain ((hl.mem x).mpr trivial),
    fun x y => hh.2 (mem_univ x) (mem_univ y), ?_⟩
  intro x hx
  have hdiv := (hh.pow_apply_eq (mem_univ x) (n := 2)).mp (by simpa [pow_two] using hx)
  have he : l.toFinset = univ := by ext a; simp [hl.mem]
  have hcard := List.toFinset_card_of_nodup hl.nodup
  rw [he] at hcard
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have := hl.len
  omega

theorem exists_tour {G : SimpleGraph α} {E : Finset (Sym2 α)} (he : E ∈ hamCycleSet G) :
    ∃ σ, Tour G σ ∧ permEdges σ = E := by
  obtain ⟨l, hl, rfl⟩ := he
  exact ⟨_, formPerm_tour hl, permEdges_formPerm hl⟩

omit [Fintype α] [DecidableEq α] in
lemma Tour.edge_injective {G : SimpleGraph α} {σ : Perm α} (h : Tour G σ) :
    Function.Injective fun v => s(v, σ v) := by
  intro v w he
  rcases Sym2.eq_iff.mp he with ⟨hh, _⟩ | ⟨h₁, h₂⟩
  · exact hh
  · exact (h.noTwo v (by rw [h₂, ← h₁])).elim

namespace Spectrum

variable {n : ℕ}

end Spectrum
end Gray3
