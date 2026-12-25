module

public import IndepPos.Matchings
public import IndepPos.Bipartite

/-!
# Transport to the sets avoiding `R`

The independent sets of `H` disjoint from `R` are those of the graph induced on the complement of `R`.
-/

@[expose] public section

namespace IndepPos

open Finset IndepGray

section

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Independent sets as a family of finite sets. -/
def fam : Finset (Finset W) := univ.filter fun X => ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b

variable {G}

lemma mem_fam {X : Finset W} : X ∈ fam G ↔ ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b := by simp [fam]

end

/-! ## Transport to the sets avoiding `R` -/

section

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V)

/-- The graph induced on the complement of `R`. -/
abbrev outG : SimpleGraph {v : V // v ∉ R} := H.comap Subtype.val

/-- Inclusion of the complement of `R`. -/
def inc : {v : V // v ∉ R} ↪ V := Function.Embedding.subtype _

variable {H R}

lemma sum_transport (φ : Finset V → ℝ) :
    ∑ X ∈ univ.filter (fun X : Finset V => (∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b) ∧ Disjoint X R), φ X =
      ∑ S ∈ fam (outG H R), φ (S.map (inc R)) := by
  symm
  refine sum_bij (fun S _ => S.map (inc R)) (fun S hS => ?_) (fun S _ T _ h => map_injective _ h) (fun X hX => ?_)
    fun _ _ => rfl
  · rw [mem_fam] at hS
    refine mem_filter.2 ⟨mem_univ _, fun a ha b hb => ?_, disjoint_left.2 fun a ha => ?_⟩
    · obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      exact hS a' ha' b' hb'
    · obtain ⟨a', -, rfl⟩ := mem_map.1 ha
      exact a'.2
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
    refine ⟨X.subtype fun v => v ∉ R, mem_fam.2 fun a ha b hb => ?_, ?_⟩
    · exact h1 _ (mem_subtype.1 ha) _ (mem_subtype.1 hb)
    · ext a
      rw [mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact mem_subtype.1 hb
      · intro ha
        exact ⟨⟨a, disjoint_left.1 h2 ha⟩, mem_subtype.2 ha, rfl⟩

end

end IndepPos
