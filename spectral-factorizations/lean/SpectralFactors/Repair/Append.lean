module

public import SpectralFactors.Repair.Prefix

@[expose] public section

/-! Append the factorization of the residual graph to the ordinary colors. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {D d s : ℕ} {Q : Fin D → Edges V} {L : Fin s → Edges V}

lemma prefix_unique (h : Prefix G Q) {e : Finset V} {i j : Fin D}
    (hi : e ∈ Q i) (hj : e ∈ Q j) : i = j := by
  by_contra hn
  exact disjoint_left.mp (h.disjoint _ _ hn) hi hj

lemma append_valid (h : Prefix G Q) (hl : Factorization (G \ marked Q) s L) :
    Factorization G (D+s) (Fin.append Q L) := by
  constructor
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact ⟨h.inside i,h.one i⟩
    rw [Fin.append_right]
    exact ⟨(hl.1 i).1.trans sdiff_subset,(hl.1 i).2⟩
  intro e he
  by_cases hc : e ∈ marked Q
  · obtain ⟨i,hi⟩ := mem_marked.mp hc
    refine ⟨Fin.castAdd s i,by simpa only [Fin.append_left] using hi,?_⟩
    intro k
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) k
    · simp only [Fin.append_left] at hj
      rw [prefix_unique h hj hi]
    simp only [Fin.append_right] at hj
    exact ((mem_sdiff.mp ((hl.1 j).1 hj)).2 hc).elim
  obtain ⟨i,hi,hu⟩ := hl.2 e (mem_sdiff.mpr ⟨he,hc⟩)
  refine ⟨Fin.natAdd D i,by simpa only [Fin.append_right] using hi,?_⟩
  intro k
  refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) k
  · simp only [Fin.append_left] at hj
    exact (hc (mark_sub Q j hj)).elim
  simp only [Fin.append_right] at hj
  rw [hu j hj]

theorem append (hd : D+s=d) (h : Prefix G Q) (hl : Factorization (G \ marked Q) s L) :
    ∃ F, Factorization G d F ∧ first hd F = Q := by
  subst d
  refine ⟨Fin.append Q L,append_valid h hl,?_⟩
  funext i
  exact Fin.append_left _ _ _
end

end SpectralFactors.Repair
