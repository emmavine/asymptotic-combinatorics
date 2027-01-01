module

public import SpectralFactors.Bipartite.Coloring
public import SpectralFactors.Bipartite.Many

@[expose] public section

/-! Adding one perfect matching to a factorization of the remaining graph. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G M : Edges V} {d : ℕ}

lemma sdiff_piece (hg : Piece G (d + 1)) (hM : M ∈ perfect G) :
    Piece (G \ M) d := by
  obtain ⟨hr,A,hc⟩ := hg
  obtain ⟨hm,hd⟩ := mem_perfect.mp hM
  constructor
  · intro x
    have hh := deg_sdiff hm x
    rw [hr x,hd x] at hh
    omega
  · refine ⟨A,Subset.antisymm (cut_sub _ _) ?_⟩
    intro e he
    have hG := (mem_sdiff.mp he).1
    have hc' : e ∈ cut G A := by rw [hc]; exact hG
    exact mem_cut.mpr ⟨he,(mem_cut.mp hc').2⟩

lemma add_valid (hM : M ∈ perfect G) (T : Coloring (G \ M) d) :
    Factorization G (d+1) (Fin.cons M T.val) := by
  obtain ⟨hm,hd⟩ := mem_perfect.mp hM
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using And.intro hm hd
    · rw [Fin.cons_succ]
      exact ⟨(T.property.1 j).1.trans sdiff_subset, (T.property.1 j).2⟩
  intro e he
  by_cases hem : e ∈ M
  · refine ⟨0,by simpa only [Fin.cons_zero] using hem,?_⟩
    intro i
    refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i
    simp only [Fin.cons_succ] at hj
    exact False.elim ((mem_sdiff.mp ((T.property.1 j).1 hj)).2 hem)
  · obtain ⟨j,hj,hu⟩ := T.property.2 e (mem_sdiff.mpr ⟨he,hem⟩)
    refine ⟨j.succ,by simpa only [Fin.cons_succ] using hj,?_⟩
    intro i
    refine Fin.cases (fun h => ?_) (fun k hk => ?_) i
    · simp only [Fin.cons_zero] at h
      exact False.elim (hem h)
    · simp only [Fin.cons_succ] at hk
      rw [hu k hk]

def addFirst (G : Edges V) (d : ℕ)
    (X : Σ M : ↥(perfect G), Coloring (G \ M.val) d) : Coloring G (d+1) :=
  ⟨Fin.cons X.1.val X.2.val,add_valid X.1.property X.2⟩

lemma addFirst_inj (G : Edges V) (d : ℕ) : Function.Injective (addFirst G d) := by
  rintro ⟨M,T⟩ ⟨N,S⟩ he
  have he' : (Fin.cons M.val T.val : Fin (d+1) → Edges V) =
      Fin.cons N.val S.val := congrArg Subtype.val he
  have hm : M = N := Subtype.ext (by simpa only [Fin.cons_zero] using congrFun he' 0)
  subst N
  have hT : T = S := by
    apply Subtype.ext
    funext j
    simpa only [Fin.cons_succ] using congrFun he' j.succ
  rw [hT]

lemma sum_children (G : Edges V) (d : ℕ) :
    (∑ M ∈ perfect G, col (G \ M) d) ≤ col G (d + 1) := by
  have hh := Fintype.card_le_of_injective (addFirst G d) (addFirst_inj G d)
  rw [coloring_card,sigma_sum (perfect G) (fun M => Coloring (G \ M) d)] at hh
  simpa only [coloring_card] using hh

end

end SpectralFactors.Bipartite
