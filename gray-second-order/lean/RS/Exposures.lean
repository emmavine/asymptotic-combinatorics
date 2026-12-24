module

public import RS.Prob
public import RS.Basic

/-!
# Embeddings of subcubes
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace WP4

section Cube

variable {n : ℕ}

noncomputable def emb (D : Finset (Fin n)) (y : V n) (w : V D.card) : V n :=
  fun i => if h : i ∈ D then w (D.equivFin ⟨i, h⟩) else y i

noncomputable def res (D : Finset (Fin n)) (v : V n) : V D.card := fun k => v (D.equivFin.symm k)

lemma emb_symm (D : Finset (Fin n)) (y : V n) (w : V D.card) (k : Fin D.card) :
    emb D y w (D.equivFin.symm k) = w k := by
  simp [emb]

lemma res_emb (D : Finset (Fin n)) (y : V n) (w : V D.card) : res D (emb D y w) = w := by
  funext k
  exact emb_symm D y w k

lemma emb_res {D : Finset (Fin n)} {y v : V n} (hv : proj D v = y) : emb D y (res D v) = v := by
  funext i
  by_cases h : i ∈ D
  · simp [emb, res, h]
  · rw [← hv]; simp [emb, proj, h]

lemma proj_emb {D : Finset (Fin n)} {y : V n} (hy : IsIndex D y) (w : V D.card) :
    proj D (emb D y w) = y := by
  funext i
  by_cases h : i ∈ D
  · simp [proj, h, hy i h]
  · simp [proj, emb, h]

lemma card_filter_equivFin (D : Finset (Fin n)) (q : Fin n → Prop) [DecidablePred q] :
    (univ.filter (fun k : Fin D.card => q (D.equivFin.symm k))).card = (D.filter q).card := by
  apply card_bij (fun k _ => (D.equivFin.symm k : Fin n))
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    exact mem_filter.2 ⟨(D.equivFin.symm k).2, hk⟩
  · intro k1 _ k2 _ h
    exact D.equivFin.symm.injective (Subtype.ext h)
  · intro i hi
    obtain ⟨hiD, hq⟩ := mem_filter.1 hi
    refine ⟨D.equivFin ⟨i, hiD⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]; exact hq
    · simp

lemma hammingDist_emb (D : Finset (Fin n)) (y : V n) (w w' : V D.card) :
    hammingDist (emb D y w) (emb D y w') = hammingDist w w' := by
  unfold hammingDist
  have h1 : univ.filter (fun i => emb D y w i ≠ emb D y w' i) =
      D.filter (fun i => emb D y w i ≠ emb D y w' i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hi
      exact h (by simp [emb, hi])
    · exact fun h => h.2
  rw [h1, ← card_filter_equivFin D (fun i => emb D y w i ≠ emb D y w' i)]
  congr 1
  ext k
  simp [emb_symm]

lemma adj_emb (D : Finset (Fin n)) (y : V n) (w w' : V D.card) :
    (Q n).Adj (emb D y w) (emb D y w') ↔ (Q D.card).Adj w w' := by
  show hammingDist _ _ = 1 ↔ hammingDist _ _ = 1
  rw [hammingDist_emb]

end Cube

end WP4

open WP4

end RuskeySavage
