module

public import BoundedDegree.Local.Motifs.Reduction

@[expose] public section

/-!
# The pattern family used by both `PatternStep` and the coefficients of § 8

`fam L` lists all labelled connected admissible patterns without adjacency loop with at most `L` links
(`Pattern`, `T`, `t` and `devF` are those of `Motifs/Reduction.lean`). One labelled copy per labelling is
taken, not one per isomorphism class: `Dev` is larger than in the article by a bounded factor.
-/

namespace BoundedDegree.Local

open Finset
open scoped Classical

noncomputable section

/-- Labelled data of a pattern with at most `L` adjacency and `L` constant links on at most `L+1` vertices. -/
abbrev PatData (L : ℕ) : Type :=
  Σ q : Fin (L + 2) × Fin (L + 1) × Fin (L + 1),
    (Fin q.2.1 → Fin q.1 × Fin q.1) × (Fin q.2.2 → Fin q.1 × Fin q.1)

def PatData.toPattern {L : ℕ} (D : PatData L) : Pattern :=
  ⟨D.1.1, List.ofFn D.2.1, List.ofFn D.2.2⟩

/-- The indices of the family. -/
abbrev FamIdx (L : ℕ) : Type :=
  {D : PatData L // D.toPattern.m + D.toPattern.l ≤ L ∧ D.toPattern.Connected ∧ ¬D.toPattern.hasLoop
    ∧ D.toPattern.Admissible}

/-- The family `J`. -/
def fam (L : ℕ) : FamIdx L → Pattern := fun i => i.1.toPattern

/-- `Dev = ∑_{F ∈ J} |T_F - t_F|` (the argument `a` of `devF` plays no role). -/
def devL (L N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ := devF (fam L) N j 0 G

lemma devF_fam (L N j a : ℕ) (G : SimpleGraph (Fin N)) : devF (fam L) N j a G = devL L N j G := rfl

lemma devL_nonneg (L N j : ℕ) (G : SimpleGraph (Fin N)) : 0 ≤ devL L N j G :=
  sum_nonneg fun _ _ => abs_nonneg _

end

end BoundedDegree.Local
