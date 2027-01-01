module

public import SpectralFactors.Reopen.Statement

@[expose] public section

/-! Reduction to a common vertex sample, an extension lemma and incidence counting. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open Double Bisect

variable {V : Type} [Fintype V] {D : ℕ}

def missing (H : Edges V) : Finset V := univ.filter fun x => deg H x = 0

def keep (H : Edges V) (Z : Finset V) : Edges V := induced H (univ \ Z)

structure Core (R : Edges V) (P : Fin D → Edges V) (Z : Fin D → Finset V)
    (d s : ℕ) (a ε p : ℝ) : Prop where
  closed : ∀ i, ∀ e ∈ P i, ∀ x ∈ e, x ∈ Z i → e ⊆ Z i
  neighbors : ∀ i x, |((nbr R x ∩ Z i).card : ℝ) - p*s| ≤ ε
  expansion : ∀ i, Expands (copies (induced R (Z i))) (tube (Z i)) (p*a/64)
  edge : ∀ e ∈ R, ((univ.filter fun i => e ⊆ Z i).card : ℝ) ≤ 2*p^2*d

def CoreStep : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {L a ε p b : ℝ} {P : Fin D → Edges V},
    Setup d D s L a ε p b → Simple G → R ⊆ G → Regular R s →
    Expands (copies R) univ a → Nibble.Good G (G \ R) b P →
    ∃ Z, Core R P Z d s a ε p

def ExtendStep : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {L a ε p b : ℝ} {P : Fin D → Edges V} {Z : Fin D → Finset V},
    Setup d D s L a ε p b → Simple G → R ⊆ G →
    Nibble.Good G (G \ R) b P → Core R P Z d s a ε p →
    ∀ i, let T := Z i ∪ missing (P i)
    Close (induced R T) T (p*s) (2*ε) ∧ Expands (copies (induced R T)) (tube T) (p*a/128)

def KeepStep : Prop :=
  ∀ {V : Type} [Fintype V] {H : Edges V} {Z : Finset V},
    Simple H → (∀ x, deg H x ≤ 1) → Even (Fintype.card V) →
    (∀ e ∈ H, ∀ x ∈ e, x ∈ Z → e ⊆ Z) →
    (∀ x, x ∈ Z ∪ missing H ↔ deg (keep H Z) x = 0) ∧ Even (Z ∪ missing H).card

def OverlapStep : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {L a ε p b : ℝ} {P : Fin D → Edges V} {Z : Fin D → Finset V},
    Setup d D s L a ε p b → Simple G → R ⊆ G → Regular R s →
    Nibble.Good G (G \ R) b P → Core R P Z d s a ε p →
    ∀ T : Fin D → Finset V, (∀ i, T i = Z i ∪ missing (P i)) →
    (∀ i, Close (induced R (T i)) (T i) (p*s) (2*ε)) →
    (∀ e ∈ R, ((univ.filter fun i => e ⊆ T i).card : ℝ) ≤ 4*p^2*d) ∧
    ∀ x, ((univ.filter fun i => x ∈ T i).card : ℝ) ≤ 8*p*d

theorem assemble (hc : CoreStep) (he : ExtendStep) (hk : KeepStep) (ho : OverlapStep) :
    Reopening := by
  intro V _ G R d D s L a ε p b P h hs hR hr hx hev hg
  obtain ⟨Z,hZ⟩ := hc h hs hR hr hx hg
  let T (i : Fin D) := Z i ∪ missing (P i)
  have he' := he h hs hR hg hZ
  have hh (i : Fin D) := hk (hs.sub ((hg.1 i).1.trans sdiff_subset)) (hg.1 i).2
    hev (hZ.closed i)
  have hdeg (i) : Close (induced R (T i)) (T i) (p*s) (2*ε) := (he' i).1
  obtain ⟨hb,hv⟩ := ho h hs hR hr hg hZ T (fun _ => rfl) hdeg
  exact ⟨fun i => keep (P i) (Z i),T,fun _ => induced_sub _ _,fun i => (hh i).1,
    fun i => (hh i).2,hdeg,fun i => (he' i).2,hb,hv⟩
end

end SpectralFactors.Reopen
