module

public import DenseHost.Statement
public import OneFactorizations.Steps
public import OneFactorizations.Final

@[expose] public section

/-!
# The two encodings of a perfect matching

`Statement.lean` counts graphs. The library `OneFactorizations` (complete graph) encodes a perfect matching as a fixed
point free involution. Here: `numPM = Z`, `numOrdered = Col`, `meanPM = zbar`, `prodPM = Pz`.
-/

namespace DenseHost

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

/-! ## Graphs and involutions -/

/-- The graph of a matching permutation. -/
def graphOf {V : Type*} (σ : Perm V) (h : IsMatching σ) : SimpleGraph V where
  Adj u v := σ u = v
  symm := ⟨fun u v (e : σ u = v) => show σ v = u by rw [← e, h.2]⟩
  loopless := ⟨fun u (e : σ u = u) => h.1 u e⟩

lemma graphOf_pm {V : Type*} (σ : Perm V) (h : IsMatching σ) : IsPerfectMatchingGraph (graphOf σ h) :=
  fun v => ⟨σ v, rfl, fun _ e => Eq.symm e⟩

/-- The involution of a perfect matching. -/
def permOf {V : Type*} (M : SimpleGraph V) (h : IsPerfectMatchingGraph M) : Perm V :=
  Function.Involutive.toPerm (fun v => (h v).choose) fun v =>
    ((h _).choose_spec.2 v (h v).choose_spec.1.symm).symm

lemma permOf_adj {V : Type*} (M : SimpleGraph V) (h : IsPerfectMatchingGraph M) (u v : V) :
    permOf M h u = v ↔ M.Adj u v := by
  constructor
  · rintro rfl; exact (h u).choose_spec.1
  · intro e; exact ((h u).choose_spec.2 v e).symm

lemma permOf_matching {V : Type*} (M : SimpleGraph V) (h : IsPerfectMatchingGraph M) :
    IsMatching (permOf M h) :=
  ⟨fun v e => M.loopless.irrefl v ((permOf_adj M h v v).1 e),
    fun v => (permOf_adj M h _ v).2 ((permOf_adj M h v _).1 rfl).symm⟩

variable {N : ℕ}

lemma graphOf_le {σ : Perm (Fin N)} (h : IsMatching σ) (G : SimpleGraph (Fin N)) :
    graphOf σ h ≤ G ↔ ∀ v, G.Adj v (σ v) := by
  constructor
  · intro hl v; exact hl (show (graphOf σ h).Adj v (σ v) from rfl)
  · rintro hv u _ rfl; exact hv u

lemma permOf_graphOf {σ : Perm (Fin N)} (h : IsMatching σ) : permOf _ (graphOf_pm σ h) = σ :=
  Equiv.ext fun _ => (permOf_adj _ _ _ _).2 rfl

lemma graphOf_permOf {M : SimpleGraph (Fin N)} (h : IsPerfectMatchingGraph M) :
    graphOf _ (permOf_matching M h) = M := by
  ext u v; exact permOf_adj M h u v

/-- The number of perfect matchings is the `Z` of the library. -/
theorem numPM_eq (G : SimpleGraph (Fin N)) : numPM G = Z G := by
  have e : numPM G = Nat.card {σ : Perm (Fin N) // σ ∈ matchings N ∧ ∀ v, G.Adj v (σ v)} := by
    unfold numPM
    refine Nat.card_congr
      { toFun := fun M => ⟨permOf M.1 M.2.1, mem_filter.2 ⟨mem_univ _, permOf_matching _ _⟩, ?_⟩
        invFun := fun σ => ⟨graphOf σ.1 (mem_filter.1 σ.2.1).2, graphOf_pm _ (mem_filter.1 σ.2.1).2,
          (graphOf_le (mem_filter.1 σ.2.1).2 G).2 σ.2.2⟩
        left_inv := fun M => Subtype.ext (graphOf_permOf M.2.1)
        right_inv := fun σ => Subtype.ext (permOf_graphOf (mem_filter.1 σ.2.1).2) }
    intro v
    exact M.2.2 ((permOf_adj M.1 M.2.1 v _).1 rfl)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold Z
  congr 1
  ext σ
  simp

/-- The number of ordered factorizations is the `Col` of the library. -/
theorem numOrdered_eq (G : SimpleGraph (Fin N)) (g : ℕ) : numOrdered G g = Col g G := by
  have e : numOrdered G g = Nat.card {F : Fin g → Perm (Fin N) //
      IsPartial F ∧ ∀ u v, G.Adj u v ↔ ∃ i, F i u = v} := by
    unfold numOrdered
    refine Nat.card_congr
      { toFun := fun F => ⟨fun i => permOf (F.1 i) (F.2.1 i).1, ⟨fun i => permOf_matching _ _, ?_⟩, ?_⟩
        invFun := fun F => ⟨fun i => graphOf (F.1 i) (F.2.1.1 i), fun i => ⟨graphOf_pm _ (F.2.1.1 i), ?_⟩, ?_⟩
        left_inv := fun F => Subtype.ext (funext fun i => graphOf_permOf (F.2.1 i).1)
        right_inv := fun F => Subtype.ext (funext fun i => permOf_graphOf (F.2.1.1 i)) }
    · intro i j hij v h
      have h1 : (F.1 i).Adj v (permOf (F.1 i) (F.2.1 i).1 v) := (permOf_adj _ _ _ _).1 rfl
      have h2 : (F.1 j).Adj v (permOf (F.1 i) (F.2.1 i).1 v) := (permOf_adj _ (F.2.1 j).1 _ _).1 h.symm
      exact hij ((F.2.2 v _ ((F.2.1 i).2 h1)).unique h1 h2)
    · intro u v
      simp only [permOf_adj]
      exact ⟨fun h => (F.2.2 u v h).exists, fun ⟨i, hi⟩ => (F.2.1 i).2 hi⟩
    · exact (graphOf_le (F.2.1.1 i) G).2 fun v => (F.2.2 v _).2 ⟨i, rfl⟩
    · intro u v h
      obtain ⟨i, hi⟩ := (F.2.2 u v).1 h
      refine ⟨i, hi, fun j hj => ?_⟩
      by_contra hij
      exact F.2.1.2 hij u (Eq.trans hj hi.symm)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-! ## The averages -/

theorem regularGraphs_eq (N j : ℕ) : regularGraphs N j = regs N j := by
  ext H; unfold regularGraphs IsRegular regs; simp only [mem_filter]

theorem meanPM_eq (N j : ℕ) : meanPM N j = zbar N j := by
  unfold meanPM zbar Emu
  simp only [numPM_eq, regularGraphs_eq]

theorem prodPM_eq (N j : ℕ) : prodPM N j = Pz N j := by
  unfold prodPM Pz
  simp only [meanPM_eq]

theorem isRegular_iff {G : SimpleGraph (Fin N)} {g : ℕ} : IsRegular G g ↔ G ∈ regs N g := by
  simp [IsRegular, regs]

end

end DenseHost
