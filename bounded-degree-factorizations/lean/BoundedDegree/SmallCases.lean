module

public import BoundedDegree.Basic

@[expose] public section

/-!
# Tests of the definitions: small values, computed by the kernel
-/

namespace BoundedDegree

open Finset

/-! ## Small values, by computation in the kernel -/

/-- The factorizations as colourings of the pairs. -/
lemma numFact_eq_card (N r : ℕ) (d : Fin r → ℕ) (m : ℕ) (e : Fin m → Fin N × Fin N)
    (idx : Fin N → Fin N → Fin m) (hsym : ∀ u v, u ≠ v → idx u v = idx v u)
    (he : ∀ k, (e k).1 ≠ (e k).2 ∧ idx (e k).1 (e k).2 = k)
    (hidx : ∀ u v, u ≠ v → e (idx u v) = (u, v) ∨ e (idx u v) = (v, u)) :
    numFact N d = Fintype.card {c : Fin m → Fin r //
      ∀ i v, (univ.filter fun u => u ≠ v ∧ c (idx v u) = i).card = d i} := by
  unfold numFact
  rw [← Nat.card_eq_fintype_card]
  have hdeg : ∀ (F : Fin r → SimpleGraph (Fin N)) (c : Fin m → Fin r),
      (∀ i u v, (F i).Adj u v ↔ u ≠ v ∧ c (idx u v) = i) →
      ((∀ i, IsRegular (F i) (d i)) ↔ ∀ i v, (univ.filter fun u => u ≠ v ∧ c (idx v u) = i).card = d i) := by
    intro F c hF
    refine forall_congr' fun i => forall_congr' fun v => ?_
    have : (F i).neighborSet v = ↑(univ.filter fun u => u ≠ v ∧ c (idx v u) = i) := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact and_congr_left' ne_comm
    rw [this, Set.ncard_coe_finset]
  let G : (Fin m → Fin r) → Fin r → SimpleGraph (Fin N) := fun c i =>
    { Adj := fun u v => u ≠ v ∧ c (idx u v) = i
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [← hsym u v h.1]; exact h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : {c : Fin m → Fin r // ∀ i v, (univ.filter fun u => u ≠ v ∧ c (idx v u) = i).card = d i} =>
      (⟨G c.1, (hdeg (G c.1) c.1 fun _ _ _ => Iff.rfl).2 c.2, fun u v huv =>
        ⟨c.1 (idx u v), ⟨huv, rfl⟩, fun i hi => hi.2.symm⟩⟩ : {F // IsFactorization N d F}))
    ⟨?_, ?_⟩)).symm
  · intro c c' h
    have hG : G c.1 = G c'.1 := congrArg Subtype.val h
    refine Subtype.ext (funext fun k => ?_)
    have hk : (G c.1 (c.1 k)).Adj (e k).1 (e k).2 := ⟨(he k).1, by rw [(he k).2]⟩
    rw [hG] at hk
    have := hk.2
    rw [(he k).2] at this
    exact this.symm
  · rintro ⟨F, hreg, hpart⟩
    have hc : ∀ k, ∃! i, (F i).Adj (e k).1 (e k).2 := fun k => hpart _ _ (he k).1
    choose c hc hcu using hc
    have hF : ∀ i u v, (F i).Adj u v ↔ u ≠ v ∧ c (idx u v) = i := by
      intro i u v
      constructor
      · intro h
        refine ⟨h.ne, ?_⟩
        refine (hcu (idx u v) i ?_).symm
        rcases hidx u v h.ne with h' | h' <;> rw [h']
        · exact h
        · exact h.symm
      · rintro ⟨huv, rfl⟩
        have := hc (idx u v)
        rcases hidx u v huv with h' | h' <;> rw [h'] at this
        · exact this
        · exact this.symm
    refine ⟨⟨c, (hdeg F c hF).1 hreg⟩, Subtype.ext ?_⟩
    funext i
    ext u v
    exact (hF i u v).symm

def pairs4 : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def idx4 (u v : Fin 4) : Fin 6 := (![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] : Fin 4 → Fin 4 → Fin 6) u v
def pairs5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
def idx5 (u v : Fin 5) : Fin 10 :=
  (![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]] :
    Fin 5 → Fin 5 → Fin 10) u v

lemma numFact_K4 (r : ℕ) (d : Fin r → ℕ) :
    numFact 4 d = Fintype.card {c : Fin 6 → Fin r //
      ∀ i v, (univ.filter fun u => u ≠ v ∧ c (idx4 v u) = i).card = d i} :=
  numFact_eq_card 4 r d 6 pairs4 idx4 (by decide) (by decide) (by decide)

lemma numFact_K5 (r : ℕ) (d : Fin r → ℕ) :
    numFact 5 d = Fintype.card {c : Fin 10 → Fin r //
      ∀ i v, (univ.filter fun u => u ≠ v ∧ c (idx5 v u) = i).card = d i} :=
  numFact_eq_card 5 r d 10 pairs5 idx5 (by decide) (by decide) (by decide)

/-- `K_4` has `6` numbered one-factorizations. -/
theorem numFact_111 : numFact 4 ![1, 1, 1] = 6 := by rw [numFact_K4]; decide +kernel
theorem numFact_12 : numFact 4 ![1, 2] = 3 := by rw [numFact_K4]; decide +kernel
/-- `K_5` splits into two numbered Hamiltonian cycles in `12` ways (the row `(2,2)` of the article). -/
theorem numFact_22 : numFact 5 ![2, 2] = 12 := by rw [numFact_K5]; decide +kernel
theorem numFact_4 : numFact 5 ![4] = 1 := by rw [numFact_K5]; decide +kernel

end BoundedDegree
