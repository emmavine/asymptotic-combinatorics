module

public import HamiltonDecompositions.HamSwitch
public import TwoFactorizations.SmallDegrees

/-!
# The number of Hamilton cycles

`2 #(hams N) = (N-1)!`: the numberings of the vertices are in bijection with the triples of a Hamilton cycle, a vertex
`q` and one of its neighbours `p`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Equiv
open OneFactorizations (regs)
open TwoFactorizations (mem_regs)
open scoped Classical

noncomputable section

variable {N : ℕ} {F : SimpleGraph (Fin N)} {p q : Fin N} {f g : Fin N → ℕ}

/-- The numbering is determined by the cycle and by the edge `p q`. -/
theorem Idx.unique (hN : 3 ≤ N) (I : Idx F p q f) (J : Idx F p q g) : f = g := by
  have key : ∀ i, ∀ z, f z = i → g z = i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro z hz
      rcases i with _ | i
      · rw [I.inj z q (by rw [hz, I.fq])]; exact J.fq
      · obtain ⟨w, hw⟩ := I.surj (i := i) (by have := I.lt z; omega)
        have gw := ih i (by omega) w hw
        have hadj : F.Adj w z := (I.adj w z).2 (Or.inl (by omega))
        have hgz := J.lt z
        rcases (J.adj w z).1 hadj with e | e | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · omega
        · -- `z` would have the number `i - 1` for `g`, hence for `f`
          obtain ⟨w', hw'⟩ := I.surj (i := i - 1) (by have := I.lt z; omega)
          have := ih (i - 1) (by omega) w' hw'
          have : w' = z := J.inj _ _ (by omega)
          subst this
          omega
        · have h1 : z = p := J.inj _ _ (by have := J.fp; omega)
          subst h1
          have := I.fp
          omega
        · have := I.lt z; omega
  funext z
  exact (key (f z) z rfl).symm

/-- The cycle defined by a numbering. -/
def cycG (e : Perm (Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun z w => (e w).val = (e z).val + 1 ∨ ((e z).val + 1 = N ∧ (e w).val = 0)

theorem cycG_adj (hN : 3 ≤ N) (e : Perm (Fin N)) (z w : Fin N) : (cycG e).Adj z w ↔
    (e w).val = (e z).val + 1 ∨ (e z).val = (e w).val + 1 ∨ ((e z).val = 0 ∧ (e w).val + 1 = N) ∨
      ((e z).val + 1 = N ∧ (e w).val = 0) := by
  unfold cycG
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩ <;> tauto
  · intro h
    refine ⟨?_, by tauto⟩
    rintro rfl
    omega

theorem cycG_mem (hN : 3 ≤ N) (e : Perm (Fin N)) : cycG e ∈ hams N := by
  have adj := cycG_adj hN e
  refine mem_hams.2 ⟨mem_regs.2 fun z => ?_, ?_⟩
  · set i := (e z).val with hi
    have hiN : i < N := (e z).isLt
    let s : Fin N := ⟨if i + 1 = N then 0 else i + 1, by split <;> omega⟩
    let t : Fin N := ⟨if i = 0 then N - 1 else i - 1, by split <;> omega⟩
    have hs : s.val = if i + 1 = N then 0 else i + 1 := rfl
    have ht : t.val = if i = 0 then N - 1 else i - 1 := rfl
    have hset : univ.filter ((cycG e).Adj z) = {e.symm s, e.symm t} := by
      ext w
      rw [mem_filter, mem_insert, mem_singleton, eq_symm_apply, eq_symm_apply, adj, ← hi, Fin.ext_iff, Fin.ext_iff,
        hs, ht]
      have := (e w).isLt
      simp only [mem_univ, true_and]
      split <;> split <;> omega
    rw [hset, card_pair]
    intro h
    have := congrArg Fin.val (e.symm.injective h)
    rw [hs, ht] at this
    split at this <;> split at this <;> omega
  · have h0 : ∀ i (hi : i < N), (cycG e).Reachable (e.symm ⟨0, by omega⟩) (e.symm ⟨i, hi⟩) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ((adj _ _).2 (Or.inl ?_)))
        simp
    have hall : ∀ z, (cycG e).Reachable (e.symm ⟨0, by omega⟩) z := by
      intro z
      have := h0 (e z).val (e z).isLt
      simpa using this
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun a b => (hall a).symm.trans (hall b)⟩

theorem cycG_idx (hN : 3 ≤ N) (e : Perm (Fin N)) :
    Idx (cycG e) (e.symm ⟨N - 1, by omega⟩) (e.symm ⟨0, by omega⟩) fun z => (e z).val where
  lt z := (e z).isLt
  inj z w h := e.injective (Fin.ext h)
  fq := by simp
  fp := by simp; omega
  adj := cycG_adj hN e

/-- **`2 #(hams N) = (N-1)!`.** -/
theorem hamCount : HamCount := by
  intro N hN
  -- the triples
  set A : Finset (Σ _ : SimpleGraph (Fin N), Fin N × Fin N) :=
    (hams N).sigma fun F => univ.filter fun d => F.Adj d.1 d.2 with hA
  have h1 : A.card = (hams N).card * (2 * N) := by
    rw [hA, card_sigma, sum_const_nat fun F hF => ?_]
    have := TwoFactorizations.SmallDeg.card_darts (hams_sub hF) univ
    simpa using this
  have h2 : A.card = (univ : Finset (Perm (Fin N))).card := by
    symm
    refine card_bij (fun e _ => ⟨cycG e, (e.symm ⟨N - 1, by omega⟩, e.symm ⟨0, by omega⟩)⟩) (fun e _ => ?_)
      (fun e _ e' _ h => ?_) (fun ⟨F, p, q⟩ h => ?_)
    · rw [hA, mem_sigma]
      refine ⟨cycG_mem hN e, mem_filter.2 ⟨mem_univ _, (cycG_adj hN e _ _).2 ?_⟩⟩
      simp; omega
    · rw [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨g1, g2, g3⟩ := h
      have I := cycG_idx hN e
      have J := cycG_idx hN e'
      rw [← g1, ← g2, ← g3] at J
      have := I.unique hN J
      ext z
      exact congrFun this z
    · rw [hA, mem_sigma] at h
      obtain ⟨hF, hadj⟩ := h
      obtain ⟨f, I⟩ := exists_idx hF (mem_filter.1 hadj).2
      let g : Fin N → Fin N := fun z => ⟨f z, I.lt z⟩
      have hg : Function.Injective g := fun z w h => I.inj z w (congrArg Fin.val h)
      let e : Perm (Fin N) := Equiv.ofBijective g ⟨hg, Finite.injective_iff_surjective.1 hg⟩
      have he : ∀ z, (e z).val = f z := fun z => rfl
      refine ⟨e, mem_univ _, ?_⟩
      have c1 : cycG e = F := by
        ext z w
        rw [cycG_adj hN, I.adj, he, he]
      have c2 : e.symm ⟨N - 1, by omega⟩ = p := by
        rw [symm_apply_eq]; apply Fin.ext; rw [he]; have h5 : f p + 1 = N := I.fp; change N - 1 = f p; omega
      have c3 : e.symm ⟨0, by omega⟩ = q := by
        rw [symm_apply_eq]; apply Fin.ext; rw [he]; exact I.fq.symm
      rw [c1, c2, c3]
  rw [h2, card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Nat.factorial_succ] at h1
  rw [Nat.add_sub_cancel]
  have : (m + 1) * m.factorial = (m + 1) * (2 * (hams (m + 1)).card) := by rw [h1]; ring
  exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm

end

end HamiltonDecompositions
