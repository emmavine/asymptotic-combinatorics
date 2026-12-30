module

public import Decomp.Reserve.Orient

@[expose] public section

/-!
# From the reserve to the criterion

`hostCriterion_of_reserve : ReserveTheorem → HostCriterion`.
-/

namespace Decomp.Final

open Finset Realization Decomp.Sector Decomp.Extract Decomp.Reserve

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The degree of the rest. -/
lemma without_regular {G : SimpleGraph V} {d r d₀ : ℕ} {R : V → V → Prop} (hG : IsRegular G d) (hR : Balanced G r R) (hd : d = 2 * r + d₀) :
    IsRegular (without G R) d₀ := by
  intro v
  have h1 : G.neighborSet v = (without G R).neighborSet v ∪ ({y | R v y} ∪ {y | R y v}) := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_setOf_eq, without]
    have := hR.sub v y
    have := fun h => (hR.sub y v h).symm
    tauto
  have h2 := hG v
  rw [h1, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), hR.out, hR.inn] at h2
  · omega
  · exact Set.disjoint_left.2 fun y h h' => hR.anti _ _ h h'
  · exact Set.disjoint_left.2 fun y h h' => h'.elim h.2.1 h.2.2

theorem hostCriterion_of_reserve (H : ReserveTheorem) : HostCriterion := by
  intro a B A ρ ha ha1 hB hA hρ nn
  obtain ⟨a', B', D', F', ha', hB', hD', hF', H⟩ := H a B A ρ ha ha1 hB hA hρ
  obtain ⟨δ, δ0, hp⟩ := hostPeeling a' B' D' F' ha' hB' hD' hF'
  obtain ⟨nn', H⟩ := H δ δ0 nn
  obtain ⟨n₁, hp⟩ := hp nn'
  obtain ⟨N₀, H⟩ := H n₁
  refine ⟨max N₀ 3, fun V _ _ G d I J hN hG hν => ?_⟩
  have h3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; exact (le_max_right _ _).trans hN
  have ne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨q, r, d₀, R, hn, hd, hq2, hq, hlow, hR, hS, habs⟩ := H V G d I J ((le_max_left _ _).trans hN) hG hν
  have hreg := without_regular hG.regular hR hd
  have hshape : Shape (without G R) I J := Shape.mono (G := G) hG.shape fun x y h => h.1
  set k := (d₀ - 2 * q - d₀ % 2) / 2 with hk
  have ek : d₀ = 2 * q + 2 * k + d₀ % 2 := by omega
  obtain ⟨σ, P, S, s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := hp d hn V (without G R) I J d₀ q k hshape hreg hS ek hq hlow
  obtain ⟨Q, hQ⟩ := exists_balanced s4
  have hQ' : Balanced (without G R) q Q := ⟨fun x y h => (s5 x y).2 (.inr (.inr (hQ.sub x y h))), hQ.anti, hQ.out, hQ.inn⟩
  obtain ⟨τ, t1, t2, t3⟩ := habs Q hQ'
  have card : k + (q + r) = d / 2 := by omega
  let e : Fin (d / 2) ≃ Fin k ⊕ Fin (q + r) := (finCongr card.symm).trans finSumFinEquiv.symm
  let ω : Fin k ⊕ Fin (q + r) → Equiv.Perm V := Sum.elim σ τ
  -- the edges of the circuits of the reserve
  have tE : ∀ c x y, (τ c x = y ∨ τ c y = x) → S.Adj x y ∨ (G.Adj x y ∧ (R x y ∨ R y x)) := by
    have key : ∀ c x y, τ c x = y → S.Adj x y ∨ (G.Adj x y ∧ (R x y ∨ R y x)) := fun c x y h => by
      rcases (t3 x y).1 ⟨c, h⟩ with h | h
      · exact .inl (hQ.sub _ _ h)
      · exact .inr ⟨hR.sub _ _ h, .inl h⟩
    rintro c x y (h | h)
    · exact key c x y h
    · rcases key c y x h with h | ⟨h, h'⟩
      · exact .inl h.symm
      · exact .inr ⟨h.symm, h'.symm⟩
  have noR : ∀ x y, (without G R).Adj x y → ¬ (R x y ∨ R y x) := fun x y h h' => h'.elim h.2.1 h.2.2
  have sG : ∀ i x y, (σ i x = y ∨ σ i y = x) → (without G R).Adj x y := fun i x y h => (s5 x y).2 (.inl ⟨i, h⟩)
  have arc : ∀ x y, (Q x y ∨ R x y) → ¬ (Q y x ∨ R y x) := by
    rintro x y (h | h) (h' | h')
    · exact hQ.anti _ _ h h'
    · exact (hQ'.sub _ _ h).2.2 h'
    · exact (hQ'.sub _ _ h').2.2 h
    · exact hR.anti _ _ h h'
  refine hasExactDecomposition_of_circuits hG.regular h3 (fun i => ω (e i)) (fun i => ?_) P (fun h => s2 ?_) (fun h => s3 ?_) (fun x y => ?_) (fun i j x y h h' => ?_) fun i x y h => ?_
  · rcases e i with i | i
    exacts [s1 i, t1 i]
  · rw [Nat.odd_iff] at h ⊢; omega
  · rw [Nat.even_iff] at h ⊢; omega
  · constructor
    · intro h
      by_cases c : R x y ∨ R y x
      · rcases c with c | c
        · obtain ⟨i, hi⟩ := (t3 x y).2 (.inr c)
          exact .inl ⟨e.symm (.inr i), by simp only [Equiv.apply_symm_apply]; exact .inl hi⟩
        · obtain ⟨i, hi⟩ := (t3 y x).2 (.inr c)
          exact .inl ⟨e.symm (.inr i), by simp only [Equiv.apply_symm_apply]; exact .inr hi⟩
      · rcases (s5 x y).1 ⟨h, fun h' => c (.inl h'), fun h' => c (.inr h')⟩ with ⟨i, hi⟩ | h' | h'
        · exact .inl ⟨e.symm (.inl i), by simp only [Equiv.apply_symm_apply]; exact hi⟩
        · exact .inr h'
        · -- an edge of the rest is an arc of `Q` in one direction
          have hu : S.neighborSet x = {y | Q x y} ∪ {y | Q y x} := by
            refine (Set.eq_of_subset_of_ncard_le (s := {y | Q x y} ∪ {y | Q y x}) (fun z hz => ?_) ?_ (Set.toFinite _)).symm
            · exact hz.elim (fun h => hQ.sub _ _ h) fun h => (hQ.sub _ _ h).symm
            · rw [Set.ncard_union_eq (Set.disjoint_left.2 fun z h h' => hQ.anti _ _ h h') (Set.toFinite _) (Set.toFinite _), hQ.out, hQ.inn, s4 x]; omega
          have : y ∈ S.neighborSet x := h'
          rw [hu] at this
          rcases this with h2 | h2
          · obtain ⟨i, hi⟩ := (t3 x y).2 (.inl h2)
            exact .inl ⟨e.symm (.inr i), by simp only [Equiv.apply_symm_apply]; exact .inl hi⟩
          · obtain ⟨i, hi⟩ := (t3 y x).2 (.inl h2)
            exact .inl ⟨e.symm (.inr i), by simp only [Equiv.apply_symm_apply]; exact .inr hi⟩
    · rintro (⟨i, h⟩ | h)
      · generalize e i = i' at h
        rcases i' with i | i
        · exact (sG i x y h).1
        · rcases tE i x y h with h | h
          · exact ((s5 x y).2 (.inr (.inr h))).1
          · exact h.1
      · exact ((s5 x y).2 (.inr (.inl h))).1
  · apply e.injective
    generalize e i = i' at h
    generalize e j = j' at h'
    rcases i' with i | i <;> rcases j' with j | j
    · exact congrArg _ (s6 i j x y h h')
    · exfalso
      rcases tE j x y h' with h1 | h1
      · exact (s7 i x y h).2 h1
      · exact noR _ _ (sG i x y h) h1.2
    · exfalso
      rcases tE i x y h with h1 | h1
      · exact (s7 j x y h').2 h1
      · exact noR _ _ (sG j x y h') h1.2
    · have a1 : ∀ c x y, τ c x = y → Q x y ∨ R x y := fun c x y h => (t3 x y).1 ⟨c, h⟩
      refine congrArg _ ?_
      rcases h with h | h <;> rcases h' with h' | h'
      · exact t2 x (h.trans h'.symm)
      · exact absurd (a1 _ _ _ h') (arc _ _ (a1 _ _ _ h))
      · exact absurd (a1 _ _ _ h') (arc _ _ (a1 _ _ _ h))
      · exact t2 y (h.trans h'.symm)
  · generalize e i = i' at h
    rcases i' with i | i
    · exact (s7 i x y h).1
    · intro hP
      rcases tE i x y h with h1 | h1
      · exact s8 x y hP h1
      · exact noR _ _ ((s5 x y).2 (.inr (.inl hP))) h1.2

end Decomp.Final
