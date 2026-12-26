module

public import Groups.Defs

/-!
# Two greedy choices

* `assign`: values in `Fin N` for the elements of a finite set, avoiding forbidden values and conflicts, each value being used
  at most `cap` times in each class;
* `exists_pairs`: disjoint pairs of elements whose labels have prescribed differences.
-/

@[expose] public section

namespace Groups.Labels

open Finset

theorem assign {O S : Type} [Fintype O] [DecidableEq O] [DecidableEq S] {N : ℕ} (d : O → S) (bad : O → Finset (Fin N))
    (adj : O → O → Prop) [DecidableRel adj] (symm : ∀ o o', adj o o' → adj o' o) (irr : ∀ o, ¬adj o o) {a b cap tot : ℕ}
    (hb : ∀ o, (bad o).card ≤ b) (ha : ∀ o, (univ.filter fun o' => adj o o').card ≤ a)
    (ht : ∀ s, (univ.filter fun o => d o = s).card ≤ tot) (h : tot + cap * (a + b) < cap * N) :
    ∃ g : O → Fin N, (∀ o, g o ∉ bad o) ∧ (∀ o o', adj o o' → g o ≠ g o') ∧
      ∀ s m, (univ.filter fun o => d o = s ∧ g o = m).card ≤ cap := by
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h'
    · simp at h
    · exact h'
  have cap0 : 0 < cap := by
    rcases Nat.eq_zero_or_pos cap with rfl | h'
    · simp at h
    · exact h'
  suffices H : ∀ Q : Finset O, ∃ g : O → Fin N, (∀ o ∈ Q, g o ∉ bad o) ∧ (∀ o ∈ Q, ∀ o' ∈ Q, adj o o' → g o ≠ g o') ∧
      ∀ s m, (Q.filter fun o => d o = s ∧ g o = m).card ≤ cap by
    obtain ⟨g, h1, h2, h3⟩ := H univ
    exact ⟨g, fun o => h1 o (mem_univ _), fun o o' => h2 o (mem_univ _) o' (mem_univ _), h3⟩
  intro Q
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, N0⟩, by simp, by simp, by simp⟩
  | insert o Q hoQ ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih
    set full : Finset (Fin N) := univ.filter fun m => cap ≤ (Q.filter fun o' => d o' = d o ∧ g o' = m).card with hfull
    have cf : cap * full.card ≤ tot := by
      refine le_trans ?_ (ht (d o))
      have e : ∑ m ∈ full, (Q.filter fun o' => d o' = d o ∧ g o' = m).card ≤ (univ.filter fun o' => d o' = d o).card := by
        rw [← card_biUnion]
        · refine card_le_card fun x hx => ?_
          obtain ⟨m, -, hx⟩ := mem_biUnion.1 hx
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
        · intro m _ m' _ ne
          exact disjoint_left.2 fun x hx hx' => ne ((mem_filter.1 hx).2.2.symm.trans (mem_filter.1 hx').2.2)
      refine le_trans ?_ e
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun m hm => (mem_filter.1 hm).2
    obtain ⟨m, hm⟩ : ∃ m, m ∉ bad o ∪ ((univ.filter fun o' => adj o o').image g ∪ full) := by
      by_contra q
      push Not at q
      have c := card_le_card (fun m _ => q m : (univ : Finset (Fin N)) ⊆ _)
      rw [card_univ, Fintype.card_fin] at c
      have c' := c.trans ((card_union_le _ _).trans (Nat.add_le_add (hb o) ((card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans (ha o)) le_rfl))))
      have := Nat.mul_le_mul_left cap c'
      rw [Nat.mul_add, Nat.mul_add] at this
      rw [Nat.mul_add] at h
      omega
    rw [mem_union, mem_union, not_or, not_or] at hm
    obtain ⟨m1, m2, m3⟩ := hm
    have ne : ∀ o' ∈ Q, o' ≠ o := fun o' ho' e => hoQ (e ▸ ho')
    have m2' : ∀ o', adj o o' → g o' ≠ m := fun o' h e => m2 (mem_image.2 ⟨o', mem_filter.2 ⟨mem_univ _, h⟩, e⟩)
    refine ⟨Function.update g o m, fun o' ho' => ?_, fun x hx y hy xy => ?_, fun s m' => ?_⟩
    · rcases mem_insert.1 ho' with rfl | ho'
      · rw [Function.update_self]; exact m1
      · rw [Function.update_of_ne (ne o' ho')]; exact h1 o' ho'
    · rcases mem_insert.1 hx with ex | qx <;> rcases mem_insert.1 hy with ey | qy
      · rw [ex, ey] at xy; exact absurd xy (irr _)
      · rw [ex] at xy; rw [ex, Function.update_self, Function.update_of_ne (ne y qy)]; exact (m2' y xy).symm
      · rw [ey] at xy; rw [ey, Function.update_self, Function.update_of_ne (ne x qx)]; exact m2' x (symm _ _ xy)
      · rw [Function.update_of_ne (ne x qx), Function.update_of_ne (ne y qy)]; exact h2 x qx y qy xy
    · have old : (Q.filter fun o' => d o' = s ∧ Function.update g o m o' = m') = Q.filter fun o' => d o' = s ∧ g o' = m' :=
        filter_congr fun o' ho' => by rw [Function.update_of_ne (ne o' ho')]
      rw [filter_insert, old, Function.update_self]
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ := c
        refine (card_insert_le _ _).trans ?_
        by_contra q
        exact m3 (mem_filter.2 ⟨mem_univ _, by omega⟩)
      · exact h3 s m'

/-- There is an injective map which adds `v` to all the labels. -/
theorem exists_shift (M : Model) (v : M.H) : ∃ τ : M.α → M.α, Function.Injective τ ∧ ∀ x, M.π (τ x) = M.π x + v := by
  have hH : 0 < Fintype.card M.H := Fintype.card_pos
  have c : ∀ h h' : M.H, Fintype.card {x // M.π x = h} = Fintype.card {x // M.π x = h'} := by
    intro h h'
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_right hH ((M.fib h).trans (M.fib h').symm)
  have e : ∀ h : M.H, {x // M.π x = h} ≃ {x // M.π x = h + v} := fun h => Fintype.equivOfCardEq (c _ _)
  refine ⟨fun x => (e (M.π x) ⟨x, rfl⟩).1, fun x y hxy => ?_, fun x => (e (M.π x) ⟨x, rfl⟩).2⟩
  have key : ∀ (h h' : M.H) (x : {x // M.π x = h}) (y : {x // M.π x = h'}), (e h x).1 = (e h' y).1 → x.1 = y.1 := by
    intro h h' x y hxy
    have : h = h' := by
      have a := (e h x).2
      have b := (e h' y).2
      rw [hxy, b] at a
      exact (add_right_cancel a).symm
    subst this
    rw [(e h).injective (Subtype.ext hxy)]
  exact key _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ hxy

theorem exists_pairs (M : Model) {S : Type} [Fintype S] [DecidableEq S] (val : S → M.H) (hv : ∀ s, val s ≠ 0) (N : ℕ)
    (h : 4 * (Fintype.card S * N) < M.n) : ∃ zp zm : S × Fin N → M.α, Function.Injective (Sum.elim zp zm) ∧
      ∀ P, M.π (zp P) - M.π (zm P) = val P.1 := by
  choose τ inj lab using fun s => exists_shift M (val s)
  have fix : ∀ s x, τ s x ≠ x := by
    intro s x e
    have := lab s x
    rw [e] at this
    exact hv s (by simpa using this)
  suffices H : ∀ Q : Finset (S × Fin N), ∃ z : S × Fin N → M.α, ∀ P ∈ Q, ∀ P' ∈ Q, P ≠ P' →
      z P ≠ z P' ∧ τ P.1 (z P) ≠ τ P'.1 (z P') ∧ z P ≠ τ P'.1 (z P') by
    obtain ⟨z, hz⟩ := H univ
    refine ⟨fun P => τ P.1 (z P), z, ?_, fun P => by rw [lab]; abel⟩
    rintro (P | P) (Q | Q) e
    · by_contra ne
      exact (hz P (mem_univ _) Q (mem_univ _) fun e' => ne (by rw [e'])).2.1 e
    · by_cases ne : Q = P
      · subst ne; exact absurd e (fix _ _)
      · exact absurd e.symm (hz Q (mem_univ _) P (mem_univ _) ne).2.2
    · by_cases ne : P = Q
      · subst ne; exact absurd e.symm (fix _ _)
      · exact absurd e (hz P (mem_univ _) Q (mem_univ _) ne).2.2
    · by_contra ne
      exact (hz P (mem_univ _) Q (mem_univ _) fun e' => ne (by rw [e'])).1 e
  intro Q
  have n0 : 0 < Fintype.card M.α := by unfold Model.n at h; omega
  obtain ⟨x₀⟩ : Nonempty M.α := Fintype.card_pos_iff.1 n0
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => x₀, by simp⟩
  | insert P₀ Q hP₀ ih =>
    obtain ⟨z, hz⟩ := ih
    set U : Finset M.α := Q.image z ∪ Q.image fun P => τ P.1 (z P) with hU
    have cU : U.card ≤ 2 * Q.card := by
      have a := card_image_le (s := Q) (f := z)
      have b := card_image_le (s := Q) (f := fun P => τ P.1 (z P))
      have c : U.card ≤ _ := card_union_le (Q.image z) (Q.image fun P => τ P.1 (z P))
      omega
    have cQ : Q.card ≤ Fintype.card S * N := by
      refine (card_le_univ Q).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_fin]
    have cV : (univ.filter fun x => τ P₀.1 x ∈ U).card ≤ U.card :=
      card_le_card_of_injOn (τ P₀.1) (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2) (inj P₀.1).injOn
    obtain ⟨x, hx⟩ : ∃ x, x ∉ U ∪ univ.filter fun x => τ P₀.1 x ∈ U := by
      by_contra q
      push Not at q
      have c := card_le_card (fun x _ => q x : (univ : Finset M.α) ⊆ _)
      rw [card_univ] at c
      have := c.trans (card_union_le _ _)
      unfold Model.n at h
      omega
    obtain ⟨x1, x2⟩ := not_or.1 (mem_union.not.1 hx)
    have x2' : τ P₀.1 x ∉ U := fun h => x2 (mem_filter.2 ⟨mem_univ _, h⟩)
    have u1 : ∀ P ∈ Q, z P ∈ U := fun P hP => mem_union_left _ (mem_image_of_mem _ hP)
    have u2 : ∀ P ∈ Q, τ P.1 (z P) ∈ U := fun P hP => mem_union_right _ (mem_image.2 ⟨P, hP, rfl⟩)
    have ne : ∀ P ∈ Q, P ≠ P₀ := fun P hP e => hP₀ (e ▸ hP)
    refine ⟨Function.update z P₀ x, fun P hP P' hP' d => ?_⟩
    rcases mem_insert.1 hP with e | q <;> rcases mem_insert.1 hP' with e' | q'
    · exact absurd (e.trans e'.symm) d
    · rw [e, Function.update_self, Function.update_of_ne (ne P' q')]
      exact ⟨fun h => x1 (h ▸ u1 P' q'), fun h => x2' (h ▸ u2 P' q'), fun h => x1 (h ▸ u2 P' q')⟩
    · rw [e', Function.update_self, Function.update_of_ne (ne P q)]
      exact ⟨fun h => x1 (h ▸ u1 P q), fun h => x2' (h ▸ u2 P q), fun h => x2' (h ▸ u1 P q)⟩
    · rw [Function.update_of_ne (ne P q), Function.update_of_ne (ne P' q')]
      exact hz P q P' q' d

end Groups.Labels
