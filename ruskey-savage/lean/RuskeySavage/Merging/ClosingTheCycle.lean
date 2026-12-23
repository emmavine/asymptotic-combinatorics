module

public import RuskeySavage.Statements.Levels

@[expose] public section

/-!
# From the single cycle of pieces to the Hamiltonian cycle

A single cycle formed by the pieces of a linear forest that contains `M` and by allowed links between their ends is
contained in a Hamiltonian cycle of `Q_n`. This is the end of the proof of the joining theorem.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

lemma freeHor_sub {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {e : Sym2 (V n)}
    (h : e ∈ freeHor M o) : e ∈ freeE M := by
  classical
  unfold freeHor at h
  exact (mem_filter.1 h).1

/-- In a forest of paths, every component carries a place. -/
lemma exists_active {P : Finset (Sym2 (V n))} (hP : IsLinearForest P) (v : V n) :
    ∃ p : Place n, Active P p ∧ Reach P v p.1 := by
  classical
  have h := ForestPieces.comp_sum hP v
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ univ.filter (fun y => Reach P v y), 0 < ForestPieces.rr P w := by
    by_contra hn
    push Not at hn
    rw [sum_eq_zero (fun w hw => Nat.le_zero.1 (hn w hw))] at h
    exact absurd h (by norm_num)
  refine ⟨(w, false), ?_, (mem_filter.1 hw).2⟩
  unfold ForestPieces.rr at hw0
  simp only [Active]
  simp; omega

namespace PieceSystem

variable {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {Lk : Finset (Sym2 (Place n))} {ι : Type} {inn out : ι → Place n}

lemma active_inn (hS : PieceSystem M o P Lk inn out) (x : ι) : Active P (inn x) := (hS.same x).1

lemma active_out (hS : PieceSystem M o P Lk inn out) (x : ι) : Active P (out x) := (hS.same x).2.1

/-- The twin place of an exit is the entry of the same piece. -/
lemma eq_inn (hS : PieceSystem M o P Lk inn out) {x : ι} {q : Place n}
    (h : SamePiece P (out x) q) : q = inn x :=
  (existsUnique_mate hS.forest (hS.active_out x)).unique h (hS.same x).symm

lemma eq_out (hS : PieceSystem M o P Lk inn out) {x : ι} {q : Place n}
    (h : SamePiece P (inn x) q) : q = out x :=
  (existsUnique_mate hS.forest (hS.active_inn x)).unique h (hS.same x)

/-- Two distinct active places at the same position are twins, and the position is isolated. -/
lemma same_of_pos {P : Finset (Sym2 (V n))} {p q : Place n} (hp : Active P p) (hq : Active P q)
    (hne : p ≠ q) (h : p.1 = q.1) : SamePiece P p q ∧ deg P p.1 = 0 := by
  refine ⟨⟨hp, hq, hne, h ▸ Reachable.refl _⟩, ?_⟩
  obtain ⟨u, c⟩ := p
  obtain ⟨v, d⟩ := q
  simp only at h
  subst h
  cases c <;> cases d <;> simp_all [Active]

lemma active_plc (hS : PieceSystem M o P Lk inn out) (e : ι × Bool) : Active P (plc inn out e) := by
  obtain ⟨x, c⟩ := e
  cases c
  · exact hS.active_inn x
  · exact hS.active_out x

/-- The twin place is the other end of the piece. -/
lemma eq_twin (hS : PieceSystem M o P Lk inn out) {e e' : ι × Bool}
    (h : SamePiece P (plc inn out e) (plc inn out e')) : e' = twin e := by
  refine hS.plc_inj ?_
  obtain ⟨x, c⟩ := e
  cases c
  · exact hS.eq_out h
  · exact hS.eq_inn h

lemma reach_twin (hS : PieceSystem M o P Lk inn out) (e : ι × Bool) :
    Reach P (plc inn out e).1 (plc inn out (twin e)).1 := by
  obtain ⟨x, c⟩ := e
  cases c
  · exact (hS.same x).2.2.2
  · exact (hS.same x).symm.2.2.2

lemma exists_plc (hS : PieceSystem M o P Lk inn out) {p : Place n} (hp : Active P p) :
    ∃ e, plc inn out e = p := by
  rcases (hS.active p).1 hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨(x, false), rfl⟩
  · exact ⟨(x, true), rfl⟩

variable [Fintype ι]

/-- The physical edge of the link that starts from the end `e`. -/
def linkEdge (inn out : ι → Place n) (g : ι × Bool → ι × Bool) (e : ι × Bool) : Sym2 (V n) :=
  s((plc inn out e).1, (plc inn out (g e)).1)

/-- Two different links are never carried by the same physical edge: this edge would form a component with two
vertices by itself. -/
lemma linkEdge_eq (hS : PieceSystem M o P Lk inn out) (hn : 2 ≤ n) {g : ι × Bool → ι × Bool}
    (hg : IsMate g) (hc : OneCyc twin g) {e e' : ι × Bool}
    (h : linkEdge inn out g e = linkEdge inn out g e') : e' = e ∨ e' = g e := by
  -- it is enough to treat the case where the ends `e, e'` are at the same position
  have key : ∀ e e' : ι × Bool, (plc inn out e).1 = (plc inn out e').1 →
      (plc inn out (g e)).1 = (plc inn out (g e')).1 → e' = e := by
    intro e e' h1 h2
    by_contra hne
    obtain ⟨s1, d1⟩ := same_of_pos (hS.active_plc e) (hS.active_plc e')
      (fun h' => hne (hS.plc_inj h').symm) h1
    obtain ⟨s2, d2⟩ := same_of_pos (hS.active_plc (g e)) (hS.active_plc (g e'))
      (fun h' => hne (hg.inj (hS.plc_inj h')).symm) h2
    have t1 : e' = twin e := hS.eq_twin s1
    have t2 : g e' = twin (g e) := hS.eq_twin s2
    rw [t1] at t2
    have t3 : g (twin (g e)) = twin e := by rw [← t2, hg.invol]
    -- every end is one of the four
    have hall : ∀ y, y = e ∨ y = twin e ∨ y = g e ∨ y = twin (g e) := by
      intro y
      have hcl : ∀ u v, SameCyc twin g u v →
          ((u = e ∨ u = twin e ∨ u = g e ∨ u = twin (g e)) ↔
            (v = e ∨ v = twin e ∨ v = g e ∨ v = twin (g e))) := by
        have hτ := twin_mate (ι := ι)
        have hstep : ∀ u v, CycStep twin g u v →
            (u = e ∨ u = twin e ∨ u = g e ∨ u = twin (g e)) →
            (v = e ∨ v = twin e ∨ v = g e ∨ v = twin (g e)) := by
          rintro u v (rfl | rfl) (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (hτ.invol _)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl (hτ.invol _)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr t2))
          · exact Or.inl (hg.invol _)
          · exact Or.inr (Or.inl t3)
        have hback : ∀ u v, CycStep twin g u v → CycStep twin g v u := by
          rintro u v (rfl | rfl)
          · exact Or.inl (hτ.invol u).symm
          · exact Or.inr (hg.invol u).symm
        intro u v huv
        induction huv with
        | rel u v huv => exact ⟨hstep u v huv, hstep v u (hback u v huv)⟩
        | refl u => exact Iff.rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hcl e y (hc e y)).1 (Or.inl rfl)
    -- hence every vertex is at one of two isolated positions
    have hpos : ∀ v : V n, v = (plc inn out e).1 ∨ v = (plc inn out (g e)).1 := by
      intro v
      obtain ⟨p, hp, hr⟩ := exists_active hS.forest v
      obtain ⟨y, rfl⟩ := hS.exists_plc hp
      rcases hall y with rfl | rfl | rfl | rfl
      · exact Or.inl (ForestPieces.reach_isolated d1 hr.symm').symm
      · exact Or.inl (ForestPieces.reach_isolated d1 ((hS.reach_twin e).trans' hr.symm')).symm
      · exact Or.inr (ForestPieces.reach_isolated d2 hr.symm').symm
      · exact Or.inr (ForestPieces.reach_isolated d2 ((hS.reach_twin (g e)).trans' hr.symm')).symm
    have hcard : (univ : Finset (V n)).card ≤ 2 := by
      calc (univ : Finset (V n)).card
          ≤ ({(plc inn out e).1, (plc inn out (g e)).1} : Finset (V n)).card := by
            refine card_le_card fun v _ => ?_
            rcases hpos v with h | h <;> simp [h]
        _ ≤ 2 := card_le_two
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (key e e' h1 h2)
  · right
    have := key e (g e') h1 (by rw [hg.invol]; exact h2)
    rw [← this, hg.invol]

/-- **End of the joining theorem.** A single cycle of pieces, without orientation, gives a Hamiltonian cycle that
contains
`M`. -/
theorem extendsToHC (hS : PieceSystem M o P Lk inn out) (hM : IsMatchingOf (Q n) M) (hn : 2 ≤ n)
    {g : ι × Bool → ι × Bool} (hg : IsMate g) (hc : OneCyc twin g)
    (hl : ∀ e, s(plc inn out e, plc inn out (g e)) ∈ Lk) : ExtendsToHC (Q n) M := by
  classical
  set D := univ.image (linkEdge inn out g) with hD
  have hDfree : ∀ e ∈ D, e ∈ freeE M := by
    intro e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact freeHor_sub (hS.link _ _ (hl x)).2.2.1
  -- a link is not an edge of the forest
  have hdisj : Disjoint P D := by
    rw [Finset.disjoint_right]
    intro e he heP
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact (hS.link _ _ (hl x)).2.2.2 ⟨hS.active_plc x, hS.active_plc _,
      fun h' => hg.ne x (hS.plc_inj h').symm, Components.reach_of_pair_mem heP⟩
  have hne : ∀ x, (plc inn out x).1 ≠ (plc inn out (g x)).1 := fun x hx =>
    not_isDiag_of_edge (mem_freeE.1 (hDfree _ (mem_image_of_mem _ (mem_univ x)))).1
      (by unfold linkEdge; rw [hx]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hsymm : ∀ x, linkEdge inn out g (g x) = linkEdge inn out g x := fun x => by
    unfold linkEdge; rw [hg.invol, Sym2.eq_swap]
  -- degrees: the links at `v` correspond to the places of `v`
  have hdegD : ∀ v, deg D v = 2 - deg P v := by
    intro v
    have h1 : (univ.filter fun e : ι × Bool => (plc inn out e).1 = v).card = deg D v := by
      unfold deg
      refine card_bij (fun e _ => linkEdge inn out g e) ?_ ?_ ?_
      · intro e he
        refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ e), ?_⟩
        rw [← (mem_filter.1 he).2]; exact Sym2.mem_mk_left _ _
      · intro e he e' he' h
        rcases hS.linkEdge_eq hn hg hc h with h' | h'
        · exact h'.symm
        · exact absurd ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) (by rw [h']; exact hne e)
      · intro d hd
        obtain ⟨hd, hv⟩ := mem_filter.1 hd
        obtain ⟨e, -, rfl⟩ := mem_image.1 hd
        rcases Sym2.mem_iff.1 hv with h | h
        · exact ⟨e, mem_filter.2 ⟨mem_univ _, h.symm⟩, rfl⟩
        · exact ⟨g e, mem_filter.2 ⟨mem_univ _, h.symm⟩, hsymm e⟩
    have h2 : (univ.filter fun e : ι × Bool => (plc inn out e).1 = v).card =
        (univ.filter fun c : Bool => Active P (v, c)).card := by
      refine card_bij (fun e _ => (plc inn out e).2) ?_ ?_ ?_
      · intro e he
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← (mem_filter.1 he).2]; exact hS.active_plc e
      · intro e he e' he' h
        exact hS.plc_inj (Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) h)
      · intro c hc
        obtain ⟨e, he⟩ := hS.exists_plc (mem_filter.1 hc).2
        exact ⟨e, mem_filter.2 ⟨mem_univ _, by rw [he]⟩, by rw [he]⟩
    rw [← h1, h2, card_active (hS.forest.2.1 v)]
  -- connectivity
  have hP : ∀ u v, Reach P u v → Reach (P ∪ D) u v := fun u v huv =>
    Components.reach_transport (fun a b hab => Components.reach_of_pair_mem (mem_union_left _ hab)) huv
  have hcyc : ∀ e e', SameCyc twin g e e' → Reach (P ∪ D) (plc inn out e).1 (plc inn out e').1 := by
    intro e e' h
    induction h with
    | rel e e' h =>
      rcases h with rfl | rfl
      · exact hP _ _ (hS.reach_twin e)
      · exact Components.reach_of_pair_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ e)))
    | refl e => exact Reachable.refl _
    | symm e e' _ ih => exact ih.symm'
    | trans e e' e'' _ _ ih1 ih2 => exact ih1.trans' ih2
  have hpt : ∀ v : V n, ∃ e, Reach (P ∪ D) v (plc inn out e).1 := by
    intro v
    obtain ⟨p, hp, hr⟩ := exists_active hS.forest v
    obtain ⟨e, rfl⟩ := hS.exists_plc hp
    exact ⟨e, hP _ _ hr⟩
  refine ⟨P ∪ D, ⟨fun e he => ⟨?_, fun v _ => mem_univ v⟩, fun v _ => ?_, fun u _ v _ => ?_⟩,
    hS.sub.trans subset_union_left⟩
  · rcases mem_union.1 he with he | he
    · rcases mem_union.1 (hS.le he) with he | he
      · exact hM.1 e he
      · exact (mem_freeE.1 he).1
    · exact (mem_freeE.1 (hDfree e he)).1
  · rw [deg_union_of_disjoint hdisj, hdegD]
    have := hS.forest.2.1 v
    omega
  · obtain ⟨x, hx⟩ := hpt u
    obtain ⟨y, hy⟩ := hpt v
    exact (hx.trans' (hcyc x y (hc x y))).trans' hy.symm'

end PieceSystem

end Combined
