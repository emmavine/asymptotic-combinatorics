module

public import Mathlib

/-!
# Proper edge colourings with two colours of a bipartite graph of maximum degree two

A colouring is given by the colour class `M`: both `M` and `X \ M` are matchings. There are at least `2 ^ (l / 2)`
of them, where `l` is the number of vertices of degree one.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace GrayFine
namespace Colour

variable {α : Type*} [Fintype α]

def Matching (M : SimpleGraph α) : Prop := ∀ x y z, M.Adj x y → M.Adj x z → y = z

structure Proper (X M : SimpleGraph α) : Prop where
  le : M ≤ X
  one : Matching M
  two : Matching (X \ M)

def MaxTwo (X : SimpleGraph α) : Prop := ∀ x, (univ.filter fun y => X.Adj x y).card ≤ 2

/-- Exchange the two colours inside a set of vertices closed under adjacency. -/
def swap (X M : SimpleGraph α) (S : Set α) (hS : ∀ x y, X.Adj x y → (x ∈ S ↔ y ∈ S)) : SimpleGraph α where
  Adj x y := X.Adj x y ∧ (if x ∈ S then ¬ M.Adj x y else M.Adj x y)
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    have e := hS x y h.1
    rw [M.adj_comm y x]
    by_cases hx : x ∈ S
    · rw [if_pos (e.mp hx)]
      simpa [hx] using h.2
    · rw [if_neg (mt e.mpr hx)]
      simpa [hx] using h.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma proper_swap {X M : SimpleGraph α} (h : Proper X M) (S : Set α)
    (hS : ∀ x y, X.Adj x y → (x ∈ S ↔ y ∈ S)) : Proper X (swap X M S hS) := by
  have key : ∀ x y, (swap X M S hS).Adj x y ↔ (if x ∈ S then (X \ M).Adj x y else M.Adj x y) := by
    intro x y
    show X.Adj x y ∧ _ ↔ _
    split_ifs with hx
    · exact Iff.rfl
    · exact ⟨fun h' => h'.2, fun h' => ⟨h.le h', h'⟩⟩
  have key' : ∀ x y, (X \ swap X M S hS).Adj x y ↔ (if x ∈ S then M.Adj x y else (X \ M).Adj x y) := by
    intro x y
    rw [sdiff_adj, key]
    split_ifs with hx
    · rw [sdiff_adj]
      exact ⟨fun h' => not_not.mp fun hm => h'.2 ⟨h'.1, hm⟩, fun hm => ⟨h.le hm, fun h' => h'.2 hm⟩⟩
    · rw [sdiff_adj]
  refine ⟨fun x y h' => h'.1, fun x y z h1 h2 => ?_, fun x y z h1 h2 => ?_⟩
  · rw [key] at h1 h2
    split_ifs at h1 h2
    · exact h.two x y z h1 h2
    · exact h.one x y z h1 h2
  · rw [key'] at h1 h2
    split_ifs at h1 h2
    · exact h.one x y z h1 h2
    · exact h.two x y z h1 h2

omit [Fintype α] in
/-- Along a path the two colours alternate. -/
lemma alternate {X M : SimpleGraph α} (h : Proper X M) {u w : α} (p : X.Walk u w) (hp : p.IsPath)
    (hn : ¬ p.Nil) : M.Adj p.penultimate w ↔ (M.Adj u p.snd ↔ Odd p.length) := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hn
  | @cons u x w hux q ih =>
    rw [Walk.snd_cons, Walk.length_cons]
    cases q with
    | nil => simp
    | @cons _ y _ hxy r =>
      have hq := (Walk.cons_isPath_iff hux (Walk.cons hxy r)).mp hp
      have huy : u ≠ y := by
        intro e
        refine hq.2 ?_
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (e ▸ r.start_mem_support)
      have flipc : M.Adj u x ↔ ¬ M.Adj x y := by
        constructor
        · intro h1 h2
          exact huy (h.one x u y h1.symm h2)
        · intro h2
          by_contra h1
          exact huy (h.two x u y ⟨hux.symm, fun hm => h1 hm.symm⟩ ⟨hxy, h2⟩)
      have := ih hq.1 Walk.not_nil_cons
      rw [Walk.penultimate_cons_of_not_nil _ _ Walk.not_nil_cons, this, Walk.snd_cons, flipc,
        Nat.odd_add_one]
      tauto

/-- **Existence** of a proper colouring. -/
theorem exists_proper (c : α → Bool) (X : SimpleGraph α) (hc : ∀ x y, X.Adj x y → c x ≠ c y) (h2 : MaxTwo X) :
    ∃ M, Proper X M := by
  induction hn : X.edgeSet.ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h0 : ∀ x y, ¬ X.Adj x y
    · exact ⟨⊥, bot_le, fun _ _ _ h => absurd h not_false, fun _ _ _ h => absurd h.1 (h0 _ _)⟩
    push Not at h0
    obtain ⟨u, v, huv⟩ := h0
    set X' : SimpleGraph α := X \ fromEdgeSet {s(u, v)} with hX'
    have hadj : ∀ x y, X'.Adj x y ↔ X.Adj x y ∧ s(x, y) ≠ s(u, v) := by
      intro x y
      rw [hX', sdiff_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.1, fun e => h.2 ⟨e, h.1.ne⟩⟩, fun h => ⟨h.1, fun e => h.2 e.1⟩⟩
    have hle : X' ≤ X := fun x y h => ((hadj x y).mp h).1
    have hc' : ∀ x y, X'.Adj x y → c x ≠ c y := fun x y h => hc x y (hle h)
    have h2' : MaxTwo X' := by
      intro x
      refine le_trans (card_le_card fun y hy => ?_) (h2 x)
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hle hy
    have hlt : X'.edgeSet.ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (edgeSet_mono hle)).mpr ⟨s(u, v), ?_, ?_⟩)
        (Set.toFinite _)
      · exact huv
      · rw [mem_edgeSet, hadj]
        exact fun h => h.2 rfl
    obtain ⟨M, hM⟩ := ih _ hlt X' hc' h2' rfl
    -- each end of the removed edge has at most one edge left
    have one_left : ∀ x y, s(x, y) = s(u, v) → ∀ z t, X'.Adj x z → X'.Adj x t → z = t := by
      intro x y e z t hz ht
      by_contra hzt
      have hxy : X.Adj x y := by
        rw [← mem_edgeSet, e]
        exact huv
      have z1 : z ≠ y := fun h => ((hadj x z).mp hz).2 (h ▸ e)
      have t1 : t ≠ y := fun h => ((hadj x t).mp ht).2 (h ▸ e)
      have : ({y, z, t} : Finset α) ⊆ univ.filter fun w => X.Adj x w := by
        intro w hw
        rw [mem_insert, mem_insert, mem_singleton] at hw
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hw with rfl | rfl | rfl
        exacts [hxy, hle hz, hle ht]
      have h3 := (card_le_card this).trans (h2 x)
      rw [card_insert_of_notMem (by simp [z1.symm, t1.symm]), card_insert_of_notMem (by simpa using hzt),
        card_singleton] at h3
      omega
    -- adding the edge back, in the first colour class or in the second
    have add : ∀ N : SimpleGraph α, Proper X' N → (∀ z, ¬ N.Adj u z) → (∀ z, ¬ N.Adj v z) → ∃ K, Proper X K := by
      intro N hN hu hv
      set K := N ⊔ fromEdgeSet {s(u, v)} with hK
      have kadj : ∀ x y, K.Adj x y ↔ N.Adj x y ∨ s(x, y) = s(u, v) := by
        intro x y
        rw [hK, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
        refine ⟨Or.imp_right And.left, Or.imp_right fun e => ⟨e, ?_⟩⟩
        have : X.Adj x y := by
          rw [← mem_edgeSet, e]
          exact huv
        exact this.ne
      have free : ∀ x y, s(x, y) = s(u, v) → ∀ z, ¬ N.Adj x z := by
        intro x y e
        rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
        · exact h ▸ hu
        · exact h ▸ hv
      refine ⟨K, fun x y h => ?_, fun x y z h1 h2 => ?_, fun x y z h1 h2 => ?_⟩
      · rcases (kadj x y).mp h with h | h
        · exact hle (hN.le h)
        · rw [← mem_edgeSet, h]
          exact huv
      · rcases (kadj x y).mp h1 with a | a <;> rcases (kadj x z).mp h2 with b | b
        · exact hN.one x y z a b
        · exact absurd a (free x z b y)
        · exact absurd b (free x y a z)
        · exact Sym2.congr_right.mp (a.trans b.symm)
      · have back : ∀ a b, (X \ K).Adj a b → (X' \ N).Adj a b := by
          intro a b h
          rw [sdiff_adj, kadj, not_or] at h
          exact ⟨(hadj a b).mpr ⟨h.1, h.2.2⟩, h.2.1⟩
        exact hN.two x y z (back _ _ h1) (back _ _ h2)
    -- the second colour class of `X'` is a proper colouring too
    have compl : Proper X' (X' \ M) := by
      refine ⟨sdiff_le, hM.two, ?_⟩
      rw [sdiff_sdiff_right_self, inf_eq_right.mpr hM.le]
      exact hM.one
    have uv' : s(v, u) = s(u, v) := Sym2.eq_swap
    by_cases hA : (∀ z, ¬ M.Adj u z) ∧ (∀ z, ¬ M.Adj v z)
    · exact add M hM hA.1 hA.2
    by_cases hB : (∀ z, ¬ (X' \ M).Adj u z) ∧ (∀ z, ¬ (X' \ M).Adj v z)
    · exact add _ compl hB.1 hB.2
    -- both ends carry one edge, of two different colours: exchange the colours on the component of `u`
    set S : Set α := {x | X'.Reachable u x} with hS
    have hclosed : ∀ x y, X'.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h =>
      ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
    have huS : u ∈ S := Reachable.refl u
    have colour_of : ∀ x y, s(x, y) = s(u, v) → ∀ z, X'.Adj x z → ∀ N : SimpleGraph α, N ≤ X' →
        ((∃ t, N.Adj x t) ↔ N.Adj x z) := by
      intro x y e z hz N hN
      refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨z, h⟩⟩
      rwa [one_left x y e z t hz (hN ht)]
    have some_edge : ∀ x, ¬ ((∀ z, ¬ M.Adj x z) ∧ (∀ z, ¬ (X' \ M).Adj x z)) → ∃ z, X'.Adj x z := by
      intro x h
      by_contra h'
      push Not at h'
      exact h ⟨fun z hz => h' z (hM.le hz), fun z hz => h' z hz.1⟩
    have hu1 : ∃ z, X'.Adj u z := by
      by_contra h
      push Not at h
      have m : ∀ z, ¬ M.Adj u z := fun z hz => h z (hM.le hz)
      have m' : ∀ z, ¬ (X' \ M).Adj u z := fun z hz => h z hz.1
      have a : ∃ z, M.Adj v z := by
        by_contra h'
        push Not at h'
        exact hA ⟨m, h'⟩
      have b : ∃ z, (X' \ M).Adj v z := by
        by_contra h'
        push Not at h'
        exact hB ⟨m', h'⟩
      obtain ⟨z, hz⟩ := a
      obtain ⟨t, ht⟩ := b
      have := one_left v u uv' z t (hM.le hz) ht.1
      exact ht.2 (this ▸ hz)
    have hv1 : ∃ z, X'.Adj v z := by
      by_contra h
      push Not at h
      have m : ∀ z, ¬ M.Adj v z := fun z hz => h z (hM.le hz)
      have m' : ∀ z, ¬ (X' \ M).Adj v z := fun z hz => h z hz.1
      have a : ∃ z, M.Adj u z := by
        by_contra h'
        push Not at h'
        exact hA ⟨h', m⟩
      have b : ∃ z, (X' \ M).Adj u z := by
        by_contra h'
        push Not at h'
        exact hB ⟨h', m'⟩
      obtain ⟨z, hz⟩ := a
      obtain ⟨t, ht⟩ := b
      have := one_left u v rfl z t (hM.le hz) ht.1
      exact ht.2 (this ▸ hz)
    obtain ⟨u', hu'⟩ := hu1
    obtain ⟨v', hv'⟩ := hv1
    -- the two edges have different colours
    have diff : M.Adj u u' ↔ ¬ M.Adj v v' := by
      have eu := colour_of u v rfl u' hu' M hM.le
      have ev := colour_of v u uv' v' hv' M hM.le
      have eu' := colour_of u v rfl u' hu' (X' \ M) sdiff_le
      have ev' := colour_of v u uv' v' hv' (X' \ M) sdiff_le
      constructor
      · intro a b
        refine hB ⟨fun z hz => ?_, fun z hz => ?_⟩
        · exact (eu'.mp ⟨z, hz⟩).2 a
        · exact (ev'.mp ⟨z, hz⟩).2 b
      · intro b
        by_contra a
        exact hA ⟨fun z hz => a (eu.mp ⟨z, hz⟩), fun z hz => b (ev.mp ⟨z, hz⟩)⟩
    have hvS : v ∉ S := by
      intro hv
      obtain ⟨p, hp⟩ := (show X'.Reachable u v from hv).exists_isPath
      have hne : u ≠ v := huv.ne
      have hn' : ¬ p.Nil := fun h => hne h.eq
      have alt := alternate hM p hp hn'
      have e1 : p.snd = u' := one_left u v rfl _ _ (p.adj_snd hn') hu'
      have e2 : p.penultimate = v' := one_left v u uv' _ _ (p.adj_penultimate hn').symm hv'
      rw [e1, e2, M.adj_comm] at alt
      have heven : Even p.length := by
        rcases Nat.even_or_odd p.length with h | h
        · exact h
        rw [iff_true_intro h, iff_true] at alt
        -- `alt : M.Adj v v' ↔ M.Adj u u'`, against `diff`
        exact absurd (diff.trans (not_congr alt)) (fun h' => (iff_not_self h').elim)
      have := (Coloring.even_length_iff_congr (Coloring.mk (G := X') c fun h => hc' _ _ h) p).mp heven
      have hcu : c u ≠ c v := hc u v huv
      exact hcu (Bool.eq_iff_iff.mpr this)
    set N := swap X' M S hclosed with hN
    have hNp : Proper X' N := proper_swap hM S hclosed
    have Nu : N.Adj u u' ↔ ¬ M.Adj u u' := by
      show X'.Adj u u' ∧ _ ↔ _
      rw [if_pos huS]
      exact and_iff_right hu'
    have Nv : N.Adj v v' ↔ M.Adj v v' := by
      show X'.Adj v v' ∧ _ ↔ _
      rw [if_neg hvS]
      exact and_iff_right hv'
    have same : N.Adj u u' ↔ N.Adj v v' := by
      rw [Nu, Nv, diff, not_not]
    have cu := colour_of u v rfl u' hu' N hNp.le
    have cv := colour_of v u uv' v' hv' N hNp.le
    by_cases hN' : N.Adj u u'
    · have Nc : Proper X' (X' \ N) := by
        refine ⟨sdiff_le, hNp.two, ?_⟩
        rw [sdiff_sdiff_right_self, inf_eq_right.mpr hNp.le]
        exact hNp.one
      have cu' := colour_of u v rfl u' hu' (X' \ N) sdiff_le
      have cv' := colour_of v u uv' v' hv' (X' \ N) sdiff_le
      exact add _ Nc (fun z hz => (cu'.mp ⟨z, hz⟩).2 hN') fun z hz => (cv'.mp ⟨z, hz⟩).2 (same.mp hN')
    · exact add N hNp (fun z hz => hN' (cu.mp ⟨z, hz⟩)) fun z hz => hN' (same.mpr (cv.mp ⟨z, hz⟩))

end Colour
end GrayFine
