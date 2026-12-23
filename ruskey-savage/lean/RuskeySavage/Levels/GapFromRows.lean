module

public import RuskeySavage.Tools.RelayFromLists
public import RuskeySavage.Merging.Squares.SectorWeights
public import RuskeySavage.Statements.PreparedForest

@[expose] public section

/-!
# Spectral gap of a graph of active places, from the rows of the lists 1 to 4

`act` is a set of places (all the places of a region, or the places of a sector). If the rows of the lists 1 to 4
contain rows whose privileged places are all active, then the weight restricted to the active places of the region
has a polynomial gap (`gap_of_act`). It is the relay lemma with `l₀ = 4`, `ρ₀ = 2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel
open Classical

variable {n : ℕ}

/-- The privileged place of a position. -/
def pv (priv : V n → Bool) (y : V n) : Place n := (y, priv y)

/-- Rows of the lists 1 to 4 whose privileged places are all active. -/
structure RowsOK (C : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool)
    (Q : Sym2 (Place n) → ℝ) (act : Place n → Prop) (priv : V n → Bool) (A : V n → Finset (V n)) : Prop where
  sub : ∀ x, ∀ y ∈ A x, ∃ i, y = fl i x ∧ Detour M o i x
  star : ∀ p, act p → ∀ y ∈ A p.1, act (pv priv y) → Q s(p, pv priv y) ≠ 0
  one : ∀ x ∈ region o j, ∃ y ∈ A x, act (pv priv y)
  two : ∀ x ∈ region o j, ∀ i, GoodPair M o i x → ∃ k, fl k x ∈ A x ∧ fl i (fl k x) ∈ A (fl i x) ∧
    act (pv priv (fl k x)) ∧ act (pv priv (fl i (fl k x))) ∧
      Q s(pv priv (fl k x), pv priv (fl i (fl k x))) ≠ 0
  three : ∀ x ∈ region o j, ∀ i i', i ≠ i' → fl i x ∈ A x → fl i' x ∈ A x → act (pv priv (fl i x)) →
    act (pv priv (fl i' x)) → ∃ k ∈ hdirs o, act (pv priv (fl k (fl i x))) ∧ act (pv priv (fl k x)) ∧
      act (pv priv (fl k (fl i' x))) ∧ Q s(pv priv (fl i x), pv priv (fl k (fl i x))) ≠ 0 ∧
      Q s(pv priv (fl k (fl i x)), pv priv (fl k x)) ≠ 0 ∧
      Q s(pv priv (fl k x), pv priv (fl k (fl i' x))) ≠ 0 ∧
      Q s(pv priv (fl k (fl i' x)), pv priv (fl i' x)) ≠ 0
  four : ∀ i ∈ hdirs o, (n : ℝ) ^ (-C) * regSize o ≤ ((list4 M o j i).filter fun x =>
    act (pv priv x) ∧ act (pv priv (fl i x)) ∧ Q s(pv priv x, pv priv (fl i x)) ≠ 0).card

lemma place_ne {p q : Place n} (h : p.1 ≠ q.1) : p ≠ q := fun h' => h (congrArg Prod.fst h')

/-- **Gap of the active places of a region.** `S` is the set of these places. -/
theorem gap_of_act {C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {Q : Sym2 (Place n) → ℝ} {act : Place n → Prop} {priv : V n → Bool} {A : V n → Finset (V n)}
    (h : RowsOK C M o j Q act priv A) (hM : ∀ v, deg M v ≤ 1) (hC : 0 ≤ C) (hn : 20 ≤ n)
    (hQ : ∀ e, 0 ≤ Q e) (hlow : ∀ e, Q e ≠ 0 → (n : ℝ) ^ (-C) ≤ Q e) {S : Finset (Place n)}
    (hS : ∀ p, p ∈ S ↔ act p ∧ p.1 ∈ region o j) {K : ℝ} (hK : ∀ p, wdeg (restrictTo Q S) p ≤ K) :
    HasGap (restrictTo Q S) ((n : ℝ) ^ (-(2 * C + 7)) / K) := by
  rw [← hasGap_subW]
  let α := {p // p ∈ S}
  let Y : Sym2 α → ℝ := subW Q S
  let H : Finset (Sym2 α) := univ.filter fun e => Y e ≠ 0
  let posn : α → V n := fun p => p.1.1
  have hmemH : ∀ p q : α, s(p, q) ∈ H ↔ Q s(p.1, q.1) ≠ 0 := fun p q =>
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hreg : ∀ x ∈ region o j, ∀ i ∈ hdirs o, fl i x ∈ region o j := fun x hx i hi => (fl_mem_region hi).2 hx
  -- the privileged active places above the neighbours
  let A' : V n → Finset α := fun x => univ.filter fun p => p.1.1 ∈ A x ∧ p.1 = pv priv p.1.1
  have hA' : ∀ x (p : α), p ∈ A' x ↔ p.1.1 ∈ A x ∧ p.1 = pv priv p.1.1 := fun x p => by simp [A']
  have hmk : ∀ y, act (pv priv y) → y ∈ region o j → pv priv y ∈ S := fun y h1 h2 => (hS _).2 ⟨h1, h2⟩
  have hadj : ∀ p q : α, p.1.1 ≠ q.1.1 → Q s(p.1, q.1) ≠ 0 → (edgeGraph H).Adj p q := fun p q h1 h2 => by
    rw [edgeGraph, fromEdgeSet_adj]
    exact ⟨mem_coe.2 ((hmemH p q).2 h2), fun h' => h1 (by rw [h'])⟩
  have hR : RelayHyp C 4 2 M o j posn H A' := by
    refine ⟨fun p => ((hS _).1 p.2).2, fun x => ?_, fun x hx => ?_, fun p q hq => ?_, fun x hx p hp q hq => ?_,
      fun x hx i hg => ?_, fun i hi => ?_⟩
    · calc (univ.filter fun p : α => p.1.1 = x).card ≤ (univ : Finset Bool).card := by
            refine card_le_card_of_injOn (fun p => p.1.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
            intro p hp q hq h
            exact Subtype.ext (Prod.ext ((mem_filter.1 (mem_coe.1 hp)).2.trans
              (mem_filter.1 (mem_coe.1 hq)).2.symm) h)
        _ = 2 := by simp
    · obtain ⟨y, hy, hya⟩ := h.one x hx
      obtain ⟨i, rfl, hi⟩ := h.sub x y hy
      exact ⟨⟨pv priv (fl i x), hmk _ hya (hreg x hx i hi.1)⟩, (hA' _ _).2 ⟨hy, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := (hA' _ _).1 hq
      rw [hmemH, h2]
      exact h.star p.1 ((hS _).1 p.2).1 _ h1 (h2 ▸ ((hS _).1 q.2).1)
    · obtain ⟨h1, h2⟩ := (hA' _ _).1 hp
      obtain ⟨h3, h4⟩ := (hA' _ _).1 hq
      obtain ⟨i, hi, hid⟩ := h.sub x _ h1
      obtain ⟨i', hi', hid'⟩ := h.sub x _ h3
      have hd1 : ∀ i : Fin n, hammingDist x (fl i x) ≤ 2 := fun i => by rw [hammingDist_fl]; norm_num
      by_cases hii : i = i'
      · have hpq : p = q := by
          apply Subtype.ext; rw [h2, h4, hi, hi', hii]
        subst hpq
        refine ⟨Walk.nil, by simp, fun r hr => ?_⟩
        rw [Walk.support_nil, List.mem_singleton] at hr
        rw [hr]
        show hammingDist x p.1.1 ≤ 2
        rw [hi]; exact hd1 i
      · rw [hi] at h1 h2
        rw [hi'] at h3 h4
        obtain ⟨k, hk, b1, b2, b3, e1, e2, e3, e4⟩ := h.three x hx i i' hii h1 h3
          (h2 ▸ ((hS _).1 p.2).1) (h4 ▸ ((hS _).1 q.2).1)
        let r1 : α := ⟨pv priv (fl k (fl i x)), hmk _ b1 (hreg _ (hreg x hx i hid.1) k hk)⟩
        let r2 : α := ⟨pv priv (fl k x), hmk _ b2 (hreg x hx k hk)⟩
        let r3 : α := ⟨pv priv (fl k (fl i' x)), hmk _ b3 (hreg _ (hreg x hx i' hid'.1) k hk)⟩
        have hne : ∀ (i : Fin n) (z : V n), fl i z ≠ z := fun i z => RuskeySavage.flip_ne i z
        have a1 : (edgeGraph H).Adj p r1 := hadj p r1 (by
          rw [h2]; exact (hne k (fl i x)).symm) (by rw [h2]; exact e1)
        have a2 : (edgeGraph H).Adj r1 r2 := hadj r1 r2 (by
          show fl k (fl i x) ≠ fl k x
          rw [fl_comm k i]; exact hne i _) e2
        have a3 : (edgeGraph H).Adj r2 r3 := hadj r2 r3 (by
          show fl k x ≠ fl k (fl i' x)
          rw [fl_comm k i']; exact (hne i' _).symm) e3
        have a4 : (edgeGraph H).Adj r3 q := hadj r3 q (by
          rw [h4]; exact hne k (fl i' x)) (by rw [h4]; exact e4)
        refine ⟨Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 Walk.nil))), by simp, fun r hr => ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | hr | hr | hr | hr <;> rw [hr]
        · show hammingDist x p.1.1 ≤ 2
          rw [hi]; exact hd1 i
        · exact hammingDist_fl_fl _ _ _
        · exact hd1 k
        · exact hammingDist_fl_fl _ _ _
        · show hammingDist x q.1.1 ≤ 2
          rw [hi']; exact hd1 i'
    · obtain ⟨k, h1, h2, h3, h4, h5⟩ := h.two x hx i hg
      obtain ⟨i₁, e1, hd1⟩ := h.sub x _ h1
      have hkx : fl k x ∈ region o j := by rw [e1]; exact hreg x hx i₁ hd1.1
      exact ⟨⟨pv priv (fl k x), hmk _ h3 hkx⟩, (hA' _ _).2 ⟨h1, rfl⟩,
        ⟨pv priv (fl i (fl k x)), hmk _ h4 (hreg _ hkx i hg.1)⟩, (hA' _ _).2 ⟨h2, rfl⟩, (hmemH _ _).2 h5⟩
    · have h4 := h.four i hi
      unfold regSize at h4
      push_cast at h4
      refine h4.trans ?_
      have hsub : ((list4 M o j i).filter fun x => act (pv priv x) ∧ act (pv priv (fl i x)) ∧
          Q s(pv priv x, pv priv (fl i x)) ≠ 0) ⊆ univ.filter fun x : V n => x ∈ region o j ∧ x i = false ∧
            ∃ p q, posn p = x ∧ posn q = fl i x ∧ s(p, q) ∈ H := by
        intro x hx
        obtain ⟨hx, a1, a2, a3⟩ := mem_filter.1 hx
        obtain ⟨g1, g2, -⟩ := mem_list4.1 hx
        exact mem_filter.2 ⟨mem_univ _, g1, g2, ⟨pv priv x, hmk _ a1 g1⟩,
          ⟨pv priv (fl i x), hmk _ a2 (hreg x g1 i hi)⟩, rfl, rfl, (hmemH _ _).2 a3⟩
      have := card_le_card hsub
      convert (Nat.cast_le (α := ℝ)).2 this
  have hY : IsWeight H Y := ⟨fun e => hQ _, fun e he => by
    by_contra h0; exact he (mem_filter.2 ⟨mem_univ _, h0⟩)⟩
  have key := gap_relay hR hM hC (by norm_num) (by omega) (relay_threshold_four_two hn) hY (Ω := Y)
    (fun e he => hlow _ (mem_filter.1 he).2) (fun _ _ => le_rfl) (K := K) (fun p => by
      show wdeg (subW Q S) p ≤ K
      rw [wdeg_subW]; exact hK _)
  convert key using 3
  push_cast; ring

end Combined.Lev
