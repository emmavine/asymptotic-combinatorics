module

public import HamiltonDecompositions.Product
public import OneFactorizations.Inclusion.Basic

/-!
# The oriented switch on a Hamilton cycle (Lemma 2.1)

`Idx F p q f` numbers the vertices of the Hamilton cycle `F` along the cycle, from `q` to `p`, where `p q` is an edge.
Replacing the edges `pq, uv` by `pu, qv` gives a Hamilton cycle if and only if `v` is the successor of `u`
(`toggle_connected`): exactly one of the two orientations of `uv` is good.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset
open OneFactorizations (regs)
open OneFactorizations.Inclusion (square toggle_mem)
open TwoFactorizations (mem_regs)
open scoped Classical

noncomputable section

variable {N : ℕ} {F : SimpleGraph (Fin N)} {p q u v z w : Fin N} {f : Fin N → ℕ}

theorem mem_hams : F ∈ hams N ↔ F ∈ regs N 2 ∧ F.Connected := mem_filter

/-- The vertices of the cycle `F` numbered from `q` to `p`. -/
structure Idx (F : SimpleGraph (Fin N)) (p q : Fin N) (f : Fin N → ℕ) : Prop where
  lt : ∀ z, f z < N
  inj : ∀ z w, f z = f w → z = w
  fq : f q = 0
  fp : f p + 1 = N
  adj : ∀ z w, F.Adj z w ↔ f w = f z + 1 ∨ f z = f w + 1 ∨ (f z = 0 ∧ f w + 1 = N) ∨ (f z + 1 = N ∧ f w = 0)

theorem Idx.surj (I : Idx F p q f) {i : ℕ} (hi : i < N) : ∃ z, f z = i := by
  let g : Fin N → Fin N := fun z => ⟨f z, I.lt z⟩
  have hg : Function.Injective g := fun z w h => I.inj z w (congrArg Fin.val h)
  obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hg) ⟨i, hi⟩
  exact ⟨z, congrArg Fin.val hz⟩

/-- A closed walk along the cycle, starting at `q`. -/
theorem exists_walk (hF : F ∈ hams N) (q : Fin N) : ∃ c : F.Walk q q, c.IsCycle ∧ c.length = N := by
  obtain ⟨hr, hc⟩ := mem_hams.1 hF
  have h2 : ∀ v, (F.neighborSet v).ncard = 2 := TwoFactorizations.isTwoFactor_iff.2 hr
  have hcyc : F.IsCycles := fun v _ => h2 v
  have hne : (F.neighborSet q).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), h2]; norm_num
  obtain ⟨c, hc1, hc2⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk q) rfl hne
  refine ⟨c, hc1, ?_⟩
  have hall : ∀ v, v ∈ c.support := by
    intro v
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hc2]
    exact SimpleGraph.ConnectedComponent.sound (hc.preconnected v q)
  have := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2 ⟨hc1, hall⟩).length_eq
  rwa [Fintype.card_fin] at this

theorem exists_idx (hF : F ∈ hams N) (h : F.Adj p q) : ∃ f, Idx F p q f := by
  have hr := (mem_hams.1 hF).1
  -- a walk whose last vertex before `q` is `p`
  have key : ∃ c : F.Walk q q, c.IsCycle ∧ c.length = N ∧ c.getVert (N - 1) = p := by
    obtain ⟨c, hc, hl⟩ := exists_walk hF q
    have h3 := hc.three_le_length
    rw [hl] at h3
    have a1 : F.Adj q (c.getVert 1) := by
      have := c.adj_getVert_succ (i := 0) (by omega)
      rwa [c.getVert_zero] at this
    have a2 : F.Adj q (c.getVert (N - 1)) := by
      have := c.adj_getVert_succ (i := N - 1) (by omega)
      rw [show N - 1 + 1 = c.length by omega, c.getVert_length] at this
      exact this.symm
    have hne : c.getVert 1 ≠ c.getVert (N - 1) := by
      intro e
      have := hc.getVert_injOn (by rw [Set.mem_setOf_eq]; omega) (by rw [Set.mem_setOf_eq]; omega) e
      omega
    have hset : univ.filter (F.Adj q) = {c.getVert 1, c.getVert (N - 1)} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [mem_regs.1 hr q, card_pair hne])
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [mem_filter.2 ⟨mem_univ _, a1⟩, mem_filter.2 ⟨mem_univ _, a2⟩]
    have hp : p ∈ univ.filter (F.Adj q) := mem_filter.2 ⟨mem_univ _, h.symm⟩
    rw [hset, mem_insert, mem_singleton] at hp
    rcases hp with e | e
    · refine ⟨c.reverse, hc.reverse, by rw [SimpleGraph.Walk.length_reverse, hl], ?_⟩
      rw [SimpleGraph.Walk.getVert_reverse, hl, show N - (N - 1) = 1 by omega, e]
    · exact ⟨c, hc, hl, e.symm⟩
  obtain ⟨c, hc, hl, hp⟩ := key
  have h3 := hc.three_le_length
  rw [hl] at h3
  let g : Fin N → Fin N := fun i => c.getVert i.val
  have hg : Function.Injective g := by
    intro i j e
    have := hc.getVert_injOn' (by rw [Set.mem_setOf_eq]; have := i.isLt; omega)
      (by rw [Set.mem_setOf_eq]; have := j.isLt; omega) e
    exact Fin.ext this
  have hb : Function.Bijective g := ⟨hg, Finite.injective_iff_surjective.1 hg⟩
  let e := Equiv.ofBijective g hb
  have he : ∀ i : Fin N, e i = c.getVert i.val := fun i => rfl
  have hesymm : ∀ z, c.getVert (e.symm z).val = z := fun z => by rw [← he]; exact e.apply_symm_apply z
  have hN : c.getVert N = q := by have := c.getVert_length; rwa [hl] at this
  have val_of : ∀ (z : Fin N) (i : ℕ) (hi : i < N), c.getVert i = z → (e.symm z).val = i := by
    intro z i hi h
    have : e ⟨i, hi⟩ = z := h
    rw [← this, e.symm_apply_apply]
  have back : ∀ i j : ℕ, i < N → j < N → (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = N) ∨ (i + 1 = N ∧ j = 0)) →
      F.Adj (c.getVert i) (c.getVert j) := by
    have wrap : F.Adj (c.getVert (N - 1)) (c.getVert 0) := by
      have := c.adj_getVert_succ (i := N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega, hN] at this
      rwa [c.getVert_zero]
    rintro i j hi hj (rfl | rfl | ⟨rfl, h⟩ | ⟨h, rfl⟩)
    · exact c.adj_getVert_succ (by omega)
    · exact (c.adj_getVert_succ (by omega)).symm
    · rw [show j = N - 1 by omega]; exact wrap.symm
    · rw [show i = N - 1 by omega]; exact wrap
  refine ⟨fun z => (e.symm z).val, fun z => (e.symm z).isLt, fun z w h => e.symm.injective (Fin.ext h),
    val_of q 0 (by omega) c.getVert_zero, ?_, fun z w => ?_⟩
  · beta_reduce; rw [val_of p (N - 1) (by omega) hp]; omega
  · beta_reduce
    set i := (e.symm z).val with hi
    set j := (e.symm w).val with hj
    have hiN : i < N := (e.symm z).isLt
    have hjN : j < N := (e.symm w).isLt
    have hzi : c.getVert i = z := hesymm z
    have hwj : c.getVert j = w := hesymm w
    constructor
    · intro hzw
      -- the two neighbours of `z`
      set s := if i + 1 = N then 0 else i + 1 with hs
      set t := if i = 0 then N - 1 else i - 1 with ht
      have hsN : s < N := by rw [hs]; split <;> omega
      have htN : t < N := by rw [ht]; split <;> omega
      have hst : s ≠ t := by rw [hs, ht]; split <;> split <;> omega
      have a1 : F.Adj z (c.getVert s) := by
        rw [← hzi]; refine back i s hiN hsN ?_; rw [hs]; split <;> omega
      have a2 : F.Adj z (c.getVert t) := by
        rw [← hzi]; refine back i t hiN htN ?_; rw [ht]; split <;> omega
      have hne : c.getVert s ≠ c.getVert t := by
        intro e'
        have := hg (a₁ := ⟨s, hsN⟩) (a₂ := ⟨t, htN⟩) e'
        exact hst (congrArg Fin.val this)
      have hset : univ.filter (F.Adj z) = {c.getVert s, c.getVert t} := by
        symm
        refine eq_of_subset_of_card_le ?_ (by rw [mem_regs.1 hr z, card_pair hne])
        intro y hy
        rw [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        exacts [mem_filter.2 ⟨mem_univ _, a1⟩, mem_filter.2 ⟨mem_univ _, a2⟩]
      have hw : w ∈ univ.filter (F.Adj z) := mem_filter.2 ⟨mem_univ _, hzw⟩
      rw [hset, mem_insert, mem_singleton] at hw
      rcases hw with e' | e'
      · have : j = s := val_of w s hsN e'.symm
        rw [this, hs]; split <;> omega
      · have : j = t := val_of w t htN e'.symm
        rw [this, ht]; split <;> omega
    · intro h
      rw [← hzi, ← hwj]
      exact back i j hiN hjN h

/-- The adjacency after the switch. -/
theorem toggle_adj (h1 : F.Adj p q) (h2 : F.Adj u v) (h3 : ¬F.Adj p u) (h4 : ¬F.Adj q v) (hpu : p ≠ u) (hqv : q ≠ v)
    (z w : Fin N) : (symmDiff F (square p q u v)).Adj z w ↔
      (F.Adj z w ∧ s(z, w) ≠ s(p, q) ∧ s(z, w) ≠ s(u, v)) ∨ s(z, w) = s(p, u) ∨ s(z, w) = s(q, v) := by
  have hT : (square p q u v).Adj z w ↔
      s(z, w) = s(p, q) ∨ s(z, w) = s(u, v) ∨ s(z, w) = s(p, u) ∨ s(z, w) = s(q, v) := by
    simp only [square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro rfl
      rcases h with h | h | h | h
      · rw [Sym2.eq_iff] at h; exact h1.ne (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b])
      · rw [Sym2.eq_iff] at h; exact h2.ne (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b])
      · rw [Sym2.eq_iff] at h; exact hpu (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b])
      · rw [Sym2.eq_iff] at h; exact hqv (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b])
  have e : ∀ a b : Fin N, s(z, w) = s(a, b) → (F.Adj z w ↔ F.Adj a b) := by
    intro a b h
    rw [← SimpleGraph.mem_edgeSet, h, SimpleGraph.mem_edgeSet]
  rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.sdiff_adj, hT]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · rw [not_or, not_or, not_or] at b
      exact Or.inl ⟨a, b.1, b.2.1⟩
    · rcases a with a | a | a | a
      · exact absurd ((e _ _ a).2 h1) b
      · exact absurd ((e _ _ a).2 h2) b
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr a)
  · rintro (⟨a, b, c⟩ | a | a)
    · refine Or.inl ⟨a, ?_⟩
      rintro (h | h | h | h)
      exacts [b h, c h, h3 ((e _ _ h).1 a), h4 ((e _ _ h).1 a)]
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl a)), fun h => h3 ((e _ _ a).1 h)⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr a)), fun h => h4 ((e _ _ a).1 h)⟩

/-- **The switch keeps one cycle for exactly one orientation of `uv`.** -/
theorem toggle_connected (I : Idx F p q f) (h2 : F.Adj u v) (h3 : ¬F.Adj p u) (h4 : ¬F.Adj q v) (hpu : p ≠ u)
    (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) :
    (symmDiff F (square p q u v)).Connected ↔ f v = f u + 1 := by
  have h1 : F.Adj p q := (I.adj p q).2 (Or.inr (Or.inr (Or.inr ⟨I.fp, I.fq⟩)))
  have tog := toggle_adj h1 h2 h3 h4 hpu hqv
  have fu0 : f u ≠ 0 := fun e => hqu (I.inj _ _ (by rw [I.fq, e]))
  have fv0 : f v ≠ 0 := fun e => hqv (I.inj _ _ (by rw [I.fq, e]))
  have fuN : f u + 1 ≠ N := fun e => hpu (I.inj _ _ (by have := I.fp; omega))
  have fvN : f v + 1 ≠ N := fun e => hpv (I.inj _ _ (by have := I.fp; omega))
  have hq := I.fq
  have hp := I.fp
  constructor
  · intro hc
    by_contra hne
    have huv : f u = f v + 1 := by
      rcases (I.adj u v).1 h2 with e | e | e | e
      · exact absurd e hne
      · exact e
      · exact absurd e.1 fu0
      · exact absurd e.1 fuN
    have hstep : ∀ z w, (symmDiff F (square p q u v)).Adj z w → f z ≤ f v → f w ≤ f v := by
      intro z w hzw hz
      rcases (tog z w).1 hzw with ⟨a, b, c⟩ | a | a
      · rcases (I.adj z w).1 a with e | e | e | e
        · by_contra hlt
          have e1 : z = v := I.inj _ _ (by omega)
          have e2 : w = u := I.inj _ _ (by omega)
          exact c (by rw [e1, e2, Sym2.eq_swap])
        · omega
        · have e1 : z = q := I.inj _ _ (by omega)
          have e2 : w = p := I.inj _ _ (by omega)
          exact absurd (by rw [e1, e2, Sym2.eq_swap]) b
        · omega
      · rw [Sym2.eq_iff] at a
        have := I.lt u
        rcases a with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at hz <;> omega
      · rw [Sym2.eq_iff] at a
        rcases a with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega
    obtain ⟨walk⟩ := hc.preconnected q p
    have : ∀ (a b : Fin N), (symmDiff F (square p q u v)).Walk a b → f a ≤ f v → f b ≤ f v := by
      intro a b W
      induction W with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hstep _ _ h ha)
    have := this q p walk (by omega)
    have := I.lt u
    omega
  · intro huv
    have low : ∀ i, i ≤ f u → ∀ z, f z = i → (symmDiff F (square p q u v)).Reachable q z := by
      intro i
      induction i with
      | zero => intro _ z hz; rw [I.inj z q (by rw [hz, hq])]
      | succ i ih =>
        intro hi z hz
        obtain ⟨w, hw⟩ := I.surj (i := i) (by have := I.lt u; omega)
        refine (ih (by omega) w hw).trans (SimpleGraph.Adj.reachable ((tog w z).2 (Or.inl ⟨?_, ?_, ?_⟩)))
        · exact (I.adj w z).2 (Or.inl (by omega))
        · intro e; rw [Sym2.eq_iff] at e
          have := I.lt u
          rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · intro e; rw [Sym2.eq_iff] at e
          rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hv : (symmDiff F (square p q u v)).Reachable q v :=
      SimpleGraph.Adj.reachable ((tog q v).2 (Or.inr (Or.inr rfl)))
    have high : ∀ d, ∀ z, f z = f v + d → (symmDiff F (square p q u v)).Reachable q z := by
      intro d
      induction d with
      | zero => intro z hz; rw [I.inj z v (by omega)]; exact hv
      | succ d ih =>
        intro z hz
        obtain ⟨w, hw⟩ := I.surj (i := f v + d) (by have := I.lt z; omega)
        refine (ih w hw).trans (SimpleGraph.Adj.reachable ((tog w z).2 (Or.inl ⟨?_, ?_, ?_⟩)))
        · exact (I.adj w z).2 (Or.inl (by omega))
        · intro e; rw [Sym2.eq_iff] at e
          rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · intro e; rw [Sym2.eq_iff] at e
          rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hall : ∀ z, (symmDiff F (square p q u v)).Reachable q z := by
      intro z
      rcases Nat.lt_or_ge (f u) (f z) with h | h
      · exact high (f z - f v) z (by omega)
      · exact low (f z) h z rfl
    have : Nonempty (Fin N) := ⟨q⟩
    exact ⟨fun a b => (hall a).symm.trans (hall b)⟩

theorem square_comm (x y a b : Fin N) : square x y a b = square x a y b := by
  unfold square
  congr 1
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end

end HamiltonDecompositions
