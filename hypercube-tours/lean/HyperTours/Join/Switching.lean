module

public import HyperTours.Join.Cube
public import HyperTours.Layers

/-!
# `Switching`: contacts merge the cycles of the layers along squares (article, Section 7)
-/

@[expose] public section

open Finset

namespace HyperTours
namespace Join

variable {d b : ℕ}

/-- The vertical edges of a contact. -/
def verts (c : Contact d b) : Finset (Sym2 (Cube (d + b))) :=
  (univ.filter fun u => u ∈ c.2.1).image fun u => vert u c.1 c.2.2

/-- The horizontal edges of layer `y` not removed by the contacts `C0`. -/
def kept (M : Cube b → Finset (Sym2 (Cube d))) (C0 : Finset (Contact d b)) (y : Cube b) :
    Finset (Sym2 (Cube d)) :=
  (M y).filter fun e => ∀ c ∈ C0, ¬ (c.2.1 = e ∧ (c.1 = y ∨ c.2.2 = y))

/-- The factor after the switches of `C0`. -/
def state (M : Cube b → Finset (Sym2 (Cube d))) (C0 : Finset (Contact d b)) :
    Finset (Sym2 (Cube (d + b))) :=
  (univ.biUnion fun y => (kept M C0 y).image (inLayer y)) ∪ C0.biUnion verts

lemma inLayer_mk (y : Cube b) (u v : Cube d) :
    inLayer y s(u, v) = s(Fin.append u y, Fin.append v y) := rfl

lemma inLayer_inj {y y' : Cube b} {e e' : Sym2 (Cube d)} (he : ¬ e.IsDiag)
    (h : inLayer y e = inLayer y' e') : y = y' ∧ e = e' := by
  induction e using Sym2.ind with
  | _ u v =>
    induction e' using Sym2.ind with
    | _ u' v' =>
      rw [inLayer_mk, inLayer_mk, Sym2.eq_iff, append_inj, append_inj, append_inj,
        append_inj] at h
      rcases h with ⟨⟨h1, h2⟩, h3, -⟩ | ⟨⟨h1, h2⟩, h3, -⟩
      · exact ⟨h2, by rw [h1, h3]⟩
      · exact ⟨h2, by rw [h1, h3, Sym2.eq_swap]⟩

lemma inLayer_ne_vert {y : Cube b} {e : Sym2 (Cube d)} {w : Cube d} {s t : Cube b}
    (hst : s ≠ t) : inLayer y e ≠ vert w s t := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [inLayer_mk, vert, Ne, Sym2.eq_iff, append_inj, append_inj, append_inj, append_inj]
    rintro (⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩)
    · exact hst (h1.symm.trans h2)
    · exact hst (h2.symm.trans h1)

section

variable {M : Cube b → Finset (Sym2 (Cube d))} {C : Finset (Contact d b)}

/-- The union of the factors of the layers is a `2`-factor. -/
lemma state_empty_twoFactor (hM : ∀ y, IsTwoFactor (Q d) (M y)) :
    IsTwoFactor (Q (d + b)) (state M ∅) := by
  have hk : ∀ y, kept M ∅ y = M y := fun y => by simp [kept]
  have hs : state M ∅ = univ.biUnion fun y => (M y).image (inLayer y) := by
    simp [state, hk]
  rw [hs]
  refine ⟨fun e he => ?_, fun x => ?_⟩
  · simp only [mem_biUnion, mem_univ, true_and, mem_image] at he
    obtain ⟨y, e', he', rfl⟩ := he
    have := (hM y).1 e' he'
    induction e' using Sym2.ind with
    | _ u v => exact (adj_horizontal u v y).2 this
  · obtain ⟨u, y, rfl⟩ := exists_append x
    have h : ({e ∈ univ.biUnion fun y => (M y).image (inLayer y) |
          (Fin.append u y : Cube (d + b)) ∈ e} : Finset _)
        = ({e ∈ M y | u ∈ e} : Finset _).image (inLayer y) := by
      ext f
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨⟨y', e, he, rfl⟩, hm⟩
        obtain ⟨w, hw, hww⟩ := Sym2.mem_map.1 hm
        obtain ⟨rfl, rfl⟩ := append_inj.1 hww
        exact ⟨e, ⟨he, hw⟩, rfl⟩
      · rintro ⟨e, ⟨he, hu⟩, rfl⟩
        exact ⟨⟨y, e, he, rfl⟩, Sym2.mem_map.2 ⟨u, hu, rfl⟩⟩
    rw [h, card_image_of_injOn, (hM y).2 u]
    intro e he e' _ hee
    exact (inLayer_inj ((Q d).not_isDiag_of_mem_edgeSet ((hM y).1 e (mem_filter.1 he).1)) hee).2

variable (hM : ∀ y, IsTwoFactor (Q d) (M y) ∧ reservedBy C y ⊆ M y) (hC : ValidContacts M C)
include hM hC

lemma mem_reserved {c : Contact d b} (hc : c ∈ C) : c.2.1 ∈ reservedBy C c.2.2 :=
  mem_image.2 ⟨c, mem_filter.2 ⟨hc, rfl⟩, rfl⟩

lemma source_mem {c : Contact d b} (hc : c ∈ C) : c.2.1 ∈ M c.1 ∧ c.2.1 ∉ reservedBy C c.1 :=
  mem_sdiff.1 (hC.source c hc)

lemma target_mem {c : Contact d b} (hc : c ∈ C) : c.2.1 ∈ M c.2.2 :=
  (hM c.2.2).2 (mem_reserved hM hC hc)

/-- The switches, performed level by level from the bottom. -/
lemma exists_state (C0 : Finset (Contact d b)) (hsub : C0 ⊆ C) :
    IsTwoFactor (Q (d + b)) (state M C0) ∧
      (∀ x x', (gE (state M ∅)).Reachable x x' → (gE (state M C0)).Reachable x x') ∧
      ∀ c ∈ C0, ∀ u ∈ c.2.1,
        (gE (state M C0)).Reachable (Fin.append u c.1) (Fin.append u c.2.2) := by
  induction C0 using Finset.induction_on_max_value (fun c : Contact d b => level c.1) with
  | empty => exact ⟨state_empty_twoFactor fun y => (hM y).1, fun _ _ h => h, by simp⟩
  | insert c C0 hcn hmax ih =>
    have hc : c ∈ C := hsub (mem_insert_self _ _)
    have hsub0 : C0 ⊆ C := (subset_insert _ _).trans hsub
    obtain ⟨h2, hmono, hlink⟩ := ih hsub0
    have hsrc := source_mem hM hC hc
    have htgt := target_mem hM hC hc
    have hres := mem_reserved hM hC hc
    have hdown := hC.down c hc
    have hyz : c.1 ≠ c.2.2 := hdown.1.ne
    obtain ⟨y, e, z⟩ := c
    dsimp only at hsrc htgt hres hdown hyz hmax ⊢
    induction e using Sym2.ind with
    | _ a a' =>
    have haa : (Q d).Adj a a' := (hM y).1.1 _ hsrc.1
    have hdiag : ¬ (s(a, a') : Sym2 (Cube d)).IsDiag := (Q d).not_isDiag_of_mem_edgeSet haa
    -- the two edges which are switched are still there
    have keep_y : s(a, a') ∈ kept M C0 y := by
      refine mem_filter.2 ⟨hsrc.1, fun c' hc' h => ?_⟩
      obtain ⟨he, h1 | h1⟩ := h
      · have := hC.onePerCycle c' (hsub0 hc') _ hc h1 a a
          (by rw [he]; exact Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) .rfl
        exact hcn (this ▸ hc')
      · have := mem_reserved hM hC (hsub0 hc')
        rw [h1, he] at this
        exact hsrc.2 this
    have keep_z : s(a, a') ∈ kept M C0 z := by
      refine mem_filter.2 ⟨htgt, fun c' hc' h => ?_⟩
      obtain ⟨he, h1 | h1⟩ := h
      · have := (source_mem hM hC (hsub0 hc')).2
        rw [h1, he] at this
        exact this hres
      · have := hC.disjoint c' (hsub0 hc') _ hc h1 a
          (by rw [he]; exact Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact hcn (this ▸ hc')
    have mem_state : ∀ w, s(a, a') ∈ kept M C0 w → inLayer w s(a, a') ∈ state M C0 :=
      fun w h => mem_union_left _ (mem_biUnion.2 ⟨w, mem_univ _, mem_image_of_mem _ h⟩)
    -- the two cycles are different
    have sep : ¬ (gE (state M C0)).Reachable (Fin.append a y) (Fin.append a z) := by
      intro hr
      set S : Set (Cube (d + b)) := {x | ∃ u, x = Fin.append u y ∧ (gr (M y)).Reachable a u}
        with hS
      have closed : ∀ x x', x ∈ S → (gE (state M C0)).Adj x x' → x' ∈ S := by
        rintro x x' ⟨u, rfl, hu⟩ hadj
        obtain ⟨hmem, hne⟩ := gE_adj.1 hadj
        rcases mem_union.1 hmem with hm | hm
        · obtain ⟨w, -, hw⟩ := mem_biUnion.1 hm
          obtain ⟨f, hf, hfe⟩ := mem_image.1 hw
          have hfM := (mem_filter.1 hf).1
          have hx : (Fin.append u y : Cube (d + b)) ∈ inLayer w f := by
            rw [hfe]; exact Sym2.mem_mk_left _ _
          obtain ⟨u1, hu1, hu1'⟩ := Sym2.mem_map.1 hx
          obtain ⟨rfl, rfl⟩ := append_inj.1 hu1'
          obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 hu1
          rw [inLayer_mk] at hfe
          obtain rfl := Sym2.congr_right.1 hfe
          refine ⟨v, rfl, hu.trans (SimpleGraph.Adj.reachable ?_)⟩
          exact gE_adj.2 ⟨hfM, ((show (Q d).Adj u1 v from (hM w).1.1 _ hfM)).ne⟩
        · exfalso
          obtain ⟨c', hc', hv⟩ := mem_biUnion.1 hm
          obtain ⟨w, hw, hwe⟩ := mem_image.1 hv
          have hwm := (mem_filter.1 hw).2
          have hx : (Fin.append u y : Cube (d + b)) ∈ vert w c'.1 c'.2.2 := by
            rw [hwe]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.1 hx with h | h
          · obtain ⟨rfl, h1⟩ := append_inj.1 h
            have := hC.onePerCycle (y, s(a, a'), z) hc c' (hsub0 hc') h1 a u
              (Sym2.mem_mk_left _ _) hwm hu
            exact hcn (this ▸ hc')
          · obtain ⟨-, h1⟩ := append_inj.1 h
            have h3 := (hC.down c' (hsub0 hc')).2
            have h4 := hmax c' hc'
            rw [← h1] at h3
            omega
      have : (Fin.append a z : Cube (d + b)) ∈ S :=
        mem_of_reach closed hr ⟨a, rfl, .rfl⟩
      obtain ⟨u, hu, -⟩ := this
      exact hyz (append_inj.1 hu).2.symm
    have sw := switch h2 (a := Fin.append a y) (a' := Fin.append a' y)
      (b := Fin.append a z) (b' := Fin.append a' z)
      (by rw [← inLayer_mk]; exact mem_state y keep_y)
      (by rw [← inLayer_mk]; exact mem_state z keep_z)
      ((adj_vertical _ _ _).2 hdown.1) ((adj_vertical _ _ _).2 hdown.1) sep
    have hv : verts (y, s(a, a'), z)
        = {s(Fin.append a y, Fin.append a z), s(Fin.append a' y, Fin.append a' z)} := by
      have : (univ.filter fun u => u ∈ s(a, a')) = {a, a'} := by ext; simp
      unfold verts
      dsimp only
      rw [this, image_insert, image_singleton]
      rfl
    have hstate : state M (insert (y, s(a, a'), z) C0)
        = (state M C0 \ {s(Fin.append a y, Fin.append a' y), s(Fin.append a z, Fin.append a' z)})
          ∪ {s(Fin.append a y, Fin.append a z), s(Fin.append a' y, Fin.append a' z)} := by
      rw [← inLayer_mk, ← inLayer_mk, ← hv]
      have hk : ∀ w f, f ∈ kept M (insert (y, s(a, a'), z) C0) w ↔
          f ∈ kept M C0 w ∧ ¬ (s(a, a') = f ∧ (y = w ∨ z = w)) := by
        intro w f
        simp only [kept, mem_filter, forall_mem_insert]
        tauto
      ext f
      simp only [state, biUnion_insert, mem_union, mem_sdiff, mem_insert, mem_singleton,
        mem_biUnion, mem_univ, true_and, mem_image, not_or]
      constructor
      · rintro (⟨w, g, hg, rfl⟩ | hf | hf)
        · obtain ⟨hg1, hg2⟩ := (hk w g).1 hg
          have hgd : ¬ g.IsDiag :=
            (Q d).not_isDiag_of_mem_edgeSet ((hM w).1.1 g (mem_filter.1 hg1).1)
          refine Or.inl ⟨Or.inl ⟨w, g, hg1, rfl⟩, fun h => ?_, fun h => ?_⟩
          · obtain ⟨rfl, rfl⟩ := inLayer_inj hgd h
            exact hg2 ⟨rfl, Or.inl rfl⟩
          · obtain ⟨rfl, rfl⟩ := inLayer_inj hgd h
            exact hg2 ⟨rfl, Or.inr rfl⟩
        · exact Or.inr hf
        · exact Or.inl ⟨Or.inr hf, fun h => by
              obtain ⟨c', hc', hf'⟩ := hf
              obtain ⟨w, -, hw⟩ := mem_image.1 hf'
              exact inLayer_ne_vert (hC.down c' (hsub0 hc')).1.ne (hw.trans h).symm,
            fun h => by
              obtain ⟨c', hc', hf'⟩ := hf
              obtain ⟨w, -, hw⟩ := mem_image.1 hf'
              exact inLayer_ne_vert (hC.down c' (hsub0 hc')).1.ne (hw.trans h).symm⟩
      · rintro (⟨⟨w, g, hg, rfl⟩ | hf, h1, h2'⟩ | hf)
        · refine Or.inl ⟨w, g, (hk w g).2 ⟨hg, ?_⟩, rfl⟩
          rintro ⟨rfl, rfl | rfl⟩
          exacts [h1 rfl, h2' rfl]
        · exact Or.inr (Or.inr hf)
        · exact Or.inr (Or.inl hf)
    obtain ⟨sw1, sw2, sw3⟩ := sw
    rw [← hstate] at sw1 sw2 sw3
    refine ⟨sw1, fun x x' h => sw2 _ _ (hmono _ _ h), ?_⟩
    intro c' hc' u hu
    rcases mem_insert.1 hc' with rfl | hc'
    · dsimp only at hu ⊢
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact sw3
      · have hA : (gE (state M C0)).Reachable (Fin.append a y) (Fin.append u y) :=
          (gE_adj.2 ⟨by rw [← inLayer_mk]; exact mem_state y keep_y,
            fun h => haa.ne (append_inj.1 h).1⟩).reachable
        have hB : (gE (state M C0)).Reachable (Fin.append a z) (Fin.append u z) :=
          (gE_adj.2 ⟨by rw [← inLayer_mk]; exact mem_state z keep_z,
            fun h => haa.ne (append_inj.1 h).1⟩).reachable
        exact (sw2 _ _ hA).symm.trans (sw3.trans (sw2 _ _ hB))
    · exact sw2 _ _ (hlink c' hc' u hu)

end

theorem switching : Switching := by
  intro d b M C hM hC
  obtain ⟨h2, hmono, hlink⟩ := exists_state hM hC C subset_rfl
  refine ⟨state M C, h2, ?_, ?_⟩
  swap
  · intro f hf
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨y, -, hy⟩ := mem_biUnion.1 hf
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
      obtain ⟨hgM, hg'⟩ := mem_filter.1 hg
      refine mem_union_left _ (mem_biUnion.2 ⟨y, mem_univ _, mem_image_of_mem _
        (mem_sdiff.2 ⟨hgM, fun hr => ?_⟩)⟩)
      obtain ⟨c, hc, he⟩ := mem_image.1 hr
      obtain ⟨hcC, hcy⟩ := mem_filter.1 hc
      exact hg' c hcC ⟨he, Or.inr hcy⟩
    · exact mem_union_right _ hf
  · set G := gE (state M C) with hG
    let S := Σ y : Cube b, {K : (gr (M y)).ConnectedComponent //
      ∀ c ∈ C, c.1 = y → ∀ u, u ∈ c.2.1 → u ∉ K.supp}
    let F : S → G.ConnectedComponent := fun K => G.connectedComponentMk (Fin.append K.2.1.out K.1)
    -- the layers embed in the initial state
    have hlayer : ∀ (y : Cube b) (u v : Cube d), (gr (M y)).Reachable u v →
        G.Reachable (Fin.append u y) (Fin.append v y) := by
      intro y u v h
      refine hmono _ _ ?_
      obtain ⟨p⟩ := h
      induction p with
      | nil => exact .rfl
      | @cons u v w ha _ ih =>
        refine (SimpleGraph.Adj.reachable (gE_adj.2 ⟨?_, fun h => ha.ne (append_inj.1 h).1⟩)).trans ih
        refine mem_union_left _ (mem_biUnion.2 ⟨y, mem_univ _, mem_image.2 ⟨s(u, v), ?_, rfl⟩⟩)
        exact mem_filter.2 ⟨(gE_adj.1 ha).1, by simp⟩
    have main : ∀ n (y : Cube b), level y = n → ∀ u : Cube d,
        ∃ K : S, G.Reachable (Fin.append u y) (Fin.append K.2.1.out K.1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro y hy u
        set K := (gr (M y)).connectedComponentMk u with hK
        have hout : (gr (M y)).Reachable u K.out := by
          refine (SimpleGraph.ConnectedComponent.exact ?_).symm
          exact (Quot.out_eq K).trans hK
        by_cases h : ∀ c ∈ C, c.1 = y → ∀ w, w ∈ c.2.1 → w ∉ K.supp
        · exact ⟨⟨y, K, h⟩, hlayer y _ _ hout⟩
        · push Not at h
          obtain ⟨c, hc, hcy, w, hw, hwK⟩ := h
          have huw : (gr (M y)).Reachable u w :=
            (SimpleGraph.ConnectedComponent.exact (by rw [← hK]; exact hwK)).symm
          have hlev : level c.2.2 < n := by
            have := (hC.down c hc).2
            rw [hcy] at this; omega
          obtain ⟨K', hK'⟩ := ih _ hlev c.2.2 rfl w
          have hcl := hlink c hc w hw
          rw [hcy] at hcl
          exact ⟨K', (hlayer y _ _ huw).trans (hcl.trans hK')⟩
    have hsurj : Function.Surjective F := by
      intro L
      induction L using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        obtain ⟨u, y, rfl⟩ := exists_append x
        obtain ⟨K, hK⟩ := main _ y rfl u
        exact ⟨K, SimpleGraph.ConnectedComponent.sound hK.symm⟩
    have := Nat.card_le_card_of_surjective F hsurj
    rw [Nat.card_sigma] at this
    exact this

end Join
end HyperTours
