module

public import RuskeySavage.Basic.Forests

@[expose] public section

/-!
# The marking proposition, geometry: positions along the paths of a linear forest

`exists_layout`: every component of a linear forest is laid out on consecutive integers.
`exists_windows`: a family of sets of exactly `L` edges of `F`, each edge lying in at most `L` of them, such
that every component of a subgraph with at least `L` edges of `F` contains a whole member of the family.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set of neighbours is at most as large as the degree. -/
lemma card_nbrs_le {H : Finset (Sym2 α)} {z : α} {N : Finset α} (h : ∀ w ∈ N, s(z, w) ∈ H) :
    N.card ≤ deg H z :=
  card_le_card_of_injOn (fun w => s(z, w))
    (fun w hw => mem_coe.2 (mem_filter.2 ⟨h w hw, Sym2.mem_mk_left _ _⟩))
    fun _ _ _ _ h => Sym2.congr_right.1 h

lemma adj_edgeGraph {H : Finset (Sym2 α)} (hl : IsLoopless H) {u v : α} :
    (edgeGraph H).Adj u v ↔ s(u, v) ∈ H := by
  rw [edgeGraph, fromEdgeSet_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, fun huv => hl _ h (Sym2.mk_isDiag_iff.2 huv)⟩⟩

/-- **Layout.** Adjacent vertices are at consecutive positions, and a component has at most one vertex at each
position. -/
theorem exists_layout {H : Finset (Sym2 α)} (hH : IsLinearForest H) :
    ∃ π : α → ℕ, (∀ u v, s(u, v) ∈ H → π u + 1 = π v ∨ π v + 1 = π u) ∧
      ∀ u v, Reach H u v → π u = π v → u = v := by
  classical
  obtain ⟨hl, h2, -⟩ := id hH
  set G := edgeGraph H with hG
  -- an end in each component
  have hend : ∀ c : G.ConnectedComponent, ∃ y, G.connectedComponentMk y = c ∧ deg H y ≤ 1 := by
    intro c
    induction c using ConnectedComponent.ind with
    | h x =>
      have h3 := ForestPieces.comp_sum hH x
      obtain ⟨y, hy, hy0⟩ := exists_ne_zero_of_sum_ne_zero (h3.trans_ne two_ne_zero)
      refine ⟨y, (ConnectedComponent.sound (mem_filter.1 hy).2).symm, ?_⟩
      unfold ForestPieces.rr at hy0; omega
  choose a ha ha1 using hend
  set r : α → α := fun v => a (G.connectedComponentMk v) with hr
  have hrr : ∀ v, G.Reachable (r v) v := fun v => ConnectedComponent.exact (ha _)
  have hrc : ∀ u v, G.Reachable u v → r u = r v := fun u v h => by
    simp only [hr]; rw [ConnectedComponent.sound h]
  -- a predecessor
  have hpred : ∀ b x k, G.Reachable b x → G.dist b x = k + 1 →
      ∃ z, s(z, x) ∈ H ∧ G.Reachable b z ∧ G.dist b z = k := by
    intro b x k hbx hd
    obtain ⟨p, hp⟩ := hbx.exists_walk_length_eq_dist
    rw [hd] at hp
    have hpr : p.reverse.length = k + 1 := by rw [Walk.length_reverse, hp]
    cases hq : p.reverse with
    | nil => rw [hq] at hpr; simp at hpr
    | @cons _ z _ hadj q =>
      rw [hq, Walk.length_cons] at hpr
      have hzH : s(z, x) ∈ H := (adj_edgeGraph hl).1 hadj.symm
      have h3 : G.dist b z ≤ k := by
        have := dist_le q.reverse
        rw [Walk.length_reverse] at this; omega
      have h4 : G.dist b x ≤ G.dist b z + 1 := by
        obtain ⟨p', hp'⟩ := (q.reverse.reachable).exists_walk_length_eq_dist
        have := dist_le (p'.concat hadj.symm)
        rw [Walk.length_concat, hp'] at this; exact this
      exact ⟨z, hzH, q.reverse.reachable, by omega⟩
  -- one vertex at each distance from an end
  have huniq : ∀ b, deg H b ≤ 1 → ∀ k x y, G.Reachable b x → G.Reachable b y → G.dist b x = k →
      G.dist b y = k → x = y := by
    intro b hb k
    induction k with
    | zero =>
      intro x y hx hy h3 h4
      rw [← (hx.dist_eq_zero_iff).1 h3, ← (hy.dist_eq_zero_iff).1 h4]
    | succ k ih =>
      intro x y hx hy h3 h4
      obtain ⟨z, hz, hbz, hzd⟩ := hpred b x k hx h3
      obtain ⟨z', hz', hbz', hzd'⟩ := hpred b y k hy h4
      obtain rfl := ih z z' hbz hbz' hzd hzd'
      by_contra hxy
      cases k with
      | zero =>
        obtain rfl := (hbz.dist_eq_zero_iff).1 hzd
        have := card_nbrs_le (H := H) (z := b) (N := {x, y}) (by simp [hz, hz'])
        rw [card_pair hxy] at this; omega
      | succ k =>
        obtain ⟨w, hw, -, hwd⟩ := hpred b z k hbz hzd
        have hwx : w ≠ x := by rintro rfl; omega
        have hwy : w ≠ y := by rintro rfl; omega
        have := card_nbrs_le (H := H) (z := z) (N := {w, x, y}) (by
          simp only [mem_insert, mem_singleton]
          rintro u (rfl | rfl | rfl)
          exacts [by rw [Sym2.eq_swap]; exact hw, hz, hz'])
        rw [card_insert_of_notMem (by simp [hwx, hwy]), card_pair hxy] at this
        have := h2 z; omega
  refine ⟨fun v => G.dist (r v) v, fun u v he => ?_, fun u v huv hd => ?_⟩
  · have hadj : G.Adj u v := (adj_edgeGraph hl).2 he
    have hru := hrc u v hadj.reachable
    have step : ∀ x y, G.Adj x y → r x = r y → G.dist (r y) y ≤ G.dist (r x) x + 1 := by
      intro x y hxy hrxy
      obtain ⟨p', hp'⟩ := (hrr x).exists_walk_length_eq_dist
      have := dist_le (p'.concat hxy)
      rw [Walk.length_concat, hp'] at this
      rw [← hrxy]; exact this
    have s1 := step u v hadj hru
    have s2 := step v u hadj.symm hru.symm
    have s3 : G.dist (r u) u ≠ G.dist (r v) v := fun h => by
      rw [← hru] at h
      exact hadj.ne (huniq (r u) (ha1 _) _ u v (hrr u) (hru ▸ hrr v) h rfl)
    simp only
    omega
  · have hru := hrc u v huv
    simp only at hd
    rw [← hru] at hd
    exact huniq (r u) (ha1 _) _ u v (hrr u) (hru ▸ hrr v) hd rfl

/-! ## Initial segments of a finite set of integers -/

/-- The elements whose rank is at most `L` are exactly `L` if there are at least `L` elements. -/
lemma card_rank_le {β : Type*} [DecidableEq β] (C : Finset β) (l : β → ℕ) (hl : Set.InjOn l C) {L : ℕ}
    (hL : L ≤ C.card) :
    (C.filter fun g => (C.filter fun g' => l g' ≤ l g).card ≤ L).card = L := by
  set r : β → ℕ := fun g => (C.filter fun g' => l g' ≤ l g).card with hr
  have hmono : ∀ g ∈ C, ∀ g' ∈ C, l g < l g' → r g < r g' := fun g hg g' hg' h => by
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, h2.trans h.le⟩
    · have := (mem_filter.1 (hsub (mem_filter.2 ⟨hg', le_rfl⟩))).2
      omega
  have hinj : Set.InjOn r C := fun g hg g' hg' h => by
    refine hl hg hg' ?_
    rcases lt_trichotomy (l g) (l g') with h1 | h1 | h1
    · have := hmono g hg g' hg' h1; omega
    · exact h1
    · have := hmono g' hg' g hg h1; omega
  have himg : C.image r = Icc 1 C.card := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
      exact mem_Icc.2 ⟨card_pos.2 ⟨g, mem_filter.2 ⟨hg, le_rfl⟩⟩, card_filter_le _ _⟩
    · rw [card_image_of_injOn hinj, Nat.card_Icc]; omega
  have h1 : (C.filter fun g => r g ≤ L).image r = Icc 1 L := by
    ext x
    rw [mem_image, mem_Icc]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨hg, h2⟩ := mem_filter.1 hg
      have : r g ∈ Icc 1 C.card := himg ▸ mem_image_of_mem r hg
      exact ⟨(mem_Icc.1 this).1, h2⟩
    · rintro ⟨h2, h3⟩
      have : x ∈ C.image r := himg ▸ mem_Icc.2 ⟨h2, h3.trans hL⟩
      obtain ⟨g, hg, rfl⟩ := mem_image.1 this
      exact ⟨g, mem_filter.2 ⟨hg, h3⟩, rfl⟩
  have h2 := card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset (fun g => r g ≤ L) C)))
  rw [h1, Nat.card_Icc] at h2
  change (C.filter fun g => r g ≤ L).card = L
  omega

/-! ## Windows -/

open Classical in
/-- **Windows of `L` consecutive edges of `F`.** -/
theorem exists_windows {H F : Finset (Sym2 α)} (hH : IsLinearForest H) (hF : F ⊆ H) {L : ℕ}
    (hL : 1 ≤ L) :
    ∃ 𝒲 : Finset (Finset (Sym2 α)), (∀ S ∈ 𝒲, S ⊆ F ∧ S.card = L) ∧
      (∀ g, (𝒲.filter fun S => g ∈ S).card ≤ L) ∧
      ∀ H' ⊆ H, ∀ u, L ≤ ((F ∩ H').filter fun g => InComp H' u g).card → ∃ S ∈ 𝒲, S ⊆ H' := by
  have hl := hH.1
  obtain ⟨π, hπ1, hπ2⟩ := exists_layout hH
  -- lower end of an edge
  have hlow : ∀ g, ∃ x y, g ∈ H → g = s(x, y) ∧ π x + 1 = π y := fun g => by
    induction g using Sym2.ind with
    | h x y =>
      by_cases hg : s(x, y) ∈ H
      · rcases hπ1 x y hg with h | h
        · exact ⟨x, y, fun _ => ⟨rfl, h⟩⟩
        · exact ⟨y, x, fun _ => ⟨Sym2.eq_swap, h⟩⟩
      · exact ⟨x, y, fun h => absurd h hg⟩
  choose lo hi hlohi using hlow
  have hg : ∀ g ∈ H, g = s(lo g, hi g) := fun g h => (hlohi g h).1
  have hlh : ∀ g ∈ H, π (lo g) + 1 = π (hi g) := fun g h => (hlohi g h).2
  have hgF : ∀ g ∈ F, s(lo g, hi g) ∈ H := fun g h => by rw [← hg g (hF h)]; exact hF h
  -- same component, lower ends
  let C : Sym2 α → Finset (Sym2 α) := fun g₀ =>
    F.filter fun g => Reach H (lo g₀) (lo g) ∧ π (lo g₀) ≤ π (lo g)
  have hCinj : ∀ g₀, Set.InjOn (fun g => π (lo g)) (C g₀) := fun g₀ g h g' h' he => by
    obtain ⟨h1, h2, -⟩ := mem_filter.1 (mem_coe.1 h)
    obtain ⟨h1', h2', -⟩ := mem_filter.1 (mem_coe.1 h')
    have e1 : lo g = lo g' := hπ2 _ _ ((Reach.symm' h2).trans' h2') he
    have e2 : hi g = hi g' := by
      refine hπ2 _ _ ?_ ?_
      · refine (Reach.symm' (reach_of_mem hl (hgF g h1) (Sym2.mem_mk_left _ _)
          (Sym2.mem_mk_right _ _))).trans' ?_
        rw [e1]
        exact reach_of_mem hl (hgF g' h1') (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      · rw [← hlh g (hF h1), ← hlh g' (hF h1'), e1]
    rw [hg g (hF h1), hg g' (hF h1'), e1, e2]
  let S : Sym2 α → Finset (Sym2 α) := fun g₀ => (C g₀).filter fun g =>
    ((C g₀).filter fun g' => π (lo g') ≤ π (lo g)).card ≤ L
  refine ⟨(F.image S).filter fun s => s.card = L, fun s hs => ?_, fun g => ?_, fun H' hH' u hu => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨g₀, -, rfl⟩ := mem_image.1 h1
    exact ⟨(filter_subset _ _).trans (filter_subset _ _), h2⟩
  · -- starts of the windows that contain `g`
    set A := F.filter fun g₀ => g ∈ S g₀ with hA
    have h1 : (((F.image S).filter fun s => s.card = L).filter fun s => g ∈ s) ⊆ A.image S := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      obtain ⟨g₀, h3, rfl⟩ := mem_image.1 (mem_filter.1 h1).1
      exact mem_image_of_mem S (mem_filter.2 ⟨h3, h2⟩)
    refine (card_le_card h1).trans (card_image_le.trans ?_)
    rcases A.eq_empty_or_nonempty with hAe | hAe
    · rw [hAe, card_empty]; omega
    obtain ⟨m, hm, hmin⟩ := exists_min_image A (fun g₀ => π (lo g₀)) hAe
    obtain ⟨hmF, hmS⟩ := mem_filter.1 hm
    obtain ⟨hgC, hgL⟩ := mem_filter.1 hmS
    refine (card_le_card fun g₀ h₀ => ?_).trans hgL
    obtain ⟨h₀F, h₀S⟩ := mem_filter.1 h₀
    have h2 := (mem_filter.1 (mem_filter.1 h₀S).1).2
    have h3 := (mem_filter.1 hgC).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨h₀F, h3.1.trans' (Reach.symm' h2.1), hmin g₀ h₀⟩, h2.2⟩
  · set G := (F ∩ H').filter fun g => InComp H' u g with hG
    have hl' : IsLoopless H' := hl.mono hH'
    have hmonoR : ∀ x y, Reach H' x y → Reach H x y := fun x y h =>
      Reachable.mono (fromEdgeSet_mono (by exact_mod_cast hH')) h
    have hGne : G.Nonempty := card_pos.1 (by omega)
    -- the ends of the edges of `G` are in the component of `u` in `H'`
    have hGr : ∀ g ∈ G, g ∈ F ∧ Reach H' u (lo g) ∧ Reach H' u (hi g) := fun g h => by
      obtain ⟨h1, v, hv, hr⟩ := mem_filter.1 h
      obtain ⟨h1, h2⟩ := mem_inter.1 h1
      have e := hg g (hH' h2)
      have e1 : lo g ∈ g := by
        have h3 : lo g ∈ s(lo g, hi g) := Sym2.mem_mk_left _ _
        rwa [← e] at h3
      have e2 : hi g ∈ g := by
        have h3 : hi g ∈ s(lo g, hi g) := Sym2.mem_mk_right _ _
        rwa [← e] at h3
      exact ⟨h1, hr.trans' (reach_of_mem hl' h2 hv e1), hr.trans' (reach_of_mem hl' h2 hv e2)⟩
    obtain ⟨g₀, hg₀, hmin⟩ := exists_min_image G (fun g => π (lo g)) hGne
    obtain ⟨g₁, hg₁, hmax⟩ := exists_max_image G (fun g => π (lo g)) hGne
    have hGC : G ⊆ C g₀ := fun g h => mem_filter.2 ⟨(hGr g h).1,
      (Reach.symm' (hmonoR _ _ (hGr g₀ hg₀).2.1)).trans' (hmonoR _ _ (hGr g h).2.1), hmin g h⟩
    refine ⟨S g₀, mem_filter.2 ⟨mem_image_of_mem S (hGr g₀ hg₀).1,
      card_rank_le (C g₀) (fun g => π (lo g)) (hCinj g₀) (hu.trans (card_le_card hGC))⟩, fun g h => ?_⟩
    obtain ⟨hgC, hgL⟩ := mem_filter.1 h
    obtain ⟨hgF', hgr, hge⟩ := mem_filter.1 hgC
    have hle : π (lo g) ≤ π (lo g₁) := by
      by_contra hcon
      push Not at hcon
      have h1 : insert g G ⊆ (C g₀).filter fun g' => π (lo g') ≤ π (lo g) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨hgC, le_rfl⟩
        · exact mem_filter.2 ⟨hGC hx, ((hmax x hx).trans hcon.le)⟩
      have h2 : g ∉ G := fun hx => by have := hmax g hx; omega
      have h3 := card_le_card h1
      rw [card_insert_of_notMem h2] at h3
      omega
    -- a walk of `H'` from the first to the last edge crosses the position of `g`
    have hw : Reach H' (lo g₀) (hi g₁) := (Reach.symm' (hGr g₀ hg₀).2.1).trans' (hGr g₁ hg₁).2.2
    obtain ⟨p⟩ := id hw
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart {x | π x ≤ π (lo g)} hge (by
      have := hlh g₁ (hF (hGr g₁ hg₁).1)
      simp only [Set.mem_setOf_eq]; omega)
    simp only [Set.mem_setOf_eq, not_le] at hd1 hd2
    have hdH : s(d.fst, d.snd) ∈ H' := (adj_edgeGraph hl').1 d.adj
    have hdpos := hπ1 _ _ (hH' hdH)
    have hdr : Reach H' (lo g₀) d.fst := ⟨p.takeUntil _ (p.dart_fst_mem_support_of_mem_darts hd)⟩
    have e1 : d.fst = lo g := hπ2 _ _ ((Reach.symm' (hmonoR _ _ hdr)).trans' hgr) (by omega)
    have e2 : d.snd = hi g := by
      refine hπ2 _ _ ?_ ?_
      · refine (Reach.symm' (reach_of_mem hl (hH' hdH) (Sym2.mem_mk_left _ _)
          (Sym2.mem_mk_right _ _))).trans' ?_
        rw [e1]
        exact reach_of_mem hl (hgF g hgF') (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      · have := hlh g (hF hgF'); omega
    rw [hg g (hF hgF'), ← e1, ← e2]
    exact hdH

end Combined.Proofs.Mk
