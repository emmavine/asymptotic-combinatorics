module

public import RuskeySavage.Grid.Extremes.LocalArgument

@[expose] public section

/-!
# The lemma on extreme ranks: path components closed by a chord of `𝓑`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Extremes

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} (X : Ctx n)

/-- A chord `uv` of `𝓑`, with `u` even and `v` odd. -/
structure Chord (u v : V n) : Prop where
  free : s(u, v) ∈ freeE X.M
  ends : PathEnds X.F u v
  bb : s(u, v) ∈ wsupp (fun e => X.B e + movedW X.M X.k X.f e)
  even : IsEvenV u
  odd : ¬ IsEvenV v
  clean : CleanComp X.M X.G X.k u

variable {X} {u v : V n}

/-- A vertex of the component other than the two ends has degree two. -/
lemma Chord.deg_two (h : Chord X u v) {x : V n} (hx : Reach X.F u x) (hu : x ≠ u) (hv : x ≠ v) :
    deg X.F x = 2 := by
  classical
  obtain ⟨huv, hdu, hdv, hr⟩ := h.ends
  have hsum := comp_rr_le X.loopless X.deg_F_le u
  have hsub : ({u, v, x} : Finset (V n)) ⊆ univ.filter (fun y => Reach X.F u y) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hy with rfl | rfl | rfl
    exacts [Reachable.refl _, hr, hx]
  have h3 := (sum_le_sum_of_subset (f := fun y => ForestPieces.rr X.F y) hsub).trans hsum
  rw [sum_insert (by simp [huv, hu.symm]), sum_pair hv.symm] at h3
  have := X.deg_F_le x
  unfold ForestPieces.rr at h3
  omega

/-- A vertex of the component other than the two ends, and covered, carries an edge of `G`. -/
lemma Chord.deg_G (h : Chord X u v) {x : V n} (hx : Reach X.F u x) (hu : x ≠ u) (hv : x ≠ v) :
    deg X.G x ≠ 0 := by
  have h1 := h.deg_two hx hu hv
  have h2 := X.deg_F x
  have h3 := X.M_deg x
  omega

/-- A covered end of the path carries no edge of `G`. -/
lemma Chord.end_G (h : Chord X u v) {x : V n} (hx : x = u ∨ x = v) (hc : x ∉ holes X.M) :
    deg X.G x = 0 := by
  have h1 : deg X.F x = 1 := by
    rcases hx with rfl | rfl
    exacts [h.ends.2.1, h.ends.2.2.1]
  have h2 := X.deg_F x
  rw [X.hole_iff] at hc
  omega

/-- A double hole of the component. -/
lemma Chord.double (h : Chord X u v) {x : V n} (hx : Reach X.F u x) (hu : x ≠ u) (hv : x ≠ v)
    (hh : x ∈ holes X.M) : DoubleHole X.M X.G x := by
  refine ⟨hh, ?_⟩
  have h1 := h.deg_two hx hu hv
  have h2 := X.deg_F x
  rw [X.hole_iff] at hh
  omega

/-- The passage by the chord: from the partner `p` of `u` to the partner `q` of `v` the rank
does not go down, and it is kept only through level prescriptions. -/
lemma Chord.rank (h : Chord X u v) {p q : V n} (hp : s(u, p) ∈ X.M) (hq : s(v, q) ∈ X.M) :
    X.k p ≤ X.k q ∧
      (X.k p = X.k q → p ∈ levelEnds X.M X.k ∧ q ∈ levelEnds X.M X.k) := by
  have hv : Reach X.F u v := h.ends.2.2.2
  have hpu : X.k p ≤ X.k u := X.clean_ge h.clean (Reachable.refl _) hp h.even
  have hvq : X.k v ≤ X.k q := X.clean_le h.clean hv hq h.odd
  have hp' : s(p, u) ∈ X.M := by rwa [Sym2.eq_swap]
  have hq' : s(q, v) ∈ X.M := by rwa [Sym2.eq_swap]
  have hucov := X.not_hole_of_mem hp
  have hvcov := X.not_hole_of_mem hq
  have hbb := mem_supp.1 h.bb
  by_cases hB : X.B s(u, v) = 0
  · rw [hB, zero_add] at hbb
    unfold movedW at hbb
    by_cases hm : IsMoved X.M X.k s(u, v)
    swap
    · rw [if_neg hm] at hbb
      exact absurd rfl hbb
    rw [if_pos hm] at hbb
    have huv := X.rank_eq_of_f h.free hbb
    have hlev : u ∈ levelEnds X.M X.k ∧ v ∈ levelEnds X.M X.k := by
      obtain ⟨a, b, hab, ha, hb⟩ := hm
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb.resolve_right hvcov⟩
      · exact ⟨hb.resolve_right hucov, ha⟩
    have e1 := X.rank_of_level hp hlev.1
    have e2 := X.rank_of_level hq hlev.2
    have e : X.k p = X.k q := by rw [← e1, huv, e2]
    exact ⟨e.le, fun _ => ⟨(X.level_both hp e1).2, (X.level_both hq e2).2⟩⟩
  · obtain ⟨u', hu', hku⟩ : ∃ u', IsStar X.M X.Sat u u' ∧
        X.k p + nuAt X.M X.Sat u ≤ X.k u' + nuAt X.M X.Sat u ∧
        X.k u' ≤ X.k u := by
      by_cases hs : u ∈ X.Sat
      · exact ⟨u, by simp [IsStar, hs], by linarith, le_rfl⟩
      · exact ⟨p, by simp only [IsStar, mem_union, hucov, hs, or_self, if_false]; exact hp,
          le_rfl, hpu⟩
    obtain ⟨v', hv', hkv, hkv'⟩ : ∃ v', IsStar X.M X.Sat v v' ∧ X.k v' ≤ X.k q ∧
        X.k v ≤ X.k v' := by
      by_cases hs : v ∈ X.Sat
      · exact ⟨v, by simp [IsStar, hs], hvq, le_rfl⟩
      · exact ⟨q, by simp only [IsStar, mem_union, hvcov, hs, or_self, if_false]; exact hq,
          le_rfl, hvq⟩
    have hr := X.data.rank_B u v u' v' hB h.even h.odd hu' hv'
    have hnu : ∀ x, x ∉ holes X.M → 0 ≤ nuAt X.M X.Sat x ∧
        (nuAt X.M X.Sat x = 0 → x ∈ X.Sat) := by
      intro x hx
      unfold nuAt
      split_ifs with hs
      · exact ⟨le_rfl, fun _ => (mem_union.1 hs).resolve_left hx⟩
      · exact ⟨zero_le_one, fun h => absurd h one_ne_zero⟩
    obtain ⟨hn1, hz1⟩ := hnu u hucov
    obtain ⟨hn2, hz2⟩ := hnu v hvcov
    have hpu' : X.k p ≤ X.k u' := by linarith [hku.1]
    refine ⟨by linarith, fun e => ?_⟩
    have h0u : nuAt X.M X.Sat u = 0 := by linarith
    have h0v : nuAt X.M X.Sat v = 0 := by linarith
    have hu'' : u' = u := by
      have := hu'
      rwa [IsStar, if_pos (mem_union_right _ (hz1 h0u))] at this
    have hv'' : v' = v := by
      have := hv'
      rwa [IsStar, if_pos (mem_union_right _ (hz2 h0v))] at this
    rw [hu''] at hr hpu'
    rw [hv''] at hr
    have e1 : X.k p = X.k u := by linarith
    have e2 : X.k v = X.k q := by linarith
    exact ⟨(X.level_both hp' e1).1, (X.level_both hq' e2.symm).1⟩

/-- The partner `q` of a covered end of the chord carries an edge of `G`. -/
lemma Chord.partner_v (h : Chord X u v) {q : V n} (hq : s(v, q) ∈ X.M) :
    IsEvenV q ∧ Reach X.F u q ∧ deg X.G q ≠ 0 := by
  have hp := X.M_parity hq
  have hqe : IsEvenV q := by
    have := h.odd
    tauto
  have hqu : q ≠ u := by
    rintro rfl
    exact (mem_freeE.1 h.free).2 (by rwa [Sym2.eq_swap])
  have hqv : q ≠ v := fun e => h.odd (e ▸ hqe)
  have hr := X.reach_M h.ends.2.2.2 hq
  exact ⟨hqe, hr, h.deg_G hr hqu hqv⟩

lemma Chord.partner_u (h : Chord X u v) {p : V n} (hp : s(u, p) ∈ X.M) :
    ¬ IsEvenV p ∧ Reach X.F u p ∧ deg X.G p ≠ 0 := by
  have hpo : ¬ IsEvenV p := (X.M_parity hp).1 h.even
  have hpu : p ≠ u := fun e => hpo (e ▸ h.even)
  have hpv : p ≠ v := by
    rintro rfl
    exact (mem_freeE.1 h.free).2 hp
  have hr := X.reach_M (Reachable.refl u) hp
  exact ⟨hpo, hr, h.deg_G hr hpu hpv⟩

lemma Chord.step_top (h : Chord X u v) (hv : v ∉ holes X.M) :
    Step X IsEvenV X.k (Reach X.F u) := by
  intro b hb hr hbG hcov
  obtain ⟨c, hbc⟩ := X.exists_partner hcov
  have hcb : s(c, b) ∈ X.M := by rwa [Sym2.eq_swap]
  have hp := X.M_parity hbc
  have hce : IsEvenV c := by tauto
  by_cases hcu : c = u
  · subst hcu
    obtain ⟨q, hq⟩ := X.exists_partner hv
    obtain ⟨hqe, hqr, hqG⟩ := h.partner_v hq
    obtain ⟨hle, heq⟩ := h.rank hcb hq
    exact ⟨q, hqe, hqr, hqG, hle, fun e => heq e.symm⟩
  · have hcv : c ≠ v := fun e => h.odd (e ▸ hce)
    have hcr := X.reach_M hr hbc
    exact ⟨c, hce, hcr, h.deg_G hcr hcu hcv, X.clean_le h.clean hr hbc hb,
      fun e => X.level_both hbc e.symm⟩

lemma Chord.step_bottom (h : Chord X u v) (hu : u ∉ holes X.M) :
    Step X (fun v => ¬ IsEvenV v) (fun v => -X.k v) (Reach X.F u) := by
  refine step_neg X fun a ha hr haG hcov => ?_
  obtain ⟨c, hac⟩ := X.exists_partner hcov
  have hca : s(c, a) ∈ X.M := by rwa [Sym2.eq_swap]
  have hco : ¬ IsEvenV c := (X.M_parity hac).1 ha
  by_cases hcv : c = v
  · subst hcv
    obtain ⟨p, hp⟩ := X.exists_partner hu
    obtain ⟨hpo, hpr, hpG⟩ := h.partner_u hp
    obtain ⟨hle, heq⟩ := h.rank hp hca
    exact ⟨p, hpo, hpr, hpG, hle, fun e => (heq e).symm⟩
  · have hcu : c ≠ u := fun e => hco (e ▸ h.even)
    have hcr := X.reach_M hr hac
    exact ⟨c, hco, hcr, h.deg_G hcr hcu hcv, X.clean_ge h.clean hr hac ha,
      fun e => X.level_both hac e.symm⟩

/-- `v` covered: the maximum is strictly larger than `k v`, at a double odd hole. -/
lemma Chord.top (h : Chord X u v) (hv : v ∉ holes X.M) {g : Sym2 (V n)}
    (hg : TopEdge X.F X.G X.k u g) :
    (∀ w ∈ g, X.k v < X.k w) ∧ ∃ x ∈ g, ¬ IsEvenV x ∧ DoubleHole X.M X.G x := by
  have hstep := h.step_top hv
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := X.exists_partner hv
    obtain ⟨hqe, hqr, hqG⟩ := h.partner_v hq
    have hvq : X.k v ≤ X.k q := X.clean_le h.clean h.ends.2.2.2 hq h.odd
    have hqw : X.k q ≤ X.k w := top_max X hg hw hqr hqG
    by_contra hlt
    rw [not_lt] at hlt
    have e : X.k v = X.k q := le_antisymm hvq (hqw.trans hlt)
    obtain ⟨d, hqd⟩ := X.exists_G hqG
    have hdq : s(d, q) ∈ X.G := by rwa [Sym2.eq_swap]
    have hdo : ¬ IsEvenV d := (X.G_parity hqd).1 hqe
    have hdh : d ∈ holes X.M := by
      refine max_hole X hstep hdo (X.reach_G hqr hqd) (X.deg_G_ne hdq) fun x hx hG => ?_
      have h1 : X.k x ≤ X.k w := top_max X hg hw hx hG
      have h2 : X.k d = X.k q := X.G_rank hdq
      linarith
    exact (X.G_level hqd (X.level_both hq e).2).2 hdh
  · obtain ⟨x, hm, hp, hh, hr, hG⟩ := top_hole X hstep hg
    have hxu : x ≠ u := fun e => hp (e ▸ h.even)
    have hxv : x ≠ v := fun e => hv (e ▸ hh)
    exact ⟨x, hm, hp, h.double hr hxu hxv hh⟩

/-- `u` covered: symmetric statement for the minimum. -/
lemma Chord.bottom (h : Chord X u v) (hu : u ∉ holes X.M) {g : Sym2 (V n)}
    (hg : BottomEdge X.F X.G X.k u g) :
    (∀ w ∈ g, X.k w < X.k u) ∧ ∃ x ∈ g, IsEvenV x ∧ DoubleHole X.M X.G x := by
  have hstep := h.step_bottom hu
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := X.exists_partner hu
    obtain ⟨hpo, hpr, hpG⟩ := h.partner_u hp
    have hpu : X.k p ≤ X.k u := X.clean_ge h.clean (Reachable.refl _) hp h.even
    have hwp : X.k w ≤ X.k p := bottom_min X hg hw hpr hpG
    by_contra hlt
    rw [not_lt] at hlt
    have e : X.k u = X.k p := le_antisymm (hlt.trans hwp) hpu
    obtain ⟨d, hpd⟩ := X.exists_G hpG
    have hdp : s(d, p) ∈ X.G := by rwa [Sym2.eq_swap]
    have hde : IsEvenV d := by
      have := X.G_parity hdp
      tauto
    have hdh : d ∈ holes X.M := by
      refine min_hole X hstep hde (X.reach_G hpr hpd) (X.deg_G_ne hdp) fun x hx hG => ?_
      have h1 : X.k w ≤ X.k x := bottom_min X hg hw hx hG
      have h2 : X.k d = X.k p := X.G_rank hdp
      linarith
    exact (X.G_level hpd (X.level_both hp e).2).2 hdh
  · obtain ⟨x, hm, hp, hh, hr, hG⟩ := bottom_hole X hstep hg
    have hxu : x ≠ u := fun e => hu (e ▸ hh)
    have hxv : x ≠ v := fun e => h.odd (e ▸ hp)
    exact ⟨x, hm, hp, h.double hr hxu hxv hh⟩

end Combined.Extremes
