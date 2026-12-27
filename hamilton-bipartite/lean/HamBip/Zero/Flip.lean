module

public import HamBip.Zero.Count

/-!
# One path reversed

`flip`: for a symmetric matrix `A` and weights `x` of the vertices, let `w(E) = ∏ x_v A_vw` over the arcs `v → w` of `E`. The sum of
`x_a w(E)` over the pairs `(E, b)`, where the path of the start `b` ends at `a`, is invariant when this path is reversed. The product of
`x` over the vertices of the path does not change.
-/

@[expose] public section

namespace HamBip.Zero

open Finset
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical

noncomputable section

section general
variable {N : ℕ} {E : Finset (Fin N × Fin N)} {b : Fin N}

/-! ## A potential -/

theorem exists_pot : ∀ (k : ℕ) (E : Finset (Fin N × Fin N)), E.card = k → E ∈ acArcs → ∃ h : Fin N → ℕ, ∀ v w, (v, w) ∈ E → h w < h v := by
  intro k
  induction k with
  | zero => intro E hE _; exact ⟨fun _ => 0, fun v w h => by rw [card_eq_zero.1 hE] at h; exact absurd h (notMem_empty _)⟩
  | succ k ih =>
    intro E hE hac
    obtain ⟨⟨a, b⟩, hq⟩ := card_pos.1 (by omega : 0 < E.card)
    have p := (mem_acArcs.1 hac).1
    have hac' := acArcs_mono hac (erase_subset (a, b) E)
    have he := en_spec hac'
    obtain ⟨h, hh⟩ := ih (E.erase (a, b)) (by rw [card_erase_of_mem hq, hE]; rfl) hac'
    have ha : ∀ w, (a, w) ∉ E.erase (a, b) := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hw
      exact h1 (p.2.1 (mem_coe.2 h2) (mem_coe.2 hq) rfl)
    have hb : ∀ v, (v, b) ∉ E.erase (a, b) := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hv
      exact h1 (p.2.2 (mem_coe.2 h2) (mem_coe.2 hq) rfl)
    have hg := (good_iff hac' he ha hb).1 (by rw [insert_erase hq]; exact hac)
    refine ⟨fun v => if en (E.erase (a, b)) v = a then h v + (h b + 1) else h v, fun v w hvw => ?_⟩
    dsimp only
    by_cases q : (v, w) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      rw [if_pos (he.self _ ha), if_neg hg]; omega
    · have h1 : (v, w) ∈ E.erase (a, b) := mem_erase.2 ⟨q, hvw⟩
      have h2 := hh v w h1
      rw [he.step v w h1]
      split_ifs <;> omega

theorem ac_of_pot (p : PInj E) (h : Fin N → ℕ) (hh : ∀ v w, (v, w) ∈ E → h w < h v) : E ∈ acArcs := by
  refine mem_acArcs.2 ⟨p, fun R hR => ?_⟩
  by_contra ne
  obtain ⟨v, hv, hmin⟩ := exists_min_image R h (nonempty_iff_ne_empty.2 ne)
  obtain ⟨w, hw, he⟩ := hR v hv
  exact absurd (hmin w hw) (not_le.2 (hh v w he))

/-! ## The reversal -/

/-- The path of `b` is reversed. -/
def rev (E : Finset (Fin N × Fin N)) (b : Fin N) : Finset (Fin N × Fin N) :=
  (E.filter fun q => en E q.1 ≠ en E b) ∪ (E.filter fun q => en E q.1 = en E b).image Prod.swap

theorem mem_rev {v w : Fin N} : (v, w) ∈ rev E b ↔ ((v, w) ∈ E ∧ en E v ≠ en E b) ∨ ((w, v) ∈ E ∧ en E w = en E b) := by
  unfold rev
  rw [mem_union, mem_filter, mem_image]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨(w, v), mem_filter.2 h, rfl⟩⟩
  rintro ⟨⟨a, c⟩, h, e⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only at e1 e2
  subst e1; subst e2
  exact mem_filter.1 h

section rev
variable (hE : E ∈ acArcs) (hb : ∀ v, (v, b) ∉ E)
include hE

theorem rev_ac : rev E b ∈ acArcs := by
  have he := en_spec hE
  have p := (mem_acArcs.1 hE).1
  obtain ⟨h, hh⟩ := exists_pot _ E rfl hE
  obtain ⟨T, hT⟩ : ∃ T, ∀ v, h v ≤ T := ⟨univ.sup h, fun v => le_sup (mem_univ v)⟩
  refine ac_of_pot ⟨?_, ?_, ?_⟩ (fun v => if en E v = en E b then T - h v else h v) ?_
  · rintro ⟨v, w⟩ hq
    rcases mem_rev.1 hq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact p.1 _ h1
    · exact (p.1 _ h1).symm
  · rintro ⟨v, w⟩ hq ⟨v', w'⟩ hr e
    have e : v = v' := e
    subst e
    rcases mem_rev.1 (mem_coe.1 hq) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mem_rev.1 (mem_coe.1 hr) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact p.2.1 (mem_coe.2 h1) (mem_coe.2 h3) rfl
    · exact absurd (by rw [← he.step _ _ h3]; exact h4) h2
    · exact absurd (by rw [← he.step _ _ h1]; exact h2) h4
    · exact congrArg (fun q => (v, q)) (Prod.mk.inj (p.2.2 (mem_coe.2 h1) (mem_coe.2 h3) rfl)).1
  · rintro ⟨v, w⟩ hq ⟨v', w'⟩ hr e
    have e : w = w' := e
    subst e
    rcases mem_rev.1 (mem_coe.1 hq) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mem_rev.1 (mem_coe.1 hr) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact p.2.2 (mem_coe.2 h1) (mem_coe.2 h3) rfl
    · exact absurd (by rw [he.step _ _ h1]; exact h4) h2
    · exact absurd (by rw [he.step _ _ h3]; exact h2) h4
    · exact congrArg (fun q => (q, w)) (Prod.mk.inj (p.2.1 (mem_coe.2 h1) (mem_coe.2 h3) rfl)).2
  · intro v w hvw
    rcases mem_rev.1 hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_neg h2, if_neg (by rw [← he.step _ _ h1]; exact h2)]; exact hh _ _ h1
    · rw [if_pos h2, if_pos (by rw [← he.step _ _ h1]; exact h2)]
      have := hh _ _ h1; have := hT v; have := hT w; omega

include hb

theorem rev_isEnd : IsEnd (rev E b) fun v => if en E v = en E b then b else en E v := by
  have he := en_spec hE
  refine ⟨fun v w hw => ?_, fun v w hvw => ?_, fun v hv => ?_, fun x y hx hy hxy => ?_⟩
  · split_ifs at hw with q
    · rcases mem_rev.1 hw with ⟨_, h2⟩ | ⟨h1, _⟩
      exacts [h2 rfl, hb _ h1]
    · rcases mem_rev.1 hw with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact he.out _ _ h1
      · refine q ?_
        have : en E (en E v) = en E v := he.self _ fun u => he.out _ _
        rw [← this, ← he.step _ _ h1]; exact h2
  · rcases mem_rev.1 hvw with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [he.step _ _ h1]
    · rw [he.step _ _ h1]
  · by_cases q : en E v = en E b
    · rw [if_pos q]
      by_contra ne
      -- `v` has an arc in, since `b` is the only start of the path
      have : ∃ u, (u, v) ∈ E := by
        by_contra h; push Not at h
        exact ne (he.inj _ _ h hb q).symm
      obtain ⟨u, hu⟩ := this
      exact hv u (mem_rev.2 (.inr ⟨hu, by rw [he.step _ _ hu]; exact q⟩))
    · rw [if_neg q]
      exact he.self v fun w hw => hv w (mem_rev.2 (.inl ⟨hw, q⟩))
  · -- the starts of the reversed set: `en E b`, and the other starts
    have key : ∀ x, (∀ v, (v, x) ∉ rev E b) → en E x = en E b → x = en E b := by
      intro x hx q
      by_contra ne
      have : ∃ w, (x, w) ∈ E := by
        by_contra h; push Not at h
        exact ne ((he.self _ h).symm.trans q)
      obtain ⟨w, hw⟩ := this
      exact hx w (mem_rev.2 (.inr ⟨hw, q⟩))
    have key2 : ∀ x, (∀ v, (v, x) ∉ rev E b) → en E x ≠ en E b → ∀ v, (v, x) ∉ E := by
      intro x hx q v hv
      exact hx v (mem_rev.2 (.inl ⟨hv, by rw [he.step _ _ hv]; exact q⟩))
    split_ifs at hxy with q q' q'
    · rw [key x hx q, key y hy q']
    · exfalso
      refine q' ?_
      have : en E (en E y) = en E y := he.self _ fun u => he.out _ _
      rw [← this, ← hxy]
    · exfalso
      refine q ?_
      have : en E (en E x) = en E x := he.self _ fun u => he.out _ _
      rw [← this, hxy]
    · exact he.inj _ _ (key2 x hx q) (key2 y hy q') hxy

theorem en_rev : en (rev E b) = fun v => if en E v = en E b then b else en E v :=
  IsEnd.unique (rev_ac hE) (en_spec (rev_ac hE)) (rev_isEnd hE hb)

theorem en_rev_end : en (rev E b) (en E b) = b := by
  have he := en_spec hE
  rw [en_rev hE hb]
  dsimp only
  rw [if_pos (he.self _ fun u => he.out _ _)]

/-- `en E b` is a start of the reversed set. -/
theorem rev_start : ∀ v, (v, en E b) ∉ rev E b := by
  have he := en_spec hE
  intro v hv
  rcases mem_rev.1 hv with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact h2 (by rw [he.step _ _ h1]; exact he.self _ fun u => he.out _ _)
  · exact he.out _ _ h1

theorem rev_rev : rev (rev E b) (en E b) = E := by
  have he := en_spec hE
  have h0 : ∀ v, en (rev E b) v = en (rev E b) (en E b) ↔ en E v = en E b := by
    intro v
    rw [en_rev_end hE hb, en_rev hE hb]
    dsimp only
    split_ifs with q
    · exact ⟨fun _ => q, fun _ => rfl⟩
    · refine ⟨fun h => ?_, fun h => absurd h q⟩
      have : en E (en E v) = en E v := he.self _ fun u => he.out _ _
      rw [← this, h]
  ext ⟨v, w⟩
  rw [mem_rev, ne_eq, h0 v, h0 w, mem_rev, mem_rev]
  constructor
  · rintro (⟨⟨h1, _⟩ | ⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩ | ⟨h1, _⟩, h3⟩)
    · exact h1
    · exact absurd (by rw [← he.step _ _ h1]; exact h2) h3
    · exact absurd h3 h2
    · exact h1
  · intro h
    by_cases q : en E v = en E b
    · exact .inr ⟨.inr ⟨h, q⟩, by rw [← he.step _ _ h]; exact q⟩
    · exact .inl ⟨.inl ⟨h, q⟩, q⟩

/-- **The weight.** -/
theorem rev_weight (x : Fin N → ℂ) (A : Fin N → Fin N → ℂ) (hA : ∀ u v, A u v = A v u) :
    x b * ∏ q ∈ rev E b, x q.1 * A q.1 q.2 = x (en E b) * ∏ q ∈ E, x q.1 * A q.1 q.2 := by
  have he := en_spec hE
  have p := (mem_acArcs.1 hE).1
  have dis : Disjoint (E.filter fun q => en E q.1 ≠ en E b) ((E.filter fun q => en E q.1 = en E b).image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨v, w⟩ h h'
    obtain ⟨⟨a, c⟩, h1, e⟩ := mem_image.1 h'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only at e1 e2
    subst e1; subst e2
    obtain ⟨h2, h3⟩ := mem_filter.1 h1
    exact (mem_filter.1 h).2 (by dsimp only at h3 ⊢; rw [← he.step _ _ h2]; exact h3)
  set R := univ.filter fun v => en E v = en E b with hR
  set P := E.filter fun q => en E q.1 = en E b with hP
  have aR : en E b ∈ R := mem_filter.2 ⟨mem_univ _, he.self _ fun u => he.out _ _⟩
  have bR : b ∈ R := mem_filter.2 ⟨mem_univ _, rfl⟩
  have f1 : x (en E b) * ∏ q ∈ P, x q.1 = ∏ v ∈ R, x v := by
    rw [← mul_prod_erase R x aR]
    congr 1
    refine prod_bij (fun q _ => q.1) (fun q hq => ?_) (fun q hq r hr e => ?_) (fun v hv => ?_) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact mem_erase.2 ⟨fun e => he.out b q.2 (by rw [← e]; exact h1), mem_filter.2 ⟨mem_univ _, h2⟩⟩
    · exact p.2.1 (mem_coe.2 (mem_filter.1 hq).1) (mem_coe.2 (mem_filter.1 hr).1) e
    · obtain ⟨h1, h2⟩ := mem_erase.1 hv
      have h2 := (mem_filter.1 h2).2
      have : ∃ w, (v, w) ∈ E := by
        by_contra h; push Not at h
        exact h1 ((he.self _ h).symm.trans h2)
      obtain ⟨w, hw⟩ := this
      exact ⟨(v, w), mem_filter.2 ⟨hw, h2⟩, rfl⟩
  have f2 : x b * ∏ q ∈ P, x q.2 = ∏ v ∈ R, x v := by
    rw [← mul_prod_erase R x bR]
    congr 1
    refine prod_bij (fun q _ => q.2) (fun q hq => ?_) (fun q hq r hr e => ?_) (fun v hv => ?_) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact mem_erase.2 ⟨fun e => hb q.1 (by rw [← e]; exact h1), mem_filter.2 ⟨mem_univ _, by rw [← he.step _ _ h1]; exact h2⟩⟩
    · exact p.2.2 (mem_coe.2 (mem_filter.1 hq).1) (mem_coe.2 (mem_filter.1 hr).1) e
    · obtain ⟨h1, h2⟩ := mem_erase.1 hv
      have h2 := (mem_filter.1 h2).2
      have : ∃ u, (u, v) ∈ E := by
        by_contra h; push Not at h
        exact h1 (he.inj _ _ h hb h2)
      obtain ⟨u, hu⟩ := this
      exact ⟨(u, v), mem_filter.2 ⟨hu, by dsimp only; rw [he.step _ _ hu]; exact h2⟩, rfl⟩
  unfold rev
  rw [prod_union dis, prod_image fun _ _ _ _ h => Prod.swap_injective h]
  have g1 : ∏ q ∈ E, x q.1 * A q.1 q.2 = (∏ q ∈ E.filter (fun q => en E q.1 ≠ en E b), x q.1 * A q.1 q.2) * ∏ q ∈ P, x q.1 * A q.1 q.2 := by
    rw [mul_comm]
    exact (prod_filter_mul_prod_filter_not E (fun q => en E q.1 = en E b) _).symm
  have g2 : ∏ q ∈ P, x q.swap.1 * A q.swap.1 q.swap.2 = (∏ q ∈ P, x q.2) * ∏ q ∈ P, A q.1 q.2 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun q _ => by rw [Prod.fst_swap, Prod.snd_swap, hA]
  have g3 : ∏ q ∈ P, x q.1 * A q.1 q.2 = (∏ q ∈ P, x q.1) * ∏ q ∈ P, A q.1 q.2 := prod_mul_distrib
  rw [g1, g2, g3]
  set Z := ∏ q ∈ E.filter (fun q => en E q.1 ≠ en E b), x q.1 * A q.1 q.2
  set Y := ∏ q ∈ P, A q.1 q.2
  linear_combination Z * Y * (f2 - f1)

end rev

/-- The starts of the paths. -/
def starts (E : Finset (Fin N × Fin N)) : Finset (Fin N) := univ.filter fun b => ∀ v, (v, b) ∉ E

theorem mem_starts : b ∈ starts E ↔ ∀ v, (v, b) ∉ E := by simp [starts]

/-- **One path reversed.** -/
theorem flip (x : Fin N → ℂ) (A : Fin N → Fin N → ℂ) (hA : ∀ u v, A u v = A v u) (P : Fin N → Fin N → Prop) :
    ∑ E ∈ (acArcs : Finset (Finset (Fin N × Fin N))), ∑ b ∈ (starts E).filter (fun b => P b (en E b)), x (en E b) * ∏ q ∈ E, x q.1 * A q.1 q.2 =
      ∑ E ∈ (acArcs : Finset (Finset (Fin N × Fin N))), ∑ b ∈ (starts E).filter (fun b => P (en E b) b), x (en E b) * ∏ q ∈ E, x q.1 * A q.1 q.2 := by
  rw [sum_sigma', sum_sigma']
  have hs : ∀ (E : Finset (Fin N × Fin N)) (b : Fin N), E ∈ acArcs → b ∈ starts E → rev E b ∈ acArcs ∧ en E b ∈ starts (rev E b) ∧
      en (rev E b) (en E b) = b ∧ rev (rev E b) (en E b) = E := fun E b h1 h2 =>
    ⟨rev_ac h1, mem_starts.2 (rev_start h1 (mem_starts.1 h2)), en_rev_end h1 (mem_starts.1 h2), rev_rev h1 (mem_starts.1 h2)⟩
  refine sum_bij' (fun z _ => ⟨rev z.1 z.2, en z.1 z.2⟩) (fun z _ => ⟨rev z.1 z.2, en z.1 z.2⟩) (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    obtain ⟨h2, h3⟩ := mem_filter.1 h2
    obtain ⟨a1, a2, a3, _⟩ := hs _ _ h1 h2
    exact mem_sigma.2 ⟨a1, mem_filter.2 ⟨a2, by dsimp only; rw [a3]; exact h3⟩⟩
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    obtain ⟨h2, h3⟩ := mem_filter.1 h2
    obtain ⟨a1, a2, a3, _⟩ := hs _ _ h1 h2
    exact mem_sigma.2 ⟨a1, mem_filter.2 ⟨a2, by dsimp only; rw [a3]; exact h3⟩⟩
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    obtain ⟨_, _, a3, a4⟩ := hs _ _ h1 (mem_filter.1 h2).1
    dsimp only; rw [a4, a3]
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    obtain ⟨_, _, a3, a4⟩ := hs _ _ h1 (mem_filter.1 h2).1
    dsimp only; rw [a4, a3]
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    have h2 := (mem_filter.1 h2).1
    dsimp only
    rw [(hs _ _ h1 h2).2.2.1]
    exact (rev_weight h1 (mem_starts.1 h2) x A hA).symm

end general

end

end HamBip.Zero
