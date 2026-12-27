module

public import HamBip.Zero.Op
public import HamBip.Zero.Rem

/-!
# The expansion of the polynomial over the sets of arcs

`ident`: the sum of `∏ (1 + A(c, q₁ c)) ∏ (1 + A(c, q₂ c))` over the Hamiltonian pairs, `A = s B`, is a sum over the sets of arcs without
cycle, plus the terms where one colour is taken completely from `A` (`Rm`).
-/

@[expose] public section

namespace HamBip.Zero

open Finset Equiv
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt Ad side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical

noncomputable section

variable {n : ℕ} (B : Fin n → Fin n → ℝ) (s : ℂ)

/-- The sets of arcs for which each colour is incomplete. -/
def Ai (n : ℕ) : Finset (Finset (Fin (n + n) × Fin (n + n))) := (Ac n).filter fun E => 1 ≤ (o1 E).card ∧ 1 ≤ (o2 E).card

/-- The arcs of a pair. -/
def arc (q : Pr n) (I J : Finset (Fin n)) : Finset (Fin (n + n) × Fin (n + n)) :=
  (I.image fun c => (lft c, rgt (q.1 c))) ∪ J.image fun c => (rgt (q.2 c), lft c)

section arc
variable {q : Pr n} {I J : Finset (Fin n)} {c : Fin n} {w : Fin (n + n)}

theorem mem_arc_l : (lft c, w) ∈ arc q I J ↔ c ∈ I ∧ w = rgt (q.1 c) := by
  unfold arc
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨d, hd, e⟩ | ⟨d, _, e⟩)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [lft_inj e1] at hd e2; exact ⟨hd, e2.symm⟩
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
  · rintro ⟨h, rfl⟩; exact .inl ⟨c, h, rfl⟩

theorem mem_arc_r : (rgt (q.2 c), w) ∈ arc q I J ↔ c ∈ J ∧ w = lft c := by
  unfold arc
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨d, _, e⟩ | ⟨d, hd, e⟩)
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [q.2.injective (rgt_inj e1)] at hd e2; exact ⟨hd, e2.symm⟩
  · rintro ⟨h, rfl⟩; exact .inr ⟨c, h, rfl⟩

theorem arc_bi : Bi (arc q I J) := by
  intro x hx
  unfold arc at hx
  rcases mem_union.1 hx with h | h <;> obtain ⟨c, _, rfl⟩ := mem_image.1 h
  exacts [.inl ⟨_, _, rfl⟩, .inr ⟨_, _, rfl⟩]

theorem arc_cont : Cont (arc q I J) q := by
  refine ⟨fun c s h => (rgt_inj (mem_arc_l.1 h).2).symm, fun s c h => ?_⟩
  have : rgt s = rgt (q.2 (q.2.symm s)) := by rw [q.2.apply_symm_apply]
  rw [this] at h
  have := lft_inj (mem_arc_r.1 h).2
  rw [this, q.2.apply_symm_apply]

theorem arc_inj : PInj (arc q I J) := by
  have cases : ∀ x ∈ arc q I J, (∃ c, x = (lft c, rgt (q.1 c))) ∨ ∃ c, x = (rgt (q.2 c), lft c) := by
    intro x hx
    unfold arc at hx
    rcases mem_union.1 hx with h | h <;> obtain ⟨c, _, rfl⟩ := mem_image.1 h
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩
  · rcases cases x hx with ⟨c, rfl⟩ | ⟨c, rfl⟩
    exacts [lft_ne_rgt _ _, (lft_ne_rgt _ _).symm]
  · rcases cases x (mem_coe.1 hx) with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases cases y (mem_coe.1 hy) with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [lft_inj (show lft c = lft d from e)]
    · exact absurd e (lft_ne_rgt _ _)
    · exact absurd e.symm (lft_ne_rgt _ _)
    · rw [q.2.injective (rgt_inj (show rgt (q.2 c) = rgt (q.2 d) from e))]
  · rcases cases x (mem_coe.1 hx) with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases cases y (mem_coe.1 hy) with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [q.1.injective (rgt_inj (show rgt (q.1 c) = rgt (q.1 d) from e))]
    · exact absurd e.symm (lft_ne_rgt _ _)
    · exact absurd e (lft_ne_rgt _ _)
    · rw [lft_inj (show lft c = lft d from e)]

theorem arc_mem (hq : q ∈ hp n) (hI : I ≠ univ) (hJ : J ≠ univ) : arc q I J ∈ Ai n := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ I := by by_contra h; push Not at h; exact hI (eq_univ_iff_forall.2 h)
  obtain ⟨d, hd⟩ : ∃ d, d ∉ J := by by_contra h; push Not at h; exact hJ (eq_univ_iff_forall.2 h)
  refine mem_filter.2 ⟨mem_Ac.2 ⟨mem_acArcs.2 ⟨arc_inj, fun R hR => ?_⟩, arc_bi⟩, card_pos.2 ⟨c, mem_o1.2 fun w h => hc (mem_arc_l.1 h).1⟩,
    card_pos.2 ⟨q.2 d, mem_o2.2 fun w h => hd (mem_arc_r.1 h).1⟩⟩
  by_contra ne
  obtain ⟨w, _, h⟩ := hR _ (all_mem arc_bi hq arc_cont hR (nonempty_iff_ne_empty.2 ne) (lft c))
  exact hc (mem_arc_l.1 h).1

/-- The weight of the arcs. -/
theorem arc_weight : ∏ x ∈ arc q I J, s * ((Ad B x.1 x.2 : ℝ) : ℂ) = (∏ c ∈ I, s * (B c (q.1 c) : ℂ)) * ∏ c ∈ J, s * (B c (q.2 c) : ℂ) := by
  unfold arc
  rw [prod_union, prod_image fun a _ b _ e => lft_inj (Prod.mk.inj e).1, prod_image fun a _ b _ e => lft_inj (Prod.mk.inj e).2]
  · simp
  · rw [disjoint_left]
    intro x h h'
    obtain ⟨a, _, rfl⟩ := mem_image.1 h
    obtain ⟨b, _, e⟩ := mem_image.1 h'
    exact lft_ne_rgt _ _ (Prod.mk.inj e).1.symm

end arc

theorem col_same (u : Fin (n + n)) : col s s u = s := by induction u using side_cases <;> simp

/-- The sum over the subsets, for one pair. -/
theorem one_pair {q : Pr n} (hq : q ∈ hp n) :
    (∑ I ∈ (univ : Finset (Finset (Fin n))).erase univ, ∏ c ∈ I, s * (B c (q.1 c) : ℂ)) *
      ∑ J ∈ (univ : Finset (Finset (Fin n))).erase univ, ∏ c ∈ J, s * (B c (q.2 c) : ℂ) =
    ∑ E ∈ (Ai n).filter (fun E => Cont E q), s ^ k1 E * s ^ k2 E * pB B E := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij' (fun x _ => arc q x.1 x.2) (fun E _ => (univ.filter fun c => (lft c, rgt (q.1 c)) ∈ E, univ.filter fun c => (rgt (q.2 c), lft c) ∈ E))
    (fun x hx => ?_) (fun E hE => ?_) (fun x hx => ?_) (fun E hE => ?_) fun x hx => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact mem_filter.2 ⟨arc_mem hq (mem_erase.1 h1).1 (mem_erase.1 h2).1, arc_cont⟩
  · obtain ⟨h1, _⟩ := mem_filter.1 hE
    obtain ⟨_, h3, h4⟩ := mem_filter.1 h1
    obtain ⟨c, hc⟩ := card_pos.1 h3
    obtain ⟨d, hd⟩ := card_pos.1 h4
    refine mem_product.2 ⟨mem_erase.2 ⟨fun e => ?_, mem_univ _⟩, mem_erase.2 ⟨fun e => ?_, mem_univ _⟩⟩
    · have := eq_univ_iff_forall.1 e c
      exact mem_o1.1 hc _ (mem_filter.1 this).2
    · have := eq_univ_iff_forall.1 e (q.2.symm d)
      have := (mem_filter.1 this).2
      rw [q.2.apply_symm_apply] at this
      exact mem_o2.1 hd _ this
  · refine Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun c => ?_)
    · rw [mem_filter, mem_arc_l]; simp
    · rw [mem_filter, mem_arc_r]; simp
  · obtain ⟨h1, h2⟩ := mem_filter.1 hE
    have hb := (mem_Ac.1 (mem_filter.1 h1).1).2
    ext ⟨u, w⟩
    rcases side u with ⟨c, rfl⟩ | ⟨t, rfl⟩
    · rw [mem_arc_l, mem_filter]
      constructor
      · rintro ⟨⟨_, h⟩, rfl⟩; exact h
      · intro h
        rcases hb _ h with ⟨c', t, e⟩ | ⟨t, c', e⟩
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          subst e2
          have := h2.1 _ _ h
          rw [← this] at h ⊢
          exact ⟨⟨mem_univ _, h⟩, rfl⟩
        · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
    · obtain ⟨c, rfl⟩ : ∃ c, t = q.2 c := ⟨q.2.symm t, (q.2.apply_symm_apply t).symm⟩
      rw [mem_arc_r, mem_filter]
      constructor
      · rintro ⟨⟨_, h⟩, rfl⟩; exact h
      · intro h
        rcases hb _ h with ⟨c', t, e⟩ | ⟨t, c', e⟩
        · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          subst e2
          have := q.2.injective (h2.2 _ _ h)
          subst this
          exact ⟨⟨mem_univ _, h⟩, rfl⟩
  · rw [← arc_weight, ← wt_eq]
    exact prod_congr rfl fun x _ => by rw [col_same]

/-- The terms where one colour is complete. -/
def Rm (A : Fin n → Fin n → ℂ) : ℂ :=
  ∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, (1 + A c (q.2 c)) + ∑ q ∈ hp n, (∏ c, (1 + A c (q.1 c))) * ∏ c, A c (q.2 c) -
    ∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, A c (q.2 c)

/-- **The expansion.** -/
theorem ident : ∑ q ∈ hp n, (∏ c, (1 + s * (B c (q.1 c) : ℂ))) * ∏ c, (1 + s * (B c (q.2 c) : ℂ)) =
    ∑ E ∈ Ai n, (Nh E : ℂ) * (s ^ k1 E * s ^ k2 E * pB B E) + Rm fun c t => s * (B c t : ℂ) := by
  have ex : ∀ a : Fin n → ℂ, ∏ c, (1 + a c) = ∏ c, a c + ∑ I ∈ (univ : Finset (Finset (Fin n))).erase univ, ∏ c ∈ I, a c := by
    intro a
    rw [prod_one_add, powerset_univ, ← add_sum_erase _ _ (mem_univ (univ : Finset (Fin n)))]
  have main : ∑ E ∈ Ai n, (Nh E : ℂ) * (s ^ k1 E * s ^ k2 E * pB B E) = ∑ q ∈ hp n,
      (∑ I ∈ (univ : Finset (Finset (Fin n))).erase univ, ∏ c ∈ I, s * (B c (q.1 c) : ℂ)) *
        ∑ J ∈ (univ : Finset (Finset (Fin n))).erase univ, ∏ c ∈ J, s * (B c (q.2 c) : ℂ) := by
    rw [sum_congr rfl fun q hq => one_pair B s hq]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  unfold Rm
  rw [main, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [ex fun c => s * (B c (q.1 c) : ℂ), ex fun c => s * (B c (q.2 c) : ℂ)]
  ring

/-- The number of the pairs, with `a(E)`. -/
theorem Nh_eq {E : Finset (Fin (n + n) × Fin (n + n))} (hE : E ∈ Ai n) :
    (Nh E : ℂ) = aa E * (n - 1 - k1 E).factorial * (n - 1 - k2 E).factorial ∧ k1 E < n ∧ k2 E < n := by
  obtain ⟨h0, h3, h4⟩ := mem_filter.1 hE
  obtain ⟨h1, h2⟩ := mem_Ac.1 h0
  have p := (mem_acArcs.1 h1).1
  have c1 := card_o1 h2 p
  have c2 := card_o2 h2 p
  have c3 := card_i1 h2 p
  have le : (sc E).card ≤ (o1 E).card := (card_le_card (filter_subset _ _)).trans (by omega)
  have e1 : (o1 E).card - 1 = n - 1 - k1 E := by unfold k1; omega
  have e2 : (o2 E).card - 1 = n - 1 - k2 E := by unfold k2; omega
  refine ⟨?_, by unfold k1; omega, by unfold k2; omega⟩
  rw [count h1 h2 h3 h4, e1, e2]
  unfold aa
  push_cast [Nat.cast_sub le]
  ring

/-- Where a colour is complete, `a(E) = 0`. -/
theorem aa_zero {E : Finset (Fin (n + n) × Fin (n + n))} (hE : E ∈ Ac n) (h : E ∉ Ai n) : aa E = 0 := by
  obtain ⟨h1, h2⟩ := mem_Ac.1 hE
  have p := (mem_acArcs.1 h1).1
  have c1 := card_o1 h2 p
  have c2 := card_o2 h2 p
  have c3 := card_i1 h2 p
  have c4 := card_i2 h2 p
  have c5 := balance h1 h2
  have l1 : (sc E).card ≤ (i1 E).card := card_le_card (filter_subset _ _)
  have l2 : (cs E).card ≤ (i2 E).card := card_le_card (filter_subset _ _)
  have : ¬(1 ≤ (o1 E).card ∧ 1 ≤ (o2 E).card) := fun q => h (mem_filter.2 ⟨hE, q⟩)
  have : (o1 E).card = (sc E).card := by omega
  unfold aa; rw [this, sub_self]

theorem AL_Ai (t₁ t₂ : ℂ) : AL B t₁ t₂ = ∑ E ∈ Ai n, aa E * (t₁ ^ k1 E * t₂ ^ k2 E * pB B E) := by
  unfold AL
  symm
  refine sum_subset (filter_subset _ _) fun E hE h => ?_
  rw [aa_zero hE h, zero_mul]

end

end HamBip.Zero
