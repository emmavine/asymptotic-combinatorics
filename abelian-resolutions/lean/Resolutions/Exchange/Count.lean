module

public import Resolutions.Exchange.Points

/-!
# The exceptional events of the exchanges

Every exceptional event is estimated by the number of the values of one random choice for which it holds, the others being fixed.
-/

@[expose] public section

namespace Resolutions.Exch

open Finset
open Groups.PathsProof (Cyc Om)
open scoped Classical

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-! ## Tools -/

/-- Counting in one coordinate. -/
theorem fib_le {T : Type} [Fintype T] [DecidableEq T] (i : T) (ev : (T → W) → Prop) [DecidablePred ev] (B : ℕ)
    (h : ∀ ω, (univ.filter fun z => ev (Function.update ω i z)).card ≤ B) :
    (univ.filter ev).card * Fintype.card W ≤ B * Fintype.card (T → W) := by
  have e : ((univ.filter ev) ×ˢ (univ : Finset W)).card = ∑ ω : T → W, (univ.filter fun z => ev (Function.update ω i z)).card := by
    rw [← card_sigma]
    refine card_bij' (fun p _ => ⟨Function.update p.1 i p.2, p.1 i⟩) (fun p _ => (Function.update p.1 i p.2, p.1 i))
      (fun p hp => ?_) (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_)
    · refine mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      simp only [Function.update_idem, Function.update_eq_self]
      exact (mem_filter.1 (mem_product.1 hp).1).2
    · exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 hp).2).2⟩, mem_univ _⟩
    · simp
    · simp
  rw [← card_univ (α := W), ← card_product, e]
  refine (sum_le_card_nsmul _ _ B fun ω _ => h ω).trans (le_of_eq ?_)
  rw [card_univ, smul_eq_mul, mul_comm]

theorem mono_ev {T : Type} [Fintype T] {ev ev' : T → Prop} [DecidablePred ev] [DecidablePred ev'] (h : ∀ ω, ev ω → ev' ω) {m B N : ℕ}
    (h' : (univ.filter ev').card * m ≤ B * N) : (univ.filter ev).card * m ≤ B * N :=
  (Nat.mul_le_mul_right _ (card_le_card fun ω hω => mem_filter.2 ⟨mem_univ _, h ω (mem_filter.1 hω).2⟩)).trans h'

theorem union_bound {α I : Type} [Fintype α] [Fintype I] (ev : α → Prop) [DecidablePred ev] (F : I → α → Prop)
    [∀ i, DecidablePred (F i)] (m B N : ℕ)
    (sub : ∀ ω, ev ω → ∃ i, F i ω) (h : ∀ i, (univ.filter (F i)).card * m ≤ B * N) :
    (univ.filter ev).card * m ≤ (Fintype.card I * B) * N := by
  have s : univ.filter ev ⊆ univ.biUnion fun i => univ.filter (F i) := fun ω hω => by
    obtain ⟨i, hi⟩ := sub ω (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  refine (Nat.mul_le_mul_right m ((card_le_card s).trans card_biUnion_le)).trans ?_
  rw [sum_mul, mul_assoc, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => h i

/-- The number of solutions of `z + z = g`. -/
theorem two_card (g : W) : (univ.filter fun z : W => z + z = g).card ≤ (univ.filter fun z : W => z + z = 0).card := by
  by_cases h : ∃ z₀ : W, z₀ + z₀ = g
  · obtain ⟨z₀, h₀⟩ := h
    refine card_le_card_of_injOn (fun z => z - z₀) (fun z hz => ?_) fun z _ z' _ e => sub_left_injective e
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have := (mem_filter.1 hz).2
    have e : z - z₀ + (z - z₀) = z + z - (z₀ + z₀) := by abel
    rw [e, this, h₀, sub_self]
  · rw [filter_eq_empty_iff.2 fun z _ e => h ⟨z, e⟩, card_empty]
    exact Nat.zero_le _

/-- The number of `z` for which `± z + R` is in a given set. -/
theorem sign_card (b : Bool) (R : W) (A : Finset W) : (univ.filter fun z : W => (if b then z else -z) + R ∈ A).card ≤ A.card := by
  refine card_le_card_of_injOn (fun z => (if b then z else -z) + R) (fun z hz => (mem_filter.1 hz).2) fun z _ z' _ e => ?_
  have e := add_right_cancel e
  cases b
  · exact neg_injective e
  · exact e

/-! ## The hypotheses -/

/-- What is used about the given points. -/
structure Hyps (K : ℕ) (V : Finset W) (E : Finset (Finset W)) {k : ℕ} (g : Fin k × Fin 6 → W) : Prop where
  sys : ZeroSumSystem K V E
  inj : Function.Injective g
  inV : ∀ q, g q ∈ V
  e0 : ∀ l, g (l, 0) + g (l, 1) + g (l, 2) = 0
  f0 : ∀ l, g (l, 3) + g (l, 4) + g (l, 5) = 0
  sum : ∑ l, ze g l = 0
  big : K < Fintype.card W

variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)}

/-- `0` is not a point if `2 w = 0` for all `w`. -/
theorem zero_notMem (S : ZeroSumSystem K V E) (big : K < Fintype.card W) (two : ∀ w : W, w + w = 0) : (0 : W) ∉ V := by
  intro h
  have d := S.degree 0 h
  have : deg E (0 : W) = 0 := by
    unfold deg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht h0
    obtain ⟨-, h3, hs⟩ := S.triple t ht
    have c : (t.erase 0).card = 2 := by rw [card_erase_of_mem h0, h3]
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c
    have s : a + b = 0 := (sum_pair (f := fun x : W => x) ab).symm.trans (by rw [← e]; exact (sum_erase t (f := fun x : W => x) rfl).trans hs)
    exact ab (add_right_cancel (s.trans (two b).symm))
  rw [this] at d
  omega

/-- A block is determined by two of its points. -/
theorem third (S : ZeroSumSystem K V E) {t : Finset W} (ht : t ∈ E) {p y : W} (ne : p ≠ y) (hp : p ∈ t) (hy : y ∈ t) :
    t = {p, y, -(p + y)} := by
  obtain ⟨-, h3, h0⟩ := S.triple t ht
  have h1 : (t.erase p).erase y = {-(p + y)} := by
    have hy' : y ∈ t.erase p := mem_erase.2 ⟨ne.symm, hy⟩
    have c : ((t.erase p).erase y).card = 1 := by rw [card_erase_of_mem hy', card_erase_of_mem hp, h3]
    obtain ⟨z, hz⟩ := card_eq_one.1 c
    have s : p + (y + z) = 0 := by
      rw [← h0, ← add_sum_erase t _ hp, ← add_sum_erase _ _ hy', hz, sum_singleton]
    rw [hz, eq_neg_of_add_eq_zero_right (by rw [← s]; abel : p + y + z = 0)]
  rw [← insert_erase hp, ← insert_erase (mem_erase.2 ⟨ne.symm, hy⟩), h1]

/-- The points which are on no block with `p`. -/
noncomputable def Unc (E : Finset (Finset W)) (p : W) : Finset W := univ \ (E.filter fun t => p ∈ t).biUnion fun t => t.erase p

theorem unc_card (S : ZeroSumSystem K V E) {p : W} (hp : p ∈ V) : (Unc E p).card ≤ K := by
  have c : ((E.filter fun t => p ∈ t).biUnion fun t => t.erase p).card = 2 * deg E p := by
    rw [card_biUnion]
    · have : ∀ t ∈ E.filter (fun t => p ∈ t), (t.erase p).card = 2 := fun t ht => by
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        rw [card_erase_of_mem h2, (S.triple t h1).2.1]
      rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]; rfl
    · intro t ht t' ht' ne
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h3, h4⟩ := mem_filter.1 ht'
      refine disjoint_left.2 fun y hy hy' => ne ?_
      obtain ⟨n1, y1⟩ := mem_erase.1 hy
      rw [third S h1 n1.symm h2 y1, third S h3 n1.symm h4 (mem_erase.1 hy').2]
  have d := S.degree p hp
  unfold Unc
  rw [card_sdiff_of_subset (subset_univ _), c, card_univ]
  omega

theorem mem_unc (S : ZeroSumSystem K V E) {p y r : W} (py : p ≠ y) (s : p + y + r = 0) (h : ({p, y, r} : Finset W) ∉ E) :
    y ∈ Unc E p := by
  refine mem_sdiff.2 ⟨mem_univ _, fun q => h ?_⟩
  obtain ⟨t, ht, hy⟩ := mem_biUnion.1 q
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  rw [eq_neg_of_add_eq_zero_right s, ← third S h1 py h2 (mem_erase.1 hy).2]
  exact h1

/-! ## The random points -/

variable {k : ℕ} {g : Fin k × Fin 6 → W} (Z : Cyc (ze g) univ)

theorem lam_inr (ω : Om W k) (i l : Fin k) (z : W) : lam g Z (Function.update ω (.inr i) z) l = lam g Z ω l := by
  unfold lam
  rw [Function.update_of_ne (by simp)]

theorem lam_self (ω : Om W k) {r l : Fin k} (h : Z.rep l = r) (z : W) : lam g Z (Function.update ω (.inl r) z) l = z + Z.off l := by
  unfold lam
  rw [h, Function.update_self]

theorem lam_other (ω : Om W k) {r l : Fin k} (h : Z.rep l ≠ r) (z : W) : lam g Z (Function.update ω (.inl r) z) l = lam g Z ω l := by
  unfold lam
  rw [Function.update_of_ne (by simpa using h)]

theorem lam_nxt (ω : Om W k) (l : Fin k) : lam g Z ω (Z.nxt l) = lam g Z ω l + ze g l := by
  unfold lam
  rw [Z.rep_nxt l (mem_univ _), Z.off_nxt l (mem_univ _), add_assoc]

theorem PP_self (ω : Om W k) (l : Fin k) (t : Fin 6) (z : W) :
    PP g Z (Function.update ω (.inr l) z) (l, Nn t) = (if sg t then z else -z) + RR (fun i => g (l, i)) (lam g Z ω l) t := by
  show inn _ (lam g Z _ l) (Function.update ω (.inr l) z (.inr l)) t = _
  rw [lam_inr, Function.update_self]; rfl

/-- The points which do not depend on `z_l`. -/
theorem PP_other (ω : Om W k) (l : Fin k) (q : Fin k × J) (h : ∀ t, q ≠ (l, Nn t)) (z : W) :
    PP g Z (Function.update ω (.inr l) z) q = PP g Z ω q := by
  obtain ⟨l', i | ⟨⟨⟩⟩ | t⟩ := q
  · rfl
  · exact lam_inr Z ω l l' z
  · have ne : l' ≠ l := fun e => h t (by rw [e])
    show inn _ (lam g Z _ l') (Function.update ω (.inr l) z (.inr l')) t = inn _ (lam g Z ω l') (ω (.inr l')) t
    rw [lam_inr, Function.update_of_ne (by simpa using ne)]

/-- An event which determines `λ_l`. -/
theorem ev_lam {ev : Om W k → Prop} [DecidablePred ev] (l : Fin k) (A : Finset W) (h : ∀ ω, ev ω → lam g Z ω l ∈ A) :
    (univ.filter ev).card * Fintype.card W ≤ A.card * Fintype.card (Om W k) := by
  refine fib_le (.inl (Z.rep l)) ev _ fun ω => ?_
  refine (card_le_card fun z hz => ?_).trans (sign_card true (Z.off l) A)
  have := h _ (mem_filter.1 hz).2
  rw [lam_self Z ω rfl] at this
  exact mem_filter.2 ⟨mem_univ _, this⟩

/-- An event which puts an inner point into a set that does not depend on `z_l`. -/
theorem ev_inn {ev : Om W k → Prop} [DecidablePred ev] (l : Fin k) (t : Fin 6) (A : Om W k → Finset W) (B : ℕ) (hB : ∀ ω, (A ω).card ≤ B)
    (ind : ∀ ω z, A (Function.update ω (.inr l) z) = A ω) (h : ∀ ω, ev ω → PP g Z ω (l, Nn t) ∈ A ω) :
    (univ.filter ev).card * Fintype.card W ≤ B * Fintype.card (Om W k) := by
  refine fib_le (.inr l) ev _ fun ω => ?_
  refine (card_le_card fun z hz => ?_).trans ((sign_card (sg t) (RR (fun i => g (l, i)) (lam g Z ω l) t) (A ω)).trans (hB ω))
  have := h _ (mem_filter.1 hz).2
  rw [PP_self, ind] at this
  exact mem_filter.2 ⟨mem_univ _, this⟩

theorem ev_false {ev : Om W k → Prop} [DecidablePred ev] (h : ∀ ω, ¬ev ω) (B : ℕ) :
    (univ.filter ev).card * Fintype.card W ≤ B * Fintype.card (Om W k) := by
  rw [filter_eq_empty_iff.2 fun ω _ => h ω, card_empty, Nat.zero_mul]
  exact Nat.zero_le _

theorem weaken {a m N B : ℕ} (h : a * m ≤ 1 * N) (hB : 1 ≤ B) : a * m ≤ B * N := h.trans (Nat.mul_le_mul_right _ hB)

variable (H : Hyps K V E g)
include H

/-- Two points are equal. -/
theorem bad_eq (q q' : Fin k × J) :
    (univ.filter fun ω : Om W k => PP g Z ω q = PP g Z ω q' ∧ q ≠ q').card * Fintype.card W ≤ (K + 1) * Fintype.card (Om W k) := by
  -- an inner point and a point which does not depend on its `z`
  have one : ∀ (l : Fin k) (t : Fin 6) (q' : Fin k × J), (∀ t', q' ≠ (l, Nn t')) → ∀ (ev : Om W k → Prop) [DecidablePred ev],
      (∀ ω, ev ω → PP g Z ω (l, Nn t) = PP g Z ω q') → (univ.filter ev).card * Fintype.card W ≤ (K + 1) * Fintype.card (Om W k) := by
    intro l t q' hq ev _ h
    refine weaken (ev_inn Z l t (fun ω => {PP g Z ω q'}) 1 (fun ω => (card_singleton _).le) (fun ω z => ?_) fun ω hω => ?_) (by omega)
    · rw [PP_other Z ω l q' hq]
    · exact mem_singleton.2 (h ω hω)
  -- a common point and a given point
  have two : ∀ (l : Fin k) (c : W) (ev : Om W k → Prop) [DecidablePred ev], (∀ ω, ev ω → lam g Z ω l = c) →
      (univ.filter ev).card * Fintype.card W ≤ (K + 1) * Fintype.card (Om W k) := fun l c ev _ h =>
    weaken ((ev_lam Z l {c} fun ω hω => mem_singleton.2 (h ω hω)).trans (by rw [card_singleton])) (by omega)
  obtain ⟨l, i | ⟨⟨⟩⟩ | t⟩ := q <;> obtain ⟨l', i' | ⟨⟨⟩⟩ | t'⟩ := q'
  · refine ev_false (fun ω h => h.2 ?_) _
    have := Prod.ext_iff.1 (H.inj (show g (l, i) = g (l', i') from h.1))
    rw [show l = l' from this.1, show i = i' from this.2]
  · exact two l' (g (l, i)) _ fun ω h => h.1.symm
  · exact one l' t' (l, Gv i) (fun t h => by simp at h) _ fun ω h => h.1.symm
  · exact two l (g (l', i')) _ fun ω h => h.1
  · by_cases ll : l = l'
    · exact ev_false (fun ω h => h.2 (by rw [ll])) _
    by_cases rr : Z.rep l = Z.rep l'
    · refine ev_false (fun ω h => ll (Z.inj l (mem_univ _) l' (mem_univ _) rr ?_)) _
      have a : ω (.inl (Z.rep l)) + Z.off l = ω (.inl (Z.rep l')) + Z.off l' := h.1
      rw [rr] at a
      exact add_left_cancel a
    · refine weaken (fib_le (.inl (Z.rep l)) _ 1 fun ω => card_le_one.2 fun z hz z' hz' => ?_) (by omega)
      have h1 : lam g Z _ l = lam g Z _ l' := (mem_filter.1 hz).2.1
      have h2 : lam g Z _ l = lam g Z _ l' := (mem_filter.1 hz').2.1
      rw [lam_self Z ω rfl, lam_other Z ω (Ne.symm rr)] at h1 h2
      exact add_right_cancel (h1.trans h2.symm)
  · exact one l' t' (l, Lm) (fun t h => by simp at h) _ fun ω h => h.1.symm
  · exact one l t (l', Gv i') (fun t h => by simp at h) _ fun ω h => h.1
  · exact one l t (l', Lm) (fun t h => by simp at h) _ fun ω h => h.1
  · by_cases ll : l = l'
    swap
    · exact one l t (l', Nn t') (fun t h => ll (Prod.ext_iff.1 h).1.symm) _ fun ω h => h.1
    subst ll
    by_cases tt : t = t'
    · exact ev_false (fun ω h => h.2 (by rw [tt])) _
    have gi : Function.Injective fun i => g (l, i) := fun i i' h => (Prod.ext_iff.1 (H.inj h)).2
    -- the case in which `z` disappears
    have gone : (∀ ω : Om W k, PP g Z ω (l, Nn t) = PP g Z ω (l, Nn t') →
        RR (fun i => g (l, i)) (lam g Z ω l) t = RR (fun i => g (l, i)) (lam g Z ω l) t') →
        (sg t = sg t' ∨ (∀ w : W, w + w = 0) ∧ ∀ i, g (l, i) ≠ 0) →
        (univ.filter fun ω : Om W k => PP g Z ω (l, Nn t) = PP g Z ω (l, Nn t') ∧ (l, Nn t) ≠ (l, Nn t')).card * Fintype.card W ≤
          (K + 1) * Fintype.card (Om W k) := by
      intro h1 h2
      obtain ⟨c, hc⟩ := RR_eq gi (H.e0 l) (H.f0 l) tt h2
      exact two l c _ fun ω h => hc _ (h1 ω h.1)
    by_cases s : sg t = sg t'
    · refine gone (fun ω h => ?_) (.inl s)
      have h : (if sg t then ω (.inr l) else -ω (.inr l)) + RR _ (lam g Z ω l) t = (if sg t' then ω (.inr l) else -ω (.inr l)) + RR _ (lam g Z ω l) t' := h
      rw [s] at h
      exact add_left_cancel h
    rcases H.sys.two with c | c
    · -- `z + z` is given
      refine (fib_le (.inr l) _ K fun ω => ?_).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      refine le_trans ?_ ((two_card (if sg t then RR (fun i => g (l, i)) (lam g Z ω l) t' - RR (fun i => g (l, i)) (lam g Z ω l) t
        else RR (fun i => g (l, i)) (lam g Z ω l) t - RR (fun i => g (l, i)) (lam g Z ω l) t')).trans c)
      refine card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, ?_⟩
      have h := (mem_filter.1 hz).2.1
      rw [PP_self, PP_self] at h
      generalize RR (fun i => g (l, i)) (lam g Z ω l) t = R at h ⊢
      generalize RR (fun i => g (l, i)) (lam g Z ω l) t' = R' at h ⊢
      cases h1 : sg t <;> cases h2 : sg t' <;> rw [h1, h2] at h s
      · exact absurd rfl s
      · have h : -z + R = z + R' := h
        have e : z + z = (z + R') - (-z + R) + (R - R') := by abel
        rw [if_neg (by simp), e, h, sub_self, zero_add]
      · have h : z + R = -z + R' := h
        have e : z + z = (z + R) - (-z + R') + (R' - R) := by abel
        rw [if_pos rfl, e, h, sub_self, zero_add]
      · exact absurd rfl s
    · have ng : ∀ w : W, -w = w := fun w => neg_eq_of_add_eq_zero_left (c w)
      refine gone (fun ω h => ?_) (.inr ⟨c, fun i e => zero_notMem H.sys H.big c (e ▸ H.inV (l, i))⟩)
      have h : (if sg t then ω (.inr l) else -ω (.inr l)) + RR _ (lam g Z ω l) t = (if sg t' then ω (.inr l) else -ω (.inr l)) + RR _ (lam g Z ω l) t' := h
      rw [ng, ite_self, ite_self] at h
      exact add_left_cancel h

/-- A point is not in `V`. -/
theorem bad_out (q : Fin k × J) :
    (univ.filter fun ω : Om W k => PP g Z ω q ∉ V).card * Fintype.card W ≤ (K + 1) * Fintype.card (Om W k) := by
  have c : (Vᶜ).card ≤ K + 1 := H.sys.points.trans (Nat.le_succ _)
  obtain ⟨l, i | ⟨⟨⟩⟩ | t⟩ := q
  · exact ev_false (fun ω h => h (H.inV _)) _
  · exact (ev_lam Z l Vᶜ fun ω h => mem_compl.2 h).trans (Nat.mul_le_mul_right _ c)
  · exact ev_inn Z l t (fun _ => Vᶜ) _ (fun _ => c) (fun _ _ => rfl) fun ω h => mem_compl.2 h

/-- An inner point is on no block with a given point `anc`. -/
theorem bad_unc (l : Fin k) (t : Fin 6) (anc : Om W k → W) (ind : ∀ ω z, anc (Function.update ω (.inr l) z) = anc ω)
    {ev : Om W k → Prop} [DecidablePred ev] (h : ∀ ω, ev ω → anc ω ∈ V ∧ PP g Z ω (l, Nn t) ∈ Unc E (anc ω)) :
    (univ.filter ev).card * Fintype.card W ≤ (K + 1) * Fintype.card (Om W k) := by
  refine ev_inn Z l t (fun ω => if anc ω ∈ V then Unc E (anc ω) else ∅) _ (fun ω => ?_) (fun ω z => ?_) fun ω hω => ?_
  · split_ifs with q
    · exact (unc_card H.sys q).trans (Nat.le_succ _)
    · rw [card_empty]; exact Nat.zero_le _
  · rw [ind]
  · obtain ⟨h1, h2⟩ := h ω hω
    rw [if_pos h1]; exact h2

end Resolutions.Exch
