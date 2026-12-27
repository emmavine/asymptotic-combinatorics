module

public import OneFactorizations.Common.Matchings

@[expose] public section

/-!
# Switchings in the configuration model

Half-edges are `Fin N × Fin k`, a pairing is a perfect matching of all the half-edges.
`cls N k l m` is the set of pairings with `2l` half-edges on loops and `4m` ordered pairs of
half-edges on double edges. Forward switchings give lower bounds for
`cls (l+1) m / cls l m` and `cls l (m+1) / cls l m`.
-/

namespace OneFactorizations.SparseUpper

open Finset Equiv OneFactorizations.Common
open scoped Classical

noncomputable section

variable {N k : ℕ}

abbrev HE (N k : ℕ) := Fin N × Fin k

def Om (N k : ℕ) : Finset (Perm (HE N k)) := mOn univ

lemma Om_inv {σ : Perm (HE N k)} (h : σ ∈ Om N k) (v : HE N k) : σ (σ v) = v :=
  (mem_mOn.1 h).1 v

lemma Om_ne {σ : Perm (HE N k)} (h : σ ∈ Om N k) (v : HE N k) : σ v ≠ v :=
  ((mem_mOn.1 h).2 v).2 (mem_univ _)

/-- `u` and `w` are joined by a pair of `σ`. -/
def Adj (σ : Perm (HE N k)) (u w : Fin N) : Prop := ∃ h : HE N k, h.1 = u ∧ (σ h).1 = w

lemma Adj_symm {σ : Perm (HE N k)} (hσ : σ ∈ Om N k) {u w : Fin N} (h : Adj σ u w) :
    Adj σ w u := by
  obtain ⟨h, h1, h2⟩ := h
  exact ⟨σ h, h2, by rw [Om_inv hσ]; exact h1⟩

def lps (σ : Perm (HE N k)) : Finset (HE N k) := univ.filter fun a => (σ a).1 = a.1

def IsDt (σ : Perm (HE N k)) (p q : HE N k) : Prop :=
  p ≠ q ∧ p.1 = q.1 ∧ (σ p).1 = (σ q).1 ∧ (σ p).1 ≠ p.1

def dts (σ : Perm (HE N k)) : Finset (HE N k × HE N k) := univ.filter fun z => IsDt σ z.1 z.2

/-- Half-edges on a loop or on a multiple edge. -/
def Bd (σ : Perm (HE N k)) : Finset (HE N k) := lps σ ∪ (dts σ).image Prod.fst

lemma IsDt_symm {σ : Perm (HE N k)} {p q : HE N k} (h : IsDt σ p q) : IsDt σ q p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, by rw [← h3, ← h2]; exact h4⟩

lemma not_lp {σ : Perm (HE N k)} {a : HE N k} (h : a ∉ Bd σ) : (σ a).1 ≠ a.1 := by
  intro e
  exact h (mem_union_left _ (mem_filter.2 ⟨mem_univ _, e⟩))

lemma not_dt {σ : Perm (HE N k)} {p q : HE N k} (h : p ∉ Bd σ) : ¬IsDt σ p q := by
  intro e
  refine h (mem_union_right _ (mem_image.2 ⟨(p, q), ?_, rfl⟩))
  exact mem_filter.2 ⟨mem_univ _, e⟩

lemma not_mem_Bd_app {σ : Perm (HE N k)} (hσ : σ ∈ Om N k) {a : HE N k} (h : a ∉ Bd σ) :
    σ a ∉ Bd σ := by
  intro e
  rcases mem_union.1 e with e | e
  · have := (mem_filter.1 e).2
    rw [Om_inv hσ] at this
    exact not_lp h this.symm
  · obtain ⟨⟨p, q⟩, hz, hp⟩ := mem_image.1 e
    dsimp only at hp
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hz).2
    dsimp only at h1 h2 h3 h4
    subst hp
    rw [Om_inv hσ] at h3 h4
    refine not_dt (q := σ q) h ⟨fun e => h1 ?_, ?_, ?_, ?_⟩
    · rw [e, Om_inv hσ]
    · exact h3
    · rw [Om_inv hσ]; exact h2
    · exact h4.symm

lemma card_Bd_le (σ : Perm (HE N k)) : (Bd σ).card ≤ (lps σ).card + (dts σ).card :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

/-! ## The elementary switching -/

/-- Re-pair so that `a` and `b` are joined, and their former partners too. -/
def sc (a b : HE N k) (σ : Perm (HE N k)) : Perm (HE N k) := sw b (σ a) σ

lemma sc_mem (a b : HE N k) {σ : Perm (HE N k)} (h : σ ∈ Om N k) : sc a b σ ∈ Om N k :=
  sw_mem (mem_univ _) (mem_univ _) h

lemma sc_apply {σ : Perm (HE N k)} (hσ : σ ∈ Om N k) {a b : HE N k} (hab : a ≠ b)
    (hx : σ a ≠ b) (v : HE N k) :
    sc a b σ v = if v = a then b else if v = b then a else if v = σ a then σ b
      else if v = σ b then σ a else σ v := by
  have inv := Om_inv hσ
  have h1 : σ a ≠ a := Om_ne hσ a
  have h2 : σ b ≠ b := Om_ne hσ b
  have h3 : σ b ≠ a := fun e => hx (by rw [← e, inv])
  have h4 : σ b ≠ σ a := fun e => hab (σ.injective e).symm
  rw [sc, sw_apply]
  split_ifs with c1 c2 c3 c4
  · rw [c1, swap_apply_of_ne_of_ne hab h1.symm, swap_apply_right]
  · rw [c2, swap_apply_left, inv, swap_apply_of_ne_of_ne hab h1.symm]
  · rw [c3, swap_apply_right, swap_apply_of_ne_of_ne h2 h4]
  · rw [c4, swap_apply_of_ne_of_ne h2 h4, inv, swap_apply_left]
  · rw [swap_apply_of_ne_of_ne c2 c3]
    refine swap_apply_of_ne_of_ne (fun e => c4 ?_) (fun e => c1 ?_)
    · rw [← e, inv]
    · exact σ.injective e

/-! ## The effect of a switching on loops and double edges -/

lemma effect {σ τ : Perm (HE N k)} (T P : Finset (HE N k)) (hPT : P ⊆ T)
    (hfix : ∀ v ∉ T, τ v = σ v) (hB : ∀ v ∈ T, v ∉ Bd σ) (hP : ∀ v ∈ P, (τ v).1 = v.1)
    (hN : ∀ v ∈ T, v ∉ P → (τ v).1 ≠ v.1 ∧ ¬Adj σ v.1 (τ v).1) :
    lps τ = lps σ ∪ P ∧
      dts τ = dts σ ∪ (dts τ).filter (fun z => z.1 ∈ T ∧ z.2 ∈ T) := by
  constructor
  · ext a
    simp only [lps, mem_union, mem_filter, mem_univ, true_and]
    by_cases ha : a ∈ T
    · have h0 := not_lp (hB a ha)
      constructor
      · intro h
        by_contra hc
        rw [not_or] at hc
        exact (hN a ha hc.2).1 h
      · rintro (h | h)
        · exact absurd h h0
        · exact hP a h
    · rw [hfix a ha]
      exact ⟨Or.inl, fun h => h.resolve_right fun h' => ha (hPT h')⟩
  · have key : ∀ p q, IsDt τ p q → p ∈ T → q ∈ T := by
      intro p q h hp
      obtain ⟨h1, h2, h3, h4⟩ := h
      by_contra hq
      have hpP : p ∉ P := fun h => h4 (hP p h)
      refine (hN p hp hpP).2 ⟨q, h2.symm, ?_⟩
      rw [← hfix q hq]; exact h3.symm
    ext ⟨p, q⟩
    simp only [dts, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_cases hp : p ∈ T
      · exact Or.inr ⟨h, hp, key p q h hp⟩
      · have hq : q ∉ T := fun hq => hp (key q p (IsDt_symm h) hq)
        refine Or.inl ?_
        unfold IsDt at h ⊢
        rwa [hfix p hp, hfix q hq] at h
    · rintro (h | h)
      · have hp : p ∉ T := fun hp => not_dt (hB p hp) h
        have hq : q ∉ T := fun hq => not_dt (hB q hq) (IsDt_symm h)
        unfold IsDt at h ⊢
        rwa [hfix p hp, hfix q hq]
      · exact h.1

/-! ## Counting half-edges -/

lemma card_over (s : Finset (Fin N)) :
    (univ.filter fun h : HE N k => h.1 ∈ s).card = s.card * k := by
  have : (univ.filter fun h : HE N k => h.1 ∈ s) = s ×ˢ (univ : Finset (Fin k)) := by
    ext ⟨a, b⟩; simp
  rw [this, card_product, card_univ, Fintype.card_fin]

lemma card_at (u : Fin N) : (univ.filter fun h : HE N k => h.1 = u).card = k := by
  have h := card_over (k := k) {u}
  simp only [mem_singleton, card_singleton, one_mul] at h
  exact h

def nbhd (σ : Perm (HE N k)) (u : Fin N) : Finset (Fin N) :=
  (univ.filter fun h : HE N k => h.1 = u).image fun h => (σ h).1

lemma card_nbhd (σ : Perm (HE N k)) (u : Fin N) : (nbhd σ u).card ≤ k :=
  card_image_le.trans (card_at u).le

lemma mem_nbhd {σ : Perm (HE N k)} {u w : Fin N} : w ∈ nbhd σ u ↔ Adj σ u w := by
  simp [nbhd, Adj]

/-- Half-edges at `u` or at a neighbour of `u`. -/
lemma card_near (σ : Perm (HE N k)) (u : Fin N) :
    (univ.filter fun h : HE N k => h.1 = u ∨ Adj σ u h.1).card ≤ (k + 1) * k := by
  have : (univ.filter fun h : HE N k => h.1 = u ∨ Adj σ u h.1)
      = univ.filter fun h : HE N k => h.1 ∈ insert u (nbhd σ u) := by
    ext h; simp [mem_nbhd]
  rw [this, card_over]
  exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.add_le_add_right (card_nbhd σ u) 1))

lemma card_preim (σ : Perm (HE N k)) (p : HE N k → Prop) [DecidablePred p] :
    (univ.filter fun c => p (σ c)).card = (univ.filter p).card :=
  card_equiv σ (by simp)

/-- Ordered pairs of distinct half-edges at the same vertex. -/
def E1 (N k : ℕ) : Finset (HE N k × HE N k) := univ.filter fun e => e.1 ≠ e.2 ∧ e.1.1 = e.2.1

lemma mem_E1 {e : HE N k × HE N k} : e ∈ E1 N k ↔ e.1 ≠ e.2 ∧ e.1.1 = e.2.1 := by
  simp [E1]

lemma card_E1_fst (s : Finset (HE N k)) :
    ((E1 N k).filter fun e => e.1 ∈ s).card = s.card * (k - 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)
    (fun e he => by rw [mem_coe] at he ⊢; exact (mem_filter.1 he).2), ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun a ha => ?_
  have h1 : (univ.filter fun h : HE N k => h.1 = a.1).erase a = (univ.filter fun b : HE N k =>
      a ≠ b ∧ a.1 = b.1) := by
    ext b; simp [eq_comm]
  have h2 : (((E1 N k).filter fun e => e.1 ∈ s).filter fun e => e.1 = a)
      = ((univ.filter fun h : HE N k => h.1 = a.1).erase a).image fun b => (a, b) := by
    rw [h1]
    ext ⟨x, y⟩
    simp only [mem_filter, mem_E1, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, -⟩, rfl⟩
      exact ⟨y, h, rfl, rfl⟩
    · rintro ⟨b, h, rfl, rfl⟩
      exact ⟨⟨h, ha⟩, rfl⟩
  rw [h2, card_image_of_injective _ (Prod.mk_right_injective a),
    card_erase_of_mem (by simp), card_at]

lemma card_E1 : (E1 N k).card = N * k * (k - 1) := by
  have h := card_E1_fst (N := N) (k := k) univ
  simp only [mem_univ, filter_true, card_univ, Fintype.card_prod, Fintype.card_fin] at h
  exact h

lemma card_E1_snd (s : Finset (HE N k)) :
    ((E1 N k).filter fun e => e.2 ∈ s).card = s.card * (k - 1) := by
  rw [← card_E1_fst s]
  refine card_equiv (Equiv.prodComm _ _) fun e => ?_
  simp only [mem_filter, mem_E1, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.symm, h2.symm⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.symm, h2.symm⟩, h3⟩

lemma card_E1_bad (s : Finset (HE N k)) :
    ((E1 N k).filter fun e => e.1 ∈ s ∨ e.2 ∈ s).card ≤ 2 * s.card * (k - 1) := by
  rw [filter_or]
  refine (card_union_le _ _).trans_eq ?_
  rw [card_E1_fst, card_E1_snd]; ring

/-! ## The classes -/

def cls (N k l m : ℕ) : Finset (Perm (HE N k)) :=
  (Om N k).filter fun σ => (lps σ).card = 2 * l ∧ (dts σ).card = 4 * m

lemma card_Bd_cls {l m : ℕ} {σ : Perm (HE N k)} (h : σ ∈ cls N k l m) :
    (Bd σ).card ≤ 2 * l + 4 * m := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 h
  exact (card_Bd_le σ).trans_eq (by rw [h1, h2])

/-- The number of (pair to be created, pairing containing it). -/
lemma card_loop_events (l m : ℕ) :
    (((E1 N k) ×ˢ cls N k l m).filter fun z => z.2 z.1.1 = z.1.2).card
      = (cls N k l m).card * (2 * l) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := cls N k l m)
    (fun z hz => by rw [mem_coe] at hz ⊢; exact (mem_product.1 (mem_filter.1 hz).1).2),
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨hΩ, h1, -⟩ := mem_filter.1 hσ
  rw [← h1]
  refine card_bij' (fun z _ => z.1.1) (fun a _ => ((a, σ a), σ)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_product, mem_E1] at hz
    obtain ⟨⟨⟨⟨_, h⟩, _⟩, e⟩, rfl⟩ := hz
    exact mem_filter.2 ⟨mem_univ _, by rw [e]; exact h.symm⟩
  · intro a ha
    have := (mem_filter.1 ha).2
    simp only [mem_filter, mem_product, mem_E1, and_true]
    exact ⟨⟨(Om_ne hΩ a).symm, this.symm⟩, hσ⟩
  · rintro ⟨⟨a, b⟩, τ⟩ hz
    simp only [mem_filter] at hz
    obtain ⟨⟨_, e⟩, rfl⟩ := hz
    simp only [e]
  · intro a _; rfl

/-! ## Creating a loop -/

def GoodL (σ : Perm (HE N k)) (e : HE N k × HE N k) (c : HE N k) : Prop :=
  e.1 ∉ Bd σ ∧ e.2 ∉ Bd σ ∧ c ∉ Bd σ ∧ c ∉ ({e.1, e.2, σ e.1, σ e.2} : Finset (HE N k)) ∧
    c.1 ≠ (σ e.1).1 ∧ ¬Adj σ (σ e.1).1 c.1 ∧
    (σ c).1 ≠ (σ e.2).1 ∧ ¬Adj σ (σ e.2).1 (σ c).1 ∧ ¬((σ c).1 = (σ e.1).1 ∧ c.1 = (σ e.2).1)

def swL (σ : Perm (HE N k)) (e : HE N k × HE N k) (c : HE N k) : Perm (HE N k) :=
  sc (σ e.1) c (sc e.1 e.2 σ)

lemma swL_spec {l m : ℕ} {σ : Perm (HE N k)} {e : HE N k × HE N k} {c : HE N k}
    (hσ : σ ∈ cls N k l m) (he : e ∈ E1 N k) (hg : GoodL σ e c) :
    swL σ e c ∈ cls N k (l + 1) m ∧ swL σ e c e.1 = e.2 ∧
      sw e.2 (σ e.1) (sw c (σ e.2) (swL σ e c)) = σ := by
  obtain ⟨hΩ, hl, hm⟩ := mem_filter.1 hσ
  obtain ⟨a, b⟩ := e
  obtain ⟨hab, hv⟩ := mem_E1.1 he
  obtain ⟨Ba, Bb, Bc, hc, g1, g2, g3, g4, g5⟩ := hg
  dsimp only at hab hv Ba Bb Bc hc g1 g2 g3 g4 g5
  simp only [mem_insert, mem_singleton, not_or] at hc
  obtain ⟨ca, cb, cx, cy⟩ := hc
  have inv := Om_inv hΩ
  have xa : (σ a).1 ≠ a.1 := not_lp Ba
  have yb : (σ b).1 ≠ b.1 := not_lp Bb
  have xb : σ a ≠ b := fun h => xa (by rw [h, hv])
  have ya : σ b ≠ a := fun h => yb (by rw [h, hv])
  have xy : (σ a).1 ≠ (σ b).1 := fun h => not_dt (q := b) Ba ⟨hab, hv, h, xa⟩
  have xy' : σ a ≠ σ b := fun h => hab (σ.injective h)
  have dc : σ c ≠ c := Om_ne hΩ c
  have da : σ c ≠ a := fun h => cx (by rw [← h, inv])
  have db : σ c ≠ b := fun h => cy (by rw [← h, inv])
  have dx : σ c ≠ σ a := fun h => ca (σ.injective h)
  have dy : σ c ≠ σ b := fun h => cb (σ.injective h)
  have s1 : ∀ v, sc a b σ v = if v = a then b else if v = b then a else if v = σ a then σ b
      else if v = σ b then σ a else σ v := sc_apply hΩ hab xb
  have hΩ1 : sc a b σ ∈ Om N k := sc_mem a b hΩ
  have e1x : sc a b σ (σ a) = σ b := by
    rw [s1, if_neg (Om_ne hΩ a), if_neg xb, if_pos rfl]
  have e1c : sc a b σ c = σ c := by
    rw [s1, if_neg ca, if_neg cb, if_neg cx, if_neg cy]
  have xc : σ a ≠ c := Ne.symm cx
  have yc : σ b ≠ c := Ne.symm cy
  set τ := swL σ (a, b) c with hτ
  have s2 : ∀ v, τ v = if v = σ a then c else if v = c then σ a else if v = σ b then σ c
      else if v = σ c then σ b else sc a b σ v := by
    intro v
    have := sc_apply hΩ1 xc (by rw [e1x]; exact yc) v
    rw [e1x, e1c] at this
    exact this
  have hτΩ : τ ∈ Om N k := sc_mem _ _ hΩ1
  have ta : τ a = b := by
    rw [s2, if_neg (Om_ne hΩ a).symm, if_neg (Ne.symm ca), if_neg ya.symm, if_neg da.symm, s1,
      if_pos rfl]
  have tb : τ b = a := by
    rw [← ta, Om_inv hτΩ]
  have tx : τ (σ a) = c := by rw [s2, if_pos rfl]
  have tc : τ c = σ a := by rw [← tx, Om_inv hτΩ]
  have ty : τ (σ b) = σ c := by
    rw [s2, if_neg xy'.symm, if_neg yc, if_pos rfl]
  have td : τ (σ c) = σ b := by rw [← ty, Om_inv hτΩ]
  set T : Finset (HE N k) := {a, b, σ a, c, σ b, σ c} with hT
  have hfix : ∀ v ∉ T, τ v = σ v := by
    intro v hv'
    simp only [hT, mem_insert, mem_singleton, not_or] at hv'
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hv'
    rw [s2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, s1, if_neg n1, if_neg n2, if_neg n3,
      if_neg n5]
  have hB : ∀ v ∈ T, v ∉ Bd σ := by
    intro v hv'
    simp only [hT, mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Ba, Bb, not_mem_Bd_app hΩ Ba, Bc, not_mem_Bd_app hΩ Bb, not_mem_Bd_app hΩ Bc]
  have hP : ∀ v ∈ ({a, b} : Finset (HE N k)), (τ v).1 = v.1 := by
    intro v hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with h | h
    · rw [h, ta, hv]
    · rw [h, tb, hv]
  have hN : ∀ v ∈ T, v ∉ ({a, b} : Finset (HE N k)) → (τ v).1 ≠ v.1 ∧ ¬Adj σ v.1 (τ v).1 := by
    intro v hv' hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    simp only [hT, mem_insert, mem_singleton] at hv'
    rcases hv' with h | h | h | h | h | h
    · exact absurd h hn.1
    · exact absurd h hn.2
    · rw [h, tx]; exact ⟨g1, g2⟩
    · rw [h, tc]; exact ⟨g1.symm, fun h => g2 (Adj_symm hΩ h)⟩
    · rw [h, ty]; exact ⟨g3, g4⟩
    · rw [h, td]; exact ⟨g3.symm, fun h => g4 (Adj_symm hΩ h)⟩
  have PT : ({a, b} : Finset (HE N k)) ⊆ T := by
    intro v hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with h | h <;> simp [hT, h]
  obtain ⟨El, Ed⟩ := effect T {a, b} PT hfix hB hP hN
  have E0 : (dts τ).filter (fun z => z.1 ∈ T ∧ z.2 ∈ T) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro ⟨p, q⟩ h ⟨hp, hq⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 h).2
    dsimp only at h1 h2 h3 h4 hp hq
    have key : ∀ v ∈ T, (τ v).1 ≠ v.1 →
        (v = σ a ∨ v = c ∨ v = σ b ∨ v = σ c) := by
      intro v hv' hne
      simp only [hT, mem_insert, mem_singleton] at hv'
      rcases hv' with h | h | h | h | h | h
      · exact absurd (hP v (by simp [h])) hne
      · exact absurd (hP v (by simp [h])) hne
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
    have hp' := key p hp h4
    have hq' := key q hq (by rw [← h3, ← h2]; exact h4)
    rcases hp' with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl <;>
      first
      | exact h1 rfl
      | (simp only [tx, tc, ty, td] at h2 h3; grind)
  refine ⟨mem_filter.2 ⟨hτΩ, ?_, ?_⟩, ta, ?_⟩
  · have dis : Disjoint (lps σ) {a, b} := by
      rw [disjoint_right]
      intro v hv' h
      exact hB v (PT hv') (mem_union_left _ h)
    rw [El, card_union_of_disjoint dis, hl, card_pair hab]; ring
  · rw [Ed, E0, union_empty, hm]
  · have h1 : sw c (σ b) τ = sc a b σ := by
      have : τ = sw c (σ b) (sc a b σ) := by
        rw [hτ]; show sw c (sc a b σ (σ a)) _ = _; rw [e1x]
      rw [this, sw_sw]
    change sw b (σ a) (sw c (σ b) τ) = σ
    rw [h1]
    exact sw_sw _ _ _

lemma card_goodL {l m : ℕ} (hk : 1 ≤ k) {σ : Perm (HE N k)} (hσ : σ ∈ cls N k l m) :
    (E1 N k).card * (N * k) ≤
      ((E1 N k ×ˢ (univ : Finset (HE N k))).filter fun z => GoodL σ z.1 z.2).card +
        (E1 N k).card * (3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k) := by
  have hΩ := (mem_filter.1 hσ).1
  have hB := card_Bd_cls hσ
  set B := 2 * l + 4 * m with hBd
  set R : ℕ := B + 4 + 2 * ((k + 1) * k) + k with hR
  set bc : HE N k × HE N k → Finset (HE N k) := fun e =>
    (((((Bd σ ∪ {e.1, e.2, σ e.1, σ e.2}) ∪
      univ.filter fun c : HE N k => c.1 = (σ e.1).1 ∨ Adj σ (σ e.1).1 c.1) ∪
      univ.filter fun c : HE N k => (σ c).1 = (σ e.2).1 ∨ Adj σ (σ e.2).1 (σ c).1) ∪
      univ.filter fun c : HE N k => c.1 = (σ e.2).1)) with hbc
  have cbc : ∀ e, (bc e).card ≤ R := by
    intro e
    have c4 : ({e.1, e.2, σ e.1, σ e.2} : Finset (HE N k)).card ≤ 4 := card_le_four
    have n1 := card_near σ (σ e.1).1
    have n2 : (univ.filter fun c : HE N k => (σ c).1 = (σ e.2).1 ∨
        Adj σ (σ e.2).1 (σ c).1).card ≤ (k + 1) * k := by
      rw [card_preim σ (fun h : HE N k => h.1 = (σ e.2).1 ∨ Adj σ (σ e.2).1 h.1)]
      exact card_near σ _
    have n3 := (card_at (k := k) (σ e.2).1).le
    simp only [hbc, hR]
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ n3)
    refine (card_union_le _ _).trans ?_
    rw [two_mul, ← add_assoc]
    refine Nat.add_le_add ?_ n2
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ n1)
    exact (card_union_le _ _).trans (Nat.add_le_add hB c4)
  set G := (E1 N k ×ˢ (univ : Finset (HE N k))).filter fun z => GoodL σ z.1 z.2 with hG
  set Eb := (E1 N k).filter fun e => e.1 ∈ Bd σ ∨ e.2 ∈ Bd σ with hEb
  have sub : E1 N k ×ˢ (univ : Finset (HE N k)) ⊆
      G ∪ Eb ×ˢ univ ∪ (E1 N k).biUnion fun e => (bc e).image fun c => (e, c) := by
    rintro ⟨e, c⟩ h
    have he := (mem_product.1 h).1
    by_cases hb : e.1 ∈ Bd σ ∨ e.2 ∈ Bd σ
    · exact mem_union_left _ (mem_union_right _
        (mem_product.2 ⟨mem_filter.2 ⟨he, hb⟩, mem_univ _⟩))
    by_cases hc : c ∈ bc e
    · exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_image.2 ⟨c, hc, rfl⟩⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h, ?_⟩))
    rw [not_or] at hb
    simp only [hbc, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3, c4⟩, c5, c6⟩, c7⟩ := hc
    exact ⟨hb.1, hb.2, c1, c2, c3, c4, c5, c6, fun h => c7 h.2⟩
  have h1 := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have cM : (univ : Finset (HE N k)).card = N * k := by simp
  have h2 : ((E1 N k).biUnion fun e => (bc e).image fun c => (e, c)).card
      ≤ (E1 N k).card * R := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun e _ => card_image_le.trans (cbc e)
  have h3 : Eb.card * (N * k) ≤ (E1 N k).card * (2 * B) := by
    have h4 : Eb.card ≤ 2 * B * (k - 1) :=
      (card_E1_bad (Bd σ)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB))
    calc Eb.card * (N * k) ≤ 2 * B * (k - 1) * (N * k) := Nat.mul_le_mul_right _ h4
      _ = (E1 N k).card * (2 * B) := by rw [card_E1]; ring
  rw [card_product, card_product, cM] at h1
  have h5 : (E1 N k).card * (3 * B + 4 + 2 * ((k + 1) * k) + k)
      = (E1 N k).card * (2 * B) + (E1 N k).card * R := by rw [hR]; ring
  omega

theorem loop_step {l m : ℕ} (hk : 1 ≤ k) :
    (cls N k l m).card * ((E1 N k).card * (N * k)) ≤
      (cls N k (l + 1) m).card * (2 * (l + 1)) * (N * k) ^ 2 +
      (cls N k l m).card *
        ((E1 N k).card * (3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k)) := by
  set C := cls N k l m with hC
  set P := (C ×ˢ (E1 N k ×ˢ (univ : Finset (HE N k)))).filter fun z => GoodL z.1 z.2.1 z.2.2
    with hP
  have up : P.card ≤ (cls N k (l + 1) m).card * (2 * (l + 1)) * (N * k) ^ 2 := by
    set F := ((E1 N k) ×ˢ cls N k (l + 1) m).filter fun z => z.2 z.1.1 = z.1.2 with hF
    have := card_le_card_of_injOn (s := P)
      (t := F ×ˢ ((univ : Finset (HE N k)) ×ˢ (univ : Finset (HE N k))))
      (fun z => ((z.2.1, swL z.1 z.2.1 z.2.2), (z.1 z.2.1.1, z.1 z.2.1.2))) (by
        rintro ⟨σ, e, c⟩ hz
        obtain ⟨hz1, hg⟩ := mem_filter.1 hz
        obtain ⟨hσ, hz2⟩ := mem_product.1 hz1
        have he := (mem_product.1 hz2).1
        have s := swL_spec hσ he hg
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨he, s.1⟩, s.2.1⟩,
          mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩) (by
        rintro ⟨σ, e, c⟩ hz ⟨σ', e', c'⟩ hz' h
        rw [mem_coe] at hz hz'
        obtain ⟨hz1, hg⟩ := mem_filter.1 hz
        obtain ⟨hz1', hg'⟩ := mem_filter.1 hz'
        obtain ⟨hσ, hz2⟩ := mem_product.1 hz1
        obtain ⟨hσ', hz2'⟩ := mem_product.1 hz1'
        have s := swL_spec hσ (mem_product.1 hz2).1 hg
        have s' := swL_spec hσ' (mem_product.1 hz2').1 hg'
        dsimp only at hg hg' hσ hσ' s s' h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, hτ⟩, hx, hy⟩ := h
        have hc : c = c' := by
          have key : ∀ (ρ : Perm (HE N k)) (d : HE N k), ρ ∈ cls N k l m → GoodL ρ e d →
              swL ρ e d (ρ e.1) = d := by
            intro ρ d hρ hd
            have hρΩ := (mem_filter.1 hρ).1
            obtain ⟨hab, hv⟩ := mem_E1.1 (mem_product.1 hz2).1
            have xb : ρ e.1 ≠ e.2 := fun h => not_lp hd.1 (by rw [h]; exact hv.symm)
            obtain ⟨-, -, -, hd4, -⟩ := hd
            simp only [mem_insert, mem_singleton, not_or] at hd4
            have h1 : sc e.1 e.2 ρ (ρ e.1) = ρ e.2 := by
              rw [sc_apply hρΩ hab xb, if_neg (Om_ne hρΩ _), if_neg xb, if_pos rfl]
            have h2 := sc_apply (sc_mem e.1 e.2 hρΩ) (a := ρ e.1) (b := d) (Ne.symm hd4.2.2.1)
              (by rw [h1]; exact Ne.symm hd4.2.2.2) (ρ e.1)
            rw [if_pos rfl] at h2
            exact h2
          have a := key σ c hσ hg
          have b := key σ' c' hσ' hg'
          rw [← a, ← b, hτ, hx]
        subst hc
        have hσσ : σ = σ' := by rw [← s.2.2, ← s'.2.2, hτ, hx, hy]
        subst hσσ
        rfl)
    refine this.trans_eq ?_
    rw [card_product, hF, card_loop_events, card_product]
    have cM : (univ : Finset (HE N k)).card = N * k := by simp
    rw [cM, pow_two]
  have lo : C.card * ((E1 N k).card * (N * k)) ≤ P.card +
      C.card * ((E1 N k).card * (3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k)) := by
    have e : P.card = ∑ σ ∈ C,
        ((E1 N k ×ˢ (univ : Finset (HE N k))).filter fun z => GoodL σ z.1 z.2).card := by
      rw [hP, card_filter, sum_product]
      exact sum_congr rfl fun σ _ => (card_filter _ _).symm
    rw [e, ← smul_eq_mul, ← smul_eq_mul (a := C.card), ← sum_const, ← sum_const,
      ← sum_add_distrib]
    exact sum_le_sum fun σ hσ => card_goodL hk hσ
  omega

/-! ## Creating a double edge -/

def GoodD (σ : Perm (HE N k)) (a b : HE N k × HE N k) : Prop :=
  a.1 ∉ Bd σ ∧ a.2 ∉ Bd σ ∧ b.1 ∉ Bd σ ∧ b.2 ∉ Bd σ ∧ a.1.1 ≠ b.1.1 ∧ ¬Adj σ a.1.1 b.1.1 ∧
    (σ a.1).1 ≠ (σ b.1).1 ∧ ¬Adj σ (σ a.1).1 (σ b.1).1 ∧
    (σ a.2).1 ≠ (σ b.2).1 ∧ ¬Adj σ (σ a.2).1 (σ b.2).1 ∧
    ¬((σ a.1).1 = (σ b.2).1 ∧ (σ b.1).1 = (σ a.2).1)

def swD (σ : Perm (HE N k)) (a b : HE N k × HE N k) : Perm (HE N k) := sc a.2 b.2 (sc a.1 b.1 σ)

lemma swD_spec {l m : ℕ} {σ : Perm (HE N k)} {a b : HE N k × HE N k} (hσ : σ ∈ cls N k l m)
    (ha : a ∈ E1 N k) (hb : b ∈ E1 N k) (hg : GoodD σ a b) :
    swD σ a b ∈ cls N k l (m + 1) ∧ (swD σ a b a.1 = b.1 ∧ swD σ a b a.2 = b.2) ∧
      sw b.1 (σ a.1) (sw b.2 (σ a.2) (swD σ a b)) = σ := by
  obtain ⟨hΩ, hl, hm⟩ := mem_filter.1 hσ
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨haa, hu⟩ := mem_E1.1 ha
  obtain ⟨hbb, hv⟩ := mem_E1.1 hb
  obtain ⟨A1, A2, B1, B2, uv, nuv, g1, g2, g3, g4, g5⟩ := hg
  dsimp only at haa hu hbb hv A1 A2 B1 B2 uv nuv g1 g2 g3 g4 g5
  have inv := Om_inv hΩ
  have x1u : (σ a1).1 ≠ a1.1 := not_lp A1
  have x2u : (σ a2).1 ≠ a2.1 := not_lp A2
  have y1v : (σ b1).1 ≠ b1.1 := not_lp B1
  have y2v : (σ b2).1 ≠ b2.1 := not_lp B2
  have x12 : (σ a1).1 ≠ (σ a2).1 := fun h => not_dt (q := a2) A1 ⟨haa, hu, h, x1u⟩
  have y12 : (σ b1).1 ≠ (σ b2).1 := fun h => not_dt (q := b2) B1 ⟨hbb, hv, h, y1v⟩
  have x1v : (σ a1).1 ≠ b1.1 := fun h => nuv ⟨a1, rfl, h⟩
  have x2v : (σ a2).1 ≠ b1.1 := fun h => nuv ⟨a2, hu.symm, h⟩
  have y1u : (σ b1).1 ≠ a1.1 := fun h => nuv (Adj_symm hΩ ⟨b1, rfl, h⟩)
  have y2u : (σ b2).1 ≠ a1.1 := fun h => nuv (Adj_symm hΩ ⟨b2, hv.symm, h⟩)
  have ne : ∀ p q : HE N k, p.1 ≠ q.1 → p ≠ q := fun p q h e => h (by rw [e])
  have n1 : a1 ≠ b1 := ne _ _ uv
  have n2 : a2 ≠ b2 := ne _ _ (by rw [← hu, ← hv]; exact uv)
  have n3 : σ a1 ≠ b1 := ne _ _ x1v
  have n4 : σ a2 ≠ b2 := ne _ _ (by rw [← hv]; exact x2v)
  have s1 : ∀ v, sc a1 b1 σ v = if v = a1 then b1 else if v = b1 then a1 else
      if v = σ a1 then σ b1 else if v = σ b1 then σ a1 else σ v := sc_apply hΩ n1 n3
  have hΩ1 : sc a1 b1 σ ∈ Om N k := sc_mem a1 b1 hΩ
  have c1 : a2 ≠ a1 := haa.symm
  have c2 : a2 ≠ b1 := ne _ _ (by rw [← hu]; exact uv)
  have c3 : a2 ≠ σ a1 := ne _ _ (by rw [← hu]; exact x1u.symm)
  have c4 : a2 ≠ σ b1 := ne _ _ (by rw [← hu]; exact y1u.symm)
  have d1 : b2 ≠ a1 := ne _ _ (by rw [← hv]; exact uv.symm)
  have d2 : b2 ≠ b1 := hbb.symm
  have d3 : b2 ≠ σ a1 := ne _ _ (by rw [← hv]; exact x1v.symm)
  have d4 : b2 ≠ σ b1 := ne _ _ (by rw [← hv]; exact y1v.symm)
  have e2 : sc a1 b1 σ a2 = σ a2 := by
    rw [s1, if_neg c1, if_neg c2, if_neg c3, if_neg c4]
  have f2 : sc a1 b1 σ b2 = σ b2 := by
    rw [s1, if_neg d1, if_neg d2, if_neg d3, if_neg d4]
  set τ := swD σ (a1, a2) (b1, b2) with hτ
  have s2 : ∀ v, τ v = if v = a2 then b2 else if v = b2 then a2 else if v = σ a2 then σ b2
      else if v = σ b2 then σ a2 else sc a1 b1 σ v := by
    intro v
    have := sc_apply hΩ1 n2 (by rw [e2]; exact n4) v
    rw [e2, f2] at this
    exact this
  have hτΩ : τ ∈ Om N k := sc_mem _ _ hΩ1
  have m1 : a1 ≠ σ a2 := ne _ _ (by rw [hu]; exact x2u.symm)
  have m2 : a1 ≠ σ b2 := ne _ _ y2u.symm
  have m3 : b1 ≠ σ a2 := ne _ _ x2v.symm
  have m4 : b1 ≠ σ b2 := ne _ _ (by rw [hv]; exact y2v.symm)
  have m5 : σ a1 ≠ a2 := c3.symm
  have m6 : σ a1 ≠ b2 := d3.symm
  have m7 : σ a1 ≠ σ a2 := fun h => haa (σ.injective h)
  have m8 : σ a1 ≠ σ b2 := fun h => d1 (σ.injective h).symm
  have m9 : σ b1 ≠ a2 := c4.symm
  have m10 : σ b1 ≠ b2 := d4.symm
  have m11 : σ b1 ≠ σ a2 := fun h => c2 (σ.injective h).symm
  have m12 : σ b1 ≠ σ b2 := fun h => hbb (σ.injective h)
  have t1 : τ a1 = b1 := by
    rw [s2, if_neg haa, if_neg d1.symm, if_neg m1, if_neg m2, s1, if_pos rfl]
  have t2 : τ b1 = a1 := by rw [← t1, Om_inv hτΩ]
  have t3 : τ a2 = b2 := by rw [s2, if_pos rfl]
  have t4 : τ b2 = a2 := by rw [← t3, Om_inv hτΩ]
  have t5 : τ (σ a1) = σ b1 := by
    rw [s2, if_neg m5, if_neg m6, if_neg m7, if_neg m8, s1, if_neg (Om_ne hΩ a1), if_neg n3,
      if_pos rfl]
  have t6 : τ (σ b1) = σ a1 := by rw [← t5, Om_inv hτΩ]
  have t7 : τ (σ a2) = σ b2 := by
    rw [s2, if_neg (Om_ne hΩ a2), if_neg n4, if_pos rfl]
  have t8 : τ (σ b2) = σ a2 := by rw [← t7, Om_inv hτΩ]
  set T : Finset (HE N k) := {a1, a2, b1, b2, σ a1, σ a2, σ b1, σ b2} with hT
  have hfix : ∀ v ∉ T, τ v = σ v := by
    intro v hv'
    simp only [hT, mem_insert, mem_singleton, not_or] at hv'
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hv'
    rw [s2, if_neg p2, if_neg p4, if_neg p6, if_neg p8, s1, if_neg p1, if_neg p3, if_neg p5,
      if_neg p7]
  have hB : ∀ v ∈ T, v ∉ Bd σ := by
    intro v hv'
    simp only [hT, mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [A1, A2, B1, B2, not_mem_Bd_app hΩ A1, not_mem_Bd_app hΩ A2, not_mem_Bd_app hΩ B1,
      not_mem_Bd_app hΩ B2]
  have hN : ∀ v ∈ T, v ∉ (∅ : Finset (HE N k)) → (τ v).1 ≠ v.1 ∧ ¬Adj σ v.1 (τ v).1 := by
    intro v hv' _
    simp only [hT, mem_insert, mem_singleton] at hv'
    have nvu : ¬Adj σ b1.1 a1.1 := fun h => nuv (Adj_symm hΩ h)
    rcases hv' with h | h | h | h | h | h | h | h <;> rw [h]
    · rw [t1]; exact ⟨uv.symm, nuv⟩
    · rw [t3, ← hu, ← hv]; exact ⟨uv.symm, nuv⟩
    · rw [t2]; exact ⟨uv, nvu⟩
    · rw [t4, ← hu, ← hv]; exact ⟨uv, nvu⟩
    · rw [t5]; exact ⟨g1.symm, g2⟩
    · rw [t7]; exact ⟨g3.symm, g4⟩
    · rw [t6]; exact ⟨g1, fun h => g2 (Adj_symm hΩ h)⟩
    · rw [t8]; exact ⟨g3, fun h => g4 (Adj_symm hΩ h)⟩
  obtain ⟨El, Ed⟩ := effect T ∅ (empty_subset _) hfix hB (by simp) hN
  set W : Finset (HE N k × HE N k) := {(a1, a2), (a2, a1), (b1, b2), (b2, b1)} with hW
  have inT : a1 ∈ T ∧ a2 ∈ T ∧ b1 ∈ T ∧ b2 ∈ T := by simp [hT]
  have E0 : (dts τ).filter (fun z => z.1 ∈ T ∧ z.2 ∈ T) = W := by
    ext ⟨p, q⟩
    simp only [hW, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hp, hq⟩
      obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 h).2
      dsimp only at h1 h2 h3 h4 hp hq
      simp only [hT, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl h1
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        | (exfalso; simp only [t1, t2, t3, t4, t5, t6, t7, t8] at h2 h3; grind)
    · have k1 : IsDt τ a1 a2 := ⟨haa, hu, by rw [t1, t3]; exact hv, by rw [t1]; exact uv.symm⟩
      have k2 : IsDt τ b1 b2 := ⟨hbb, hv, by rw [t2, t4]; exact hu, by rw [t2]; exact uv⟩
      have mk : ∀ p q, IsDt τ p q → (p, q) ∈ dts τ := fun p q h =>
        mem_filter.2 ⟨mem_univ _, h⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨mk _ _ k1, inT.1, inT.2.1⟩
      · exact ⟨mk _ _ (IsDt_symm k1), inT.2.1, inT.1⟩
      · exact ⟨mk _ _ k2, inT.2.2.1, inT.2.2.2⟩
      · exact ⟨mk _ _ (IsDt_symm k2), inT.2.2.2, inT.2.2.1⟩
  have cW : W.card = 4 := by
    rw [hW, card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · simp [hbb]
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => c2 h.1, fun h => n2 h.1⟩
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => haa h.1, fun h => n1 h.1, fun h => d1.symm h.1⟩
  refine ⟨mem_filter.2 ⟨hτΩ, ?_, ?_⟩, ⟨t1, t3⟩, ?_⟩
  · rw [El, union_empty, hl]
  · have dis : Disjoint (dts σ) W := by
      rw [← E0, disjoint_right]
      intro z hz h
      have := (mem_filter.1 hz).2.1
      exact not_dt (hB _ this) (mem_filter.1 h).2
    rw [Ed, E0, card_union_of_disjoint dis, hm, cW]; ring
  · have h1 : sw b2 (σ a2) τ = sc a1 b1 σ := by
      have : τ = sw b2 (σ a2) (sc a1 b1 σ) := by
        rw [hτ]; show sw b2 (sc a1 b1 σ a2) _ = _; rw [e2]
      rw [this, sw_sw]
    change sw b1 (σ a1) (sw b2 (σ a2) τ) = σ
    rw [h1]
    exact sw_sw _ _ _

lemma card_dt_events (l m : ℕ) :
    (((E1 N k) ×ˢ cls N k l m).filter fun z => (z.2 z.1.1).1 ≠ z.1.1.1 ∧
        (z.2 z.1.1).1 = (z.2 z.1.2).1).card = (cls N k l m).card * (4 * m) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := cls N k l m)
    (fun z hz => by rw [mem_coe] at hz ⊢; exact (mem_product.1 (mem_filter.1 hz).1).2),
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨-, -, h1⟩ := mem_filter.1 hσ
  rw [← h1]
  refine card_bij' (fun z _ => z.1) (fun a _ => (a, σ)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_product, mem_E1] at hz
    obtain ⟨⟨⟨⟨h, h'⟩, _⟩, e1, e2⟩, rfl⟩ := hz
    exact mem_filter.2 ⟨mem_univ _, h, h', e2, e1⟩
  · intro a ha
    obtain ⟨h, h', e2, e1⟩ := (mem_filter.1 ha).2
    simp only [mem_filter, mem_product, mem_E1, and_true]
    exact ⟨⟨⟨h, h'⟩, hσ⟩, e1, e2⟩
  · rintro ⟨a, τ⟩ hz
    simp only [mem_filter] at hz
    obtain ⟨-, rfl⟩ := hz
    rfl
  · intro a _; rfl

lemma card_E1_over (u : Fin N) :
    ((E1 N k).filter fun e => e.1.1 = u).card = k * (k - 1) := by
  have h := card_E1_fst (univ.filter fun h : HE N k => h.1 = u)
  rw [card_at] at h
  simpa only [mem_filter, mem_univ, true_and] using h

/-- Pairs at a vertex lying in `s`. -/
lemma card_E1_vset (s : Finset (Fin N)) :
    ((E1 N k).filter fun e => e.1.1 ∈ s).card = s.card * k * (k - 1) := by
  have h := card_E1_fst (univ.filter fun h : HE N k => h.1 ∈ s)
  rw [card_over] at h
  simpa only [mem_filter, mem_univ, true_and] using h

lemma card_goodD {l m : ℕ} {σ : Perm (HE N k)} (hσ : σ ∈ cls N k l m) :
    (E1 N k).card * (E1 N k).card ≤
      ((E1 N k ×ˢ E1 N k).filter fun z => GoodD σ z.1 z.2).card +
        (E1 N k).card * ((k - 1) * (4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k)) := by
  have hΩ := (mem_filter.1 hσ).1
  have hB := card_Bd_cls hσ
  set B := 2 * l + 4 * m with hBd
  set bad := (E1 N k).filter fun e => e.1 ∈ Bd σ ∨ e.2 ∈ Bd σ with hbad
  have cbad : bad.card ≤ 2 * B * (k - 1) :=
    (card_E1_bad (Bd σ)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB))
  set bq : HE N k × HE N k → Finset (HE N k × HE N k) := fun a =>
    ((((bad ∪ (E1 N k).filter fun b => b.1.1 ∈ insert a.1.1 (nbhd σ a.1.1)) ∪
      (E1 N k).filter fun b => b.1 ∈ univ.filter fun c : HE N k =>
        (σ c).1 = (σ a.1).1 ∨ Adj σ (σ a.1).1 (σ c).1) ∪
      (E1 N k).filter fun b => b.2 ∈ univ.filter fun c : HE N k =>
        (σ c).1 = (σ a.2).1 ∨ Adj σ (σ a.2).1 (σ c).1) ∪
      (E1 N k).filter fun b => b.2 ∈ univ.filter fun c : HE N k => (σ c).1 = (σ a.1).1)
    with hbq
  have cbq : ∀ a, (bq a).card ≤ (k - 1) * (2 * B + 3 * k ^ 2 + 4 * k) := by
    intro a
    have near : ∀ u : Fin N, (univ.filter fun c : HE N k =>
        (σ c).1 = u ∨ Adj σ u (σ c).1).card ≤ (k + 1) * k := by
      intro u
      rw [card_preim σ (fun h : HE N k => h.1 = u ∨ Adj σ u h.1)]
      exact card_near σ u
    have p2 : ((E1 N k).filter fun b => b.1.1 ∈ insert a.1.1 (nbhd σ a.1.1)).card
        ≤ (k + 1) * k * (k - 1) := by
      rw [card_E1_vset]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((card_insert_le _ _).trans (Nat.add_le_add_right (card_nbhd σ _) 1)))
    have p3 := (card_E1_fst (univ.filter fun c : HE N k =>
      (σ c).1 = (σ a.1).1 ∨ Adj σ (σ a.1).1 (σ c).1)).le.trans
      (Nat.mul_le_mul_right _ (near (σ a.1).1))
    have p4 := (card_E1_snd (univ.filter fun c : HE N k =>
      (σ c).1 = (σ a.2).1 ∨ Adj σ (σ a.2).1 (σ c).1)).le.trans
      (Nat.mul_le_mul_right _ (near (σ a.2).1))
    have p5 : ((E1 N k).filter fun b => b.2 ∈ univ.filter fun c : HE N k =>
        (σ c).1 = (σ a.1).1).card ≤ k * (k - 1) := by
      rw [card_E1_snd, card_preim σ (fun h : HE N k => h.1 = (σ a.1).1), card_at]
    have tot : (k - 1) * (2 * B + 3 * k ^ 2 + 4 * k)
        = 2 * B * (k - 1) + (k + 1) * k * (k - 1) + (k + 1) * k * (k - 1)
          + (k + 1) * k * (k - 1) + k * (k - 1) := by ring
    rw [tot]
    simp only [hbq]
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ p5)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ p4)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ p3)
    exact (card_union_le _ _).trans (Nat.add_le_add cbad p2)
  set G := (E1 N k ×ˢ E1 N k).filter fun z => GoodD σ z.1 z.2 with hG
  have sub : E1 N k ×ˢ E1 N k ⊆
      G ∪ bad ×ˢ E1 N k ∪ (E1 N k).biUnion fun a => (bq a).image fun b => (a, b) := by
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.1 h
    by_cases hab : a.1 ∈ Bd σ ∨ a.2 ∈ Bd σ
    · exact mem_union_left _ (mem_union_right _
        (mem_product.2 ⟨mem_filter.2 ⟨ha, hab⟩, hb⟩))
    by_cases hc : b ∈ bq a
    · exact mem_union_right _ (mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨b, hc, rfl⟩⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h, ?_⟩))
    rw [not_or] at hab
    have m0 : ∀ (s : Finset (HE N k × HE N k)) (p : HE N k × HE N k → Prop) [DecidablePred p],
        b ∉ (E1 N k).filter p → ¬p b := fun _ p _ h hp => h (mem_filter.2 ⟨hb, hp⟩)
    simp only [hbq, mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
    have d1 := m0 ∅ _ c1
    have d2 := m0 ∅ _ c2
    have d3 := m0 ∅ _ c3
    have d4 := m0 ∅ _ c4
    have d5 := m0 ∅ _ c5
    rw [not_or] at d1
    simp only [mem_insert, mem_nbhd, not_or] at d2
    simp only [mem_filter, mem_univ, true_and, not_or] at d3 d4 d5
    exact ⟨hab.1, hab.2, d1.1, d1.2, Ne.symm d2.1, d2.2, Ne.symm d3.1, d3.2, Ne.symm d4.1, d4.2,
      fun h => d5 h.1.symm⟩
  have h1 := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h2 : ((E1 N k).biUnion fun a => (bq a).image fun b => (a, b)).card
      ≤ (E1 N k).card * ((k - 1) * (2 * B + 3 * k ^ 2 + 4 * k)) := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul (a := (E1 N k).card), ← sum_const]
    exact sum_le_sum fun a _ => card_image_le.trans (cbq a)
  rw [card_product, card_product] at h1
  have h3 : bad.card * (E1 N k).card ≤ (E1 N k).card * ((k - 1) * (2 * B)) := by
    calc bad.card * (E1 N k).card ≤ 2 * B * (k - 1) * (E1 N k).card := Nat.mul_le_mul_right _ cbad
      _ = _ := by ring
  have h4 : (E1 N k).card * ((k - 1) * (4 * B + 3 * k ^ 2 + 4 * k))
      = (E1 N k).card * ((k - 1) * (2 * B))
        + (E1 N k).card * ((k - 1) * (2 * B + 3 * k ^ 2 + 4 * k)) := by ring
  omega

theorem dbl_step {l m : ℕ} :
    (cls N k l m).card * ((E1 N k).card * (E1 N k).card) ≤
      (cls N k l (m + 1)).card * (4 * (m + 1)) * (N * k) ^ 2 +
      (cls N k l m).card *
        ((E1 N k).card * ((k - 1) * (4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k))) := by
  set C := cls N k l m with hC
  set P := (C ×ˢ (E1 N k ×ˢ E1 N k)).filter fun z => GoodD z.1 z.2.1 z.2.2 with hP
  have up : P.card ≤ (cls N k l (m + 1)).card * (4 * (m + 1)) * (N * k) ^ 2 := by
    set F := ((E1 N k) ×ˢ cls N k l (m + 1)).filter fun z => (z.2 z.1.1).1 ≠ z.1.1.1 ∧
      (z.2 z.1.1).1 = (z.2 z.1.2).1 with hF
    have := card_le_card_of_injOn (s := P)
      (t := F ×ˢ ((univ : Finset (HE N k)) ×ˢ (univ : Finset (HE N k))))
      (fun z => ((z.2.1, swD z.1 z.2.1 z.2.2), (z.1 z.2.1.1, z.1 z.2.1.2))) (by
        rintro ⟨σ, a, b⟩ hz
        obtain ⟨hz1, hg⟩ := mem_filter.1 hz
        obtain ⟨hσ, hz2⟩ := mem_product.1 hz1
        obtain ⟨ha, hb⟩ := mem_product.1 hz2
        dsimp only at hσ ha hb hg
        have s := swD_spec hσ ha hb hg
        have uv : a.1.1 ≠ b.1.1 := hg.2.2.2.2.1
        have hv := (mem_E1.1 hb).2
        refine mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨ha, s.1⟩, ?_, ?_⟩,
          mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩
        · dsimp only; rw [s.2.1.1]; exact uv.symm
        · dsimp only; rw [s.2.1.1, s.2.1.2]; exact hv) (by
        rintro ⟨σ, a, b⟩ hz ⟨σ', a', b'⟩ hz' h
        rw [mem_coe] at hz hz'
        obtain ⟨hz1, hg⟩ := mem_filter.1 hz
        obtain ⟨hz1', hg'⟩ := mem_filter.1 hz'
        obtain ⟨hσ, hz2⟩ := mem_product.1 hz1
        obtain ⟨hσ', hz2'⟩ := mem_product.1 hz1'
        obtain ⟨ha, hb⟩ := mem_product.1 hz2
        obtain ⟨ha', hb'⟩ := mem_product.1 hz2'
        dsimp only at hσ ha hb hg hσ' ha' hb' hg' h
        have s := swD_spec hσ ha hb hg
        have s' := swD_spec hσ' ha' hb' hg'
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, hτ⟩, hx, hy⟩ := h
        have hbb : b = b' := by
          refine Prod.ext ?_ ?_
          · rw [← s.2.1.1, ← s'.2.1.1, hτ]
          · rw [← s.2.1.2, ← s'.2.1.2, hτ]
        subst hbb
        have hσσ : σ = σ' := by rw [← s.2.2, ← s'.2.2, hτ, hx, hy]
        subst hσσ
        rfl)
    refine this.trans_eq ?_
    rw [card_product, hF, card_dt_events, card_product]
    have cM : (univ : Finset (HE N k)).card = N * k := by simp
    rw [cM, pow_two]
  have lo : C.card * ((E1 N k).card * (E1 N k).card) ≤ P.card +
      C.card * ((E1 N k).card * ((k - 1) * (4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k))) := by
    have e : P.card = ∑ σ ∈ C,
        ((E1 N k ×ˢ E1 N k).filter fun z => GoodD σ z.1 z.2).card := by
      rw [hP, card_filter, sum_product]
      exact sum_congr rfl fun σ _ => (card_filter _ _).symm
    rw [e, ← smul_eq_mul, ← smul_eq_mul (a := C.card), ← sum_const, ← sum_const,
      ← sum_add_distrib]
    exact sum_le_sum fun σ hσ => card_goodD hσ
  omega

end

end OneFactorizations.SparseUpper
