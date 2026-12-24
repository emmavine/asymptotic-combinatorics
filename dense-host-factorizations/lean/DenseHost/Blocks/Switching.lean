module

public import DenseHost.Blocks.Paths

@[expose] public section

/-!
# Simplicity, part 2: the weight `x^T` and the two switching inequalities

`T ω` counts the ordered quadruples of places forming a double link of `ω`. A matching with a link `xy` is exchanged
along three of its other links `u_i v_i`: the four links `x u₁, v₁ u₂, v₂ u₃, v₃ y` replace `xy, u_i v_i`.
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {κ : Type} {G : SimpleGraph (Fin N)} {lab : Pl N k → κ}

/-! ## Rewiring eight places -/

/-- Change the links of the places `e i` to those given by `π` on the indices. -/
def rew {α : Type*} [DecidableEq α] {n : ℕ} (e : Fin n → α) (π : Fin n → Fin n) (ω : α → α) (a : α) : α :=
  if h : ∃ i, e i = a then e (π h.choose) else ω a

section Rew

variable {α : Type*} [DecidableEq α] {n : ℕ} {e : Fin n → α} {π π' : Fin n → Fin n} {ω : α → α}

lemma rew_in (he : Function.Injective e) (i : Fin n) : rew e π ω (e i) = e (π i) := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  unfold rew
  rw [dif_pos h, he h.choose_spec]

lemma rew_out {a : α} (h : ∀ i, e i ≠ a) : rew e π ω a = ω a :=
  dif_neg fun ⟨i, hi⟩ => h i hi

lemma out_closed (he : Function.Injective e) (hπ : ∀ i, π (π i) = i) (hω : ∀ a, ω (ω a) = a)
    (hm : ∀ i, ω (e i) = e (π i)) {a : α} (h : ∀ i, e i ≠ a) : ∀ i, e i ≠ ω a := by
  intro i hi
  refine h (π i) ?_
  rw [← hm, hi, hω]

lemma rew_invol (he : Function.Injective e) (hπ : ∀ i, π (π i) = i) (hπ' : ∀ i, π' (π' i) = i)
    (hω : ∀ a, ω (ω a) = a) (hm : ∀ i, ω (e i) = e (π i)) : ∀ a, rew e π' ω (rew e π' ω a) = a := by
  intro a
  by_cases h : ∃ i, e i = a
  · obtain ⟨i, rfl⟩ := h
    rw [rew_in he, rew_in he, hπ']
  · rw [not_exists] at h
    rw [rew_out h, rew_out (out_closed he hπ hω hm h), hω]

lemma rew_back (he : Function.Injective e) (hπ : ∀ i, π (π i) = i) (hω : ∀ a, ω (ω a) = a)
    (hm : ∀ i, ω (e i) = e (π i)) : rew e π (rew e π' ω) = ω := by
  funext a
  by_cases h : ∃ i, e i = a
  · obtain ⟨i, rfl⟩ := h
    rw [rew_in he, hm]
  · rw [not_exists] at h
    rw [rew_out h, rew_out h]

end Rew

/-- The old links `xy, u₁v₁, u₂v₂, u₃v₃` of the tuple `(x,y,u₁,v₁,u₂,v₂,u₃,v₃)`. -/
def pO : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]

/-- The new links `x u₁, v₁ u₂, v₂ u₃, v₃ y`. -/
def pN : Fin 8 → Fin 8 := ![2, 7, 0, 4, 3, 6, 5, 1]

lemma pO_pO (i : Fin 8) : pO (pO i) = i := by revert i; decide

lemma pN_pN (i : Fin 8) : pN (pN i) = i := by revert i; decide

/-- Matchings of places, as functions. -/
def Om (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) : Prop :=
  (∀ a, ω (ω a) = a) ∧ ∀ a, LK G lab a (ω a)

/-- The matching obtained by rewiring. -/
def rewP (e : Fin 8 → Pl N k) (π : Fin 8 → Fin 8) (ω : Perm (Pl N k)) : Perm (Pl N k) :=
  if h : Function.Involutive (rew e π ω) then h.toPerm _ else ω

lemma rewP_spec {e : Fin 8 → Pl N k} {π π' : Fin 8 → Fin 8} {ω : Perm (Pl N k)} (he : Function.Injective e)
    (hπ : ∀ i, π (π i) = i) (hπ' : ∀ i, π' (π' i) = i) (hω : ∀ a, ω (ω a) = a) (hm : ∀ i, ω (e i) = e (π i)) :
    (∀ a, rewP e π' ω a = rew e π' ω a) ∧ (∀ i, rewP e π' ω (e i) = e (π' i)) ∧
      (∀ a, (∀ i, e i ≠ a) → rewP e π' ω a = ω a) ∧ (∀ a, rewP e π' ω (rewP e π' ω a) = a) ∧
      rewP e π (rewP e π' ω) = ω := by
  have inv : Function.Involutive (rew e π' ω) := rew_invol he hπ hπ' hω hm
  have h1 : ∀ a, rewP e π' ω a = rew e π' ω a := fun a => by
    unfold rewP; rw [dif_pos inv]; rfl
  have h1' : ⇑(rewP e π' ω) = rew e π' ω := funext h1
  refine ⟨h1, fun i => by rw [h1, rew_in he], fun a h => by rw [h1, rew_out h], fun a => by rw [h1, h1, inv a], ?_⟩
  have h2 : rew e π (rewP e π' ω) = ω := by rw [h1', rew_back he hπ hω hm]
  have inv2 : Function.Involutive (rew e π (rewP e π' ω)) := by rw [h2]; exact hω
  refine Equiv.ext fun a => ?_
  unfold rewP at h2 inv2 ⊢
  rw [dif_pos inv2]
  exact congrFun h2 a

/-! ## Double links -/

/-- `((a,b),(a',b'))`: two potential links `aa'`, `bb'` forming a double link. -/
def IsQ (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (q : (Pl N k × Pl N k) × (Pl N k × Pl N k)) : Prop :=
  q.1.1 ≠ q.1.2 ∧ q.1.1.1 = q.1.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.1.1 = q.2.2.1 ∧ LK G lab q.1.1 q.2.1 ∧
    LK G lab q.1.2 q.2.2

def quads (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) : Finset ((Pl N k × Pl N k) × (Pl N k × Pl N k)) :=
  univ.filter (IsQ G lab)

/-- The double links of `ω`. -/
def pres (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) :
    Finset ((Pl N k × Pl N k) × (Pl N k × Pl N k)) :=
  (quads G lab).filter fun q => ω q.1.1 = q.2.1 ∧ ω q.1.2 = q.2.2

def Tn4 (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (ω : Perm (Pl N k)) : ℕ := (pres G lab ω).card

lemma mem_pres {ω : Perm (Pl N k)} {q : (Pl N k × Pl N k) × (Pl N k × Pl N k)} :
    q ∈ pres G lab ω ↔ IsQ G lab q ∧ ω q.1.1 = q.2.1 ∧ ω q.1.2 = q.2.2 := by
  simp [pres, quads]

/-- The four ordered quadruples of the double link `{xy, bb'}`. -/
def four (x y b b' : Pl N k) : Finset ((Pl N k × Pl N k) × (Pl N k × Pl N k)) :=
  {((x, b), (y, b')), ((b, x), (b', y)), ((y, b'), (x, b)), ((b', y), (b, x))}

lemma four_le (x y b b' : Pl N k) : (four x y b b').card ≤ 4 := by
  unfold four
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- A double link given by its two links. -/
structure Dbl (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (x y b b' : Pl N k) : Prop where
  xy : LK G lab x y
  bb : LK G lab b b'
  ne : x ≠ b
  vx : x.1 = b.1
  ne' : y ≠ b'
  vy : y.1 = b'.1

lemma Dbl.distinct {x y b b' : Pl N k} (h : Dbl G lab x y b b') : x ≠ y ∧ x ≠ b' ∧ b ≠ y ∧ b ≠ b' := by
  have hv : x.1 ≠ y.1 := h.xy.2.ne
  exact ⟨fun e => hv (by rw [e]), fun e => hv (by rw [h.vy, e]), fun e => hv (by rw [h.vx, e]),
    fun e => hv (by rw [h.vx, h.vy, e])⟩

lemma four_card {x y b b' : Pl N k} (h : Dbl G lab x y b b') : (four x y b b').card = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.distinct
  have h5 := h.ne
  have h6 := h.ne'
  unfold four
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton, Prod.mk.injEq]
    exact fun h => h6 h.1.1
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => h3 h.1.1, fun h => h4 h.1.1⟩
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => h5 h.1.1, fun h => h1 h.1.1, fun h => h2 h.1.1⟩

lemma four_sub {x y b b' : Pl N k} (h : Dbl G lab x y b b') {ω : Perm (Pl N k)} (hω : ∀ a, ω (ω a) = a)
    (h1 : ω x = y) (h2 : ω b = b') : four x y b b' ⊆ pres G lab ω := by
  have h3 : ω y = x := by rw [← h1, hω]
  have h4 : ω b' = b := by rw [← h2, hω]
  intro q hq
  simp only [four, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rw [mem_pres]
  · exact ⟨⟨h.ne, h.vx, h.ne', h.vy, h.xy, h.bb⟩, h1, h2⟩
  · exact ⟨⟨h.ne.symm, h.vx.symm, h.ne'.symm, h.vy.symm, h.bb, h.xy⟩, h2, h1⟩
  · exact ⟨⟨h.ne', h.vy, h.ne, h.vx, LK_symm h.xy, LK_symm h.bb⟩, h3, h4⟩
  · exact ⟨⟨h.ne'.symm, h.vy.symm, h.ne.symm, h.vx.symm, LK_symm h.bb, LK_symm h.xy⟩, h4, h3⟩

/-- Some link of `ω` joins the vertices of `s` and `t`. -/
def Jn (ω : Perm (Pl N k)) (s t : Pl N k) : Prop := ∃ w, w.1 = s.1 ∧ (ω w).1 = t.1

lemma Jn_symm {ω : Perm (Pl N k)} (hω : ∀ a, ω (ω a) = a) {s t : Pl N k} (h : Jn ω s t) : Jn ω t s := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨ω w, h2, by rw [hω]; exact h1⟩

/-- A double link of `ω` with a place in the range of an injective-on-vertices tuple comes from a parallel link
outside the range. -/
lemma pres_hit {ω ω0 : Perm (Pl N k)} {e : Fin 8 → Pl N k} {π : Fin 8 → Fin 8}
    (hv : Function.Injective fun i => (e i).1) (hm : ∀ i, ω (e i) = e (π i))
    (ho : ∀ a, (∀ i, e i ≠ a) → ω a = ω0 a) {s t s' t' : Pl N k} (hq : IsQ G lab ((s, s'), (t, t')))
    (h1 : ω s = t) (h2 : ω s' = t') {i : Fin 8} (hi : e i = s) :
    (∀ j, e j ≠ s') ∧ ω0 s' = t' ∧ s'.1 = (e i).1 ∧ t'.1 = (e (π i)).1 ∧ t = e (π i) ∧ Jn ω0 (e i) (e (π i)) := by
  obtain ⟨n1, v1, n2, v2, -, -⟩ := hq
  simp only at n1 v1 n2 v2
  have hs' : ∀ j, e j ≠ s' := by
    intro j hj
    have : j = i := hv (show (e j).1 = (e i).1 by rw [hj, hi, v1])
    exact n1 (by rw [← hi, ← hj, this])
  have a1 : ω0 s' = t' := by rw [← ho s' hs', h2]
  have a2 : t = e (π i) := by rw [← h1, ← hi, hm]
  have a3 : s'.1 = (e i).1 := by rw [hi, v1]
  have a4 : t'.1 = (e (π i)).1 := by rw [← v2, a2]
  exact ⟨hs', a1, a3, a4, a2, s', a3, by rw [a1, a4]⟩

lemma IsQ_swap {s s' t t' : Pl N k} (h : IsQ G lab ((s, s'), (t, t'))) : IsQ G lab ((s', s), (t', t)) :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-! ## The sets of matchings with imposed links -/

variable (G lab) in
/-- The matchings containing the links of `R`. -/
def OmR (R : Finset (Pl N k × Pl N k)) : Finset (Perm (Pl N k)) :=
  (pms G lab).filter fun ω => ∀ r ∈ R, ω r.1 = r.2

def Rp (R : Finset (Pl N k × Pl N k)) : Finset (Pl N k) := R.image Prod.fst ∪ R.image Prod.snd

lemma Rp_card (R : Finset (Pl N k × Pl N k)) : (Rp R).card ≤ 2 * R.card := by
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := R) (f := Prod.fst)
  have h2 := card_image_le (s := R) (f := Prod.snd)
  omega

lemma mem_OmR {R : Finset (Pl N k × Pl N k)} {ω : Perm (Pl N k)} :
    ω ∈ OmR G lab R ↔ Om G lab ω ∧ ∀ r ∈ R, ω r.1 = r.2 := by
  simp [OmR, pms, Om]

lemma Rp_closed {R : Finset (Pl N k × Pl N k)} {ω : Perm (Pl N k)} (h : ω ∈ OmR G lab R) {a : Pl N k}
    (ha : a ∈ Rp R) : ω a ∈ Rp R := by
  rw [mem_OmR] at h
  simp only [Rp, mem_union, mem_image] at ha ⊢
  rcases ha with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact Or.inr ⟨r, hr, (h.2 r hr).symm⟩
  · refine Or.inl ⟨r, hr, ?_⟩
    rw [← h.2 r hr, h.1.1]

lemma Rp_notin {R : Finset (Pl N k × Pl N k)} {ω : Perm (Pl N k)} (h : ω ∈ OmR G lab R) {a : Pl N k}
    (ha : a ∉ Rp R) : ω a ∉ Rp R := fun h' => ha (by
  have := Rp_closed h h'
  rwa [(mem_OmR.1 h).1.1] at this)

/-! ## The switching -/

/-- Data of a switching of `ω` which contains `xy`. -/
structure Fw (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (R : Finset (Pl N k × Pl N k)) (x y : Pl N k)
    (ω : Perm (Pl N k)) (e : Fin 8 → Pl N k) : Prop where
  e0 : e 0 = x
  e1 : e 1 = y
  vinj : Function.Injective fun i => (e i).1
  old : ∀ i, ω (e i) = e (pO i)
  out : ∀ i : Fin 8, 2 ≤ (i : ℕ) → e i ∉ Rp R
  new : ∀ i, LK G lab (e i) (e (pN i))
  free : ∀ i, ¬ Jn ω (e i) (e (pN i))

/-- Data of a switching of `ω'` which does not contain `xy`. -/
structure Bw (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (R : Finset (Pl N k × Pl N k)) (x y : Pl N k)
    (ω : Perm (Pl N k)) (e : Fin 8 → Pl N k) : Prop where
  e0 : e 0 = x
  e1 : e 1 = y
  vinj : Function.Injective fun i => (e i).1
  new : ∀ i, ω (e i) = e (pN i)
  out : ∀ i : Fin 8, 2 ≤ (i : ℕ) → e i ∉ Rp R
  old : ∀ i, LK G lab (e i) (e (pO i))
  free : ∀ i : Fin 8, 2 ≤ (i : ℕ) → ¬ Jn ω (e i) (e (pO i))
  free0 : ∀ w : Pl N k, w.1 = x.1 → (ω w).1 = y.1 → w ∈ Rp R

lemma notin_range {e : Fin 8 → Pl N k} {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} (e0 : e 0 = x) (e1 : e 1 = y)
    (out : ∀ i : Fin 8, 2 ≤ (i : ℕ) → e i ∉ Rp R) (hx : x ∉ Rp R) (hy : y ∉ Rp R) :
    ∀ a ∈ Rp R, ∀ i, e i ≠ a := by
  intro a ha i h
  have : e i ∉ Rp R := by
    by_cases hi : 2 ≤ (i : ℕ)
    · exact out i hi
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rwa [e0]
      · rwa [e1]
  exact this (h ▸ ha)

lemma fw_spec {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {ω : Perm (Pl N k)} {e : Fin 8 → Pl N k}
    (hω : ω ∈ OmR G lab R) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (h : Fw G lab R x y ω e) :
    rewP e pN ω ∈ OmR G lab R ∧ (∀ i, rewP e pN ω (e i) = e (pN i)) ∧ rewP e pO (rewP e pN ω) = ω ∧
      pres G lab (rewP e pN ω) ⊆ pres G lab ω ∧ ∀ q ∈ pres G lab (rewP e pN ω), ∀ i, e i ≠ q.1.1 := by
  have he : Function.Injective e := fun i j hij => h.vinj (show (e i).1 = (e j).1 by rw [hij])
  have hO := (mem_OmR.1 hω).1
  obtain ⟨-, s2, s3, s4, s5⟩ := rewP_spec (π' := pN) he pO_pO pN_pN hO.1 h.old
  set ω' := rewP e pN ω with hω'
  have mem : ω' ∈ OmR G lab R := by
    refine mem_OmR.2 ⟨⟨s4, fun a => ?_⟩, fun r hr => ?_⟩
    · by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        rw [s2]
        exact h.new i
      · rw [s3 a (not_exists.1 ha)]
        exact hO.2 a
    · rw [s3 r.1 (notin_range h.e0 h.e1 h.out hx hy r.1
        (mem_union_left _ (mem_image_of_mem _ hr)))]
      exact (mem_OmR.1 hω).2 r hr
  have noq : ∀ s s' t t' : Pl N k, IsQ G lab ((s, s'), (t, t')) → ω' s = t → ω' s' = t' → ∀ i, e i ≠ s := by
    intro s s' t t' hq h1 h2 i hi
    obtain ⟨-, -, -, -, -, hj⟩ := pres_hit h.vinj s2 s3 hq h1 h2 hi
    exact h.free i hj
  refine ⟨mem, s2, s5, ?_, ?_⟩
  · rintro ⟨⟨s, s'⟩, ⟨t, t'⟩⟩ hq
    rw [mem_pres] at hq ⊢
    obtain ⟨hQ, h1, h2⟩ := hq
    have a := noq s s' t t' hQ h1 h2
    have b := noq s' s t' t (IsQ_swap hQ) h2 h1
    exact ⟨hQ, by rw [← s3 s a]; exact h1, by rw [← s3 s' b]; exact h2⟩
  · rintro ⟨⟨s, s'⟩, ⟨t, t'⟩⟩ hq
    rw [mem_pres] at hq
    exact noq s s' t t' hq.1 hq.2.1 hq.2.2

/-- The forward switching lowers `T`, by four if `xy` was double with an imposed link. -/
lemma fw_T {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {ω : Perm (Pl N k)} {e : Fin 8 → Pl N k} {d : ℕ}
    (hω : ω ∈ OmR G lab R) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (h : Fw G lab R x y ω e) (hxy : ω x = y)
    (hd : d = 0 ∨ d = 4 ∧ ∃ r ∈ R, Dbl G lab x y r.1 r.2) :
    Tn4 G lab (rewP e pN ω) + d ≤ Tn4 G lab ω := by
  obtain ⟨-, -, -, s4, s5⟩ := fw_spec hω hx hy h
  rcases hd with rfl | ⟨rfl, r, hr, hD⟩
  · simpa [Tn4] using card_le_card s4
  · have h4 := four_sub hD (mem_OmR.1 hω).1.1 hxy ((mem_OmR.1 hω).2 r hr)
    have dis : Disjoint (pres G lab (rewP e pN ω)) (four x y r.1 r.2) := by
      rw [disjoint_left]
      intro q hq hf
      have a := s5 q hq
      have hr1 : r.1 ∈ Rp R := mem_union_left _ (mem_image_of_mem _ hr)
      have hr2 : r.2 ∈ Rp R := mem_union_right _ (mem_image_of_mem _ hr)
      simp only [four, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact a 0 h.e0
      · have b := s5 ((x, r.1), (y, r.2)) (by
          rw [mem_pres] at hq ⊢
          exact ⟨IsQ_swap hq.1, hq.2.2, hq.2.1⟩)
        exact b 0 h.e0
      · exact a 1 h.e1
      · have b := s5 ((y, r.2), (x, r.1)) (by
          rw [mem_pres] at hq ⊢
          exact ⟨IsQ_swap hq.1, hq.2.2, hq.2.1⟩)
        exact b 1 h.e1
    have := card_le_card (union_subset s4 h4)
    rw [card_union_of_disjoint dis, four_card hD] at this
    exact this

lemma bw_spec {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {ω : Perm (Pl N k)} {e : Fin 8 → Pl N k} {d : ℕ}
    (hω : ω ∈ OmR G lab R) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (h : Bw G lab R x y ω e)
    (hd : d = 0 ∧ R = ∅ ∨ d = 4 ∧ ∃ b b', R = {(b, b')} ∧ Dbl G lab x y b b') :
    rewP e pO ω ∈ OmR G lab (insert (x, y) R) ∧ (∀ i, rewP e pO ω (e i) = e (pO i)) ∧
      rewP e pN (rewP e pO ω) = ω ∧ Tn4 G lab (rewP e pO ω) ≤ Tn4 G lab ω + d := by
  have he : Function.Injective e := fun i j hij => h.vinj (show (e i).1 = (e j).1 by rw [hij])
  have hO := (mem_OmR.1 hω).1
  obtain ⟨-, s2, s3, s4, s5⟩ := rewP_spec (π' := pO) he pN_pN pO_pO hO.1 h.new
  set ω' := rewP e pO ω with hω'
  have mem : ω' ∈ OmR G lab (insert (x, y) R) := by
    refine mem_OmR.2 ⟨⟨s4, fun a => ?_⟩, fun r hr => ?_⟩
    · by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        rw [s2]
        exact h.old i
      · rw [s3 a (not_exists.1 ha)]
        exact hO.2 a
    · rcases mem_insert.1 hr with rfl | hr
      · show ω' x = y
        rw [← h.e0, s2, ← h.e1]
        rfl
      · rw [s3 r.1 (notin_range h.e0 h.e1 h.out hx hy r.1 (mem_union_left _ (mem_image_of_mem _ hr)))]
        exact (mem_OmR.1 hω).2 r hr
  refine ⟨mem, s2, s5, ?_⟩
  -- a new double link contains `xy` and a place of an imposed link
  have hit : ∀ s s' t t' : Pl N k, IsQ G lab ((s, s'), (t, t')) → ω' s = t → ω' s' = t' → ∀ i, e i = s →
      s' ∈ Rp R ∧ (i = 0 ∧ t = y ∧ s'.1 = x.1 ∧ t'.1 = y.1 ∨ i = 1 ∧ t = x ∧ s'.1 = y.1 ∧ t'.1 = x.1) ∧
        ω s' = t' := by
    intro s s' t t' hq h1 h2 i hi
    obtain ⟨-, a1, a3, a4, a2, a5⟩ := pres_hit h.vinj s2 s3 hq h1 h2 hi
    have hi2 : ¬ 2 ≤ (i : ℕ) := fun hi2 => h.free i hi2 a5
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [show pO 0 = 1 from rfl, h.e1] at a4 a2
      rw [h.e0] at a3
      exact ⟨h.free0 s' a3 (by rw [a1, a4]), Or.inl ⟨rfl, a2, a3, a4⟩, a1⟩
    · rw [show pO 1 = 0 from rfl, h.e0] at a4 a2
      rw [h.e1] at a3
      have m : t' ∈ Rp R := h.free0 t' a4 (by rw [← a1, hO.1, a3])
      have : ω t' = s' := by rw [← a1, hO.1]
      exact ⟨this ▸ Rp_closed hω m, Or.inr ⟨rfl, a2, a3, a4⟩, a1⟩
  have key : ∀ q ∈ pres G lab ω', q ∈ pres G lab ω ∨
      ∃ i s' t', (e i = q.1.1 ∧ s' = q.1.2 ∧ t' = q.2.2 ∨ e i = q.1.2 ∧ s' = q.1.1 ∧ t' = q.2.1) ∧
        s' ∈ Rp R ∧ ω s' = t' ∧
        (i = 0 ∧ (ω' (e i)) = y ∧ s'.1 = x.1 ∧ t'.1 = y.1 ∨ i = 1 ∧ ω' (e i) = x ∧ s'.1 = y.1 ∧ t'.1 = x.1) := by
    rintro ⟨⟨s, s'⟩, ⟨t, t'⟩⟩ hq
    rw [mem_pres] at hq
    obtain ⟨hQ, h1, h2⟩ := hq
    by_cases a : ∃ i, e i = s
    · obtain ⟨i, hi⟩ := a
      obtain ⟨m1, m2, m3⟩ := hit s s' t t' hQ h1 h2 i hi
      refine Or.inr ⟨i, s', t', Or.inl ⟨hi, rfl, rfl⟩, m1, m3, ?_⟩
      rw [show ω' (e i) = t by rw [hi]; exact h1]
      exact m2
    by_cases b : ∃ i, e i = s'
    · obtain ⟨i, hi⟩ := b
      obtain ⟨m1, m2, m3⟩ := hit s' s t' t (IsQ_swap hQ) h2 h1 i hi
      refine Or.inr ⟨i, s, t, Or.inr ⟨hi, rfl, rfl⟩, m1, m3, ?_⟩
      rw [show ω' (e i) = t' by rw [hi]; exact h2]
      exact m2
    left
    rw [mem_pres]
    exact ⟨hQ, by rw [← s3 s (not_exists.1 a)]; exact h1, by rw [← s3 s' (not_exists.1 b)]; exact h2⟩
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, b, b', rfl, hD⟩
  · refine card_le_card fun q hq => ?_
    rcases key q hq with h' | ⟨-, s', -, -, m, -⟩
    · exact h'
    · simp [Rp] at m
  · have sub : pres G lab ω' ⊆ pres G lab ω ∪ four x y b b' := by
      intro q hq
      rcases key q hq with h' | ⟨i, s', t', hs, m, hw, hc⟩
      · exact mem_union_left _ h'
      refine mem_union_right _ ?_
      have hbb : ω b = b' := (mem_OmR.1 hω).2 (b, b') (mem_singleton_self _)
      have hbb' : ω b' = b := by rw [← hbb, hO.1]
      have hxy : x.1 ≠ y.1 := hD.xy.2.ne
      have mm : s' = b ∨ s' = b' := by simpa [Rp] using m
      have cases' : i = 0 ∧ ω' (e i) = y ∧ s' = b ∧ t' = b' ∨ i = 1 ∧ ω' (e i) = x ∧ s' = b' ∧ t' = b := by
        rcases hc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
        · rcases mm with rfl | rfl
          · exact Or.inl ⟨c1, c2, rfl, by rw [← hw, hbb]⟩
          · exact absurd (c3.symm.trans hD.vy.symm) hxy
        · rcases mm with rfl | rfl
          · exact absurd (hD.vx.trans c3) hxy
          · exact Or.inr ⟨c1, c2, rfl, by rw [← hw, hbb']⟩
      obtain ⟨⟨s1, s2'⟩, ⟨t1, t2⟩⟩ := q
      have hq' := (mem_pres.1 hq).2
      simp only at hs hq'
      simp only [four, mem_insert, mem_singleton, Prod.mk.injEq]
      rcases cases' with ⟨rfl, c2, rfl, rfl⟩ | ⟨rfl, c2, rfl, rfl⟩
      · rcases hs with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
        · rw [h.e0] at a
          subst a
          exact Or.inl ⟨⟨rfl, rfl⟩, by rw [← hq'.1, ← h.e0, c2], rfl⟩
        · rw [h.e0] at a
          subst a
          exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl, by rw [← hq'.2, ← h.e0, c2]⟩)
      · rcases hs with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
        · rw [h.e1] at a
          subst a
          exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, by rw [← hq'.1, ← h.e1, c2], rfl⟩))
        · rw [h.e1] at a
          subst a
          exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, rfl, by rw [← hq'.2, ← h.e1, c2]⟩))
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_left (four_le _ _ _ _) _

/-! ## The two inequalities -/

/-- A tuple whose new links are links of `ω` (no other condition). -/
def Bw' (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (x y : Pl N k) (ω : Perm (Pl N k)) (e : Fin 8 → Pl N k) :
    Prop :=
  e 0 = x ∧ e 1 = y ∧ Function.Injective (fun i => (e i).1) ∧ (∀ i, ω (e i) = e (pN i)) ∧
    ∀ i, LK G lab (e i) (e (pO i))

/-- A tuple whose old links are links of `ω`. -/
def Fw' (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (x y : Pl N k) (ω : Perm (Pl N k)) (e : Fin 8 → Pl N k) :
    Prop :=
  e 0 = x ∧ e 1 = y ∧ Function.Injective (fun i => (e i).1) ∧ (∀ i, ω (e i) = e (pO i)) ∧
    ∀ i, LK G lab (e i) (e (pN i))

lemma sum_le_sum_of_inj {α β : Type*} {S : Finset α} {T : Finset β} {f : α → ℝ} {g : β → ℝ} (i : α → β)
    (hi : ∀ a ∈ S, i a ∈ T) (inj : Set.InjOn i S) (le : ∀ a ∈ S, f a ≤ g (i a)) (g0 : ∀ b, 0 ≤ g b) :
    ∑ a ∈ S, f a ≤ ∑ b ∈ T, g b := by
  refine (sum_le_sum le).trans ?_
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hi) fun b _ _ => g0 b

variable (G lab) in
/-- `∑ x^(T - d)` over the matchings containing `R`. -/
def Zw (R : Finset (Pl N k × Pl N k)) (t : ℝ) (d : ℕ) : ℝ := ∑ ω ∈ OmR G lab R, t ^ (Tn4 G lab ω - d)

lemma Zw_nonneg (R : Finset (Pl N k × Pl N k)) {t : ℝ} (ht : 0 ≤ t) (d : ℕ) : 0 ≤ Zw G lab R t d :=
  sum_nonneg fun _ _ => pow_nonneg ht _

/-- From `xy` present to `xy` absent. -/
lemma upper_count {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {d : ℕ} {t L U : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hU : 0 ≤ U) (hx : x ∉ Rp R) (hy : y ∉ Rp R)
    (hd : d = 0 ∨ d = 4 ∧ ∃ r ∈ R, Dbl G lab x y r.1 r.2)
    (hL : ∀ ω ∈ OmR G lab (insert (x, y) R), L ≤ ((univ.filter fun e => Fw G lab R x y ω e).card : ℝ))
    (hUB : ∀ ω ∈ OmR G lab R, ((univ.filter fun e => Bw' G lab x y ω e).card : ℝ) ≤ U) :
    L * Zw G lab (insert (x, y) R) t d ≤ U * Zw G lab R t 0 := by
  have sub : ∀ ω ∈ OmR G lab (insert (x, y) R), ω ∈ OmR G lab R ∧ ω x = y := by
    intro ω hω
    rw [mem_OmR] at hω ⊢
    exact ⟨⟨hω.1, fun r hr => hω.2 r (mem_insert_of_mem hr)⟩, hω.2 _ (mem_insert_self _ _)⟩
  set S := (OmR G lab (insert (x, y) R)).sigma fun ω => univ.filter fun e => Fw G lab R x y ω e with hS
  set T := (OmR G lab R).sigma fun ω => univ.filter fun e => Bw' G lab x y ω e with hT
  have h1 : L * Zw G lab (insert (x, y) R) t d ≤ ∑ a ∈ S, t ^ (Tn4 G lab a.1 - d) := by
    rw [hS, sum_sigma, Zw, mul_sum]
    refine sum_le_sum fun ω hω => ?_
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hL ω hω) (pow_nonneg ht _)
  have h2 : ∑ a ∈ S, t ^ (Tn4 G lab a.1 - d) ≤ ∑ a ∈ T, t ^ (Tn4 G lab a.1) := by
    refine sum_le_sum_of_inj (fun a => ⟨rewP a.2 pN a.1, a.2⟩) ?_ ?_ ?_ fun _ => pow_nonneg ht _
    · rintro ⟨ω, e⟩ ha
      rw [hS, mem_sigma, mem_filter] at ha
      obtain ⟨hω, -, h⟩ := ha
      obtain ⟨m, hn, -⟩ := fw_spec (sub ω hω).1 hx hy h
      rw [hT, mem_sigma, mem_filter]
      refine ⟨m, mem_univ _, h.e0, h.e1, h.vinj, hn, fun i => ?_⟩
      have := h.old i
      have h2 := (mem_OmR.1 (sub ω hω).1).1.2 (e i)
      rwa [this] at h2
    · rintro ⟨ω, e⟩ ha ⟨ω2, e2⟩ hb h
      rw [Finset.mem_coe, hS, mem_sigma, mem_filter] at ha hb
      rw [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := eq_of_heq h2
      obtain ⟨-, -, back, -⟩ := fw_spec (sub ω ha.1).1 hx hy ha.2.2
      obtain ⟨-, -, back2, -⟩ := fw_spec (sub ω2 hb.1).1 hx hy hb.2.2
      have : ω = ω2 := back.symm.trans ((congrArg (rewP e pO) h1).trans back2)
      subst this; rfl
    · rintro ⟨ω, e⟩ ha
      rw [hS, mem_sigma, mem_filter] at ha
      obtain ⟨hω, -, h⟩ := ha
      have := fw_T (sub ω hω).1 hx hy h (sub ω hω).2 hd
      dsimp only
      have h' : Tn4 G lab (rewP e pN ω) + d ≤ Tn4 G lab ω := this
      have le : Tn4 G lab (rewP e pN ω) ≤ Tn4 G lab ω - d := by omega
      exact pow_le_pow_of_le_one ht ht1 le
  have h3 : ∑ a ∈ T, t ^ (Tn4 G lab a.1) ≤ U * Zw G lab R t 0 := by
    rw [hT, sum_sigma, Zw, mul_sum]
    refine sum_le_sum fun ω hω => ?_
    simp only [sum_const, nsmul_eq_mul, Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right (hUB ω hω) (pow_nonneg ht _)
  exact h1.trans (h2.trans h3)

/-- From `xy` absent to `xy` present. -/
lemma lower_count {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {d : ℕ} {t L U : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hU : 0 ≤ U) (hx : x ∉ Rp R) (hy : y ∉ Rp R)
    (hd : d = 0 ∧ R = ∅ ∨ d = 4 ∧ ∃ b b', R = {(b, b')} ∧ Dbl G lab x y b b')
    (Good : Finset (Perm (Pl N k))) (hG : Good ⊆ OmR G lab R)
    (hL : ∀ ω ∈ Good, L ≤ ((univ.filter fun e => Bw G lab R x y ω e).card : ℝ))
    (hUB : ∀ ω ∈ OmR G lab (insert (x, y) R), ((univ.filter fun e => Fw' G lab x y ω e).card : ℝ) ≤ U) :
    L * (∑ ω ∈ Good, t ^ (Tn4 G lab ω)) ≤ U * Zw G lab (insert (x, y) R) t d := by
  set S := Good.sigma fun ω => univ.filter fun e => Bw G lab R x y ω e with hS
  set T := (OmR G lab (insert (x, y) R)).sigma fun ω => univ.filter fun e => Fw' G lab x y ω e with hT
  have h1 : L * (∑ ω ∈ Good, t ^ (Tn4 G lab ω)) ≤ ∑ a ∈ S, t ^ (Tn4 G lab a.1) := by
    rw [hS, sum_sigma, mul_sum]
    refine sum_le_sum fun ω hω => ?_
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hL ω hω) (pow_nonneg ht _)
  have h2 : ∑ a ∈ S, t ^ (Tn4 G lab a.1) ≤ ∑ a ∈ T, t ^ (Tn4 G lab a.1 - d) := by
    refine sum_le_sum_of_inj (fun a => ⟨rewP a.2 pO a.1, a.2⟩) ?_ ?_ ?_ fun _ => pow_nonneg ht _
    · rintro ⟨ω, e⟩ ha
      rw [hS, mem_sigma, mem_filter] at ha
      obtain ⟨hω, -, h⟩ := ha
      obtain ⟨m, ho, -⟩ := bw_spec (hG hω) hx hy h hd
      rw [hT, mem_sigma, mem_filter]
      refine ⟨m, mem_univ _, h.e0, h.e1, h.vinj, ho, fun i => ?_⟩
      have h2 := (mem_OmR.1 (hG hω)).1.2 (e i)
      rwa [h.new i] at h2
    · rintro ⟨ω, e⟩ ha ⟨ω2, e2⟩ hb h
      rw [Finset.mem_coe, hS, mem_sigma, mem_filter] at ha hb
      rw [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := eq_of_heq h2
      obtain ⟨-, -, back, -⟩ := bw_spec (hG ha.1) hx hy ha.2.2 hd
      obtain ⟨-, -, back2, -⟩ := bw_spec (hG hb.1) hx hy hb.2.2 hd
      have : ω = ω2 := back.symm.trans ((congrArg (rewP e pN) h1).trans back2)
      subst this; rfl
    · rintro ⟨ω, e⟩ ha
      rw [hS, mem_sigma, mem_filter] at ha
      obtain ⟨hω, -, h⟩ := ha
      obtain ⟨-, -, -, hT'⟩ := bw_spec (hG hω) hx hy h hd
      dsimp only
      have h' : Tn4 G lab (rewP e pO ω) ≤ Tn4 G lab ω + d := hT'
      have le : Tn4 G lab (rewP e pO ω) - d ≤ Tn4 G lab ω := by omega
      exact pow_le_pow_of_le_one ht ht1 le
  have h3 : ∑ a ∈ T, t ^ (Tn4 G lab a.1 - d) ≤ U * Zw G lab (insert (x, y) R) t d := by
    rw [hT, sum_sigma, Zw, mul_sum]
    refine sum_le_sum fun ω hω => ?_
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hUB ω hω) (pow_nonneg ht _)
  exact h1.trans (h2.trans h3)

end

end DenseHost.Blocks
