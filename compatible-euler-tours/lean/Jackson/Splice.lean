module

public import Mathlib

/-! # Involutions, replies and the splicing lemma

A request `F` is an involution of a finite set of points; its fixed points are the points that are not available.
A reply `P` is an involution with the same fixed points, such that `F` and `P` together act transitively on the other
points: this says that the union of the two matchings is a single cycle. -/

@[expose] public section

namespace Jackson

open Function

variable {V U : Type*}

/-- `y` lies in every set containing `x` that is closed under `F` and `P`. -/
def Linked (F P : V → V) (x y : V) : Prop := ∀ K : Set V, (∀ z ∈ K, F z ∈ K) → (∀ z ∈ K, P z ∈ K) → x ∈ K → y ∈ K

/-- `P` is a reply to the request `F`. -/
structure Solves (F P : V → V) : Prop where
  inv : Involutive P
  supp : ∀ x, P x = x ↔ F x = x
  conn : ∀ x y, F x ≠ x → F y ≠ y → Linked F P x y

lemma Linked.refl (F P : V → V) (x : V) : Linked F P x x := fun _ _ _ h => h
lemma Linked.trans {F P : V → V} {x y z : V} (h : Linked F P x y) (h' : Linked F P y z) : Linked F P x z :=
  fun K a b c => h' K a b (h K a b c)
lemma Linked.symm {F P : V → V} (hF : Involutive F) (hP : Involutive P) {x y : V} (h : Linked F P x y) :
    Linked F P y x := fun K a b c => by
  by_contra hx
  exact h Kᶜ (fun z hz hc => hz (by simpa [hF z] using a _ hc)) (fun z hz hc => hz (by simpa [hP z] using b _ hc)) hx c

lemma mem_iff_of_closed {F : V → V} (hF : Involutive F) {K : Set V} (h : ∀ z ∈ K, F z ∈ K) (z : V) : F z ∈ K ↔ z ∈ K :=
  ⟨fun a => by simpa [hF z] using h _ a, h z⟩

/-- The boards of the game: complete graphs and complete bipartite graphs have this property. -/
def IsBoard (K : SimpleGraph V) : Prop := ∀ a x y b, K.Adj a x → K.Adj x y → K.Adj y b → a ≠ b → K.Adj a b

lemma isBoard_top : IsBoard (⊤ : SimpleGraph V) := fun _ _ _ _ _ _ _ h => h

/-- The complete bipartite graph with sides given by `s`. -/
def bip (s : V → Bool) : SimpleGraph V where
  Adj x y := s x ≠ s y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma isBoard_bip (s : V → Bool) : IsBoard (bip s) := fun a x y b h1 h2 h3 _ => by
  simp only [bip] at *
  revert h1 h2 h3; cases s a <;> cases s x <;> cases s y <;> cases s b <;> simp

section
variable [DecidableEq V]

/-- The request that remains when the points `x, y` are joined. -/
def red (F : V → V) (x y z : V) : V :=
  if z = x ∨ z = y then z else if z = F x then F y else if z = F y then F x else F z

/-- Exchange `x` and `y`, and use `P` elsewhere. -/
def add (P : V → V) (x y z : V) : V := if z = x then y else if z = y then x else P z

variable {F : V → V} {x y : V}

lemma red_inv (hF : Involutive F) (hx : F x ≠ x) (hy : F y ≠ y) (hxy : x ≠ y) (h : F x ≠ y) :
    Involutive (red F x y) := fun z => by
  have h1 : F y ≠ x := fun e => h (by rw [← e, hF y])
  have h2 : F x ≠ F y := fun e => hxy (hF.injective e)
  unfold red
  by_cases a : z = x ∨ z = y
  · simp [a]
  by_cases b : z = F x
  · subst b; simp [hx, h, hy, h1, h2.symm]
  by_cases c : z = F y
  · subst c; simp [hx, h, hy, h1, h2.symm]
  have d1 : F z ≠ x := fun e => b (by rw [← e, hF z])
  have d2 : F z ≠ y := fun e => c (by rw [← e, hF z])
  have d3 : F z ≠ F x := fun e => a (Or.inl (hF.injective e))
  have d4 : F z ≠ F y := fun e => a (Or.inr (hF.injective e))
  simp [a, b, c, d1, d2, d3, d4, hF z]

lemma red_supp (hF : Involutive F) (hx : F x ≠ x) (hy : F y ≠ y) (hxy : x ≠ y) (h : F x ≠ y) (z : V) :
    red F x y z ≠ z ↔ F z ≠ z ∧ z ≠ x ∧ z ≠ y := by
  have h1 : F y ≠ x := fun e => h (by rw [← e, hF y])
  have h2 : F x ≠ F y := fun e => hxy (hF.injective e)
  unfold red
  by_cases a : z = x
  · simp [a]
  by_cases a' : z = y
  · simp [a']
  by_cases b : z = F x
  · subst b; simp [hx, h, hF x, h2.symm, hx.symm]
  by_cases c : z = F y
  · subst c; simp [h2, h1, hy, hy.symm, hF y, h2.symm]
  simp [a, a', b, c]

lemma red_closed (hF : Involutive F) {K : Set V} (hK : ∀ z ∈ K, F z ∈ K) (h : x ∈ K ↔ y ∈ K) :
    ∀ z ∈ K, red F x y z ∈ K := fun z hz => by
  have e := mem_iff_of_closed hF hK
  unfold red
  split_ifs with a b c
  · exact hz
  · rw [e, ← h, ← e, ← b]; exact hz
  · rw [e, h, ← e, ← c]; exact hz
  · exact hK z hz

lemma red_board {K : SimpleGraph V} (hK : IsBoard K) (hF : Involutive F) (hb : ∀ z, F z ≠ z → K.Adj z (F z))
    (hx : F x ≠ x) (hy : F y ≠ y) (hxy : K.Adj x y) (h : F x ≠ y) (z : V) (hz : red F x y z ≠ z) :
    K.Adj z (red F x y z) := by
  have h2 : F x ≠ F y := fun e => hxy.ne (hF.injective e)
  have key := hK _ _ _ _ (hb x hx).symm hxy (hb y hy) h2
  unfold red at *
  split_ifs at * with a b c
  · exact absurd rfl hz
  · rw [b]; exact key
  · rw [c]; exact key.symm
  · exact hb z hz

/-- Adding an edge to a partial reply: a reply to the reduced request gives a reply to the request. -/
lemma Solves.add {P : V → V} (hF : Involutive F) (hx : F x ≠ x) (hy : F y ≠ y) (hxy : x ≠ y) (h : F x ≠ y)
    (hP : Solves (red F x y) P) : Solves F (Jackson.add P x y) := by
  have s := red_supp hF hx hy hxy h
  have s' : ∀ z, P z = z ↔ ¬ (F z ≠ z ∧ z ≠ x ∧ z ≠ y) := fun z => by rw [hP.supp z, ← s z, not_not]
  have px : P x = x := by rw [s']; simp
  have py : P y = y := by rw [s']; simp
  have nx : ∀ z, z ≠ x → P z ≠ x := fun z hz e => hz (by rw [← hP.inv z, e, px])
  have ny : ∀ z, z ≠ y → P z ≠ y := fun z hz e => hz (by rw [← hP.inv z, e, py])
  have aeq : ∀ z, z ≠ x → z ≠ y → Jackson.add P x y z = P z := fun z a b => by simp [Jackson.add, a, b]
  have ax : Jackson.add P x y x = y := by simp [Jackson.add]
  have ay : Jackson.add P x y y = x := by simp [Jackson.add, hxy.symm]
  have hinv : Involutive (Jackson.add P x y) := fun z => by
    by_cases a : z = x
    · rw [a, ax, ay]
    by_cases b : z = y
    · rw [b, ay, ax]
    rw [aeq z a b, aeq _ (nx z a) (ny z b), hP.inv z]
  refine ⟨hinv, fun z => ?_, ?_⟩
  · by_cases a : z = x
    · rw [a, ax]; exact iff_of_false hxy.symm hx
    by_cases b : z = y
    · rw [b, ay]; exact iff_of_false hxy hy
    rw [aeq z a b, s']; simp [a, b]
  · -- every point is linked to a point of the reduced request
    have h1 : F y ≠ x := fun e => h (by rw [← e, hF y])
    have fx : red F x y (F x) ≠ F x := (s _).2 ⟨by rw [hF x]; exact hx.symm, hx, h⟩
    intro z w hz hw K kF kP hzK
    have e := mem_iff_of_closed hF kF
    have e' := mem_iff_of_closed hinv kP
    have exy : x ∈ K ↔ y ∈ K := by rw [← e' x, ax]
    have kP' : ∀ u ∈ K, P u ∈ K := fun u hu => by
      by_cases a : u = x
      · rw [a, px, ← a]; exact hu
      by_cases b : u = y
      · rw [b, py, ← b]; exact hu
      rw [← aeq u a b]; exact kP u hu
    have key : ∀ u, F u ≠ u → (u ∈ K ↔ F x ∈ K) := fun u hu => by
      by_cases a : u = x
      · rw [a, e]
      by_cases b : u = y
      · rw [b, e, exy]
      have hu' := (s u).2 ⟨hu, a, b⟩
      have ri := red_inv hF hx hy hxy h
      have kR := red_closed hF kF exy
      exact ⟨hP.conn _ _ hu' fx K kR kP', hP.conn _ _ fx hu' K kR kP'⟩
    exact (key w hw).2 ((key z hz).1 hzK)

/-- Contracting a partial matching `T` in a request `F`. Cycles formed by the two are dropped. -/
lemma contract [Fintype V] {K : SimpleGraph V} (hK : IsBoard K) (n : ℕ) : ∀ (F T : V → V), Involutive F → Involutive T →
    (∀ z, F z ≠ z → K.Adj z (F z)) → (∀ z, T z ≠ z → K.Adj z (T z)) → (∀ z, T z ≠ z → F z ≠ z) →
    (Finset.univ.filter fun z => T z ≠ z).card = n →
    ∃ F', Involutive F' ∧ (∀ z, F' z ≠ z → K.Adj z (F' z)) ∧ (∀ z, F' z ≠ z ↔ F z ≠ z ∧ T z = z) ∧
      ∀ S : Set V, (∀ z ∈ S, F z ∈ S) → (∀ z ∈ S, T z ∈ S) → ∀ z ∈ S, F' z ∈ S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F T hF hT bF bT hs hn
  by_cases hex : ∃ x, T x ≠ x
  swap
  · push Not at hex
    exact ⟨F, hF, bF, fun z => by simp [hex z], fun S a _ => a⟩
  obtain ⟨x, hx⟩ := hex
  set y := T x with hy
  have hyx : T y = x := hT x
  have hTy : T y ≠ y := by rw [hyx]; exact hx.symm
  let T1 : V → V := fun z => if z = x ∨ z = y then z else T z
  have t1 : ∀ z, z ≠ x → z ≠ y → T z ≠ x ∧ T z ≠ y := fun z a b =>
    ⟨fun e => b (by rw [← hT z, e]), fun e => a (by rw [← hT z, e, hyx])⟩
  have hT1 : Involutive T1 := fun z => by
    by_cases a : z = x ∨ z = y
    · simp [T1, a]
    · have a' := a; push Not at a'
      have := t1 z a'.1 a'.2
      simp [T1, a, this.1, this.2, hT z]
  have sT1 : ∀ z, T1 z ≠ z ↔ T z ≠ z ∧ z ≠ x ∧ z ≠ y := fun z => by
    by_cases a : z = x ∨ z = y
    · simp only [T1, a, if_true]; tauto
    · simp only [T1, a, if_false]; tauto
  have bT1 : ∀ z, T1 z ≠ z → K.Adj z (T1 z) := fun z hz => by
    obtain ⟨a, b, c⟩ := (sT1 z).1 hz
    have : T1 z = T z := by simp [T1, b, c]
    rw [this]; exact bT z a
  have cT1 : ∀ S : Set V, (∀ z ∈ S, T z ∈ S) → ∀ z ∈ S, T1 z ∈ S := fun S h z hz => by
    simp only [T1]; split_ifs
    · exact hz
    · exact h z hz
  have hcard : (Finset.univ.filter fun z => T1 z ≠ z).card < n := by
    rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact ((sT1 z).1 hz).1
    · simpa using hx
    · simp [T1]
  by_cases hc : F x = y
  · -- a closed cycle: drop the two points
    let F1 : V → V := fun z => if z = x ∨ z = y then z else F z
    have hyF : F y = x := by rw [← hc, hF x]
    have hF1 : Involutive F1 := fun z => by
      by_cases a : z = x ∨ z = y
      · simp [F1, a]
      · have a' := a; push Not at a'
        have h1 : F z ≠ x := fun e => a'.2 (by rw [← hF z, e, hc])
        have h2 : F z ≠ y := fun e => a'.1 (by rw [← hF z, e, hyF])
        simp [F1, a, h1, h2, hF z]
    have sF1 : ∀ z, F1 z ≠ z ↔ F z ≠ z ∧ z ≠ x ∧ z ≠ y := fun z => by
      by_cases a : z = x ∨ z = y
      · simp only [F1, a, if_true]; tauto
      · simp only [F1, a, if_false]; tauto
    obtain ⟨F', a1, a2, a3, a4⟩ := ih _ hcard F1 T1 hF1 hT1
      (fun z hz => by
        obtain ⟨a, b, c⟩ := (sF1 z).1 hz
        have : F1 z = F z := by simp [F1, b, c]
        rw [this]; exact bF z a) bT1
      (fun z hz => by
        obtain ⟨a, b, c⟩ := (sT1 z).1 hz
        exact (sF1 z).2 ⟨hs z a, b, c⟩) rfl
    refine ⟨F', a1, a2, fun z => ?_, fun S h1 h2 => a4 S (fun z hz => ?_) (cT1 S h2)⟩
    · have := sT1 z
      have h3 := sF1 z
      rw [a3 z, h3, ← not_not (a := T1 z = z), ← ne_eq (T1 z), this]
      constructor
      · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, by by_contra e; exact d ⟨e, b, c⟩⟩
      · rintro ⟨a, b⟩
        refine ⟨⟨a, fun e => hx ((congrArg T e).symm.trans (b.trans e)), fun e => hTy ((congrArg T e).symm.trans (b.trans e))⟩, fun d => d.1 b⟩
    · simp only [F1]; split_ifs
      · exact hz
      · exact h1 z hz
  · have fx := hs x hx
    have fy := hs y hTy
    have hxy : x ≠ y := hx.symm
    obtain ⟨F', a1, a2, a3, a4⟩ := ih _ hcard (red F x y) T1 (red_inv hF fx fy hxy hc) hT1
      (red_board hK hF bF fx fy (bT x hx) hc) bT1
      (fun z hz => by
        obtain ⟨a, b, c⟩ := (sT1 z).1 hz
        exact (red_supp hF fx fy hxy hc z).2 ⟨hs z a, b, c⟩) rfl
    refine ⟨F', a1, a2, fun z => ?_, fun S h1 h2 => a4 S (red_closed hF h1 ?_) (cT1 S h2)⟩
    · have := sT1 z
      have h3 := red_supp hF fx fy hxy hc z
      rw [a3 z, h3, ← not_not (a := T1 z = z), ← ne_eq (T1 z), this]
      constructor
      · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, by by_contra e; exact d ⟨e, b, c⟩⟩
      · rintro ⟨a, b⟩
        refine ⟨⟨a, fun e => hx ((congrArg T e).symm.trans (b.trans e)), fun e => hTy ((congrArg T e).symm.trans (b.trans e))⟩, fun d => d.1 b⟩
    · rw [← mem_iff_of_closed hT h2 x]

/-- **Splicing.** The points are distributed over the vertices `v x`. At every vertex `u` there is a reply with property
`R u` to every request on the points of `u`. If the pairs of `F` connect the vertices, the replies can be chosen such that
together they form a reply to `F`. -/
theorem splice [Fintype V] [DecidableEq U] {K : SimpleGraph V} (hK : IsBoard K) (v : V → U) (F T₀ : V → V)
    (hF : Involutive F) (bF : ∀ z, F z ≠ z → K.Adj z (F z)) (hT₀ : Involutive T₀) (bT₀ : ∀ z, T₀ z ≠ z → K.Adj z (T₀ z))
    (sT₀ : ∀ z, T₀ z = z ↔ F z = z) (vT₀ : ∀ z, v (T₀ z) = v z)
    (R : U → (V → V) → Prop)
    (hR : ∀ u f, Involutive f → (∀ z, f z ≠ z → K.Adj z (f z)) → (∀ z, f z ≠ z ↔ F z ≠ z ∧ v z = u) →
      ∃ P, Solves f P ∧ R u P ∧ ∀ z, P z ≠ z → K.Adj z (P z))
    (hconn : ∀ W : Set U, (∀ z, F z ≠ z → v z ∈ W → v (F z) ∈ W) → ∀ x y, F x ≠ x → F y ≠ y → v x ∈ W → v y ∈ W) :
    ∃ T, Solves F T ∧ (∀ z, v (T z) = v z) ∧
      ∀ u, ∃ P, R u P ∧ ∀ z, F z ≠ z → v z = u → T z = P z := by
  classical
  have main : ∀ A : Finset U, ∃ T, Involutive T ∧ (∀ z, T z ≠ z → K.Adj z (T z)) ∧ (∀ z, T z = z ↔ F z = z) ∧
      (∀ z, v (T z) = v z) ∧ ∀ u ∈ A, (∃ P, R u P ∧ ∀ z, F z ≠ z → v z = u → T z = P z) ∧
        ∀ x y, F x ≠ x → F y ≠ y → v x = u → v y = u → Linked F T x y := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨T₀, hT₀, bT₀, sT₀, vT₀, by simp⟩
    | @insert u A hu ih =>
      obtain ⟨T, iT, bT, sT, vT, hA⟩ := ih
      let T1 : V → V := fun z => if v z = u then z else T z
      have t1 : ∀ z, v z ≠ u → T1 z = T z := fun z h => by simp [T1, h]
      have t1' : ∀ z, v z = u → T1 z = z := fun z h => by simp [T1, h]
      have iT1 : Involutive T1 := fun z => by
        by_cases h : v z = u
        · rw [t1' z h, t1' z h]
        · rw [t1 z h, t1 _ (by rw [vT]; exact h), iT z]
      have hsub : ∀ z, T1 z ≠ z → v z ≠ u ∧ T z ≠ z := fun z hz => by
        by_cases h : v z = u
        · exact absurd (t1' z h) hz
        · exact ⟨h, by rwa [t1 z h] at hz⟩
      obtain ⟨f, f1, f2, f3, f4⟩ := contract hK _ F T1 hF iT1 bF
        (fun z hz => by rw [t1 z (hsub z hz).1]; exact bT z (hsub z hz).2)
        (fun z hz => fun e => (hsub z hz).2 ((sT z).2 e)) rfl
      have f3' : ∀ z, f z ≠ z ↔ F z ≠ z ∧ v z = u := fun z => by
        rw [f3 z]
        constructor
        · rintro ⟨a, b⟩
          refine ⟨a, ?_⟩
          by_contra h
          rw [t1 z h, sT z] at b; exact a b
        · rintro ⟨a, b⟩; exact ⟨a, t1' z b⟩
      obtain ⟨P, sP, rP, bP⟩ := hR u f f1 f2 f3'
      have pz : ∀ z, P z ≠ z ↔ F z ≠ z ∧ v z = u := fun z => by rw [← f3' z, ne_eq, sP.supp z]
      have pv : ∀ z, F z ≠ z → v z = u → F (P z) ≠ P z ∧ v (P z) = u := fun z a b => by
        rw [← pz, sP.inv z]; exact ((pz z).2 ⟨a, b⟩).symm
      let T' : V → V := fun z => if v z = u then P z else T z
      have t2 : ∀ z, v z ≠ u → T' z = T z := fun z h => by simp [T', h]
      have t2' : ∀ z, v z = u → T' z = P z := fun z h => by simp [T', h]
      have vP : ∀ z, v z = u → v (P z) = u := fun z h => by
        by_cases e : F z = z
        · have : P z = z := by by_contra e'; exact ((pz z).1 e').1 e
          rw [this, h]
        · exact (pv z e h).2
      have vT' : ∀ z, v (T' z) = v z := fun z => by
        by_cases h : v z = u
        · rw [t2' z h, vP z h, h]
        · rw [t2 z h, vT]
      have iT' : Involutive T' := fun z => by
        by_cases h : v z = u
        · rw [t2' z h, t2' _ (vP z h), sP.inv z]
        · rw [t2 z h, t2 _ (by rw [vT]; exact h), iT z]
      -- the points of `u` are linked
      have lu : ∀ x y, F x ≠ x → F y ≠ y → v x = u → v y = u → Linked F T' x y := by
        intro x y hx hy hxu hyu S c1 c2 hxS
        refine sP.conn x y ((f3' x).2 ⟨hx, hxu⟩) ((f3' y).2 ⟨hy, hyu⟩) S (f4 S c1 ?_) ?_ hxS
        · intro z hz
          by_cases h : v z = u
          · rw [t1' z h]; exact hz
          · rw [t1 z h, ← t2 z h]; exact c2 z hz
        · intro z hz
          by_cases h : v z = u
          · rw [← t2' z h]; exact c2 z hz
          · have : P z = z := by by_contra e; exact h ((pz z).1 e).2
            rw [this]; exact hz
      -- old links survive
      have old : ∀ x y, Linked F T x y → Linked F T' x y := by
        intro x y hxy S c1 c2
        refine hxy S c1 fun z hz => ?_
        by_cases h : v z = u
        · by_cases e : F z = z
          · rw [(sT z).2 e]; exact hz
          · refine lu z (T z) e ?_ h (by rw [vT]; exact h) S c1 c2 hz
            intro e'
            have := (sT _).2 e'
            rw [iT z] at this
            exact e ((sT z).1 this.symm)
        · rw [← t2 z h]; exact c2 z hz
      refine ⟨T', iT', fun z hz => ?_, fun z => ?_, vT', fun w hw => ?_⟩
      · by_cases h : v z = u
        · rw [t2' z h] at hz ⊢; exact bP z hz
        · rw [t2 z h] at hz ⊢; exact bT z hz
      · by_cases h : v z = u
        · rw [t2' z h, ← not_iff_not]
          exact (pz z).trans (by simp [h])
        · rw [t2 z h, sT z]
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨⟨P, rP, fun z _ h => t2' z h⟩, lu⟩
        · obtain ⟨⟨Q, q1, q2⟩, q3⟩ := hA w hw
          have hwu : w ≠ u := fun e => hu (e ▸ hw)
          exact ⟨⟨Q, q1, fun z a h => by rw [t2 z (by rw [h]; exact hwu)]; exact q2 z a h⟩,
            fun x y a b c d => old x y (q3 x y a b c d)⟩
  obtain ⟨T, iT, bT, sT, vT, h⟩ := main (Finset.univ.image v)
  have mi : ∀ z, v z ∈ Finset.univ.image v := fun z => Finset.mem_image_of_mem _ (Finset.mem_univ z)
  refine ⟨T, ⟨iT, sT, fun x y hx hy S c1 c2 hxS => ?_⟩, vT, fun u => ?_⟩
  · have hW := hconn {u | ∃ z ∈ S, F z ≠ z ∧ v z = u} (fun z hz => by
      rintro ⟨w, hw, fw, e⟩
      have : z ∈ S := (h (v z) (mi z)).2 w z fw hz e rfl S c1 c2 hw
      exact ⟨F z, c1 z this, by rw [hF z]; exact hz.symm, rfl⟩) x y hx hy ⟨x, hxS, hx, rfl⟩
    obtain ⟨w, hw, fw, e⟩ := hW
    exact (h (v y) (mi y)).2 w y fw hy e rfl S c1 c2 hw
  · by_cases hu : u ∈ Finset.univ.image v
    · exact (h u hu).1
    · have hn : ∀ z, v z ≠ u := fun z e => hu (e ▸ mi z)
      obtain ⟨P, -, hP, -⟩ := hR u id (fun _ => rfl) (fun z hz => absurd rfl hz) (fun z => by simp [hn z])
      exact ⟨P, hP, fun z _ e => absurd e (hn z)⟩

end
end Jackson
