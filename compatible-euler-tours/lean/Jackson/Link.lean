module

public import Jackson.Splice

/-! # Partial replies, and linking the blocks into one component -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `J` is a partial reply to `F`, and `f` is the request that remains. -/
structure Part (K : SimpleGraph V) (F f J : V → V) : Prop where
  finv : Involutive f
  fK : ∀ x, f x ≠ x → K.Adj x (f x)
  jinv : Involutive J
  supp : ∀ x, F x ≠ x ↔ f x ≠ x ∨ J x ≠ x
  disj : ∀ x, f x ≠ x → J x = x
  lift : ∀ P, Solves f P → Solves F (fun x => if J x = x then P x else J x)

omit [Fintype V] in
lemma Part.refl {K : SimpleGraph V} {F : V → V} (hF : Involutive F) (bF : ∀ x, F x ≠ x → K.Adj x (F x)) :
    Part K F F id :=
  ⟨hF, bF, fun _ => rfl, fun x => by simp, fun _ _ => rfl, fun P hP => by simpa using hP⟩

omit [Fintype V] in
lemma add_inv {J : V → V} (hJ : Involutive J) {x y : V} (hx : J x = x) (hy : J y = y) (hxy : x ≠ y) : Involutive (add J x y) := fun z => by
  by_cases a : z = x
  · subst a; simp [add, hxy.symm]
  by_cases b : z = y
  · subst b; simp [add, a]
  have h1 : J z ≠ x := fun e => a (by rw [← hJ z, e, hx])
  have h2 : J z ≠ y := fun e => b (by rw [← hJ z, e, hy])
  simp [add, a, b, h1, h2, hJ z]

omit [Fintype V] in
/-- Add one edge to a partial reply. -/
lemma Part.add {K : SimpleGraph V} (hK : IsBoard K) {F f J : V → V} (h : Part K F f J) {x y : V} (hx : f x ≠ x) (hy : f y ≠ y)
    (hxy : K.Adj x y) (hf : f x ≠ y) : Part K F (red f x y) (Jackson.add J x y) := by
  have jx := h.disj x hx
  have jy := h.disj y hy
  have s := red_supp h.finv hx hy hxy.ne hf
  refine ⟨red_inv h.finv hx hy hxy.ne hf, fun z hz => red_board hK h.finv h.fK hx hy hxy hf z hz,
    add_inv h.jinv jx jy hxy.ne, fun z => ?_, fun z hz => ?_, fun P hP => ?_⟩
  · rw [s, h.supp]
    by_cases a : z = x
    · subst a; simp [Jackson.add, hx, hxy.ne']
    by_cases b : z = y
    · subst b; simp [Jackson.add, hy, a, hxy.ne]
    simp [Jackson.add, a, b]
  · obtain ⟨h1, h2, h3⟩ := (s z).1 hz
    simp [Jackson.add, h2, h3, h.disj z h1]
  · have := h.lift _ (Solves.add h.finv hx hy hxy.ne hf hP)
    convert this using 2 with z
    by_cases a : z = x
    · subst a; simp [Jackson.add, jx, hxy.ne']
    by_cases b : z = y
    · subst b; simp [Jackson.add, jy, a, hxy.ne]
    simp [Jackson.add, a, b]

section Blocks
variable {ι : Type*} (β : V → ι)

/-- A witness that every block is balanced: a matching of the free points inside the blocks. -/
structure Bal (K : SimpleGraph V) (f T : V → V) : Prop where
  inv : Involutive T
  supp : ∀ x, T x ≠ x ↔ f x ≠ x
  adj : ∀ x, T x ≠ x → K.Adj x (T x)
  blk : ∀ x, β (T x) = β x

variable {β}

omit [Fintype V] in
/-- Two points of the same block that lie on different sides can be removed. -/
lemma Bal.drop {K : SimpleGraph V} (hK : IsBoard K) {f T : V → V} (h : Bal β K f T) {x y : V} (hx : f x ≠ x) (hy : f y ≠ y)
    (hxy : K.Adj x y) (hb : β x = β y) {g : V → V} (hg : ∀ z, g z ≠ z ↔ f z ≠ z ∧ z ≠ x ∧ z ≠ y) : ∃ T', Bal β K g T' := by
  have tx := (h.supp x).2 hx
  have ty := (h.supp y).2 hy
  by_cases e : T x = y
  · have e' : T y = x := by rw [← e, h.inv]
    refine ⟨fun z => if z = x ∨ z = y then z else T z, ⟨fun z => ?_, fun z => ?_, fun z hz => ?_, fun z => ?_⟩⟩
    · by_cases a : z = x ∨ z = y
      · simp [a]
      · have a' := a; push Not at a'
        have h1 : T z ≠ x := fun e2 => a'.2 (by rw [← h.inv z, e2, e])
        have h2 : T z ≠ y := fun e2 => a'.1 (by rw [← h.inv z, e2, e'])
        simp [a, h1, h2, h.inv z]
    · rw [hg, ← h.supp]
      by_cases a : z = x ∨ z = y
      · simp only [a, if_true]; tauto
      · simp only [a, if_false]; tauto
    · by_cases a : z = x ∨ z = y
      · simp [a] at hz
      · simp only [a, if_false] at hz ⊢; exact h.adj z hz
    · by_cases a : z = x ∨ z = y
      · simp [a]
      · simp only [a, if_false]; exact h.blk z
  · refine ⟨red T x y, ⟨red_inv h.inv tx ty hxy.ne e, fun z => ?_, fun z hz => red_board hK h.inv h.adj tx ty hxy e z hz, fun z => ?_⟩⟩
    · rw [hg, red_supp h.inv tx ty hxy.ne e, h.supp]
    · unfold red
      split_ifs with a b c
      · rfl
      · rw [b, h.blk, h.blk, hb]
      · rw [c, h.blk, h.blk, hb]
      · exact h.blk z

/-- `X` is a union of components of the block graph of `f`. -/
def Closed (β : V → ι) (f : V → V) (X : Set ι) : Prop := ∀ z, f z ≠ z → β z ∈ X → β (f z) ∈ X

omit [Fintype V] [DecidableEq V] in
lemma Closed.iff {f : V → V} (hf : Involutive f) {X : Set ι} (h : Closed β f X) (z : V) : β (f z) ∈ X ↔ β z ∈ X := by
  by_cases e : f z = z
  · rw [e]
  · exact ⟨fun a => by simpa [hf z] using h (f z) (by rw [hf z]; exact Ne.symm e) a, h z e⟩

omit [Fintype V] [DecidableEq V] in
lemma Closed.compl {f : V → V} (hf : Involutive f) {X : Set ι} (h : Closed β f X) : Closed β f Xᶜ := fun z _ hz hc => hz ((h.iff hf z).1 hc)

open Classical in
lemma even_of_inv {S : Finset V} (T : V → V) (hT : Involutive T) (h1 : ∀ z ∈ S, T z ∈ S) (h2 : ∀ z ∈ S, T z ≠ z) : Even S.card := by
  have := Finset.sum_involution (s := S) (f := fun _ => (1 : ZMod 2)) (fun a _ => T a) (fun _ _ => by decide)
    (fun a ha _ => h2 a ha) (fun a ha => h1 a ha) (fun a _ => hT a)
  rw [sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

open Classical in
/-- The number of pairs of `f` that leave a union of blocks is not one. -/
lemma cut_ne_one {K : SimpleGraph V} {f T : V → V} (hf : Involutive f) (hT : Bal β K f T) (X : Set ι) (x : V) (hx : f x ≠ x) (hxX : β x ∈ X)
    (hc : ∀ z, f z ≠ z → β z ∈ X → (β (f z) ∉ X ↔ z = x)) : False := by
  let S := univ.filter fun z => f z ≠ z ∧ β z ∈ X
  have e1 : Even S.card := even_of_inv T hT.inv (fun z hz => by
      simp only [S, mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨by rw [← hT.supp, hT.inv]; exact ((hT.supp z).2 hz.1).symm, by rw [hT.blk]; exact hz.2⟩)
    (fun z hz => (hT.supp z).2 (mem_filter.1 hz).2.1)
  have xS : x ∈ S := by simp [S, hx, hxX]
  have e2 : Even (S.erase x).card := even_of_inv f hf (fun z hz => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hz
      simp only [S, mem_filter, mem_univ, true_and] at h2
      have h3 : β (f z) ∈ X := by by_contra h; exact h1 ((hc z h2.1 h2.2).1 h)
      refine mem_erase.2 ⟨fun e => ?_, by simp only [S, mem_filter, mem_univ, true_and]; exact ⟨by rw [hf]; exact h2.1.symm, h3⟩⟩
      have := (hc x hx hxX).2 rfl
      rw [← e, hf] at this; exact this h2.2)
    (fun z hz => (mem_filter.1 (mem_erase.1 hz).2).2.1)
  rw [card_erase_of_mem xS] at e2
  have : 0 < S.card := card_pos.2 ⟨x, xS⟩
  rw [Nat.even_sub (by omega)] at e2
  exact absurd (e2.1 e1) (by decide)

/-- `y` is bad for `x`: the pairs of `x` and `y` form an edge cut. -/
def Bad (β : V → ι) (f : V → V) (x y : V) : Prop :=
  ∃ X : Set ι, ∀ z, f z ≠ z → ((¬ (β z ∈ X ↔ β (f z) ∈ X)) ↔ z = x ∨ z = f x ∨ z = y ∨ z = f y)

lemma bad_unique {K : SimpleGraph V} {f T : V → V} (hf : Involutive f) (hT : Bal β K f T) {x y y' : V} (hx : f x ≠ x) (hy : f y ≠ y)
    (hy' : f y' ≠ y') (b1 : β y = β x) (b2 : β y' = β x) (n1 : y ≠ x) (n2 : y ≠ f x) (n1' : y' ≠ x) (n2' : y' ≠ f x)
    (h : Bad β f x y) (h' : Bad β f x y') : y' = y ∨ y' = f y := by
  by_contra hne
  push Not at hne
  -- normalize: the block of `x` is outside
  have norm : ∀ w, Bad β f x w → ∃ X : Set ι, β x ∉ X ∧ ∀ z, f z ≠ z → ((¬ (β z ∈ X ↔ β (f z) ∈ X)) ↔ z = x ∨ z = f x ∨ z = w ∨ z = f w) := by
    rintro w ⟨X, hX⟩
    by_cases h : β x ∈ X
    · exact ⟨Xᶜ, by simpa using h, fun z hz => by rw [← hX z hz]; simp only [Set.mem_compl_iff, not_iff_not]⟩
    · exact ⟨X, h, hX⟩
  obtain ⟨X, x1, x2⟩ := norm y h
  obtain ⟨Y, y1, y2⟩ := norm y' h'
  have fx : f (f x) ≠ f x := by rw [hf]; exact hx.symm
  have fxX : β (f x) ∈ X := by have := (x2 x hx).2 (Or.inl rfl); tauto
  have fxY : β (f x) ∈ Y := by have := (y2 x hx).2 (Or.inl rfl); tauto
  have e1 : f y ≠ x := fun e => n2 (by rw [← e, hf])
  have e2 : f y' ≠ x := fun e => n2' (by rw [← e, hf])
  have e3 : f y' ≠ y := fun e => hne.2 (by rw [← e, hf])
  have e4 : f y' ≠ f y := fun e => hne.1 (hf.injective e)
  have e5 : f y ≠ f x := fun e => n1 (hf.injective e)
  have e6 : f y' ≠ f x := fun e => n1' (hf.injective e)
  refine cut_ne_one hf hT (X ∩ Y) (f x) fx ⟨fxX, fxY⟩ fun z hz hzX => ?_
  constructor
  · intro hout
    by_contra hzx
    have hzx' : z ≠ x := fun e => x1 (e ▸ hzX.1)
    by_cases h1 : β (f z) ∈ X
    · have h2 : β (f z) ∉ Y := fun h => hout ⟨h1, h⟩
      have := (y2 z hz).1 (fun h => h2 (h.1 hzX.2))
      rcases this with h | h | h | h
      · exact hzx' h
      · exact hzx h
      · exact y1 (by rw [← b2, ← h]; exact hzX.2)
      · -- `z = f y'`, but `y'` is not in the first cut
        have := (x2 y' hy').not.2 (by push Not; exact ⟨n1', n2', hne.1, hne.2⟩)
        rw [not_not, b2, ← h] at this
        exact x1 (this.2 hzX.1)
    · have := (x2 z hz).1 (fun h => h1 (h.1 hzX.1))
      rcases this with h | h | h | h
      · exact hzx' h
      · exact hzx h
      · exact x1 (by rw [← b1, ← h]; exact hzX.1)
      · have := (y2 y hy).not.2 (by push Not; exact ⟨n1, n2, hne.1.symm, fun e => e3 (by rw [← e])⟩)
        rw [not_not, b1, ← h] at this
        exact y1 (this.2 hzX.2)
  · rintro rfl h
    rw [hf] at h
    exact x1 h.1

/-- The points that must be avoided for the second edge. -/
lemma exists_excl {K : SimpleGraph V} {f T : V → V} (hf : Involutive f) (hT : Bal β K f T) {x : V} (hx : f x ≠ x) :
    ∃ S : Finset V, S.card ≤ 4 ∧ x ∈ S ∧ f x ∈ S ∧ ∀ y, f y ≠ y → β y = β x → y ∉ S → ¬ Bad β f x y := by
  classical
  by_cases h : ∃ y₀, f y₀ ≠ y₀ ∧ β y₀ = β x ∧ y₀ ≠ x ∧ y₀ ≠ f x ∧ Bad β f x y₀
  · obtain ⟨y₀, h1, h2, h3, h4, h5⟩ := h
    refine ⟨{x, f x, y₀, f y₀}, card_le_four, by simp, by simp, fun y hy hb hS hbad => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hS
    rcases bad_unique hf hT hx h1 hy h2 hb h3 h4 hS.1 hS.2.1 h5 hbad with e | e
    · exact hS.2.2.1 e
    · exact hS.2.2.2 e
  · push Not at h
    refine ⟨{x, f x}, (card_le_two).trans (by norm_num), by simp, by simp, fun y hy hb hS => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hS
    exact h y hy hb hS.1 hS.2

lemma xor_l {a b : Prop} (h : ¬ (a ↔ b)) (ha : a) : ¬ b := fun hb => h ⟨fun _ => hb, fun _ => ha⟩
lemma xor_r {a b : Prop} (h : ¬ (a ↔ b)) (ha : ¬ a) : b := by
  by_contra hb; exact h ⟨fun x => absurd x ha, fun x => absurd x hb⟩

/-- If only one pair is cut, parity is violated. -/
lemma one_cut {K : SimpleGraph V} {f T : V → V} (hf : Involutive f) (hT : Bal β K f T) {C X : Set ι} (hC : Closed β f C) {a : V}
    (ha : f a ≠ a) (aC : β a ∈ C) (pa : ¬ (β a ∈ X ↔ β (f a) ∈ X))
    (only : ∀ z, f z ≠ z → β z ∈ C → ¬ (β z ∈ X ↔ β (f z) ∈ X) → z = a ∨ z = f a) : False := by
  by_cases hin : β a ∈ X
  · refine cut_ne_one hf hT (X ∩ C) a ha ⟨hin, aC⟩ fun z h1 h2 => ⟨fun h3 => ?_, ?_⟩
    · have h4 : β (f z) ∉ X := fun h => h3 ⟨h, hC z h1 h2.2⟩
      rcases only z h1 h2.2 (fun h => h4 (h.1 h2.1)) with h | h
      · exact h
      · exfalso; apply h4; rw [h, hf]; exact hin
    · rintro rfl h; exact xor_l pa hin h.1
  · have hin' : β (f a) ∈ X := xor_r pa hin
    refine cut_ne_one hf hT (X ∩ C) (f a) (by rw [hf]; exact ha.symm) ⟨hin', hC a ha aC⟩ fun z h1 h2 => ⟨fun h3 => ?_, ?_⟩
    · have h4 : β (f z) ∉ X := fun h => h3 ⟨h, hC z h1 h2.2⟩
      rcases only z h1 h2.2 (fun h => h4 (h.1 h2.1)) with h | h
      · exact absurd (h ▸ h2.1) hin
      · exact h
    · rintro rfl h; rw [hf] at h; exact hin h.1

lemma half_cut {K : SimpleGraph V} {f T : V → V} (hf : Involutive f) (hT : Bal β K f T) {C X : Set ι} {u w : V} (hC : Closed β f C)
    (hu : f u ≠ u) (hw : f w ≠ w) (hb : β w = β u) (_n : w ≠ u) (_m : w ≠ f u) (uC : β u ∈ C) (hbad : ¬ Bad β f u w)
    (hcut : ∀ z, f z ≠ z → β z ∈ C → ¬ (β z ∈ X ↔ β (f z) ∈ X) → z = u ∨ z = f u ∨ z = w ∨ z = f w) :
    ∀ z, f z ≠ z → β z ∈ C → (β z ∈ X ↔ β (f z) ∈ X) := by
  by_contra hex
  push Not at hex
  have hwC : β w ∈ C := hb ▸ uC
  let P : V → Prop := fun z => ¬ (β z ∈ X ↔ β (f z) ∈ X)
  have Pf : ∀ z, P (f z) → P z := fun z h h' => h (by rw [hf z]; exact h'.symm)
  have Pf' : ∀ z, P z → P (f z) := fun z h => Pf (f z) (by rw [hf z]; exact h)
  have both : P u ∧ P w := by
    obtain ⟨z, h1, h2, h3⟩ := hex
    have pz : P z := by
      intro h
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact b (h.1 a)
      · exact a (h.2 b)
    have hor : P u ∨ P w := by
      rcases hcut z h1 h2 pz with h | h | h | h
      · exact Or.inl (h ▸ pz)
      · exact Or.inl (Pf u (h ▸ pz))
      · exact Or.inr (h ▸ pz)
      · exact Or.inr (Pf w (h ▸ pz))
    by_contra hnb
    rcases hor with h | h
    · have hn : ¬ P w := fun h' => hnb ⟨h, h'⟩
      refine one_cut hf hT hC hu uC h fun z a b c => ?_
      rcases hcut z a b c with e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd (e ▸ c) hn
      · exact absurd (Pf w (e ▸ c)) hn
    · have hn : ¬ P u := fun h' => hnb ⟨h', h⟩
      refine one_cut hf hT hC hw hwC h fun z a b c => ?_
      rcases hcut z a b c with e | e | e | e
      · exact absurd (e ▸ c) hn
      · exact absurd (Pf u (e ▸ c)) hn
      · exact Or.inl e
      · exact Or.inr e
  refine hbad ⟨X ∩ C, fun z hz => ⟨fun h => ?_, ?_⟩⟩
  · have cz := hC.iff hf z
    have zC : β z ∈ C := by
      by_contra h'
      exact h ⟨fun a => absurd a.2 h', fun a => absurd (cz.1 a.2) h'⟩
    exact hcut z hz zC (fun h' => h ⟨fun a => ⟨h'.1 a.1, cz.2 a.2⟩, fun a => ⟨h'.2 a.1, zC⟩⟩)
  · have k : ∀ z, β z ∈ C → P z → ¬ (β z ∈ X ∩ C ↔ β (f z) ∈ X ∩ C) := fun z a p h =>
      p ⟨fun hx => (h.1 ⟨hx, a⟩).1, fun hx => (h.2 ⟨hx, (hC.iff hf z).2 a⟩).1⟩
    rintro (h | h | h | h) <;> rw [h]
    · exact k u uC both.1
    · exact k (f u) (hC u hu uC) (Pf' u both.1)
    · exact k w hwC both.2
    · exact k (f w) (hC w hw hwC) (Pf' w both.2)

set_option maxHeartbeats 1000000 in
/-- Joining two components by two edges. -/
lemma join_closed {K : SimpleGraph V} {f T : V → V} (hf : Involutive f) (hT : Bal β K f T) {x x' y y' : V}
    (hx : f x ≠ x) (hx' : f x' ≠ x') (hy : f y ≠ y) (hy' : f y' ≠ y') {A : Set ι} (hA : Closed β f A) (xA : β x ∈ A) (xA' : β x' ∉ A)
    (b1 : β y = β x) (b2 : β y' = β x') (n1 : y ≠ x) (n2 : y ≠ f x) (n1' : y' ≠ x') (n2' : y' ≠ f x')
    (g1 : ¬ Bad β f x y) (g2 : ¬ Bad β f x' y') {X : Set ι} (hX : Closed β (red (red f x x') y y') X) :
    Closed β f X ∧ (β x ∈ X ↔ β x' ∈ X) := by
  have hxx' : x ≠ x' := fun e => xA' (e ▸ xA)
  have fxx' : f x ≠ x' := fun e => xA' (by rw [← e, hA.iff hf]; exact xA)
  have i1 := red_inv hf hx hx' hxx' fxx'
  have s1 := red_supp hf hx hx' hxx' fxx'
  have yA : β y ∈ A := b1 ▸ xA
  have yA' : β y' ∉ A := b2 ▸ xA'
  have hyx' : y ≠ x' := fun e => xA' (e ▸ yA)
  have hyfx' : y ≠ f x' := fun e => xA' (by rw [← hA.iff hf, ← e]; exact yA)
  have hy'x : y' ≠ x := fun e => yA' (e ▸ xA)
  have hy'fx : y' ≠ f x := fun e => yA' (by rw [e, hA.iff hf]; exact xA)
  have hyy' : y ≠ y' := fun e => yA' (e ▸ yA)
  have fyy' : f y ≠ y' := fun e => yA' (by rw [← e, hA.iff hf]; exact yA)
  have ry : red f x x' y = f y := by simp [red, n1, n2, hyx', hyfx']
  have ry' : red f x x' y' = f y' := by simp [red, n1', n2', hy'x, hy'fx]
  have i2 := red_inv i1 (by rw [ry]; exact hy) (by rw [ry']; exact hy') hyy' (by rw [ry]; exact fyy')
  set g := red (red f x x') y y' with hg
  -- values of the new request
  have gf : ∀ z, f z ≠ z → z ≠ x → z ≠ f x → z ≠ x' → z ≠ f x' → z ≠ y → z ≠ f y → z ≠ y' → z ≠ f y' → g z = f z :=
    fun z _ a1 a2 a3 a4 a5 a6 a7 a8 => by
      have : red f x x' z = f z := by simp [red, a1, a2, a3, a4]
      rw [hg, red, ry, ry', this]; simp [a5, a6, a7, a8]
  have injf := hf.injective
  have r1 : red f x x' (f x) = f x' := by simp [red, hx, fxx']
  have gx : g (f x) = f x' := by
    rw [hg, red, ry, ry', r1]
    have c1 : f x ≠ y := n2.symm
    have c2 : f x ≠ y' := hy'fx.symm
    have c3 : f x ≠ f y := fun e => n1 (injf e).symm
    have c4 : f x ≠ f y' := fun e => hy'x (injf e).symm
    simp [c1, c2, c3, c4]
  have eX : ∀ z, β (g z) ∈ X ↔ β z ∈ X := hX.iff i2
  have linkX : β (f x) ∈ X ↔ β (f x') ∈ X := by have := eX (f x); rw [gx] at this; exact this.symm
  -- cut of `X` under `f`
  have cut : ∀ z, f z ≠ z → ¬ (β z ∈ X ↔ β (f z) ∈ X) →
      z = x ∨ z = f x ∨ z = x' ∨ z = f x' ∨ z = y ∨ z = f y ∨ z = y' ∨ z = f y' := fun z hz hc => by
    by_contra h
    push Not at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    have := eX z
    rw [gf z hz a1 a2 a3 a4 a5 a6 a7 a8] at this
    exact hc this.symm
  have hX' : Closed β f X := fun z hz hzX => by
    by_cases zA : β z ∈ A
    · refine (half_cut hf hT hA hx hy b1 n1 n2 xA g1 (fun w h1 h2 h3 => ?_) z hz zA).1 hzX
      have nx' : w ≠ x' := fun e => xA' (e ▸ h2)
      have nfx' : w ≠ f x' := fun e => xA' (by rw [← hA.iff hf, ← e]; exact h2)
      have ny' : w ≠ y' := fun e => yA' (e ▸ h2)
      have nfy' : w ≠ f y' := fun e => yA' (by rw [← hA.iff hf, ← e]; exact h2)
      rcases cut w h1 h3 with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h nx'
      · exact absurd h nfx'
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h ny'
      · exact absurd h nfy'
    · refine (half_cut hf hT (hA.compl hf) hx' hy' b2 n1' n2' xA' g2 (fun w h1 h2 h3 => ?_) z hz zA).1 hzX
      have nx' : w ≠ x := fun e => h2 (e ▸ xA)
      have nfx' : w ≠ f x := fun e => h2 (by rw [e, hA.iff hf]; exact xA)
      have ny' : w ≠ y := fun e => h2 (e ▸ yA)
      have nfy' : w ≠ f y := fun e => h2 (by rw [e, hA.iff hf]; exact yA)
      rcases cut w h1 h3 with h | h | h | h | h | h | h | h
      · exact absurd h nx'
      · exact absurd h nfx'
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h ny'
      · exact absurd h nfy'
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  exact ⟨hX', by rw [← hX'.iff hf x, linkX, hX'.iff hf x']⟩

end Blocks
end Jackson
