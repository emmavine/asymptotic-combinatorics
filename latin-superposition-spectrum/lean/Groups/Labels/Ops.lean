module

public import Groups.Steps

/-!
# Lists of balanced operations, first part: the three kinds of operations

`Base`: the alphabet, the physical pairs `(zp P, zm P)` of each digit, the list `A` of rectangles on the names, the carries `W`.
A formal operation `ω : Fo` is a rectangle of `A` or a carry; it has two rows and a vector `f ω` of digits. An occurrence is a
unit of such a vector. `Attach`: a pair for each occurrence, and the list `E` of rectangles on the pairs.

* `opF ω`: a rectangle with its digits, or a carry;
* `opE r`: a rectangle on the pairs.

`opF_pos`, `opF_neg`, `opF_ent`, `opE_pos`, ... describe the uses of an operation by its uses on two separate tables: the names,
and the pairs.
-/

@[expose] public section

namespace Groups.Labels

open Finset

structure Base (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] where
  S : Type
  [fS : Fintype S]
  [dS : DecidableEq S]
  val : S → M.H
  dig : M.H → Finset S
  dig_sum : ∀ h, ∑ s ∈ dig h, val s = h
  N : ℕ
  zp : S × Fin N → M.α
  zm : S × Fin N → M.α
  inj : Function.Injective (Sum.elim zp zm)
  zval : ∀ P, M.π (zp P) - M.π (zm P) = val P.1
  A : Finset (Rect ι M.Nam)
  A_ok : ∀ r ∈ A, r.Ok
  A_side : ∀ r ∈ A, r.1.2.1 = r.2.2.1 ∧ r.1.2.1 ≠ 2
  W : Type
  [fW : Fintype W]
  [dW : DecidableEq W]
  ws : W → ι
  wt : W → ι
  ws_ne : ∀ w, ws w ≠ wt w
  wf : W → S → ℤ
  wf_val : ∀ w, ∑ s, wf w s • val s = 0

attribute [instance] Base.fS Base.dS Base.fW Base.dW

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Base

variable (B : Base M ι)

/-- The physical pairs. -/
abbrev Pr := B.S × Fin B.N

/-- The formal operations. -/
abbrev Fo := {r // r ∈ B.A} ⊕ B.W

def r1 : B.Fo → ι
  | .inl r => r.1.1.1
  | .inr w => B.ws w

def r2 : B.Fo → ι
  | .inl r => r.1.2.1
  | .inr w => B.wt w

theorem r_ne (ω : B.Fo) : B.r1 ω ≠ B.r2 ω := by
  rcases ω with r | w
  · exact (B.A_ok r.1 r.2).1
  · exact B.ws_ne w

/-- The vector of digits. -/
def f : B.Fo → B.S → ℤ
  | .inl r => fun s => if s ∈ B.dig (M.π r.1.2.2.2 - M.π r.1.1.2.2) then 1 else 0
  | .inr w => B.wf w

/-- The units of the vector of digits of `ω`. -/
abbrev Un (ω : B.Fo) := Σ s : B.S, Fin (B.f ω s).natAbs

/-- The occurrences. -/
abbrev Occ := Σ ω : B.Fo, B.Un ω

/-- `+1` in the first row, `-1` in the second one. -/
def rs (ω : B.Fo) (i : ι) : ℤ := (if i = B.r1 ω then 1 else 0) - if i = B.r2 ω then 1 else 0

/-- The sign of an occurrence in the row `i`. -/
def sn (o : B.Occ) (i : ι) : ℤ := (B.f o.1 o.2.1).sign * B.rs o.1 i

theorem f_ne {ω : B.Fo} (q : B.Un ω) : B.f ω q.1 ≠ 0 := by
  intro h
  have : 0 < (B.f ω q.1).natAbs := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2
  rw [h] at this
  exact absurd this (lt_irrefl _)

theorem rs_ne_zero {ω : B.Fo} {i : ι} : B.rs ω i ≠ 0 ↔ i = B.r1 ω ∨ i = B.r2 ω := by
  unfold rs
  have := B.r_ne ω
  constructor
  · intro h
    by_contra q
    obtain ⟨h1, h2⟩ := not_or.1 q
    rw [if_neg h1, if_neg h2] at h
    exact h rfl
  · rintro (rfl | rfl)
    · rw [if_pos rfl, if_neg this]; decide
    · rw [if_neg this.symm, if_pos rfl]; decide

theorem sn_ne_zero {o : B.Occ} {i : ι} : B.sn o i ≠ 0 ↔ i = B.r1 o.1 ∨ i = B.r2 o.1 := by
  unfold sn
  rw [mul_ne_zero_iff, rs_ne_zero, and_iff_right]
  exact fun h => B.f_ne o.2 (Int.sign_eq_zero_iff_zero.1 h)

theorem sn_cases (o : B.Occ) (i : ι) : B.sn o i = -1 ∨ B.sn o i = 0 ∨ B.sn o i = 1 := by
  unfold sn rs
  rcases Int.sign_trichotomy (B.f o.1 o.2.1) with h | h | h <;> rw [h] <;> split_ifs <;> simp

end Base

/-- A pair for each occurrence, and the rectangles on the pairs. `G` contains the places which are already used. -/
structure Attach (B : Base M ι) where
  g : B.Occ → Fin B.N
  G : Finset (ι × M.Nam)
  A_G : ∀ r ∈ B.A, ∀ p, r.Pos p ∨ r.Neg p → p ∈ G
  g_ne : ∀ o o' : B.Occ, o ≠ o' → o.2.1 = o'.2.1 → (∃ i, B.sn o i ≠ 0 ∧ B.sn o' i ≠ 0) → g o ≠ g o'
  g_out : ∀ (o : B.Occ) i, B.sn o i ≠ 0 → (i, ((0 : Fin 3), B.zp (o.2.1, g o))) ∉ G ∧ (i, ((0 : Fin 3), B.zm (o.2.1, g o))) ∉ G
  E : Finset (Rect ι B.Pr)
  E_ok : ∀ r ∈ E, r.Ok
  E_dig : ∀ r ∈ E, r.1.2.1 = r.2.2.1
  E_out : ∀ r ∈ E, ∀ i P, r.Pos (i, P) ∨ r.Neg (i, P) → (i, ((0 : Fin 3), B.zp P)) ∉ G ∧ (i, ((0 : Fin 3), B.zm P)) ∉ G

namespace Attach

variable {B : Base M ι} (T : Attach B)

/-- The pair of an occurrence. -/
def pr (o : B.Occ) : B.Pr := (o.2.1, T.g o)

theorem pr_ne {o o' : B.Occ} (ne : o ≠ o') {i : ι} (h : B.sn o i ≠ 0) (h' : B.sn o' i ≠ 0) : T.pr o ≠ T.pr o' := by
  intro e
  have e1 : o.2.1 = o'.2.1 := congrArg Prod.fst e
  exact T.g_ne o o' ne e1 ⟨i, h, h'⟩ (congrArg Prod.snd e)

end Attach

/-- The names of the two elements of a pair. -/
def Base.np (B : Base M ι) (P : B.Pr) : M.Nam := (0, B.zp P)
def Base.nm (B : Base M ι) (P : B.Pr) : M.Nam := (0, B.zm P)

namespace Base

variable (B : Base M ι)

theorem np_inj {P Q : B.Pr} : B.np P = B.np Q ↔ P = Q := by
  constructor
  · intro h
    have : Sum.elim B.zp B.zm (.inl P) = Sum.elim B.zp B.zm (.inl Q) := congrArg Prod.snd h
    exact Sum.inl_injective (B.inj this)
  · rintro rfl; rfl

theorem nm_inj {P Q : B.Pr} : B.nm P = B.nm Q ↔ P = Q := by
  constructor
  · intro h
    have : Sum.elim B.zp B.zm (.inr P) = Sum.elim B.zp B.zm (.inr Q) := congrArg Prod.snd h
    exact Sum.inr_injective (B.inj this)
  · rintro rfl; rfl

theorem np_ne_nm (P Q : B.Pr) : B.np P ≠ B.nm Q := by
  intro h
  have : Sum.elim B.zp B.zm (.inl P) = Sum.elim B.zp B.zm (.inr Q) := congrArg Prod.snd h
  exact absurd (B.inj this) Sum.inl_ne_inr

/-- The table on the names defined by a table on the pairs. -/
def lift (Y : ι × B.Pr → ℤ) (p : ι × M.Nam) : ℤ :=
  ∑ P, Y (p.1, P) * ((if p.2 = B.np P then 1 else 0) - if p.2 = B.nm P then 1 else 0)

theorem lift_add (Y Y' : ι × B.Pr → ℤ) (p : ι × M.Nam) : B.lift (fun q => Y q + Y' q) p = B.lift Y p + B.lift Y' p := by
  unfold lift
  rw [← sum_add_distrib]
  exact sum_congr rfl fun P _ => by ring

theorem lift_sum {κ : Type} (Q : Finset κ) (Y : κ → ι × B.Pr → ℤ) (p : ι × M.Nam) :
    B.lift (fun q => ∑ k ∈ Q, Y k q) p = ∑ k ∈ Q, B.lift (Y k) p := by
  unfold lift
  rw [sum_comm]
  exact sum_congr rfl fun P _ => by rw [sum_mul]

theorem lift_zero (p : ι × M.Nam) : B.lift (fun _ => 0) p = 0 := by simp [lift]

end Base

/-! ## The rectangles with their digits, and the carries -/

section OpF

variable {B : Base M ι} (T : Attach B)

/-- The two vertices of an occurrence, in the order given by its sign. -/
def ends (o : B.Occ) : M.Nam × M.Nam :=
  if 0 < B.f o.1 o.2.1 then (B.np (T.pr o), B.nm (T.pr o)) else (B.nm (T.pr o), B.np (T.pr o))

/-- The pair of vertices of a rectangle; none for a carry. -/
def first : B.Fo → Finset (M.Nam × M.Nam)
  | .inl r => {(r.1.1.2, r.1.2.2)}
  | .inr _ => ∅

def opF (ω : B.Fo) : Op M ι := ((B.r1 ω, B.r2 ω), first ω ∪ univ.image fun q : B.Un ω => ends T ⟨ω, q⟩)

theorem mem_opF {ω : B.Fo} {q : M.Nam × M.Nam} :
    q ∈ (opF T ω).2 ↔ q ∈ first ω ∨ ∃ u : B.Un ω, ends T ⟨ω, u⟩ = q := by
  simp [opF]

theorem sn_r1 (o : B.Occ) : B.sn o (B.r1 o.1) ≠ 0 := B.sn_ne_zero.2 (Or.inl rfl)

theorem unit_ne {ω : B.Fo} {u u' : B.Un ω} (ne : u ≠ u') : T.pr ⟨ω, u⟩ ≠ T.pr ⟨ω, u'⟩ :=
  T.pr_ne (fun e => ne (by simpa using e)) (sn_r1 ⟨ω, u⟩) (sn_r1 ⟨ω, u'⟩)

theorem ends_cases (o : B.Occ) : ((ends T o).1 = B.np (T.pr o) ∧ (ends T o).2 = B.nm (T.pr o)) ∨
    ((ends T o).1 = B.nm (T.pr o) ∧ (ends T o).2 = B.np (T.pr o)) := by
  unfold ends; split_ifs <;> simp

/-- The vertices of a rectangle are not vertices of pairs attached to it. -/
theorem first_out {r : {r // r ∈ B.A}} (u : B.Un (.inl r)) : r.1.1.2 ≠ B.np (T.pr ⟨.inl r, u⟩) ∧
    r.1.1.2 ≠ B.nm (T.pr ⟨.inl r, u⟩) ∧ r.1.2.2 ≠ B.np (T.pr ⟨.inl r, u⟩) ∧ r.1.2.2 ≠ B.nm (T.pr ⟨.inl r, u⟩) := by
  have h := T.g_out ⟨.inl r, u⟩ _ (sn_r1 ⟨.inl r, u⟩)
  have g1 : (r.1.1.1, r.1.1.2) ∈ T.G := T.A_G r.1 r.2 _ (Or.inl (Or.inl rfl))
  have g2 : (r.1.1.1, r.1.2.2) ∈ T.G := T.A_G r.1 r.2 _ (Or.inr (Or.inl rfl))
  refine ⟨fun e => h.1 ?_, fun e => h.2 ?_, fun e => h.1 ?_, fun e => h.2 ?_⟩
  · rw [e] at g1; exact g1
  · rw [e] at g1; exact g1
  · rw [e] at g2; exact g2
  · rw [e] at g2; exact g2

theorem ends_inj {ω : B.Fo} : Function.Injective fun u : B.Un ω => ends T ⟨ω, u⟩ := by
  intro u u' e
  by_contra ne
  have h := unit_ne T ne
  have e1 : (ends T ⟨ω, u⟩).1 = (ends T ⟨ω, u'⟩).1 := congrArg Prod.fst e
  rcases ends_cases T ⟨ω, u⟩ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases ends_cases T ⟨ω, u'⟩ with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1, h2] at e1
  · exact h (B.np_inj.1 e1)
  · exact B.np_ne_nm _ _ e1
  · exact B.np_ne_nm _ _ e1.symm
  · exact h (B.nm_inj.1 e1)

theorem disj_first (ω : B.Fo) : Disjoint (first ω) (univ.image fun q : B.Un ω => ends T ⟨ω, q⟩) := by
  rw [disjoint_left]
  rcases ω with r | w
  · intro q hq h
    rw [show q = (r.1.1.2, r.1.2.2) from mem_singleton.1 hq] at h
    obtain ⟨u, -, e⟩ := mem_image.1 h
    have o := first_out T u
    have e1 : (ends T ⟨.inl r, u⟩).1 = r.1.1.2 := congrArg Prod.fst e
    rcases ends_cases T ⟨.inl r, u⟩ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at e1
    · exact o.1 e1.symm
    · exact o.2.1 e1.symm
  · exact fun q hq => absurd hq (notMem_empty q)

/-- The sum of a function over the pairs of vertices of `opF ω`. -/
theorem sum_opF {R : Type} [AddCommMonoid R] (ω : B.Fo) (h : M.Nam × M.Nam → R) :
    ∑ q ∈ (opF T ω).2, h q = ∑ q ∈ first ω, h q + ∑ u : B.Un ω, h (ends T ⟨ω, u⟩) := by
  unfold opF
  rw [sum_union (disj_first T ω), sum_image fun u _ u' _ e => ends_inj T e]

theorem ends_label (o : B.Occ) : M.π (ends T o).1.2 - M.π (ends T o).2.2 = (B.f o.1 o.2.1).sign • B.val o.2.1 := by
  have z := B.zval (T.pr o)
  unfold ends
  split_ifs with h
  · rw [Int.sign_eq_one_of_pos h, one_smul]; exact z
  · have : B.f o.1 o.2.1 < 0 := lt_of_le_of_ne (not_lt.1 h) (B.f_ne o.2)
    rw [Int.sign_eq_neg_one_of_neg this, neg_smul, one_smul, ← neg_sub]
    exact congrArg Neg.neg z

theorem sum_units {R : Type} [AddCommGroup R] (ω : B.Fo) (h : B.S → R) :
    ∑ u : B.Un ω, (B.f ω u.1).sign • h u.1 = ∑ s, B.f ω s • h s := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  change ∑ _y : Fin (B.f ω s).natAbs, (B.f ω s).sign • h s = _
  rw [sum_const, card_univ, Fintype.card_fin, ← natCast_zsmul, smul_smul, mul_comm, Int.sign_mul_natAbs]

theorem first_label (ω : B.Fo) : ∑ q ∈ first ω, (M.π q.1.2 - M.π q.2.2) + ∑ s, B.f ω s • B.val s = 0 := by
  rcases ω with r | w
  · have e : ∑ s, B.f (.inl r) s • B.val s = M.π r.1.2.2.2 - M.π r.1.1.2.2 := by
      rw [← B.dig_sum (M.π r.1.2.2.2 - M.π r.1.1.2.2)]
      simp only [Base.f, ite_smul, one_smul, zero_smul]
      rw [sum_ite_mem, univ_inter]
    rw [e]
    simp [first]
  · rw [show ∑ s, B.f (.inr w) s • B.val s = 0 from B.wf_val w]; simp [first]

theorem opF_ok (ω : B.Fo) {k : ℝ} (hk : ((1 + ∑ s, (B.f ω s).natAbs : ℕ) : ℝ) ≤ k) : (opF T ω).Ok k where
  ne := B.r_ne ω
  side q hq := by
    rcases (mem_opF T).1 hq with h | ⟨u, rfl⟩
    · rcases ω with r | w
      · rw [show q = (r.1.1.2, r.1.2.2) from mem_singleton.1 h]; exact B.A_side r.1 r.2
      · exact absurd h (notMem_empty q)
    · rcases ends_cases T ⟨ω, u⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨rfl, (by decide : (0 : Fin 3) ≠ 2)⟩
  diff q hq := by
    rcases (mem_opF T).1 hq with h | ⟨u, rfl⟩
    · rcases ω with r | w
      · rw [show q = (r.1.1.2, r.1.2.2) from mem_singleton.1 h]; exact (B.A_ok r.1 r.2).2
      · exact absurd h (notMem_empty q)
    · rcases ends_cases T ⟨ω, u⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact B.np_ne_nm _ _
      · exact (B.np_ne_nm _ _).symm
  diff' q hq q' hq' ne := by
    rcases (mem_opF T).1 hq with h | ⟨u, rfl⟩ <;> rcases (mem_opF T).1 hq' with h' | ⟨u', rfl⟩
    · rcases ω with r | w
      · exact absurd ((mem_singleton.1 h).trans (mem_singleton.1 h').symm) ne
      · exact absurd h (notMem_empty q)
    · rcases ω with r | w
      · obtain ⟨o1, o2, o3, o4⟩ := first_out T u'
        rw [show q = (r.1.1.2, r.1.2.2) from mem_singleton.1 h]
        rcases ends_cases T ⟨.inl r, u'⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        exacts [⟨o1, o2, o4⟩, ⟨o2, o1, o3⟩]
      · exact absurd h (notMem_empty q)
    · rcases ω with r | w
      · obtain ⟨o1, o2, o3, o4⟩ := first_out T u
        rw [show q' = (r.1.1.2, r.1.2.2) from mem_singleton.1 h']
        rcases ends_cases T ⟨.inl r, u⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        exacts [⟨o1.symm, o3.symm, o4.symm⟩, ⟨o2.symm, o4.symm, o3.symm⟩]
      · exact absurd h' (notMem_empty q')
    · have d := unit_ne T (u := u) (u' := u') fun e => ne (by rw [e])
      rcases ends_cases T ⟨ω, u⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ends_cases T ⟨ω, u'⟩ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h1, h2, h3, h4]
      · exact ⟨fun e => d (B.np_inj.1 e), B.np_ne_nm _ _, fun e => d (B.nm_inj.1 e)⟩
      · exact ⟨B.np_ne_nm _ _, fun e => d (B.np_inj.1 e), (B.np_ne_nm _ _).symm⟩
      · exact ⟨(B.np_ne_nm _ _).symm, fun e => d (B.nm_inj.1 e), B.np_ne_nm _ _⟩
      · exact ⟨fun e => d (B.nm_inj.1 e), (B.np_ne_nm _ _).symm, fun e => d (B.np_inj.1 e)⟩
  label := by
    rw [sum_opF T ω fun q => M.π q.1.2 - M.π q.2.2]
    simp only [ends_label]
    rw [sum_units ω B.val]
    exact first_label ω
  size := by
    refine le_trans ?_ hk
    have h1 : (first ω).card ≤ 1 := by rcases ω with r | w <;> simp [first]
    have h2 : (univ.image fun q : B.Un ω => ends T ⟨ω, q⟩).card ≤ ∑ s, (B.f ω s).natAbs := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_sigma]; simp
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-! ### The uses, on the names and on the pairs -/

/-- The entries of `ω` on the names: those of the rectangle. -/
def aent : B.Fo → ι × M.Nam → ℤ
  | .inl r => r.1.ent
  | .inr _ => fun _ => 0

def apos : B.Fo → ι × M.Nam → Prop
  | .inl r => r.1.Pos
  | .inr _ => fun _ => False

def aneg : B.Fo → ι × M.Nam → Prop
  | .inl r => r.1.Neg
  | .inr _ => fun _ => False

/-- The entries of `ω` on the pairs. -/
def pent (ω : B.Fo) (q : ι × B.Pr) : ℤ := ∑ u : B.Un ω, if T.pr ⟨ω, u⟩ = q.2 then B.sn ⟨ω, u⟩ q.1 else 0

/-- `ω` uses the pair `P` in the row `i` with the sign `s`. -/
def puse (ω : B.Fo) (s : ℤ) (q : ι × B.Pr) : Prop := ∃ u : B.Un ω, T.pr ⟨ω, u⟩ = q.2 ∧ B.sn ⟨ω, u⟩ q.1 = s

theorem ends_ind (o : B.Occ) (v : M.Nam) :
    ((if v = (ends T o).1 then 1 else 0) - if v = (ends T o).2 then 1 else 0 : ℤ) =
      (B.f o.1 o.2.1).sign * ((if v = B.np (T.pr o) then 1 else 0) - if v = B.nm (T.pr o) then 1 else 0) := by
  unfold ends
  split_ifs with h
  all_goals first
    | rw [Int.sign_eq_one_of_pos h]
    | rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.1 h) (B.f_ne o.2))]
  all_goals simp_all

theorem opF_ent (ω : B.Fo) (p : ι × M.Nam) : (opF T ω).ent p = aent ω p + B.lift (pent T ω) p := by
  have e1 : (opF T ω).ent p = B.rs ω p.1 * ∑ q ∈ (opF T ω).2, ((if p.2 = q.1 then 1 else 0) - if p.2 = q.2 then 1 else 0) :=
    rfl
  rw [e1, sum_opF T ω, mul_add]
  congr 1
  · rcases ω with r | w
    · unfold first
      rw [sum_singleton]
      rfl
    · simp [first, aent]
  · unfold Base.lift pent
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_ite_eq univ (T.pr ⟨ω, u⟩), if_pos (mem_univ _), ends_ind]
    unfold Base.sn
    ring

theorem occ_pos (o : B.Occ) (i : ι) (v : M.Nam) :
    ((i, v) = (B.r1 o.1, (ends T o).1) ∨ (i, v) = (B.r2 o.1, (ends T o).2)) ↔
      (v = B.np (T.pr o) ∧ B.sn o i = 1) ∨ (v = B.nm (T.pr o) ∧ B.sn o i = -1) := by
  have ne := B.r_ne o.1
  have a := B.np_ne_nm (T.pr o) (T.pr o)
  unfold ends Base.sn Base.rs
  rcases lt_or_gt_of_ne (B.f_ne o.2) with h | h
  · rw [if_neg (not_lt.2 h.le), Int.sign_eq_neg_one_of_neg h]
    simp only [Prod.mk.injEq]
    by_cases h1 : i = B.r1 o.1
    · have h2 : i ≠ B.r2 o.1 := fun e => ne (h1.symm.trans e)
      simp [h1, ne]
    · by_cases h2 : i = B.r2 o.1
      · simp [h2, ne.symm]
      · simp [h1, h2]
  · rw [if_pos h, Int.sign_eq_one_of_pos h]
    simp only [Prod.mk.injEq]
    by_cases h1 : i = B.r1 o.1
    · simp [h1, ne]
    · by_cases h2 : i = B.r2 o.1
      · simp [h2, ne.symm]
      · simp [h1, h2]

theorem occ_neg (o : B.Occ) (i : ι) (v : M.Nam) :
    ((i, v) = (B.r1 o.1, (ends T o).2) ∨ (i, v) = (B.r2 o.1, (ends T o).1)) ↔
      (v = B.np (T.pr o) ∧ B.sn o i = -1) ∨ (v = B.nm (T.pr o) ∧ B.sn o i = 1) := by
  have ne := B.r_ne o.1
  unfold ends Base.sn Base.rs
  rcases lt_or_gt_of_ne (B.f_ne o.2) with h | h
  · rw [if_neg (not_lt.2 h.le), Int.sign_eq_neg_one_of_neg h]
    simp only [Prod.mk.injEq]
    by_cases h1 : i = B.r1 o.1
    · simp [h1, ne]
    · by_cases h2 : i = B.r2 o.1
      · simp [h2, ne.symm]
      · simp [h1, h2]
  · rw [if_pos h, Int.sign_eq_one_of_pos h]
    simp only [Prod.mk.injEq]
    by_cases h1 : i = B.r1 o.1
    · simp [h1, ne]
    · by_cases h2 : i = B.r2 o.1
      · simp [h2, ne.symm]
      · simp [h1, h2]

theorem opF_pos (ω : B.Fo) (i : ι) (v : M.Nam) : (opF T ω).Pos (i, v) ↔ apos ω (i, v) ∨
    (∃ P, v = B.np P ∧ puse T ω 1 (i, P)) ∨ ∃ P, v = B.nm P ∧ puse T ω (-1) (i, P) := by
  have key : (opF T ω).Pos (i, v) ↔ apos ω (i, v) ∨ ∃ u : B.Un ω,
      (i, v) = (B.r1 ω, (ends T ⟨ω, u⟩).1) ∨ (i, v) = (B.r2 ω, (ends T ⟨ω, u⟩).2) := by
    constructor
    · rintro ⟨q, hq, h⟩
      rcases (mem_opF T).1 hq with h' | ⟨u, rfl⟩
      · rcases ω with r | w
        · rw [show q = (r.1.1.2, r.1.2.2) from mem_singleton.1 h'] at h; exact Or.inl h
        · exact absurd h' (notMem_empty q)
      · exact Or.inr ⟨u, h⟩
    · rintro (h | ⟨u, h⟩)
      · rcases ω with r | w
        · exact ⟨(r.1.1.2, r.1.2.2), (mem_opF T).2 (Or.inl (mem_singleton_self _)), h⟩
        · exact h.elim
      · exact ⟨_, (mem_opF T).2 (Or.inr ⟨u, rfl⟩), h⟩
  rw [key]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u, h⟩
    rcases (occ_pos T ⟨ω, u⟩ i v).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, h1, u, rfl, h2⟩
    · exact Or.inr ⟨_, h1, u, rfl, h2⟩
  · rintro (⟨P, h1, u, h3, h2⟩ | ⟨P, h1, u, h3, h2⟩)
    · exact ⟨u, (occ_pos T ⟨ω, u⟩ i v).2 (Or.inl ⟨by rw [h1, h3], h2⟩)⟩
    · exact ⟨u, (occ_pos T ⟨ω, u⟩ i v).2 (Or.inr ⟨by rw [h1, h3], h2⟩)⟩

theorem opF_neg (ω : B.Fo) (i : ι) (v : M.Nam) : (opF T ω).Neg (i, v) ↔ aneg ω (i, v) ∨
    (∃ P, v = B.np P ∧ puse T ω (-1) (i, P)) ∨ ∃ P, v = B.nm P ∧ puse T ω 1 (i, P) := by
  have key : (opF T ω).Neg (i, v) ↔ aneg ω (i, v) ∨ ∃ u : B.Un ω,
      (i, v) = (B.r1 ω, (ends T ⟨ω, u⟩).2) ∨ (i, v) = (B.r2 ω, (ends T ⟨ω, u⟩).1) := by
    constructor
    · rintro ⟨q, hq, h⟩
      rcases (mem_opF T).1 hq with h' | ⟨u, rfl⟩
      · rcases ω with r | w
        · rw [show q = (r.1.1.2, r.1.2.2) from mem_singleton.1 h'] at h; exact Or.inl h
        · exact absurd h' (notMem_empty q)
      · exact Or.inr ⟨u, h⟩
    · rintro (h | ⟨u, h⟩)
      · rcases ω with r | w
        · exact ⟨(r.1.1.2, r.1.2.2), (mem_opF T).2 (Or.inl (mem_singleton_self _)), h⟩
        · exact h.elim
      · exact ⟨_, (mem_opF T).2 (Or.inr ⟨u, rfl⟩), h⟩
  rw [key]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u, h⟩
    rcases (occ_neg T ⟨ω, u⟩ i v).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, h1, u, rfl, h2⟩
    · exact Or.inr ⟨_, h1, u, rfl, h2⟩
  · rintro (⟨P, h1, u, h3, h2⟩ | ⟨P, h1, u, h3, h2⟩)
    · exact ⟨u, (occ_neg T ⟨ω, u⟩ i v).2 (Or.inl ⟨by rw [h1, h3], h2⟩)⟩
    · exact ⟨u, (occ_neg T ⟨ω, u⟩ i v).2 (Or.inr ⟨by rw [h1, h3], h2⟩)⟩

/-! ## The rectangles on the pairs -/

/-- `(e_i - e_j)(e_P - e_P')ᵀ` on the pairs `P = (z⁺, z⁻)`, `P' = (z'⁺, z'⁻)`: the pairs of vertices `(z⁺, z'⁺)`, `(z'⁻, z⁻)`. -/
def opE (B : Base M ι) (r : Rect ι B.Pr) : Op M ι :=
  ((r.1.1, r.2.1), {(B.np r.1.2, B.np r.2.2), (B.nm r.2.2, B.nm r.1.2)})

theorem opE_ne (r : Rect ι B.Pr) : (B.np r.1.2, B.np r.2.2) ≠ (B.nm r.2.2, B.nm r.1.2) := fun e =>
  B.np_ne_nm _ _ (congrArg Prod.fst e)

theorem opE_ok (r : Rect ι B.Pr) (h : r.Ok) (hd : r.1.2.1 = r.2.2.1) {k : ℝ} (hk : 2 ≤ k) : (opE B r).Ok k where
  ne := h.1
  side q hq := by
    rcases mem_insert.1 hq with rfl | hq
    · exact ⟨rfl, (by decide : (0 : Fin 3) ≠ 2)⟩
    · rw [mem_singleton.1 hq]; exact ⟨rfl, (by decide : (0 : Fin 3) ≠ 2)⟩
  diff q hq := by
    rcases mem_insert.1 hq with rfl | hq
    · exact fun e => h.2 (B.np_inj.1 e)
    · rw [mem_singleton.1 hq]; exact fun e => h.2 (B.nm_inj.1 e).symm
  diff' q hq q' hq' ne := by
    rcases mem_insert.1 hq with rfl | hq <;> rcases mem_insert.1 hq' with rfl | hq'
    · exact absurd rfl ne
    · rw [mem_singleton.1 hq']; exact ⟨B.np_ne_nm _ _, B.np_ne_nm _ _, B.np_ne_nm _ _⟩
    · rw [mem_singleton.1 hq]; exact ⟨(B.np_ne_nm _ _).symm, (B.np_ne_nm _ _).symm, (B.np_ne_nm _ _).symm⟩
    · exact absurd ((mem_singleton.1 hq).trans (mem_singleton.1 hq').symm) ne
  label := by
    change ∑ q ∈ ({(B.np r.1.2, B.np r.2.2), (B.nm r.2.2, B.nm r.1.2)} : Finset _), _ = _
    rw [sum_pair (opE_ne r)]
    have a := B.zval r.1.2
    have b := B.zval r.2.2
    rw [hd, ← b] at a
    change M.π (B.zp r.1.2) - M.π (B.zp r.2.2) + (M.π (B.zm r.2.2) - M.π (B.zm r.1.2)) = 0
    rw [show M.π (B.zp r.1.2) - M.π (B.zp r.2.2) + (M.π (B.zm r.2.2) - M.π (B.zm r.1.2)) =
      (M.π (B.zp r.1.2) - M.π (B.zm r.1.2)) - (M.π (B.zp r.2.2) - M.π (B.zm r.2.2)) by abel, a, sub_self]
  size := le_trans (by exact_mod_cast card_le_two) hk

theorem opE_ent (r : Rect ι B.Pr) (p : ι × M.Nam) : (opE B r).ent p = B.lift r.ent p := by
  change ((if p.1 = r.1.1 then 1 else 0) - if p.1 = r.2.1 then 1 else 0 : ℤ) *
    ∑ q ∈ ({(B.np r.1.2, B.np r.2.2), (B.nm r.2.2, B.nm r.1.2)} : Finset _), _ = _
  rw [sum_pair (opE_ne r)]
  unfold Base.lift Rect.ent
  have e : ∀ P, ((if p.1 = r.1.1 then 1 else 0) - if p.1 = r.2.1 then 1 else 0 : ℤ) *
      ((if P = r.1.2 then 1 else 0) - if P = r.2.2 then 1 else 0) *
        ((if p.2 = B.np P then 1 else 0) - if p.2 = B.nm P then 1 else 0) =
      ((if p.1 = r.1.1 then 1 else 0) - if p.1 = r.2.1 then 1 else 0) *
        ((if P = r.1.2 then ((if p.2 = B.np P then 1 else 0) - if p.2 = B.nm P then 1 else 0) else 0) -
          if P = r.2.2 then ((if p.2 = B.np P then 1 else 0) - if p.2 = B.nm P then 1 else 0) else 0) := by
    intro P
    split_ifs <;> ring
  rw [sum_congr rfl fun P _ => e P, ← mul_sum, sum_sub_distrib, sum_ite_eq' univ r.1.2, sum_ite_eq' univ r.2.2,
    if_pos (mem_univ _), if_pos (mem_univ _)]
  ring

theorem opE_pos (r : Rect ι B.Pr) (i : ι) (v : M.Nam) : (opE B r).Pos (i, v) ↔
    (∃ P, v = B.np P ∧ r.Pos (i, P)) ∨ ∃ P, v = B.nm P ∧ r.Neg (i, P) := by
  obtain ⟨⟨a, P⟩, b, Q⟩ := r
  simp only [Op.Pos, opE, Rect.Pos, Rect.Neg, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨q, rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨P, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨Q, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨Q, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨P, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨_, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨_, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem opE_neg (r : Rect ι B.Pr) (i : ι) (v : M.Nam) : (opE B r).Neg (i, v) ↔
    (∃ P, v = B.np P ∧ r.Neg (i, P)) ∨ ∃ P, v = B.nm P ∧ r.Pos (i, P) := by
  obtain ⟨⟨a, P⟩, b, Q⟩ := r
  simp only [Op.Neg, opE, Rect.Pos, Rect.Neg, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨q, rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨Q, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨P, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨P, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨Q, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨_, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨_, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩

end OpF

end Groups.Labels
