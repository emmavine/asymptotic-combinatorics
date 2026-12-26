module

public import Resolutions.Core.Main

/-!
# The list of moves

One block is chosen for each arc of the family of `CarryLists`, one after the other.
-/

@[expose] public section

namespace Resolutions.Mov

open Finset Inst
open Groups.Inst (Fam greedy_choice overloaded)
open scoped Classical

variable {W ι A : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- `i` is an end of the arc `a`. -/
def At (s t : A → ι) (a : A) (i : ι) : Prop := s a = i ∨ t a = i

/-- The place may not be used. -/
def No (sg : ι × W → ℤ) (Φ : Finset (ι × W)) (p : ι × W) : Prop := sg p ≠ 0 ∨ p ∈ Φ

def good (E Ψ : Finset (Finset W)) (sg : ι × W → ℤ) (Φ : Finset (ι × W)) (s t : A → ι) (a : A) (e : Finset W) : Prop :=
  e ∈ E ∧ e ∉ Ψ ∧ ∀ x ∈ e, ∀ i, At s t a i → ¬No sg Φ (i, x)

def conf (s t : A → ι) (a : A) (e : Finset W) (a' : A) (e' : Finset W) : Prop :=
  e = e' ∨ ∃ i x, At s t a i ∧ At s t a' i ∧ x ∈ e ∧ x ∈ e'

def inc (_ : A) (e : Finset W) (x : W) : Prop := x ∈ e

variable {E Ψ : Finset (Finset W)} {sg : ι × W → ℤ} {Φ : Finset (ι × W)} {s t : A → ι}

/-- **The choice of the blocks.** -/
theorem exists_blocks (G : Geo E) {R b p ov cap : ℕ} (hR : ∀ i, (univ.filter fun a => At s t a i).card ≤ R)
    (hb : ∀ i, (univ.filter fun x => No sg Φ (i, x)).card ≤ b) (hΨ : Ψ.card ≤ p) (hc : 0 < cap) (hA : Fintype.card A * 3 ≤ ov * cap)
    (tot : p + Fintype.card A + (2 * b + 2 * R * 3 + ov) * Fintype.card W < E.card) :
    ∃ c : A → Finset W, Fam (good E Ψ sg Φ s t) (conf s t) inc cap univ c := by
  refine greedy_choice univ _ _ (fun a e a' e' h => ?_) _ cap fun a _ τ _ haτ c F => ?_
  · rcases h with h | ⟨i, x, h1, h2, h3, h4⟩
    · exact .inl h.symm
    · exact .inr ⟨i, x, h2, h1, h4, h3⟩
  let load : W → ℕ := fun x => (τ.filter fun a' => inc a' (c a') x).card
  let near : Finset A := (univ.filter fun a' => At s t a' (s a)) ∪ univ.filter fun a' => At s t a' (t a)
  let X : Finset W := ((univ.filter fun x => No sg Φ (s a, x)) ∪ univ.filter fun x => No sg Φ (t a, x)) ∪
    ((near.filter fun a' => a' ∈ τ).biUnion c) ∪ univ.filter fun x => cap ≤ load x
  have three : ∀ a' ∈ τ, (c a').card = 3 := fun a' h => G.three _ (F.good a' h).1
  have hX : X.card ≤ 2 * b + 2 * R * 3 + ov := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · exact (card_union_le _ _).trans ((Nat.add_le_add (hb _) (hb _)).trans (by omega))
    · refine (card_biUnion_le_card_mul _ _ 3 fun a' h => (three a' (mem_filter.1 h).2).le).trans (Nat.mul_le_mul_right _ ?_)
      exact (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans ((Nat.add_le_add (hR _) (hR _)).trans (by omega)))
    · refine overloaded load (tot := τ.card * 3) ?_ hc (le_trans (Nat.mul_le_mul_right _ (card_le_univ τ)) hA)
      have : ∑ x, load x = ∑ a' ∈ τ, (univ.filter fun x => inc a' (c a') x).card := by
        simp only [load, card_filter]; exact sum_comm
      rw [this, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun a' h => ?_
      rw [show (univ.filter fun x => inc a' (c a') x) = c a' from by
        ext x; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩]
      exact (three a' h).le
  let Bd : Finset (Finset W) := Ψ ∪ τ.image c ∪ X.biUnion fun x => E.filter fun e => x ∈ e
  have hB : Bd.card < E.card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add hΨ (card_image_le.trans (card_le_univ τ)))) ?_)) tot
    refine (card_biUnion_le_card_mul _ _ (Fintype.card W) fun x _ => ?_).trans (Nat.mul_le_mul_right _ hX)
    have := two_deg G x
    change deg E x ≤ _
    omega
  obtain ⟨e, he, hn⟩ := exists_mem_notMem_of_card_lt_card hB
  have n1 : e ∉ Ψ := fun q => hn (mem_union_left _ (mem_union_left _ q))
  have n2 : ∀ a' ∈ τ, e ≠ c a' := fun a' h q => hn (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨a', h, q.symm⟩)))
  have n3 : ∀ x ∈ e, x ∉ X := fun x hx q => hn (mem_union_right _ (mem_biUnion.2 ⟨x, q, mem_filter.2 ⟨he, hx⟩⟩))
  refine ⟨e, ⟨he, n1, fun x hx i hi q => ?_⟩, fun a' ha' q => ?_, fun x hx => ?_⟩
  · refine n3 x hx (mem_union_left _ (mem_union_left _ ?_))
    rcases hi with hi | hi
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by rw [hi]; exact q⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by rw [hi]; exact q⟩)
  · rcases q with q | ⟨i, x, h1, h2, h3, h4⟩
    · exact n2 a' ha' q
    · refine n3 x h3 (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨a', mem_filter.2 ⟨?_, ha'⟩, h4⟩)))
      rcases h1 with h1 | h1
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by rw [h1]; exact h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by rw [h1]; exact h2⟩)
  · by_contra q
    exact n3 x hx (mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_lt.1 q⟩))

/-! ## The moves -/

/-- The move of the arc `a`. -/
def mk (s t : A → ι) (c : A → Finset W) (a : A) : Move W ι := ((s a, t a), c a)

noncomputable def mvs (s t : A → ι) (c : A → Finset W) : Finset (Move W ι) := univ.image (mk s t c)

theorem mem_mvs {c : A → Finset W} {x : Move W ι} : x ∈ mvs s t c ↔ ∃ a, mk s t c a = x := by simp [mvs]

/-- The arc `a` uses the place `p`. -/
theorem used {c : A → Finset W} {a : A} {p : ι × W} :
    (mk s t c a).Pos p ∨ (mk s t c a).Neg p ↔ At s t a p.1 ∧ p.2 ∈ c a := by
  unfold Move.Pos Move.Neg At mk
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨.inl h1.symm, h2⟩
    · exact ⟨.inr h1.symm, h2⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact .inl ⟨h1.symm, h2⟩
    · exact .inr ⟨h1.symm, h2⟩

variable {c : A → Finset W} {cap : ℕ} (F : Fam (good E Ψ sg Φ s t) (conf s t) inc cap univ c)
include F

theorem c_inj {a a' : A} (h : c a = c a') : a = a' := by
  by_contra ne
  exact F.conf a (mem_univ _) a' (mem_univ _) ne (.inl h)

theorem mk_inj : Function.Injective (mk s t c) := fun _ _ h => c_inj F (congrArg Prod.snd h)

theorem use_one {a a' : A} {p : ι × W} (h : At s t a p.1 ∧ p.2 ∈ c a) (h' : At s t a' p.1 ∧ p.2 ∈ c a') : a = a' := by
  by_contra ne
  exact F.conf a (mem_univ _) a' (mem_univ _) ne (.inr ⟨p.1, p.2, h.1, h'.1, h.2, h'.2⟩)

theorem moveList (G : Geo E) (st : ∀ a, s a ≠ t a) {R : ℕ} (hR : ∀ i, (univ.filter fun a => At s t a i).card ≤ R) {m : ℝ}
    (m1 : ((R * 3 : ℕ) : ℝ) ≤ m) (m2 : ((cap * 2 : ℕ) : ℝ) ≤ m) : MoveList E Ψ sg Φ m (mvs s t c) where
  ne x hx := by obtain ⟨a, rfl⟩ := mem_mvs.1 hx; exact st a
  block x hx := by
    obtain ⟨a, rfl⟩ := mem_mvs.1 hx
    exact ⟨(F.good a (mem_univ _)).1, (F.good a (mem_univ _)).2.1⟩
  inj x hx y hy h := by
    obtain ⟨a, rfl⟩ := mem_mvs.1 hx
    obtain ⟨a', rfl⟩ := mem_mvs.1 hy
    rw [c_inj F h]
  out x hx p hp := by
    obtain ⟨a, rfl⟩ := mem_mvs.1 hx
    obtain ⟨h1, h2⟩ := used.1 hp
    have := (F.good a (mem_univ _)).2.2 p.2 h2 p.1 h1
    unfold No at this
    push Not at this
    exact this
  one x hx y hy p h h' := by
    obtain ⟨a, rfl⟩ := mem_mvs.1 hx
    obtain ⟨a', rfl⟩ := mem_mvs.1 hy
    rw [use_one F (used.1 h) (used.1 h')]
  row i := by
    refine le_trans (Nat.cast_le.2 ?_) m1
    have sub : (univ.filter fun v => ∃ x ∈ mvs s t c, x.Pos (i, v) ∨ x.Neg (i, v)) ⊆ (univ.filter fun a => At s t a i).biUnion c := by
      intro v hv
      obtain ⟨x, hx, h⟩ := (mem_filter.1 hv).2
      obtain ⟨a, rfl⟩ := mem_mvs.1 hx
      obtain ⟨h1, h2⟩ := used.1 h
      exact mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 3 fun a _ => ?_).trans (Nat.mul_le_mul_right _ (hR i)))
    exact (G.three _ (F.good a (mem_univ _)).1).le
  col v := by
    refine le_trans (Nat.cast_le.2 ?_) m2
    have sub : (univ.filter fun i => ∃ x ∈ mvs s t c, x.Pos (i, v) ∨ x.Neg (i, v)) ⊆
        (univ.filter fun a => inc a (c a) v).biUnion fun a => {s a, t a} := by
      intro i hi
      obtain ⟨x, hx, h⟩ := (mem_filter.1 hi).2
      obtain ⟨a, rfl⟩ := mem_mvs.1 hx
      obtain ⟨h1, h2⟩ := used.1 h
      refine mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, h2⟩, ?_⟩
      rcases h1 with h1 | h1
      · exact mem_insert.2 (.inl h1.symm)
      · exact mem_insert.2 (.inr (mem_singleton.2 h1.symm))
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 fun a _ => card_le_two).trans (Nat.mul_le_mul_right _ (F.load v)))

/-! ## Its use -/

omit [AddCommGroup W] [Fintype W] [Fintype ι] [Fintype A] [DecidableEq A] F in
theorem ent_mk (a : A) (i : ι) (v : W) :
    (mk s t c a).ent (i, v) = ((if i = s a then 1 else 0) - if i = t a then 1 else 0) * if v ∈ c a then 1 else 0 := rfl

theorem sum_mk (Q : Finset A) (p : ι × W) : ∑ x ∈ Q.image (mk s t c), x.ent p = ∑ a ∈ Q, (mk s t c a).ent p :=
  sum_image fun _ _ _ _ h => mk_inj F h

omit [AddCommGroup W] [Fintype W] [Fintype ι] [Fintype A] [DecidableEq A] F in
theorem ent_zero {a : A} {p : ι × W} (h : ¬(At s t a p.1 ∧ p.2 ∈ c a)) : (mk s t c a).ent p = 0 := by
  obtain ⟨i, v⟩ := p
  rw [ent_mk]
  by_cases hv : v ∈ c a
  · have h1 : ¬At s t a i := fun q => h ⟨q, hv⟩
    unfold At at h1
    push Not at h1
    rw [if_neg h1.1.symm, if_neg h1.2.symm]; ring
  · rw [if_neg hv, mul_zero]

/-- A place is used by one arc only. -/
theorem sum_one {Q : Finset A} {a : A} (ha : a ∈ Q) {p : ι × W} (h : At s t a p.1 ∧ p.2 ∈ c a) :
    ∑ a ∈ Q, (mk s t c a).ent p = (mk s t c a).ent p :=
  sum_eq_single_of_mem a ha fun a' _ ne => ent_zero fun h' => ne (use_one F h' h)

theorem use (K : ℕ) (V : Finset W) (S : ZeroSumSystem K V E) {D : ι × W → ℤ} (hD : Defect sg D) {δ : ι → ℤ}
    (hδ : ∀ i, ∑ v, D (i, v) = 3 * δ i) {Q : Finset A}
    (hQ : ∀ i, ∑ a ∈ Q, ((if i = s a then 1 else 0) - if i = t a then 1 else 0) = δ i) :
    Defect₀ (fun p => sg p - ∑ x ∈ mvs s t c, x.ent p) fun p => D p - ∑ x ∈ Q.image (mk s t c), x.ent p := by
  have hE : ∀ a, c a ∈ E := fun a => (F.good a (mem_univ _)).1
  refine ⟨fun p => ?_, fun v => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [mvs, sum_mk F]
    by_cases h : ∃ a, At s t a p.1 ∧ p.2 ∈ c a
    · obtain ⟨a, ha⟩ := h
      have h0 := (F.good a (mem_univ _)).2.2 p.2 ha.2 p.1 ha.1
      unfold No at h0
      push Not at h0
      have h0 : sg p = 0 := h0.1
      have hD0 : D p = 0 := by rcases hD.carried p with q | q <;> [exact q; rw [q, h0]]
      rw [sum_one F (mem_univ a) ha, h0, hD0]
      by_cases hq : a ∈ Q
      · right; rw [sum_one F hq ha]
      · left
        rw [sum_eq_zero fun a' ha' => ent_zero fun h' => hq (use_one F h' ha ▸ ha'), sub_zero]
    · push Not at h
      have z : ∀ Q : Finset A, ∑ a ∈ Q, (mk s t c a).ent p = 0 := fun Q =>
        sum_eq_zero fun a _ => ent_zero fun h' => h a h'.1 h'.2
      rw [z, z, sub_zero, sub_zero]; exact hD.carried p
  · simp only [sum_mk F]
    rw [sum_sub_distrib, hD.col, sum_comm, sum_eq_zero, sub_zero]
    intro a _
    simp only [ent_mk]
    rw [← sum_mul, sum_sub_distrib]; simp
  · simp only [sum_mk F]
    rw [sum_sub_distrib, hδ, sum_comm, ← hQ i, mul_sum, sub_eq_zero]
    refine sum_congr rfl fun a _ => ?_
    simp only [ent_mk]
    rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, (S.triple _ (hE a)).2.1]
    push_cast; ring
  · simp only [sum_mk F, sub_smul, sum_smul]
    rw [sum_sub_distrib, hD.label, sum_comm, sum_eq_zero, sub_zero]
    intro a _
    simp only [ent_mk, mul_smul]
    rw [← smul_sum]
    have : ∑ v, ((if v ∈ c a then 1 else 0 : ℤ)) • v = 0 := by
      rw [← (S.triple _ (hE a)).2.2, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ c a)]
      rw [sum_eq_zero (s := univ.filter fun v => v ∉ c a) fun v hv => by rw [if_neg (mem_filter.1 hv).2, zero_smul], add_zero,
        filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun v hv => by rw [if_pos hv, one_smul]
    rw [this, smul_zero]

end Resolutions.Mov
