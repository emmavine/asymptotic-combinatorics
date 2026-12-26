module

public import Resolutions.Exchange.Count

/-!
# The good choices, and the probability of a point or a block
-/

@[expose] public section

namespace Resolutions.Exch

open Finset
open Groups.PathsProof (Cyc Om)
open scoped Classical

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)} {k : ℕ} {g : Fin k × Fin 6 → W} (Z : Cyc (ze g) univ)

/-! ## The six triples -/

theorem BL1 (ω : Om W k) (l : Fin k) : BL g Z ω (l, 1) = {g (l, 5), PP g Z ω (l, Nn 1), PP g Z ω (l, Nn 2)} := by
  rw [show ({g (l, 5), PP g Z ω (l, Nn 1), PP g Z ω (l, Nn 2)} : Finset W) = {PP g Z ω (l, Nn 1), g (l, 5), PP g Z ω (l, Nn 2)} from
    insert_comm _ _ _]
  simp [BL, SL, image_insert]; rfl

theorem BL2 (ω : Om W k) (l : Fin k) : BL g Z ω (l, 2) = {lam g Z ω l, PP g Z ω (l, Nn 3), PP g Z ω (l, Nn 4)} := by
  rw [insert_comm]
  simp [BL, SL, image_insert]; rfl

theorem BL3 (ω : Om W k) (l : Fin k) : BL g Z ω (l, 3) = {g (l, 4), PP g Z ω (l, Nn 5), PP g Z ω (l, Nn 0)} := by
  rw [insert_comm, pair_comm (g (l, 4))]
  simp [BL, SL, image_insert]; rfl

theorem BR1 (ω : Om W k) (l : Fin k) : BR g Z ω (l, 1) = {g (l, 1), PP g Z ω (l, Nn 0), PP g Z ω (l, Nn 1)} := by
  rw [insert_comm]
  simp [BR, SR, nx, image_insert]; rfl

theorem BR2 (ω : Om W k) (l : Fin k) : BR g Z ω (l, 2) = {g (l, 2), PP g Z ω (l, Nn 2), PP g Z ω (l, Nn 3)} := by
  rw [insert_comm]
  simp [BR, SR, nx, image_insert]; rfl

theorem BR3 (ω : Om W k) (l : Fin k) :
    BR g Z ω (l, 3) = {lam g Z ω (Z.nxt l), PP g Z ω (l, Nn 5), PP g Z ω (l, Nn 4)} := by
  rw [insert_comm, pair_comm (lam g Z ω (Z.nxt l)), insert_comm, pair_comm (PP g Z ω (l, Nn 5))]
  simp [BR, SR, nx, image_insert]; rfl

/-! ## The good choices -/

structure Good (V : Finset W) (E : Finset (Finset W)) (ω : Om W k) : Prop where
  inj : Function.Injective (PP g Z ω)
  inE : OO g Z ω ∪ II g Z ω ⊆ E

variable (H : Hyps K V E g)
include H

/-- The sums of the six triples. -/
theorem sums (ω : Om W k) (l : Fin k) :
    (g (l, 5) + PP g Z ω (l, Nn 1) + PP g Z ω (l, Nn 2) = 0 ∧ lam g Z ω l + PP g Z ω (l, Nn 3) + PP g Z ω (l, Nn 4) = 0 ∧
      g (l, 4) + PP g Z ω (l, Nn 5) + PP g Z ω (l, Nn 0) = 0) ∧
    g (l, 1) + PP g Z ω (l, Nn 0) + PP g Z ω (l, Nn 1) = 0 ∧ g (l, 2) + PP g Z ω (l, Nn 2) + PP g Z ω (l, Nn 3) = 0 ∧
      lam g Z ω (Z.nxt l) + PP g Z ω (l, Nn 5) + PP g Z ω (l, Nn 4) = 0 := by
  have p0 : PP g Z ω (l, Nn 0) = ω (.inr l) + 0 := rfl
  have p1 : PP g Z ω (l, Nn 1) = -ω (.inr l) + -g (l, 1) := rfl
  have p2 : PP g Z ω (l, Nn 2) = ω (.inr l) + (g (l, 1) - g (l, 5)) := rfl
  have p3 : PP g Z ω (l, Nn 3) = -ω (.inr l) + (-g (l, 1) + g (l, 5) - g (l, 2)) := rfl
  have p4 : PP g Z ω (l, Nn 4) = ω (.inr l) + (g (l, 1) - g (l, 5) + g (l, 2) - lam g Z ω l) := rfl
  have p5 : PP g Z ω (l, Nn 5) = -ω (.inr l) + -g (l, 4) := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [p1, p2]; abel
  · rw [p3, p4]; abel
  · rw [p5, p0]; abel
  · rw [p0, p1]; abel
  · rw [p2, p3]; abel
  · rw [lam_nxt, p5, p4]
    unfold ze
    have e : lam g Z ω l + (g (l, 0) - g (l, 3)) + (-ω (.inr l) + -g (l, 4)) +
        (ω (.inr l) + (g (l, 1) - g (l, 5) + g (l, 2) - lam g Z ω l)) =
        (g (l, 0) + g (l, 1) + g (l, 2)) - (g (l, 3) + g (l, 4) + g (l, 5)) := by abel
    rw [e, H.e0, H.f0, sub_self]

/-- A triple is not a block although its points are different points of `V`. -/
theorem bad_tri (l : Fin k) (j : Fin 3) (b : Bool) :
    (univ.filter fun ω : Om W k => Function.Injective (PP g Z ω) ∧ (∀ q, PP g Z ω q ∈ V) ∧
      (if b then BL g Z ω (l, j.succ) else BR g Z ω (l, j.succ)) ∉ E).card * Fintype.card W ≤ (K + 1) * Fintype.card (Om W k) := by
  have ne : ∀ {ω : Om W k}, Function.Injective (PP g Z ω) → ∀ {q q'}, q ≠ q' → PP g Z ω q ≠ PP g Z ω q' := fun i _ _ h e => h (i e)
  have ln : ∀ m : Fin k, ∀ ω z, lam g Z (Function.update ω (.inr l) z) m = lam g Z ω m := fun m ω z => lam_inr Z ω l m z
  cases b <;> fin_cases j
  · refine bad_unc Z H l 0 (fun _ => g (l, 1)) (fun _ _ => rfl) fun ω h => ⟨H.inV _, ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : BR g Z ω (l, 1) ∉ E := h3
    rw [BR1] at h3
    exact mem_unc H.sys (ne h1 (show (l, Gv 1) ≠ (l, Nn 0) by simp)) (sums Z H ω l).2.1 h3
  · refine bad_unc Z H l 2 (fun _ => g (l, 2)) (fun _ _ => rfl) fun ω h => ⟨H.inV _, ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : BR g Z ω (l, 2) ∉ E := h3
    rw [BR2] at h3
    exact mem_unc H.sys (ne h1 (show (l, Gv 2) ≠ (l, Nn 2) by simp)) (sums Z H ω l).2.2.1 h3
  · refine bad_unc Z H l 5 (fun ω => lam g Z ω (Z.nxt l)) (ln _) fun ω h => ⟨h.2.1 (Z.nxt l, Lm), ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : BR g Z ω (l, 3) ∉ E := h3
    rw [BR3] at h3
    exact mem_unc H.sys (ne h1 (show (Z.nxt l, Lm) ≠ (l, Nn 5) by simp)) (sums Z H ω l).2.2.2 h3
  · refine bad_unc Z H l 1 (fun _ => g (l, 5)) (fun _ _ => rfl) fun ω h => ⟨H.inV _, ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : BL g Z ω (l, 1) ∉ E := h3
    rw [BL1] at h3
    exact mem_unc H.sys (ne h1 (show (l, Gv 5) ≠ (l, Nn 1) by simp)) (sums Z H ω l).1.1 h3
  · refine bad_unc Z H l 3 (fun ω => lam g Z ω l) (ln _) fun ω h => ⟨h.2.1 (l, Lm), ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : BL g Z ω (l, 2) ∉ E := h3
    rw [BL2] at h3
    exact mem_unc H.sys (ne h1 (show (l, Lm) ≠ (l, Nn 3) by simp)) (sums Z H ω l).1.2.1 h3
  · refine bad_unc Z H l 5 (fun _ => g (l, 4)) (fun _ _ => rfl) fun ω h => ⟨H.inV _, ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : BL g Z ω (l, 3) ∉ E := h3
    rw [BL3] at h3
    exact mem_unc H.sys (ne h1 (show (l, Gv 4) ≠ (l, Nn 5) by simp)) (sums Z H ω l).1.2.2 h3

/-- **Most choices are good.** -/
theorem bad_le : (univ.filter fun ω : Om W k => ¬Good Z V E ω).card * Fintype.card W ≤
    (188 * k ^ 2 * (K + 1)) * Fintype.card (Om W k) := by
  let I := ((Fin k × J) × (Fin k × J)) ⊕ (Fin k × J) ⊕ (Fin k × Fin 3 × Bool)
  let F : I → Om W k → Prop := Sum.elim (fun p ω => PP g Z ω p.1 = PP g Z ω p.2 ∧ p.1 ≠ p.2)
    (Sum.elim (fun q ω => PP g Z ω q ∉ V) fun p ω => Function.Injective (PP g Z ω) ∧ (∀ q, PP g Z ω q ∈ V) ∧
      (if p.2.2 then BL g Z ω (p.1, p.2.1.succ) else BR g Z ω (p.1, p.2.1.succ)) ∉ E)
  have h := union_bound (fun ω : Om W k => ¬Good Z V E ω) F (Fintype.card W) (K + 1) (Fintype.card (Om W k)) (fun ω hω => ?_) fun i => ?_
  · refine h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
    have c : Fintype.card I = 169 * k ^ 2 + 19 * k := by
      simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]; ring
    rw [c]
    have : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
    omega
  · by_contra no
    push Not at no
    apply hω
    have i1 : Function.Injective (PP g Z ω) := fun q q' e => by
      by_contra ne
      exact no (.inl (q, q')) ⟨e, ne⟩
    have i2 : ∀ q, PP g Z ω q ∈ V := fun q => by
      by_contra ne
      exact no (.inr (.inl q)) ne
    refine ⟨i1, fun t ht => ?_⟩
    by_contra ne
    rcases mem_union.1 ht with ht | ht <;> obtain ⟨⟨l, j⟩, -, rfl⟩ := mem_image.1 ht
    · exact no (.inr (.inr (l, j, false))) ⟨i1, i2, ne⟩
    · exact no (.inr (.inr (l, j, true))) ⟨i1, i2, ne⟩
  · rcases i with p | q | p
    · convert bad_eq Z H p.1 p.2
      exact Iff.rfl
    · convert bad_out Z H q
      exact Iff.rfl
    · convert bad_tri Z H p.1 p.2.1 p.2.2
      exact Iff.rfl

omit H

/-! ## The events of the output -/

/-- The blocks of the exchange. -/
theorem mem_out {ω : Om W k} {t : Finset W} (h : t ∈ OO g Z ω ∪ II g Z ω) : ∃ l, ∃ j : Fin 3, t = BR g Z ω (l, j.succ) ∨ t = BL g Z ω (l, j.succ) := by
  rcases mem_union.1 h with h | h <;> obtain ⟨⟨l, j⟩, -, rfl⟩ := mem_image.1 h
  · exact ⟨l, j, .inl rfl⟩
  · exact ⟨l, j, .inr rfl⟩

/-- A given point which is not imposed. -/
theorem point_le (v : W) (hv : ∀ q, v ≠ g q) :
    (univ.filter fun ω : Om W k => deg (OO g Z ω ∪ II g Z ω) v ≠ 0).card * Fintype.card W ≤ (7 * k * 1) * Fintype.card (Om W k) := by
  let F : Fin k × (Unit ⊕ Fin 6) → Om W k → Prop := fun p ω => PP g Z ω (p.1, .inr p.2) = v
  have h := union_bound (fun ω : Om W k => deg (OO g Z ω ∪ II g Z ω) v ≠ 0) F (Fintype.card W) 1 (Fintype.card (Om W k))
    (fun ω hω => ?_) fun p => ?_
  · refine h.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; ring
  · obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero hω)
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have key : ∃ q, v = PP g Z ω q := by
      obtain ⟨l, j, rfl | rfl⟩ := mem_out Z h1 <;> obtain ⟨i, -, e⟩ := mem_image.1 h2 <;> exact ⟨_, e.symm⟩
    obtain ⟨⟨l, i | i⟩, e⟩ := key
    · exact absurd e (hv _)
    · exact ⟨(l, i), e.symm⟩
  · obtain ⟨l, ⟨⟨⟩⟩ | t⟩ := p
    · have := ev_lam Z l {v} (ev := F (l, .inl ())) fun ω hω => mem_singleton.2 hω
      rw [card_singleton] at this; exact this
    · exact ev_inn Z l t (fun _ => {v}) 1 (fun _ => (card_singleton _).le) (fun _ _ => rfl) fun ω hω => mem_singleton.2 hω

theorem block_card (ω : Om W k) (p : Fin k × Fin 4) : (BL g Z ω p).card ≤ 3 ∧ (BR g Z ω p).card ≤ 3 := by
  have a : ∀ j, (SL j).card ≤ 3 := by decide
  have b : ∀ j, (SR j).card ≤ 3 := by decide
  exact ⟨card_image_le.trans (a _), card_image_le.trans (b _)⟩

theorem block_le (t : Finset W) :
    (univ.filter fun ω : Om W k => t ∈ OO g Z ω ∪ II g Z ω).card * Fintype.card W ≤ (6 * k * 3) * Fintype.card (Om W k) := by
  let F : Fin k × Fin 6 → Om W k → Prop := fun p ω => PP g Z ω (p.1, Nn p.2) ∈ if t.card ≤ 3 then t else ∅
  have h := union_bound (fun ω : Om W k => t ∈ OO g Z ω ∪ II g Z ω) F (Fintype.card W) 3 (Fintype.card (Om W k))
    (fun ω hω => ?_) fun p => ?_
  · refine h.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  · obtain ⟨l, j, h | h⟩ := mem_out Z hω
    · have c : t.card ≤ 3 := by rw [h]; exact (block_card Z ω _).2
      have a : ∀ j : Fin 3, ∃ t, Nn t ∈ SR j.succ := by decide
      obtain ⟨t', ht'⟩ := a j
      refine ⟨(l, t'), ?_⟩
      show _ ∈ if t.card ≤ 3 then t else ∅
      rw [if_pos c, h]; exact in_BR Z (by simp) ht'
    · have c : t.card ≤ 3 := by rw [h]; exact (block_card Z ω _).1
      have a : ∀ j : Fin 3, ∃ t, Nn t ∈ SL j.succ := by decide
      obtain ⟨t', ht'⟩ := a j
      refine ⟨(l, t'), ?_⟩
      show _ ∈ if t.card ≤ 3 then t else ∅
      rw [if_pos c, h]; exact in_BL Z ht'
  · refine ev_inn Z p.1 p.2 (fun _ => if t.card ≤ 3 then t else ∅) 3 (fun _ => ?_) (fun _ _ => rfl) fun ω hω => hω
    split_ifs with c
    · exact c
    · rw [card_empty]; exact Nat.zero_le _

/-- Two independent choices. -/
theorem two_le {T : Type} [Fintype T] [DecidableEq T] (i j : T) (ne : i ≠ j) (A B : Finset W) :
    (univ.filter fun ω : T → W => ω i ∈ A ∧ ω j ∈ B).card * Fintype.card W ^ 2 ≤ (A.card * B.card) * Fintype.card (T → W) := by
  have h := union_bound (fun ω : T → W => ω i ∈ A ∧ ω j ∈ B) (fun (p : A × B) ω => ω i = p.1.1 ∧ ω j = p.2.1) (Fintype.card W ^ 2) 1
    (Fintype.card (T → W)) (fun ω hω => ⟨(⟨_, hω.1⟩, ⟨_, hω.2⟩), rfl, rfl⟩) fun p => by
      rw [one_mul]
      refine le_of_eq (Eq.trans ?_ (Groups.PathsProof.count_two i j ne p.1.1 p.2.1))
      congr!
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, mul_one]

/-- A given block without imposed points. -/
theorem block_two (t : Finset W) (ht : ∀ v ∈ t, ∀ q, v ≠ g q) :
    (univ.filter fun ω : Om W k => t ∈ OO g Z ω ∪ II g Z ω).card * Fintype.card W ^ 2 ≤ (2 * k * 9) * Fintype.card (Om W k) := by
  let t' : Finset W := if t.card ≤ 3 then t else ∅
  have ct : t'.card ≤ 3 := by
    simp only [t']
    split_ifs with c
    · exact c
    · rw [card_empty]; exact Nat.zero_le _
  let F : Fin k × Bool → Om W k → Prop := fun p ω =>
    lam g Z ω (if p.2 then p.1 else Z.nxt p.1) ∈ t' ∧ PP g Z ω (p.1, Nn (if p.2 then 3 else 5)) ∈ t'
  have h := union_bound (fun ω : Om W k => t ∈ OO g Z ω ∪ II g Z ω) F (Fintype.card W ^ 2) 9 (Fintype.card (Om W k))
    (fun ω hω => ?_) fun p => ?_
  · refine h.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  · obtain ⟨l, j, h | h⟩ := mem_out Z hω
    · have c : t' = t := if_pos (by rw [h]; exact (block_card Z ω _).2)
      have no : ∀ i, Gv i ∉ SR j.succ := fun i hi => ht (g (l, i)) (by rw [h]; exact in_BR Z (i := Gv i) (by simp) hi) _ rfl
      have j2 : j = 2 := by revert no; clear h; revert j; decide
      subst j2
      refine ⟨(l, false), ?_⟩
      show lam g Z ω (Z.nxt l) ∈ t' ∧ PP g Z ω (l, Nn 5) ∈ t'
      rw [c, h, show BR g Z ω (l, Fin.succ 2) = BR g Z ω (l, 3) from rfl, BR3]
      simp
    · have c : t' = t := if_pos (by rw [h]; exact (block_card Z ω _).1)
      have no : ∀ i, Gv i ∉ SL j.succ := fun i hi => ht (g (l, i)) (by rw [h]; exact in_BL Z (i := Gv i) hi) _ rfl
      have j1 : j = 1 := by revert no; clear h; revert j; decide
      subst j1
      refine ⟨(l, true), ?_⟩
      show lam g Z ω l ∈ t' ∧ PP g Z ω (l, Nn 3) ∈ t'
      rw [c, h, show BL g Z ω (l, Fin.succ 1) = BL g Z ω (l, 2) from rfl, BL2]
      simp
  · -- `λ` and `z` are independent
    have fin : ∀ (m l : Fin k) (R : W) (ev : Om W k → Prop) [DecidablePred ev],
        (∀ ω, ev ω → lam g Z ω m ∈ t' ∧ -ω (.inr l) + R ∈ t') →
        (univ.filter ev).card * Fintype.card W ^ 2 ≤ 9 * Fintype.card (Om W k) := by
      intro m l R ev _ h
      have two := two_le (W := W) (.inl (Z.rep m) : Fin k ⊕ Fin k) (.inr l) (by simp) (t'.image fun a => a - Z.off m) (t'.image fun a => R - a)
      refine mono_ev (B := 9) (fun ω hω => ?_) (two.trans (Nat.mul_le_mul_right _ ?_))
      · obtain ⟨h1, h2⟩ := h ω hω
        refine ⟨mem_image.2 ⟨_, h1, ?_⟩, mem_image.2 ⟨_, h2, ?_⟩⟩
        · unfold lam; abel
        · abel
      · exact Nat.mul_le_mul (card_image_le.trans ct) (card_image_le.trans ct)
    obtain ⟨l, _ | _⟩ := p
    · exact fin (Z.nxt l) l (-g (l, 4)) _ fun ω hω => hω
    · exact fin l l (-g (l, 1) + g (l, 5) - g (l, 2)) _ fun ω hω => hω

end Resolutions.Exch
