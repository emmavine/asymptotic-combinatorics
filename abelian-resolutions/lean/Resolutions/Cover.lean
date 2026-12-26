module

public import Resolutions.Statement

/-!
# Exact covers, counted in the kernel

`ec` counts the families of blocks which cover each point exactly once: choose the block of the first point, delete its points and all
blocks which meet it, and continue. `ec_eq` is the correctness; blocks are natural numbers (bit masks) in the applications.
-/

@[expose] public section

namespace Resolutions

open Finset

section Cover

variable {α β : Type} (m : β → α → Bool) (d : β → β → Bool)

/-- The first argument is a bound for the number of steps. -/
def ec : ℕ → List α → List β → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 1
  | n + 1, p :: ps, B => ((B.filter fun b => m b p).map fun b => ec n (ps.filter fun q => !m b q) (B.filter fun b' => d b b')).sum

/-- `C` covers each point of the list exactly once. -/
def Cov (ps : List α) (C : Finset β) : Prop := ∀ p ∈ ps, ∃! b, b ∈ C ∧ m b p = true

variable [DecidableEq β] {m d}

open scoped Classical in
theorem ec_eq (U : List α) :
    ∀ (n : ℕ) (ps : List α) (B : List β), ps.length < n → B.Nodup →
      (∀ b ∈ B, ∀ b' ∈ B, d b b' = true ↔ ∀ q ∈ U, ¬(m b q = true ∧ m b' q = true)) → (∀ q ∈ ps, q ∈ U) → (∀ b ∈ B, ∃ q ∈ ps, m b q = true) →
      (∀ b ∈ B, ∀ q ∈ U, m b q = true → q ∈ ps) → (B.toFinset.powerset.filter (Cov m ps)).card = ec m d n ps B := by
  intro n
  induction n with
  | zero => intro ps B h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro ps B hn nd hd hU h1 h2
    rcases ps with _ | ⟨p, ps⟩
    · have : B = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by obtain ⟨q, hq, -⟩ := h1 b hb; exact absurd hq (by simp)
      subst this
      have hc : Cov m ([] : List α) (∅ : Finset β) := fun q hq => absurd hq (by simp)
      simp [ec, filter_singleton, hc]
    · set B' : β → List β := fun b => B.filter fun b' => d b b' with hB'
      set ps' : β → List α := fun b => ps.filter fun q => !m b q with hps'
      have mB' : ∀ b b', b' ∈ B' b ↔ b' ∈ B ∧ d b b' = true := fun b b' => List.mem_filter
      have mp' : ∀ b q, q ∈ ps' b ↔ q ∈ ps ∧ m b q = false := fun b q => by simp [ps']
      have pU : ∀ q ∈ p :: ps, q ∈ U := hU
      -- a block is not disjoint from itself
      have self : ∀ b ∈ B, d b b ≠ true := fun b hb h => by
        obtain ⟨q, hq, hm⟩ := h1 b hb
        exact (hd b hb b hb).1 h q (hU q hq) ⟨hm, hm⟩
      have notin : ∀ b ∈ B, ∀ C ⊆ (B' b).toFinset, b ∉ C := fun b hb C hC h =>
        self b hb ((mB' b b).1 (List.mem_toFinset.1 (hC h))).2
      -- the recursion for the sets of blocks
      have rec1 : B.toFinset.powerset.filter (Cov m (p :: ps)) = (B.filter fun b => m b p).toFinset.biUnion fun b =>
          ((B' b).toFinset.powerset.filter (Cov m (ps' b))).image (insert b) := by
        ext C
        simp only [mem_filter, mem_powerset, mem_biUnion, List.mem_toFinset, List.mem_filter, mem_image]
        constructor
        · rintro ⟨hC, cov⟩
          obtain ⟨b, ⟨hb, hm⟩, -⟩ := cov p List.mem_cons_self
          have hbB := List.mem_toFinset.1 (hC hb)
          refine ⟨b, ⟨hbB, hm⟩, C.erase b, ⟨fun b' hb' => ?_, fun q hq => ?_⟩, insert_erase hb⟩
          · obtain ⟨ne, hb'⟩ := mem_erase.1 hb'
            refine List.mem_toFinset.2 ((mB' b b').2 ⟨List.mem_toFinset.1 (hC hb'),
              (hd b hbB b' (List.mem_toFinset.1 (hC hb'))).2 fun q hq hh => ne ?_⟩)
            exact (cov q (h2 b hbB q hq hh.1)).unique ⟨hb', hh.2⟩ ⟨hb, hh.1⟩
          · obtain ⟨hq, hf⟩ := (mp' b q).1 hq
            obtain ⟨b', ⟨hb', hm'⟩, un⟩ := cov q (List.mem_cons_of_mem _ hq)
            refine ⟨b', ⟨mem_erase.2 ⟨fun e => ?_, hb'⟩, hm'⟩, fun y hy => un y ⟨mem_of_mem_erase hy.1, hy.2⟩⟩
            rw [e, hf] at hm'; exact absurd hm' (by simp)
        · rintro ⟨b, ⟨hb, hm⟩, C', ⟨hC', cov⟩, rfl⟩
          refine ⟨insert_subset (List.mem_toFinset.2 hb) fun b' hb' =>
            List.mem_toFinset.2 ((mB' b b').1 (List.mem_toFinset.1 (hC' hb'))).1, fun q hq => ?_⟩
          have dis : ∀ b' ∈ C', ¬(m b q = true ∧ m b' q = true) := fun b' hb' =>
            (hd b hb b' ((mB' b b').1 (List.mem_toFinset.1 (hC' hb'))).1).1 ((mB' b b').1 (List.mem_toFinset.1 (hC' hb'))).2 q (hU q hq)
          by_cases hbq : m b q = true
          · refine ⟨b, ⟨mem_insert_self _ _, hbq⟩, ?_⟩
            rintro y ⟨hy, hym⟩
            rcases mem_insert.1 hy with e | hy
            exacts [e, absurd ⟨hbq, hym⟩ (dis y hy)]
          · have hqp : q ∈ ps := by
              rcases List.mem_cons.1 hq with e | h
              exacts [absurd (e ▸ hm) hbq, h]
            obtain ⟨b', ⟨hb', hm'⟩, un⟩ := cov q ((mp' b q).2 ⟨hqp, by simpa using hbq⟩)
            refine ⟨b', ⟨mem_insert_of_mem hb', hm'⟩, ?_⟩
            rintro y ⟨hy, hym⟩
            rcases mem_insert.1 hy with e | hy
            exacts [absurd (e ▸ hym) hbq, un y ⟨hy, hym⟩]
      rw [rec1, card_biUnion]
      · have each : ∀ b ∈ (B.filter fun b => m b p).toFinset,
            (((B' b).toFinset.powerset.filter (Cov m (ps' b))).image (insert b)).card = ec m d n (ps' b) (B' b) := by
          intro b hb
          obtain ⟨hb, -⟩ := List.mem_filter.1 (List.mem_toFinset.1 hb)
          rw [card_image_of_injOn, ih]
          · have := List.length_filter_le (fun q => !m b q) ps
            have hn : ps.length + 1 < n + 1 := hn
            exact lt_of_le_of_lt this (by omega)
          · exact nd.filter _
          · exact fun x hx y hy => hd x ((mB' b x).1 hx).1 y ((mB' b y).1 hy).1
          · exact fun q hq => hU q (List.mem_cons_of_mem _ ((mp' b q).1 hq).1)
          · intro b' hb'
            obtain ⟨hb', hdd⟩ := (mB' b b').1 hb'
            obtain ⟨q, hq, hm'⟩ := h1 b' hb'
            have nb : ¬m b q = true := fun h => (hd b hb b' hb').1 hdd q (hU q hq) ⟨h, hm'⟩
            refine ⟨q, (mp' b q).2 ⟨?_, by simpa using nb⟩, hm'⟩
            rcases List.mem_cons.1 hq with e | h
            · exact absurd (e ▸ (List.mem_filter.1 (List.mem_toFinset.1 ‹b ∈ (B.filter fun b => m b p).toFinset›)).2) nb
            · exact h
          · intro b' hb' q hq hm'
            obtain ⟨hb', hdd⟩ := (mB' b b').1 hb'
            have nb : ¬m b q = true := fun h => (hd b hb b' hb').1 hdd q hq ⟨h, hm'⟩
            refine (mp' b q).2 ⟨?_, by simpa using nb⟩
            rcases List.mem_cons.1 (h2 b' hb' q hq hm') with e | h
            · exact absurd (e ▸ (List.mem_filter.1 (List.mem_toFinset.1 ‹b ∈ (B.filter fun b => m b p).toFinset›)).2) nb
            · exact h
          · intro C hC C' hC' e
            have a := notin b hb C (mem_powerset.1 (mem_filter.1 (mem_coe.1 hC)).1)
            have a' := notin b hb C' (mem_powerset.1 (mem_filter.1 (mem_coe.1 hC')).1)
            have e : insert b C = insert b C' := e
            rw [← erase_insert a, e, erase_insert a']
        rw [sum_congr rfl each, List.sum_toFinset _ (nd.filter _)]
        rfl
      · intro b hb b₁ hb₁ ne
        refine disjoint_left.2 fun C hC hC₁ => ne ?_
        obtain ⟨-, hm⟩ := List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hb))
        obtain ⟨-, hm₁⟩ := List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hb₁))
        have hC' : C ∈ B.toFinset.powerset.filter (Cov m (p :: ps)) := rec1 ▸ mem_biUnion.2 ⟨b, mem_coe.1 hb, hC⟩
        obtain ⟨D, -, rfl⟩ := mem_image.1 hC
        obtain ⟨D₁, -, e⟩ := mem_image.1 hC₁
        have q : b₁ ∈ insert b D := e ▸ mem_insert_self b₁ D₁
        exact ((mem_filter.1 hC').2 p List.mem_cons_self).unique ⟨mem_insert_self _ _, hm⟩ ⟨q, hm₁⟩

end Cover

/-! ## Bit masks -/

/-- The point `q` belongs to the block `b`. -/
def bit (b q : ℕ) : Bool := b.testBit q

/-- The blocks have no common point. -/
def dis (b b' : ℕ) : Bool := b &&& b' == 0

theorem dis_iff {N b b' : ℕ} (h : b < 2 ^ N) : dis b b' = true ↔ ∀ q ∈ List.range N, ¬(bit b q = true ∧ bit b' q = true) := by
  unfold dis bit
  rw [beq_iff_eq]
  constructor
  · rintro e q - ⟨h1, h2⟩
    have := congrArg (fun x => Nat.testBit x q) e
    simp [Nat.testBit_land, h1, h2] at this
  · intro H
    refine Nat.eq_of_testBit_eq fun q => ?_
    rw [Nat.testBit_land, Nat.zero_testBit]
    by_cases hq : q < N
    · have := H q (List.mem_range.2 hq)
      cases h1 : b.testBit q <;> cases h2 : b'.testBit q <;> simp_all
    · have : b.testBit q = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hq)))
      rw [this, Bool.false_and]

/-- The number of the sets of masks which cover each of `0, …, N - 1` exactly once. -/
theorem card_covers (N : ℕ) (B : List ℕ) (nd : B.Nodup) (h1 : ∀ b ∈ B, b < 2 ^ N ∧ b ≠ 0) {r : ℕ}
    (h : ec bit dis (N + 1) (List.range N) B = r) (𝓒 : Finset (Finset ℕ))
    (h𝓒 : ∀ C, C ∈ 𝓒 ↔ C ⊆ B.toFinset ∧ ∀ p < N, ∃! b, b ∈ C ∧ b.testBit p = true) : 𝓒.card = r := by
  classical
  rw [← h, ← ec_eq (m := bit) (d := dis) (List.range N) (N + 1) (List.range N) B (by simp) nd
    (fun b hb b' _ => dis_iff (h1 b hb).1) (fun _ h => h) (fun b hb => ?_) fun _ _ _ hq _ => hq]
  · congr 1
    ext C
    rw [h𝓒, mem_filter, mem_powerset]
    exact and_congr_right fun _ => ⟨fun H p hp => H p (List.mem_range.1 hp), fun H p hp => H p (List.mem_range.2 hp)⟩
  · obtain ⟨hl, h0⟩ := h1 b hb
    obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero h0
    refine ⟨q, List.mem_range.2 ?_, hq⟩
    by_contra hN
    have := Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hN)))
    rw [this] at hq
    exact absurd hq (by simp)

end Resolutions
