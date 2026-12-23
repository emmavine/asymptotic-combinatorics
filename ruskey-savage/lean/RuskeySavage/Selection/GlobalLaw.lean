module

public import RuskeySavage.Selection.IntervalLaw

@[expose] public section

/-!
# The global law of the interval theorem

`D.law` is the law of all positions. Its marginal on an interval is the law of that interval; it keeps the
marginals of the blocks, it never takes a forbidden pair, and the conditional probability of a letter, knowing
the start of its reading and all the blocks already read, is at most twice the local one.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

namespace IData

variable (D : IData N A)

/-- The law of all positions. -/
noncomputable def law : (Fin N → A) → ℝ := D.Qn N 0

variable {D}

lemma law_nonneg (h : D.Good) (ω : Fin N → A) : 0 ≤ D.law ω :=
  (facts h N).nonneg 0 (by omega) ω

private lemma marg_law_prefix (h : D.Good) : ∀ b, b ≤ N → ∀ ω, marg (ivl 0 b) D.law ω = D.Qn b 0 ω := by
  suffices H : ∀ k b, b + k = N → ∀ ω, marg (ivl 0 b) D.law ω = D.Qn b 0 ω from
    fun b hb ω => H (N - b) b (by omega) ω
  intro k
  induction k with
  | zero =>
    intro b hb ω
    obtain rfl : b = N := by omega
    rw [ivl_all, marg_univ]; rfl
  | succ k ih =>
    intro b hb ω
    have hbN : b < N := by omega
    set j : Fin N := ⟨b, hbN⟩ with hj
    have hnj : j ∉ ivl (N := N) 0 b := by rw [mem_ivl]; simp [hj]
    rw [← sum_marg_update hnj, ivl_insert_right j rfl (Nat.zero_le _),
      ← (facts h (b + 1)).margR b rfl 0 (by omega) j (by simp [hj]) ω]
    exact sum_congr rfl fun x _ => ih (b + 1) (by omega) _

/-- The marginal of the global law on an interval is the law of the interval. -/
lemma marg_law (h : D.Good) (a n : ℕ) (hn : a + n ≤ N) (ω : Fin N → A) :
    marg (ivl a (a + n)) D.law ω = D.Qn n a ω := by
  induction a generalizing n ω with
  | zero => rw [Nat.zero_add]; exact marg_law_prefix h n (by omega) ω
  | succ a ih =>
    have haN : a < N := by omega
    set i : Fin N := ⟨a, haN⟩ with hi
    have hni : i ∉ ivl (N := N) (a + 1) (a + 1 + n) := by rw [mem_ivl]; simp [hi]
    rw [← sum_marg_update hni, ivl_insert_left i (show i.val = a from rfl) (by omega),
      show a + 1 + n = a + (n + 1) by omega,
      ← (facts h (n + 1)).margL n rfl a (by omega) i rfl ω]
    exact sum_congr rfl fun x _ => ih (n + 1) (by omega) _

lemma law_sum (h : D.Good) : ∑ ω, D.law ω = 1 := by
  have h0 : ∀ ω : Fin N → A, marg (ivl 0 (0 + 0)) D.law ω = D.Qn 0 0 ω :=
    marg_law h 0 0 (by omega)
  have e := h0 (fun _ => 0)
  rw [Nat.add_zero, ivl_self, marg_empty, IData.Qn, ivl_self, marg_empty, h.Pi_sum] at e
  exact e

/-- The law of an interval inside one block is that of the given law. -/
lemma marg_law_block (h : D.Good) {a n : ℕ} (hn : a + n ≤ N) (hb : D.OneBlock a (a + n))
    (ω : Fin N → A) : marg (ivl a (a + n)) D.law ω = marg (ivl a (a + n)) D.Pi ω := by
  rw [marg_law h a n hn, D.Qn_block hb]

/-- A state of positive mass has all its blocks of positive mass. -/
lemma possible_of_law (h : D.Good) {ω : Fin N → A} (hω : 0 < D.law ω) : D.Possible ω := by
  obtain ⟨ω', hω', e⟩ := (facts h N).ext 0 (by omega) ω hω
  have : ω' = ω := funext fun k => e k (by rw [mem_ivl]; have := k.isLt; omega)
  exact this ▸ hω'

/-- No forbidden pair. -/
lemma law_forbidden (h : D.Good) {ω : Fin N → A} (hω : 0 < D.law ω) (i j : Fin N) :
    (ω i, ω j) ∉ D.G i j ω := by
  intro hmem
  obtain ⟨h0, g0, -, -, hlt⟩ := h.G_mem _ _ _ _ _ hmem
  have hij : i.val < j.val := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hlt)
  set n := j.val - i.val - 1 with hn
  have hj : j.val = i.val + (n + 1) := by omega
  have hN : i.val + (n + 2) ≤ N := by have := j.isLt; omega
  have hb : ¬ D.OneBlock i.val (i.val + (n + 2)) := fun hb =>
    hlt.ne (hb i j (by rw [mem_ivl]; omega) (by rw [mem_ivl]; omega))
  have hz : D.Qn (n + 2) i.val ω = 0 := by
    rw [D.Qn_couple hb hN rfl hj, kap_nz (fun p hp => ⟨(h.G_mem _ _ _ p.1 p.2 hp).1,
      (h.G_mem _ _ _ p.1 p.2 hp).2.1⟩) h0 g0, if_pos hmem, mul_zero]
  have : D.law ω ≤ D.Qn (n + 2) i.val ω := by
    rw [← marg_law h _ _ hN]
    exact self_le_marg _ (law_nonneg h) _
  linarith

/-- The conditional probability of an early letter of the leftward reading, knowing its start and the blocks
already read (those on the right), is at most twice the local one. -/
lemma law_boundR (h : D.Good) {i : Fin N} (hE : D.isE i) {ω : Fin N → A} (hi : ω i ≠ 0) {b : ℕ}
    (hb : D.bEnd i ≤ b) (hbN : b ≤ N) :
    marg (ivl i.val b) D.law ω ≤ 2 * D.pR i ω * marg (ivl (i.val + 1) b) D.law ω := by
  have := self_lt_bEnd h.mono i
  obtain ⟨n, rfl⟩ : ∃ n, b = i.val + (n + 1) := ⟨b - i.val - 1, by omega⟩
  have e2 : marg (ivl (i.val + 1) (i.val + (n + 1))) D.law ω = D.Qn n (i.val + 1) ω := by
    rw [show i.val + (n + 1) = i.val + 1 + n by omega]
    exact marg_law h _ _ (by omega) ω
  rw [marg_law h _ _ hbN, e2]
  exact twoR h (facts h _) hE hi hbN hb

/-- The same for the rightward reading. -/
lemma law_boundL (h : D.Good) {j : Fin N} (hO : D.isO j) {ω : Fin N → A} (hj : ω j ≠ 0) {a : ℕ}
    (ha : a ≤ D.bStart j) :
    marg (ivl a (j.val + 1)) D.law ω ≤ 2 * D.pL j ω * marg (ivl a j.val) D.law ω := by
  have := bStart_le_self h.mono j
  obtain ⟨n, hn⟩ : ∃ n, a + (n + 1) = j.val + 1 := ⟨j.val - a, by omega⟩
  have hN : a + (n + 1) ≤ N := by have := j.isLt; omega
  have e2 : marg (ivl a j.val) D.law ω = D.Qn n a ω := by
    rw [show j.val = a + n by omega]; exact marg_law h _ _ (by omega) ω
  rw [e2, ← hn, marg_law h _ _ hN]
  exact twoL h (facts h _) hO hj hn ha

/-- A leftward position that is in no forbidden pair keeps its local conditional law. -/
lemma law_exactR (h : D.Good) {i : Fin N} (hG : ∀ j ω, D.G i j ω = ∅) (ω : Fin N → A) {b : ℕ}
    (hb : D.bEnd i ≤ b) (hbN : b ≤ N) :
    marg (ivl i.val b) D.law ω = D.pR i ω * marg (ivl (i.val + 1) b) D.law ω := by
  have hlt := self_lt_bEnd h.mono i
  obtain ⟨n, rfl⟩ : ∃ n, b = i.val + (n + 1) := ⟨b - i.val - 1, by omega⟩
  have e2 : ∀ (m : ℕ) (ω : Fin N → A), i.val + (m + 1) ≤ N →
      marg (ivl (i.val + 1) (i.val + (m + 1))) D.law ω = D.Qn m (i.val + 1) ω := by
    intro m ω hm
    rw [show i.val + (m + 1) = i.val + 1 + m by omega]
    exact marg_law h _ _ (by omega) ω
  rw [marg_law h _ _ hbN, e2 n ω hbN]
  have block : ∀ (m : ℕ) (ω : Fin N → A), i.val + (m + 1) = D.bEnd i →
      D.Qn (m + 1) i.val ω = D.pR i ω * D.Qn m (i.val + 1) ω := by
    intro m ω hm
    have hN : i.val + (m + 1) ≤ N := hm ▸ bEnd_le_card i
    have hb1 : D.OneBlock i.val (i.val + (m + 1)) := by
      intro k l hk hl
      rw [mem_ivl] at hk hl
      have key : ∀ k : Fin N, i.val ≤ k.val → k.val < D.bEnd i → D.blk k = D.blk i :=
        fun k h1 h2 => le_antisymm ((lt_bEnd h.mono).1 h2) (h.mono h1)
      rw [key k hk.1 (by omega), key l hl.1 (by omega)]
    have hb2 : D.OneBlock (i.val + 1) (i.val + 1 + m) :=
      oneBlock_sub hb1 (by omega) (by omega)
    rw [D.Qn_block hb1, D.Qn_block hb2, show i.val + 1 + m = i.val + (m + 1) by omega, hm]
    unfold pR
    rcases eq_or_ne (marg (ivl (i.val + 1) (D.bEnd i)) D.Pi ω) 0 with hz | hz
    · rw [hz, div_zero, zero_mul]
      refine le_antisymm ?_ (marg_nonneg _ h.Pi_nonneg _)
      rw [← hz]
      exact marg_anti (fun k hk => by rw [mem_ivl] at hk ⊢; omega) h.Pi_nonneg _
    · rw [div_mul_cancel₀ _ hz]
  induction n using Nat.strong_induction_on generalizing ω with
  | _ n ih =>
    rcases hb.eq_or_lt with he | he
    · exact block n ω he.symm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set j : Fin N := ⟨i.val + (m + 1), by omega⟩ with hj
    have hjv : j.val = i.val + (m + 1) := rfl
    have hbl : ¬ D.OneBlock i.val (i.val + (m + 2)) := by
      intro hbl
      have := hbl i j (by rw [mem_ivl]; omega) (by rw [mem_ivl]; omega)
      have := (lt_bEnd h.mono (i := i) (k := j)).2 this.ge
      omega
    have hij : i ≠ j := fun e => by
      have := congrArg Fin.val e; omega
    have f0 := facts h m
    have f1 := facts h (m + 1)
    rw [D.Qn_couple hbl (by omega) rfl hjv, hG, kap_empty]
    set μ := D.Qn m (i.val + 1) ω with hμ
    have hb' : i.val + (m + 2) = i.val + (m + 1) + 1 := rfl
    have e3 : D.Qn (m + 1) (i.val + 1) ω =
        D.Qn (m + 1) (i.val + 1) (Function.update ω j (ω j)) := by rw [Function.update_eq_self]
    rcases (f0.nonneg (i.val + 1) (by omega) ω).eq_or_lt with hm | hm
    · have s := f1.margR m rfl (i.val + 1) (by omega) j (by omega) ω
      rw [← hm] at s
      have := (sum_eq_zero_iff_of_nonneg fun y _ => f1.nonneg (i.val + 1) (by omega) _).1 s
        (ω j) (mem_univ _)
      rw [← e3] at this
      rw [this, mul_zero, hμ, ← hm, zero_mul]
    have prev := ih m (by omega) ω (by omega) (by omega)
    have hμ0 : μ ≠ 0 := hm.ne'
    rw [Function.update_eq_self, Function.update_eq_self, prev, ← hμ]
    field_simp

end IData

end Combined.Draw
