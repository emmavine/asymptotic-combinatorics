module

public import ArcMarginals.Realization.Families.Geometry

@[expose] public section

/-!
# What the system data give at rank `n`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset Filter ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network
  Realization.RoutingMain Realization.System

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {lev : ι → ZMod k} {P : ι → ι → ℝ} {Γ : SimpleGraph ι}

/-- The hypotheses at rank `n`, the length `h` of the words being fixed. -/
structure Rank (a B D cd : ℝ) (nn : ℕ → ℕ) (n h k : ℕ) (lev : ι → ZMod k) (P : ι → ι → ℝ)
    (Γ : SimpleGraph ι) : Prop where
  sys : SystemData a B D cd nn n lev P Γ
  n2 : 2 ≤ n
  nnC : nn ((⌈D⌉₊ + 1) * h) ≤ n
  k2 : 2 ≤ k
  cd0 : 0 < cd
  D1 : 1 ≤ D
  B1 : 1 ≤ B

/-- The bound on the local norm used for all three matrices. -/
noncomputable def bb (cd a : ℝ) (n : ℕ) : ℝ := 2 * cd * (n : ℝ) ^ (-a)

noncomputable def mD (D : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ D⌋₊

variable {h : ℕ} (H : Rank a B D cd nn n h k lev P Γ)
include H

lemma Rank.n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := H.n2; omega)

lemma Rank.n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos H.n1

lemma Rank.walk : Walk3 lev P := by
  haveI : Fact (1 < k) := ⟨H.k2⟩
  refine ⟨H.sys.weights.nonneg, fun x => H.sys.weights.row x (by simp [exits]),
    fun y => H.sys.weights.col y (by simp [entries]), fun x y c => (H.sys.weights.supp x y c).1,
    one_ne_zero⟩

lemma Rank.bb0 : 0 ≤ bb cd a n := by
  have := H.cd0
  exact mul_nonneg (by linarith) (Real.rpow_nonneg H.n0.le _)

lemma Rank.nD : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow H.n1 (by linarith [H.D1])

lemma Rank.m1 : 1 ≤ mD D n := Nat.le_floor (by simpa using H.nD)

lemma Rank.col (y : ι) : (univ.filter fun x => P x y ≠ 0).card ≤ mD D n :=
  Nat.le_floor (H.sys.dispersed.col_deg y)

lemma Rank.row (x : ι) : (univ.filter fun y => P x y ≠ 0).card ≤ mD D n :=
  Nat.le_floor (H.sys.dispersed.row_deg x)

lemma Rank.deg (x : ι) : (univ.filter fun y => Γ.Adj x y).card ≤ mD D n := by
  refine Nat.le_floor ?_
  have h := H.sys.degree x
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h

lemma Rank.ball_card (r : ℕ) (x : ι) : ((ball Γ r x).card : ℝ) ≤ (n : ℝ) ^ ((D + 1) * r) := by
  have h1 := card_ball H.deg r x
  have h2 : ((mD D n : ℝ) + 1) ≤ (n : ℝ) ^ (D + 1) := by
    have m : (mD D n : ℝ) ≤ (n : ℝ) ^ D := Nat.floor_le (by linarith [H.nD])
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast H.n2
    rw [Real.rpow_add H.n0, Real.rpow_one]
    have := H.nD
    nlinarith
  rw [Real.rpow_mul_natCast H.n0.le]
  refine le_trans (Nat.cast_le.2 h1) ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) h2 r

lemma Rank.supp (i : Fin 3) (x y : ι) (c : fam lev P i x y ≠ 0) : x = y ∨ Γ.Adj x y := by
  have sym : ∀ x y, P y x ≠ 0 → x = y ∨ Γ.Adj x y := fun x y c =>
    (H.sys.contains y x c).imp Eq.symm fun a => a.symm
  fin_cases i
  · exact H.sys.contains x y c
  · exact sym x y c
  · change Q0 lev P x y ≠ 0 at c
    unfold Q0 at c
    split_ifs at c
    · exact H.sys.contains x y c
    · exact sym x y c
    · exact absurd rfl c

lemma Rank.fam_col (i : Fin 3) (y : ι) : (univ.filter fun x => fam lev P i x y ≠ 0).card ≤ 2 * mD D n := by
  have c := H.col y
  have r := H.row y
  fin_cases i
  · change (univ.filter fun x => P x y ≠ 0).card ≤ _; omega
  · change (univ.filter fun x => P y x ≠ 0).card ≤ _; omega
  · change (univ.filter fun x => Q0 lev P x y ≠ 0).card ≤ _
    refine (card_le_card (t := (univ.filter fun x => P x y ≠ 0) ∪ univ.filter fun x => P y x ≠ 0)
      fun x hx => ?_).trans ((card_union_le _ _).trans (by omega))
    have h := (mem_filter.1 hx).2
    unfold Q0 at h
    rw [mem_union, mem_filter, mem_filter]
    split_ifs at h
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
    · exact absurd rfl h

lemma Rank.norm (i : Fin 3) (S T : Finset ι) (hS : S.card ≤ (2 * mD D n) ^ h) (hT : T.card ≤ (2 * mD D n) ^ h) :
    LocalNormLE (fam lev P i) S T (bb cd a n) := by
  set C := (⌈D⌉₊ + 1) * h with hC
  have size : (((2 * mD D n) ^ h : ℕ) : ℝ) ≤ (n : ℝ) ^ C := by
    have h1 : ((2 * mD D n : ℕ) : ℝ) ≤ (n : ℝ) ^ (⌈D⌉₊ + 1) := by
      have m : (mD D n : ℝ) ≤ (n : ℝ) ^ ⌈D⌉₊ := by
        refine (Nat.floor_le (by linarith [H.nD])).trans ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le H.n1 (Nat.le_ceil D)
      have n2 : (2 : ℝ) ≤ n := by exact_mod_cast H.n2
      rw [pow_succ]
      push_cast
      nlinarith [pow_nonneg H.n0.le ⌈D⌉₊]
    rw [hC, pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 h
  have base : ∀ S T : Finset ι, S.card ≤ (2 * mD D n) ^ h → T.card ≤ (2 * mD D n) ^ h →
      LocalNormLE P S T (cd * (n : ℝ) ^ (-a)) := fun S T hS hT =>
    H.sys.dispersed.localNorm C H.nnC S T ((Nat.cast_le.2 hS).trans size) ((Nat.cast_le.2 hT).trans size)
  set b := cd * (n : ℝ) ^ (-a) with hb
  have b2 : bb cd a n = 2 * b := by rw [bb, hb]; ring
  have mono : ∀ (M : ι → ι → ℝ), LocalNormLE M S T b → LocalNormLE M S T (bb cd a n) := by
    intro M hM f g
    refine (hM f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
    have b0 : 0 ≤ b := mul_nonneg H.cd0.le (Real.rpow_nonneg H.n0.le _)
    rw [b2]
    nlinarith
  have trans : ∀ S T : Finset ι, S.card ≤ (2 * mD D n) ^ h → T.card ≤ (2 * mD D n) ^ h →
      LocalNormLE (fun x y => P y x) S T b := by
    intro S T hS hT f g
    have h := base T S hT hS g f
    have e : ∑ x ∈ S, ∑ y ∈ T, P y x * f x * g y = ∑ y ∈ T, ∑ x ∈ S, P y x * g y * f x := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    exact h.trans_eq (by ring)
  fin_cases i
  · exact mono _ (base S T hS hT)
  · exact mono _ (trans S T hS hT)
  · change LocalNormLE (Q0 lev P) S T (bb cd a n)
    intro f g
    set f' : ι → ℝ := fun x => |f x|
    set g' : ι → ℝ := fun x => |g x|
    set X := ∑ x ∈ S, ∑ y ∈ T, P x y * f' x * g' y with hX
    set Y := ∑ x ∈ S, ∑ y ∈ T, P y x * f' x * g' y with hY
    have le : |∑ x ∈ S, ∑ y ∈ T, Q0 lev P x y * f x * g y| ≤ X + Y := by
      rw [hX, hY, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Q0_nonneg H.walk x y)]
      have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Q0_le H.walk x y) (abs_nonneg (f x)))
        (abs_nonneg (g y))
      refine q.trans_eq ?_
      simp only [f', g']; ring
    have sf : ∑ x ∈ S, f' x ^ 2 = ∑ x ∈ S, f x ^ 2 := sum_congr rfl fun x _ => sq_abs _
    have sg : ∑ y ∈ T, g' y ^ 2 = ∑ y ∈ T, g y ^ 2 := sum_congr rfl fun y _ => sq_abs _
    have hx := base S T hS hT f' g'
    have hy := trans S T hS hT f' g'
    rw [← hX, sf, sg] at hx
    rw [← hY, sf, sg] at hy
    have sq : (∑ x ∈ S, ∑ y ∈ T, Q0 lev P x y * f x * g y) ^ 2 ≤ (X + Y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) le 2
    refine sq.trans ?_
    rw [b2]
    nlinarith [sq_nonneg (X - Y)]

/-- Entries of words of length at most `h`. -/
lemma Rank.word (l : List (Fin 3)) (hl : l.length ≤ h) (z u : ι) :
    op (fam lev P) l (indS {z}) u ≤ bb cd a n ^ l.length :=
  op_entry (mats H.walk) (m := 2 * mD D n) (J := h) (by have := H.m1; omega) H.fam_col H.bb0 H.norm z u l hl

lemma Rank.level_card (i j : ZMod k) : (levelSet lev i).card = (levelSet lev j).card := H.sys.levels i j

/-- The number of places of one level. -/
noncomputable def lsize (lev : ι → ZMod k) : ℕ := (levelSet lev 0).card

lemma Rank.lpos [Nonempty ι] : 0 < lsize lev := by
  haveI : NeZero k := ⟨by have := H.k2; omega⟩
  obtain ⟨x⟩ := ‹Nonempty ι›
  unfold lsize
  rw [H.level_card 0 (lev x)]
  exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

lemma Rank.lle : (lsize lev : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 (card_le_univ _)

/-! ## Mixing -/

/-- The mixing time. -/
noncomputable def Tm (B D : ℝ) (n : ℕ) : ℕ := ⌈4 * (n : ℝ) ^ (B + D)⌉₊

lemma Rank.T1 : 1 ≤ Tm B D n :=
  Nat.one_le_iff_ne_zero.2 fun z => by
    have h := Nat.ceil_eq_zero.1 z
    have : 0 < (n : ℝ) ^ (B + D) := Real.rpow_pos_of_pos H.n0 _
    linarith

lemma Rank.decay [Nonempty ι] {s : ℕ} (hs : Tm B D n ≤ s) :
    (1 - (n : ℝ) ^ (-B)) ^ s ≤ (1 / (2 * (lsize lev : ℝ))) ^ 2 := by
  have l0 : (0 : ℝ) < lsize lev := by exact_mod_cast H.lpos
  set c := (n : ℝ) ^ (-B) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos H.n0 _
  have c1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.n1 (by linarith [H.B1])
  have h1 : (1 - c) ^ s ≤ Real.exp (-(c * s)) := by
    rw [mul_comm, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
  have cs : 4 * (n : ℝ) ^ D ≤ c * s := by
    have e : c * (4 * (n : ℝ) ^ (B + D)) = 4 * (n : ℝ) ^ D := by
      rw [hc, mul_left_comm, ← Real.rpow_add H.n0, neg_add_cancel_left]
    rw [← e]
    exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hs)) c0.le
  have lexp : (lsize lev : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
    have card0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine H.lle.trans ?_
    rw [← Real.exp_log card0]
    exact Real.exp_le_exp.2 H.sys.size
  have two : (2 : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
    have := Real.add_one_le_exp ((n : ℝ) ^ D)
    linarith [H.nD]
  have l2 : 2 * (lsize lev : ℝ) ≤ Real.exp (2 * (n : ℝ) ^ D) := by
    rw [two_mul ((n : ℝ) ^ D), Real.exp_add]
    exact mul_le_mul two lexp l0.le (Real.exp_nonneg _)
  refine h1.trans ?_
  rw [one_div, inv_pow]
  refine le_trans (Real.exp_le_exp.2 (neg_le_neg cs)) ?_
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  refine (pow_le_pow_left₀ (by positivity) l2 2).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast; ring

lemma Rank.passage (i : ZMod k) : Passage P (levelSet lev i) (levelSet lev (i + 1)) := by
  have W := H.walk
  refine ⟨W.nonneg, fun x hx => ?_, fun y hy => ?_⟩
  · rw [← W.row x]
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    by_contra c
    exact hy (mem_filter.2 ⟨mem_univ _, by rw [W.step x y c, (mem_filter.1 hx).2]⟩)
  · rw [← W.col y]
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    by_contra c
    refine hx (mem_filter.2 ⟨mem_univ _, add_right_cancel (b := (1 : ZMod k)) ?_⟩)
    rw [← W.step x y c, (mem_filter.1 hy).2]

lemma Rank.gap (i : ZMod k) : HasBlockGap P (levelSet lev i) (levelSet lev (i + 1)) ((n : ℝ) ^ (-B)) := by
  have h := H.sys.gap i
  simpa [exits, entries] using h

lemma Rank.c0 : (0 : ℝ) ≤ (n : ℝ) ^ (-B) := Real.rpow_nonneg H.n0.le _

lemma Rank.c1 : (n : ℝ) ^ (-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.n1 (by linarith [H.B1])

/-- The chain of the walk `P` from the level `i`. -/
lemma Rank.chainP (i : ZMod k) : Chain P (fun j => levelSet lev (i + j)) (lsize lev) ((n : ℝ) ^ (-B)) := by
  have e : ∀ j : ℕ, i + ((j + 1 : ℕ) : ZMod k) = i + (j : ZMod k) + 1 := fun j => by push_cast; ring
  refine ⟨H.walk.nonneg, fun j => H.level_card _ _, fun j x hx y c => ?_, fun j x _ => H.walk.row x,
    fun j f hf => ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [H.walk.step x y c, (mem_filter.1 hx).2, e]
  · simp only [e] at hf ⊢
    exact contract (H.passage _) H.c0 (H.gap _) f hf

/-- The chain of `Q0`, which alternates between the levels `0` and `1`. -/
lemma Rank.chainQ (p : ℕ) : Chain (Q0 lev P) (fun j => levelSet lev (((p + j) % 2 : ℕ) : ZMod k))
    (lsize lev) ((n : ℝ) ^ (-B)) := by
  have W := H.walk
  have pass : Passage P (levelSet lev 0) (levelSet lev 1) := by simpa using H.passage 0
  have gap : HasBlockGap P (levelSet lev 0) (levelSet lev 1) ((n : ℝ) ^ (-B)) := by simpa using H.gap 0
  have cases : ∀ j : ℕ, ((((p + j) % 2 : ℕ) : ZMod k) = 0 ∧ (((p + (j + 1)) % 2 : ℕ) : ZMod k) = 1) ∨
      ((((p + j) % 2 : ℕ) : ZMod k) = 1 ∧ (((p + (j + 1)) % 2 : ℕ) : ZMod k) = 0) := by
    intro j
    rcases Nat.mod_two_eq_zero_or_one (p + j) with c | c
    · have d : (p + (j + 1)) % 2 = 1 := by omega
      left; rw [c, d]; simp
    · have d : (p + (j + 1)) % 2 = 0 := by omega
      right; rw [c, d]; simp
  have lv : ∀ {i : ZMod k} {x : ι}, x ∈ levelSet lev i → lev x = i := fun h => (mem_filter.1 h).2
  have mk : ∀ {i : ZMod k} {x : ι}, lev x = i → x ∈ levelSet lev i := fun h => mem_filter.2 ⟨mem_univ _, h⟩
  refine ⟨Q0_nonneg W, fun j => H.level_card _ _, fun j x hx y c => ?_, fun j x hx => ?_, fun j f hf => ?_⟩
  · rcases cases j with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e] at hx
      rw [Q0_row_V0 W (lv hx)] at c
      simp only [e']
      exact mk (by rw [W.step x y c, lv hx, zero_add])
    · rw [e] at hx
      rw [Q0_row_V1 W (lv hx)] at c
      simp only [e']
      have s := W.step y x c
      rw [lv hx] at s
      exact mk (add_right_cancel (s.symm.trans (zero_add 1).symm))
  · rcases cases j with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hx
      rw [sum_congr rfl fun y _ => Q0_row_V0 W (lv hx) y, W.row]
    · rw [e] at hx
      rw [sum_congr rfl fun y _ => Q0_row_V1 W (lv hx) y, W.col]
  · rcases cases j with ⟨e, e'⟩ | ⟨e, e'⟩
    · simp only [e'] at hf
      have h := contract pass H.c0 gap f hf
      have r : ∀ x ∈ levelSet lev 0, ∑ y ∈ levelSet lev 1, Q0 lev P x y * f y =
          ∑ y ∈ levelSet lev 1, P x y * f y := fun x hx =>
        sum_congr rfl fun y _ => by rw [Q0_row_V0 W (lv hx)]
      simp only [e, e']
      exact ⟨(sum_congr rfl r).trans h.1,
        le_of_eq_of_le (sum_congr rfl fun x hx => by rw [r x hx]) h.2⟩
    · simp only [e'] at hf
      have h := contract pass.transpose H.c0 (gap_transpose gap) f hf
      have r : ∀ x ∈ levelSet lev 1, ∑ y ∈ levelSet lev 0, Q0 lev P x y * f y =
          ∑ y ∈ levelSet lev 0, P y x * f y := fun x hx =>
        sum_congr rfl fun y _ => by rw [Q0_row_V1 W (lv hx)]
      simp only [e, e']
      exact ⟨(sum_congr rfl r).trans h.1,
        le_of_eq_of_le (sum_congr rfl fun x hx => by rw [r x hx]) h.2⟩

lemma Rank.maxP [Nonempty ι] {s : ℕ} (hs : Tm B D n ≤ s) (x y : ι) : powM P s x y ≤ 2 / lsize lev :=
  (H.chainP (lev x)).max H.lpos H.c1 (H.decay hs) (by
    exact mem_filter.2 ⟨mem_univ _, by rw [Nat.cast_zero, add_zero]⟩)

lemma Rank.lowP [Nonempty ι] {s : ℕ} (hs : Tm B D n ≤ s) {x y : ι} (hy : lev y = lev x + s) :
    1 / (4 * (lsize lev : ℝ)) ≤ powM P s x y :=
  (H.chainP (lev x)).low H.lpos H.c1 (H.decay hs)
    (by exact mem_filter.2 ⟨mem_univ _, by rw [Nat.cast_zero, add_zero]⟩) (mem_filter.2 ⟨mem_univ _, hy⟩)

lemma Rank.maxQ [Nonempty ι] {s : ℕ} (hs : Tm B D n ≤ s) (x y : ι) : powM (Q0 lev P) s x y ≤ 2 / lsize lev := by
  have W := H.walk
  have start : ∀ (p : ℕ), p < 2 → lev x = p → powM (Q0 lev P) s x y ≤ 2 / lsize lev := by
    intro p hp hx
    refine (H.chainQ p).max H.lpos H.c1 (H.decay hs) (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [add_zero, Nat.mod_eq_of_lt hp]; exact hx
  by_cases h0 : lev x = 0
  · exact start 0 (by norm_num) (by simpa using h0)
  by_cases h1 : lev x = 1
  · exact start 1 (by norm_num) (by simpa using h1)
  have z : powM (Q0 lev P) s x y = 0 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := H.T1; omega⟩
    refine sum_eq_zero fun w _ => ?_
    have : Q0 lev P x w = 0 := by
      unfold Q0
      rw [if_neg fun h => h0 h.1, if_neg fun h => h1 h.1]
    rw [this, zero_mul]
  rw [z]; positivity

lemma Rank.lowQ [Nonempty ι] {x y : ι} (hx : lev x = 0) (hy : lev y = 0) :
    1 / (4 * (lsize lev : ℝ)) ≤ powM (Q0 lev P) (2 * Tm B D n) x y := by
  refine (H.chainQ 0).low H.lpos H.c1 (H.decay (by omega)) (mem_filter.2 ⟨mem_univ _, by simpa using hx⟩)
    (mem_filter.2 ⟨mem_univ _, ?_⟩)
  rw [show (0 + 2 * Tm B D n) % 2 = 0 by omega, Nat.cast_zero]; exact hy

/-- A level has at least `bb^{-h}` places: the entries of `P^h` are small and its rows sum to one. -/
lemma Rank.level_large [Nonempty ι] : 1 ≤ (lsize lev : ℝ) * bb cd a n ^ h := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  have W := H.walk
  have row : ∑ y, powM P h x y = 1 := by
    have e : ∑ y, powM P h x y = iterP P h (indS univ) x := by
      have : (indS (univ : Finset ι)) = fun w => ∑ y, indS {y} w := by
        funext w; simp [indS, sum_ite_eq]
      rw [this]
      unfold powM
      exact (iter_sum univ (fun y => indS {y}) h x).symm
    have one : ∀ j u, iterP P j (indS univ) u = 1 := by
      intro j
      induction j with
      | zero => intro u; simp [iterP, indS]
      | succ j ih =>
        intro u
        change ∑ y, P u y * iterP P j (indS univ) y = 1
        simp only [ih, mul_one]
        exact W.row u
    rw [e, one]
  have supp : ∑ y, powM P h x y = ∑ y ∈ levelSet lev (lev x + h), powM P h x y := by
    refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
    by_contra c
    have := (H.chainP (lev x)).pow_supp h 0 x
      (mem_filter.2 ⟨mem_univ _, by rw [Nat.cast_zero, add_zero]⟩) y c
    rw [Nat.zero_add] at this
    exact hy this
  have each : ∀ y, powM P h x y ≤ bb cd a n ^ h := by
    intro y
    have h1 := H.word (List.replicate h 0) (by simp) y x
    rw [List.length_replicate] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold powM
    exact congrFun (iter_op (U := fam lev P) 0 (indS {y}) h) x
  have := sum_le_card_nsmul (levelSet lev (lev x + h)) _ _ fun y _ => each y
  rw [nsmul_eq_mul, ← supp, row, H.level_card _ 0] at this
  exact this

end Realization.Families
