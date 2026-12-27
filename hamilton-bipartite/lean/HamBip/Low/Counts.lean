module

public import HamBip.Conc.Pairs
public import LatinSeq.Counting.Scale

/-!
# Recursions and estimates for the number of lists of pairs
-/

@[expose] public section

namespace HamBip.Low

open Finset Filter Equiv HamBip.Conc LatinSeq.Counting
open LatinSeq (Bip regs Emu bsize tendsto_bsize)
open scoped Classical Topology

noncomputable section

variable {n j k : ℕ}

/-- The graph without the edges of `q`. -/
def del (G : Bip n) (q : Pr n) : Bip n := fun c s => G c s ∧ ¬edg q c s

theorem fl_eq (G : Bip n) (q : Pr n) : fl G q = (del G q)ᶜ := by
  funext c s
  change (¬G c s ∨ edg q c s) = ¬(G c s ∧ ¬edg q c s)
  exact propext (by rw [not_and_or, not_not])

theorem compl_mem {G : Bip n} (hG : G ∈ regs n j) : Gᶜ ∈ regs n (n - j) := LatinSeq.compl_mem_regs hG

theorem del_mem (n2 : 2 ≤ n) (hj : j + 2 ≤ n) {G : Bip n} (hG : G ∈ regs n (j + 2)) {q : Pr n} (hq : q ∈ hpIn G) :
    del G q ∈ regs n j ∧ q ∈ hpIn (del G q)ᶜ := by
  obtain ⟨a, b, -⟩ := fl_mem n2 (by omega : 2 ≤ j + 2) hj hG hq
  rw [fl_eq] at a b
  have := compl_mem a
  rw [compl_compl, show n - (n + 2 - (j + 2)) = j by omega] at this
  exact ⟨this, b⟩

/-- Adding a pair of the complement. -/
theorem add_mem (n2 : 2 ≤ n) (hj : j + 2 ≤ n) {K : Bip n} (hK : K ∈ regs n j) {q : Pr n} (hq : q ∈ hpIn Kᶜ) :
    K ⊔ Pg q ∈ regs n (j + 2) ∧ q ∈ hpIn (K ⊔ Pg q) ∧ del (K ⊔ Pg q) q = K := by
  obtain ⟨hq', sub⟩ := mem_filter.1 hq
  have h := fl_mem n2 (j := n - j) (by omega) (by omega) (compl_mem hK) hq
  rw [show n + 2 - (n - j) = j + 2 by omega] at h
  have e : fl Kᶜ q = K ⊔ Pg q := by rw [fl, compl_compl]
  rw [e] at h
  refine ⟨h.1, h.2.1, ?_⟩
  funext c s
  refine propext ⟨fun ⟨a, b⟩ => a.resolve_right b, fun a => ⟨Or.inl a, fun e => sub c s e a⟩⟩

/-! ## The recursion -/

theorem HC_zero (G : Bip n) : HC 0 G = if G = ⊥ then 1 else 0 := by
  unfold HC
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun _ => funext fun i => i.elim0
    · rintro rfl
      refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun c s => ?_⟩
      rw [h]
      exact ⟨fun x => x.elim, fun ⟨i, _⟩ => i.elim0⟩
  · rw [card_eq_zero]
    refine filter_eq_empty_iff.2 fun P _ hP => h ?_
    funext c s
    refine propext ⟨fun x => ?_, fun x => x.elim⟩
    obtain ⟨i, _⟩ := (hP.2 c s).1 x
    exact i.elim0

theorem HC_succ (G : Bip n) : HC (k + 1) G = ∑ q ∈ hpIn G, HC k (del G q) := by
  set A := univ.filter fun P : Fin (k + 1) → Pr n => Good P ∧ ∀ c s, G c s ↔ ∃ i, edg (P i) c s with hA
  have mem : ∀ (P' : Fin k → Pr n) (q : Pr n), Fin.snoc (α := fun _ => Pr n) P' q ∈ A ↔
      q ∈ hpIn G ∧ (Good P' ∧ ∀ c s, del G q c s ↔ ∃ i, edg (P' i) c s) := by
    intro P' q
    have e : Fin.snoc (α := fun _ => Pr n) P' q = Fin.append P' fun _ : Fin 1 => q := by rw [Fin.append_right_eq_snoc]
    have ex : ∀ c s, (∃ i, edg (Fin.snoc (α := fun _ => Pr n) P' q i) c s) ↔ (∃ i, edg (P' i) c s) ∨ edg q c s := by
      intro c s
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have g : Good (Fin.snoc (α := fun _ => Pr n) P' q) ↔ Good P' ∧ q ∈ hp n ∧ ∀ i c s, ¬(edg (P' i) c s ∧ edg q c s) := by
      rw [e, good_append]
      refine and_congr_right fun _ => and_congr ?_ ⟨fun h i => h i 0, fun h i _ => h i⟩
      exact ⟨fun h => h.1 0, fun h => ⟨fun _ => h, fun a b ab => absurd (Subsingleton.elim a b) ab⟩⟩
    rw [hA, mem_filter, g]
    simp only [mem_univ, true_and, ex]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨mem_filter.2 ⟨h2, fun c s x => (h4 c s).2 (.inr x)⟩, h1, fun c s => ?_⟩
      change G c s ∧ ¬edg q c s ↔ _
      rw [h4]
      constructor
      · rintro ⟨a | a, b⟩
        exacts [a, absurd a b]
      · rintro ⟨i, hi⟩
        exact ⟨.inl ⟨i, hi⟩, fun x => h3 i c s ⟨hi, x⟩⟩
    · rintro ⟨hq, h1, h4⟩
      obtain ⟨hq, sub⟩ := mem_filter.1 hq
      refine ⟨⟨h1, hq, fun i c s ⟨a, b⟩ => ((h4 c s).2 ⟨i, a⟩).2 b⟩, fun c s => ?_⟩
      constructor
      · intro x
        by_cases y : edg q c s
        · exact .inr y
        · exact .inl ((h4 c s).1 ⟨x, y⟩)
      · rintro (x | x)
        · exact ((h4 c s).2 x).1
        · exact sub c s x
  have card : A.card = ∑ q : Pr n, ∑ P' : Fin k → Pr n,
      if Fin.snoc (α := fun _ => Pr n) P' q ∈ A then 1 else 0 := by
    have e : A.card = ∑ P, if P ∈ A then 1 else 0 := by rw [sum_boole]; simp [filter_mem_eq_inter]
    rw [e, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.snocEquiv fun _ => Pr n) _ _ fun x => rfl).symm
  change A.card = _
  rw [card]
  symm
  rw [← sum_subset (subset_univ (hpIn G))]
  · refine sum_congr rfl fun q hq => ?_
    unfold HC
    rw [card_filter]
    refine sum_congr rfl fun P' _ => ?_
    simp only [mem, hq, true_and]
  · intro q _ hq
    refine sum_eq_zero fun P' _ => ?_
    rw [if_neg]
    rw [mem]
    exact fun h => hq h.1

/-! ## Sums over regular graphs -/

/-- The number of ordered lists of `b` disjoint Hamiltonian pairs. -/
def GN (n b : ℕ) : ℝ := ∑ G ∈ regs n (2 * b), (HC b G : ℝ)

/-- Removing one pair. -/
theorem sum_remove (n2 : 2 ≤ n) (hj : j + 2 ≤ n) (F : Bip n → Pr n → ℝ) :
    ∑ G ∈ regs n (j + 2), ∑ q ∈ hpIn G, F (del G q) q = ∑ K ∈ regs n j, ∑ q ∈ hpIn Kᶜ, F K q := by
  rw [sum_sigma' (regs n (j + 2)) fun G => hpIn G, sum_sigma' (regs n j) fun K => hpIn Kᶜ]
  refine sum_bij' (fun p _ => ⟨del p.1 p.2, p.2⟩) (fun p _ => ⟨p.1 ⊔ Pg p.2, p.2⟩) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) fun p _ => rfl
  all_goals obtain ⟨a, b⟩ := mem_sigma.1 hp
  · exact mem_sigma.2 (del_mem n2 hj a b)
  · exact mem_sigma.2 ⟨(add_mem n2 hj a b).1, (add_mem n2 hj a b).2.1⟩
  · have e : del p.1 p.2 ⊔ Pg p.2 = p.1 := by
      funext c s
      have sub := (mem_filter.1 b).2 c s
      refine propext ⟨fun h => h.elim (fun x => x.1) sub, fun g => ?_⟩
      by_cases y : edg p.2 c s
      exacts [.inr y, .inl ⟨g, y⟩]
    change (⟨del p.1 p.2 ⊔ Pg p.2, p.2⟩ : Σ _ : Bip n, Pr n) = p
    rw [e]
  · change (⟨del (p.1 ⊔ Pg p.2) p.2, p.2⟩ : Σ _ : Bip n, Pr n) = p
    rw [(add_mem n2 hj a b).2.2]

theorem GN_succ (n2 : 2 ≤ n) {b : ℕ} (h : 2 * b + 2 ≤ n) :
    GN n (b + 1) = ∑ K ∈ regs n (2 * b), (HC b K : ℝ) * HP Kᶜ := by
  unfold GN
  rw [show 2 * (b + 1) = 2 * b + 2 by ring]
  have e : ∀ G : Bip n, (HC (b + 1) G : ℝ) = ∑ q ∈ hpIn G, (HC b (del G q) : ℝ) := fun G => by
    rw [HC_succ, Nat.cast_sum]
  simp only [e]
  rw [sum_remove n2 h fun K _ => (HC b K : ℝ)]
  refine sum_congr rfl fun K _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem GN_zero : GN n 0 = 1 := by
  unfold GN
  rw [Nat.mul_zero, regs_zero, sum_singleton, HC_zero, if_pos rfl, Nat.cast_one]

/-- `N_j y_j = N_{j-2} y_{n-j+2}`. -/
theorem N_y (n2 : 2 ≤ n) {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) :
    ((regs n j).card : ℝ) * hbar n j = (regs n (j - 2)).card * hbar n (n + 2 - j) := by
  have a : ((regs n j).card : ℝ) * hbar n j = ∑ G ∈ regs n j, (HP G : ℝ) := by
    unfold hbar Emu
    rw [mul_div_cancel₀ _ (regs_card_pos hjn).ne']
  have c : (regs n (j - 2)).card = (regs n (n + 2 - j)).card := by
    rw [card_regs_compl (by omega : j - 2 ≤ n), show n - (j - 2) = n + 2 - j by omega]
  have d : ((regs n (n + 2 - j)).card : ℝ) * hbar n (n + 2 - j) = ∑ G ∈ regs n (n + 2 - j), (HP G : ℝ) := by
    unfold hbar Emu
    rw [mul_div_cancel₀ _ (regs_card_pos (by omega : n + 2 - j ≤ n)).ne']
  rw [a, c, d]
  have h := sum_transfer n2 hj hjn fun _ => 1
  simp only [mul_one] at h
  rw [h]
  exact sum_congr rfl fun K _ => by rw [sum_const, nsmul_eq_mul, mul_one]; rfl

theorem N_Ph (n2 : 2 ≤ n) : ∀ b, 2 * b ≤ n →
    ((regs n (2 * b)).card : ℝ) * Ph n b = ∏ i ∈ range b, hbar n (n - 2 * i) := by
  intro b
  induction b with
  | zero => intro _; simp [Ph, regs_zero]
  | succ b ih =>
    intro h
    have p : Ph n (b + 1) = Ph n b * hbar n (2 * (b + 1)) := by
      unfold Ph; rw [prod_Icc_succ_top (by omega)]
    have s := N_y (n := n) n2 (j := 2 * (b + 1)) (by omega) h
    rw [show 2 * (b + 1) - 2 = 2 * b by omega, show n + 2 - 2 * (b + 1) = n - 2 * b by omega] at s
    rw [p, prod_range_succ, ← ih (by omega), mul_left_comm, s]
    ring

/-! ## Uniform estimates for `i ≤ 5 b` -/

/-- `n! (n - 1)!`. -/
def Fn (n : ℕ) : ℝ := n.factorial * (n - 1).factorial

theorem Fn_pos (n : ℕ) : 0 < Fn n := by
  unfold Fn
  have a : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have b : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
  positivity

theorem bh_le (h : 3 ≤ bsize n) : bh n ≤ bsize n := by unfold bh; omega

theorem bh_ge : bsize n + 2 ≤ 2 * bh n := by unfold bh; omega

theorem tendsto_bh : Tendsto bh atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [tendsto_bsize.eventually_ge_atTop (2 * M)] with n hn
  unfold bh; omega

/-- `(bh n) ^ a / n → 0` for `a ≤ 100`. -/
theorem bh_pow (a : ℕ) (ha : a ≤ 100) : Tendsto (fun n => (bh n : ℝ) ^ a / n) atTop (𝓝 0) := by
  have key : Tendsto (fun n : ℕ => (2 : ℝ) ^ a * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul
      ((2 : ℝ) ^ a)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ key
  filter_upwards [tendsto_bsize.eventually_ge_atTop 4, eventually_ge_atTop 1] with n hb hn
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have le : (bh n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 200) := by
    have h1 : bh n ≤ 2 * bsize n := by unfold bh; omega
    have h2 : (bsize n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (by positivity)
    have h3 : (bh n : ℝ) ≤ 2 * bsize n := by exact_mod_cast h1
    linarith
  rw [div_le_iff₀ n0]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le a).trans ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.rpow_add n0]
  refine Real.rpow_le_rpow_of_exponent_le nR ?_
  have : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  linarith

/-- The number of Hamiltonian pairs of an `(n - i)`-regular graph, `i ≤ 5 bh`, with an error `ε n` such that
`bh n * ε n → 0`. -/
theorem hp_bounds (av : AvoidH) : ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto (fun n => (bh n : ℝ) * ε n) atTop (𝓝 0) ∧
    Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 10 * bh n ≤ n ∧ ∀ i ≤ 5 * bh n, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - ε n) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + ε n) * Fn n := by
  obtain ⟨C, C0, A, h⟩ := av
  set ε : ℕ → ℝ := fun n => C * (36 * ((bh n : ℝ) ^ 2 / n)) with hε
  have lim : Tendsto (fun n => (bh n : ℝ) * ε n) atTop (𝓝 0) := by
    have t := ((bh_pow 3 (by norm_num)).const_mul 36).const_mul C
    simp only [mul_zero] at t
    exact t.congr fun n => by simp only [hε]; ring
  have lim2 : Tendsto ε atTop (𝓝 0) := by
    have t := ((bh_pow 2 (by norm_num)).const_mul 36).const_mul C
    simpa only [mul_zero, hε] using t
  refine ⟨ε, fun n => by simp only [hε]; positivity, lim, lim2, ?_⟩
  have small : ∀ᶠ n : ℕ in atTop, (((10 : ℕ) + 10 * A : ℕ) : ℝ) * ((bh n : ℝ) ^ 1 / n) ≤ 1 := by
    have t := (bh_pow 1 (by norm_num)).const_mul (((10 : ℕ) + 10 * A : ℕ) : ℝ)
    rw [mul_zero] at t
    exact t.eventually_le_const one_pos
  filter_upwards [small, eventually_ge_atTop 1, tendsto_bh.eventually_ge_atTop 1] with n hs n1 b1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have big : (10 + 10 * A) * bh n ≤ n := by
    rw [pow_one, mul_div_assoc', div_le_one n0] at hs
    exact_mod_cast hs
  have ten : 10 * bh n ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) big
  refine ⟨ten, fun i hi G hG => ?_⟩
  have Ai : A * (i + 1) ≤ n := by
    refine le_trans (Nat.mul_le_mul_left A (by omega : i + 1 ≤ 10 * bh n)) (le_trans (le_of_eq (by ring))
      (le_trans (Nat.mul_le_mul_right (bh n) (by omega : 10 * A ≤ 10 + 10 * A)) big))
  obtain ⟨lo, up⟩ := h n i n1 Ai G hG
  have err : C * ((i : ℝ) * (i + 1)) / n ≤ ε n := by
    simp only [hε]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ n0.le
    have a : (i : ℝ) ≤ 5 * bh n := by exact_mod_cast hi
    have c : (1 : ℝ) ≤ bh n := by exact_mod_cast b1
    have d : (i : ℝ) + 1 ≤ 6 * bh n := by linarith
    have := mul_le_mul a d (by positivity) (by positivity)
    nlinarith
  unfold Fn
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Fn_pos n).le) lo,
    up.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Fn_pos n).le)⟩

/-- The same bounds for the mean. -/
theorem hbar_bounds {ε : ℝ} {i : ℕ} (hi : i ≤ n)
    (h : ∀ G ∈ regs n (n - i), Real.exp (-(2 * i : ℝ) - ε) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + ε) * Fn n) :
    Real.exp (-(2 * i : ℝ) - ε) * Fn n ≤ hbar n (n - i) ∧ hbar n (n - i) ≤ Real.exp (-(2 * i : ℝ) + ε) * Fn n := by
  have c := regs_card_pos (n := n) (Nat.sub_le n i)
  unfold hbar Emu
  constructor
  · rw [le_div_iff₀ c, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun G hG => (h G hG).1
  · rw [div_le_iff₀ c, mul_comm _ ((regs n (n - i)).card : ℝ), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun G hG => (h G hG).2

/-- The product `∏_{i<b} F e^{-4i}`. -/
def Bn (n b : ℕ) : ℝ := ∏ i ∈ range b, Real.exp (-(4 * i : ℝ)) * Fn n

theorem Bn_pos (n b : ℕ) : 0 < Bn n b := prod_pos fun _ _ => mul_pos (Real.exp_pos _) (Fn_pos n)

theorem prod_exp (n b : ℕ) (e : ℝ) : ∏ i ∈ range b, Real.exp (-(4 * i : ℝ) + e) * Fn n =
    Real.exp (b * e) * Bn n b := by
  have h : ∀ i ∈ range b, Real.exp (-(4 * i : ℝ) + e) * Fn n = Real.exp e * (Real.exp (-(4 * i : ℝ)) * Fn n) := by
    intro i _
    rw [Real.exp_add]; ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_const, card_range, ← Real.exp_nat_mul]
  rfl

/-- `N_{2b} P_b` and the number of lists. -/
theorem lists_bounds {ε : ℝ} {b : ℕ} (n2 : 2 ≤ n) (hb : 4 * b ≤ n)
    (h : ∀ i ≤ 2 * b, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - ε) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + ε) * Fn n) :
    (Real.exp (-(b * ε)) * Bn n b ≤ (regs n (2 * b)).card * Ph n b ∧
      ((regs n (2 * b)).card : ℝ) * Ph n b ≤ Real.exp (b * ε) * Bn n b) ∧
      Real.exp (-(b * ε)) * Bn n b ≤ GN n b ∧ GN n b ≤ Real.exp (b * ε) * Bn n b := by
  have low : ∀ c : ℕ, Real.exp (-(c * ε)) * Bn n c = ∏ i ∈ range c, Real.exp (-(4 * i : ℝ) + -ε) * Fn n := by
    intro c
    rw [prod_exp, show (c : ℝ) * -ε = -(c * ε) by ring]
  have each : ∀ i < b, (-(2 * ((2 * i : ℕ) : ℝ))) = -(4 * i : ℝ) := fun i _ => by push_cast; ring
  have yb : ∀ i < b, Real.exp (-(4 * i : ℝ) + -ε) * Fn n ≤ hbar n (n - 2 * i) ∧
      hbar n (n - 2 * i) ≤ Real.exp (-(4 * i : ℝ) + ε) * Fn n := by
    intro i hi
    have := hbar_bounds (n := n) (i := 2 * i) (ε := ε) (by omega) (h (2 * i) (by omega))
    rw [each i hi, sub_eq_add_neg] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [N_Ph n2 b (by omega), low, ← prod_exp]
    constructor
    · exact prod_le_prod₀ (fun i _ => (mul_pos (Real.exp_pos _) (Fn_pos n)).le) fun i hi => (yb i (mem_range.1 hi)).1
    · exact prod_le_prod₀ (fun i hi => le_trans (mul_pos (Real.exp_pos _) (Fn_pos n)).le (yb i (mem_range.1 hi)).1)
        fun i hi => (yb i (mem_range.1 hi)).2
  have main : ∀ c ≤ b, Real.exp (-(c * ε)) * Bn n c ≤ GN n c ∧ GN n c ≤ Real.exp (c * ε) * Bn n c := by
    intro c
    induction c with
    | zero => intro _; simp [GN_zero, Bn]
    | succ c ih =>
      intro hc
      obtain ⟨l, u⟩ := ih (by omega)
      have GN0 : 0 ≤ GN n c := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have step : ∀ K ∈ regs n (2 * c), Real.exp (-(4 * c : ℝ) + -ε) * Fn n ≤ HP Kᶜ ∧
          (HP Kᶜ : ℝ) ≤ Real.exp (-(4 * c : ℝ) + ε) * Fn n := by
        intro K hK
        have := h (2 * c) (by omega) Kᶜ (compl_mem hK)
        rw [each c (by omega), sub_eq_add_neg] at this
        exact this
      have eq : ∀ e : ℝ, Real.exp ((c + 1 : ℕ) * e) * Bn n (c + 1) =
          (Real.exp (c * e) * Bn n c) * (Real.exp (-(4 * c : ℝ) + e) * Fn n) := by
        intro e
        unfold Bn
        rw [prod_range_succ, show (((c + 1 : ℕ)) : ℝ) * e = c * e + e by push_cast; ring, Real.exp_add, Real.exp_add]
        ring
      rw [GN_succ n2 (by omega)]
      have sum : ∀ w : ℝ, (∑ K ∈ regs n (2 * c), (HC c K : ℝ) * w) = GN n c * w := fun w => by
        unfold GN; rw [sum_mul]
      constructor
      · have e := eq (-ε)
        rw [show (((c + 1 : ℕ)) : ℝ) * -ε = -(((c + 1 : ℕ) : ℝ) * ε) by ring, show (c : ℝ) * -ε = -(c * ε) by ring] at e
        rw [e]
        refine (mul_le_mul l le_rfl (mul_pos (Real.exp_pos _) (Fn_pos n)).le GN0).trans ?_
        rw [← sum]
        exact sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (step K hK).1 (Nat.cast_nonneg _)
      · rw [eq ε]
        refine le_trans ?_ (mul_le_mul u le_rfl (mul_pos (Real.exp_pos _) (Fn_pos n)).le
          (mul_pos (Real.exp_pos _) (Bn_pos n c)).le)
        rw [← sum]
        exact sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (step K hK).2 (Nat.cast_nonneg _)
  exact main b le_rfl

end

end HamBip.Low
