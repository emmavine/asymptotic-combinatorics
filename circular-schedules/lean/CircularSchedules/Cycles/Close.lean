module

public import CircularSchedules.Cycles.Attach

/-! # Closing a cycle -/

@[expose] public section

namespace CircularSchedules.Cycles
open Finset Equiv Schedules Sequential Filter CircularSchedules.Seq Kernel
open scoped Classical Topology

noncomputable section

lemma exists_small {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (1 + δ) ^ 5 + δ ≤ (1 + ε) * (1 - δ) ^ 2 := by
  refine ⟨min (1 / 10) (ε / (10 + 2 * ε)), by positivity, min_le_left _ _, ?_⟩
  have h1 := min_le_left (1 / 10 : ℝ) (ε / (10 + 2 * ε))
  have h2 := min_le_right (1 / 10 : ℝ) (ε / (10 + 2 * ε))
  have h3 : 0 < min (1 / 10 : ℝ) (ε / (10 + 2 * ε)) := by positivity
  rw [le_div_iff₀ (by positivity)] at h2
  set δ := min (1 / 10 : ℝ) (ε / (10 + 2 * ε))
  have p5 : (1 + δ) ^ 5 + δ ≤ 1 + 8 * δ := by
    have a2 : δ ^ 2 ≤ δ * (1 / 10) := by nlinarith
    have a3 : δ ^ 3 ≤ δ * (1 / 100) := by nlinarith [mul_nonneg h3.le h3.le]
    have a4 : δ ^ 4 ≤ δ * (1 / 1000) := by nlinarith [pow_nonneg h3.le 3]
    have a5 : δ ^ 5 ≤ δ * (1 / 10000) := by nlinarith [pow_nonneg h3.le 4]
    have : (1 + δ) ^ 5 = 1 + 5 * δ + 10 * δ ^ 2 + 10 * δ ^ 3 + 5 * δ ^ 4 + δ ^ 5 := by ring
    rw [this]; linarith
  have p2 : (1 + ε) * (1 - 2 * δ) ≤ (1 + ε) * (1 - δ) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith [sq_nonneg δ]
  nlinarith

lemma p0_tendsto : Tendsto p0 atTop (𝓝 0) := by
  have cast : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  exact (Real.tendsto_sqrt_atTop.comp cast).const_div_atTop c

lemma p0_sq {n : ℕ} (hn : 1 ≤ n) : p0 n ^ 2 * (2 * n) = c ^ 2 := by
  have n0 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  unfold p0
  rw [div_pow, Real.sq_sqrt n0.le]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast; field_simp

/-- The arithmetic of `close`. -/
lemma num_close {δ e₀ p P E O n cc A B : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 10) (e0 : 0 < e₀) (e1 : e₀ ≤ 1) (pos : 0 < p) (pq : 0 < P)
    (g5 : P ≤ (1 + δ) * (e₀ * p)) (E0 : 0 < E) (O0 : 0 < O) (n0 : 0 < n) (c0 : 0 < cc) {z : ℝ} (zE : z = O * E)
    (g6 : p ≤ (δ * E * e₀ * cc ^ 2 / 16) ^ 2 / 2) (b4 : p ^ 2 * (2 * n) = cc ^ 2) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (cA : A ≤ (1 + δ) ^ 2 * (p * z)) (cB : B ≤ (1 + δ) ^ 2 * (p * z)) :
    P * (A * B) + 2 * Real.sqrt P / n * O * (Real.sqrt A * Real.sqrt B) ≤ ((1 + δ) ^ 5 + δ) * (e₀ * p ^ 3 * z ^ 2) := by
  have Z0 : 0 < z := by rw [zE]; positivity
  generalize hs : (1 + δ) ^ 2 * (p * z) = s at cA cB
  have s0 : 0 < s := by rw [← hs]; positivity
  have sq1 : Real.sqrt A * Real.sqrt B ≤ s := by
    calc _ ≤ Real.sqrt s * Real.sqrt s := mul_le_mul (Real.sqrt_le_sqrt cA) (Real.sqrt_le_sqrt cB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = s := Real.mul_self_sqrt s0.le
  have main1 : P * (A * B) ≤ (1 + δ) ^ 5 * (e₀ * p ^ 3 * z ^ 2) := by
    calc _ ≤ ((1 + δ) * (e₀ * p)) * (s * s) := mul_le_mul g5 (mul_le_mul cA cB B0 s0.le) (by positivity) (by positivity)
      _ = _ := by rw [← hs]; ring
  have b1 : P ≤ 2 * p := by
    have : (1 + δ) * e₀ ≤ 2 := by nlinarith
    calc _ ≤ _ := g5
      _ = ((1 + δ) * e₀) * p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this pos.le
  have b2 : Real.sqrt P ≤ δ * E * e₀ * cc ^ 2 / 16 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have b3 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
  have w0 : 0 ≤ δ * (e₀ * p ^ 3 * z ^ 2) := by positivity
  have main2 : 2 * Real.sqrt P / n * O * (Real.sqrt A * Real.sqrt B) ≤ δ * (e₀ * p ^ 3 * z ^ 2) := by
    calc _ ≤ 2 * (δ * E * e₀ * cc ^ 2 / 16) / n * O * s := by
          refine mul_le_mul ?_ sq1 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) n0.le) O0.le
      _ = (1 + δ) ^ 2 * (δ * (e₀ * p ^ 3 * (z * (O * E)))) / 4 := by rw [← hs, ← b4]; field_simp; ring
      _ = (1 + δ) ^ 2 * (δ * (e₀ * p ^ 3 * z ^ 2)) / 4 := by rw [← zE]; ring
      _ ≤ 2 * (δ * (e₀ * p ^ 3 * z ^ 2)) / 4 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b3 w0) (by norm_num)
      _ ≤ _ := by linarith
  calc _ ≤ _ := add_le_add main1 main2
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Closing a cycle.** Two new rounds, each attached to a given one, and compatible with each other. -/
theorem close (H : OneStep) (Hp : PpLimit) (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R : (Fin r → Perm (Fin (2 * n))) → Prop) (i i' : Fin r),
      (((tuples (2 * n) (r + 1 + 1)).filter fun σ =>
        R (Fin.init (α := fun _ => Perm (Fin (2 * n))) (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ)) ∧
        con (σ i.castSucc.castSucc) (σ (Fin.last r).castSucc) ∧ con (σ i'.castSucc.castSucc) (σ (Fin.last (r + 1))) ∧
        con (σ (Fin.last r).castSucc) (σ (Fin.last (r + 1)))).card : ℝ) * (tuples (2 * n) r).card ≤
      (1 + ε) * p0 n ^ 3 * ((tuples (2 * n) r).filter R).card * (tuples (2 * n) (r + 1 + 1)).card := by
  obtain ⟨δ, δ0, δ1, hδ⟩ := exists_small hε
  set e₀ := Real.exp (-(1 / 2)) with he₀
  have e0 : 0 < e₀ := Real.exp_pos _
  set E := e₀ ^ r with hE
  have E0 : 0 < E := by positivity
  obtain ⟨n₁, h1⟩ := oneStep_fixed H r δ0
  obtain ⟨n₂, h2⟩ := nxt_asym r δ0
  obtain ⟨n₃, h3⟩ := tuples_ge r δ0
  obtain ⟨n₄, h4⟩ := tuples_ge (r + 1) δ0
  obtain ⟨n₅, h5⟩ := pp_le Hp δ0
  -- the error of `closing` is negligible
  obtain ⟨n₆, h6⟩ := eventually_atTop.1 (p0_tendsto.eventually (ge_mem_nhds (by have := c_pos; positivity :
    0 < (δ * E * e₀ * c ^ 2 / 16) ^ 2 / 2)))
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ n₆)))), fun n hn R i i' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hn
  have g1 := h1 n m1
  obtain ⟨big, g2⟩ := h2 n m2
  have g3 := h3 n m3
  have g4 := h4 n m4
  have g5 := h5 n m5
  have g6 := h6 n m6
  have pos := p0_pos (n := n) (by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have O0 : (0 : ℝ) < (Om0 n).card := by exact_mod_cast Om0_pos big
  have pq := pp_pos (n := n) (card_pos.1 (Om0_pos big))
  set z := Z n r with hz
  have zE : z = (Om0 n).card * E := rfl
  have Z0 : 0 < z := by rw [zE]; positivity
  -- one configuration of the first `r` rounds
  have each : ∀ ρ ∈ tuples (2 * n) r, (∑ a ∈ nxt ρ, ∑ b ∈ nxt (Fin.snoc (α := fun _ => Perm (Fin (2 * n))) ρ a),
      if con (ρ i) a ∧ con (ρ i') b ∧ con a b then (1 : ℝ) else 0) ≤ ((1 + δ) ^ 5 + δ) * (e₀ * p0 n ^ 3 * z ^ 2) := by
    intro ρ hρ
    have sρ := (mem_filter.1 hρ).2
    have sz : ∀ j, (((nxt ρ).filter fun a => con (ρ j) a).card : ℝ) ≤ (1 + δ) ^ 2 * (p0 n * z) := by
      intro j
      have a1 := (abs_le.1 (g1 ρ sρ j)).2
      have a2 := (abs_le.1 (g2 ρ sρ)).2
      have a3 : p0 n * (nxt ρ).card ≤ p0 n * ((1 + δ) * z) := mul_le_mul_of_nonneg_left (by linarith) pos.le
      calc _ ≤ (1 + δ) * (p0 n * (nxt ρ).card) := by linarith
        _ ≤ (1 + δ) * (p0 n * ((1 + δ) * z)) := mul_le_mul_of_nonneg_left a3 (by linarith)
        _ = _ := by ring
    set A := (nxt ρ).filter fun a => con (ρ i) a
    set B := (nxt ρ).filter fun a => con (ρ i') a
    have sub : ∀ j, ((nxt ρ).filter fun a => con (ρ j) a) ⊆ Om0 n := fun j a ha =>
      mem_Om0.2 (mem_nxt.1 (mem_filter.1 ha).1).1
    let f : Perm (Fin (2 * n)) → ℝ := fun a => if a ∈ A then 1 else 0
    let g : Perm (Fin (2 * n)) → ℝ := fun a => if a ∈ B then 1 else 0
    have ind : ∀ C ⊆ Om0 n, ∑ a ∈ Om0 n, (if a ∈ C then (1 : ℝ) else 0) ^ 2 = C.card ∧
        ∑ a ∈ Om0 n, (if a ∈ C then (1 : ℝ) else 0) = C.card := by
      intro C hC
      have : ∑ a ∈ Om0 n, (if a ∈ C then (1 : ℝ) else 0) = C.card := by
        rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 hC]
      refine ⟨?_, this⟩
      rw [← this]; exact sum_congr rfl fun a _ => by split_ifs <;> norm_num
    have cl := closing (n := n) (by omega) f g
    rw [(ind A (sub i)).1, (ind B (sub i')).1] at cl
    have split : ∑ σ ∈ Om0 n, ∑ τ ∈ Om0 n, (kk σ τ - pp n) * f σ * g τ =
        ∑ σ ∈ Om0 n, ∑ τ ∈ Om0 n, kk σ τ * f σ * g τ - pp n * (A.card * B.card) := by
      rw [← (ind A (sub i)).2, ← (ind B (sub i')).2, sum_mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun τ _ => by simp only [f, g]; ring
    rw [split] at cl
    have up := (abs_le.1 cl).2
    have left : (∑ a ∈ nxt ρ, ∑ b ∈ nxt (Fin.snoc (α := fun _ => Perm (Fin (2 * n))) ρ a),
        if con (ρ i) a ∧ con (ρ i') b ∧ con a b then (1 : ℝ) else 0) ≤ ∑ σ ∈ Om0 n, ∑ τ ∈ Om0 n, kk σ τ * f σ * g τ := by
      have nn : ∀ σ τ, 0 ≤ kk σ τ * f σ * g τ := fun σ τ => by
        simp only [kk, f, g]; split_ifs <;> norm_num
      have s1 : nxt ρ ⊆ Om0 n := fun a ha => mem_Om0.2 (mem_nxt.1 ha).1
      refine le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset_of_nonneg s1 fun a _ _ => sum_nonneg fun b _ => nn a b)
      have s2 : nxt (Fin.snoc (α := fun _ => Perm (Fin (2 * n))) ρ a) ⊆ nxt ρ := fun b hb => by
        obtain ⟨b1, b2⟩ := mem_nxt.1 hb
        exact mem_nxt.2 ⟨b1, fun j v => by simpa using b2 j.castSucc v⟩
      refine le_trans (sum_le_sum fun b hb => ?_) (sum_le_sum_of_subset_of_nonneg (s2.trans s1) fun b _ _ => nn a b)
      split_ifs with q
      · have m1 : a ∈ A := mem_filter.2 ⟨ha, q.1⟩
        have m2 : b ∈ B := mem_filter.2 ⟨s2 hb, q.2.1⟩
        simp only [kk, f, g, if_pos m1, if_pos m2, if_pos q.2.2]; norm_num
      · exact nn a b
    refine left.trans ?_
    have fin := num_close (z := z) (E := E) (O := (Om0 n).card) (n := n) (cc := c) δ0 δ1 e0 (by rw [he₀]; exact Real.exp_le_one_iff.2 (by norm_num)) pos pq g5 E0 O0 n0 c_pos zE
      g6 (p0_sq (n := n) (by omega)) (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card) (sz i) (sz i')
    exact (sub_le_iff_le_add'.1 up).trans fin
  set t : ℝ := ((tuples (2 * n) r).card : ℝ)
  have t0 : 0 ≤ t := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ ((tuples (2 * n) r).filter R).card := Nat.cast_nonneg _
  have key : (((tuples (2 * n) (r + 1 + 1)).filter fun σ =>
        R (Fin.init (α := fun _ => Perm (Fin (2 * n))) (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ)) ∧
        con (σ i.castSucc.castSucc) (σ (Fin.last r).castSucc) ∧ con (σ i'.castSucc.castSucc) (σ (Fin.last (r + 1))) ∧
        con (σ (Fin.last r).castSucc) (σ (Fin.last (r + 1)))).card : ℝ) ≤
      ((tuples (2 * n) r).filter R).card * (((1 + δ) ^ 5 + δ) * (e₀ * p0 n ^ 3 * z ^ 2)) := by
    rw [card_filter, Nat.cast_sum, sum_congr rfl fun σ _ => Nat.cast_ite _ _ _, sum_tuples_succ, sum_tuples_succ]
    calc _ ≤ ∑ ρ ∈ tuples (2 * n) r, if R ρ then ((1 + δ) ^ 5 + δ) * (e₀ * p0 n ^ 3 * z ^ 2) else 0 := sum_le_sum fun ρ hρ => by
          simp only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
          by_cases hR : R ρ
          · rw [if_pos hR]
            refine le_trans (le_of_eq ?_) (each ρ hρ)
            simp only [hR, true_and, Nat.cast_one, Nat.cast_zero]
          · rw [if_neg hR]; simp [hR]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
  have low : (1 - δ) ^ 2 * (e₀ * z ^ 2) * t ≤ (tuples (2 * n) (r + 1 + 1)).card := by
    refine le_trans ?_ g4
    rw [Z_succ]
    calc _ = (1 - δ) * (z * e₀) * ((1 - δ) * z * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g3 (mul_nonneg (by linarith) (by positivity))
  calc _ ≤ ((tuples (2 * n) r).filter R).card * (((1 + δ) ^ 5 + δ) * (e₀ * p0 n ^ 3 * z ^ 2)) * t := mul_le_mul_of_nonneg_right key t0
    _ = ((1 + δ) ^ 5 + δ) * (((tuples (2 * n) r).filter R).card * p0 n ^ 3 * (e₀ * z ^ 2) * t) := by ring
    _ ≤ ((1 + ε) * (1 - δ) ^ 2) * (((tuples (2 * n) r).filter R).card * p0 n ^ 3 * (e₀ * z ^ 2) * t) :=
        mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = (1 + ε) * p0 n ^ 3 * ((tuples (2 * n) r).filter R).card * ((1 - δ) ^ 2 * (e₀ * z ^ 2) * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

/-- Consecutive rounds are compatible. -/
def Path {N m : ℕ} (σ : Fin m → Perm (Fin N)) : Prop := ∀ i j : Fin m, (j : ℕ) = i + 1 → con (σ i) (σ j)

/-- Paths of `m + 1` rounds. -/
theorem path_count (H : OneStep) (m : ℕ) : ∀ {ε : ℝ}, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (((tuples (2 * n) (m + 1)).filter Path).card : ℝ) ≤ (1 + ε) * p0 n ^ m * (tuples (2 * n) (m + 1)).card := by
  induction m with
  | zero =>
    intro ε hε
    refine ⟨0, fun n _ => ?_⟩
    have h1 : (((tuples (2 * n) (0 + 1)).filter Path).card : ℝ) ≤ (tuples (2 * n) (0 + 1)).card := by
      exact_mod_cast card_filter_le _ _
    have : (0 : ℝ) ≤ (tuples (2 * n) (0 + 1)).card := Nat.cast_nonneg _
    rw [pow_zero, mul_one]; nlinarith
  | succ m ih =>
    intro ε hε
    obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * (1 + δ) ≤ 1 + ε := by
      refine ⟨min 1 (ε / 3), by positivity, ?_⟩
      have h1 := min_le_left (1 : ℝ) (ε / 3)
      have h2 := min_le_right (1 : ℝ) (ε / 3)
      have h3 : 0 < min (1 : ℝ) (ε / 3) := by positivity
      nlinarith
    obtain ⟨n₁, h1⟩ := ih δ0
    obtain ⟨n₂, h2⟩ := attach H (m + 1) δ0
    obtain ⟨n₃, h3⟩ := tuples_ge m (ε := 1 / 2) (by norm_num)
    refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
    have a1 := h1 n ((le_max_left _ _).trans hn)
    have a2 := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) Path (Fin.last m)
    have n1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have pos := p0_pos n1
    have sub : ((tuples (2 * n) (m + 1 + 1)).filter Path).card ≤ ((tuples (2 * n) (m + 1 + 1)).filter fun σ =>
        Path (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ) ∧ con (σ (Fin.last m).castSucc) (σ (Fin.last (m + 1)))).card := by
      refine card_le_card fun σ hσ => ?_
      obtain ⟨b1, b2⟩ := mem_filter.1 hσ
      exact mem_filter.2 ⟨b1, fun i j hij => b2 i.castSucc j.castSucc (by simpa using hij), b2 _ _ (by simp)⟩
    have sub' : (((tuples (2 * n) (m + 1 + 1)).filter Path).card : ℝ) ≤ _ := Nat.cast_le.2 sub
    set t : ℝ := ((tuples (2 * n) (m + 1)).card : ℝ) with ht
    rcases (Nat.cast_nonneg (tuples (2 * n) (m + 1)).card : (0 : ℝ) ≤ _).eq_or_lt with z | tp
    · -- no tuple at all
      have e1 : tuples (2 * n) (m + 1) = ∅ := card_eq_zero.1 (by exact_mod_cast z.symm)
      have e2 : ((tuples (2 * n) (m + 1 + 1)).card : ℝ) = 0 := by rw [card_tuples_succ, e1, sum_empty]
      have e3 : (((tuples (2 * n) (m + 1 + 1)).filter Path).card : ℝ) ≤ (tuples (2 * n) (m + 1 + 1)).card := by
        exact_mod_cast card_filter_le _ _
      rw [e2] at e3 ⊢; simpa using e3
    · refine le_of_mul_le_mul_right ?_ tp
      have T0 : (0 : ℝ) ≤ (tuples (2 * n) (m + 1 + 1)).card := Nat.cast_nonneg _
      calc _ ≤ _ := mul_le_mul_of_nonneg_right sub' tp.le
        _ ≤ _ := a2
        _ ≤ (1 + δ) * p0 n * ((1 + δ) * p0 n ^ m * t) * (tuples (2 * n) (m + 1 + 1)).card := by gcongr
        _ = ((1 + δ) * (1 + δ)) * (p0 n ^ (m + 1) * (tuples (2 * n) (m + 1 + 1)).card * t) := by ring
        _ ≤ (1 + ε) * (p0 n ^ (m + 1) * (tuples (2 * n) (m + 1 + 1)).card * t) := mul_le_mul_of_nonneg_right hδ (by positivity)
        _ = _ := by ring

/-- Cycles of `m + 3` rounds. -/
def Cyc {N m : ℕ} (σ : Fin (m + 1 + 1 + 1) → Perm (Fin N)) : Prop := Path σ ∧ con (σ 0) (σ (Fin.last _))

/-- **Cycles of any fixed length at least three.** -/
theorem cycle_count (H : OneStep) (Hp : PpLimit) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (((tuples (2 * n) (m + 1 + 1 + 1)).filter Cyc).card : ℝ) ≤ (1 + ε) * p0 n ^ (m + 3) * (tuples (2 * n) (m + 1 + 1 + 1)).card := by
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * (1 + δ) ≤ 1 + ε := by
    refine ⟨min 1 (ε / 3), by positivity, ?_⟩
    have h1 := min_le_left (1 : ℝ) (ε / 3)
    have h2 := min_le_right (1 : ℝ) (ε / 3)
    have h3 : 0 < min (1 : ℝ) (ε / 3) := by positivity
    nlinarith
  obtain ⟨n₁, h1⟩ := path_count H m δ0
  obtain ⟨n₂, h2⟩ := close H Hp (m + 1) δ0
  refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
  have a1 := h1 n ((le_max_left _ _).trans hn)
  have a2 := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) Path (Fin.last m) 0
  have pos := p0_pos (n := n) ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have sub : ((tuples (2 * n) (m + 1 + 1 + 1)).filter Cyc).card ≤ _ := card_le_card (t := (tuples (2 * n) (m + 1 + 1 + 1)).filter fun σ =>
        Path (Fin.init (α := fun _ => Perm (Fin (2 * n))) (Fin.init (α := fun _ => Perm (Fin (2 * n))) σ)) ∧
        con (σ (Fin.last m).castSucc.castSucc) (σ (Fin.last (m + 1)).castSucc) ∧
        con (σ (0 : Fin (m + 1)).castSucc.castSucc) (σ (Fin.last (m + 1 + 1))) ∧
        con (σ (Fin.last (m + 1)).castSucc) (σ (Fin.last (m + 1 + 1)))) fun σ hσ => by
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨b1, fun i j hij => b2 i.castSucc.castSucc j.castSucc.castSucc (by simpa using hij), b2 _ _ (by simp),
      b3, b2 _ _ (by simp)⟩
  have sub' := (Nat.cast_le (α := ℝ)).2 sub
  set t : ℝ := ((tuples (2 * n) (m + 1)).card : ℝ) with ht
  rcases (Nat.cast_nonneg (tuples (2 * n) (m + 1)).card : (0 : ℝ) ≤ _).eq_or_lt with z | tp
  · have e1 : tuples (2 * n) (m + 1) = ∅ := card_eq_zero.1 (by exact_mod_cast z.symm)
    have e2 : tuples (2 * n) (m + 1 + 1) = ∅ := card_eq_zero.1 (by
      have : ((tuples (2 * n) (m + 1 + 1)).card : ℝ) = 0 := by rw [card_tuples_succ, e1, sum_empty]
      exact_mod_cast this)
    have e3 : ((tuples (2 * n) (m + 1 + 1 + 1)).card : ℝ) = 0 := by rw [card_tuples_succ, e2, sum_empty]
    have e4 : (((tuples (2 * n) (m + 1 + 1 + 1)).filter Cyc).card : ℝ) ≤ (tuples (2 * n) (m + 1 + 1 + 1)).card := by
      exact_mod_cast card_filter_le _ _
    rw [e3] at e4 ⊢; simpa using e4
  · refine le_of_mul_le_mul_right ?_ tp
    have T0 : (0 : ℝ) ≤ (tuples (2 * n) (m + 1 + 1 + 1)).card := Nat.cast_nonneg _
    calc _ ≤ _ := mul_le_mul_of_nonneg_right sub' tp.le
      _ ≤ _ := a2
      _ ≤ (1 + δ) * p0 n ^ 3 * ((1 + δ) * p0 n ^ m * t) * (tuples (2 * n) (m + 1 + 1 + 1)).card := by gcongr
      _ = ((1 + δ) * (1 + δ)) * (p0 n ^ (m + 3) * (tuples (2 * n) (m + 1 + 1 + 1)).card * t) := by ring
      _ ≤ (1 + ε) * (p0 n ^ (m + 3) * (tuples (2 * n) (m + 1 + 1 + 1)).card * t) := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = _ := by ring

end
end CircularSchedules.Cycles
