module

public import Groups.Sparse.Core

/-!
# `StepSparse`

`n = |J|`, `x = n^(α/3)`, `m = ⌈n / x⌉` groups, of fewer than `t = ⌈8 x⌉` elements, `σ = ⌊n / x³⌋`, `l = ⌈24 / α⌉`, `κ = l²`.
-/

@[expose] public section

namespace Groups.Lists

open Finset Filter
open scoped Topology

/-- `C(N, t) / m^t ≤ (s / m)^t / t!`, for `N ≤ s`. -/
lemma choose_div_le {N t m : ℕ} {s : ℝ} (hN : (N : ℝ) ≤ s) (hm : 0 < m) :
    (N.choose t : ℝ) / (m : ℝ) ^ t ≤ (s / m) ^ t / t.factorial := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have t0 : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have h1 : (N.choose t : ℝ) ≤ (N : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t N
  have h2 : (N : ℝ) ^ t ≤ s ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hN t
  rw [div_pow, div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (h1.trans (div_le_div_of_nonneg_right h2 t0.le)) (by positivity)

/-- The numerical facts for `n` large. -/
structure Num (α : ℝ) (n m t σ l : ℕ) (x : ℝ) : Prop where
  x1 : 1 ≤ x
  xe : x = (n : ℝ) ^ (α / 3)
  n3 : 3 ≤ n
  m0 : 0 < m
  mlo : (n : ℝ) / x ≤ m
  mhi : (m : ℝ) ≤ 2 * (n / x)
  tlo : 8 * x ≤ t
  thi : (t : ℝ) ≤ 9 * x
  shi : (σ : ℝ) ≤ n / x ^ 3
  sdef : σ = ⌊(n : ℝ) ^ (1 - α)⌋₊
  xl : (9 / x) ^ l ≤ 1 / (16 * (n : ℝ) ^ 2)
  xt : (1 / 2 : ℝ) ^ t ≤ 1 / (8 * n)
  sq : 1 ≤ (n : ℝ) / x ^ 2

lemma eventually_num {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : ∀ᶠ n : ℕ in atTop,
    Num α n ⌈(n : ℝ) / (n : ℝ) ^ (α / 3)⌉₊ ⌈8 * (n : ℝ) ^ (α / 3)⌉₊ ⌊(n : ℝ) ^ (1 - α)⌋₊ ⌈24 / α⌉₊ ((n : ℝ) ^ (α / 3)) := by
  have h1 := (isLittleO_log_rpow_atTop (show 0 < α / 3 by positivity)).bound one_pos
  have h2 := tendsto_rpow_atTop (show 0 < α / 6 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    (h2.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 9, eventually_ge_atTop 4] with n hlog hy hn
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  simp only [Function.comp] at hy
  set x : ℝ := (n : ℝ) ^ (α / 3) with hx
  set y : ℝ := (n : ℝ) ^ (α / 6) with hyd
  have x0 : 0 < x := Real.rpow_pos_of_pos n0 _
  have y0 : 0 < y := Real.rpow_pos_of_pos n0 _
  have xy : x = y * y := by rw [hx, hyd, ← Real.rpow_add n0]; congr 1; ring
  have x1 : 1 ≤ x := Real.one_le_rpow n1 (by positivity)
  have lx : Real.log n ≤ x := by
    rwa [Real.norm_of_nonneg (Real.log_nonneg n1), Real.norm_of_nonneg x0.le, one_mul] at hlog
  have x3 : x ^ 3 = (n : ℝ) ^ α := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
  have x2 : x ^ 2 = (n : ℝ) ^ (2 * α / 3) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
  have nx : 1 ≤ (n : ℝ) / x := by
    rw [one_le_div x0]
    calc x ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      _ = n := Real.rpow_one _
  have tl : 8 * x ≤ (⌈8 * x⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨x1, rfl, by omega, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, ?_, tl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · have := (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / x by positivity)).le
    linarith
  · have := (Nat.ceil_lt_add_one (show 0 ≤ 8 * x by positivity)).le
    linarith
  · refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [x3, Real.rpow_sub n0, Real.rpow_one]
  · have h3 : 9 / x ≤ 1 / y := by
      rw [xy, div_le_div_iff₀ (by positivity) y0]
      nlinarith
    have h4 : (n : ℝ) ^ (4 : ℕ) ≤ y ^ ⌈24 / α⌉₊ := by
      rw [hyd, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]
      refine Real.rpow_le_rpow_of_exponent_le n1 ?_
      have := Nat.le_ceil (24 / α)
      rw [div_le_iff₀ hα] at this
      push_cast
      linarith
    refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
    rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ h4)
    have : (16 : ℝ) ≤ n ^ 2 := by nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  · rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h4 : Real.exp (4 * x) ≤ 2 ^ ⌈8 * x⌉₊ := by
      calc Real.exp (4 * x) ≤ Real.exp ((⌈8 * x⌉₊ : ℝ) * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 2) ^ ⌈8 * x⌉₊ := Real.exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h3 _
    refine le_trans ?_ h4
    have h5 : (8 : ℝ) ≤ Real.exp 3 := by
      have h6 := Real.add_one_le_exp (1 : ℝ)
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have := pow_le_pow_left₀ (by norm_num) h6 3
      linarith
    calc 8 * (n : ℝ) ≤ Real.exp 3 * Real.exp (Real.log n) := by
          rw [Real.exp_log n0]; exact mul_le_mul_of_nonneg_right h5 n0.le
      _ = Real.exp (3 + Real.log n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [one_le_div (by positivity), x2]
    calc (n : ℝ) ^ (2 * α / 3) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      _ = n := Real.rpow_one _

section Use

variable {α x : ℝ} {n m t σ l : ℕ}

lemma Num.n0 (N : Num α n m t σ l x) : (0 : ℝ) < n := by have := N.n3; exact_mod_cast (by omega : 0 < n)

/-- The parts are small. -/
lemma Num.first (N : Num α n m t σ l x) {v : ℕ} (hv : v ≤ n) :
    (m : ℝ) * ((v.choose t : ℝ) / (m : ℝ) ^ t) ≤ 1 / 4 := by
  have n0 := N.n0
  have x0 : 0 < x := by linarith [N.x1]
  have m0 : (0 : ℝ) < m := by exact_mod_cast N.m0
  have t0 : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have h1 : (n : ℝ) / m ≤ t / 8 := by
    have h2 : (n : ℝ) / m ≤ x := by
      rw [div_le_iff₀ m0]
      have := N.mlo
      rwa [div_le_iff₀ x0, mul_comm] at this
    have := N.tlo
    linarith
  have h2 : (v.choose t : ℝ) / (m : ℝ) ^ t ≤ (1 / 2) ^ t := by
    refine (choose_div_le (s := n) (by exact_mod_cast hv) N.m0).trans ?_
    calc ((n : ℝ) / m) ^ t / t.factorial ≤ ((t : ℝ) / 8) ^ t / t.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 t) t0.le
      _ = (t : ℝ) ^ t / t.factorial / 8 ^ t := by rw [div_pow]; ring
      _ ≤ Real.exp t / 8 ^ t := div_le_div_of_nonneg_right (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _) (by positivity)
      _ = (Real.exp 1 / 8) ^ t := by rw [div_pow, ← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) t
  have h3 : (m : ℝ) ≤ 2 * n := by
    refine N.mhi.trans ?_
    have := div_le_self n0.le N.x1
    linarith
  calc (m : ℝ) * ((v.choose t : ℝ) / (m : ℝ) ^ t) ≤ 2 * n * (1 / (8 * n)) :=
        mul_le_mul h3 (h2.trans N.xt) (by positivity) (by positivity)
    _ = 1 / 4 := by field_simp; norm_num

/-- The parts meet the given sets in few points. -/
lemma Num.second (N : Num α n m t σ l x) {v k : ℕ} (hv : (v : ℝ) ≤ 9 * (n / x ^ 2)) (hk : (k : ℝ) ≤ 2 * n) :
    (k : ℝ) * (m * ((v.choose l : ℝ) / (m : ℝ) ^ l)) ≤ 1 / 4 := by
  have n0 := N.n0
  have x0 : 0 < x := by linarith [N.x1]
  have m0 : (0 : ℝ) < m := by exact_mod_cast N.m0
  have h1 : 9 * ((n : ℝ) / x ^ 2) / m ≤ 9 / x := by
    rw [div_le_iff₀ m0]
    calc 9 * ((n : ℝ) / x ^ 2) = 9 / x * (n / x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left N.mlo (by positivity)
  have h2 : (v.choose l : ℝ) / (m : ℝ) ^ l ≤ 1 / (16 * (n : ℝ) ^ 2) := by
    refine (choose_div_le hv N.m0).trans ?_
    refine (div_le_self (by positivity) (by exact_mod_cast l.factorial_pos)).trans ?_
    exact (pow_le_pow_left₀ (by positivity) h1 l).trans N.xl
  have h3 : (m : ℝ) ≤ 2 * n := by
    refine N.mhi.trans ?_
    have := div_le_self n0.le N.x1
    linarith
  calc (k : ℝ) * (m * ((v.choose l : ℝ) / (m : ℝ) ^ l)) ≤ 2 * n * (2 * n * (1 / (16 * (n : ℝ) ^ 2))) :=
        mul_le_mul hk (mul_le_mul h3 h2 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = 1 / 4 := by field_simp; norm_num

lemma Num.tsig (N : Num α n m t σ l x) : ((t * σ : ℕ) : ℝ) ≤ 9 * (n / x ^ 2) := by
  have x0 : 0 < x := by linarith [N.x1]
  have n0 := N.n0
  push_cast
  calc (t : ℝ) * σ ≤ 9 * x * (n / x ^ 3) := mul_le_mul N.thi N.shi (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp

end Use

open scoped Classical in
/-- The partition exists. -/
lemma exists_part {α x : ℝ} {n m t σ l : ℕ} (N : Num α n m t σ l x) {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
    [DecidableEq X] {sg : J × X → ℤ} (hJ : Fintype.card J = n) (hX : Fintype.card X ≤ n) (hsg : Signs sg ((n : ℝ) ^ (1 - α)))
    (l1 : 1 ≤ l) : ∃ (h : J → Fin m) (f : X → Fin m), Part sg h f t σ (l * l) := by
  have n0 := N.n0
  have x0 : 0 < x := by linarith [N.x1]
  have row : ∀ i, (univ.filter fun x => sg (i, x) ≠ 0).card ≤ σ := fun i => by
    rw [N.sdef]; exact Nat.le_floor (by convert hsg.row i)
  have col : ∀ x, (univ.filter fun i => sg (i, x) ≠ 0).card ≤ σ := fun x => by
    rw [N.sdef]; exact Nat.le_floor (by convert hsg.col x)
  have sv : (σ : ℝ) ≤ 9 * (n / x ^ 2) := by
    refine N.shi.trans ?_
    have h1 : (n : ℝ) / x ^ 3 ≤ n / x ^ 2 :=
      div_le_div_of_nonneg_left n0.le (by positivity) (pow_le_pow_right₀ N.x1 (by norm_num))
    have : 0 ≤ (n : ℝ) / x ^ 2 := by positivity
    linarith
  obtain ⟨f, f1, f2⟩ := exists_split (V := X) (m := m) (t := t) (l := l) (univ : Finset J)
    (fun i => univ.filter fun x => sg (i, x) ≠ 0) N.m0 (fun i _ => row i) (by
      rw [card_univ, hJ]
      have h1 := N.first hX
      have h2 := N.second (k := n) sv (by linarith)
      linarith)
  have mhi : (m : ℝ) ≤ 2 * n := by
    refine N.mhi.trans ?_
    have := div_le_self n0.le N.x1
    linarith
  obtain ⟨h, h1, h2⟩ := exists_split (V := J) (m := m) (t := t) (l := l) (univ : Finset (Fin m))
    (fun b => univ.filter fun i => ∃ x, sg (i, x) ≠ 0 ∧ f x = b) (σ := t * σ) N.m0 (fun b _ => by
      have : (univ.filter fun i => ∃ x, sg (i, x) ≠ 0 ∧ f x = b) ⊆ (univ.filter fun x => f x = b).biUnion fun x =>
          univ.filter fun i => sg (i, x) ≠ 0 := by
        intro i hi
        obtain ⟨x, h1, h2⟩ := (mem_filter.1 hi).2
        exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩⟩
      exact (card_le_card this).trans ((card_biUnion_le_card_mul _ _ σ fun x _ => col x).trans
        (Nat.mul_le_mul_right _ (f1 b).le))) (by
      rw [card_univ, Fintype.card_fin]
      have h1 := N.first hJ.le
      have h2 := N.second (k := m) N.tsig mhi
      linarith)
  refine ⟨h, f, fun a => (h1 a).le, fun b => (f1 b).le, row, col, fun a b => ?_, ?_, Nat.one_le_iff_ne_zero.2 (by positivity)⟩
  · have : (univ.filter fun p : J × X => sg p ≠ 0 ∧ h p.1 = a ∧ f p.2 = b) ⊆
        ((univ.filter fun i => ∃ x, sg (i, x) ≠ 0 ∧ f x = b).filter fun i => h i = a).biUnion fun i =>
          ((univ.filter fun x => sg (i, x) ≠ 0).filter fun x => f x = b).image fun x => (i, x) := by
      rintro ⟨i, x⟩ hp
      obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 hp
      exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, x, h3, h5⟩, h4⟩,
        mem_image.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h3⟩, h5⟩, rfl⟩⟩
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ l fun i _ => ?_).trans
      (Nat.mul_le_mul_right _ (h2 b (mem_univ _) a).le))
    exact card_image_le.trans (f2 i (mem_univ _) b).le
  · have := N.tlo
    have h3 : (1 : ℝ) ≤ t := by linarith [N.x1]
    exact_mod_cast h3

theorem stepSparse : StepSparse := by
  intro dl α hα hα1
  obtain ⟨C, C0, hC⟩ := sparse_core dl
  set l : ℕ := ⌈24 / α⌉₊ with hl
  have l1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  set κ : ℕ := l * l with hκ
  have κ1 : (1 : ℝ) ≤ κ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_pos l1 l1).ne'
  set c1 : ℝ := (9 + κ) * 10 * κ + 2 * κ with hc1
  have c10 : 1 ≤ c1 := by rw [hc1]; nlinarith
  set c2 : ℝ := Real.log (4 * c1) + 1 with hc2
  have c21 : 1 ≤ c2 := by
    have : 0 ≤ Real.log (4 * c1) := Real.log_nonneg (by linarith)
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_num hα hα1)
  refine ⟨C * (1 + c1 * c2 + 2 * κ * c1 * c2 ^ 2), n₀, ?_⟩
  intro J X _ _ _ _ sg hn hXJ _ hsg
  have N := hn₀ _ hn
  set n : ℕ := Fintype.card J with hnJ
  rw [← hl] at N
  set x : ℝ := (n : ℝ) ^ (α / 3) with hx
  set m : ℕ := ⌈(n : ℝ) / x⌉₊
  set t : ℕ := ⌈8 * x⌉₊
  set σ : ℕ := ⌊(n : ℝ) ^ (1 - α)⌋₊
  obtain ⟨h, f, p⟩ := exists_part N rfl hXJ hsg l1
  have n0 := N.n0
  have x0 : 0 < x := by linarith [N.x1]
  have lg : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast N.n3
    linarith [Real.exp_one_lt_d9]
  set Z : ℕ := (t + κ) * (t * σ + 1) * κ + m * κ with hZ
  have nx0 : 0 < (n : ℝ) / x := by positivity
  have ZU : (Z : ℝ) ≤ c1 * (n / x) := by
    have h1 : (t : ℝ) + κ ≤ (9 + κ) * x := by
      have := N.thi
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ κ by linarith) N.x1
      linarith
    have h2 : (t : ℝ) * σ + 1 ≤ 10 * (n / x ^ 2) := by
      have h3 := N.tsig
      push_cast at h3
      have := N.sq
      linarith
    have h3 : ((t : ℝ) + κ) * (t * σ + 1) ≤ (9 + κ) * x * (10 * (n / x ^ 2)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (9 + (κ : ℝ)) * x * (10 * (n / x ^ 2)) = (9 + κ) * 10 * (n / x) := by field_simp
    rw [h4] at h3
    have h5 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ κ by linarith)
    have h6 := mul_le_mul_of_nonneg_right N.mhi (show (0 : ℝ) ≤ κ by linarith)
    rw [hZ, hc1]
    push_cast
    linarith
  have Z1 : (1 : ℝ) ≤ Z := by
    have h1 : 1 ≤ (t + κ) * (t * σ + 1) * κ :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_pos (Nat.mul_pos (by have := p.t1; omega) (Nat.succ_pos _)) p.κ1).ne'
    exact_mod_cast (by omega : 1 ≤ Z)
  set μ : ℝ := c2 * Real.log n with hμ
  have μ1 : 1 ≤ μ := by rw [hμ]; nlinarith
  have hlog : Real.log (4 * Z) ≤ μ := by
    have h1 : 4 * (Z : ℝ) ≤ 4 * c1 * n := by
      have := div_le_self n0.le N.x1
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ c1 by linarith)
      linarith
    refine (Real.log_le_log (by linarith) h1).trans ?_
    rw [Real.log_mul (by linarith) n0.ne', hμ, hc2]
    have : 0 ≤ Real.log (4 * c1) := Real.log_nonneg (by linarith)
    nlinarith
  obtain ⟨L, g1, g2, g3⟩ := hC J X m κ t σ Z sg h f μ p hsg.val μ1 rfl hlog
  -- the two bounds
  have eL : Lr α n = (n : ℝ) / x * Real.log n ^ 2 := by
    unfold Lr
    rw [Real.rpow_sub n0, Real.rpow_one]
  have b0 : 0 ≤ c1 * c2 := by positivity
  have b1 : 0 ≤ 2 * κ * c1 * c2 ^ 2 := by positivity
  have L0 : 0 ≤ Lr α n := by rw [eL]; positivity
  have B1 : C * (Z * μ) ≤ C * (1 + c1 * c2 + 2 * κ * c1 * c2 ^ 2) * Lr α n := by
    have h1 : (Z : ℝ) * μ ≤ c1 * c2 * Lr α n := by
      calc (Z : ℝ) * μ ≤ c1 * (n / x) * (c2 * Real.log n ^ 2) := by
            refine mul_le_mul ZU ?_ (by linarith) (by positivity)
            rw [hμ]
            exact mul_le_mul_of_nonneg_left (le_self_pow₀ lg two_ne_zero) (by linarith)
        _ = c1 * c2 * Lr α n := by rw [eL]; ring
    have h2 := mul_nonneg b1 L0
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    linarith
  have B0 : C ≤ C * (1 + c1 * c2 + 2 * κ * c1 * c2 ^ 2) := le_mul_of_one_le_right C0 (by linarith)
  have B2 : C * (m * κ * Z * μ ^ 2) ≤ C * (1 + c1 * c2 + 2 * κ * c1 * c2 ^ 2) *
      ((n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2) := by
    have e : (n : ℝ) ^ (2 - 2 * α / 3) = n / x * (n / x) := by
      have h1 : (n : ℝ) / x = (n : ℝ) ^ (1 - α / 3) := by rw [Real.rpow_sub n0, Real.rpow_one]
      rw [h1, ← Real.rpow_add n0]; congr 1; ring
    have h1 : (m : ℝ) * κ * Z * μ ^ 2 ≤ 2 * κ * c1 * c2 ^ 2 * ((n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2) := by
      calc (m : ℝ) * κ * Z * μ ^ 2 ≤ 2 * (n / x) * κ * (c1 * (n / x)) * μ ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right N.mhi (by linarith)) ZU
              (Nat.cast_nonneg _) (by positivity)) (sq_nonneg _)
        _ = _ := by rw [e, hμ]; ring
    have h2 : 0 ≤ (n : ℝ) ^ (2 - 2 * α / 3) * Real.log n ^ 2 := by positivity
    have h3 := mul_nonneg b0 h2
    rw [mul_assoc C (1 + c1 * c2 + 2 * κ * c1 * c2 ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ C0
    linarith
  refine ⟨L.F, L.Y, L.fF, L.fY, L.dF, L.dY, L.l, L.ok, fun D hD hz => ?_, g2, fun q => ?_, fun a => ?_, fun s => ?_,
    g3.card.trans B2⟩
  · obtain ⟨S, h1, h2, h3, -⟩ := g1 D hD hz
    exact ⟨S, h1, h2, h3⟩
  · refine le_trans ?_ B0
    obtain ⟨a | a, b | b⟩ := q
    exacts [g3.uses0 a b, g3.usesC _ b, g3.usesR a _, g3.usesR a _]
  · refine le_trans ?_ B1
    rcases a with a | a
    exacts [g3.row0 a, g3.rowf a]
  · refine le_trans ?_ B1
    rcases s with a | a
    exacts [g3.col0 a, g3.colf a]

end Groups.Lists
