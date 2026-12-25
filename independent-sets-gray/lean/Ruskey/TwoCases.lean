module

public import Ruskey.Admissible

/-!
# The two admissible matrices

* `balanced_admissible`: two classes of the same size;
* `gapOne_admissible`: a difference of one; a new vertex `none` is joined to `n ^ 7` vertices of the larger class.
-/

@[expose] public section

namespace Ruskey

open Finset Filter Topology Realization

/-! ## Asymptotics -/

lemma tendsto_log_mul_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log n * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp only [Function.comp]
  rw [Real.rpow_neg (Nat.cast_nonneg n)]; rfl

lemma tendsto_rpow_neg_nat {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop

lemma logb_two_mul_pow {n : ℕ} (hn : 0 < n) (C : ℕ) :
    Real.logb 2 (2 * (n : ℝ) ^ C) = 1 + C * (Real.log n / Real.log 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.logb_mul two_ne_zero (pow_ne_zero _ hn0), Real.logb_self_eq_one one_lt_two, Real.logb_pow]
  rfl

lemma threshold {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (C : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    3 * (16 * (2 * (n : ℝ) ^ (-a) * Real.logb 2 (2 * (n : ℝ) ^ C))) + 6 * (n : ℝ) ^ (-7 : ℝ) ≤
      ((n : ℝ) ^ (-(a / 3))) ^ 2 := by
  have h1 := ((tendsto_rpow_neg_nat (by linarith : 0 < a / 3)).const_mul 96).add
    ((tendsto_log_mul_rpow (by linarith : 0 < a / 3)).const_mul (96 * C / Real.log 2))
  have h2 := h1.add ((tendsto_rpow_neg_nat (by linarith : 0 < 7 - 2 * a / 3)).const_mul 6)
  simp only [mul_zero, add_zero] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually_le_const zero_lt_one)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h3 := hN n ((le_max_left _ _).trans hn)
  have hn1 : 0 < n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [logb_two_mul_pow hn1]
  have e1 : ((n : ℝ) ^ (-(a / 3))) ^ 2 = (n : ℝ) ^ (-(2 * a / 3)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
  have e2 : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-(2 * a / 3)) * (n : ℝ) ^ (-(a / 3)) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have e3 : (n : ℝ) ^ (-7 : ℝ) = (n : ℝ) ^ (-(2 * a / 3)) * (n : ℝ) ^ (-(7 - 2 * a / 3)) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [e1, e2, e3]
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hn0.le (-(2 * a / 3)))
  rw [mul_one] at h4
  refine le_of_eq_of_le ?_ h4
  ring

lemma threshold_card {a : ℝ} (ha : 0 < a) : ∃ N : ℕ, ∀ n ≥ N, 2 * (n : ℝ) ^ 7 ≤ (2 : ℝ) ^ ((n : ℝ) ^ a) := by
  have h2 := (tendsto_rpow_neg_nat ha).add ((tendsto_log_mul_rpow ha).const_mul (7 / Real.log 2))
  simp only [mul_zero, add_zero] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually_le_const zero_lt_one)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h3 := hN n ((le_max_left _ _).trans hn)
  have hn1 : 0 < n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← Real.logb_le_iff_le_rpow one_lt_two (by positivity), logb_two_mul_pow hn1]
  have hp : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn0 a
  have e : (n : ℝ) ^ (-a) * (n : ℝ) ^ a = 1 := by rw [← Real.rpow_add hn0]; simp
  have h4 := mul_le_mul_of_nonneg_right h3 hp.le
  rw [one_mul] at h4
  refine le_of_eq_of_le ?_ h4
  push_cast
  linear_combination (-1 - 7 / Real.log 2 * Real.log n) * e

lemma localNorm_mono {α β : Type} {W : α → β → ℝ} {S : Finset α} {T : Finset β} {b b' : ℝ}
    (h : LocalNormLE W S T b) (hb : b ^ 2 ≤ b' ^ 2) : LocalNormLE W S T b' := fun f g =>
  (h f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _))

section Cases

/-- The class of a vertex: `0` if `χ = 1`, `1` otherwise. -/
noncomputable def sgnCls {Ω : Type} (χ : Ω → ℝ) (x : Ω) : ZMod 2 := by
  classical exact if χ x = 1 then 0 else 1

lemma sgnCls_step {Ω : Type} {χ : Ω → ℝ} (hχ : ∀ x, χ x = 1 ∨ χ x = -1) {x y : Ω} (h : χ y = -χ x) :
    sgnCls χ y = sgnCls χ x + 1 := by
  classical
  unfold sgnCls
  rcases hχ x with hx | hx
  · rw [if_pos hx, if_neg (by rw [h, hx]; norm_num)]; rfl
  · rw [if_pos (show χ y = 1 by rw [h, hx]; norm_num), if_neg (show ¬ χ x = 1 by rw [hx]; norm_num)]; rfl

/-- **Balanced case.** -/
theorem balanced_admissible (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ (C : ℝ) (nn : ℕ → ℕ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ (m n : ℕ) (Ω : Type) [Fintype Ω] [DecidableEq Ω] (S : LocalSys m Ω) (R : Ω → Ω → ℝ → Prop) (χ : Ω → ℝ),
      n₀ ≤ n → Good' S R χ n → (∀ x, (n : ℝ) ^ a ≤ S.deg x) → ∑ x, χ x = 0 →
      ∃ (W : Ω → Ω → ℝ) (cls : Ω → ZMod 2), Admissible (a / 3) 6 8 nn n W 2 cls ∧ EdgeMatrix S n a C (fun _ => 0) W := by
  obtain ⟨C, n₀, hC, H⟩ := edgeMatrix_exists a ha ha1
  choose nn hnn using threshold ha ha1
  refine ⟨C, nn, n₀, hC, fun m n Ω _ _ S R χ hn hS hdeg hbal => ?_⟩
  obtain ⟨W, hW⟩ := H m n Ω S R χ hn hS.toGood hdeg (fun _ => 0) (fun x => by rw [abs_zero]; positivity)
    (by simpa using hbal)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  refine ⟨W, sgnCls χ, admissible_two hS.two_le (by norm_num) hW.nonneg hW.symm (fun x => by rw [hW.row, sub_zero])
    (fun x y h => ?_) ?_ (fun F => ?_) (fun x y h => ?_) (fun K hK S' T' hS' hT' => ?_), hW⟩
  · obtain ⟨i, rfl, hi⟩ := (hW.supp x y).1 h
    exact sgnCls_step hS.chi (hS.flip i x hi)
  · refine hS.size.trans (Real.exp_le_exp.2 ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · obtain ⟨c, hc⟩ := hW.poincare F
    refine ⟨c, ?_⟩
    have e : (n : ℝ) ^ (-6 : ℝ) = 1 / (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ 3) := by
      rw [Real.rpow_neg hn0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h2 : 1 / (n : ℝ) ^ 3 ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le two_pos (hn2.trans ?_)
      exact le_self_pow₀ hn1 (by norm_num)
    rw [e, mul_assoc]
    have h3 : 0 ≤ 1 / (n : ℝ) ^ 3 * ∑ x, (F x - c) ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have := mul_le_mul_of_nonneg_right h2 h3
    linarith
  · refine le_trans ?_ (hW.ge x y ((hW.supp x y).1 h))
    have h4 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    refine h4.trans ?_
    rw [Real.rpow_neg hn0.le, Real.rpow_two, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · have hQ : (2 : ℝ) ≤ 2 * (n : ℝ) ^ K := by have := one_le_pow₀ (n := K) hn1; linarith
    refine localNorm_mono (hW.localNorm hS (fun _ => le_rfl) hQ S' T' (by linarith)) ?_
    have hlog : 0 ≤ Real.logb 2 (2 * (n : ℝ) ^ K) := Real.logb_nonneg one_lt_two (by linarith)
    have h5 := hnn K n hK
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h6 : 0 ≤ (n : ℝ) ^ (-7 : ℝ) := by positivity
    have h7 : 0 ≤ 2 * (n : ℝ) ^ (-a) * Real.logb 2 (2 * (n : ℝ) ^ K) := by positivity
    linarith

/-- The number of vertices is at least `2 ^ (n ^ a)`. -/
lemma card_ge {m n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {S : LocalSys m Ω} {R : Ω → Ω → ℝ → Prop} {χ : Ω → ℝ}
    (hS : Good' S R χ n) {a : ℝ} (hdeg : ∀ x, (n : ℝ) ^ a ≤ S.deg x) :
    (2 : ℝ) ^ ((n : ℝ) ^ a) ≤ Fintype.card Ω := by
  classical
  obtain ⟨v, -, hv⟩ := hS.degenerate univ univ_nonempty (Mv S) fun _ _ h => h
  rw [card_univ] at hv
  have h1 : S.deg v ≤ ((univ.filter fun y => Mv S v y).card : ℝ) := by
    have e : S.deg v = ((univ.filter fun i => S.s i v ≠ v).card : ℝ) := by
      unfold LocalSys.deg LocalSys.av
      rw [card_filter]; push_cast
      exact sum_congr rfl fun i _ => by by_cases h : S.s i v = v <;> simp [h]
    rw [e]
    have h2 : ((univ.filter fun i => S.s i v ≠ v).card) ≤ (univ.filter fun y => Mv S v y).card := by
      refine card_le_card_of_injOn (fun i => S.s i v) (fun i hi => ?_) fun i hi j hj hij => ?_
      · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
        exact ⟨i, rfl, hi⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
        exact hS.inj i j v hij hi
    exact_mod_cast h2
  have h0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [← Real.le_logb_iff_rpow_le one_lt_two h0]
  exact (hdeg v).trans (h1.trans hv)

/-- The matrix with one more vertex. -/
def addVertex {Ω : Type} (W : Ω → Ω → ℝ) (b : Ω → ℝ) : Option Ω → Option Ω → ℝ
  | some x, some y => W x y
  | some x, none => b x
  | none, some y => b y
  | none, none => 0

lemma addVertex_localNorm {Ω : Type} [Fintype Ω] [DecidableEq Ω] {W : Ω → Ω → ℝ} {b : Ω → ℝ} {ν β : ℝ}
    (hb : ∑ x, b x ^ 2 ≤ β) (S T : Finset (Option Ω))
    (hW : LocalNormLE W (univ.filter fun x => some x ∈ S) (univ.filter fun x => some x ∈ T) ν)
    {ν' : ℝ} (hν : 3 * ν ^ 2 + 6 * β ≤ ν' ^ 2) : LocalNormLE (addVertex W b) S T ν' := by
  intro f g
  have hsum : ∀ (U : Finset (Option Ω)) (h : Option Ω → ℝ),
      ∑ x ∈ U, h x = (if none ∈ U then h none else 0) + ∑ x ∈ univ.filter (fun x => some x ∈ U), h (some x) := by
    intro U h
    rw [← sum_filter_add_sum_filter_not U (fun x => x = none)]
    congr 1
    · rw [Finset.sum_filter, Finset.sum_ite_eq']
    · symm
      refine sum_bij (fun x _ => some x) (by simp) (by simp) ?_ (by simp)
      rintro (_ | x) hx
      · simp at hx
      · exact ⟨x, by simpa using hx, rfl⟩
  set S' := univ.filter fun x : Ω => some x ∈ S
  set T' := univ.filter fun x : Ω => some x ∈ T
  set f0 := if none ∈ S then f none else 0 with hf0
  set g0 := if none ∈ T then g none else 0 with hg0
  set A := ∑ x ∈ S', f (some x) ^ 2 with hA
  set B := ∑ x ∈ T', g (some x) ^ 2 with hB
  have eA : ∑ x ∈ S, f x ^ 2 = f0 ^ 2 + A := by
    rw [hsum S fun x => f x ^ 2]; congr 1; rw [hf0]; split_ifs <;> simp
  have eB : ∑ x ∈ T, g x ^ 2 = g0 ^ 2 + B := by
    rw [hsum T fun x => g x ^ 2]; congr 1; rw [hg0]; split_ifs <;> simp
  set X := ∑ x ∈ S', ∑ y ∈ T', W x y * f (some x) * g (some y) with hX
  set Y := ∑ y ∈ T', b y * g (some y) with hY
  set Z := ∑ x ∈ S', b x * f (some x) with hZ
  have e : ∑ x ∈ S, ∑ y ∈ T, addVertex W b x y * f x * g y = X + f0 * Y + g0 * Z := by
    rw [hsum S]
    simp only [hsum T, addVertex]
    rw [sum_add_distrib]
    have h1 : ∑ x ∈ S', (if none ∈ T then b x * f (some x) * g none else 0) = g0 * Z := by
      rw [hZ, mul_sum, hg0]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have h2 : (if none ∈ S then (if none ∈ T then 0 * f none * g none else 0) +
        ∑ x ∈ T', b x * f none * g (some x) else 0) = f0 * Y := by
      rw [hY, mul_sum, hf0]
      split_ifs
      · rw [zero_mul, zero_mul, zero_add]; exact sum_congr rfl fun x _ => by ring
      · rw [zero_add]; exact sum_congr rfl fun x _ => by ring
      · simp
    rw [h1, h2]; ring
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hβ : 0 ≤ β := (sum_nonneg fun x _ => sq_nonneg (b x)).trans hb
  have hX2 : X ^ 2 ≤ ν ^ 2 * A * B := hW (fun x => f (some x)) (fun y => g (some y))
  have hcs : ∀ (U : Finset Ω) (h : Ω → ℝ), (∑ x ∈ U, b x * h x) ^ 2 ≤ β * ∑ x ∈ U, h x ^ 2 := by
    intro U h
    refine (sum_mul_sq_le_sq_mul_sq U b h).trans
      (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    exact (sum_le_univ_sum_of_nonneg fun x => sq_nonneg (b x)).trans hb
  have hY2 : Y ^ 2 ≤ β * B := hcs T' _
  have hZ2 : Z ^ 2 ≤ β * A := hcs S' _
  rw [e, eA, eB]
  have h1 : (X + f0 * Y + g0 * Z) ^ 2 ≤ 3 * (X ^ 2 + f0 ^ 2 * Y ^ 2 + g0 ^ 2 * Z ^ 2) := by
    nlinarith [sq_nonneg (X - f0 * Y), sq_nonneg (X - g0 * Z), sq_nonneg (f0 * Y - g0 * Z)]
  have h2 := mul_le_mul_of_nonneg_left hY2 (sq_nonneg f0)
  have h3 := mul_le_mul_of_nonneg_left hZ2 (sq_nonneg g0)
  have h4 : 0 ≤ f0 ^ 2 * g0 ^ 2 := by positivity
  have h5 : 0 ≤ f0 ^ 2 * B := by positivity
  have h6 : 0 ≤ g0 ^ 2 * A := by positivity
  have h7 : 0 ≤ A * B := by positivity
  have h8 := mul_le_mul_of_nonneg_right hν (show 0 ≤ (f0 ^ 2 + A) * (g0 ^ 2 + B) by positivity)
  have h9 : 3 * (ν ^ 2 * A * B + f0 ^ 2 * (β * B) + g0 ^ 2 * (β * A)) ≤
      (3 * ν ^ 2 + 6 * β) * ((f0 ^ 2 + A) * (g0 ^ 2 + B)) := by
    have k1 : 0 ≤ ν ^ 2 * (f0 ^ 2 * g0 ^ 2 + f0 ^ 2 * B + g0 ^ 2 * A) := by positivity
    have k2 : 0 ≤ β * (f0 ^ 2 * g0 ^ 2 + A * B) := by positivity
    have k3 : 0 ≤ β * (f0 ^ 2 * B + g0 ^ 2 * A) := by positivity
    nlinarith
  linarith

/-- **Difference one.** -/
theorem gapOne_admissible (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ (nn : ℕ → ℕ) (n₀ : ℕ),
    ∀ (m n : ℕ) (Ω : Type) [Fintype Ω] [DecidableEq Ω] (S : LocalSys m Ω) (R : Ω → Ω → ℝ → Prop) (χ : Ω → ℝ),
      n₀ ≤ n → Good' S R χ n → (∀ x, (n : ℝ) ^ a ≤ S.deg x) → ∑ x, χ x = 1 →
      ∃ (W : Option Ω → Option Ω → ℝ) (cls : Option Ω → ZMod 2), Admissible (a / 3) 6 8 nn n W 2 cls ∧
        ∀ x y, W (some x) (some y) ≠ 0 → Mv S x y := by
  classical
  obtain ⟨C, n₀, hC, H⟩ := edgeMatrix_exists a ha ha1
  choose nn hnn using threshold ha ha1
  obtain ⟨n₁, hn₁⟩ := threshold_card ha
  refine ⟨nn, max n₀ n₁, fun m n Ω _ _ S R χ hn hS hdeg hbal => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hne : Nonempty Ω := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp at hbal
  -- the larger class has at least `n ^ 7` elements
  have hP : n ^ 7 ≤ (univ.filter fun x => χ x = 1).card := by
    have h1 := (hn₁ n ((le_max_right _ _).trans hn)).trans (card_ge hS hdeg)
    have h2 : ∑ x, (1 + χ x) = 2 * ((univ.filter fun x => χ x = 1).card : ℝ) := by
      rw [card_filter]; push_cast; rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rcases hS.chi x with h | h
      · rw [if_pos h, h]; norm_num
      · rw [if_neg (by rw [h]; norm_num), h]; norm_num
    rw [sum_add_distrib, hbal, sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
    have h3 : (n : ℝ) ^ 7 ≤ ((univ.filter fun x => χ x = 1).card : ℝ) := by linarith
    exact_mod_cast h3
  obtain ⟨B, hB1, hB2⟩ := exists_subset_card_eq hP
  set β := (n : ℝ) ^ (-7 : ℝ) with hβ
  have hβ' : β = ((n : ℝ) ^ 7)⁻¹ := by
    rw [hβ, Real.rpow_neg hn0.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ']; exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
  set b : Ω → ℝ := fun x => if x ∈ B then β else 0 with hb
  have hb0 : ∀ x, 0 ≤ b x := fun x => by simp only [hb]; split_ifs <;> linarith
  have hbβ : ∀ x, b x ≤ β := fun x => by simp only [hb]; split_ifs <;> linarith
  have hbs : ∑ x, b x = 1 := by
    simp only [hb]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [show (univ.filter fun x => x ∈ B) = B by ext; simp, hB2, hβ']
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hbχ : ∀ x, b x ≠ 0 → χ x = 1 := fun x hx => by
    have : x ∈ B := by by_contra hc; exact hx (if_neg hc)
    exact (mem_filter.1 (hB1 this)).2
  have hbal' : ∑ x, χ x * (1 - b x) = 0 := by
    have : ∀ x, χ x * (1 - b x) = χ x - b x := fun x => by
      by_cases h : b x = 0
      · rw [h]; ring
      · rw [hbχ x h]; ring
    rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, hbal, hbs, sub_self]
  obtain ⟨W, hW⟩ := H m n Ω S R χ ((le_max_left _ _).trans hn) hS.toGood hdeg b
    (fun x => by rw [abs_of_nonneg (hb0 x)]; exact hbβ x) hbal'
  set cls : Option Ω → ZMod 2 := fun o => o.elim 1 (sgnCls χ) with hcls
  have hc1 : ∀ x, b x ≠ 0 → sgnCls χ x = 0 := fun x hx => if_pos (hbχ x hx)
  refine ⟨addVertex W b, cls, admissible_two hS.two_le (by norm_num) ?_ ?_ ?_ ?_ ?_ (fun F => ?_) ?_
    (fun K hK S' T' hS' hT' => ?_), fun x y h => (hW.supp x y).1 h⟩
  · rintro (_ | x) (_ | y)
    · exact le_rfl
    · exact hb0 y
    · exact hb0 x
    · exact hW.nonneg x y
  · rintro (_ | x) (_ | y)
    · rfl
    · rfl
    · rfl
    · exact hW.symm x y
  · rintro (_ | x)
    · rw [Fintype.sum_option]; simp only [addVertex]; rw [hbs, zero_add]
    · rw [Fintype.sum_option]; simp only [addVertex]; rw [hW.row]; ring
  · rintro (_ | x) (_ | y) h
    · exact absurd rfl h
    · change sgnCls χ y = 1 + 1
      rw [hc1 y h]; rfl
    · change 1 = sgnCls χ x + 1
      rw [hc1 x h]; rfl
    · obtain ⟨i, rfl, hi⟩ := (hW.supp x y).1 h
      exact sgnCls_step hS.chi (hS.flip i x hi)
  · rw [Fintype.card_option]; push_cast
    have h1 : Real.exp ((n : ℝ) ^ 2) + 1 ≤ Real.exp ((n : ℝ) ^ 2 + 1) := by
      rw [Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      have h2 : 1 ≤ Real.exp ((n : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      nlinarith
    refine (add_le_add_left hS.size 1).trans (h1.trans (Real.exp_le_exp.2 ?_))
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (n : ℝ) ^ 8 = n ^ 2 * n ^ 6 := by ring
    have h4 : (2 : ℝ) ≤ (n : ℝ) ^ 6 := hn2.trans (le_self_pow₀ hn1 (by norm_num))
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    rw [h3]; nlinarith
  · obtain ⟨c, hc⟩ := hW.poincare fun x => F (some x)
    refine ⟨c, ?_⟩
    set E := ∑ x, ∑ y, W x y * (F (some x) - F (some y)) ^ 2 with hE
    set V := ∑ x, (F (some x) - c) ^ 2 with hV
    set U := ∑ y, b y * (F none - F (some y)) ^ 2 with hU
    have hV0 : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
    have hU0 : 0 ≤ U := sum_nonneg fun y _ => mul_nonneg (hb0 y) (sq_nonneg _)
    have hE0 : 0 ≤ E := sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hW.nonneg x y) (sq_nonneg _)
    have e1 : ∑ x, ∑ y, addVertex W b x y * (F x - F y) ^ 2 = E + 2 * U := by
      rw [Fintype.sum_option]
      simp only [Fintype.sum_option, addVertex, sum_add_distrib]
      have : ∑ x, b x * (F (some x) - F none) ^ 2 = U := sum_congr rfl fun x _ => by ring
      rw [this]; ring
    have h1 : (F none - c) ^ 2 ≤ 2 * U + 2 * V := by
      calc (F none - c) ^ 2 = ∑ y, b y * (F none - c) ^ 2 := by rw [← sum_mul, hbs, one_mul]
        _ ≤ ∑ y, (2 * (b y * (F none - F (some y)) ^ 2) + 2 * (F (some y) - c) ^ 2) := by
          refine sum_le_sum fun y _ => ?_
          have k1 : (F none - c) ^ 2 ≤ 2 * (F none - F (some y)) ^ 2 + 2 * (F (some y) - c) ^ 2 := by
            nlinarith [sq_nonneg ((F none - F (some y)) - (F (some y) - c))]
          have k2 := mul_le_mul_of_nonneg_left k1 (hb0 y)
          have k3 : b y * (F (some y) - c) ^ 2 ≤ (F (some y) - c) ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) ((hbβ y).trans hβ1)
          linarith
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    set κ := 1 / (n : ℝ) ^ 3 with hκ
    have hκ0 : 0 < κ := by positivity
    have h8 : κ ≤ 1 / 8 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have := pow_le_pow_left₀ (by norm_num) hn2 3
      norm_num at this; exact this
    have e : (n : ℝ) ^ (-6 : ℝ) = κ * κ := by
      rw [Real.rpow_neg hn0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hκ]
      field_simp
    rw [e1, Fintype.sum_option, e]
    have h2 : κ * ((F none - c) ^ 2 + V) ≤ U + 3 * E := by
      have k1 := mul_le_mul_of_nonneg_left h1 hκ0.le
      have k2 := mul_le_mul_of_nonneg_right h8 hU0
      linarith
    have h3 : 0 ≤ κ * ((F none - c) ^ 2 + V) := mul_nonneg hκ0.le (add_nonneg (sq_nonneg _) hV0)
    have h4 := mul_le_mul_of_nonneg_right h8 h3
    rw [mul_assoc]
    linarith
  · rintro x y h
    have h8 : (n : ℝ) ^ (-8 : ℝ) ≤ β := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hbv : ∀ z, b z ≠ 0 → (n : ℝ) ^ (-8 : ℝ) ≤ b z := fun z hz => by
      have : z ∈ B := by by_contra hc; exact hz (if_neg hc)
      rw [show b z = β from if_pos this]; exact h8
    rcases x with _ | x <;> rcases y with _ | y
    · exact absurd rfl h
    · exact hbv y h
    · exact hbv x h
    · refine le_trans ?_ (hW.ge x y ((hW.supp x y).1 h))
      have h4 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      refine h4.trans ?_
      rw [Real.rpow_neg hn0.le, Real.rpow_two, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · have hQ : (2 : ℝ) ≤ 2 * (n : ℝ) ^ K := by have := one_le_pow₀ (n := K) hn1; linarith
    have hcard : ∀ U : Finset (Option Ω), ((univ.filter fun x => some x ∈ U).card : ℝ) ≤ U.card := fun U => by
      have : (univ.filter fun x : Ω => some x ∈ U).card ≤ U.card :=
        card_le_card_of_injOn some (fun x hx => by simpa using hx) fun x _ y _ h => Option.some.inj h
      exact_mod_cast this
    have hloc := hW.localNorm hS hb0 hQ (univ.filter fun x => some x ∈ S') (univ.filter fun x => some x ∈ T')
      (by linarith [hcard S', hcard T'])
    have hb2 : ∑ x, b x ^ 2 ≤ β := by
      calc ∑ x, b x ^ 2 ≤ ∑ x, β * b x := sum_le_sum fun x _ => by
            rw [pow_two]; exact mul_le_mul_of_nonneg_right (hbβ x) (hb0 x)
        _ = β := by rw [← mul_sum, hbs, mul_one]
    refine addVertex_localNorm hb2 S' T' hloc ?_
    have hlog : 0 ≤ Real.logb 2 (2 * (n : ℝ) ^ K) := Real.logb_nonneg one_lt_two (by linarith)
    have h5 := hnn K n hK
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith

end Cases

end Ruskey
