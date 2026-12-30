module

public import Decomp.Mask.Change

@[expose] public section

/-!
# The tests of the restriction theorem

(T1) the degree of each place towards the active places; (T2) the defect of the degrees, minus its initial mean, is very small after
`j` steps of the walk. The failure probability of (T2) comes from the bounded differences inequality.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {P : FinProd}
  {act : P.Outcome → Finset (α ⊕ β)} {reads : α ⊕ β → Finset P.ι}

/-- The variables read by the places of `T`. -/
def zone (reads : α ⊕ β → Finset P.ι) (T : Finset (α ⊕ β)) : Finset P.ι := T.biUnion reads

lemma ind_congr (hd : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x)) {T : Finset (α ⊕ β)} {ω ω' : P.Outcome}
    (h : ∀ i ∈ zone reads T, ω i = ω' i) (x : α ⊕ β) (hx : x ∈ T) : ind (act ω) x = ind (act ω') x := by
  have : (x ∈ act ω) = (x ∈ act ω') := hd x ω ω' fun i hi => h i (mem_biUnion.2 ⟨x, hx, hi⟩)
  unfold ind
  exact if_congr (iff_of_eq this) rfl rfl

lemma dg_congr (hY : Bistochastic₂ Y) {S S' : Finset (α ⊕ β)} {x : α ⊕ β} (h : ∀ y ∈ ball Y 1 x, ind S y = ind S' y) : dg Y S x = dg Y S' x := by
  refine sum_congr rfl fun y _ => ?_
  by_cases c : placeWalk Y x y = 0
  · rw [c, zero_mul, zero_mul]
  · rw [h y (adj_mem_ball hY c)]

lemma smooth_congr (hY : Bistochastic₂ Y) (p : ℝ) (j : ℕ) {S S' : Finset (α ⊕ β)} {x : α ⊕ β} (h : ∀ y ∈ ball Y (j + 1) x, ind S y = ind S' y)
    (m : α ⊕ β → ℝ) : ((Mw Y ^ j) *ᵥ fun y => defect Y p S y - m y) x = ((Mw Y ^ j) *ᵥ fun y => defect Y p S' y - m y) x := by
  refine sum_congr rfl fun y _ => ?_
  by_cases c : (Mw Y ^ j) x y = 0
  · simp only [c, zero_mul]
  · have hy := Mpow_ball hY j c
    have e1 : ind S y = ind S' y := h y (ball_mono hY (Nat.le_succ j) x hy)
    have e2 : dg Y S y = dg Y S' y := dg_congr hY fun z hz => h z (ball_comp hY j 1 hy hz)
    simp only [defect, e1, e2]

/-- The initial mean of the defect. -/
def meanDefect (Y : α → β → ℝ) (P : FinProd) (act : P.Outcome → Finset (α ⊕ β)) (p : ℝ) (x : α ⊕ β) : ℝ := P.expect fun ω => defect Y p (act ω) x

open Classical in
/-- **The tests.** -/
def maskTests (hY : Bistochastic₂ Y) (hd : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x)) (p t₁ t₂ : ℝ) (j : ℕ) : Tests P where
  T := (α ⊕ β) × Bool
  vars t := zone reads (ball Y (j + 1) t.1)
  fails t ω := if t.2 = true then t₂ < |((Mw Y ^ j) *ᵥ fun y => defect Y p (act ω) y - meanDefect Y P act p y) t.1|
    else t₁ < |dg Y (act ω) t.1 - p|
  local_ t ω ω' h := by
    have h1 := ind_congr hd h
    split_ifs
    · rw [smooth_congr hY p j h1]
    · rw [dg_congr hY fun y hy => h1 y (ball_mono hY (by omega) _ hy)]

lemma Mpow_succ_le (hY : Bistochastic₂ Y) {j : ℕ} {ε : ℝ} (he : ∀ u v, (Mw Y ^ j) u v ≤ ε) (u v : α ⊕ β) : (Mw Y ^ (j + 1)) u v ≤ ε := by
  rw [pow_succ', Matrix.mul_apply]
  calc ∑ w, Mw Y u w * (Mw Y ^ j) w v ≤ ∑ w, placeWalk Y u w * ε := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (he w v) (pw_nonneg hY _ _)
    _ = ε := by rw [← sum_mul, pw_sum hY, one_mul]

/-- **Failure of (T2)**, by bounded differences. -/
theorem smooth_fail (hY : Bistochastic₂ Y) (hd : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x)) {p N ε t : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (N0 : 0 < N) (h1 : ∀ x, (#(reads x) : ℝ) ≤ N) (h2 : ∀ i, (#(univ.filter fun x => i ∈ reads x) : ℝ) ≤ N) {j : ℕ}
    (he : ∀ u v, (Mw Y ^ j) u v ≤ ε) (ε0 : 0 < ε) (ht : 0 ≤ t) (x : α ⊕ β) :
    P.prob (fun ω => t < |((Mw Y ^ j) *ᵥ fun y => defect Y p (act ω) y - meanDefect Y P act p y) x|)
      ≤ 2 * Real.exp (-2 * t ^ 2 / (36 * N ^ 2 * ε / p ^ 2)) := by
  classical
  set f : P.Outcome → ℝ := fun ω => ∑ y, (Mw Y ^ j) x y * defect Y p (act ω) y with hf
  set q : α ⊕ β → ℝ := fun y => (Mw Y ^ j) x y + (Mw Y ^ (j + 1)) x y with hq
  have P0 := Mpow_nonneg hY
  have q0 : ∀ y, 0 ≤ q y := fun y => add_nonneg (P0 _ _ _) (P0 _ _ _)
  set c : P.ι → ℝ := fun i => 3 / p * ∑ y, if i ∈ reads y then q y else 0 with hc
  have p3 : 0 < 3 / p := by positivity
  have c0 : ∀ i, 0 ≤ c i := fun i => mul_nonneg p3.le (sum_nonneg fun y _ => by split_ifs; exacts [q0 y, le_rfl])
  have bd : P.BoundedDiff f c := by
    intro i ω η h
    set Ti : Finset (α ⊕ β) := univ.filter fun y => i ∈ reads y with hTi
    have sub : gapSet (act ω) (act η) ⊆ Ti := by
      intro y hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_contra c
      refine (mem_gapSet _ _ y).1 hy (iff_of_eq (hd y ω η fun k hk => h k ?_))
      rintro rfl; exact c hk
    have e : 3 / p * ∑ y, (if i ∈ reads y then q y else 0) = 3 / p * ((Mw Y ^ j) *ᵥ spread Y Ti) x := by
      congr 1
      rw [spread_eq, mulVec_add, Pi.add_apply, mulVec_mulVec, ← pow_succ]
      change _ = ∑ y, (Mw Y ^ j) x y * ind Ti y + ∑ y, (Mw Y ^ (j + 1)) x y * ind Ti y
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases a : i ∈ reads y
      · have : ind Ti y = 1 := (ind_one_iff _ _).2 (mem_filter.2 ⟨mem_univ _, a⟩)
        rw [if_pos a, this]; simp only [hq]; ring
      · have : ind Ti y = 0 := (ind_zero_iff _ _).2 fun h => a (mem_filter.1 h).2
        rw [if_neg a, this]; ring
    change |f ω - f η| ≤ 3 / p * _
    rw [e]
    change _ ≤ 3 / p * ∑ y, (Mw Y ^ j) x y * spread Y Ti y
    simp only [hf]
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (P0 _ _ _)]
    have h1 : spread Y (gapSet (act ω) (act η)) y ≤ spread Y Ti y :=
      add_le_add (ind_mono sub y) (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ind_mono sub z) (pw_nonneg hY _ _))
    have h2 := (defect_change hY hp hp1 (act ω) (act η) y).trans (mul_le_mul_of_nonneg_left h1 p3.le)
    refine (mul_le_mul_of_nonneg_left h2 (P0 j x y)).trans (le_of_eq (by ring))
  have qsum : ∑ y, q y = 2 := by simp only [hq, sum_add_distrib]; rw [Mpow_row hY, Mpow_row hY]; norm_num
  have cmax : ∀ i, c i ≤ 6 * N * ε / p := by
    intro i
    have : ∑ y, (if i ∈ reads y then q y else 0) ≤ N * (2 * ε) := by
      rw [← sum_filter]
      refine (sum_le_card_nsmul _ _ (2 * ε) fun y _ => ?_).trans ?_
      · have := he x y; have := Mpow_succ_le hY he x y; simp only [hq]; linarith
      · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (h2 i) (by linarith)
    calc c i ≤ 3 / p * (N * (2 * ε)) := mul_le_mul_of_nonneg_left this p3.le
      _ = _ := by ring
  have csum : ∑ i, c i ≤ 6 * N / p := by
    simp only [hc]
    rw [← mul_sum, sum_comm]
    have : ∑ y, ∑ i, (if i ∈ reads y then q y else 0) ≤ N * 2 := by
      rw [← qsum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h1 y) (q0 y)
    calc _ ≤ 3 / p * (N * 2) := mul_le_mul_of_nonneg_left this p3.le
      _ = _ := by ring
  have V0 : 0 < 36 * N ^ 2 * ε / p ^ 2 := by positivity
  have cs : ∑ i, c i ^ 2 ≤ 36 * N ^ 2 * ε / p ^ 2 := by
    calc ∑ i, c i ^ 2 ≤ ∑ i, 6 * N * ε / p * c i := sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (cmax i) (c0 i)
      _ = 6 * N * ε / p * ∑ i, c i := by rw [mul_sum]
      _ ≤ 6 * N * ε / p * (6 * N / p) := mul_le_mul_of_nonneg_left csum (by positivity)
      _ = _ := by field_simp; ring
  refine (prob_mono' P fun ω h => ?_).trans (conc_le P bd V0 cs ht)
  refine h.le.trans (le_of_eq ?_)
  congr 1
  have ef : P.expect f = ∑ y, (Mw Y ^ j) x y * meanDefect Y P act p y := by
    simp only [hf]
    rw [expect_sum]
    exact sum_congr rfl fun y _ => expect_cmul P _ _
  rw [ef]
  simp only [hf]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- The radius of (T2). -/
def smoothing (a B D E : ℝ) : ℕ := radius a B D + ⌈(2 * (B + D + 1) + 2 * E + 5) / a⌉₊

/-- **The tests are admissible.** -/
theorem maskTests_poly (a B D F A E ρ₁ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 4) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hE : 0 ≤ E) (hρ : 0 < ρ₁) :
    ∃ Et ρ₂ : ℝ, 0 ≤ Et ∧ 0 < ρ₂ ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ) (hY : IsSector a B D F nn n Y) (p₀ : ℝ),
      (n : ℝ) ^ (-a / 1000) ≤ p₀ → p₀ ≤ 1 → ∀ (P : FinProd) (act : P.Outcome → Finset (α ⊕ β)) (reads : α ⊕ β → Finset P.ι)
        (H : MaskData a A E ρ₁ n Y P act reads p₀),
        PolyTests Et ρ₂ n (maskTests hY.bisto H.dep p₀ ((n : ℝ) ^ (-a / 4)) ((n : ℝ) ^ (-(B + D + 1))) (smoothing a B D E)) := by
  set j := smoothing a B D E with hj
  set Et : ℝ := (F + 1) * (j + 1 : ℕ) + E with hEt
  have Et0 : 0 ≤ Et := by positivity
  have m0 : 0 < min ρ₁ 1 := lt_min hρ one_pos
  refine ⟨Et, min ρ₁ 1 / 2, Et0, by positivity, fun nn => ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ev_exp_exp 2 Et m0 (show min ρ₁ 1 / 2 < min ρ₁ 1 by linarith)).and
    ((ev_exp 2 0 m0).and (eventually_ge_atTop (max 18 (nn ⌈(F + 1) * j⌉₊)))))
  refine ⟨n₀, fun n hn α β _ _ _ _ Y hY p₀ hp hp1 P act reads H => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hn₀ n hn
  have n18 : 18 ≤ n := (le_max_left _ _).trans a3
  have n1 : 1 ≤ n := by omega
  have r18 : (18 : ℝ) ≤ n := by exact_mod_cast n18
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have p0 : 0 < p₀ := (pp _).trans_le hp
  have aj : 2 * (B + D + 1) + 2 * E + 5 ≤ a * j := by
    have h1 := (div_le_iff₀ ha).1 (Nat.le_ceil ((2 * (B + D + 1) + 2 * E + 5) / a))
    have h2 : (⌈(2 * (B + D + 1) + 2 * E + 5) / a⌉₊ : ℝ) ≤ j := by exact_mod_cast Nat.le_add_left _ _
    have h3 := mul_le_mul_of_nonneg_left h2 ha.le
    linarith
  set m := min ρ₁ 1 with hm
  have small : ∀ y : ℝ, m ≤ y → Real.exp (-(n : ℝ) ^ y) ≤ Real.exp (-(n : ℝ) ^ m) := fun y h =>
    Real.exp_le_exp.2 (neg_le_neg (rpow_mono n1 h))
  -- each test fails with very small probability
  have each : ∀ t, P.prob ((maskTests hY.bisto H.dep p₀ ((n : ℝ) ^ (-a / 4)) ((n : ℝ) ^ (-(B + D + 1))) j).fails t) ≤ Real.exp (-(n : ℝ) ^ m) := by
    rintro ⟨x, b⟩
    cases b
    · refine (prob_mono' P fun ω h => ?_).trans ((H.degree x).trans (small _ (min_le_left _ _)))
      simpa [maskTests, dg] using h
    · have entry : ∀ u v, (Mw Y ^ j) u v ≤ (n : ℝ) ^ (-(a * j)) := by
        intro u v
        refine (hY.Mpow_le (by omega) hF j ((le_max_right _ _).trans a3) u v).trans (le_of_eq ?_)
        rw [rpow_pow]; congr 1; ring
      refine (prob_mono' P fun ω h => ?_).trans ((smooth_fail hY.bisto H.dep p0 hp1 (pp E) H.poly.card H.poly.deg entry (pp _)
        (pp (-(B + D + 1))).le x).trans ?_)
      · simpa [maskTests] using h
      have key : (n : ℝ) ^ (2 : ℝ) ≤ 2 * ((n : ℝ) ^ (-(B + D + 1))) ^ 2 / (36 * ((n : ℝ) ^ E) ^ 2 * (n : ℝ) ^ (-(a * j)) / p₀ ^ 2) := by
        rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have h1 : ((n : ℝ) ^ (-a / 1000)) ^ 2 ≤ p₀ ^ 2 := pow_le_pow_left₀ (pp _).le hp 2
        rw [rpow_pow] at h1 ⊢
        rw [rpow_pow]
        have h2 : (n : ℝ) ^ (2 + E * (2 : ℕ) + -(a * j)) * 18 ≤ (n : ℝ) ^ (-(B + D + 1) * (2 : ℕ)) * (n : ℝ) ^ (-a / 1000 * (2 : ℕ)) := by
          rw [rpow_mul_rpow n1]
          have h3 : (n : ℝ) ^ (2 + E * (2 : ℕ) + -(a * j) + 1) ≤ (n : ℝ) ^ (-(B + D + 1) * (2 : ℕ) + -a / 1000 * (2 : ℕ)) :=
            rpow_mono n1 (by push_cast; linarith)
          refine le_trans ?_ h3
          rw [Real.rpow_add r0 _ 1, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left r18 (pp _).le
        calc _ = 2 * ((n : ℝ) ^ (2 + E * (2 : ℕ) + -(a * j)) * 18) := by rw [← rpow_mul_rpow n1, ← rpow_mul_rpow n1]; ring
          _ ≤ 2 * ((n : ℝ) ^ (-(B + D + 1) * (2 : ℕ)) * p₀ ^ 2) :=
              mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (pp _).le)) zero_le_two
          _ = _ := by ring
      have e2 : 2 * Real.exp (-(n : ℝ) ^ (2 : ℝ)) ≤ Real.exp (-(n : ℝ) ^ m) := by
        have m1 : m ≤ 1 := min_le_right _ _
        have h3 : (n : ℝ) ^ m ≤ n := by simpa using rpow_mono n1 m1
        have h4 : (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; nlinarith
        have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * Real.exp (-(n : ℝ) ^ (2 : ℝ)) ≤ Real.exp 1 * Real.exp (-(n : ℝ) ^ (2 : ℝ)) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ = Real.exp (1 + -(n : ℝ) ^ (2 : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two) e2
      rw [neg_mul, neg_div]
      exact neg_le_neg key
  have bc : ∀ x, (#(ball Y (j + 1) x) : ℝ) ≤ (n : ℝ) ^ ((F + 1) * (j + 1 : ℕ)) := fun x =>
    le_trans (by exact_mod_cast hY.ball_le n1 (j + 1) x) (degN_pow_le hF (by omega) (j + 1))
  refine ⟨fun t => ?_, fun t => ?_, fun i => ?_⟩
  · calc (#(zone reads (ball Y (j + 1) t.1)) : ℝ) ≤ ∑ y ∈ ball Y (j + 1) t.1, (#(reads y) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ #(ball Y (j + 1) t.1) * (n : ℝ) ^ E := (sum_le_sum fun y _ => H.poly.card y).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ (n : ℝ) ^ ((F + 1) * (j + 1 : ℕ)) * (n : ℝ) ^ E := mul_le_mul_of_nonneg_right (bc _) (pp E).le
      _ = _ := by rw [rpow_mul_rpow n1]
  · refine (each t).trans ?_
    rw [Real.rpow_zero, mul_one] at a2
    linarith
  · refine (sum_le_card_nsmul _ _ _ fun t _ => each t).trans ?_
    rw [nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) a1
    -- the tests reading `i`
    set C : Finset (α ⊕ β) := (univ.filter fun y => i ∈ reads y).biUnion fun y => ball Y (j + 1) y with hC
    have hCc : (#C : ℝ) ≤ (n : ℝ) ^ Et := by
      calc (#C : ℝ) ≤ ∑ y ∈ univ.filter (fun y => i ∈ reads y), (#(ball Y (j + 1) y) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ #(univ.filter fun y => i ∈ reads y) * (n : ℝ) ^ ((F + 1) * (j + 1 : ℕ)) :=
            (sum_le_sum fun y _ => bc y).trans (by rw [sum_const, nsmul_eq_mul])
        _ ≤ (n : ℝ) ^ E * (n : ℝ) ^ ((F + 1) * (j + 1 : ℕ)) := mul_le_mul_of_nonneg_right (H.poly.deg i) (pp _).le
        _ = _ := by rw [rpow_mul_rpow n1]; congr 1; rw [hEt]; ring
    have sub : (univ.filter fun t : (α ⊕ β) × Bool => i ∈ zone reads (ball Y (j + 1) t.1)) ⊆ C ×ˢ univ := by
      intro t ht
      obtain ⟨y, hy, hi⟩ := mem_biUnion.1 (mem_filter.1 ht).2
      exact mem_product.2 ⟨mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, hi⟩, (ball_symm _ _ _).1 hy⟩, mem_univ _⟩
    have cc := card_le_card sub
    rw [card_product, card_univ, Fintype.card_bool] at cc
    calc (#(univ.filter fun t : (α ⊕ β) × Bool => i ∈ zone reads (ball Y (j + 1) t.1)) : ℝ) ≤ #C * 2 := by exact_mod_cast cc
      _ ≤ _ := by linarith

end

end Decomp.Mask
