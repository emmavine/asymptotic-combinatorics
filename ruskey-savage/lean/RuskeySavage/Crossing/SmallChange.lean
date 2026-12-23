module

public import RuskeySavage.Tools.Dispersion
public import RuskeySavage.Tools.Diffusion
public import RuskeySavage.Tools.AdmissibleTests
public import RuskeySavage.Tools.Removal

@[expose] public section

/-!
# The small-change lemma (used six times in the crossing proposition)

* `region_correction`: the deterministic part in one region, by the diffusion lemma;
* `exists_good_state`: the choice of a state, by the lemma on averages and the lemma on admissible tests;
* `small_change`, `toolSmall`: the lemma, with `K = max(1, 10 (3 C₀ j + 1))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## Horizontal weights and regions -/

lemma mem_cubeHor {o : Option (Fin n)} {u v : V n} (h : s(u, v) ∈ cubeHor o) :
    (Q n).Adj u v ∧ ∀ b, u ∈ region o b ↔ v ∈ region o b := by
  classical
  obtain ⟨h1, h2⟩ := (mem_filter.1 h).2
  have hadj : (Q n).Adj u v := h1
  obtain ⟨i, hi⟩ := adj_iff_flip.1 hadj
  have hi' : v = fl i u := hi
  subst hi'
  refine ⟨hadj, fun b => (fl_mem_region (mem_hdirs.2 fun ho => ?_)).symm⟩
  exact h2 i ho (isDir_mk_iff.2 rfl)

section Region

variable {o : Option (Fin n)} {W : Sym2 (V n) → ℝ} (hW : IsWeight (cubeHor o) W) (b : Bool)

include hW

lemma restrict_mk (u v : V n) :
    restrictTo W (region o b) s(u, v) = if u ∈ region o b then W s(u, v) else 0 := by
  rw [restrictTo_mk]
  by_cases hu : u ∈ region o b
  · by_cases hv : v ∈ region o b
    · rw [if_pos ⟨hu, hv⟩, if_pos hu]
    · rw [if_neg fun h => hv h.2, if_pos hu]
      by_contra hne
      exact hv (((mem_cubeHor (hW.mem_of_ne fun h => hne h.symm)).2 b).1 hu)
  · rw [if_neg fun h => hu h.1, if_neg hu]

lemma wdeg_restrict (u : V n) :
    wdeg (restrictTo W (region o b)) u = if u ∈ region o b then wdeg W u else 0 := by
  unfold wdeg
  simp only [restrict_mk hW]
  split_ifs <;> simp

/-- The walk of the restriction is the restriction of the walk. -/
lemma iterP_restrict (f : V n → ℝ) (j : ℕ) (u : V n) :
    iterP (walkOf (restrictTo W (region o b))) j (fun v => if v ∈ region o b then f v else 0) u =
      if u ∈ region o b then iterP (walkOf W) j f u else 0 := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [iterP_succ, iterP_succ]
    unfold pstep
    simp only [ih]
    by_cases hu : u ∈ region o b
    · rw [if_pos hu]
      refine sum_congr rfl fun v _ => ?_
      unfold walkOf
      rw [restrict_mk hW, wdeg_restrict hW, if_pos hu, if_pos hu]
      by_cases hv : W s(u, v) = 0
      · rw [hv, zero_div, zero_mul, zero_mul]
      · rw [if_pos (((mem_cubeHor (hW.mem_of_ne hv)).2 b).1 hu)]
    · rw [if_neg hu]
      refine sum_eq_zero fun v _ => ?_
      unfold walkOf
      rw [restrict_mk hW, if_neg hu, zero_div, zero_mul]

end Region

/-! ## The correction in one region -/

/-- Deterministic part of the small-change lemma, in one region, once the state is fixed: `z` is the prescribed
change of degrees. -/
lemma region_correction (hn : 3 ≤ n) {B C₀ h : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hh : 0 ≤ h)
    {o : Option (Fin n)} {act : Finset (V n)} {W : Sym2 (V n) → ℝ} (hW : IsWeight (cubeHor o) W)
    (hact : ∀ u v, W s(u, v) ≠ 0 → u ∈ act ∧ v ∈ act) (hlow : ∀ v ∈ act, 1 / 3 ≤ wdeg W v)
    (hhigh : ∀ v ∈ act, wdeg W v ≤ 2) (b : Bool)
    (hgap : HasGap (restrictTo W (region o b)) ((n : ℝ) ^ (-B))) {z : V n → ℝ}
    (hz : ∀ v ∉ act, z v = 0) (hzs : ∀ v, |z v| ≤ C₀ * h)
    (hbal : ∑ v ∈ region o b, sgn v * z v = 0) (j : ℕ)
    (havg : ∀ v, |iterP (walkOf W) j (fun w => sgn w * z w / wdeg W w) v| ≤
      h * (n : ℝ) ^ (-(B + 1))) :
    ∃ L : Sym2 (V n) → ℝ, (∀ v, ∑ u, L s(v, u) = if v ∈ region o b then z v else 0) ∧
      ∀ e, |L e| ≤ 10 * (3 * C₀ * j + 1) * h * restrictTo W (region o b) e := by
  classical
  set X := restrictTo W (region o b) with hX
  have hXw : IsWeight (cubeHor o) X := isWeight_restrictTo hW _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdeg0 : ∀ v ∉ act, wdeg W v = 0 := fun v hv => sum_eq_zero fun u _ => by
    by_contra hne; exact hv (hact v u hne).1
  have hdegle : ∀ v, wdeg W v ≤ 2 := fun v => by
    by_cases hv : v ∈ act
    · exact hhigh v hv
    · rw [hdeg0 v hv]; norm_num
  have hXpos : ∀ v, 0 < wdeg X v → 1 / 3 ≤ wdeg X v := fun v hv => by
    rw [hX, wdeg_restrict hW] at hv ⊢
    split_ifs at hv ⊢ with hr
    · by_cases ha : v ∈ act
      · exact hlow v ha
      · rw [hdeg0 v ha] at hv; exact absurd hv (lt_irrefl _)
    · exact absurd hv (lt_irrefl _)
  set z' : V n → ℝ := fun v => if v ∈ region o b then z v else 0 with hz'
  have hzero : ∀ v, wdeg X v = 0 → z' v = 0 := fun v hv => by
    -- `z'` vanishes where the degree does
    simp only [hz']
    split_ifs with hr
    · by_cases ha : v ∈ act
      · rw [hX, wdeg_restrict hW, if_pos hr] at hv
        linarith [hlow v ha]
      · exact hz v ha
    · rfl
  have hmass : ∀ v, 0 < wdeg X v → ∑ u, wdeg X u ≤ Real.exp (2 * n) * wdeg X v := fun v hv => by
    -- total mass
    have h1 := hXpos v hv
    have h2 : ∑ u, wdeg X u ≤ 2 * 2 ^ n := by
      calc ∑ u, wdeg X u ≤ ∑ _u : V n, (2 : ℝ) := sum_le_sum fun u _ => by
            rw [hX, wdeg_restrict hW]; split_ifs <;> [exact hdegle u; norm_num]
        _ = 2 * 2 ^ n := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
    have h3 : (6 : ℝ) * 2 ^ n ≤ Real.exp (2 * n) := by
      have d1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have d2 : Real.exp (2 * n) = (Real.exp 1 ^ 2) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have d3 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      have d4 : (6 : ℝ) ≤ 2 ^ n := by
        calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      rw [d2]
      calc (6 : ℝ) * 2 ^ n ≤ 2 ^ n * 2 ^ n := mul_le_mul_of_nonneg_right d4 (by positivity)
        _ = 4 ^ n := by rw [← mul_pow]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) d3 n
    have := Real.exp_pos (2 * (n : ℝ))
    nlinarith
  have hbal' : ∑ v, sgn v * z' v = 0 := by
    -- balance
    simp only [hz', mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
    exact hbal
  obtain ⟨L, -, hLd, hLb⟩ := diffusion_core (n := n) (B := B) (C₂ := 2) (by omega) hB (by norm_num)
    hXw (σ := sgn) (z := z') (fun v => by unfold sgn; split_ifs <;> simp)
    (fun u v he => sgn_adj (mem_cubeHor he).1) hzero hgap hmass hbal' j
  · refine ⟨L, hLd, fun e => ?_⟩
    -- the function `f` of the diffusion lemma in the region
    have hf : (fun w => sgn w * z' w / wdeg X w) =
        fun w => if w ∈ region o b then sgn w * z w / wdeg W w else 0 := by
      funext w
      simp only [hz', hX, wdeg_restrict hW]
      split_ifs <;> simp
    have hfb : ∀ w, |sgn w * z w / wdeg W w| ≤ 3 * C₀ * h := fun w => by
      by_cases hw : w ∈ act
      · have h1 := hlow w hw
        have h2 : |sgn w| = 1 := by unfold sgn; split_ifs <;> simp
        rw [abs_div, abs_mul, h2, one_mul, abs_of_pos (show 0 < wdeg W w by linarith),
          div_le_iff₀ (by linarith)]
        have h3 := hzs w
        have h4 : 0 ≤ C₀ * h := by positivity
        nlinarith
      · rw [hz w hw]; simp; positivity
    have h1 := hLb (fun i => if i < j then 3 * C₀ * h else h * (n : ℝ) ^ (-(B + 1)))
      (fun i _ => by split_ifs <;> positivity) (fun i hi v => by
        rw [hf, iterP_restrict hW b _ i v]
        split_ifs with hv hij hij
        · exact abs_iterP_le (walkOf_nonneg hW) (sum_walkOf_le hW) (by positivity) hfb i v
        · obtain rfl : i = j := by omega
          exact havg v
        · rw [abs_zero]; positivity
        · rw [abs_zero]; positivity) e
    have e1 : ∑ i ∈ range j, (if i < j then 3 * C₀ * h else h * (n : ℝ) ^ (-(B + 1))) =
        j * (3 * C₀ * h) := by
      rw [sum_congr rfl fun i hi => if_pos (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
    have e2 : (n : ℝ) ^ (B + 1) * (n : ℝ) ^ (-(B + 1)) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    rw [e1, if_neg (lt_irrefl j)] at h1
    refine h1.trans ?_
    have hXe := hXw.nonneg e
    have e3 : 2 * X e * (j * (3 * C₀ * h) + (2 + 3) * (n : ℝ) ^ (B + 1) *
        (h * (n : ℝ) ^ (-(B + 1)))) = X e * (6 * C₀ * j * h + 10 * h *
          ((n : ℝ) ^ (B + 1) * (n : ℝ) ^ (-(B + 1)))) := by ring
    rw [e3, e2]
    have h2 : 0 ≤ C₀ * j * h := by positivity
    calc X e * (6 * C₀ * j * h + 10 * h * 1) ≤ X e * (10 * (3 * C₀ * j + 1) * h) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hXe
      _ = _ := by ring

/-! ## The choice of a state -/

lemma iterP_smul {α : Type*} [Fintype α] (P : α → α → ℝ) (c : ℝ) (f : α → ℝ) (j : ℕ) (u : α) :
    iterP P j (fun v => c * f v) u = c * iterP P j f u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    simp only [iterP_succ, pstep, ih, mul_sum]
    exact sum_congr rfl fun v _ => by ring

lemma hammingDist_le_length {u v : V n} (p : (Q n).Walk u v) : hammingDist u v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [Walk.length_cons]
    have h1 : hammingDist a b = 1 := hab
    have := hammingDist_triangle a b c
    omega

lemma two_exp_le {x : ℝ} (hx : 2 ≤ x) :
    2 * Real.exp (-x ^ 2) ≤ Real.exp (-(Real.log x) ^ 2) := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (Real.log x) ^ 2 ≤ (x - 1) ^ 2 := pow_le_pow_left₀ h0 h1 2
  calc 2 * Real.exp (-x ^ 2) ≤ Real.exp 1 * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (1 + -x ^ 2) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

open Classical in
/-- The small-change lemma, the choice of the state: after `j` steps of the walk, the normalized defects are small
everywhere at once. The integer `j` and the threshold depend on `a, B, C, C₀` only. -/
theorem exists_good_state {a B C C₀ : ℝ} (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hC₀ : 0 < C₀) :
    ∃ j n₁ : ℕ, ∀ n ≥ n₁, ∀ h : ℝ, 0 < h → ∀ (o : Option (Fin n)) (act : Finset (V n))
      (W : Sym2 (V n) → ℝ) (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ),
      SmallHyp a B C C₀ h o act W Pr I z → ∃ ω, ∀ y,
        |iterP (walkOf W) j (fun w => sgn w * (if w ∈ act then z w ω else 0) / wdeg W w) y| ≤
          h * (n : ℝ) ^ (-(B + 1)) := by
  set p' : ℝ := 5 * (C + 1) + 2 * (B + 1) + 5 with hp'
  have hp'0 : 0 < p' := by positivity
  set j := ⌊2 * (p' + 1) / a⌋₊ + 1 with hj
  obtain ⟨n₂, hn₂⟩ := toolTests (C + 2 * j + 1) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  refine ⟨j, max (max n₂ 8) (max ⌈(8 * j * 1 : ℝ) ^ ((j : ℝ) / 2)⌉₊ ⌈3 * C₀⌉₊),
    fun n hn h hh o act W Pr I z H => ?_⟩
  have hnn₂ : n₂ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn8 : 8 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnj : (8 * j * 1 : ℝ) ^ ((j : ℝ) / 2) ≤ n :=
    Nat.ceil_le.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hnC : 3 * C₀ ≤ n := Nat.ceil_le.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hW := H.weight
  have hP0 := walkOf_nonneg hW
  have hP1 := sum_walkOf_le hW
  -- the normalized defects
  set ξ : V n → Pr.Outcome → ℝ := fun v ω =>
    sgn v * (if v ∈ act then z v ω else 0) / wdeg W v / h with hξ
  set I' : V n → Finset Pr.ι := fun v => if v ∈ act then I v else ∅ with hI'
  set K : V n → V n → ℝ := fun y w => iterP (walkOf W) j (fun v => if v = w then 1 else 0) y with hK
  have hKnn : ∀ y w, 0 ≤ K y w := fun y w =>
    iterP_nonneg hP0 (fun v => by split_ifs <;> norm_num) j y
  have hKsum : ∀ y, ∑ w, |K y w| ≤ 1 := fun y => by
    have h1 : ∑ w, |K y w| = iterP (walkOf W) j (fun _ => 1) y := by
      rw [iterP_eq_sum]
      exact sum_congr rfl fun w _ => by rw [abs_of_nonneg (hKnn y w), mul_one]
    rw [h1]
    exact (le_abs_self _).trans (abs_iterP_le hP0 hP1 zero_le_one (fun _ => by simp) j y)
  have hadj : ∀ u v, walkOf W u v ≠ 0 → (Q n).Adj u v := fun u v huv => by
    refine (mem_cubeHor (hW.mem_of_ne fun h0 => huv ?_)).1
    unfold walkOf; rw [h0, zero_div]
  have hKle : ∀ y w, K y w ≤ (n : ℝ) ^ (-p') := fun y w => by
    have h1 := dispersion_explicit (n := n) (pos := fun v : V n => v) (P := walkOf W) (c₀ := 1)
      ha hp'0 le_rfl hj hnj hP0 hP1 hadj (fun u x => by
        rw [filter_eq' univ x, if_pos (mem_univ x), sum_singleton, one_mul]
        unfold walkOf
        rcases (hW.wdeg_nonneg u).eq_or_lt with h0 | h0
        · rw [← h0, div_zero]; positivity
        · rw [div_le_iff₀ h0]; exact H.trans u x) le_rfl y w
    convert h1
  have hKfar : ∀ y w, K y w ≠ 0 → hammingDist y w ≤ j := fun y w hyw => by
    obtain ⟨p, hp⟩ := exists_walk_of_iterP hadj w j y (by convert hyw)
    exact (hammingDist_le_length p).trans hp.le
  -- properties of `ξ`
  have hξb : ∀ v ω, |ξ v ω| ≤ (n : ℝ) ^ (C + 1) := fun v ω => by
    have h1 : |ξ v ω| ≤ 3 * C₀ := by
      simp only [hξ]
      by_cases hv : v ∈ act
      · have h2 := H.deg_low v hv
        have h3 : |sgn v| = 1 := by unfold sgn; split_ifs <;> simp
        rw [if_pos hv, abs_div, abs_div, abs_mul, h3, one_mul,
          abs_of_pos (show 0 < wdeg W v by linarith), abs_of_pos hh, div_le_iff₀ hh,
          div_le_iff₀ (by linarith)]
        have h4 := H.small ω v hv
        have h5 : 0 ≤ C₀ * h := by positivity
        nlinarith
      · rw [if_neg hv]; simp; positivity
    calc |ξ v ω| ≤ n := h1.trans hnC
      _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpowle : (n : ℝ) ^ C ≤ (n : ℝ) ^ (C + 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hξd : ∀ v, Pr.DependsOn (ξ v) (I' v) := fun v ω η he => by
    simp only [hξ]
    by_cases hv : v ∈ act
    · rw [if_pos hv, if_pos hv, H.reads v hv ω η fun i hi => he i (by
        simp only [hI', if_pos hv]; exact hi)]
    · rw [if_neg hv, if_neg hv]
  have hI'c : ∀ v, ((I' v).card : ℝ) ≤ (n : ℝ) ^ C := fun v => by
    simp only [hI']
    split_ifs with hv
    · exact H.read_card v hv
    · simp; positivity
  have hI'm : ∀ i, ((univ.filter fun v => i ∈ I' v).card : ℝ) ≤ (n : ℝ) ^ C := fun i => by
    refine le_trans ?_ (H.read_mult i)
    have : (univ.filter fun v => i ∈ I' v) ⊆ act.filter fun v => i ∈ I v := fun v hv => by
      have hv' := (mem_filter.1 hv).2
      simp only [hI'] at hv'
      split_ifs at hv' with ha'
      · exact mem_filter.2 ⟨ha', hv'⟩
      · simp at hv'
    exact_mod_cast (card_le_card this).trans (le_of_eq (by congr))
  have hmean : ((univ.filter fun v => Pr.expect (ξ v) ≠ 0).card : ℝ) ≤ (n : ℝ) ^ (C + 1) := by
    refine le_trans ?_ (H.mean.trans hpowle)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
    have hv' := (mem_filter.1 hv).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hcon
    rw [not_and_or, not_not] at hcon
    refine hv' ?_
    by_cases ha' : v ∈ act
    · have h0 : Pr.expect (z v) = 0 := hcon.resolve_left (not_not.2 ha')
      have h1 : ξ v = fun ω => sgn v / wdeg W v / h * z v ω := by
        funext ω; simp only [hξ, if_pos ha']; ring
      rw [h1, expect_smul, h0, mul_zero]
    · have h1 : ξ v = fun _ => 0 := by funext ω; simp only [hξ, if_neg ha']; simp
      rw [h1, Pr.expect_const]
  -- the tests
  let bad : V n → Pr.Outcome → Prop := fun y ω =>
    (n : ℝ) ^ (-(B + 1)) < |∑ v, K y v * ξ v ω|
  let J : V n → Finset Pr.ι := fun y => (univ.filter fun v => K y v ≠ 0).biUnion I'
  have hpow : ((n : ℝ) + 1) ^ j * (n : ℝ) ^ C ≤ (n : ℝ) ^ (C + 2 * j + 1) := by
    have h1 : ((n : ℝ) + 1) ^ j ≤ ((n : ℝ) ^ 2) ^ j :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) j
    have h2 : ((n : ℝ) ^ 2) ^ j = (n : ℝ) ^ (2 * (j : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    calc _ ≤ ((n : ℝ) ^ 2) ^ j * (n : ℝ) ^ C := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) ^ (C + 2 * j) := by rw [h2, ← Real.rpow_add hn0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hballs : ∀ x : V n, ((univ.filter fun u : V n => hammingDist x u ≤ j).card : ℝ) ≤
      ((n : ℝ) + 1) ^ j := fun x => by exact_mod_cast RuskeySavage.card_ball_le x j
  have hfam : TestFamily (C + 2 * j + 1) n Pr bad := by
    refine ⟨J, fun _ => True, fun _ => 0, fun y ω η he => ?_, fun y _ => ⟨?_, ?_⟩, fun i => ?_, ?_,
      fun y hy => absurd trivial hy⟩
    · have h1 : ∀ v, K y v * ξ v ω = K y v * ξ v η := fun v => by
        by_cases hv : K y v = 0
        · rw [hv, zero_mul, zero_mul]
        · rw [hξd v ω η fun i hi => he i (mem_coe.2 (mem_biUnion.2
            ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩, hi⟩))]
      simp only [bad, h1]
    · calc ((J y).card : ℝ) ≤ ∑ v ∈ univ.filter (fun v => K y v ≠ 0), ((I' v).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _v ∈ univ.filter (fun v => K y v ≠ 0), (n : ℝ) ^ C := sum_le_sum fun v _ => hI'c v
        _ = (univ.filter fun v => K y v ≠ 0).card * (n : ℝ) ^ C := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) ^ j * (n : ℝ) ^ C := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ (hballs y)) (by positivity)
            exact_mod_cast card_le_card fun v hv =>
              mem_filter.2 ⟨mem_univ _, hKfar y v (mem_filter.1 hv).2⟩
        _ ≤ _ := hpow
    · refine (mean_explicit hn8 (C := C + 1) (p := B + 1) (by linarith) (by linarith) Pr ξ I' (K y)
        hξb hξd (fun v => (hI'c v).trans hpowle) (fun i => (hI'm i).trans hpowle) hmean
        ((hKsum y).trans (Real.one_le_rpow hn1 (by linarith))) (fun v => ?_)).trans
        (two_exp_le (by linarith))
      rw [abs_of_nonneg (hKnn y v)]
      refine (hKle y v).trans_eq ?_
      rw [hp']; congr 1; ring
    · refine (Nat.cast_le.2 (card_le_card (t := (univ.filter fun v => i ∈ I' v).biUnion fun v =>
          univ.filter fun y : V n => hammingDist v y ≤ j) fun y hy => ?_)).trans ?_
      · have hy' : i ∈ J y := by simpa only [mem_filter, mem_univ, true_and] using hy
        obtain ⟨v, hv, hiv⟩ := mem_biUnion.1 hy'
        refine mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hiv⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        rw [hammingDist_comm]; exact hKfar y v (mem_filter.1 hv).2
      calc (((univ.filter fun v => i ∈ I' v).biUnion fun v =>
            univ.filter fun y : V n => hammingDist v y ≤ j).card : ℝ)
          ≤ ∑ v ∈ univ.filter (fun v => i ∈ I' v),
              ((univ.filter fun y : V n => hammingDist v y ≤ j).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _v ∈ univ.filter (fun v => i ∈ I' v), ((n : ℝ) + 1) ^ j :=
            sum_le_sum fun v _ => hballs v
        _ = (univ.filter fun v => i ∈ I' v).card * ((n : ℝ) + 1) ^ j := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ C * ((n : ℝ) + 1) ^ j := mul_le_mul_of_nonneg_right (hI'm i) (by positivity)
        _ = ((n : ℝ) + 1) ^ j * (n : ℝ) ^ C := mul_comm _ _
        _ ≤ _ := hpow
    · simp; positivity
  obtain ⟨ω, hω⟩ := hn₂ n hnn₂ Pr (V n) inferInstance bad hfam
  refine ⟨ω, fun y => ?_⟩
  have h1 : |∑ v, K y v * ξ v ω| ≤ (n : ℝ) ^ (-(B + 1)) := not_lt.1 (hω y)
  have h2 : iterP (walkOf W) j (fun w => sgn w * (if w ∈ act then z w ω else 0) / wdeg W w) y =
      h * ∑ v, K y v * ξ v ω := by
    have h3 : (fun w => sgn w * (if w ∈ act then z w ω else 0) / wdeg W w) =
        fun w => h * ξ w ω := by
      funext w; simp only [hξ]; rw [mul_div_cancel₀ _ hh.ne']
    rw [h3, iterP_smul, iterP_eq_sum]
  rw [h2, abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left h1 hh.le

/-! ## The lemma -/

/-- **The small-change lemma**, deterministic part: from a good state to the corrected weight. -/
theorem small_change (hn : 3 ≤ n) {a B C C₀ h K : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hh : 0 < h)
    {o : Option (Fin n)} {act : Finset (V n)} {W : Sym2 (V n) → ℝ} {Pr : FinProd}
    {I : V n → Finset Pr.ι} {z : V n → Pr.Outcome → ℝ} (H : SmallHyp a B C C₀ h o act W Pr I z)
    {j : ℕ} (hK : 10 * (3 * C₀ * j + 1) ≤ K) (hKh : K * h ≤ 1 / 2) {ω : Pr.Outcome}
    (hω : ∀ y, |iterP (walkOf W) j
      (fun w => sgn w * (if w ∈ act then z w ω else 0) / wdeg W w) y| ≤ h * (n : ℝ) ^ (-(B + 1))) :
    ∃ W' : Sym2 (V n) → ℝ, IsWeight (cubeHor o) W' ∧ (∀ e, W' e = 0 ↔ W e = 0) ∧
      (∀ v ∈ act, wdeg W' v = wdeg W v + z v ω) ∧ (∀ e, |W' e - W e| ≤ K * h * W e) ∧
      (∀ u v, W' s(u, v) ≤ 3 * (n : ℝ) ^ (-a) * wdeg W' u) ∧
      ∀ j, ∀ c : ℝ, 0 ≤ c → HasGap (restrictTo W (region o j)) c →
        HasGap (restrictTo W' (region o j)) (c / 3) := by
  classical
  have hW := H.weight
  set z' : V n → ℝ := fun v => if v ∈ act then z v ω else 0 with hz'
  have hz0 : ∀ v ∉ act, z' v = 0 := fun v hv => by simp only [hz', if_neg hv]
  have hzs : ∀ v, |z' v| ≤ C₀ * h := fun v => by
    simp only [hz']; split_ifs with hv
    · exact H.small ω v hv
    · rw [abs_zero]; positivity
  have hbal : ∀ b, ∑ v ∈ region o b, sgn v * z' v = 0 := fun b => by
    rw [← H.balance ω b, inter_comm, ← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun v _ => by simp only [hz']; split_ifs <;> simp
  choose L hLd hLb using fun b => region_correction hn hB hC₀ hh.le hW H.active H.deg_low
    H.deg_high b (H.gap b) hz0 hzs (hbal b) j hω
  have hKh0 : 0 ≤ K * h := by
    have : 0 ≤ 10 * (3 * C₀ * j + 1) := by positivity
    exact mul_nonneg (this.trans hK) hh.le
  have hLb' : ∀ b e, |L b e| ≤ K * h * restrictTo W (region o b) e := fun b e =>
    (hLb b e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hh.le)
      ((isWeight_restrictTo hW _).nonneg e))
  -- glue the two regions; in one region the two corrections agree and only one is used
  set D : Sym2 (V n) → ℝ := fun e =>
    if ∀ v ∈ e, v ∈ region o false then L false e else L true e with hD
  have hL0 : ∀ b u v, u ∉ region o b → L b s(u, v) = 0 := fun b u v hu => by
    have h1 := hLb' b s(u, v)
    rw [restrict_mk hW, if_neg hu, mul_zero] at h1
    exact abs_nonpos_iff.1 h1
  have hregion : ∀ v, v ∈ region o false ∨ v ∈ region o true := fun v => by
    have := mem_region_regBit o v
    cases hb : regBit o v <;> rw [hb] at this <;> simp [this]
  have hDb : ∀ e, |D e| ≤ K * h * W e := fun e => by
    have h1 : ∀ b, restrictTo W (region o b) e ≤ W e := fun b => by
      unfold restrictTo; split_ifs <;> [exact le_rfl; exact hW.nonneg e]
    simp only [hD]
    split_ifs
    · exact (hLb' false e).trans (mul_le_mul_of_nonneg_left (h1 _) hKh0)
    · exact (hLb' true e).trans (mul_le_mul_of_nonneg_left (h1 _) hKh0)
  have hDd : ∀ v, ∑ u, D s(v, u) = z' v := fun v => by
    by_cases hv : v ∈ region o false
    · have h1 : ∀ u, D s(v, u) = L false s(v, u) := fun u => by
        simp only [hD]
        split_ifs with hc
        · rfl
        · have hu : u ∉ region o false := fun hu => hc fun w hw => by
            rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
          have hW0 : W s(v, u) = 0 := by
            by_contra hne
            exact hu (((mem_cubeHor (hW.mem_of_ne hne)).2 false).1 hv)
          have h2 : ∀ b, L b s(v, u) = 0 := fun b => by
            have h3 := hLb' b s(v, u)
            have h4 : restrictTo W (region o b) s(v, u) = 0 := by
              rw [restrict_mk hW, hW0, ite_self]
            rw [h4, mul_zero] at h3
            exact abs_nonpos_iff.1 h3
          rw [h2, h2]
      simp only [h1]
      rw [hLd false v, if_pos hv]
    · have h1 : ∀ u, D s(v, u) = L true s(v, u) := fun u => by
        simp only [hD]
        rw [if_neg fun hc => hv (hc v (Sym2.mem_mk_left _ _))]
      simp only [h1]
      rw [hLd true v, if_pos ((hregion v).resolve_left hv)]
  set W' : Sym2 (V n) → ℝ := fun e => W e + D e with hW'
  have hlow : ∀ e, (1 - K * h) * W e ≤ W' e := fun e => by
    have := (abs_le.1 (hDb e)).1
    simp only [hW']; linarith
  have hhigh : ∀ e, W' e ≤ (1 + K * h) * W e := fun e => by
    have := (abs_le.1 (hDb e)).2
    simp only [hW']; linarith
  have hzero : ∀ e, W e = 0 → W' e = 0 := fun e he => by
    have h1 := hlow e
    have h2 := hhigh e
    rw [he, mul_zero] at h1 h2
    exact le_antisymm h2 h1
  have hW'0 : ∀ e, 0 ≤ W' e := fun e =>
    (mul_nonneg (by linarith) (hW.nonneg e)).trans (hlow e)
  have hdeg : ∀ v, wdeg W' v = wdeg W v + z' v := fun v => by
    unfold wdeg; simp only [hW']; rw [sum_add_distrib, hDd v]
  have hdlow : ∀ v, (1 - K * h) * wdeg W v ≤ wdeg W' v := fun v => by
    unfold wdeg; rw [mul_sum]; exact sum_le_sum fun u _ => hlow _
  refine ⟨W', ⟨hW'0, fun e he => hzero e (hW.off e he)⟩, fun e => ⟨fun he => ?_, hzero e⟩,
    fun v hv => ?_, fun e => ?_, fun u v => ?_, fun b c hc0 hg f => ?_⟩
  · have h1 := hlow e
    rw [he] at h1
    have h2 := hW.nonneg e
    nlinarith
  · rw [hdeg]; simp only [hz', if_pos hv]
  · simp only [hW', add_sub_cancel_left]; exact hDb e
  · have h1 := H.trans u v
    have h2 := hdlow u
    have h3 : 0 ≤ (n : ℝ) ^ (-a) := by positivity
    have h4 := hW.wdeg_nonneg u
    have h5 : 0 ≤ (n : ℝ) ^ (-a) * wdeg W u := mul_nonneg h3 h4
    calc W' s(u, v) ≤ (1 + K * h) * W s(u, v) := hhigh _
      _ ≤ (1 + K * h) * ((n : ℝ) ^ (-a) * wdeg W u) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 3 * (1 - K * h) * ((n : ℝ) ^ (-a) * wdeg W u) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = 3 * (n : ℝ) ^ (-a) * ((1 - K * h) * wdeg W u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · -- the spectral gap in a region
    obtain ⟨q, hq⟩ := hg f
    refine ⟨q, ?_⟩
    set X := restrictTo W (region o b) with hX
    set X' := restrictTo W' (region o b) with hX'
    have hXw : IsWeight (cubeHor o) X := isWeight_restrictTo hW _
    have r1 : ∀ e, (1 - K * h) * X e ≤ X' e := fun e => by
      simp only [hX, hX']; unfold restrictTo; split_ifs
      · exact hlow e
      · rw [mul_zero]
    have r2 : ∀ e, X' e ≤ (1 + K * h) * X e := fun e => by
      simp only [hX, hX']; unfold restrictTo; split_ifs
      · exact hhigh e
      · rw [mul_zero]
    have s1 : (1 - K * h) * energy X f ≤ energy X' f := by
      unfold energy; rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (r1 e) (sqDiff_nonneg f e)
    have s2 : ∑ v, wdeg X' v * (f v - q) ^ 2 ≤
        (1 + K * h) * ∑ v, wdeg X v * (f v - q) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      unfold wdeg; rw [mul_sum]; exact sum_le_sum fun u _ => r2 _
    set T := ∑ v, wdeg X v * (f v - q) ^ 2
    have hT : 0 ≤ T := sum_nonneg fun v _ => mul_nonneg (hXw.wdeg_nonneg v) (sq_nonneg _)
    have hcT : 0 ≤ c * T := mul_nonneg hc0 hT
    calc c / 3 * ∑ v, wdeg X' v * (f v - q) ^ 2 ≤ c / 3 * ((1 + K * h) * T) :=
          mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = (1 + K * h) / 3 * (c * T) := by ring
      _ ≤ (1 - K * h) * (c * T) := mul_le_mul_of_nonneg_right (by linarith) hcT
      _ ≤ (1 - K * h) * energy X f := mul_le_mul_of_nonneg_left hq (by linarith)
      _ ≤ _ := s1

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs

/-- **The small-change lemma** as stated in `RuskeySavage/Statements/Tools`, with `K = max(1, 10 (3 C₀ j + 1))`. -/
theorem toolSmall : ToolSmall := by
  intro a B C C₀ ha hB hC hC₀
  obtain ⟨j, n₁, h₁⟩ := exists_good_state ha hB hC hC₀
  refine ⟨max n₁ 3, max 1 (10 * (3 * C₀ * j + 1)), le_max_left _ _, ?_⟩
  intro n hn h hh hhK o act W Pr I z H
  obtain ⟨ω, hω⟩ := h₁ n ((le_max_left _ _).trans hn) h hh o act W Pr I z H
  set K := max 1 (10 * (3 * C₀ * j + 1))
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKh : K * h ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhK
    linarith
  classical
  obtain ⟨W', q⟩ := small_change ((le_max_right _ _).trans hn) hB.le hC₀.le hh H
    (le_max_right _ _) hKh (fun y => by convert hω y)
  exact ⟨ω, W', q⟩

end Combined
