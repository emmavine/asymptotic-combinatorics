module

public import RuskeySavage.Tools.Choice.FirstTests

@[expose] public section

/-!
# The choice theorem: the global tests with two regions

The classes are now `G × Bool`: a graph and a region of this graph. For a graph `γ` with crossing edges, two
sums are controlled at the scale `m`: the balance of `D - r` on the region `false`, and the balance of
`Z - Y` over the crossing edges.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

/-- Bounded differences for a function that reads at most `N` variables. -/
lemma prob_global (P : FinProd) {f : P.Outcome → ℝ} {I : Finset P.ι} (hf : P.DependsOn f I) {b N t : ℝ}
    (hb : 0 < b) (hN : 0 < N) (hI : (I.card : ℝ) ≤ N)
    (hbd : ∀ i (ω η : P.Outcome), (∀ k, k ≠ i → ω k = η k) → |f ω - f η| ≤ b) (ht : 0 < t) :
    P.prob (fun ω => t < |f ω - P.expect f|) ≤ 2 * Real.exp (-(2 * t ^ 2 / (N * b ^ 2))) := by
  classical
  have h1 : P.BoundedDiff f fun i => if i ∈ I then b else 0 := fun i ω η h => by
    by_cases hi : i ∈ I
    · simp only [if_pos hi]; exact hbd i ω η h
    · simp only [if_neg hi]
      rw [hf ω η fun k hk => h k fun hki => hi (hki ▸ mem_coe.1 hk), sub_self, abs_zero]
  refine (P.prob_mono fun ω hω => hω.le).trans
    (prob_le_two_exp P h1 (V := N * b ^ 2) (by positivity) ?_ ht)
  calc ∑ i, (if i ∈ I then b else 0) ^ 2 = I.card * b ^ 2 := by
        simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI (by positivity)

/-- Numerical conditions for the global tests. -/
structure GlobNum (C p : ℝ) (n : ℕ) : Prop where
  two_le : 2 ≤ n
  log_le : C * (1 + Real.log n) ^ C ≤ n
  const : 4 * C ^ 4 ≤ n
  big : 2 * (n : ℝ) ^ (2 * p + 5 * C + 3) ≤ (2 : ℝ) ^ (freeExp * (n : ℝ))

lemma eventually_globNum {C p : ℝ} (hC : 1 ≤ C) : ∀ᶠ n : ℕ in atTop, GlobNum C p n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : 0 < Real.log 2 * freeExp := log_free_pos
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p + 5 * C + 3) (Real.log 2 * freeExp)
    hb).comp hcast
  have hK : 0 < C * 2 ^ C := by positivity
  have h2 := (isLittleO_log_rpow_rpow_atTop C one_pos).def (inv_pos.2 hK)
  filter_upwards [hcast.eventually h2, hcast.eventually_ge_atTop (Real.exp 1),
    hcast.eventually_ge_atTop (4 * C ^ 4), eventually_ge_atTop 2,
    h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h3 h4 h5 h6 h7
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 h4
  refine ⟨h6, ?_, h5, ?_⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.rpow_one, Real.norm_of_nonneg hn0.le,
      inv_mul_eq_div, le_div_iff₀ hK] at h3
    calc C * (1 + Real.log n) ^ C ≤ C * (2 * Real.log n) ^ C :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
            (by linarith)
      _ = Real.log n ^ C * (C * 2 ^ C) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
      _ ≤ n := h3
  · have hX : (2 : ℝ) ^ (freeExp * (n : ℝ)) = Real.exp (Real.log 2 * freeExp * n) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
    simp only [Function.comp_apply, neg_mul] at h7
    rw [Real.exp_neg, ← hX, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at h7
    linarith

/-- A failure probability `2 exp(-x)` with `x ≥ m n^{-(2p+5C+3)}` is of global type at the scale `m`. -/
lemma global_shape {C p : ℝ} {n : ℕ} (hN : GlobNum C p n) {m x : ℝ}
    (hm : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ m) (hx : m * (n : ℝ) ^ (-(2 * p + 5 * C + 3)) ≤ x) :
    2 * Real.exp (-x) ≤ Real.exp (-m * (n : ℝ) ^ (-(2 * p + 5 * C + 4))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hN.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  set y := m * (n : ℝ) ^ (-(2 * p + 5 * C + 3)) with hy
  have h1 : 2 ≤ y := by
    have h2 := hN.big.trans hm
    have h3 : (n : ℝ) ^ (2 * p + 5 * C + 3) * (n : ℝ) ^ (-(2 * p + 5 * C + 3)) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    calc (2 : ℝ) = 2 * (n : ℝ) ^ (2 * p + 5 * C + 3) * (n : ℝ) ^ (-(2 * p + 5 * C + 3)) := by
          rw [mul_assoc, h3, mul_one]
      _ ≤ y := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : m * (n : ℝ) ^ (-(2 * p + 5 * C + 4)) = y * (n : ℝ)⁻¹ := by
    rw [hy, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 2; ring
  have h5 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]; exact one_div_le_one_div_of_le two_pos hn2
  have h6 : y * (n : ℝ)⁻¹ ≤ y / 2 := by nlinarith
  have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (-x) ≤ Real.exp 1 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = Real.exp (1 + -x) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by rw [neg_mul, h4]; linarith)

namespace ChoiceSys

variable {n : ℕ} {α G : Type} [Fintype α] [DecidableEq α] [DecidableEq G]
  {S : ChoiceSys n α (G × Bool)} {a A C : ℝ}

/-- Balance of the demands on the region `false` of the graph `γ`. -/
noncomputable def bal (S : ChoiceSys n α (G × Bool)) (γ : G) (ω : S.Pr.Outcome) : ℝ :=
  ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)), sgn (S.pos v) * S.D ω v

/-- Pairs `(v, u)` of a crossing edge of `γ`, `v` on the side `false`. -/
noncomputable def crossPairs (S : ChoiceSys n α (G × Bool)) (γ : G) : Finset (α × α) :=
  univ.filter fun q => S.lab q.1 = (γ, false) ∧ S.lab q.2 = (γ, true) ∧ s(q.1, q.2) ∈ S.E

/-- Signed variation of the weight over the crossing edges of `γ`. -/
noncomputable def crossBal (S : ChoiceSys n α (G × Bool)) (γ : G) (ω : S.Pr.Outcome) : ℝ :=
  ∑ q ∈ S.crossPairs γ, sgn (S.pos q.1) * (S.Z ω s(q.1, q.2) - S.Y s(q.1, q.2))

/-- Condition (vi) for a graph with crossing edges, except the mass of `Z`. -/
structure Crossed (S : ChoiceSys n α (G × Bool)) (C : ℝ) (γ : G) (m : ℝ) : Prop where
  big : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ m
  pairs : ((S.crossPairs γ).card : ℝ) ≤ m * (n : ℝ) ^ C
  reads : ∃ I : Finset S.Pr.ι, (I.card : ℝ) ≤ m * (n : ℝ) ^ C ∧ S.Pr.DependsOn (S.bal γ) I

section

variable (hS : S.Hyp a A C) (hC : 1 ≤ C) {p : ℝ} (hN : GlobNum C p n) {γ : G} {m : ℝ}
  (hγ : S.Crossed C γ m)

include hS

lemma expect_bal (γ : G) : S.Pr.expect (S.bal γ) =
    ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)), sgn (S.pos v) * wdeg S.Y v := by
  unfold bal
  rw [expect_sum]
  exact sum_congr rfl fun v _ => by rw [expect_smul]; congr 1; exact cd_dem_mean hS.data v

lemma expect_crossBal (γ : G) : S.Pr.expect (S.crossBal γ) = 0 := by
  unfold crossBal
  rw [expect_sum]
  refine sum_eq_zero fun q _ => ?_
  rw [expect_smul, expect_sub, S.Pr.expect_const]
  have h1 : S.Pr.expect (fun ω => S.Z ω s(q.1, q.2)) = S.Y s(q.1, q.2) := by
    by_cases hY : S.Y s(q.1, q.2) = 0
    · have : ∀ ω, S.Z ω s(q.1, q.2) = 0 := fun ω => by unfold Z; rw [choiceZ_mk, hY]; simp
      simp only [this]; rw [S.Pr.expect_const, hY]
    · obtain ⟨h2, h3⟩ := hS.data.cc_eq _ _ hY
      have h4 : ∀ ω, S.Z ω s(q.1, q.2) =
          S.Y s(q.1, q.2) / S.cc s(q.1, q.2) * (S.el q.1 ω * S.el q.2 ω) := fun ω => by
        unfold Z; rw [choiceZ_mk]; ring
      simp only [h4]
      rw [expect_smul, ← h2, div_mul_cancel₀ _ (by linarith : S.cc s(q.1, q.2) ≠ 0)]
  rw [h1, sub_self, mul_zero]

include hC hN hγ

/-- First global test: the balance of `D - r`. -/
lemma prob_bal_lt : S.Pr.prob (fun ω => m * (n : ℝ) ^ (-p) < |S.bal γ ω - S.Pr.expect (S.bal γ)|) ≤
    Real.exp (-m * (n : ℝ) ^ (-(2 * p + 5 * C + 4))) := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hN.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hγ.big
  obtain ⟨I, hI, hdep⟩ := hγ.reads
  refine (prob_global S.Pr hdep (b := 2 * n) (N := m * (n : ℝ) ^ C) (by linarith) (by positivity) hI
    (fun i ω η h => ?_) (t := m * (n : ℝ) ^ (-p)) (by positivity)).trans
    (global_shape hN hγ.big ?_)
  · -- only the vertices with main variable `i` change
    have h0 : ∀ ω v, 0 ≤ S.D ω v := fun ω v => cd_dem_nonneg hS.data v ω
    have h1 : ∀ v, S.ix v ≠ i → S.D ω v = S.D η v := fun v hv => by
      unfold D; rw [el_congr hS (h _ hv)]
    unfold bal
    rw [← sum_sub_distrib]
    calc |∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)),
          (sgn (S.pos v) * S.D ω v - sgn (S.pos v) * S.D η v)|
        ≤ ∑ v ∈ univ.filter (fun v => S.lab v = (γ, false)),
          |sgn (S.pos v) * S.D ω v - sgn (S.pos v) * S.D η v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ v, |sgn (S.pos v) * S.D ω v - sgn (S.pos v) * S.D η v| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ ≤ ∑ v, (if S.ix v = i then S.D ω v + S.D η v else 0) := sum_le_sum fun v _ => by
          split_ifs with hv
          · have hs : |sgn (S.pos v)| = 1 := by
              rcases sgn_eq (S.pos v) with h | h <;> rw [h] <;> norm_num
            rw [← mul_sub, abs_mul, hs, one_mul]
            exact abs_le.2 ⟨by linarith [h0 ω v, h0 η v], by linarith [h0 ω v, h0 η v]⟩
          · rw [h1 v hv, sub_self, abs_zero]
      _ = ∑ v ∈ univ.filter (fun v => S.ix v = i), S.D ω v +
            ∑ v ∈ univ.filter (fun v => S.ix v = i), S.D η v := by
          rw [← sum_filter, sum_add_distrib]
      _ ≤ n + n := add_le_add ((hS.data.dem_var i ω).trans hN.log_le |> le_trans (le_of_eq (by congr!)))
            ((hS.data.dem_var i η).trans hN.log_le |> le_trans (le_of_eq (by congr!)))
      _ = 2 * n := by ring
  · have e1 : 2 * (m * (n : ℝ) ^ (-p)) ^ 2 / (m * (n : ℝ) ^ C * (2 * n) ^ 2) =
        m * ((n : ℝ) ^ (-(2 * p + C + 2)) / 2) := by
      have h2 : ((n : ℝ) ^ (-p)) ^ 2 = (n : ℝ) ^ (-(2 * p + C + 2)) * ((n : ℝ) ^ C * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1; push_cast; ring
      have h3 : (n : ℝ) ^ C ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      rw [mul_pow, h2]; field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    calc (n : ℝ) ^ (-(2 * p + 5 * C + 3)) ≤ (n : ℝ) ^ (-(2 * p + C + 2) + -1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (n : ℝ) ^ (-(2 * p + C + 2)) * (n : ℝ)⁻¹ := by
          rw [Real.rpow_add hn0, Real.rpow_neg_one]
      _ ≤ (n : ℝ) ^ (-(2 * p + C + 2)) * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← one_div]; exact one_div_le_one_div_of_le two_pos hn2
      _ = _ := by ring

/-- Second global test: the balance of `Z - Y` over the crossing edges. -/
lemma prob_crossBal_lt (ha : 0 < a) : S.Pr.prob (fun ω => m * (n : ℝ) ^ (-p) < |S.crossBal γ ω|) ≤
    Real.exp (-m * (n : ℝ) ^ (-(2 * p + 5 * C + 4))) := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hN.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by have := hN.two_le; omega
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hγ.big
  set I := (S.crossPairs γ).image (fun q => S.ix q.1) ∪ (S.crossPairs γ).image (fun q => S.ix q.2)
    with hI
  have hIc : (I.card : ℝ) ≤ 2 * (m * (n : ℝ) ^ C) := by
    have h1 : I.card ≤ (S.crossPairs γ).card + (S.crossPairs γ).card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have h2 : (I.card : ℝ) ≤ (S.crossPairs γ).card + (S.crossPairs γ).card := by exact_mod_cast h1
    linarith [hγ.pairs]
  have hZdep : ∀ {ω η : S.Pr.Outcome} {u v : α}, ω (S.ix u) = η (S.ix u) → ω (S.ix v) = η (S.ix v) →
      S.Z ω s(u, v) = S.Z η s(u, v) := fun hu hv => by
    unfold Z; rw [choiceZ_mk, choiceZ_mk, el_congr hS hu, el_congr hS hv]
  have hdep : S.Pr.DependsOn (S.crossBal γ) I := fun ω η h => sum_congr rfl fun q hq => by
    rw [hZdep (h _ (mem_coe.2 (mem_union_left _ (mem_image_of_mem _ hq))))
      (h _ (mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hq))))]
  -- `0 ≤ Z ≤ C²`
  have hZ0 : ∀ ω e, 0 ≤ S.Z ω e := fun ω e => (cd_Z_weight hS.data ω).nonneg e
  have hZle : ∀ ω u v, S.Z ω s(u, v) ≤ C ^ 2 := fun ω u v => by
    have h1 : S.Z ω s(u, v) ≤ S.Y s(u, v) * (S.el u ω * S.el v ω) := by
      unfold Z; rw [choiceZ_mk]
      exact div_le_self (mul_nonneg (hS.data.weight.nonneg _)
        (mul_nonneg (hS.data.el_nonneg u ω) (hS.data.el_nonneg v ω))) (cd_cc_one_le hS.data _)
    have h2 : (n : ℝ) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h3 := cd_dem_le hS.data u ω
    have h4 := cd_dem_le hS.data v ω
    have h5 := cd_dem_nonneg hS.data u ω
    have h6 := cd_dem_nonneg hS.data v ω
    calc S.Z ω s(u, v) ≤ S.Y s(u, v) * (S.el u ω * S.el v ω) := h1
      _ ≤ (n : ℝ) ^ (-a) * (wdeg S.Y u * wdeg S.Y v) * (S.el u ω * S.el v ω) :=
          mul_le_mul_of_nonneg_right (hS.data.quot u v)
            (mul_nonneg (hS.data.el_nonneg u ω) (hS.data.el_nonneg v ω))
      _ = (n : ℝ) ^ (-a) * ((wdeg S.Y u * S.el u ω) * (wdeg S.Y v * S.el v ω)) := by ring
      _ ≤ 1 * (C * C) := mul_le_mul h2 (mul_le_mul h3 h4 h6 (by linarith))
          (mul_nonneg h5 h6) zero_le_one
      _ = _ := by ring
  -- number of crossing pairs that read a given variable
  have hcount : ∀ i, (((S.crossPairs γ).filter fun q => S.ix q.1 = i ∨ S.ix q.2 = i).card : ℝ) ≤
      2 * ((n : ℝ) ^ C * (n : ℝ) ^ C) := fun i => by
    have hsub : ((S.crossPairs γ).filter fun q => S.ix q.1 = i ∨ S.ix q.2 = i) ⊆
        ((univ.filter fun v => S.ix v = i).biUnion fun v => (gnbr S.E v).image fun u => (v, u)) ∪
          ((univ.filter fun u => S.ix u = i).biUnion fun u => (gnbr S.E u).image fun v => (v, u)) := by
      rintro ⟨v, u⟩ hq
      obtain ⟨hq, hi⟩ := mem_filter.1 hq
      have hE : s(v, u) ∈ S.E := (mem_filter.1 hq).2.2.2
      rcases hi with hi | hi
      · exact mem_union_left _ (mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hi⟩,
          mem_image.2 ⟨u, mem_gnbr.2 hE, rfl⟩⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, hi⟩,
          mem_image.2 ⟨v, mem_gnbr.2 (by rwa [Sym2.eq_swap]), rfl⟩⟩)
    have hbd : ∀ F : α → α → α × α, (((univ.filter fun v => S.ix v = i).biUnion fun v =>
        (gnbr S.E v).image (F v)).card : ℝ) ≤ (n : ℝ) ^ C * (n : ℝ) ^ C := fun F => by
      calc (((univ.filter fun v => S.ix v = i).biUnion fun v => (gnbr S.E v).image (F v)).card : ℝ)
          ≤ ∑ v ∈ univ.filter (fun v => S.ix v = i), (((gnbr S.E v).image (F v)).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _v ∈ univ.filter (fun v => S.ix v = i), (n : ℝ) ^ C := sum_le_sum fun v _ =>
            (Nat.cast_le.2 (card_image_le.trans (card_gnbr_le S.E v))).trans (hS.data.degree v)
        _ = (univ.filter fun v => S.ix v = i).card * (n : ℝ) ^ C := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_trans (le_of_eq (by congr!)) (hS.data.var_card i)) (by positivity)
    have h1 : (((S.crossPairs γ).filter fun q => S.ix q.1 = i ∨ S.ix q.2 = i).card : ℝ) ≤ _ :=
      Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))
    push_cast at h1
    linarith [hbd fun v u => (v, u), hbd fun u v => (v, u)]
  set b : ℝ := 2 * ((n : ℝ) ^ C * (n : ℝ) ^ C) * C ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hE0 := expect_crossBal hS γ
  have hmain := prob_global S.Pr hdep hb0 (N := 2 * (m * (n : ℝ) ^ C)) (by positivity) hIc
    (fun i ω η h => ?_) (t := m * (n : ℝ) ^ (-p)) (by positivity)
  · simp only [hE0, sub_zero] at hmain
    refine hmain.trans (global_shape hN hγ.big ?_)
    have e1 : 2 * (m * (n : ℝ) ^ (-p)) ^ 2 / (2 * (m * (n : ℝ) ^ C) * b ^ 2) =
        m * ((n : ℝ) ^ (-(2 * p + 5 * C)) / (4 * C ^ 4)) := by
      have h2 : ((n : ℝ) ^ (-p)) ^ 2 = (n : ℝ) ^ (-(2 * p + 5 * C)) *
          ((n : ℝ) ^ C * (n : ℝ) ^ C * (n : ℝ) ^ C * (n : ℝ) ^ C * (n : ℝ) ^ C) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0, ← Real.rpow_add hn0,
          ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1; push_cast; ring
      have h3 : (n : ℝ) ^ C ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      have h4 : C ≠ 0 := by linarith
      rw [mul_pow, h2, hb]; field_simp; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    have hC4 : 0 < 4 * C ^ 4 := by positivity
    calc (n : ℝ) ^ (-(2 * p + 5 * C + 3)) ≤ (n : ℝ) ^ (-(2 * p + 5 * C) + -1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (n : ℝ) ^ (-(2 * p + 5 * C)) * (n : ℝ)⁻¹ := by
          rw [Real.rpow_add hn0, Real.rpow_neg_one]
      _ ≤ (n : ℝ) ^ (-(2 * p + 5 * C)) * (4 * C ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hC4 hN.const) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]
  · unfold crossBal
    rw [← sum_sub_distrib]
    calc |∑ q ∈ S.crossPairs γ, (sgn (S.pos q.1) * (S.Z ω s(q.1, q.2) - S.Y s(q.1, q.2)) -
          sgn (S.pos q.1) * (S.Z η s(q.1, q.2) - S.Y s(q.1, q.2)))|
        ≤ ∑ q ∈ S.crossPairs γ, |sgn (S.pos q.1) * (S.Z ω s(q.1, q.2) - S.Y s(q.1, q.2)) -
          sgn (S.pos q.1) * (S.Z η s(q.1, q.2) - S.Y s(q.1, q.2))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S.crossPairs γ, (if S.ix q.1 = i ∨ S.ix q.2 = i then C ^ 2 else 0) :=
          sum_le_sum fun q _ => by
            rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
            have hs : |sgn (S.pos q.1)| = 1 := by
              rcases sgn_eq (S.pos q.1) with h | h <;> rw [h] <;> norm_num
            rw [hs, one_mul]
            split_ifs with hi
            · exact abs_le.2 ⟨by linarith [hZ0 ω s(q.1, q.2), hZle η q.1 q.2],
                by linarith [hZ0 η s(q.1, q.2), hZle ω q.1 q.2]⟩
            · rw [not_or] at hi
              rw [hZdep (h _ hi.1) (h _ hi.2), sub_self, abs_zero]
      _ = ((S.crossPairs γ).filter fun q => S.ix q.1 = i ∨ S.ix q.2 = i).card * C ^ 2 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ b := mul_le_mul_of_nonneg_right (hcount i) (by positivity)

end

end ChoiceSys

end Combined.Proofs
