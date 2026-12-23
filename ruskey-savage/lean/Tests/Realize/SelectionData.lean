module

public import Tests.Realize.UncoveredVertices
public import RuskeySavage.Grid.Extremes.Main
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# The selection data (D1) to (D4) with many holes

For the matching `MH` of `Tests/Realize/UncoveredVertices.lean`, with holes of density `1/16`:

* `rankData_MH`: `RankData` holds (output of the sections on the reserve and on the ordering), with `f = w x ≠ 0` and
  `B ≠ 0`;
* `drawData_MH`: `DrawData B₀` holds for every `B₀ ≥ 2` and `m` large. (D4) is deduced from the lemma on extreme ranks
  (`Extremes.stepExtremes`);
* `cycle_MH`: (D4) is not vacuous: if the whole support of `x` is selected, `M ∪ G` has cycles (one hexagon in
  every fibre of class `0`), and all of them go through two double holes.

The rank is `2` at the even covered vertices and at the odd holes, `0` at the odd covered vertices and at the
even holes. No prescription is special, and none has equal ranks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize.Holes

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n m : ℕ} (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n)

include ix in
lemma dim_eq : n = 3 + 3 * m := by
  have := Fintype.card_congr ix
  simpa [Fintype.card_sum, Fintype.card_prod] using this.symm

/-- Being a hole. -/
def isH (v : V n) : Prop := md (cl ix v) (ac ix v) = none

instance (v : V n) : Decidable (isH ix v) := by unfold isH; infer_instance

/-- The ranks. -/
def kH (v : V n) : ℝ := if isH ix v then (if IsEvenV v then 0 else 2) else (if IsEvenV v then 2 else 0)

lemma bdem_MH (v : V n) : bdem (MH ix) v = if isH ix v then 2 else 1 := by
  unfold bdem isH; rw [deg_MH]; split_ifs <;> rfl

lemma isH_class {v : V n} (h : isH ix v) : cl ix v = 0 := hole_class _ _ h

lemma isH_iff {v : V n} (h : cl ix v = 0) : isH ix v ↔ md 0 (ac ix v) = none := by
  unfold isH; rw [h]

/-- The two ends of a free edge are not both holes. -/
lemma not_both {u v : V n} (h : (Q n).Adj u v) (hu : isH ix u) : ¬ isH ix v := by
  obtain ⟨j, rfl⟩ := adj_iff_flip.1 h
  exact not_both_holes ix hu

/-- An edge of the support of `x` joins a hole and a covered vertex, and is free. -/
lemma xH_edge {u v : V n} (h : xH ix s(u, v) ≠ 0) : s(u, v) ∈ freeE (MH ix) ∧
    (isH ix u ↔ ¬ isH ix v) ∧ cl ix u = 0 ∧ cl ix v = 0 ∧ xH ix s(u, v) = 1 / 2 := by
  obtain ⟨w, i, hc, he, h1, h2⟩ := xH_ne ix h
  obtain ⟨h3, h4⟩ := ed_hole _ _ he
  have hc' : cl ix (fl (ix (Sum.inl i)) w) = 0 := by rw [cl_inl, hc]
  have hfree : s(w, fl (ix (Sum.inl i)) w) ∈ freeE (MH ix) := (free_inl ix).2 (by rw [hc]; exact h3)
  have hH : isH ix w ↔ ¬ isH ix (fl (ix (Sum.inl i)) w) := by
    rw [isH_iff ix hc, isH_iff ix hc', ac_inl]; exact h4
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfree, hH, hc, hc', h2⟩
  · refine ⟨by rw [Sym2.eq_swap]; exact hfree, ?_, hc', hc, h2⟩
    tauto

/-! ## Bounds -/

/-- The bounds used below, for `n` large. -/
structure Big (n m : ℕ) : Prop where
  hm : 0 < m
  hn : 300 ≤ n
  hδ : 20 * deltaP n ≤ 1

lemma xd_hole {a : B3} (h : md 0 a = none) : xd a = 1 := by unfold xd; rw [hole_two a h]; norm_num

lemma xd_cov {a : B3} (h : md 0 a ≠ none) : 0 ≤ xd a ∧ xd a ≤ 1 / 2 := by
  have := cov_one a h
  have h1 : ((univ.filter fun i => ed a i = true).card : ℝ) ≤ 1 := by exact_mod_cast this
  unfold xd
  exact ⟨by positivity, by linarith⟩

variable {ix}

lemma Big.w (h : Big n m) : 1 / 2 ≤ wP n ∧ wP n ≤ 1 := by
  have h1 := deltaP_pos (show 1 ≤ n by have := h.hn; omega)
  have h2 := h.hδ
  unfold wP; constructor <;> linarith

lemma Big.r0 (h : Big n m) (a : B3) : 1 / 2 ≤ r0 n a ∧ r0 n a ≤ 2 := by
  obtain ⟨h1, h2⟩ := h.w
  unfold Holes.r0
  by_cases ha : md 0 a = none
  · rw [if_pos ha, xd_hole ha]; constructor <;> linarith
  · rw [if_neg ha]
    obtain ⟨h3, h4⟩ := xd_cov ha
    constructor <;> nlinarith

lemma Big.zw (h : Big n m) (a : B3) (c c' : Kl) : 1 / 8 ≤ zw n a c c' ∧ zw n a c c' ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.r0 a
  have hn : (300 : ℝ) ≤ n := by exact_mod_cast h.hn
  have e1 : (0 : ℝ) ≤ 1 / n := by positivity
  have e2 : (1 : ℝ) / n ≤ 1 / 300 := one_div_le_one_div_of_le (by norm_num) hn
  have h3 : rz n a ≤ 2 ∧ 49 / 100 ≤ rz n a := by
    unfold rz
    split_ifs
    · rw [show (3 : ℝ) / n = 3 * (1 / n) by ring]; constructor <;> linarith
    · rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]; constructor <;> linarith
  unfold Holes.zw
  split_ifs
  · constructor <;> linarith
  · rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]; constructor <;> linarith

/-- On the free edges, `Y` is between `1/(4n)` and `4/n`. -/
lemma YH_bounds (h : Big n m) (hdim : n = 3 + 3 * m) {e : Sym2 (V n)} (he : e ∈ freeE (MH ix)) :
    1 / (4 * (n : ℝ)) ≤ YH ix e ∧ YH ix e ≤ 4 / n := by
  have hn : (300 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hm : (0 : ℝ) < m := by exact_mod_cast h.hm
  have hnm : (n : ℝ) = 3 + 3 * m := by exact_mod_cast hdim
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨j, rfl⟩ := adj_iff_flip.1 (show (Q n).Adj u v from (mem_freeE.1 he).1)
    obtain ⟨i | p, rfl⟩ := ix.surjective j
    · have h1 := (free_inl ix).1 he
      rw [show RuskeySavage.flip (ix (Sum.inl i)) u = fl (ix (Sum.inl i)) u from rfl, YH_inl, if_neg h1]
      constructor
      · exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    · obtain ⟨h1, h2⟩ := h.zw (ac ix u) (cl ix u) (cl ix u + sg p.1)
      rw [show RuskeySavage.flip (ix (Sum.inr p)) u = fl (ix (Sum.inr p)) u from rfl, YH_inr]
      constructor
      · rw [div_le_div_iff₀ (by linarith) hm]; nlinarith
      · rw [div_le_div_iff₀ hm (by linarith)]; nlinarith

lemma YH_weight (h : Big n m) (hdim : n = 3 + 3 * m) : IsWeight (freeE (MH ix)) (YH ix) := by
  have hn : (300 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hoff : ∀ e, e ∉ freeE (MH ix) → YH ix e = 0 := by
    intro e he
    by_contra h0
    obtain ⟨v, j, rfl, hj⟩ := symW_ne h0
    obtain ⟨i | p, rfl⟩ := ix.surjective j
    · refine he ((free_inl ix).2 fun hmd => hj ?_)
      simp [yD, hmd]
    · exact he (free_inr ix)
  refine ⟨fun e => ?_, hoff⟩
  by_cases he : e ∈ freeE (MH ix)
  · exact le_trans (by positivity) (YH_bounds h hdim he).1
  · rw [hoff e he]

lemma YH_deg_bounds (h : Big n m) (v : V n) : 1 / 2 ≤ wdeg (YH ix) v ∧ wdeg (YH ix) v ≤ 2 := by
  rw [YH_deg ix h.hm]
  split_ifs
  · exact h.r0 _
  · norm_num

/-- `deg Y = b - w deg x`. -/
lemma YH_total (h : Big n m) (v : V n) :
    wdeg (YH ix) v = bdem (MH ix) v - wP n * wdeg (xH ix) v := by
  rw [YH_deg ix h.hm, xH_deg, bdem_MH]
  by_cases hc : cl ix v = 0
  · simp only [hc, if_true, r0, isH_iff ix hc]
    split_ifs <;> push_cast <;> ring
  · have : ¬ isH ix v := fun hh => hc (isH_class ix hh)
    simp [hc, this]

lemma xH_deg_le (v : V n) : wdeg (xH ix) v ≤ if isH ix v then 1 else 1 / 2 := by
  rw [xH_deg]
  by_cases hc : cl ix v = 0
  · rw [if_pos hc]
    by_cases hh : isH ix v
    · rw [if_pos hh, xd_hole ((isH_iff ix hc).1 hh)]
    · rw [if_neg hh]; exact (xd_cov fun h' => hh ((isH_iff ix hc).2 h')).2
  · rw [if_neg hc]; split_ifs <;> norm_num

lemma xH_weight : IsWeight (freeE (MH ix)) (xH ix) := by
  constructor
  · intro e
    by_cases h : xH ix e = 0
    · rw [h]
    · obtain ⟨-, -, -, -, -, h2⟩ := xH_ne ix h; rw [h2]; norm_num
  · intro e he
    by_contra h
    induction e using Sym2.ind with
    | h u v => exact he (xH_edge ix h).1

open Classical in
/-- Edges of the support at a covered vertex: at most one. -/
lemma supp_deg (v : V n) : deg (wsupp (xH ix)) v ≤ if isH ix v then 2 else 1 := by
  have h1 := xH_deg_le (ix := ix) v
  have h2 : (deg (wsupp (xH ix)) v : ℝ) / 2 = wdeg (xH ix) v := by
    rw [← wdeg_indic]
    unfold wdeg
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    unfold indic
    by_cases h : xH ix s(v, u) = 0
    · rw [if_neg fun h' => (mem_wsupp.1 h') h, h]; ring
    · rw [if_pos (mem_wsupp.2 h), (xH_edge ix h).2.2.2.2]; norm_num
  have h3 : (deg (wsupp (xH ix)) v : ℝ) ≤ if isH ix v then 2 else 1 := by
    split_ifs at h1 ⊢ <;> linarith
  split_ifs at h3 ⊢ <;> exact_mod_cast h3

lemma supp_forest : IsAcyc (wsupp (xH ix)) := by
  classical
  intro S hS hne
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | h u v =>
    have h1 := (xH_edge ix (mem_wsupp.1 (hS he))).2.1
    have key : ∀ w, ¬ isH ix w → w ∈ s(u, v) → deg S w = 1 := by
      intro w hw hwe
      have h2 : deg S w ≤ deg (wsupp (xH ix)) w := card_le_card (filter_subset_filter _ hS)
      have h3 := supp_deg (ix := ix) w
      rw [if_neg hw] at h3
      have h4 : 0 < deg S w := card_pos.2 ⟨s(u, v), mem_filter.2 ⟨he, hwe⟩⟩
      omega
    by_cases hu : isH ix u
    · exact ⟨v, key v (h1.1 hu) (Sym2.mem_mk_right _ _)⟩
    · exact ⟨u, key u hu (Sym2.mem_mk_left _ _)⟩

/-! ## Ranks -/

/-- The proposition on the ranks (i) for these ranks. -/
lemma kH_free {u v : V n} (h : s(u, v) ∈ freeE (MH ix)) (hu : IsEvenV u) (hv : ¬ IsEvenV v) :
    kH ix v ≤ kH ix u ∧ (xH ix s(u, v) ≠ 0 → kH ix v = kH ix u) := by
  have hadj : (Q n).Adj u v := (mem_freeE.1 h).1
  have h1 := not_both ix hadj
  unfold kH
  constructor
  · by_cases a : isH ix u <;> by_cases b : isH ix v <;> simp [a, b, hu, hv]
    exact absurd b (h1 a)
  · intro hx
    have h2 := (xH_edge ix hx).2.1
    by_cases a : isH ix u <;> by_cases b : isH ix v <;> simp [a, b, hu, hv]
    · exact absurd b (h1 a)
    · exact absurd (h2.2 b) a

lemma cov_of_mem {u v : V n} (h : s(u, v) ∈ MH ix) : ¬ isH ix u := by
  classical
  intro hu
  have h1 := deg_MH ix u
  rw [if_pos (show md (cl ix u) (ac ix u) = none from hu), deg_eq_zero_iff] at h1
  exact h1 _ h (Sym2.mem_mk_left _ _)

/-- The proposition on the ranks (ii): every prescription goes up by two from its odd end to its even end. -/
lemma kH_pair {u v : V n} (h : s(u, v) ∈ MH ix) (hu : IsEvenV u) (hv : ¬ IsEvenV v) :
    kH ix v = 0 ∧ kH ix u = 2 := by
  have h1 := cov_of_mem h
  have h2 := cov_of_mem (ix := ix) (show s(v, u) ∈ MH ix by rwa [Sym2.eq_swap])
  unfold kH; simp [h1, h2, hu, hv]

lemma kH_ne {u v : V n} (h : s(u, v) ∈ MH ix) : kH ix u ≠ kH ix v := by
  have := CubeParity.even_of_adj (show (Q n).Adj u v from (matching_MH ix).1 _ h)
  by_cases hu : IsEvenV u
  · obtain ⟨h1, h2⟩ := kH_pair h hu (fun h' => this.1 h' hu)
    rw [h1, h2]; norm_num
  · obtain ⟨h1, h2⟩ := kH_pair (ix := ix) (show s(v, u) ∈ MH ix by rwa [Sym2.eq_swap]) (this.2 hu) hu
    rw [h1, h2]; norm_num

lemma level_empty : levelEnds (MH ix) (kH ix) = ∅ := by
  classical
  ext v
  simp only [levelEnds, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨w, h1, h2⟩
  exact kH_ne h1 h2

lemma special_empty : specialEnds (MH ix) (kH ix) = ∅ := by
  classical
  ext v
  simp only [specialEnds, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨a, b, h1, h2, h3, h4, -⟩
  obtain ⟨h5, h6⟩ := kH_pair h1 h2 h3
  rw [h5, h6] at h4; norm_num at h4

open Classical in
/-- The part `B` of the reserve: half of `Y` on the support of `x`. -/
noncomputable def BH (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n) (e : Sym2 (V n)) : ℝ :=
  if xH ix e ≠ 0 then YH ix e / 2 else 0

/-- **`RankData` with many holes.** -/
theorem rankData_MH (h : Big n m) : RankData (1 / 8) 8 (MH ix) (fun e => wP n * xH ix e)
    (fun e => YH ix e - BH ix e) (BH ix) ∅ (kH ix) := by
  classical
  have hdim := dim_eq ix
  have hY := YH_weight (ix := ix) h hdim
  have hX := xH_weight (ix := ix)
  obtain ⟨hw1, hw2⟩ := h.w
  have hn : (300 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hn1 : 1 ≤ n := by have := h.hn; omega
  have hτ0 := tauP_pos hn1
  have hτ1 : tauP n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hτn : 1 / (n : ℝ) ≤ tauP n := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hB0 : ∀ e, 0 ≤ BH ix e ∧ BH ix e ≤ YH ix e / 2 := fun e => by
    have := hY.nonneg e
    unfold BH; split_ifs <;> constructor <;> linarith
  have hsum : ∀ v, wdeg (fun e => YH ix e - BH ix e) v + wdeg (BH ix) v = wdeg (YH ix) v := fun v => by
    unfold wdeg; rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring
  have hfd : ∀ v, wdeg (fun e => wP n * xH ix e) v = wP n * wdeg (xH ix) v := fun v => by
    unfold wdeg; rw [mul_sum]
  have hstar : ∀ {x x' : V n}, IsStar (MH ix) ∅ x x' → (isH ix x ∧ x' = x ∧ nuAt (MH ix) ∅ x = 0) ∨
      (¬ isH ix x ∧ s(x, x') ∈ MH ix ∧ nuAt (MH ix) ∅ x = 1) := by
    intro x x' hx
    unfold IsStar at hx
    unfold nuAt
    by_cases hh : isH ix x
    · have : x ∈ holes (MH ix) ∪ ∅ := mem_union_left _ ((mem_holes ix).2 hh)
      rw [if_pos this] at hx ⊢; exact Or.inl ⟨hh, hx, rfl⟩
    · have : x ∉ holes (MH ix) ∪ ∅ := by
        rw [union_empty]; exact fun h' => hh ((mem_holes ix).1 h')
      rw [if_neg this] at hx ⊢; exact Or.inr ⟨hh, hx, rfl⟩
  refine
    { f_weight := ⟨fun e => mul_nonneg (by linarith) (hX.nonneg e), fun e he => by
        simp only [hX.off e he, mul_zero]⟩
      G_weight := ⟨fun e => by
        have := hB0 e; have := hY.nonneg e
        show 0 ≤ YH ix e - BH ix e; linarith, fun e he => by
        have h1 := hB0 e
        rw [hY.off e he] at h1
        simp only [hY.off e he]; linarith⟩
      B_weight := ⟨fun e => (hB0 e).1, fun e he => by
        have h1 := hB0 e
        rw [hY.off e he] at h1
        linarith⟩
      f_forest := ?_, total := fun v => by rw [hfd, hsum, YH_total h]; ring
      G_low := fun e he => ?_, G_high := fun e => ?_
      r_low := fun v => ?_, B_quot := fun u v => ?_
      Sat_covered := fun v hv => absurd hv (notMem_empty v)
      Sat_pair := fun _ _ _ hv => absurd hv (notMem_empty _)
      f_sat := fun v hv => absurd hv (notMem_empty v)
      f_hole := fun v _ => ?_, r_sat := fun v hv => ?_
      rank_free := fun u v he hu hv => ?_
      rank_pair := fun u v he hu hv _ => by
        obtain ⟨h1, h2⟩ := kH_pair he hu hv
        rw [h1, h2]; norm_num
      rank_B := fun u v u' v' hb hu hv hsu hsv => ?_ }
  · have : wsupp (fun e => wP n * xH ix e) = wsupp (xH ix) := by
      ext e; rw [mem_wsupp, mem_wsupp]
      exact ⟨fun h' h0 => h' (by simp only [h0, mul_zero]), fun h' => mul_ne_zero (by linarith) h'⟩
    rw [this]; exact supp_forest
  · have h1 := (YH_bounds h hdim he).1
    have h2 := hB0 e
    have h3 : (1 / 8 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (4 * (n : ℝ)) / 2 := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  · by_cases he : e ∈ freeE (MH ix)
    · have h1 := (YH_bounds h hdim he).2
      have h2 := hB0 e
      have : (4 : ℝ) / n ≤ 8 / n := div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    · have h2 := hB0 e
      have : (0 : ℝ) ≤ 8 / n := by positivity
      rw [hY.off e he] at h2 ⊢; linarith
  · rw [hsum]
    have h1 := (YH_deg_bounds (ix := ix) h v).1
    have h2 : tauP n ^ 5 ≤ 1 := pow_le_one₀ hτ0.le hτ1
    linarith
  · rw [hsum, hsum]
    have h1 := (YH_deg_bounds (ix := ix) h u).1
    have h2 := (YH_deg_bounds (ix := ix) h v).1
    have h3 : (1 / 2 : ℝ) * (1 / 2) ≤ wdeg (YH ix) u * wdeg (YH ix) v :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    have h4 : BH ix s(u, v) ≤ 2 / n := by
      by_cases he : s(u, v) ∈ freeE (MH ix)
      · have h5 := (YH_bounds h hdim he).2
        have h6 := (hB0 s(u, v)).2
        have : (4 : ℝ) / n / 2 = 2 / n := by ring
        linarith
      · have h6 := (hB0 s(u, v)).2
        rw [hY.off _ he] at h6
        have : (0 : ℝ) ≤ 2 / n := by positivity
        linarith
    calc BH ix s(u, v) ≤ 2 * (1 / n) := by rw [show (2 : ℝ) * (1 / n) = 2 / n by ring]; exact h4
      _ ≤ 2 * tauP n := by linarith
      _ = 8 * tauP n * (1 / 2 * (1 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · rw [hfd]
    have h1 : wdeg (xH ix) v ≤ 1 := (xH_deg_le v).trans (by split_ifs <;> norm_num)
    have h2 := hX.wdeg_nonneg v
    nlinarith
  · rw [union_empty] at hv
    have hh : isH ix v := (mem_holes ix).1 hv
    rw [hsum, YH_total h, bdem_MH, if_pos hh]
    have h1 : wdeg (xH ix) v ≤ 1 := (xH_deg_le v).trans (by split_ifs <;> norm_num)
    have h2 := hX.wdeg_nonneg v
    push_cast
    nlinarith
  · obtain ⟨h1, h2⟩ := kH_free he hu hv
    exact ⟨h1, fun hf => h2 fun h0 => hf (by simp only [h0, mul_zero])⟩
  · -- `rank_B`: the ranks of `u*` and `v*` are `0` and `2`
    have hadj : s(u, v) ∈ freeE (MH ix) := by
      by_contra he
      have h1 := hB0 s(u, v)
      rw [hY.off _ he] at h1
      exact hb (by linarith)
    have hnb := not_both ix (show (Q n).Adj u v from (mem_freeE.1 hadj).1)
    have k1 : kH ix u' = 0 := by
      rcases hstar hsu with ⟨a1, rfl, -⟩ | ⟨a1, a2, -⟩
      · unfold kH; simp [a1, hu]
      · have := CubeParity.even_of_adj (show (Q n).Adj u u' from (matching_MH ix).1 _ a2)
        exact (kH_pair a2 hu (fun h' => this.1 h' hu)).1
    have k2 : kH ix v' = 2 := by
      rcases hstar hsv with ⟨a1, rfl, -⟩ | ⟨a1, a2, -⟩
      · unfold kH; simp [a1, hv]
      · have := CubeParity.even_of_adj (show (Q n).Adj v v' from (matching_MH ix).1 _ a2)
        exact (kH_pair (ix := ix) (show s(v', v) ∈ MH ix by rwa [Sym2.eq_swap]) (this.2 hv) hv).2
    rw [k1, k2]
    rcases hstar hsu with ⟨a1, -, b1⟩ | ⟨-, -, b1⟩ <;> rcases hstar hsv with ⟨-, -, b2⟩ | ⟨-, -, b2⟩ <;>
      rw [b1, b2] <;> norm_num

/-- **(D1) to (D4) with many holes.** For every `B₀ ≥ 2` and all large `m`, in dimension `n = 3 + 3 m`, the
matching `MH` (case (a), one hole for sixteen vertices) carries a selection datum with `x ≠ 0` and `𝓑 ≠ ∅`. -/
theorem drawData_MH {B₀ : ℝ} (hB : 2 ≤ B₀) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (n : ℕ)
    (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n), Big n m ∧
      DrawData B₀ (MH ix) none (kH ix) (xH ix) (YH ix) (wsupp (xH ix)) := by
  classical
  obtain ⟨n₀, hE⟩ := Extremes.stepExtremes (1 / 8) 8 (by norm_num) (by norm_num)
  have ev : ∀ᶠ n : ℕ in atTop, 20 * deltaP n ≤ 1 ∧ 16 * (n : ℝ) ^ (-1 : ℝ) ≤ qP n ^ 50 ∧
      16 * (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_rpow_le (show (0 : ℝ) < 1 / 20 by norm_num)
        (show (-(6 / 1000) : ℝ) < 0 by norm_num),
      eventually_rpow_le (show (0 : ℝ) < (1 / 2) ^ 50 / 16 by positivity)
        (show (-1 : ℝ) < -(1 / 2000) by norm_num),
      eventually_rpow_le (show (0 : ℝ) < 1 / 16 by norm_num) (show (-1 : ℝ) < -(1 / 2) by norm_num),
      eventually_ge_atTop 1] with n h1 h2 h3 h4
    have hnp : (0 : ℝ) < n := by exact_mod_cast h4
    refine ⟨?_, ?_, by linarith⟩
    · rw [deltaP_eq]; rw [Real.rpow_zero] at h1; linarith
    · have e2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 50 ≤ qP n ^ 50 :=
        pow_le_pow_left₀ (by positivity) (by linarith [(qP_bounds h4).2]) 50
      have e3 : ((n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 50 = (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
      rw [mul_pow, e3] at e2
      linarith
  obtain ⟨n₁, h₁⟩ := exists_forall_ge ev
  refine ⟨max 300 (max n₀ n₁), fun m hm n ix => ?_⟩
  have hdim := dim_eq ix
  have hm1 : 300 ≤ m := (le_max_left _ _).trans hm
  have hm2 : n₀ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3 : n₁ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨e1, e2, e3⟩ := h₁ n (by omega)
  have hbig : Big n m := ⟨by omega, by omega, e1⟩
  have hn : (300 : ℝ) ≤ n := by exact_mod_cast hbig.hn
  have hn1 : 1 ≤ n := by omega
  have hRD := rankData_MH (ix := ix) hbig
  have hY := YH_weight (ix := ix) hbig hdim
  have hX := xH_weight (ix := ix)
  obtain ⟨hw1, hw2⟩ := hbig.w
  have hq0 := qP_pos n
  -- the transferred part `J₀` is zero, and `supp B = supp x`
  have hmov : ∀ e, movedW (MH ix) (kH ix) (fun e => wP n * xH ix e) e = 0 := by
    intro e
    unfold movedW
    refine if_neg ?_
    rintro ⟨u, v, -, hu, -⟩
    rw [level_empty] at hu; exact notMem_empty _ hu
  have hsB : wsupp (fun e => BH ix e + movedW (MH ix) (kH ix) (fun e => wP n * xH ix e) e) =
      wsupp (xH ix) := by
    ext e
    rw [mem_wsupp, mem_wsupp, hmov, add_zero]
    unfold BH
    split_ifs with h0
    · refine ⟨fun _ => h0, fun _ => ?_⟩
      have he : e ∈ freeE (MH ix) := hX.mem_of_ne h0
      have := (YH_bounds hbig hdim he).1
      have h1 : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      exact (by linarith : (0 : ℝ) < YH ix e / 2).ne'
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h0⟩
  have hsx : wsupp (fun e => wP n * xH ix e - movedW (MH ix) (kH ix) (fun e => wP n * xH ix e) e) =
      wsupp (xH ix) := by
    ext e
    rw [mem_wsupp, mem_wsupp, hmov, sub_zero]
    exact ⟨fun h' h0 => h' (by rw [h0, mul_zero]), fun h' => mul_ne_zero (by linarith) h'⟩
  have hquot : ∀ θ : ℝ, 16 * (n : ℝ) ^ (-1 : ℝ) ≤ θ → ∀ u v,
      YH ix s(u, v) ≤ θ * (wdeg (YH ix) u * wdeg (YH ix) v) := by
    intro θ hθ u v
    have h1 := (YH_deg_bounds (ix := ix) hbig u).1
    have h2 := (YH_deg_bounds (ix := ix) hbig v).1
    have h3 : (1 / 2 : ℝ) * (1 / 2) ≤ wdeg (YH ix) u * wdeg (YH ix) v :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    have h4 : YH ix s(u, v) ≤ 4 * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      by_cases he : s(u, v) ∈ freeE (MH ix)
      · exact (YH_bounds hbig hdim he).2
      · rw [hY.off _ he]; positivity
    have h5 : (0 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  refine ⟨hbig,
    { maximal := maximal_MH ix, inCase := inCase_MH ix hbig.hm
      BB_sub := fun e he => hX.mem_of_ne (mem_wsupp.1 he)
      order := fun u v he hu hv => (kH_free he hu hv).1
      x_weight := hX, x_grid := fun e => ?_, x_forest := supp_forest
      x_rank := fun u v he => ?_
      x_special := fun v hv => by rw [special_empty] at hv; exact absurd hv (notMem_empty v)
      x_hole := fun v _ => ?_, x_covered := fun v _ => ?_
      x_level := fun u v _ hu => by rw [level_empty] at hu; exact absurd hu (notMem_empty u)
      Y_weight := hY, Y_deg := YH_total hbig
      Y_low := fun v => by linarith [(YH_deg_bounds (ix := ix) hbig v).1]
      Y_high := fun v => (YH_deg_bounds hbig v).2
      Y_floor := fun e he => ?_, Y_quot := hquot _ e2, Y_quot_off := fun u v _ _ => hquot _ e3 u v
      extremes := fun G hG hd => ?_ }⟩
  · by_cases h0 : xH ix e = 0
    · exact ⟨0, by rw [h0]; simp⟩
    · obtain ⟨-, -, -, -, -, h2⟩ := xH_ne ix h0
      -- `K` is an even power of two
      have hK4 : 2 ∣ KP n := by
        unfold KP
        refine dvd_pow_self 2 fun h0 => ?_
        have h3 : KP n = 1 := by unfold KP; rw [h0, pow_zero]
        have h4 : qP n = 1 := by unfold qP; rw [h3]; norm_num
        rw [h4] at e2
        have h5 := (qP_bounds hn1).1
        rw [h4] at h5
        have h6 : (n : ℝ) ^ (-(1 / 100000 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        linarith
      obtain ⟨j, hj⟩ := hK4
      have hKp := KP_pos n
      refine ⟨j, ?_⟩
      rw [h2]; unfold qP
      have h7 : (KP n : ℝ) = 2 * j := by exact_mod_cast hj
      have h8 : (0 : ℝ) < KP n := by exact_mod_cast hKp
      rw [h7] at h8 ⊢
      have h9 : (j : ℝ) ≠ 0 := by intro h'; rw [h'] at h8; simp at h8
      field_simp
  · have h0 := mem_wsupp.1 he
    have hf := (xH_edge ix h0).1
    have hp := CubeParity.even_of_adj (show (Q n).Adj u v from (mem_freeE.1 hf).1)
    by_cases hu : IsEvenV u
    · exact ((kH_free hf hu (fun h' => hp.1 h' hu)).2 h0).symm
    · rw [Sym2.eq_swap] at h0 hf
      exact (kH_free hf (hp.2 hu) hu).2 h0
  · have : wdeg (xH ix) v ≤ 1 := (xH_deg_le v).trans (by split_ifs <;> norm_num)
    linarith
  · exact (xH_deg_le v).trans (by split_ifs <;> norm_num)
  · refine le_trans ?_ (YH_bounds hbig hdim he).1
    calc (n : ℝ) ^ (-B₀) ≤ (n : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  · have := hE n (by omega) (MH ix) _ _ _ ∅ (kH ix) (maximal_MH ix) hRD G (by rw [hsx]; exact hG) hd
    rwa [hsB] at this

/-! ## The cycle conditions of (D4) are not vacuous -/

/-- Point of the hexagon: neither `001` nor `101`. -/
def hex (a : B3) : Bool := !(!a 1 && a 2)

lemma hex_deg : ∀ a : B3, hex a = true →
    (if md 0 a = none then 0 else 1) + (univ.filter fun i => ed a i = true).card = 2 := by
  decide +kernel

lemma hex_md : ∀ (a : B3) (i : Fin 3), hex a = true → md 0 a = some i → hex (fb i a) = true := by
  decide +kernel

lemma hex_ed : ∀ (a : B3) (i : Fin 3), hex a = true → ed a i = true → hex (fb i a) = true := by
  decide +kernel

/-- **Check.** If the whole support of `x` is selected, which is allowed by the degrees, the component of the
vertex `v` of coordinates `000` in a fibre of class `0` is a cycle of `M ∪ G` without special vertex. -/
theorem cycle_MH {v : V n} (hc : cl ix v = 0) (ha : ac ix v = fun _ => false) :
    (∀ w, deg (wsupp (xH ix)) w ≤ bdem (MH ix) w) ∧
      IsCycleComp (MH ix ∪ wsupp (xH ix)) v ∧ CleanComp (MH ix) (wsupp (xH ix)) (kH ix) v := by
  classical
  have hdeg : ∀ w, deg (wsupp (xH ix)) w ≤ bdem (MH ix) w := fun w => by
    rw [bdem_MH]; exact supp_deg w
  have hdisj : Disjoint (MH ix) (wsupp (xH ix)) := by
    rw [Finset.disjoint_right]
    intro e he
    exact (mem_freeE.1 (xH_weight.mem_of_ne (mem_wsupp.1 he))).2
  -- exact degree of the support
  have hsd : ∀ w, cl ix w = 0 → deg (wsupp (xH ix)) w = (univ.filter fun i => ed (ac ix w) i = true).card := by
    intro w hw
    unfold deg
    symm
    refine card_bij (fun i _ => s(w, fl (ix (Sum.inl i)) w)) (fun i hi => ?_) (fun i _ i' _ h => ?_)
      (fun e he => ?_)
    · refine mem_filter.2 ⟨mem_wsupp.2 ?_, Sym2.mem_mk_left _ _⟩
      rw [xH_inl, if_pos ⟨hw, (mem_filter.1 hi).2⟩]; norm_num
    · have := flip_inj_left (v := w) (Sym2.congr_right.1 h)
      simpa using this
    · obtain ⟨he, hwe⟩ := mem_filter.1 he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hwe
      have h0 := mem_wsupp.1 he
      obtain ⟨j, rfl⟩ := adj_iff_flip.1 (show (Q n).Adj w u from
        (mem_freeE.1 (xH_edge ix h0).1).1)
      obtain ⟨i | p, rfl⟩ := ix.surjective j
      · refine ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        by_contra hne
        exact h0 (by rw [show RuskeySavage.flip (ix (Sum.inl i)) w = fl (ix (Sum.inl i)) w from rfl, xH_inl,
          if_neg fun h' => hne h'.2])
      · exact absurd (show xH ix s(w, fl (ix (Sum.inr p)) w) = 0 by unfold xH; rw [symW_fl]; simp [xD]) h0
  have hreach : ∀ w, Reach (MH ix ∪ wsupp (xH ix)) v w →
      cl ix w = 0 ∧ hex (ac ix w) = true := by
    intro w hw
    refine Components.reach_closed (W := fun w => cl ix w = 0 ∧ hex (ac ix w) = true)
      (fun x y hx hxy => ?_) hw ⟨hc, by rw [ha]; decide⟩
    obtain ⟨h1, h2⟩ := hx
    rcases mem_union.1 hxy with h | h
    · obtain ⟨j, rfl⟩ := adj_iff_flip.1 (show (Q n).Adj x y from (matching_MH ix).1 _ h)
      obtain ⟨i, hi, hj⟩ := (mem_MH ix).1 h
      rw [h1] at hi
      rw [hj]
      exact ⟨by rw [show RuskeySavage.flip (ix (Sum.inl i)) x = fl (ix (Sum.inl i)) x from rfl, cl_inl, h1],
        by rw [show RuskeySavage.flip (ix (Sum.inl i)) x = fl (ix (Sum.inl i)) x from rfl, ac_inl]
           exact hex_md _ i h2 hi⟩
    · obtain ⟨x', i, hc', he, h4, -⟩ := xH_ne ix (mem_wsupp.1 h)
      have h5 : ed (ac ix x) i = true ∧ y = fl (ix (Sum.inl i)) x := by
        rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he, rfl⟩
        · exact ⟨by rw [ac_inl, ed_fb]; exact he, (RuskeySavage.flip_flip _ _).symm⟩
      rw [h5.2]
      exact ⟨by rw [cl_inl, h1], by rw [ac_inl]; exact hex_ed _ i h2 h5.1⟩
  refine ⟨hdeg, fun w hw => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hreach w hw
    rw [deg_union_of_disjoint hdisj, deg_MH, hsd w h1, h1]
    exact hex_deg _ h2
  · rw [special_empty] at hu; exact absurd hu (notMem_empty u)
  · refine ⟨s(v, fl (ix (Sum.inl 0)) v), mem_wsupp.2 ?_, v, Sym2.mem_mk_left _ _, Reachable.refl _⟩
    rw [xH_inl, if_pos ⟨hc, by rw [ha]; decide⟩]; norm_num

end Combined.Realize.Holes
