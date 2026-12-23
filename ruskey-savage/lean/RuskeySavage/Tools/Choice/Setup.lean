module

public import RuskeySavage.Statements.ChoiceAndCuts
public import RuskeySavage.Tools.Choice.SmallSums
public import RuskeySavage.Tools.Removal

@[expose] public section

/-!
# The choice theorem: common bounds

* `gball`: balls of the graph `E`, used to describe the variables read by a test;
* bounds that follow from `ChoiceData` by averaging or by reading one term;
* `index_sum`: the concentration of `∑_u y_u ℓ_u`, grouped by main variable (the lemma on small positive terms).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

/-! ## Balls of a graph -/

section Balls

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- Vertices at most `k` edges of `E` away from `v`. -/
noncomputable def gball (E : Finset (Sym2 α)) (k : ℕ) (v : α) : Finset α :=
  univ.filter fun u => ∃ w : (edgeGraph E).Walk v u, w.length ≤ k

lemma mem_gball {E : Finset (Sym2 α)} {k : ℕ} {u v : α} :
    u ∈ gball E k v ↔ ∃ w : (edgeGraph E).Walk v u, w.length ≤ k := by
  classical simp [gball]

lemma self_mem_gball (E : Finset (Sym2 α)) (k : ℕ) (v : α) : v ∈ gball E k v :=
  mem_gball.2 ⟨Walk.nil, by simp⟩

lemma gball_symm {E : Finset (Sym2 α)} {k : ℕ} {u v : α} (h : u ∈ gball E k v) :
    v ∈ gball E k u := by
  obtain ⟨w, hw⟩ := mem_gball.1 h
  exact mem_gball.2 ⟨w.reverse, by rwa [Walk.length_reverse]⟩

lemma gball_mono (E : Finset (Sym2 α)) {k l : ℕ} (h : k ≤ l) (v : α) : gball E k v ⊆ gball E l v :=
  fun _ hu => by obtain ⟨w, hw⟩ := mem_gball.1 hu; exact mem_gball.2 ⟨w, hw.trans h⟩

lemma gball_step {E : Finset (Sym2 α)} {k : ℕ} {u v w : α} (hvw : s(v, w) ∈ E)
    (hu : u ∈ gball E k w) : u ∈ gball E (k + 1) v := by
  obtain ⟨p, hp⟩ := mem_gball.1 hu
  by_cases h : v = w
  · subst h; exact gball_mono E (Nat.le_succ k) v hu
  · have hadj : (edgeGraph E).Adj v w := by rw [edgeGraph, fromEdgeSet_adj]; exact ⟨hvw, h⟩
    exact mem_gball.2 ⟨Walk.cons hadj p, by rw [Walk.length_cons]; omega⟩

lemma nbr_mem_gball {E : Finset (Sym2 α)} {v w : α} (h : s(v, w) ∈ E) : w ∈ gball E 1 v :=
  gball_step h (self_mem_gball E 0 w)

open Classical in
/-- Neighbors in the graph `E`. -/
noncomputable def gnbr (E : Finset (Sym2 α)) (v : α) : Finset α := univ.filter fun u => s(v, u) ∈ E

lemma mem_gnbr {E : Finset (Sym2 α)} {u v : α} : u ∈ gnbr E v ↔ s(v, u) ∈ E := by
  classical simp [gnbr]

lemma card_gnbr_le (E : Finset (Sym2 α)) (v : α) : (gnbr E v).card ≤ deg E v := by
  classical
  unfold deg
  exact card_le_card_of_injOn (fun u => s(v, u))
    (fun u hu => mem_filter.2 ⟨mem_gnbr.1 hu, Sym2.mem_mk_left _ _⟩)
    fun u _ u' _ h => Sym2.congr_right.1 h

lemma card_gball_le {E : Finset (Sym2 α)} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : ∀ v, (deg E v : ℝ) ≤ Δ) (k : ℕ)
    (v : α) : ((gball E k v).card : ℝ) ≤ (Δ + 1) ^ k := by
  classical
  induction k generalizing v with
  | zero =>
    have : gball E 0 v ⊆ {v} := fun u hu => by
      obtain ⟨w, hw⟩ := mem_gball.1 hu
      exact mem_singleton.2 (Walk.eq_of_length_eq_zero (p := w) (by omega)).symm
    have h1 := card_le_card this
    rw [card_singleton] at h1
    rw [pow_zero]; exact_mod_cast h1
  | succ k ih =>
    have hsub : gball E (k + 1) v ⊆ {v} ∪ (gnbr E v).biUnion (gball E k) := fun u hu => by
      obtain ⟨w, hw⟩ := mem_gball.1 hu
      cases w with
      | nil => exact mem_union_left _ (mem_singleton_self _)
      | @cons _ x _ hadj p =>
        refine mem_union_right _ (mem_biUnion.2 ⟨x, mem_gnbr.2 ?_, mem_gball.2 ⟨p, ?_⟩⟩)
        · rw [edgeGraph, fromEdgeSet_adj] at hadj; exact hadj.1
        · rw [Walk.length_cons] at hw; omega
    have h1 : ((gball E (k + 1) v).card : ℝ) ≤ 1 + ∑ x ∈ gnbr E v, ((gball E k x).card : ℝ) := by
      have := (card_le_card hsub).trans ((card_union_le _ _).trans
        (add_le_add (card_singleton v).le card_biUnion_le))
      exact_mod_cast this
    have h2 : ∑ x ∈ gnbr E v, ((gball E k x).card : ℝ) ≤ Δ * (Δ + 1) ^ k := by
      calc _ ≤ ∑ _x ∈ gnbr E v, (Δ + 1) ^ k := sum_le_sum fun x _ => ih x
        _ = (gnbr E v).card * (Δ + 1) ^ k := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Nat.cast_le.2 (card_gnbr_le E v)).trans (hd v)) (by positivity)
    have h3 : (1 : ℝ) ≤ (Δ + 1) ^ k := one_le_pow₀ (by linarith)
    calc _ ≤ 1 + Δ * (Δ + 1) ^ k := by linarith
      _ ≤ (Δ + 1) ^ (k + 1) := by rw [pow_succ]; linarith

variable {ι : Type*} [DecidableEq ι]

/-- Variables read by the vertices of a ball. -/
noncomputable def rd (E : Finset (Sym2 α)) (ix : α → ι) (k : ℕ) (v : α) : Finset ι :=
  (gball E k v).image ix

lemma card_rd_le {E : Finset (Sym2 α)} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : ∀ v, (deg E v : ℝ) ≤ Δ) (ix : α → ι)
    (k : ℕ) (v : α) : ((rd E ix k v).card : ℝ) ≤ (Δ + 1) ^ k :=
  (Nat.cast_le.2 card_image_le).trans (card_gball_le hΔ hd k v)

open Classical in
/-- A variable is read from few balls. -/
lemma card_rd_mult_le {E : Finset (Sym2 α)} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : ∀ v, (deg E v : ℝ) ≤ Δ)
    (ix : α → ι) {m : ℝ} (hm : ∀ i, ((univ.filter fun v => ix v = i).card : ℝ) ≤ m) (k : ℕ) (i : ι) :
    ((univ.filter fun v => i ∈ rd E ix k v).card : ℝ) ≤ m * (Δ + 1) ^ k := by
  have hsub : (univ.filter fun v => i ∈ rd E ix k v) ⊆
      (univ.filter fun u => ix u = i).biUnion (gball E k) := fun v hv => by
    obtain ⟨u, hu, hui⟩ := mem_image.1 (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, hui⟩, gball_symm hu⟩
  calc ((univ.filter fun v => i ∈ rd E ix k v).card : ℝ)
      ≤ ∑ u ∈ univ.filter (fun u => ix u = i), ((gball E k u).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _u ∈ univ.filter (fun u => ix u = i), (Δ + 1) ^ k :=
        sum_le_sum fun u _ => card_gball_le hΔ hd k u
    _ = (univ.filter fun u => ix u = i).card * (Δ + 1) ^ k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm i) (by positivity)

lemma rd_step {E : Finset (Sym2 α)} (ix : α → ι) {k : ℕ} {v w : α} (h : s(v, w) ∈ E) :
    rd E ix k w ⊆ rd E ix (k + 1) v := fun i hi => by
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
  exact mem_image_of_mem _ (gball_step h hu)

lemma rd_mono (E : Finset (Sym2 α)) (ix : α → ι) {k l : ℕ} (h : k ≤ l) (v : α) :
    rd E ix k v ⊆ rd E ix l v := image_subset_image (gball_mono E h v)

lemma ix_mem_rd (E : Finset (Sym2 α)) (ix : α → ι) (k : ℕ) (v : α) : ix v ∈ rd E ix k v :=
  mem_image_of_mem _ (self_mem_gball E k v)

lemma ix_nbr_mem_rd {E : Finset (Sym2 α)} (ix : α → ι) {v w : α} (h : s(v, w) ∈ E) :
    ix w ∈ rd E ix 1 v := mem_image_of_mem _ (nbr_mem_gball h)

end Balls

/-! ## Sums grouped by main variable -/

open Classical in
/-- Concentration of `∑_u y_u ℓ_u` around `∑_u y_u`, where `ℓ_u ≥ 0` has mean one and reads the variable
`ix u` only, and where the terms of a given variable add up to at most `h`. -/
lemma index_sum (P : FinProd) {α : Type*} [Fintype α] (ix : α → P.ι) (l : α → P.Outcome → ℝ)
    (hdep : ∀ u, P.DependsOn (l u) {ix u}) (hl0 : ∀ u ω, 0 ≤ l u ω) (hl1 : ∀ u, P.expect (l u) = 1)
    (y : α → ℝ) (hy0 : ∀ u, 0 ≤ y u) (hy1 : ∑ u, y u ≤ 1) {h : ℝ} (hh : 0 < h)
    (hgr : ∀ i ω, ∑ u ∈ univ.filter (fun u => ix u = i), y u * l u ω ≤ h) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    P.prob (fun ω => t < |∑ u, y u * l u ω - ∑ u, y u|) ≤ 2 * Real.exp (-(t ^ 2 / (4 * h))) := by
  set f : P.ι → P.Outcome → ℝ := fun i ω => ∑ u ∈ univ.filter (fun u => ix u = i), y u * l u ω with hf
  have hE : ∀ i, P.expect (f i) = ∑ u ∈ univ.filter (fun u => ix u = i), y u := fun i => by
    rw [hf, expect_sum]
    exact sum_congr rfl fun u _ => by rw [expect_smul, hl1, mul_one]
  have hs : ∀ F : α → ℝ, ∑ i, ∑ u ∈ univ.filter (fun u => ix u = i), F u = ∑ u, F u := fun F =>
    sum_fiberwise_of_maps_to (fun u _ => mem_univ _) F
  have hEs : ∑ i, P.expect (f i) = ∑ u, y u := by simp only [hE]; exact hs y
  have key := small_sums P univ f (fun i _ ω η he => sum_congr rfl fun u hu => by
      rw [hdep u ω η fun k hk => he k (by
        rw [Set.mem_singleton_iff.1 hk, (mem_filter.1 hu).2]; rfl)]) hh
    (fun i _ ω => sum_nonneg fun u _ => mul_nonneg (hy0 u) (hl0 u ω)) (fun i _ ω => hgr i ω)
    (hEs.trans_le hy1) ht ht1
  rw [hEs] at key
  have hfs : ∀ ω, ∑ i, f i ω = ∑ u, y u * l u ω := fun ω => hs fun u => y u * l u ω
  simpa only [hfs] using key

/-! ## Bounds from `ChoiceData` -/

section Data

variable {n : ℕ} {a A C : ℝ} {α : Type} [Fintype α] [DecidableEq α] {pos : α → V n}
  {E : Finset (Sym2 α)} {Y : Sym2 α → ℝ} {Pr : FinProd} {ix : α → Pr.ι} {el : α → Pr.Outcome → ℝ}
  {cc : Sym2 α → ℝ} (hd : ChoiceData a A C pos E Y Pr ix el cc)

include hd

lemma cd_dem_nonneg (v : α) (ω : Pr.Outcome) : 0 ≤ wdeg Y v * el v ω :=
  mul_nonneg (hd.weight.wdeg_nonneg v) (hd.el_nonneg v ω)

lemma cd_dem_mean (v : α) : Pr.expect (fun ω => wdeg Y v * el v ω) = wdeg Y v := by
  rw [expect_smul, hd.el_mean, mul_one]

lemma cd_dem_le (v : α) (ω : Pr.Outcome) : wdeg Y v * el v ω ≤ C := by
  classical
  refine le_trans ?_ (hd.dem_pos (pos v) ω)
  exact single_le_sum (f := fun v => wdeg Y v * el v ω) (fun u _ => cd_dem_nonneg hd u ω)
    (mem_filter.2 ⟨mem_univ v, rfl⟩)

lemma cd_deg_le (v : α) : wdeg Y v ≤ C := by
  rw [← cd_dem_mean hd v, ← Pr.expect_const C]
  exact expect_mono Pr fun ω => cd_dem_le hd v ω

open Classical in
lemma cd_deg_pos_sum (x : V n) : ∑ v ∈ univ.filter (fun v => pos v = x), wdeg Y v ≤ C := by
  have h1 : ∑ v ∈ univ.filter (fun v => pos v = x), wdeg Y v =
      Pr.expect (fun ω => ∑ v ∈ univ.filter (fun v => pos v = x), wdeg Y v * el v ω) := by
    rw [expect_sum]; exact sum_congr rfl fun v _ => (cd_dem_mean hd v).symm
  rw [h1, ← Pr.expect_const C]
  exact expect_mono Pr fun ω => by convert hd.dem_pos x ω

open Classical in
lemma cd_deg_var_sum (i : Pr.ι) :
    ∑ v ∈ univ.filter (fun v => ix v = i), wdeg Y v ≤ C * (1 + Real.log n) ^ C := by
  have h1 : ∑ v ∈ univ.filter (fun v => ix v = i), wdeg Y v =
      Pr.expect (fun ω => ∑ v ∈ univ.filter (fun v => ix v = i), wdeg Y v * el v ω) := by
    rw [expect_sum]; exact sum_congr rfl fun v _ => (cd_dem_mean hd v).symm
  rw [h1, ← Pr.expect_const (C * (1 + Real.log n) ^ C)]
  exact expect_mono Pr fun ω => by convert hd.dem_var i ω

lemma cd_deg_pos (hn : 1 ≤ n) (v : α) : 0 < wdeg Y v :=
  (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).trans_le (hd.deg_low v)

lemma cd_el_le (hn : 1 ≤ n) (v : α) (ω : Pr.Outcome) : el v ω ≤ C * (n : ℝ) ^ A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := cd_dem_le hd v ω
  have h2 := hd.deg_low v
  have h3 := hd.el_nonneg v ω
  have h4 : (n : ℝ) ^ (-A) * el v ω ≤ C := (mul_le_mul_of_nonneg_right h2 h3).trans h1
  have h5 : el v ω = (n : ℝ) ^ A * ((n : ℝ) ^ (-A) * el v ω) := by
    rw [← mul_assoc, ← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [h5, mul_comm C]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

lemma cd_mem_of_ne {u v : α} (h : Y s(u, v) ≠ 0) : s(u, v) ∈ E := hd.weight.mem_of_ne h

lemma cd_cc_one_le (e : Sym2 α) : 1 ≤ cc e := by
  by_cases h : Y e = 0
  · rw [hd.cc_off e h]
  · induction e using Sym2.ind with | h u v => exact (hd.cc_eq u v h).2

lemma cd_cc_eq_one {u v : α} (h : ix u ≠ ix v) : cc s(u, v) = 1 := by
  by_contra hne; exact h (hd.cc_ne u v hne)

omit hd in
lemma choiceZ_mk (ω : Pr.Outcome) (u v : α) :
    choiceZ Y el cc ω s(u, v) = Y s(u, v) * (el u ω * el v ω) / cc s(u, v) := rfl

lemma cd_Z_weight (ω : Pr.Outcome) : IsWeight E (choiceZ Y el cc ω) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · induction e using Sym2.ind with
    | h u v =>
      rw [choiceZ_mk]
      exact div_nonneg (mul_nonneg (hd.weight.nonneg _)
        (mul_nonneg (hd.el_nonneg u ω) (hd.el_nonneg v ω)))
        (zero_le_one.trans (cd_cc_one_le hd _))
  · unfold choiceZ; rw [hd.weight.off e he, zero_mul, zero_div]

open Classical in
/-- Terms of one variable around `v`: `∑_{ix u = i} Y_{vu} ℓ_u ≤ n^{-a} r_v C (1 + log n)^C`. -/
lemma cd_group_el (v : α) (i : Pr.ι) (ω : Pr.Outcome) :
    ∑ u ∈ univ.filter (fun u => ix u = i), Y s(v, u) * el u ω ≤
      (n : ℝ) ^ (-a) * (C * (1 + Real.log n) ^ C) * wdeg Y v := by
  calc _ ≤ ∑ u ∈ univ.filter (fun u => ix u = i),
        (n : ℝ) ^ (-a) * wdeg Y v * (wdeg Y u * el u ω) := sum_le_sum fun u _ => by
        have := mul_le_mul_of_nonneg_right (hd.quot v u) (hd.el_nonneg u ω)
        calc _ ≤ _ := this
          _ = _ := by ring
    _ = (n : ℝ) ^ (-a) * wdeg Y v * ∑ u ∈ univ.filter (fun u => ix u = i), wdeg Y u * el u ω := by
        rw [mul_sum]
    _ ≤ (n : ℝ) ^ (-a) * wdeg Y v * (C * (1 + Real.log n) ^ C) :=
        mul_le_mul_of_nonneg_left (by convert hd.dem_var i ω)
          (mul_nonneg (by positivity) (hd.weight.wdeg_nonneg v))
    _ = _ := by ring

open Classical in
lemma cd_group_one (v : α) (i : Pr.ι) :
    ∑ u ∈ univ.filter (fun u => ix u = i), Y s(v, u) ≤
      (n : ℝ) ^ (-a) * (C * (1 + Real.log n) ^ C) * wdeg Y v := by
  calc _ ≤ ∑ u ∈ univ.filter (fun u => ix u = i), (n : ℝ) ^ (-a) * wdeg Y v * wdeg Y u :=
        sum_le_sum fun u _ => (hd.quot v u).trans_eq (by ring)
    _ = (n : ℝ) ^ (-a) * wdeg Y v * ∑ u ∈ univ.filter (fun u => ix u = i), wdeg Y u := by
        rw [mul_sum]
    _ ≤ (n : ℝ) ^ (-a) * wdeg Y v * (C * (1 + Real.log n) ^ C) :=
        mul_le_mul_of_nonneg_left (cd_deg_var_sum hd i)
          (mul_nonneg (by positivity) (hd.weight.wdeg_nonneg v))
    _ = _ := by ring

/-- Neighbors above a single position weigh little. -/
lemma cd_position (v : α) (p : α → Prop) [DecidablePred p]
    (hp : ∃ x, ∀ u, s(v, u) ∈ E → p u → pos u = x) :
    ∑ u ∈ univ.filter p, Y s(v, u) ≤ (n : ℝ) ^ (-a) * C * wdeg Y v := by
  classical
  obtain ⟨x, hx⟩ := hp
  have hr := hd.weight.wdeg_nonneg v
  calc ∑ u ∈ univ.filter p, Y s(v, u)
      ≤ ∑ u ∈ univ.filter (fun u => pos u = x), (n : ℝ) ^ (-a) * wdeg Y v * wdeg Y u := by
        rw [sum_filter, sum_filter]
        refine sum_le_sum fun u _ => ?_
        have h0 : 0 ≤ (n : ℝ) ^ (-a) * wdeg Y v * wdeg Y u :=
          mul_nonneg (mul_nonneg (by positivity) hr) (hd.weight.wdeg_nonneg u)
        by_cases hpu : p u
        · rw [if_pos hpu]
          by_cases hY : Y s(v, u) = 0
          · rw [hY]; split_ifs <;> [exact h0; exact le_rfl]
          · rw [if_pos (hx u (cd_mem_of_ne hd hY) hpu)]
            exact (hd.quot v u).trans_eq (by ring)
        · rw [if_neg hpu]; split_ifs <;> [exact h0; exact le_rfl]
    _ = (n : ℝ) ^ (-a) * wdeg Y v * ∑ u ∈ univ.filter (fun u => pos u = x), wdeg Y u := by
        rw [mul_sum]
    _ ≤ (n : ℝ) ^ (-a) * wdeg Y v * C :=
        mul_le_mul_of_nonneg_left (cd_deg_pos_sum hd x) (mul_nonneg (by positivity) hr)
    _ = _ := by ring

end Data

end Combined.Proofs
