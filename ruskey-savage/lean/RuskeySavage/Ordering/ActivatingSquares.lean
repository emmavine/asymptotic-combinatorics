module

public import RuskeySavage.Statements.ForestReserveGrid

@[expose] public section

/-!
# Activating squares

`G0` is `G(0)` of the reference weight. `T M` is the set of couples (prescription, transverse direction whose translate
is free). `F a`, `Gsq a` are `F₀(α)`, `G(α)`. Proved: the degree identity of the squares and the lower bound on `G`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Ranks

noncomputable section

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-! ## Weighted degrees -/

lemma wdeg_eq_sum (Y : Sym2 (V n) → ℝ) (v : V n) : wdeg Y v = ∑ e, if v ∈ e then Y e else 0 := by
  have h : univ.filter (fun e : Sym2 (V n) => v ∈ e) = univ.image (fun u => s(v, u)) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => let ⟨u, hu⟩ := Sym2.mem_iff_exists.1 h; ⟨u, hu.symm⟩,
      fun ⟨u, hu⟩ => hu ▸ Sym2.mem_mk_left v u⟩
  rw [← sum_filter, h, sum_image]
  · rfl
  · intro a _ b _ hab
    exact Sym2.congr_right.1 hab

lemma wdeg_add (Y Z : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (fun e => Y e + Z e) v = wdeg Y v + wdeg Z v := sum_add_distrib

lemma wdeg_smul (c : ℝ) (Y : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (fun e => c * Y e) v = c * wdeg Y v := (mul_sum _ _ _).symm

lemma wdeg_sum {ι : Type*} (s : Finset ι) (Y : ι → Sym2 (V n) → ℝ) (v : V n) :
    wdeg (fun e => ∑ i ∈ s, Y i e) v = ∑ i ∈ s, wdeg (Y i) v := by
  unfold wdeg
  rw [sum_comm]

lemma wdeg_le_wdeg {Y Z : Sym2 (V n) → ℝ} (h : ∀ e, Y e ≤ Z e) (v : V n) : wdeg Y v ≤ wdeg Z v :=
  sum_le_sum fun _ _ => h _

/-! ## Cube facts -/

lemma fl_comm (i j : Fin n) (v : V n) : fl j (fl i v) = fl i (fl j v) := by
  funext k
  simp only [RuskeySavage.flip, Function.update_apply]
  by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp_all

lemma fl_fl (j : Fin n) (v : V n) : fl j (fl j v) = v := RuskeySavage.flip_flip j v

lemma fl_inj (j : Fin n) : Function.Injective (fl j : V n → V n) :=
  Function.LeftInverse.injective (g := fl j) (fl_fl j)

lemma adj_dir {u v : V n} (h : (Q n).Adj u v) : ∃ i, v = fl i u := by
  obtain ⟨i, hi⟩ := adj_iff_flip.1 h
  exact ⟨i, hi⟩

lemma adj_fl (j : Fin n) (v : V n) : (Q n).Adj v (fl j v) := adj_iff_flip.2 ⟨j, rfl⟩

lemma fl_ne (j : Fin n) (v : V n) : fl j v ≠ v := (adj_fl j v).ne'

lemma fl_dir_inj {i j : Fin n} {v : V n} (h : fl i v = fl j v) : i = j := by
  by_contra hij
  have := congrFun h i
  simp [RuskeySavage.flip, hij] at this

lemma isDir_iff {j : Fin n} {v u : V n} : IsDir j s(v, u) ↔ u = fl j v := by
  constructor
  · rintro ⟨w, hw⟩
    rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (fl_fl _ _).symm
  · rintro rfl; exact ⟨v, rfl⟩

/-- Translate of a pair in the direction `j`. -/
def tr (j : Fin n) (e : Sym2 (V n)) : Sym2 (V n) := Sym2.map (fl j) e

lemma mem_tr {j : Fin n} {e : Sym2 (V n)} {v : V n} : v ∈ tr j e ↔ fl j v ∈ e := by
  unfold tr
  rw [Sym2.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ (fl_fl j a).symm ▸ ha, fun h => ⟨_, h, fl_fl j v⟩⟩

lemma tr_tr (j : Fin n) (e : Sym2 (V n)) : tr j (tr j e) = e := by
  induction e using Sym2.ind with
  | h a b => simp [tr, fl_fl]

/-! ## Matchings -/

variable {M : Finset (Sym2 (V n))} (hM : IsMaximalMatchingOf (Q n) M)

include hM in
lemma partner_unique {v a b : V n} (ha : s(v, a) ∈ M) (hb : s(v, b) ∈ M) : a = b := by
  by_contra h
  exact CubeParity.not_two_edges hM.1.2 ha hb h

include hM in
lemma edge_unique {e e' : Sym2 (V n)} {v : V n} (he : e ∈ M) (he' : e' ∈ M) (hv : v ∈ e)
    (hv' : v ∈ e') : e = e' :=
  eq_of_deg_le_one (hM.1.2 v) he he' hv hv'

lemma mem_holes {v : V n} : v ∈ holes M ↔ ∀ w, s(v, w) ∉ M := by
  rw [show v ∈ holes M ↔ deg M v = 0 by simp [uncovered], deg_eq_zero_iff]
  constructor
  · exact fun h w hw => h _ hw (Sym2.mem_mk_left _ _)
  · intro h e he hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact h w he

include hM in
/-- A covered vertex has a partner in some direction. -/
lemma exists_dir {v : V n} (h : v ∉ holes M) : ∃ i, s(v, fl i v) ∈ M := by
  rw [mem_holes] at h
  push Not at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨i, hi⟩ := adj_dir (hM.1.1 _ hw)
  change w = fl i v at hi
  exact ⟨i, hi ▸ hw⟩

include hM in
/-- Holes are independent. -/
lemma nbr_covered {v : V n} (h : v ∈ holes M) (j : Fin n) : fl j v ∉ holes M := by
  intro h'
  have hnM : s(v, fl j v) ∉ M := (mem_holes.1 h) _
  refine hM.2 s(v, fl j v) (adj_fl j v) hnM ⟨fun e he => ?_, fun w => ?_⟩
  · rcases mem_insert.1 he with rfl | he
    exacts [adj_fl j v, hM.1.1 e he]
  · rw [deg_insert hnM]
    split_ifs with hw
    · have h0 : deg M w = 0 := by
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · simpa [uncovered] using h
        · simpa [uncovered] using h'
      omega
    · exact hM.1.2 w

lemma mem_freeE_dir {v : V n} {j : Fin n} : s(v, fl j v) ∈ freeE M ↔ s(v, fl j v) ∉ M := by
  rw [mem_freeE]
  exact ⟨And.right, fun h => ⟨adj_fl j v, h⟩⟩

/-! ## The squares -/

/-- `(π, j)`: `π` prescribed, `j` transverse to `π`, translate free. -/
def T (M : Finset (Sym2 (V n))) : Finset (Sym2 (V n) × Fin n) := by
  classical exact univ.filter fun t => t.1 ∈ M ∧ ¬ IsDir t.2 t.1 ∧ tr t.2 t.1 ∉ M

lemma mem_T {t : Sym2 (V n) × Fin n} :
    t ∈ T M ↔ t.1 ∈ M ∧ ¬ IsDir t.2 t.1 ∧ tr t.2 t.1 ∉ M := by
  classical
  unfold T
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- `m_π`. -/
def mm (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : ℕ := ((T M).filter fun t => t.1 = e).card

/-- `D_* = n (n - 1) / (n - 2)`. -/
noncomputable def Dn (n : ℕ) : ℝ := n * (n - 1) / (n - 2)

/-- `p_π = m_π / D_*`. -/
noncomputable def pp (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : ℝ := mm M e / Dn n

open Classical in
/-- Number of holes among the ends of `e`. -/
noncomputable def nh (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : ℝ :=
  ((holes M).filter fun v => v ∈ e).card

/-- The two ends of `e` are covered by opposite pairs of a square. -/
def IsSq (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : Prop :=
  ∃ x j i, e = s(x, fl j x) ∧ s(x, fl i x) ∈ M ∧ s(fl j x, fl i (fl j x)) ∈ M

open Classical in
/-- `G(0)`. -/
noncomputable def G0 (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : ℝ :=
  if e ∈ freeE M then (nh M e + (if IsSq M e then 1 else 0) + 2 / ((n : ℝ) - 2)) / Dn n else 0

noncomputable def beta (M : Finset (Sym2 (V n))) (a : Sym2 (V n) → ℝ) (t : Sym2 (V n) × Fin n) : ℝ :=
  a t.1 / mm M t.1

/-- Indicator of the image of `t`. -/
def img (t : Sym2 (V n) × Fin n) (e : Sym2 (V n)) : ℝ := if e = tr t.2 t.1 then 1 else 0

open Classical in
/-- Indicator of the two sides of the square `t`. -/
noncomputable def side (t : Sym2 (V n) × Fin n) (e : Sym2 (V n)) : ℝ :=
  if IsDir t.2 e ∧ ∃ x ∈ e, x ∈ t.1 then 1 else 0

/-- `F₀(α)`. -/
noncomputable def F (M : Finset (Sym2 (V n))) (a : Sym2 (V n) → ℝ) (e : Sym2 (V n)) : ℝ :=
  ∑ t ∈ T M, (1 / Dn n - beta M a t) * img t e

/-- `G(α)`. -/
noncomputable def Gsq (M : Finset (Sym2 (V n))) (a : Sym2 (V n) → ℝ) (e : Sym2 (V n)) : ℝ :=
  G0 M e + ∑ t ∈ T M, beta M a t * side t e

/-- The box of `α`. -/
def InBox (M : Finset (Sym2 (V n))) (a : Sym2 (V n) → ℝ) : Prop := ∀ e, 0 ≤ a e ∧ a e ≤ pp M e

lemma Dn_ge (hn : 3 ≤ n) : (n : ℝ) ≤ Dn n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Dn
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma Dn_pos (hn : 3 ≤ n) : 0 < Dn n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Dn_ge hn]

lemma mm_eq_zero {e : Sym2 (V n)} (he : e ∉ M) : mm M e = 0 := by
  unfold mm
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t ht h
  exact he (h ▸ (mem_T.1 ht).1)

lemma mm_le (e : Sym2 (V n)) : mm M e ≤ n := by
  unfold mm
  have : ((T M).filter fun t => t.1 = e).card ≤ (univ : Finset (Fin n)).card := by
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) fun a ha b hb h => ?_
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 hb).2
    exact Prod.ext (h1.trans h2.symm) h
  simpa using this

lemma pp_nonneg (hn : 3 ≤ n) (e : Sym2 (V n)) : 0 ≤ pp M e :=
  div_nonneg (Nat.cast_nonneg _) (Dn_pos hn).le

lemma pp_le_one (hn : 3 ≤ n) (e : Sym2 (V n)) : pp M e ≤ 1 := by
  unfold pp
  rw [div_le_one (Dn_pos hn)]
  exact le_trans (by exact_mod_cast mm_le e) (Dn_ge hn)

lemma InBox.zero_off (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) {e : Sym2 (V n)}
    (he : e ∉ M) : a e = 0 := by
  have h := ha e
  have : pp M e = 0 := by unfold pp; rw [mm_eq_zero he]; simp
  linarith [h.1, h.2]

lemma mm_pos {t : Sym2 (V n) × Fin n} (ht : t ∈ T M) : 0 < mm M t.1 :=
  card_pos.2 ⟨t, mem_filter.2 ⟨ht, rfl⟩⟩

lemma beta_bounds (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) {t : Sym2 (V n) × Fin n}
    (ht : t ∈ T M) : 0 ≤ beta M a t ∧ beta M a t ≤ 1 / Dn n := by
  have hm : (0 : ℝ) < mm M t.1 := by exact_mod_cast mm_pos ht
  refine ⟨div_nonneg (ha _).1 hm.le, ?_⟩
  unfold beta
  rw [div_le_iff₀ hm]
  have := (ha t.1).2
  unfold pp at this
  rwa [one_div, inv_mul_eq_div]

lemma img_nonneg (t : Sym2 (V n) × Fin n) (e : Sym2 (V n)) : 0 ≤ img t e := by
  unfold img; split_ifs <;> norm_num

lemma side_nonneg (t : Sym2 (V n) × Fin n) (e : Sym2 (V n)) : 0 ≤ side t e := by
  unfold side; split_ifs <;> norm_num

include hM in
/-- The image of `t ∈ T` is a free edge. -/
lemma img_free {t : Sym2 (V n) × Fin n} (ht : t ∈ T M) : tr t.2 t.1 ∈ freeE M := by
  obtain ⟨h1, _, h3⟩ := mem_T.1 ht
  obtain ⟨e, j⟩ := t
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨i, hi⟩ := adj_dir (hM.1.1 _ h1)
    change y = fl i x at hi
    subst y
    refine mem_freeE.2 ⟨?_, h3⟩
    change (Q n).Adj (fl j x) (fl j (fl i x))
    rw [fl_comm]
    exact adj_fl _ _

include hM in
/-- A side of the square `t ∈ T` is a free edge. -/
lemma side_free {t : Sym2 (V n) × Fin n} (ht : t ∈ T M) {e : Sym2 (V n)}
    (he : IsDir t.2 e ∧ ∃ x ∈ e, x ∈ t.1) : e ∈ freeE M := by
  obtain ⟨h1, h2, _⟩ := mem_T.1 ht
  obtain ⟨⟨w, rfl⟩, x, hx, hxt⟩ := he
  have hs : s(w, fl t.2 w) = s(x, fl t.2 x) := by
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · rfl
    · rw [fl_fl]; exact Sym2.eq_swap
  rw [hs, mem_freeE_dir]
  intro h
  have := edge_unique hM h h1 (Sym2.mem_mk_left _ _) hxt
  exact h2 (this ▸ ⟨x, rfl⟩)

include hM in
lemma F_off {a : Sym2 (V n) → ℝ} {e : Sym2 (V n)} (he : e ∉ freeE M) : F M a e = 0 := by
  refine sum_eq_zero fun t ht => ?_
  rw [img, if_neg (fun h : e = tr t.2 t.1 => he (by rw [h]; exact img_free hM ht)), mul_zero]

include hM in
lemma G_off {a : Sym2 (V n) → ℝ} {e : Sym2 (V n)} (he : e ∉ freeE M) : Gsq M a e = 0 := by
  unfold Gsq G0
  rw [if_neg he, zero_add]
  refine sum_eq_zero fun t ht => ?_
  unfold side
  rw [if_neg (fun h => he (side_free hM ht h)), mul_zero]

lemma F_nonneg (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) (e : Sym2 (V n)) : 0 ≤ F M a e :=
  sum_nonneg fun t ht =>
    mul_nonneg (sub_nonneg.2 (beta_bounds hn ha ht).2) (img_nonneg _ _)

lemma F_le_zero (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) (e : Sym2 (V n)) :
    F M a e ≤ F M 0 e := by
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (img_nonneg _ _)
  have : beta M 0 t = 0 := by simp [beta]
  rw [this]
  linarith [(beta_bounds hn ha ht).1]

lemma G0_nonneg (hn : 3 ≤ n) (e : Sym2 (V n)) : 0 ≤ G0 M e := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold G0
  split_ifs
  all_goals first
    | exact le_rfl
    | refine div_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num))
        (div_nonneg (by norm_num) (by linarith))) (Dn_pos hn).le

/-! ## Degrees -/

lemma wdeg_img (t : Sym2 (V n) × Fin n) (v : V n) :
    wdeg (img t) v = if fl t.2 v ∈ t.1 then 1 else 0 := by
  rw [wdeg_eq_sum]
  unfold img
  rw [sum_eq_single (tr t.2 t.1)]
  · rw [if_pos rfl]
    exact if_congr mem_tr rfl rfl
  · intro e _ he
    rw [if_neg he, ite_self]
  · simp

lemma wdeg_side (t : Sym2 (V n) × Fin n) (v : V n) :
    wdeg (side t) v = if v ∈ t.1 ∨ fl t.2 v ∈ t.1 then 1 else 0 := by
  classical
  unfold wdeg side
  rw [sum_eq_single (fl t.2 v)]
  · refine if_congr ?_ rfl rfl
    rw [isDir_iff]
    constructor
    · rintro ⟨_, x, hx, hxt⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      exacts [Or.inl hxt, Or.inr hxt]
    · rintro (h | h)
      · exact ⟨rfl, v, Sym2.mem_mk_left _ _, h⟩
      · exact ⟨rfl, _, Sym2.mem_mk_right _ _, h⟩
  · intro u _ hu
    rw [if_neg]
    exact fun h => hu (isDir_iff.1 h.1)
  · simp

lemma wdeg_F (a : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (F M a) v = ∑ t ∈ T M, (1 / Dn n - beta M a t) * if fl t.2 v ∈ t.1 then 1 else 0 := by
  have h : F M a = fun e => ∑ t ∈ T M, (1 / Dn n - beta M a t) * img t e := rfl
  rw [h, wdeg_sum]
  exact sum_congr rfl fun t _ => by rw [wdeg_smul, wdeg_img]

lemma wdeg_Gsq (a : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (Gsq M a) v = wdeg (G0 M) v +
      ∑ t ∈ T M, beta M a t * if v ∈ t.1 ∨ fl t.2 v ∈ t.1 then 1 else 0 := by
  have h : Gsq M a = fun e => G0 M e + ∑ t ∈ T M, beta M a t * side t e := rfl
  rw [h, wdeg_add, wdeg_sum]
  congr 1
  exact sum_congr rfl fun t _ => by rw [wdeg_smul, wdeg_side]

/-- The contributions at the prescribed ends add up to `α`. -/
lemma sum_beta (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) (v : V n) :
    ∑ t ∈ T M, beta M a t * (if v ∈ t.1 then 1 else 0) = wdeg a v := by
  rw [wdeg_eq_sum, ← sum_fiberwise_of_maps_to (s := T M) (t := univ) (g := Prod.fst)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun e _ => ?_
  have : ∑ t ∈ (T M).filter (fun t => t.1 = e), beta M a t * (if v ∈ t.1 then 1 else 0)
      = (mm M e : ℝ) * (a e / mm M e * if v ∈ e then 1 else 0) := by
    rw [mm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun t ht => by rw [beta, (mem_filter.1 ht).2, mm]
  rw [this]
  by_cases hm : mm M e = 0
  · have h0 : a e = 0 := by
      have h := ha e
      have : pp M e = 0 := by unfold pp; rw [hm]; simp
      linarith [h.1, h.2]
    simp [hm, h0]
  · have : (mm M e : ℝ) ≠ 0 := by exact_mod_cast hm
    split_ifs
    · field_simp
    · simp

include hM in
/-- `v` and `v^j` are not both on a pair transverse to `j`. -/
lemma not_both {t : Sym2 (V n) × Fin n} (ht : t ∈ T M) (v : V n) :
    ¬ (v ∈ t.1 ∧ fl t.2 v ∈ t.1) := by
  rintro ⟨h1, h2⟩
  have h := (Sym2.mem_and_mem_iff (fl_ne t.2 v).symm).1 ⟨h1, h2⟩
  exact (mem_T.1 ht).2.1 (h ▸ ⟨v, rfl⟩)

include hM in
/-- Degrees after activation: `deg (F₀(α) + G(α)) = deg (F₀(0) + G(0)) + deg α`. -/
lemma wdeg_F_add_Gsq (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) (v : V n) :
    wdeg (F M a) v + wdeg (Gsq M a) v = wdeg (F M 0) v + wdeg (G0 M) v + wdeg a v := by
  rw [wdeg_F, wdeg_Gsq, wdeg_F, ← sum_beta hn ha]
  have : ∑ t ∈ T M, (1 / Dn n - beta M a t) * (if fl t.2 v ∈ t.1 then 1 else 0) +
      ∑ t ∈ T M, beta M a t * (if v ∈ t.1 ∨ fl t.2 v ∈ t.1 then 1 else 0)
      = ∑ t ∈ T M, (1 / Dn n - beta M 0 t) * (if fl t.2 v ∈ t.1 then 1 else 0) +
        ∑ t ∈ T M, beta M a t * (if v ∈ t.1 then 1 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have h0 : beta M 0 t = 0 := by simp [beta]
    have hb := not_both hM ht v
    rw [h0]
    by_cases h1 : v ∈ t.1 <;> by_cases h2 : fl t.2 v ∈ t.1
    · exact absurd ⟨h1, h2⟩ hb
    all_goals simp [h1, h2]
  linarith

/-- The lower bound on `G`, first part. -/
lemma wdeg_Gsq_ge (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) (v : V n) :
    wdeg (G0 M) v + wdeg a v ≤ wdeg (Gsq M a) v := by
  rw [wdeg_Gsq, ← sum_beta hn ha]
  refine add_le_add le_rfl (sum_le_sum fun t ht => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (beta_bounds hn ha ht).1
  by_cases h : v ∈ t.1
  · simp [h]
  · rw [if_neg h]; split_ifs <;> norm_num

/-! ## The degree of `F₀(0) + G(0)` -/

open Classical in
/-- The direction `j` gives a unit of `F₀(0)` at `v`. -/
noncomputable def FU (M : Finset (Sym2 (V n))) (v : V n) (j : Fin n) : ℝ :=
  if ∃ e, (e, j) ∈ T M ∧ fl j v ∈ e then 1 else 0

include hM in
lemma wdeg_F0 (v : V n) : wdeg (F M 0) v = (∑ j, FU M v j) / Dn n := by
  classical
  have h0 : ∀ t : Sym2 (V n) × Fin n, beta M 0 t = 0 := fun t => by simp [beta]
  rw [wdeg_F, sum_div]
  rw [← sum_fiberwise_of_maps_to (s := T M) (t := univ) (g := Prod.snd) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  simp only [h0, sub_zero, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
  unfold FU
  split_ifs with h
  · obtain ⟨e, he, hv⟩ := h
    have : (T M).filter (fun t => t.2 = j ∧ fl t.2 v ∈ t.1) = {(e, j)} := by
      ext ⟨e', j'⟩
      simp only [mem_filter, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨ht, rfl, hv'⟩
        exact ⟨edge_unique hM (mem_T.1 ht).1 (mem_T.1 he).1 hv' hv, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨he, rfl, hv⟩
    rw [this]; simp
  · have : (T M).filter (fun t => t.2 = j ∧ fl t.2 v ∈ t.1) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro ⟨e, j'⟩ ht ⟨rfl, hv⟩
      exact h ⟨e, ht, hv⟩
    rw [this]; simp

include hM in
lemma wdeg_dirs {Y : Sym2 (V n) → ℝ} (hY : ∀ e, e ∉ freeE M → Y e = 0) (v : V n) :
    wdeg Y v = ∑ j, Y s(v, fl j v) := by
  unfold wdeg
  rw [← sum_image (s := univ) (g := fun j => fl j v) (f := fun u => Y s(v, u))
    (fun a _ b _ h => fl_dir_inj h)]
  refine (sum_subset (subset_univ _) fun u _ hu => hY _ fun h => hu ?_).symm
  obtain ⟨j, hj⟩ := adj_dir (mem_freeE.1 h).1
  change u = fl j v at hj
  subst u
  exact mem_image_of_mem _ (mem_univ j)

lemma nh_dir (v : V n) (j : Fin n) :
    nh M s(v, fl j v) = (if v ∈ holes M then 1 else 0) + (if fl j v ∈ holes M then 1 else 0) := by
  classical
  unfold nh
  have h : (holes M).filter (fun w => w ∈ s(v, fl j v)) = ({v, fl j v} : Finset (V n)).filter
      (fun w => w ∈ holes M) := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton, Sym2.mem_iff]
    tauto
  rw [h, card_filter, sum_pair (fl_ne j v).symm]
  push_cast
  rfl

include hM in
lemma dir_hole (hn : 3 ≤ n) {v : V n} (hv : v ∈ holes M) (j : Fin n) :
    Dn n * G0 M s(v, fl j v) + FU M v j = 2 + 2 / ((n : ℝ) - 2) := by
  classical
  have hD := (Dn_pos hn).ne'
  have hfree : s(v, fl j v) ∈ freeE M := mem_freeE_dir.2 (mem_holes.1 hv _)
  have hcov := nbr_covered hM hv j
  have hsq : ¬ IsSq M s(v, fl j v) := by
    rintro ⟨x, j', i, he, h1, h2⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact mem_holes.1 hv _ h1
    · exact mem_holes.1 hv _ h2
  have hF : FU M v j = 1 := by
    obtain ⟨i, hi⟩ := exists_dir hM hcov
    refine if_pos ⟨s(fl j v, fl i (fl j v)), mem_T.2 ⟨hi, ?_, ?_⟩, Sym2.mem_mk_left _ _⟩
    · rw [isDir_iff]
      intro h
      have := fl_dir_inj h
      subst this
      rw [fl_fl] at hi
      exact mem_holes.1 hv _ (by rwa [Sym2.eq_swap])
    · intro h
      have : v ∈ tr j s(fl j v, fl i (fl j v)) := mem_tr.2 (Sym2.mem_mk_left _ _)
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 this
      exact mem_holes.1 hv w (hw ▸ h)
  rw [G0, if_pos hfree, if_neg hsq, nh_dir, if_pos hv, if_neg hcov, hF, mul_div_cancel₀ _ hD]
  ring

include hM in
lemma dir_covered (hn : 3 ≤ n) {v : V n} {i0 : Fin n} (h0 : s(v, fl i0 v) ∈ M) (j : Fin n) :
    Dn n * G0 M s(v, fl j v) + FU M v j = if j = i0 then 0 else 1 + 2 / ((n : ℝ) - 2) := by
  classical
  have hD := (Dn_pos hn).ne'
  have hv : v ∉ holes M := fun h => mem_holes.1 h _ h0
  have honly : ∀ i, s(v, fl i v) ∈ M → i = i0 := fun i h =>
    fl_dir_inj (partner_unique hM h h0)
  split_ifs with hj
  · subst hj
    have h1 : FU M v j = 0 := by
      refine if_neg fun ⟨e, he, hm⟩ => ?_
      have : e = s(v, fl j v) :=
        edge_unique hM (mem_T.1 he).1 h0 hm (Sym2.mem_mk_right _ _)
      exact (mem_T.1 he).2.1 (this ▸ ⟨v, rfl⟩)
    rw [G0, if_neg (fun h => mem_freeE_dir.1 h h0), h1, mul_zero, add_zero]
  have hfree : s(v, fl j v) ∈ freeE M :=
    mem_freeE_dir.2 fun h => hj (honly j h)
  have key : nh M s(v, fl j v) + (if IsSq M s(v, fl j v) then 1 else 0) + FU M v j = 1 := by
    rw [nh_dir, if_neg hv, zero_add]
    have hsq : IsSq M s(v, fl j v) ↔ s(fl j v, fl i0 (fl j v)) ∈ M := by
      constructor
      · rintro ⟨x, j', i, he, h1, h2⟩
        rcases Sym2.eq_iff.1 he with ⟨hx, h⟩ | ⟨hx, h⟩
        · subst x
          obtain rfl := fl_dir_inj h
          obtain rfl := honly _ h1
          exact h2
        · have hx' : x = fl j v := h.symm
          subst x
          have hjj : j = j' := by
            have h' := congrArg (fl j') hx
            rw [fl_fl] at h'
            exact (fl_dir_inj h').symm
          subst j'
          rw [fl_fl] at h2
          obtain rfl := honly _ h2
          exact h1
      · exact fun h => ⟨v, j, i0, rfl, h0, h⟩
    by_cases hh : fl j v ∈ holes M
    · have h1 : FU M v j = 0 := by
        refine if_neg fun ⟨e, he, hm⟩ => ?_
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hm
        exact mem_holes.1 hh w (mem_T.1 he).1
      rw [if_pos hh, if_neg (fun h => mem_holes.1 hh _ (hsq.1 h)), h1]
      ring
    rw [if_neg hh, zero_add]
    obtain ⟨i, hi⟩ := exists_dir hM hh
    have hij : i ≠ j := by
      rintro rfl
      rw [fl_fl, Sym2.eq_swap] at hi
      exact hj (honly _ hi)
    by_cases hi0 : i = i0
    · subst hi0
      have h1 : FU M v j = 0 := by
        refine if_neg fun ⟨e, he, hm⟩ => ?_
        have he' : e = s(fl j v, fl i (fl j v)) :=
          edge_unique hM (mem_T.1 he).1 hi hm (Sym2.mem_mk_left _ _)
        refine (mem_T.1 he).2.2 ?_
        have : tr j e = s(v, fl i v) := by
          rw [he']
          change s(fl j (fl j v), fl j (fl i (fl j v))) = _
          rw [fl_comm i j (fl j v), fl_fl]
        rw [this]; exact h0
      rw [if_pos (hsq.2 hi), h1, add_zero]
    · have h1 : FU M v j = 1 := by
        refine if_pos ⟨s(fl j v, fl i (fl j v)), mem_T.2 ⟨hi, ?_, ?_⟩, Sym2.mem_mk_left _ _⟩
        · rw [isDir_iff]
          exact fun h => hij (fl_dir_inj h)
        · have : tr j s(fl j v, fl i (fl j v)) = s(v, fl i v) := by
            change s(fl j (fl j v), fl j (fl i (fl j v))) = _
            rw [fl_comm i j (fl j v), fl_fl]
          change tr j s(fl j v, fl i (fl j v)) ∉ M
          rw [this]
          exact fun h => hi0 (honly i h)
      rw [if_neg (fun h => hi0 (fl_dir_inj (partner_unique hM hi (hsq.1 h)))), h1, zero_add]
  rw [G0, if_pos hfree, mul_div_cancel₀ _ hD]
  linarith

include hM in
/-- The reference weight: `F₀(0) + G(0)` has degrees `b`. -/
lemma wdeg_base (hn : 3 ≤ n) (v : V n) : wdeg (F M 0) v + wdeg (G0 M) v = bdem M v := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hD := (Dn_pos hn).ne'
  have hsum : wdeg (F M 0) v + wdeg (G0 M) v =
      (∑ j, (Dn n * G0 M s(v, fl j v) + FU M v j)) / Dn n := by
    rw [wdeg_F0 hM, wdeg_dirs hM (Y := G0 M) (fun e he => by rw [G0, if_neg he]), sum_add_distrib,
      ← mul_sum]
    field_simp
    ring
  rw [hsum]
  by_cases hv : v ∈ holes M
  · have hd : deg M v = 0 := by simpa [uncovered] using hv
    have hb : bdem M v = 2 := by unfold bdem; omega
    rw [sum_congr rfl (fun j _ => dir_hole hM hn hv j), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hb, Dn]
    push_cast
    field_simp
    ring
  · obtain ⟨i0, hi0⟩ := exists_dir hM hv
    have hd : deg M v = 1 := by
      have h1 := hM.1.2 v
      have h2 : deg M v ≠ 0 := fun h => hv (by simpa [uncovered] using h)
      omega
    have hb : bdem M v = 1 := by unfold bdem; omega
    rw [sum_congr rfl (fun j _ => dir_covered hM hn hi0 j), hb, sum_ite, sum_const_zero, zero_add,
      sum_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Dn]
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring

include hM in
/-- At a covered vertex of the pair `π`, `deg F₀(0) ≤ p_π`. -/
lemma wdeg_F0_covered (hn : 3 ≤ n) {v : V n} {i0 : Fin n} (h0 : s(v, fl i0 v) ∈ M) :
    wdeg (F M 0) v ≤ pp M s(v, fl i0 v) := by
  classical
  rw [wdeg_F0 hM]
  unfold pp
  refine div_le_div_of_nonneg_right ?_ (Dn_pos hn).le
  unfold FU
  rw [sum_boole]
  norm_cast
  refine card_le_card_of_injOn (fun j => (s(v, fl i0 v), j)) (fun j hj => ?_)
    (fun a _ b _ h => (Prod.mk.inj h).2)
  obtain ⟨e, he, hm⟩ := (mem_filter.1 hj).2
  obtain ⟨heM, hdir, hfree⟩ := mem_T.1 he
  refine mem_filter.2 ⟨mem_T.2 ⟨h0, ?_, ?_⟩, rfl⟩
  · change ¬ IsDir j s(v, fl i0 v)
    rw [isDir_iff]
    intro h
    have hm0 : fl j v ∈ s(v, fl i0 v) := by rw [h]; exact Sym2.mem_mk_right _ _
    have : e = s(v, fl i0 v) := edge_unique hM heM h0 hm hm0
    exact hdir (this ▸ isDir_iff.2 h)
  · intro h
    have hm' : fl j v ∈ tr j s(v, fl i0 v) := by
      rw [mem_tr, fl_fl]; exact Sym2.mem_mk_left _ _
    have : e = tr j s(v, fl i0 v) := edge_unique hM heM h hm hm'
    apply hfree
    change tr j e ∈ M
    rw [this, tr_tr]
    exact h0

include hM in
lemma wdeg_F0_hole (hn : 3 ≤ n) {v : V n} (hv : v ∈ holes M) : wdeg (F M 0) v ≤ 1 := by
  rw [wdeg_F0 hM, div_le_one (Dn_pos hn)]
  refine le_trans ?_ (Dn_ge hn)
  have : ∑ j, FU M v j ≤ ∑ _j : Fin n, (1 : ℝ) :=
    sum_le_sum fun j _ => by unfold FU; split_ifs <;> norm_num
  simpa using this

/-! ## Bounds on the edges -/

lemma G0_low (hn : 3 ≤ n) {e : Sym2 (V n)} (he : e ∈ freeE M) : 2 / (n : ℝ) ^ 2 ≤ G0 M e := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < n - 2 := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h0 : (0 : ℝ) < n := by linarith
  have hb : 2 / (n : ℝ) ^ 2 ≤ 2 / ((n : ℝ) - 2) / Dn n := by
    have : 2 / ((n : ℝ) - 2) / Dn n = 2 / (n * (n - 1)) := by
      unfold Dn; field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos h0 h1) (by nlinarith)
  refine hb.trans ?_
  rw [G0, if_pos he]
  refine div_le_div_of_nonneg_right ?_ (Dn_pos hn).le
  have hnh : 0 ≤ nh M e := Nat.cast_nonneg _
  split_ifs <;> linarith

include hM in
/-- A side of a square gets at most one contribution per end. -/
lemma sum_side_le (e : Sym2 (V n)) : ∑ t ∈ T M, side t e ≤ 2 := by
  classical
  unfold side
  rw [sum_boole]
  induction e using Sym2.ind with
  | h x y =>
    have h : ((T M).filter fun t => IsDir t.2 s(x, y) ∧ ∃ z ∈ s(x, y), z ∈ t.1).card ≤
        (M.filter (fun e => x ∈ e) ∪ M.filter (fun e => y ∈ e)).card := by
      refine card_le_card_of_injOn Prod.fst (fun t ht => ?_) (fun a ha b hb h => ?_)
      · obtain ⟨hT, _, z, hz, hzt⟩ := mem_filter.1 ht
        rw [mem_coe, mem_union, mem_filter, mem_filter]
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        exacts [Or.inl ⟨(mem_T.1 hT).1, hzt⟩, Or.inr ⟨(mem_T.1 hT).1, hzt⟩]
      · have h1 := (mem_filter.1 ha).2.1
        have h2 := (mem_filter.1 hb).2.1
        rw [isDir_iff] at h1 h2
        exact Prod.ext h (fl_dir_inj (h1.symm.trans h2))
    have h2 := (h.trans (card_union_le _ _)).trans (add_le_add (hM.1.2 x) (hM.1.2 y))
    exact_mod_cast h2

include hM in
lemma Gsq_high (hn : 3 ≤ n) {a : Sym2 (V n) → ℝ} (ha : InBox M a) (e : Sym2 (V n)) :
    Gsq M a e ≤ 7 / n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := Dn_pos hn
  have h1 : G0 M e ≤ 5 / Dn n := by
    unfold G0
    split_ifs with hf hs
    all_goals try exact div_nonneg (by norm_num) hD.le
    all_goals
      refine div_le_div_of_nonneg_right ?_ hD.le
      have hnh : nh M e ≤ 2 := by
        obtain ⟨hadj, _⟩ := mem_freeE.1 hf
        clear hf
        induction e using Sym2.ind with
        | h x y =>
          obtain ⟨j, hj⟩ := adj_dir hadj
          change y = fl j x at hj
          subst y
          change nh M s(x, fl j x) ≤ 2
          rw [nh_dir]
          split_ifs <;> norm_num
      have : 2 / ((n : ℝ) - 2) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  have h2 : ∑ t ∈ T M, beta M a t * side t e ≤ 2 / Dn n := by
    calc ∑ t ∈ T M, beta M a t * side t e ≤ ∑ t ∈ T M, 1 / Dn n * side t e :=
          sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_right (beta_bounds hn ha ht).2 (side_nonneg _ _)
      _ = 1 / Dn n * ∑ t ∈ T M, side t e := (mul_sum _ _ _).symm
      _ ≤ 1 / Dn n * 2 :=
          mul_le_mul_of_nonneg_left (sum_side_le hM e) (div_nonneg zero_le_one hD.le)
      _ = 2 / Dn n := by ring
  have h4 : (7 : ℝ) / Dn n ≤ 7 / n :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (Dn_ge hn)
  have h5 : (5 : ℝ) / Dn n + 2 / Dn n = 7 / Dn n := by ring
  unfold Gsq
  linarith

end

end Combined.Ranks
