module

public import RibbonTilings.Defs
public import RibbonTilings.LevelOp

/-!
# The upper bound

For every finite region `R` and every `n ≥ 1`,
`log (number of tilings) ≤ (|R| / n) * U n`.
-/

@[expose] public section

open scoped Real Topology
open Finset

namespace RibbonTilings

/-! ## The function `F` -/

lemma integrable_logsin (a b : ℝ) :
    IntervalIntegrable (fun u => Real.log (2 * Real.sin (π * u))) MeasureTheory.volume a b := by
  refine MeromorphicOn.intervalIntegrable_log (f := fun u => 2 * Real.sin (π * u))
    (fun x _ => ?_)
  refine AnalyticAt.meromorphicAt ?_
  exact analyticAt_const.mul (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id))

lemma integral_logsin_half : ∫ v in (0 : ℝ)..(1 / 2), Real.log (2 * Real.sin (π * v)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.log (2 * Real.sin t)) Real.pi_ne_zero]
  have e : π * (1 / 2) = π / 2 := by ring
  rw [mul_zero, e]
  have h : ∫ t in (0 : ℝ)..(π / 2), Real.log (2 * Real.sin t)
      = ∫ t in (0 : ℝ)..(π / 2), (Real.log 2 + Real.log (Real.sin t)) := by
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le (by positivity)] at ht
    have : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos]))
    exact Real.log_mul two_ne_zero this.ne'
  have hi : IntervalIntegrable (fun t => Real.log (Real.sin t)) MeasureTheory.volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  rw [h, intervalIntegral.integral_add intervalIntegrable_const hi,
    integral_log_sin_zero_pi_div_two, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have : π / 2 * Real.log 2 + -Real.log 2 * π / 2 = 0 := by ring
  rw [this, mul_zero]

lemma F_eq (x : ℝ) : F x = -∫ v in (0 : ℝ)..(1 / 2 - x), Real.log (2 * Real.sin (π * v)) := by
  have h1 : F x = ∫ v in (1 / 2 - x)..(1 / 2), Real.log (2 * Real.sin (π * v)) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
      (fun v => Real.log (2 * Real.sin (π * v))) (1 / 2)
    rw [sub_zero] at h
    rw [← h]
    unfold F
    refine intervalIntegral.integral_congr fun u _ => ?_
    have e : π * (1 / 2 - u) = π / 2 - π * u := by ring
    simp only [e, Real.sin_pi_div_two_sub]
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (integrable_logsin 0 (1 / 2 - x)) (integrable_logsin (1 / 2 - x) (1 / 2))
  rw [integral_logsin_half] at h2
  rw [h1]; linarith

lemma U_eq (n : ℕ) (hn : n ≠ 0) : U n = 2 * n * F (((n : ℝ) - 1) / (2 * n)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : 1 / 2 - ((n : ℝ) - 1) / (2 * n) = 1 / (2 * n) := by field_simp; ring
  rw [F_eq, e, U]
  have h : ∫ y in (0 : ℝ)..1, Real.log (2 * Real.sin (π * y / (2 * n)))
      = (2 * n) * ∫ v in (0 : ℝ)..(1 / (2 * n)), Real.log (2 * Real.sin (π * v)) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := 1)
      (fun v => Real.log (2 * Real.sin (π * v))) (c := 2 * (n : ℝ)) (by positivity)
    rw [zero_div, smul_eq_mul] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun y _ => by simp only [mul_div_assoc]
  rw [h]; ring

lemma F_concave : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) F := by
  have hcos : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < Real.cos (π * x) := by
    intro x hx
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, hx.1]
    · nlinarith [Real.pi_pos, hx.2]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (Real.log (2 * Real.cos (π * x))) x := by
    intro x hx
    refine intervalIntegral.integral_hasDerivAt_right (integrable_logcos _ _)
      ?_ ?_
    · exact (Real.measurable_log.comp (by fun_prop)).stronglyMeasurable.stronglyMeasurableAtFilter
    · refine ContinuousAt.log (by fun_prop) ?_
      exact (mul_pos two_pos (hcos x hx)).ne'
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) F_continuous.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hd a ha).deriv, (hd b hb).deriv]
    refine Real.log_le_log (mul_pos two_pos (hcos b hb)) ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha.1.le) ?_
      (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
    nlinarith [Real.pi_pos, hb.2]

/-! ## A transfer lemma for block matrices -/

lemma opBound_of_blocks {V W α β Υ : Type*} [Fintype V] [Fintype W] [Fintype α] [Fintype β]
    [Fintype Υ] (M : V → W → ℝ) (hM : ∀ v w, 0 ≤ M v w) (K : α → β → ℝ) (c : ℝ)
    (hK : OpBound K c) (G : V → Prop) (H : W → Prop)
    (hsupp : ∀ v w, M v w ≠ 0 → G v ∧ H w)
    (e₁ : {v // G v} → α × Υ) (e₂ : {w // H w} → β × Υ)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (hle : ∀ (v : {v // G v}) (w : {w // H w}), M v.1 w.1 ≠ 0 →
      (e₁ v).2 = (e₂ w).2 ∧ M v.1 w.1 ≤ K (e₁ v).1 (e₂ w).1) (hKnn : ∀ a b, 0 ≤ K a b) :
    OpBound M c := by
  classical
  refine ⟨hK.1, fun x => ?_⟩
  set y : β × Υ → ℝ := Function.extend e₂ (fun w => |x w.1|) 0 with hy
  have hy0 : ∀ p, 0 ≤ y p := by
    intro p
    by_cases h : ∃ w, e₂ w = p
    · obtain ⟨w, rfl⟩ := h
      rw [hy, h₂.extend_apply]; exact abs_nonneg _
    · rw [hy, Function.extend_apply' _ _ _ h]; exact le_rfl
  have row : ∀ v : {v // G v}, (∑ w, M v.1 w * x w) ^ 2
      ≤ (∑ b, K (e₁ v).1 b * y (b, (e₁ v).2)) ^ 2 := by
    intro v
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) 2
    have s1 : ∑ w, |M v.1 w * x w| = ∑ w : {w // H w}, M v.1 w.1 * |x w.1| := by
      refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun w hw => ?_)
        fun w => ?_).symm
      · have : M v.1 w = 0 := by
          by_contra h
          exact hw ⟨⟨w, (hsupp _ _ h).2⟩, rfl⟩
        simp [this]
      · rw [abs_mul, abs_of_nonneg (hM _ _)]
    have s2 : ∑ b, K (e₁ v).1 b * y (b, (e₁ v).2)
        = ∑ p : β × Υ, if p.2 = (e₁ v).2 then K (e₁ v).1 p.1 * y p else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_ite_eq' univ (e₁ v).2 (fun u => K (e₁ v).1 b * y (b, u)), if_pos (mem_univ _)]
    rw [s1, s2]
    set g : β × Υ → ℝ := fun p => if p.2 = (e₁ v).2 then K (e₁ v).1 p.1 * y p else 0 with hg
    have g0 : ∀ p, 0 ≤ g p := by
      intro p
      simp only [hg]
      split_ifs
      · exact mul_nonneg (hKnn _ _) (hy0 _)
      · exact le_rfl
    calc ∑ w : {w // H w}, M v.1 w.1 * |x w.1| ≤ ∑ w, g (e₂ w) := by
          refine sum_le_sum fun w _ => ?_
          by_cases h : M v.1 w.1 = 0
          · rw [h, zero_mul]; exact g0 _
          · obtain ⟨h3, h4⟩ := hle v w h
            simp only [hg]
            rw [if_pos h3.symm, hy, h₂.extend_apply]
            exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      _ = ∑ p ∈ univ.image e₂, g p := by rw [sum_image fun a _ b _ h => h₂ h]
      _ ≤ ∑ p, g p := sum_le_univ_sum_of_nonneg g0
  have lhs : ∑ v, (∑ w, M v w * x w) ^ 2 = ∑ v : {v // G v}, (∑ w, M v.1 w * x w) ^ 2 := by
    refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun v hv => ?_)
      fun v => rfl).symm
    have : ∀ w, M v w = 0 := by
      intro w
      by_contra h
      exact hv ⟨⟨v, (hsupp _ _ h).1⟩, rfl⟩
    simp [this]
  have rhs : ∑ p, y p ^ 2 ≤ ∑ w, x w ^ 2 := by
    have e : ∑ p, y p ^ 2 = ∑ w : {w // H w}, x w.1 ^ 2 := by
      refine (Fintype.sum_of_injective e₂ h₂ _ _ (fun p hp => ?_) fun w => ?_).symm
      · rw [hy, Function.extend_apply' _ _ _ (by simpa using hp)]; simp
      · rw [hy, h₂.extend_apply, sq_abs]
    rw [e, ← sum_subtype (univ.filter H) (by simp) (fun w => x w ^ 2)]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  set f : α × Υ → ℝ := fun p => (∑ b, K p.1 b * y (b, p.2)) ^ 2 with hf
  calc ∑ v, (∑ w, M v w * x w) ^ 2 = ∑ v : {v // G v}, (∑ w, M v.1 w * x w) ^ 2 := lhs
    _ ≤ ∑ v, f (e₁ v) := sum_le_sum fun v _ => row v
    _ = ∑ p ∈ univ.image e₁, f p := by rw [sum_image fun a _ b _ h => h₁ h]
    _ ≤ ∑ p, f p := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ u, ∑ a, (∑ b, K a b * y (b, u)) ^ 2 := by
        rw [Fintype.sum_prod_type, sum_comm]
    _ ≤ ∑ u, c ^ 2 * ∑ b, y (b, u) ^ 2 := sum_le_sum fun u _ => hK.2 _
    _ = c ^ 2 * ∑ p, y p ^ 2 := by
        rw [← mul_sum, Fintype.sum_prod_type_right]
    _ ≤ c ^ 2 * ∑ w, x w ^ 2 := mul_le_mul_of_nonneg_left rhs (sq_nonneg _)

/-! ## RibbonTilings and levels -/

def level (c : Cell) : ℤ := c.1 + c.2

/-- A ribbon has exactly one cell on each of `n` consecutive levels. -/
lemma ribbon_structure {n : ℕ} {s : Finset Cell} (h : IsRibbon n s) :
    ∃ c : Fin n → Cell, s = univ.image c ∧
      (∀ i j : Fin n, level (c j) - level (c i) = (j : ℕ) - (i : ℕ)) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        (c ⟨i.val + 1, hi⟩).1 = (c i).1 ∨ (c ⟨i.val + 1, hi⟩).1 = (c i).1 + 1) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, rfl, ?_, ?_⟩
  · have key : ∀ (k : ℕ) (hk : k < n), level (c ⟨k, hk⟩) = level (c ⟨0, by omega⟩) + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hc ⟨k, by omega⟩ hk
        have : level (c ⟨k + 1, hk⟩) = level (c ⟨k, by omega⟩) + 1 := by
          rcases h2 with h2 | h2 <;>
          · simp only at h2
            rw [h2]; simp [level]; ring
        rw [this, h1]; push_cast; ring
    intro i j
    have h1 := key i.val i.isLt
    have h2 := key j.val j.isLt
    simp only [Fin.eta] at h1 h2
    rw [h1, h2]; ring
  · intro i hi
    rcases hc i hi with h | h <;> rw [h] <;> simp

lemma ribbon_card {n : ℕ} {s : Finset Cell} (h : IsRibbon n s) : s.card = n := by
  obtain ⟨c, rfl, hl, -⟩ := ribbon_structure h
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  have := hl i j
  rw [hij, sub_self] at this
  exact Fin.ext (by omega)

lemma tiling_card {n : ℕ} {R : Finset Cell} {T : Finset (Finset Cell)} (h : IsTiling n R T) :
    R.card = T.card * n := by
  conv_lhs => rw [← h.2.2]
  rw [card_biUnion h.2.1]
  exact sum_const_nat fun s hs => ribbon_card (h.1 s hs)

section Fixed

variable (n : ℕ) (R : Finset Cell)

/-- Abscissae of the cells of `R` on level `ℓ`. -/
def lev (ℓ : ℤ) : Finset ℤ := (R.filter fun c => level c = ℓ).image Prod.fst

def cellAt (ℓ x : ℤ) : Cell := (x, ℓ - x)

lemma level_cellAt (ℓ x : ℤ) : level (cellAt ℓ x) = ℓ := by simp [level, cellAt]

lemma cellAt_level (c : Cell) : cellAt (level c) c.1 = c := by
  simp [level, cellAt]

lemma mem_lev {ℓ x : ℤ} : x ∈ lev R ℓ ↔ cellAt ℓ x ∈ R := by
  unfold lev
  rw [mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_filter] at hc
    rw [← hc.2, cellAt_level]; exact hc.1
  · intro h
    exact ⟨cellAt ℓ x, mem_filter.2 ⟨h, level_cellAt ℓ x⟩, rfl⟩

lemma card_lev (ℓ : ℤ) : (lev R ℓ).card = (R.filter fun c => level c = ℓ).card := by
  refine card_image_of_injOn fun a ha b hb h => ?_
  rw [mem_coe, mem_filter] at ha hb
  rw [← cellAt_level a, ← cellAt_level b, ha.2, hb.2, h]

/-- Position of a cell inside the ribbon of `T` which covers it. -/
def offset (T : Finset (Finset Cell)) (c : Cell) : ℕ :=
  ((T.biUnion fun s => if c ∈ s then s else ∅).filter fun d => level d < level c).card

variable {n R}

lemma offset_eq {T : Finset (Finset Cell)} (hT : IsTiling n R T) {c : Fin n → Cell}
    (hs : univ.image c ∈ T)
    (hl : ∀ i j : Fin n, level (c j) - level (c i) = (j : ℕ) - (i : ℕ)) (i : Fin n) :
    offset T (c i) = i := by
  have hci : c i ∈ univ.image c := mem_image_of_mem _ (mem_univ _)
  have e : (T.biUnion fun s => if c i ∈ s then s else ∅) = univ.image c := by
    ext d
    rw [mem_biUnion]
    constructor
    · rintro ⟨t, ht, hd⟩
      split_ifs at hd with h
      · have : t = univ.image c := by
          by_contra hne
          exact disjoint_left.1 (hT.2.1 ht hs hne) h hci
        exact this ▸ hd
      · simp at hd
    · intro hd
      exact ⟨_, hs, by rwa [if_pos hci]⟩
  unfold offset
  rw [e]
  have : (univ.image c).filter (fun d => level d < level (c i)) = (Iio i).image c := by
    ext d
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      have := hl i j
      exact ⟨j, by rw [Fin.lt_def]; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have := hl i j
      rw [Fin.lt_def] at hj
      exact ⟨⟨j, rfl⟩, by omega⟩
  rw [this, card_image_of_injective, Fin.card_Iio]
  intro a b hab
  have := hl a b
  rw [hab, sub_self] at this
  exact Fin.ext (by omega)

/-- Every cell of `R` belongs to a ribbon of the tiling, at the position `offset T c`. -/
lemma exists_ribbon {T : Finset (Finset Cell)} (hT : IsTiling n R T) {d : Cell} (hd : d ∈ R) :
    ∃ c : Fin n → Cell, univ.image c ∈ T ∧
      (∀ i j : Fin n, level (c j) - level (c i) = (j : ℕ) - (i : ℕ)) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        (c ⟨i.val + 1, hi⟩).1 = (c i).1 ∨ (c ⟨i.val + 1, hi⟩).1 = (c i).1 + 1) ∧
      ∃ i : Fin n, c i = d ∧ offset T d = i := by
  rw [← hT.2.2, mem_biUnion] at hd
  obtain ⟨s, hs, hds⟩ := hd
  obtain ⟨c, hc, hl, hst⟩ := ribbon_structure (hT.1 s hs)
  change d ∈ s at hds
  rw [hc] at hds hs
  obtain ⟨i, -, rfl⟩ := mem_image.1 hds
  exact ⟨c, hs, hl, hst, i, rfl, offset_eq hT hs hl i⟩

lemma offset_lt {T : Finset (Finset Cell)} (hT : IsTiling n R T) {d : Cell} (hd : d ∈ R) :
    offset T d < n := by
  obtain ⟨c, -, -, -, i, -, h⟩ := exists_ribbon hT hd
  rw [h]; exact i.isLt

lemma ribbon_mem {T : Finset (Finset Cell)} (hT : IsTiling n R T) {c : Fin n → Cell}
    (hs : univ.image c ∈ T) (i : Fin n) : c i ∈ R :=
  hT.2.2 ▸ subset_biUnion_of_mem id hs (mem_image_of_mem _ (mem_univ _))

variable (n R)

/-- The word on level `ℓ`: the position of each cell inside its ribbon. -/
abbrev Word (ℓ : ℤ) := {x // x ∈ lev R ℓ} → Fin n

variable {n R}

/-- Cells of level `ℓ` whose ribbon continues. -/
def surv {ℓ : ℤ} (w : Word n R ℓ) : Finset ℤ :=
  ((lev R ℓ).attach.filter fun x => (w x).val + 1 < n).image Subtype.val

/-- Cells of level `ℓ` whose ribbon started before. -/
def cont {ℓ : ℤ} (w : Word n R ℓ) : Finset ℤ :=
  ((lev R ℓ).attach.filter fun x => 0 < (w x).val).image Subtype.val

lemma mem_surv {ℓ : ℤ} (w : Word n R ℓ) (x : ℤ) :
    x ∈ surv w ↔ ∃ h : x ∈ lev R ℓ, (w ⟨x, h⟩).val + 1 < n := by
  simp [surv]

lemma mem_cont {ℓ : ℤ} (w : Word n R ℓ) (x : ℤ) :
    x ∈ cont w ↔ ∃ h : x ∈ lev R ℓ, 0 < (w ⟨x, h⟩).val := by
  simp [cont]

lemma surv_subset {ℓ : ℤ} (w : Word n R ℓ) : surv w ⊆ lev R ℓ := fun _ h => ((mem_surv w _).1 h).1

lemma cont_subset {ℓ : ℤ} (w : Word n R ℓ) : cont w ⊆ lev R ℓ := fun _ h => ((mem_cont w _).1 h).1

/-- `f` transports the word `w` to the word `w'` on the next level. -/
def Follows {ℓ ℓ' : ℤ} (w : Word n R ℓ) (w' : Word n R ℓ') (f : ℤ → ℤ) : Prop :=
  Set.BijOn f (surv w) (cont w') ∧ (∀ a ∈ surv w, f a = a ∨ f a = a + 1) ∧
  ∀ a (ha : a ∈ lev R ℓ) (hb : f a ∈ lev R ℓ'), a ∈ surv w →
    (w' ⟨f a, hb⟩).val = (w ⟨a, ha⟩).val + 1

/-- The word of a tiling on level `ℓ`. -/
def word (hn : 0 < n) (T : Finset (Finset Cell)) (ℓ : ℤ) : Word n R ℓ :=
  fun x => if h : offset T (cellAt ℓ x.1) < n then ⟨_, h⟩ else ⟨0, hn⟩

lemma word_val (hn : 0 < n) {T : Finset (Finset Cell)} (hT : IsTiling n R T) {ℓ x : ℤ}
    (hx : x ∈ lev R ℓ) : (word hn T ℓ ⟨x, hx⟩).val = offset T (cellAt ℓ x) := by
  unfold word
  rw [dif_pos (offset_lt hT ((mem_lev R).1 hx))]

lemma exists_follows (hn : 0 < n) {T : Finset (Finset Cell)} (hT : IsTiling n R T) (ℓ : ℤ) :
    ∃ f, Follows (word (R := R) hn T ℓ) (word hn T (ℓ + 1)) f ∧
      ∀ s ∈ T, ∀ a ∈ surv (word (R := R) hn T ℓ), ∀ x, cellAt ℓ a ∈ s → cellAt (ℓ + 1) x ∈ s →
        f a = x := by
  -- the successor of a surviving cell
  have succ : ∀ a ∈ surv (word (R := R) hn T ℓ), ∃ b ∈ cont (word (R := R) hn T (ℓ + 1)),
      (b = a ∨ b = a + 1) ∧ offset T (cellAt (ℓ + 1) b) = offset T (cellAt ℓ a) + 1 ∧
      ∃ c : Fin n → Cell, univ.image c ∈ T ∧ cellAt ℓ a ∈ univ.image c ∧
        cellAt (ℓ + 1) b ∈ univ.image c := by
    intro a ha
    obtain ⟨hal, hlt⟩ := (mem_surv _ _).1 ha
    rw [word_val hn hT] at hlt
    obtain ⟨c, hs, hl, hst, i, hci, hoff⟩ := exists_ribbon hT ((mem_lev R).1 hal)
    have hi : i.val + 1 < n := by omega
    set d := c ⟨i.val + 1, hi⟩ with hd
    have hlev : level d = ℓ + 1 := by
      have h := hl i ⟨i.val + 1, hi⟩
      rw [hci, level_cellAt] at h
      rw [hd]; push_cast at h; omega
    have hda : cellAt (ℓ + 1) d.1 = d := by rw [← hlev, cellAt_level]
    have hdR : d ∈ R := ribbon_mem hT hs _
    have hdl : d.1 ∈ lev R (ℓ + 1) := (mem_lev R).2 (by rw [hda]; exact hdR)
    have hoffd : offset T d = i.val + 1 := offset_eq hT hs hl ⟨i.val + 1, hi⟩
    refine ⟨d.1, (mem_cont _ _).2 ⟨hdl, ?_⟩, ?_, ?_, c, hs, ?_, ?_⟩
    · rw [word_val hn hT, hda, hoffd]; omega
    · have := hst i hi
      rw [hci] at this
      exact this
    · rw [hda, hoffd, hoff]
    · exact hci ▸ mem_image_of_mem _ (mem_univ _)
    · rw [hda]; exact mem_image_of_mem _ (mem_univ _)
  choose! f hfc hfs hfo hfr using succ
  have next : ∀ s ∈ T, ∀ a ∈ surv (word (R := R) hn T ℓ), ∀ x, cellAt ℓ a ∈ s →
      cellAt (ℓ + 1) x ∈ s → f a = x := by
    intro s hs a ha x h1 h2
    obtain ⟨c, hc, h3, h4⟩ := hfr a ha
    have e : univ.image c = s := by
      by_contra hne
      exact disjoint_left.1 (hT.2.1 hc hs hne) h3 h1
    obtain ⟨c', hc', hl, -⟩ := ribbon_structure (hT.1 s hs)
    rw [e, hc'] at h4
    rw [hc'] at h2
    obtain ⟨i, -, hi⟩ := mem_image.1 h4
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    have := hl i j
    rw [hi, hj, level_cellAt, level_cellAt, sub_self] at this
    have : i = j := Fin.ext (by omega)
    subst this
    exact congrArg Prod.fst (hi.symm.trans hj)
  refine ⟨f, ⟨⟨fun a ha => hfc a ha, ?_, ?_⟩, hfs, ?_⟩, next⟩
  · intro a ha a' ha' h
    obtain ⟨c, hs, h1, h2⟩ := hfr a ha
    obtain ⟨c', hs', h1', h2'⟩ := hfr a' ha'
    have e : univ.image c = univ.image c' := by
      by_contra hne
      exact disjoint_left.1 (hT.2.1 hs hs' hne) h2 (h ▸ h2')
    obtain ⟨c'', hc'', hl, -⟩ := ribbon_structure (hT.1 _ hs)
    rw [← e] at h1'
    rw [hc''] at h1 h1'
    obtain ⟨i, -, hi⟩ := mem_image.1 h1
    obtain ⟨j, -, hj⟩ := mem_image.1 h1'
    have := hl i j
    rw [hi, hj, level_cellAt, level_cellAt, sub_self] at this
    have : i = j := Fin.ext (by omega)
    subst this
    exact congrArg Prod.fst (hi.symm.trans hj)
  · intro b hb
    obtain ⟨hbl, hpos⟩ := (mem_cont _ _).1 hb
    rw [word_val hn hT] at hpos
    obtain ⟨c, hs, hl, hst, i, hci, hoff⟩ := exists_ribbon hT ((mem_lev R).1 hbl)
    have hi : i.val - 1 < n := by omega
    set d := c ⟨i.val - 1, hi⟩ with hd
    have hlev : level d = ℓ := by
      have h := hl ⟨i.val - 1, hi⟩ i
      rw [hci, level_cellAt, ← hd] at h
      simp only at h
      omega
    have hda : cellAt ℓ d.1 = d := by rw [← hlev, cellAt_level]
    have hdR : d ∈ R := ribbon_mem hT hs _
    have hdl : d.1 ∈ lev R ℓ := (mem_lev R).2 (by rw [hda]; exact hdR)
    have hoffd : offset T d = i.val - 1 := offset_eq hT hs hl ⟨i.val - 1, hi⟩
    have hds : d.1 ∈ surv (word (R := R) hn T ℓ) :=
      (mem_surv _ _).2 ⟨hdl, by rw [word_val hn hT, hda, hoffd]; omega⟩
    refine ⟨d.1, hds, ?_⟩
    obtain ⟨c', hs', h1, h2⟩ := hfr _ hds
    have e : univ.image c' = univ.image c := by
      by_contra hne
      exact disjoint_left.1 (hT.2.1 hs' hs hne) h1 (hda.symm ▸ mem_image_of_mem _ (mem_univ _))
    rw [e] at h2
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    have hoffj : offset T (c j) = j := offset_eq hT hs hl j
    rw [hj, hfo _ hds, hda, hoffd] at hoffj
    have : j = i := Fin.ext (by omega)
    rw [this, hci] at hj
    exact (congrArg Prod.fst hj).symm
  · intro a ha hb has
    rw [word_val hn hT, word_val hn hT]
    exact hfo a has

/-- Order preserving moves are unique. -/
lemma moves_unique {I J : Finset ℤ} {f g : ℤ → ℤ} (hf : Set.BijOn f I J) (hg : Set.BijOn g I J)
    (sf : ∀ a ∈ I, f a = a ∨ f a = a + 1) (sg : ∀ a ∈ I, g a = a ∨ g a = a + 1) :
    ∀ a ∈ I, f a = g a := by
  have mono : ∀ f : ℤ → ℤ, Set.BijOn f I J → (∀ a ∈ I, f a = a ∨ f a = a + 1) →
      StrictMonoOn f I := by
    intro f hf sf a ha b hb hab
    have h1 := sf a ha
    have h2 := sf b hb
    have : f a ≠ f b := fun h => hab.ne (hf.injOn ha hb h)
    omega
  have emb : ∀ f : ℤ → ℤ, ∀ hf : Set.BijOn f I J, (∀ a ∈ I, f a = a ∨ f a = a + 1) →
      (fun i => f (I.orderEmbOfFin rfl i)) = J.orderEmbOfFin
        (show J.card = I.card from (card_nbij f hf.mapsTo hf.injOn hf.surjOn).symm) := by
    intro f hf sf
    refine orderEmbOfFin_unique _ (fun i => hf.mapsTo (orderEmbOfFin_mem _ _ _)) fun i j hij => ?_
    exact mono f hf sf (orderEmbOfFin_mem _ _ _) (orderEmbOfFin_mem _ _ _)
      ((I.orderEmbOfFin rfl).strictMono hij)
  intro a ha
  have h := (emb f hf sf).trans (emb g hg sg).symm
  obtain ⟨i, rfl⟩ : a ∈ Set.range (I.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact ha
  exact congrFun h i

/-- A tiling is determined by its words. -/
lemma word_injective (hn : 0 < n) {T T' : Finset (Finset Cell)} (hT : IsTiling n R T)
    (hT' : IsTiling n R T') (h : ∀ ℓ, word (R := R) hn T ℓ = word hn T' ℓ) : T = T' := by
  have sub : ∀ T T' : Finset (Finset Cell), IsTiling n R T → IsTiling n R T' →
      (∀ ℓ, word (R := R) hn T ℓ = word hn T' ℓ) → T ⊆ T' := by
    intro T T' hT hT' h s hs
    obtain ⟨c, hc, hl, -⟩ := ribbon_structure (hT.1 s hs)
    have hsT : univ.image c ∈ T := hc ▸ hs
    have h0 : (⟨0, hn⟩ : Fin n).val = 0 := rfl
    have hc0 : c ⟨0, hn⟩ ∈ R := ribbon_mem hT hsT _
    obtain ⟨c', hs', hl', -, i0, hi0, -⟩ := exists_ribbon hT' hc0
    have off : ∀ d ∈ R, offset T d = offset T' d := by
      intro d hd
      have hdl : d.1 ∈ lev R (level d) := (mem_lev R).2 (by rw [cellAt_level]; exact hd)
      have := congrArg (fun w => (w ⟨d.1, hdl⟩).val) (h (level d))
      simpa only [word_val hn hT, word_val hn hT', cellAt_level] using this
    have key : ∀ k (hk : k < n), c ⟨k, hk⟩ ∈ univ.image c' := by
      intro k
      induction k with
      | zero => intro _; exact hi0 ▸ mem_image_of_mem _ (mem_univ _)
      | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        set d := c ⟨k, hkn⟩ with hd
        set e := c ⟨k + 1, hk⟩ with he
        set ℓ := level d with hℓ
        have hle : level e = ℓ + 1 := by
          have := hl ⟨k, hkn⟩ ⟨k + 1, hk⟩
          rw [← hd, ← he, ← hℓ] at this
          push_cast at this; omega
        have hdR : d ∈ R := ribbon_mem hT hsT _
        have heR : e ∈ R := ribbon_mem hT hsT _
        have hdo : offset T d = k := offset_eq hT hsT hl ⟨k, hkn⟩
        have heo : offset T e = k + 1 := offset_eq hT hsT hl ⟨k + 1, hk⟩
        have hda : cellAt ℓ d.1 = d := cellAt_level d
        have hea : cellAt (ℓ + 1) e.1 = e := by rw [← hle, cellAt_level]
        have hdl : d.1 ∈ lev R ℓ := (mem_lev R).2 (by rw [hda]; exact hdR)
        have hds : d.1 ∈ surv (word (R := R) hn T ℓ) :=
          (mem_surv _ _).2 ⟨hdl, by rw [word_val hn hT, hda, hdo]; exact hk⟩
        -- the successor in `T'`
        have hd' := ih hkn
        obtain ⟨j, -, hj⟩ := mem_image.1 hd'
        have hjo : offset T' d = j := by
          have := offset_eq hT' hs' hl' j
          rwa [hj] at this
        rw [← off d hdR, hdo] at hjo
        have hj1 : j.val + 1 < n := by omega
        set e' := c' ⟨j.val + 1, hj1⟩ with he'
        have hle' : level e' = ℓ + 1 := by
          have := hl' j ⟨j.val + 1, hj1⟩
          rw [hj, ← he', ← hℓ] at this
          push_cast at this; omega
        have hea' : cellAt (ℓ + 1) e'.1 = e' := by rw [← hle', cellAt_level]
        have hee : e.1 = e'.1 := by
          -- both successors come from the unique order preserving move
          obtain ⟨f, ⟨hf, fs, -⟩, fn⟩ := exists_follows hn hT ℓ
          obtain ⟨g, ⟨hg, gs, -⟩, gn⟩ := exists_follows hn hT' ℓ
          rw [← h, ← h] at hg
          rw [← h] at gs gn
          have fg := moves_unique hf hg fs gs d.1 hds
          have mc : ∀ i, c i ∈ univ.image c := fun i => mem_image_of_mem _ (mem_univ _)
          have mc' : ∀ i, c' i ∈ univ.image c' := fun i => mem_image_of_mem _ (mem_univ _)
          have h1 : f d.1 = e.1 :=
            fn _ hsT d.1 hds e.1 (by rw [hda]; exact mc _) (by rw [hea]; exact mc _)
          have h2 : g d.1 = e'.1 :=
            gn _ hs' d.1 hds e'.1 (by rw [hda]; exact hd') (by rw [hea']; exact mc' _)
          rw [← h1, ← h2, fg]
        have : e = e' := by rw [← hea, ← hea', hee]
        rw [this]; exact mem_image_of_mem _ (mem_univ _)
    have : univ.image c = univ.image c' := by
      refine eq_of_subset_of_card_le (fun d hd => ?_) ?_
      · obtain ⟨k, -, rfl⟩ := mem_image.1 hd
        exact key k.val k.isLt
      · rw [ribbon_card (hT'.1 _ hs'), ← hc, ribbon_card (hT.1 _ hs)]
    rw [hc, this]; exact hs'
  exact Subset.antisymm (sub T T' hT hT' h) (sub T' T hT' hT fun ℓ => (h ℓ).symm)

end Fixed

end RibbonTilings
