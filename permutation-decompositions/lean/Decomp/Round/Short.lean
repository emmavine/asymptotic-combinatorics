module

public import Decomp.Round.Removal
public import Decomp.Round.Integral

@[expose] public section

/-!
# Boundary of a short level (Lemma 7.4 of the article)

`shortLevel : ShortLevel`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ}

/-! ## Transposition -/

lemma En_transpose (M : α → β → ℝ) (f : β ⊕ α → ℝ) : En (fun y x => M x y) f = En M fun z => f z.swap := by
  unfold En
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [Sum.swap_inl, Sum.swap_inr]; ring

/-- The transpose of a sector. -/
lemma sector_transpose {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} (h : IsSector a B D F nn n Y) : IsSector a B D F nn n fun y x => Y x y := by
  refine ⟨⟨⟨fun y x => h.bisto.nonneg x y, h.bisto.col, h.bisto.row⟩, fun f => ?_, ?_, fun C hC S T hS hT f k => ?_⟩, fun y x => h.floor x y⟩
  · obtain ⟨m, hm⟩ := h.gap fun z => f z.swap
    refine ⟨m, ?_⟩
    rw [En_transpose]
    refine le_trans (le_of_eq ?_) hm
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]; rfl
  · refine le_trans (le_of_eq ?_) h.size
    rw [Fintype.card_sum, Fintype.card_sum, add_comm]
  · have h1 := h.dispersion C hC T S hT hS k f
    rw [sum_comm] at h1
    rw [show ∑ y ∈ S, ∑ x ∈ T, Y x y * f y * k x = ∑ y ∈ S, ∑ x ∈ T, Y x y * k x * f y from
      sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring]
    exact h1.trans (le_of_eq (by ring))

/-! ## The integral matrix on the remaining rectangle -/

/-- A matrix `M` on the remaining rectangle, comparable to `h Y`, is rounded and the remaining edges of `E` are imposed. -/
lemma short_finish (hY : Bistochastic₂ Y) {S : Finset α} {T : Finset β} {δ : ℝ} (δ1 : δ ≤ 1 / 4) (hL : LossLE Y (gone S T) δ) {h : ℕ} (h0 : 0 < h)
    {M : α → β → ℝ} {r : α → ℕ} {c : β → ℕ} {E : α → β → Prop} (low : ∀ x y, 3 / 8 * h * rest Y S T x y ≤ M x y) (M3 : ∀ x y, M x y ≤ 1 / 3)
    (hM : ∀ x y, M x y ≠ 0 → Y x y ≠ 0 ∧ x ∉ S ∧ y ∉ T) (hr : ∀ x, ∑ y, M x y = r x) (hc : ∀ y, ∑ x, M x y = c y) (hE : ∀ x y, E x y → Y x y ≠ 0)
    (hEn : ∀ f, En (ones E) f ≤ h / 20 * En Y f) :
    ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0 ∧ x ∉ S ∧ y ∉ T) ∧ (∀ x y, E x y → x ∉ S → y ∉ T → G x y) ∧ (∀ x, ∑ y, ones G x y = r x) ∧
      ∀ y, ∑ x, ones G x y = c y := by
  classical
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  have W0 := rest_nonneg hY.nonneg S T
  have M0 : ∀ x y, 0 ≤ M x y := fun x y => (mul_nonneg (by positivity) (W0 x y)).trans (low x y)
  set E' : α → β → Prop := fun x y => E x y ∧ x ∉ S ∧ y ∉ T with hE'
  have key : ∀ f, En (ones E') f ≤ 1 / 4 * En M f := by
    intro f
    obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ z ∈ univ \ gone S T, (f z - m) = 0 := by
      rcases (univ \ gone S T).eq_empty_or_nonempty with he | he
      · exact ⟨0, by rw [he, sum_empty]⟩
      · refine ⟨(∑ z ∈ univ \ gone S T, f z) / #(univ \ gone S T), ?_⟩
        have : (#(univ \ gone S T) : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 he).ne'
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp; ring
    set k : α ⊕ β → ℝ := fun z => if z ∈ univ \ gone S T then f z - m else 0 with hk
    have k0 : ∑ z, k z = 0 := by rw [← hm]; simp only [hk]; rw [sum_ite_mem, univ_inter]
    have kz : ∀ z ∈ gone S T, k z = 0 := fun z hz => if_neg fun h => (Finset.mem_sdiff.1 h).2 hz
    have kf : ∀ z ∉ gone S T, k z = f z - m := fun z hz => if_pos (Finset.mem_sdiff.2 ⟨mem_univ _, hz⟩)
    have a1 : En (ones E') f = En (ones E') k := (En_rest_congr S T kf fun x y h => by
      by_contra c; exact h (if_neg fun c' => c c'.2)).symm
    have a2 : En (ones E') k ≤ En (ones E) k := En_mono (fun x y => by
      unfold ones
      by_cases c : E' x y
      · rw [if_pos c, if_pos c.1]
      · rw [if_neg c]; split_ifs <;> norm_num) k
    have a3 := En_core hY.nonneg δ1 hL kz k0
    have a4 : En (rest Y S T) k = En (rest Y S T) f := En_rest_congr S T kf fun x y h => rest_ne h
    have a5 := En_mono low f
    rw [En_smul] at a5
    have a6 := En_nonneg W0 f
    rw [a4] at a3
    have a7 := mul_le_mul_of_nonneg_left a3 (show (0 : ℝ) ≤ h / 20 by positivity)
    have a8 := hEn k
    have a9 : 0 ≤ (h : ℝ) * En (rest Y S T) f := by positivity
    rw [a1]
    linarith
  obtain ⟨G, g1, g2, g3, g4⟩ := integralSubgraph α β M r c E' (1 / 4) M0 M3 hr hc (by norm_num) le_rfl key
  refine ⟨G, fun x y hG => ?_, fun x y e1 e2 e3 => g1 x y ⟨e1, e2, e3⟩, g3, g4⟩
  rcases g2 x y hG with c1 | c1
  · exact hM x y c1
  · exact ⟨hE x y c1.1, c1.2⟩

/-- A set of `h t` elements is divided into `h` sets of `t` elements. -/
lemma parts {γ : Type} [DecidableEq γ] (S : Finset γ) {h t : ℕ} (hS : #S = h * t) :
    ∃ P : Fin h → Finset γ, (∀ i, #(P i) = t) ∧ (∀ i, P i ⊆ S) ∧ ∀ x ∈ S, ∃ i, x ∈ P i ∧ ∀ j, x ∈ P j → j = i := by
  let e : S ≃ Fin h × Fin t := (S.equivFinOfCardEq hS).trans finProdFinEquiv.symm
  have inj : ∀ i, Function.Injective fun k => (e.symm (i, k)).1 := fun i k k' h => (Prod.ext_iff.1 (e.symm.injective (Subtype.ext h))).2
  refine ⟨fun i => univ.map ⟨fun k => (e.symm (i, k)).1, inj i⟩, fun i => by rw [card_map, card_univ, Fintype.card_fin], fun i x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_map.1 hx; exact (e.symm (i, k)).2
  · refine ⟨(e ⟨x, hx⟩).1, mem_map.2 ⟨(e ⟨x, hx⟩).2, mem_univ _, by simp⟩, fun j hj => ?_⟩
    obtain ⟨k, -, hk⟩ := mem_map.1 hj
    have : e.symm (j, k) = ⟨x, hx⟩ := Subtype.ext hk
    rw [← this, Equiv.apply_symm_apply]

/-- `t` columns are removed; `S` is a set of `h t` rows. -/
lemma short_columns (hY : Bistochastic₂ Y) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 64) {h t : ℕ} (hL : ∀ R : Finset (α ⊕ β), #R ≤ 2 * t → LossLE Y R δ)
    (h2 : 2 ≤ h) (hu : ∀ x y, h * Y x y ≤ 1 / 6) {E : α → β → Prop} (hE : ∀ x y, E x y → Y x y ≠ 0) (hEn : ∀ f, En (ones E) f ≤ h / 20 * En Y f)
    (T : Finset β) (S : Finset α) (hT : #T = t) (hS : #S = h * t) :
    ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0 ∧ y ∉ T) ∧ (∀ x y, E x y → y ∉ T → G x y) ∧ (∀ y ∉ T, ∑ x, ones G x y = h) ∧
      (∀ x ∉ S, ∑ y, ones G x y = h) ∧ ∀ x ∈ S, ∑ y, ones G x y = h - 1 := by
  obtain ⟨P, P1, P2, P3⟩ := parts S hS
  have Y0 := hY.nonneg
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  choose Z Z1 Z2 Z3 using fun i => removal_core (S := P i) (T := T) hY ((P1 i).trans hT.symm) δ0 (by linarith)
    (hL _ (by rw [card_gone, P1 i, hT]; omega))
  have W0 := fun i => rest_nonneg Y0 (P i) T
  have d8 : ∀ i x y, 8 * δ * rest Y (P i) T x y ≤ 1 / 8 * rest Y (P i) T x y := fun i x y => mul_le_mul_of_nonneg_right (by linarith) (W0 i x y)
  have low : ∀ i x y, 7 / 8 * rest Y (P i) T x y ≤ Z i x y := fun i x y => by linarith [(abs_le.1 (Z1 i x y)).1, d8 i x y]
  have up : ∀ i x y, Z i x y ≤ 2 * rest Y (P i) T x y := fun i x y => by linarith [(abs_le.1 (Z1 i x y)).2, d8 i x y, W0 i x y]
  have z0 : ∀ i x y, rest Y (P i) T x y = 0 → Z i x y = 0 := fun i x y h => by have a1 := low i x y; have a2 := up i x y; rw [h] at a1 a2; linarith
  have rowsum : ∀ x, ∑ i, ∑ y, Z i x y = if x ∈ S then (h : ℝ) - 1 else h := fun x => by
    split_ifs with hx
    · obtain ⟨i, hi, hu⟩ := P3 x hx
      rw [← add_sum_erase _ _ (mem_univ i), sum_eq_zero fun y _ => z0 i x y (if_neg fun h => h.1 hi), zero_add,
        sum_congr rfl fun j hj => Z2 j x fun hj' => (mem_erase.1 hj).1 (hu j hj'), sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    · rw [sum_congr rfl fun i _ => Z2 i x fun h => hx (P2 i h)]; simp
  have hlow : ∀ x y, 3 / 8 * h * rest Y ∅ T x y ≤ ∑ i, Z i x y := by
    intro x y
    by_cases hy : y ∈ T
    · rw [show rest Y ∅ T x y = 0 from if_neg fun h => h.2 hy, mul_zero]
      exact sum_nonneg fun i _ => (mul_nonneg (by norm_num) (W0 i x y)).trans (low i x y)
    have e : rest Y ∅ T x y = Y x y := if_pos ⟨notMem_empty x, hy⟩
    rw [e]
    have a1 : ((h : ℝ) - 1) * (7 / 8 * Y x y) ≤ ∑ i, Z i x y := by
      by_cases hx : x ∈ S
      · obtain ⟨i, hi, hu⟩ := P3 x hx
        rw [← add_sum_erase _ _ (mem_univ i), z0 i x y (if_neg fun h => h.1 hi), zero_add]
        refine le_trans (le_of_eq ?_) (sum_le_sum fun j hj => low j x y)
        rw [sum_congr rfl fun j hj => by rw [show rest Y (P j) T x y = Y x y from if_pos ⟨fun hj' => (mem_erase.1 hj).1 (hu j hj'), hy⟩],
          sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      · refine le_trans ?_ (sum_le_sum fun j _ => low j x y)
        rw [sum_congr rfl fun j _ => by rw [show rest Y (P j) T x y = Y x y from if_pos ⟨fun hj' => hx (P2 j hj'), hy⟩], sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (Y0 x y))
    refine le_trans ?_ a1
    nlinarith [mul_nonneg (sub_nonneg.2 hh) (Y0 x y), Y0 x y]
  obtain ⟨G, g1, g2, g3, g4⟩ := short_finish (S := ∅) (T := T) hY (by linarith) (hL _ (by rw [card_gone, card_empty, hT]; omega)) (by omega : 0 < h)
    (M := fun x y => ∑ i, Z i x y) (r := fun x => if x ∈ S then h - 1 else h) (c := fun y => if y ∈ T then 0 else h) (E := E) hlow (fun x y => by
      calc ∑ i, Z i x y ≤ ∑ _i : Fin h, 2 * Y x y := sum_le_sum fun i _ => (up i x y).trans (mul_le_mul_of_nonneg_left (rest_le Y0 _ _ _ _) zero_le_two)
        _ = 2 * (h * Y x y) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by linarith [hu x y]) (fun x y hM => by
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hM
      have hW : rest Y (P i) T x y ≠ 0 := fun c => hi (z0 i x y c)
      refine ⟨fun c => hW ?_, notMem_empty x, (rest_ne hW).2⟩
      unfold rest; rw [c]; exact ite_self _) (fun x => by
      rw [sum_comm, rowsum]
      split_ifs
      · rw [Nat.cast_sub (by omega), Nat.cast_one]
      · rfl) (fun y => by
      rw [sum_comm]
      split_ifs with hy
      · rw [Nat.cast_zero]; exact sum_eq_zero fun i _ => sum_eq_zero fun x _ => z0 i x y (if_neg fun h => h.2 hy)
      · rw [sum_congr rfl fun i _ => Z3 i y hy]; simp) hE hEn
  refine ⟨G, fun x y hG => ⟨(g1 x y hG).1, (g1 x y hG).2.2⟩, fun x y e1 e2 => g2 x y e1 (notMem_empty x) e2, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [g4, if_neg hy]
  · rw [g3, if_neg hx]
  · rw [g3, if_pos hx, Nat.cast_sub (by omega), Nat.cast_one]

/-- `t` rows and `t` columns are removed. -/
lemma short_both (hY : Bistochastic₂ Y) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 64) {h t : ℕ} (hL : ∀ R : Finset (α ⊕ β), #R ≤ 2 * t → LossLE Y R δ)
    (h2 : 2 ≤ h) (hu : ∀ x y, h * Y x y ≤ 1 / 6) {E : α → β → Prop} (hE : ∀ x y, E x y → Y x y ≠ 0) (hEn : ∀ f, En (ones E) f ≤ h / 20 * En Y f)
    (S : Finset α) (T : Finset β) (hS : #S = t) (hT : #T = t) :
    ∃ G : α → β → Prop, (∀ x y, G x y → Y x y ≠ 0 ∧ x ∉ S ∧ y ∉ T) ∧ (∀ x y, E x y → x ∉ S → y ∉ T → G x y) ∧ (∀ x ∉ S, ∑ y, ones G x y = h) ∧
      ∀ y ∉ T, ∑ x, ones G x y = h := by
  have Y0 := hY.nonneg
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hL' := hL (gone S T) (by rw [card_gone, hS, hT]; omega)
  obtain ⟨Z, Z1, Z2, Z3⟩ := removal_core (S := S) (T := T) hY (hS.trans hT.symm) δ0 (by linarith) hL'
  have W0 := rest_nonneg Y0 S T
  have d8 : ∀ x y, 8 * δ * rest Y S T x y ≤ 1 / 8 * rest Y S T x y := fun x y => mul_le_mul_of_nonneg_right (by linarith) (W0 x y)
  have low : ∀ x y, 7 / 8 * rest Y S T x y ≤ Z x y := fun x y => by linarith [(abs_le.1 (Z1 x y)).1, d8 x y]
  have up : ∀ x y, Z x y ≤ 2 * rest Y S T x y := fun x y => by linarith [(abs_le.1 (Z1 x y)).2, d8 x y, W0 x y]
  have z0 : ∀ x y, rest Y S T x y = 0 → Z x y = 0 := fun x y h => by have a1 := low x y; have a2 := up x y; rw [h] at a1 a2; linarith
  obtain ⟨G, g1, g2, g3, g4⟩ := short_finish (S := S) (T := T) hY (by linarith) hL' (by omega : 0 < h) (M := fun x y => h * Z x y)
    (r := fun x => if x ∈ S then 0 else h) (c := fun y => if y ∈ T then 0 else h) (E := E) (fun x y => by
      have := mul_le_mul_of_nonneg_left (low x y) (show (0 : ℝ) ≤ h by linarith)
      have := mul_nonneg (show (0 : ℝ) ≤ h by linarith) (W0 x y)
      linarith) (fun x y => by
      have a1 := mul_le_mul_of_nonneg_left ((up x y).trans (mul_le_mul_of_nonneg_left (rest_le Y0 S T x y) zero_le_two)) (show (0 : ℝ) ≤ h by linarith)
      linarith [hu x y]) (fun x y hM => by
      have hW : rest Y S T x y ≠ 0 := fun c => hM (by rw [z0 x y c, mul_zero])
      refine ⟨fun c => hW ?_, rest_ne hW⟩
      unfold rest; rw [c]; exact ite_self _) (fun x => by
      rw [← mul_sum]
      split_ifs with hx
      · rw [sum_eq_zero fun y _ => z0 x y (if_neg fun h => h.1 hx)]; simp
      · rw [Z2 x hx, mul_one]) (fun y => by
      rw [← mul_sum]
      split_ifs with hy
      · rw [sum_eq_zero fun x _ => z0 x y (if_neg fun h => h.2 hy)]; simp
      · rw [Z3 y hy, mul_one]) hE hEn
  exact ⟨G, g1, g2, fun x hx => by rw [g3, if_neg hx], fun y hy => by rw [g4, if_neg hy]⟩

/-- **Boundary of a short level.** -/
theorem shortLevel : ShortLevel := by
  intro a B D F ha hB hD hF nn
  have c0 : 0 < constR a B := by unfold constR; positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 2 (max (nn 0) (nn ⌈(F + 1) * (radR a B + 1 : ℕ)⌉₊)))).and
    (ev_ge (128 * constR a B) (show 0 < a - a / 4 by linarith)))
  refine ⟨n₀, fun n hn α β _ _ _ _ Y h t E hY h2 ht hu hE hEn => ?_⟩
  obtain ⟨h1, h3⟩ := hn₀ n hn
  have n2 : 2 ≤ n := (le_max_left _ _).trans h1
  have nn0 := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have nn1 := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have n1 : 1 ≤ n := by omega
  have r0 : (0 : ℝ) < n := by exact_mod_cast n1
  have pp := fun x : ℝ => rpow_pos n1 x
  set δ := 2 * constR a B * (n : ℝ) ^ (a / 4 - a) with hδ
  have δ0 : 0 ≤ δ := by have := pp (a / 4 - a); positivity
  have δ1 : δ ≤ 1 / 64 := by
    have : constR a B * (n : ℝ) ^ (a / 4 - a) ≤ 1 / 128 := by
      rw [show a / 4 - a = -(a - a / 4) by ring, Real.rpow_neg r0.le, ← div_eq_mul_inv, div_le_iff₀ (pp _)]; linarith
    linarith
  have hY' := sector_transpose hY
  have hL : ∀ R : Finset (α ⊕ β), #R ≤ 2 * t → LossLE Y R δ := fun R hR => loss_small hY n2 ha hF nn0 nn1 (by
    have : (#R : ℝ) ≤ 2 * t := by exact_mod_cast hR
    linarith)
  have hL' : ∀ R : Finset (β ⊕ α), #R ≤ 2 * t → LossLE (fun y x => Y x y) R δ := fun R hR => loss_small hY' n2 ha hF nn0 nn1 (by
    have : (#R : ℝ) ≤ 2 * t := by exact_mod_cast hR
    linarith)
  refine ⟨fun T S hT hS => short_columns hY.bisto δ0 δ1 hL h2 hu hE hEn T S hT hS, fun T S hT hS => ?_, fun S T hS hT =>
    short_both hY.bisto δ0 δ1 hL h2 hu hE hEn S T hS hT⟩
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := short_columns hY'.bisto δ0 δ1 hL' h2 (fun y x => hu x y) (E := fun y x => E x y) (fun y x => hE x y) (fun f => by
    rw [En_transpose Y f]
    exact (le_of_eq (En_transpose (ones E) f)).trans (hEn _)) T S hT hS
  exact ⟨fun x y => G y x, fun x y => g1 y x, fun x y => g2 y x, g3, g4, g5⟩

end

end Decomp.Thin
