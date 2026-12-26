module

public import Resolutions.Weights.Basic

/-!
# Weights with prescribed margins (`Weights`, lemma 4.1)
-/

@[expose] public section

namespace Resolutions.Wts

open Finset Filter Topology
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W}

noncomputable def marg (w : ι × {e // e ∈ E} → ℝ) : Res E ι → ℝ
  | .inl e => ∑ i, w (i, e)
  | .inr p => ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => p.2 ∈ t.1), w (p.1, t)

theorem sum_inc (w : ι × {e // e ∈ E} → ℝ) (u : Res E ι) :
    ∑ f ∈ univ.filter (fun f => Inc f u), w f = marg w u := by
  rcases u with e | ⟨i, v⟩
  · have q : univ.filter (fun f : ι × {e // e ∈ E} => Inc f (.inl e)) = univ.image fun i => (i, e) := by
      ext ⟨j, t⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      show e = t ↔ _
      exact ⟨fun h => ⟨j, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    rw [q, sum_image fun a _ b _ h => (Prod.mk.inj h).1]
    rfl
  · have q : univ.filter (fun f : ι × {e // e ∈ E} => Inc f (.inr (i, v))) =
        (univ.filter fun t : {e // e ∈ E} => v ∈ t.1).image fun t => (i, t) := by
      ext ⟨j, t⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      show (i = j ∧ v ∈ t.1) ↔ _
      constructor
      · rintro ⟨h, m⟩; exact ⟨t, m, h, rfl⟩
      · rintro ⟨s, m, h, e⟩; exact ⟨h, e ▸ m⟩
    rw [q, sum_image fun a _ b _ h => (Prod.mk.inj h).2]
    rfl

theorem marg_add (w w' : ι × {e // e ∈ E} → ℝ) (u : Res E ι) : marg (w + w') u = marg w u + marg w' u := by
  rcases u with e | p <;> exact sum_add_distrib

theorem marg_sub (w w' : ι × {e // e ∈ E} → ℝ) (u : Res E ι) : marg (w - w') u = marg w u - marg w' u := by
  rcases u with e | p <;> exact sum_sub_distrib _ _

/-- A sum over the blocks of `E` through `v`. -/
theorem sum_through (v : W) (g : Finset W → ℝ) :
    ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => v ∈ t.1), g t.1 = ∑ t ∈ E.filter (fun t => v ∈ t), g t := by
  rw [sum_filter, sum_filter]
  exact sum_coe_sort E fun t => if v ∈ t then g t else 0

theorem card_blocks (v : W) : (univ.filter fun t : {e // e ∈ E} => v ∈ t.1).card = deg E v := by
  have h := sum_through (E := E) v fun _ => (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The defect of a column of resources. -/
noncomputable def Dv (h : Res E ι → ℝ) (v : W) : ℝ :=
  ∑ i : ι, h (.inr (i, v)) - ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => v ∈ t.1), h (.inl t)

theorem Dv_marg (w : ι × {e // e ∈ E} → ℝ) (v : W) : Dv (marg w) v = 0 := by
  have e : ∑ i : ι, ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => v ∈ t.1), w (i, t) =
      ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => v ∈ t.1), ∑ i : ι, w (i, t) := Finset.sum_comm
  exact sub_eq_zero.2 e

/-- `y_i = h_i - (∑_j h_j) / D`. -/
noncomputable def yy (h : Res E ι → ℝ) (i : ι) (v : W) : ℝ :=
  h (.inr (i, v)) - (∑ j : ι, h (.inr (j, v))) / Fintype.card ι

noncomputable def Lop (V : Finset W) (h : Res E ι → ℝ) (f : ι × {e // e ∈ E}) : ℝ :=
  h (.inl f.2) / Fintype.card ι + ∑ w ∈ f.2.1, zz V (Fintype.card ι) (yy h f.1) w

theorem yy_le (h : Res E ι → ℝ) (n0 : 0 < Fintype.card ι) {B : ℝ} (hB : ∀ u, |h u| ≤ B) (i : ι) (v : W) :
    |yy h i v| ≤ 2 * B := by
  have d0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n0
  have a : |(∑ j : ι, h (.inr (j, v))) / Fintype.card ι| ≤ B := by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hB _).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  unfold yy
  exact (abs_sub _ _).trans (by linarith [hB (.inr (i, v))])

theorem Lop_le (S : Setting K V E U) (h : Res E ι → ℝ) (big : 5 ≤ Fintype.card ι) {B : ℝ} (hB : ∀ u, |h u| ≤ B)
    (f : ι × {e // e ∈ E}) : |Lop V h f| ≤ 16 * B / Fintype.card ι := by
  have d5 : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast big
  have d0 : (0 : ℝ) < Fintype.card ι := by linarith
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (.inl f.2))
  obtain ⟨sub, c3, -⟩ := S.sys.triple f.2.1 f.2.2
  have zb : ∀ w ∈ f.2.1, |zz V (Fintype.card ι) (yy h f.1) w| ≤ 5 * B / Fintype.card ι := by
    intro w hw
    refine (zz_le (by linarith) (fun v _ => yy_le h (by omega) hB f.1 v) (sub hw)).trans ?_
    rw [div_le_div_iff₀ (by linarith) d0]
    have := mul_le_mul_of_nonneg_left d5 B0
    nlinarith
  have a : |h (.inl f.2) / Fintype.card ι| ≤ B / Fintype.card ι := by
    rw [abs_div, abs_of_pos d0]
    exact div_le_div_of_nonneg_right (hB _) d0.le
  have b : |∑ w ∈ f.2.1, zz V (Fintype.card ι) (yy h f.1) w| ≤ 3 * (5 * B / Fintype.card ι) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum zb).trans (le_of_eq ?_))
    rw [sum_const, c3]; simp
  unfold Lop
  refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  ring

theorem err_cell (V : Finset W) (h : Res E ι → ℝ) (n0 : 0 < Fintype.card ι) (t : {e // e ∈ E}) :
    marg (Lop V h) (.inl t) = h (.inl t) := by
  have d0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  have y0 : ∀ w : W, ∑ i : ι, yy h i w = 0 := by
    intro w
    unfold yy
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ d0, sub_self]
  show ∑ i : ι, Lop V h (i, t) = _
  simp only [Lop]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ d0, sum_comm]
  have z : ∀ w : W, ∑ i : ι, zz V (Fintype.card ι) (yy h i) w = 0 := by
    intro w
    unfold zz
    rw [← sum_div, sum_sub_distrib, ← sum_div, y0, sum_comm]
    simp only [y0, sum_const_zero, zero_div, sub_zero]
  rw [sum_congr rfl fun w _ => z w, sum_const_zero, add_zero]

/-- The residual after the correction, at a pair. -/
theorem err_pair (S : Setting K V E U) (h : Res E ι → ℝ) (big : 5 ≤ Fintype.card ι) {B δ : ℝ} (hB : ∀ u, |h u| ≤ B)
    (i : ι) {v : W} (hv : v ∈ V) (hD : |Dv h v| ≤ δ) :
    |marg (Lop V h) (.inr (i, v)) - h (.inr (i, v))| ≤ δ / Fintype.card ι + 10 * K * B / Fintype.card ι := by
  have d5 : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast big
  have d0 : (0 : ℝ) < Fintype.card ι := by linarith
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (.inr (i, v)))
  have e : marg (Lop V h) (.inr (i, v)) - h (.inr (i, v)) = -(Dv h v) / Fintype.card ι +
      (∑ t ∈ E.filter (fun t => v ∈ t), ∑ w ∈ t, zz V (Fintype.card ι) (yy h i) w - yy h i v) := by
    show ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => v ∈ t.1), Lop V h (i, t) - _ = _
    unfold Lop
    rw [sum_add_distrib, ← sum_div, sum_through v (fun t => ∑ w ∈ t, zz V (Fintype.card ι) (yy h i) w)]
    unfold Dv yy
    ring
  have inv := inverse_err S (D := Fintype.card ι) rfl (by linarith) (y := yy h i) (B := 2 * B)
    (fun w _ => yy_le h (by omega) hB i w) hv
  have small : 2 * (K : ℝ) * (2 * (2 * B) / ((Fintype.card ι : ℝ) - 1)) ≤ 10 * K * B / Fintype.card ι := by
    have a : 2 * (2 * B) / ((Fintype.card ι : ℝ) - 1) ≤ 5 * B / Fintype.card ι := by
      rw [div_le_div_iff₀ (by linarith) d0]
      have := mul_le_mul_of_nonneg_left d5 B0
      nlinarith
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans (le_of_eq (by ring))
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (inv.trans small))
  rw [abs_div, abs_neg, abs_of_pos d0]
  exact div_le_div_of_nonneg_right hD d0.le

/-- One correction step contracts the residual. -/
theorem contract (S : Setting K V E U) (large : 100 * K + 100 ≤ Fintype.card W) {Se : Finset (Res E ι)} {ϑ ξ : ℝ}
    (ϑ0 : 0 ≤ ϑ) (ϑs : 128 * ϑ ≤ 1)
    (deg_S : ∀ u ∈ Se, (1 - ϑ) * Fintype.card ι ≤
      ((univ.filter fun f : ι × {e // e ∈ E} => Inc f u ∧ ∀ u', Inc f u' → u' ∈ Se).card : ℝ))
    (ρ : Res E ι → ℝ) (defect : ∀ v ∈ V, |Dv ρ v| ≤ ξ * Fintype.card W) (ξ0 : 0 ≤ ξ) {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∀ u, |ρ u| ≤ B) {u : Res E ι} (hu : u ∈ Se) (hv : ∀ i v, u = .inr (i, v) → v ∈ V) :
    |ρ u - marg (fun f => if (∀ u', Inc f u' → u' ∈ Se) then Lop V ρ f else 0) u| ≤ 3 * ξ + B / 4 + 16 * ϑ * B := by
  have nK : 100 * K + 100 ≤ Fintype.card W := large
  have Vne : V.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro q
    have := S.sys.points
    rw [q, compl_empty, card_univ] at this
    omega
  obtain ⟨v0, hv0⟩ := Vne
  have D2 := card_ge S hv0
  have big : 5 ≤ Fintype.card ι := by omega
  have Dk : 40 * K ≤ Fintype.card ι := by omega
  have d5 : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast big
  have d0 : (0 : ℝ) < Fintype.card ι := by linarith
  set F := univ.filter (fun f : ι × {e // e ∈ E} => Inc f u) with hF
  set P : ι × {e // e ∈ E} → Prop := fun f => ∀ u', Inc f u' → u' ∈ Se with hP
  have total : F.card ≤ Fintype.card ι := by
    have h := sum_inc (E := E) (ι := ι) (fun _ => 1) u
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    have t : (F.card : ℝ) ≤ Fintype.card ι := by
      rw [hF, h]
      rcases u with t | ⟨i, v⟩
      · simp [marg]
      · simp only [marg, sum_const, nsmul_eq_mul, mul_one]
        rw [card_blocks]
        exact_mod_cast deg_le S (hv i v rfl)
    exact_mod_cast t
  have few : ((F.filter fun f => ¬P f).card : ℝ) ≤ ϑ * Fintype.card ι := by
    have lo : (1 - ϑ) * Fintype.card ι ≤ ((F.filter P).card : ℝ) := by
      refine (deg_S u hu).trans (le_of_eq ?_)
      rw [hF, filter_filter]
    have s := card_filter_add_card_filter_not (s := F) P
    have s' : ((F.filter P).card : ℝ) + (F.filter fun f => ¬P f).card = F.card := by exact_mod_cast s
    have : (F.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast total
    linarith
  have a : |ρ u - marg (Lop V ρ) u| ≤ 3 * ξ + B / 4 := by
    rcases u with t | ⟨i, v⟩
    · rw [err_cell V ρ (by omega), sub_self, abs_zero]
      positivity
    · have h := err_pair S ρ big hB i (hv i v rfl) (defect v (hv i v rfl))
      rw [abs_sub_comm]
      refine h.trans (add_le_add ?_ ?_)
      · rw [div_le_iff₀ d0]
        have n3 : (Fintype.card W : ℝ) ≤ 3 * Fintype.card ι := by exact_mod_cast (show _ by omega)
        have := mul_le_mul_of_nonneg_left n3 ξ0
        linarith
      · rw [div_le_div_iff₀ d0 (by norm_num)]
        have k40 : (40 : ℝ) * K ≤ Fintype.card ι := by exact_mod_cast Dk
        have := mul_le_mul_of_nonneg_left k40 B0
        linarith
  have b : |marg (Lop V ρ) u - marg (fun f => if P f then Lop V ρ f else 0) u| ≤ 16 * ϑ * B := by
    rw [← marg_sub, ← sum_inc, ← hF]
    have z : ∑ f ∈ F, (Lop V ρ - fun f => if P f then Lop V ρ f else 0) f =
        ∑ f ∈ F.filter (fun f => ¬P f), Lop V ρ f := by
      rw [sum_filter (fun f => ¬P f)]
      refine sum_congr rfl fun f _ => ?_
      simp only [Pi.sub_apply]
      split_ifs <;> ring
    rw [z]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f _ => Lop_le S ρ big hB f).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right few (by positivity)).trans (le_of_eq ?_)
    have := d0.ne'
    field_simp
  have split : ρ u - marg (fun f => if P f then Lop V ρ f else 0) u =
      (ρ u - marg (Lop V ρ) u) + (marg (Lop V ρ) u - marg (fun f => if P f then Lop V ρ f else 0) u) := by ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add a b)

theorem weights : Weights := by
  refine ⟨128, by norm_num, fun K => ⟨100 * K + 100, fun W _ _ _ ι _ _ V E U large S ϑ ξ Se ξ0 ξϑ Cϑ deg_S defect => ?_⟩⟩
  have ϑ0 : 0 ≤ ϑ := ξ0.le.trans ξϑ
  have Vne : V.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro q
    have := S.sys.points
    rw [q, compl_empty, card_univ] at this
    omega
  obtain ⟨v0, hv0⟩ := Vne
  have D2 := card_ge S hv0
  have big : 5 ≤ Fintype.card ι := by omega
  have d0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  -- only points of `V` survive
  have inV : ∀ u ∈ Se, ∀ i v, u = .inr (i, v) → v ∈ V := by
    intro u hu i v e
    have h := deg_S u hu
    have pos : (0 : ℝ) < (1 - ϑ) * Fintype.card ι := mul_pos (by linarith) d0
    have c : 0 < (univ.filter fun f : ι × {e // e ∈ E} => Inc f u ∧ ∀ u', Inc f u' → u' ∈ Se).card := by
      exact_mod_cast lt_of_lt_of_le pos h
    obtain ⟨f, hf⟩ := card_pos.1 c
    have inc := (mem_filter.1 hf).2.1
    rw [e] at inc
    exact (S.sys.triple f.2.1 f.2.2).1 inc.2
  set h : Res E ι → ℝ := fun u => if u ∈ Se then 1 else 0 with hh
  set P : ι × {e // e ∈ E} → Prop := fun f => ∀ u', Inc f u' → u' ∈ Se with hP
  set w0 : ι × {e // e ∈ E} → ℝ := fun f => if P f then 1 / Fintype.card ι else 0 with hw0
  set step : (ι × {e // e ∈ E} → ℝ) → ι × {e // e ∈ E} → ℝ :=
    fun w f => w f + if P f then Lop V (h - marg w) f else 0 with hstep
  set Wk : ℕ → ι × {e // e ∈ E} → ℝ := fun m => step^[m] w0 with hWk
  have Wsucc : ∀ m, Wk (m + 1) = Wk m + fun f => if P f then Lop V (h - marg (Wk m)) f else 0 := by
    intro m; simp only [hWk, Function.iterate_succ_apply']; rfl
  have vanish : ∀ m f, ¬P f → Wk m f = 0 := by
    intro m f hf
    induction m with
    | zero => exact if_neg hf
    | succ m ih => rw [Wsucc, Pi.add_apply, ih, zero_add]; exact if_neg hf
  have zero_off : ∀ (w : ι × {e // e ∈ E} → ℝ), (∀ f, ¬P f → w f = 0) → ∀ u ∉ Se, marg w u = 0 := by
    intro w hw u hu
    rw [← sum_inc]
    exact sum_eq_zero fun f hf => hw f fun c => hu (c u (mem_filter.1 hf).2)
  have Dh : ∀ v ∈ V, |Dv h v| ≤ ξ * Fintype.card W := by
    intro v hv
    have a : ∑ i : ι, h (.inr (i, v)) = ((univ.filter fun i : ι => (.inr (i, v) : Res E ι) ∈ Se).card : ℝ) := by
      simp only [hh, sum_boole]
    have b : ∑ t ∈ univ.filter (fun t : {e // e ∈ E} => v ∈ t.1), h (.inl t) =
        ((univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ (.inl e : Res E ι) ∈ Se).card : ℝ) := by
      simp only [hh, sum_boole, filter_filter]
    unfold Dv
    rw [a, b]
    exact defect v hv
  have Dres : ∀ (w : ι × {e // e ∈ E} → ℝ), ∀ v, Dv (h - marg w) v = Dv h v := by
    intro w v
    have z := Dv_marg w v
    unfold Dv at z ⊢
    simp only [Pi.sub_apply, sum_sub_distrib]
    linarith
  have r0 : ∀ u, |(h - marg w0) u| ≤ ϑ := by
    intro u
    rw [Pi.sub_apply]
    by_cases hu : u ∈ Se
    swap
    · rw [zero_off w0 (fun f hf => if_neg hf) u hu, hh]
      simp only [if_neg hu, sub_zero, abs_zero]
      exact ϑ0
    set F := univ.filter (fun f : ι × {e // e ∈ E} => Inc f u) with hF
    have m : marg w0 u = ((F.filter P).card : ℝ) / Fintype.card ι := by
      rw [← sum_inc, ← hF]
      simp only [hw0]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    have lo : (1 - ϑ) * Fintype.card ι ≤ ((F.filter P).card : ℝ) := by
      refine (deg_S u hu).trans (le_of_eq ?_)
      rw [hF, filter_filter]
    have al : F.card ≤ Fintype.card ι := by
      have h' := sum_inc (E := E) (ι := ι) (fun _ => 1) u
      simp only [sum_const, nsmul_eq_mul, mul_one] at h'
      have t : (F.card : ℝ) ≤ Fintype.card ι := by
        rw [hF, h']
        rcases u with t | ⟨i, v⟩
        · simp [marg]
        · simp only [marg, sum_const, nsmul_eq_mul, mul_one]
          rw [card_blocks]
          exact_mod_cast deg_le S (inV _ hu i v rfl)
      exact_mod_cast t
    have hi : ((F.filter P).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast (card_filter_le _ _).trans al
    have h1 : h u = 1 := if_pos hu
    rw [m, h1, abs_le]
    have a : ((F.filter P).card : ℝ) / Fintype.card ι ≤ 1 := by rw [div_le_one d0]; exact hi
    have b : 1 - ϑ ≤ ((F.filter P).card : ℝ) / Fintype.card ι := by rw [le_div_iff₀ d0]; exact lo
    exact ⟨by linarith, by linarith⟩
  have ex : ∃ m, (3 / 4 : ℝ) ^ m * ϑ ≤ 12 * ξ := by
    have t : Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m * ϑ) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).mul_const ϑ
      simpa using this
    obtain ⟨m, hm⟩ := (t.eventually_lt_const (show (0 : ℝ) < 12 * ξ by positivity)).exists
    exact ⟨m, hm.le⟩
  set k := Nat.find ex with hk
  have inv : ∀ m ≤ k, (∀ u, |(h - marg (Wk m)) u| ≤ max (12 * ξ) ((3 / 4) ^ m * ϑ)) ∧
      ∀ f, P f → |Wk m f - 1 / Fintype.card ι| ≤ 64 * (ϑ - (3 / 4) ^ m * ϑ) / Fintype.card ι := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun u => (r0 u).trans (le_trans (le_of_eq (by ring)) (le_max_right _ _)), fun f hf => ?_⟩
      have e : Wk 0 f = 1 / Fintype.card ι := if_pos hf
      rw [e, sub_self, abs_zero, pow_zero, one_mul, sub_self, mul_zero, zero_div]
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have big' : 12 * ξ < (3 / 4) ^ m * ϑ := not_le.1 (Nat.find_min ex (show m < Nat.find ex by omega))
      set B := (3 / 4 : ℝ) ^ m * ϑ with hB
      have B0 : 0 ≤ B := le_trans (by positivity) big'.le
      have ih1' : ∀ u, |(h - marg (Wk m)) u| ≤ B := fun u => (ih1 u).trans (max_le big'.le le_rfl)
      refine ⟨fun u => ?_, fun f hf => ?_⟩
      · refine le_trans ?_ (le_max_right _ _)
        rw [pow_succ, mul_right_comm, ← hB]
        rw [Wsucc, Pi.sub_apply, marg_add]
        by_cases hu : u ∈ Se
        swap
        · have h0 : h u = 0 := if_neg hu
          rw [zero_off (Wk m) (vanish m) u hu, zero_off _ (fun f hf => if_neg hf) u hu, h0]
          simp only [add_zero, sub_zero, abs_zero]
          linarith
        have c := contract S large ϑ0 Cϑ deg_S (h - marg (Wk m)) (fun v hv => by rw [Dres]; exact Dh v hv) ξ0.le B0
          ih1' hu (inV u hu)
        rw [Pi.sub_apply, sub_sub] at c
        refine c.trans ?_
        have := mul_le_mul_of_nonneg_right Cϑ B0
        linarith
      · have d : |Lop V (h - marg (Wk m)) f| ≤ 16 * B / Fintype.card ι := Lop_le S _ big ih1' f
        have e : Wk (m + 1) f - 1 / Fintype.card ι =
            (Wk m f - 1 / Fintype.card ι) + Lop V (h - marg (Wk m)) f := by
          rw [Wsucc, Pi.add_apply, if_pos hf]; ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add (ih2 f hf) d).trans (le_of_eq ?_))
        rw [pow_succ, hB]; ring
  obtain ⟨fin1, fin2⟩ := inv k le_rfl
  have small : (3 / 4 : ℝ) ^ k * ϑ ≤ 12 * ξ := Nat.find_spec ex
  have close : ∀ f, P f → |(Fintype.card ι : ℝ) * Wk k f - 1| ≤ 64 * ϑ := by
    intro f hf
    have a := fin2 f hf
    have p : 0 ≤ (3 / 4 : ℝ) ^ k * ϑ := mul_nonneg (by positivity) ϑ0
    have e : (Fintype.card ι : ℝ) * Wk k f - 1 = Fintype.card ι * (Wk k f - 1 / Fintype.card ι) := by
      have := d0.ne'
      field_simp
    rw [e, abs_mul, abs_of_pos d0]
    refine (mul_le_mul_of_nonneg_left a d0.le).trans ?_
    rw [mul_div_cancel₀ _ d0.ne']
    linarith
  refine ⟨Wk k, fun f => ?_, fun f hf => vanish k f hf, fun f hf => (close f hf).trans (by linarith),
    fun u hu => ?_⟩
  · by_cases hf : P f
    swap
    · rw [vanish k f hf]
    have a := (abs_le.1 (close f hf)).1
    have b : 0 ≤ (Fintype.card ι : ℝ) * Wk k f := by linarith
    exact nonneg_of_mul_nonneg_right b d0
  · rw [sum_inc]
    have a := (fin1 u).trans (max_le le_rfl small)
    have h1 : h u = 1 := if_pos hu
    rw [Pi.sub_apply, h1, abs_sub_comm] at a
    exact a.trans (by linarith)

end Resolutions.Wts
