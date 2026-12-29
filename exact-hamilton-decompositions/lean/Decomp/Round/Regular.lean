module

public import Decomp.Thin.Assembly
public import Decomp.Round.Integral

@[expose] public section

/-!
# Regular sectors (Corollary 7.3 of the article)

`regularSector : RegularSector`: an `h`-regular set of entries in the support of a sector, which is again a sector after division by `h`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Schur's bound. -/
lemma localNorm_schur {V : α → β → ℝ} {δ : ℝ} (V0 : ∀ x y, 0 ≤ V x y) (hr : ∀ x, ∑ y, V x y ≤ δ) (hc : ∀ y, ∑ x, V x y ≤ δ) :
    LocalNormLE V univ univ δ := by
  intro f k
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset (α × β)) (r := fun e => V e.1 e.2 * f e.1 * k e.2) (f := fun e => V e.1 e.2 * f e.1 ^ 2)
    (g := fun e => V e.1 e.2 * k e.2 ^ 2) (fun e _ => mul_nonneg (V0 _ _) (sq_nonneg _)) (fun e _ => mul_nonneg (V0 _ _) (sq_nonneg _)) fun e _ => by ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type_right] at h
  refine h.trans ?_
  have a1 : ∑ x, ∑ y, V x y * f x ^ 2 ≤ δ * ∑ x, f x ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun x _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  have a2 : ∑ y, ∑ x, V x y * k y ^ 2 ≤ δ * ∑ y, k y ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun x _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
  refine (mul_le_mul a1 a2 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (V0 _ _) (sq_nonneg _))
    ((sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (V0 _ _) (sq_nonneg _)).trans a1)).trans (le_of_eq (by ring))

/-- Half of the energy gives the gap with one more in the exponent. -/
lemma gap_half {Y Z : α → β → ℝ} {B : ℝ} {n : ℕ} (hn : 2 ≤ n) (h : ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, (n : ℝ) ^ (-B) * ∑ x, (f x - m) ^ 2 ≤ En Y f)
    (hE : ∀ f, En Y f ≤ 2 * En Z f) (f : α ⊕ β → ℝ) : ∃ m : ℝ, (n : ℝ) ^ (-(B + 1)) * ∑ x, (f x - m) ^ 2 ≤ En Z f := by
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have r0 : (0 : ℝ) < n := by linarith
  obtain ⟨m, hm⟩ := h f
  refine ⟨m, ?_⟩
  have h1 : 2 * (n : ℝ) ^ (-(B + 1)) ≤ (n : ℝ) ^ (-B) := by
    rw [show -B = -(B + 1) + 1 by ring, Real.rpow_add r0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left r2 (Real.rpow_nonneg r0.le _)
  have h2 := mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x (_ : x ∈ (univ : Finset (α ⊕ β))) => sq_nonneg (f x - m))
  linarith [hE f]

lemma En_ones (A : α → β → Prop) {g : ℝ} (g0 : g ≠ 0) (f : α ⊕ β → ℝ) : En (ones A) f = g * En (scaled A g) f := by
  rw [← En_smul]
  congr 1
  funext x y
  unfold scaled; field_simp

/-- **The graph** : a regular set of entries which contains `A`. Explicit constants. -/
lemma regular_graph {Y : α → β → ℝ} (hY : Bistochastic₂ Y) {A : α → β → Prop} (hA : ∀ x y, A x y → Y x y ≠ 0) {h : ℕ} {ε g t u : ℝ} (h0 : 0 < h)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) (hg : g = (1 - ε) * h) (hu : ∀ x y, h * Y x y ≤ u) (u1 : u ≤ 1 / 16) (t0 : 0 ≤ t) (ht : t ≤ ε / 8)
    (cuts : ∀ U : Finset (α ⊕ β), |∑ x, ind U x * dv (fun x y => scaled A g x y - Y x y) x| ≤ t * En Y (ind U))
    (hE : ∀ f, En (scaled A g) f ≤ 2 * En Y f) :
    ∃ G : α → β → Prop, (∀ x y, A x y → G x y) ∧ (∀ x y, G x y → Y x y ≠ 0) ∧ (∀ x, ∑ y, ones G x y = h) ∧ ∀ y, ∑ x, ones G x y = h := by
  classical
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  have g0 : 0 < g := by rw [hg]; exact mul_pos (by linarith) hh
  have gh : g ≤ h := by rw [hg]; nlinarith
  have Y0 := hY.nonneg
  set S : α → β → ℝ := fun x y => ones A x y * Y x y with hS
  set W : α → β → ℝ := fun x y => ε * h * (Y x y - S x y) with hW
  have S0 : ∀ x y, 0 ≤ S x y := fun x y => mul_nonneg (ones_nonneg _ _ _) (Y0 _ _)
  have SY : ∀ x y, S x y ≤ Y x y := fun x y => mul_le_of_le_one_left (Y0 _ _) (ones_le _ _ _)
  have W0 : ∀ x y, 0 ≤ W x y := fun x y => mul_nonneg (by positivity) (sub_nonneg.2 (SY x y))
  -- the energy of `Y` on `A`
  have ES : ∀ f, h * En S f ≤ h * (1 / 8 * En Y f) := fun f => by
    have a1 : En (fun x y => (h : ℝ) * S x y) f ≤ En (fun x y => 1 / 16 * ones A x y) f := En_mono (fun x y => by
      have := mul_le_mul_of_nonneg_left ((hu x y).trans u1) (ones_nonneg A x y)
      calc (h : ℝ) * S x y = ones A x y * (h * Y x y) := by simp only [hS]; ring
        _ ≤ _ := this.trans_eq (by ring)) f
    rw [En_smul, En_smul, En_ones A g0.ne'] at a1
    have a2 := mul_le_mul gh (hE f) (En_nonneg (fun x y => div_nonneg (ones_nonneg _ _ _) g0.le) f) hh.le
    linarith
  have ES' : ∀ f, En S f ≤ 1 / 8 * En Y f := fun f => le_of_mul_le_mul_left (ES f) hh
  have EW : ∀ f, En W f = ε * h * (En Y f - En S f) := fun f => by simp only [hW]; rw [En_smul, En_sub]
  set b : α ⊕ β → ℝ := fun z => -(g * dv (fun x y => scaled A g x y - Y x y) z) + ε * h * dv S z with hb
  obtain ⟨Fl, hF1, hF2⟩ := flow_of_cuts (M := W) W0 (b := b) (by
      simp only [hb, sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_dv_zero]; ring) (t := 1 / 2) (by norm_num) fun U => by
      have e : ∑ x, ind U x * b x = -(g * ∑ x, ind U x * dv (fun x y => scaled A g x y - Y x y) x) + ε * h * ∑ x, ind U x * dv S x := by
        rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by simp only [hb]; ring
      have a1 := mul_le_mul_of_nonneg_left (cuts U) g0.le
      have a2 := cut_of_flow (F := S) (M := S) (t := 1) (fun x y => by rw [one_mul, abs_of_nonneg (S0 x y)]) U
      have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ ε * h by positivity)
      have E0 := En_nonneg Y0 (ind U)
      have a4 : g * (t * En Y (ind U)) ≤ h * (ε / 8 * En Y (ind U)) := by gcongr
      have a5 := mul_le_mul_of_nonneg_left (ES' (ind U)) (show 0 ≤ ε * h by positivity)
      rw [e, EW]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos g0, abs_of_pos (show 0 < ε * h by positivity)]
      have a6 : 0 ≤ ε * h * En Y (ind U) := by positivity
      linarith
  set N : α → β → ℝ := fun x y => ones A x y + W x y + Fl x y with hN
  have dN : ∀ z, dv N z = h * dv Y z := fun z => by
    have h1 := dv_add (fun x y => ones A x y + W x y) Fl z
    have h2 := dv_add (ones A) W z
    have h3 := hF2 z
    have smul : ∀ (c : ℝ) (M : α → β → ℝ), dv (fun x y => c * M x y) z = c * dv M z := fun c M => by
      rcases z with x | y <;> simp only [dv, Sum.elim_inl, Sum.elim_inr, ← mul_sum]; ring
    have h4 : dv W z = ε * h * (dv Y z - dv S z) := by simp only [hW]; rw [smul, dv_sub]
    have h5 : dv (ones A) z = g * dv (scaled A g) z := by
      rw [← smul]; congr 1; funext x y; unfold scaled; field_simp
    have h6 := dv_sub (scaled A g) Y z
    change dv (fun x y => ones A x y + W x y + Fl x y) z = _
    rw [h1, h2, h3, h4, h5]
    simp only [hb]
    rw [h6, hg]; ring
  have onA : ∀ x y, A x y → N x y = 1 := fun x y c => by
    have h1 := hF1 x y
    simp only [hN, hW, hS, ones, if_pos c, one_mul, sub_self, mul_zero] at h1 ⊢
    rw [abs_nonpos_iff.1 h1]; ring
  have offA : ∀ x y, ¬ A x y → |N x y - ε * (h * Y x y)| ≤ 1 / 2 * (ε * (h * Y x y)) := fun x y c => by
    have h1 := hF1 x y
    simp only [hN, hW, hS, ones, if_neg c, zero_mul, sub_zero, zero_add] at h1 ⊢
    rw [show ε * h * Y x y + Fl x y - ε * (h * Y x y) = Fl x y by ring]
    refine h1.trans (le_of_eq (by ring))
  have pos : ∀ x y, 0 ≤ ε * (h * Y x y) := fun x y => mul_nonneg ε0.le (mul_nonneg hh.le (Y0 x y))
  have small : ∀ x y, ε * (h * Y x y) ≤ 1 / 2 := fun x y => by
    have := mul_le_mul ε1 ((hu x y).trans u1) (mul_nonneg hh.le (Y0 x y)) (by norm_num)
    linarith
  obtain ⟨G, g1, g2, g3, g4⟩ := integral_matrix N (fun _ => h) (fun _ => h) (fun x y => by
      by_cases c : A x y
      · rw [onA x y c]; exact zero_le_one
      · linarith [(abs_le.1 (offA x y c)).1, pos x y]) (fun x y => by
      by_cases c : A x y
      · rw [onA x y c]
      · linarith [(abs_le.1 (offA x y c)).2, small x y]) (fun x => by
      have := dN (.inl x)
      simp only [dv, Sum.elim_inl, hY.row, mul_one] at this
      exact this) fun y => by
      have := dN (.inr y)
      simp only [dv, Sum.elim_inr, hY.col] at this
      linarith
  refine ⟨G, fun x y c => g2 x y (onA x y c), fun x y c => ?_, g3, g4⟩
  by_cases c' : A x y
  · exact hA x y c'
  · intro z
    have h1 := offA x y c'
    rw [z, mul_zero, mul_zero, mul_zero, sub_zero] at h1
    exact g1 x y c (abs_nonpos_iff.1 h1)

set_option maxHeartbeats 1000000 in
/-- **Regular sector.** -/
theorem regularSector : RegularSector := by
  intro a B D F γ ζ ha hB hD hF hγ hζ nn
  obtain ⟨K, K0, hK⟩ := sparsification a B D F ha hB hD hF
  obtain ⟨n₀, hn₀⟩ := hK (γ / 2) 0 (by linarith) le_rfl nn
  set ν := min (γ / 16) (ζ / 4) with hν
  have ν0 : 0 < ν := lt_min (by linarith) (by linarith)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and ((ev_ge 4 ν0).and ((ev_ge 16 hζ).and ((ev_pow 2 (show γ / 2 < γ by linarith)).and
    ((ev_pow (8 * K) (show -(γ / 8) < -ν by linarith [min_le_left (γ / 16) (ζ / 4)])).and ((ev_ge 160 (show 0 < γ / 16 by linarith)).and
    ((ev_pow 4 (show -a < -(a / 2) by linarith)).and ((ev_pow 64 (show -(γ / 16) < -(γ / 32) by linarith)).and
      (ev_pow 4 (show -ν < -(ν / 2) by linarith))))))))))
  refine ⟨max n₀ n₁, fun n hn α β _ _ _ _ _ Y h hY hh hhY => ?_⟩
  obtain ⟨n2, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hn₁ n ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have r0 : (0 : ℝ) < n := by linarith
  have pp := fun x : ℝ => rpow_pos n1 x
  have inv : ∀ {x C : ℝ}, 0 < C → C ≤ (n : ℝ) ^ x → (n : ℝ) ^ (-x) ≤ 1 / C := fun {x C} hC h => by
    rw [Real.rpow_neg r0.le, one_div]; exact inv_anti₀ hC h
  set ε := (n : ℝ) ^ (-ν) with hε
  have ε0 : 0 < ε := pp _
  have ε1 : ε ≤ 1 / 4 := inv (by norm_num) c1
  have hh0 : (0 : ℝ) < h := (pp γ).trans_le hh
  have h0 : 0 < h := by exact_mod_cast hh0
  set g := (1 - ε) * h with hg
  have gh : g ≤ h := by rw [hg]; nlinarith
  have g34 : 3 / 4 * h ≤ g := by rw [hg]; nlinarith
  have g0 : 0 < g := by linarith
  have ghalf : (n : ℝ) ^ (γ / 2) ≤ g := by linarith
  have u1 : (n : ℝ) ^ (-ζ) ≤ 1 / 16 := inv (by norm_num) c2
  -- `h ≤ n ^ F`
  have hF' : (h : ℝ) ≤ (n : ℝ) ^ F := by
    obtain ⟨x⟩ := ‹Nonempty α›
    obtain ⟨y, hy⟩ : ∃ y, Y x y ≠ 0 := by
      by_contra c
      push Not at c
      have := hY.bisto.row x
      rw [sum_eq_zero fun y _ => c y] at this
      exact zero_ne_one this
    have a1 := mul_le_mul_of_nonneg_left (hY.floor x y hy) hh0.le
    have a2 := a1.trans ((hhY x y).trans (u1.trans (by norm_num : (1 : ℝ) / 16 ≤ 1)))
    rwa [Real.rpow_neg r0.le, ← div_eq_mul_inv, div_le_one (pp F)] at a2
  -- the sparse sector
  obtain ⟨A, -, hAS⟩ := hn₀ n ((le_max_left _ _).trans hn) Unit (fun _ => α) (fun _ => β) (fun _ => Y) (fun _ => g) (α × β) (fun _ x y => (x, y))
    (by simp) (fun _ => hY) (fun _ => ghalf) (fun _ => gh.trans hF') (fun _ q => by
      rw [Real.rpow_zero]
      have : (univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ (e.1, e.2) = q) ⊆ {q} := fun e he => mem_singleton.2 (mem_filter.1 he).2.2
      exact_mod_cast (card_le_card this).trans_eq (card_singleton q)) (fun q => by
      have e : ∑ _k : Unit, ∑ x, ∑ y, (if (x, y) = q then g * Y x y else 0) = g * Y q.1 q.2 := by
        rw [Fintype.sum_unique, ← Fintype.sum_prod_type' (f := fun x y => if (x, y) = q then g * Y x y else 0)]
        exact (sum_eq_single q (fun e _ he => if_neg he) (by simp)).trans (if_pos rfl)
      rw [e]
      have := mul_le_mul_of_nonneg_right gh (hY.bisto.nonneg q.1 q.2)
      linarith [hhY q.1 q.2])
  have P := hAS ()
  set A := A ()
  have τle : g ^ (-(1 / 4) : ℝ) ≤ (n : ℝ) ^ (-(γ / 8)) := by
    refine (Real.rpow_le_rpow_of_nonpos (pp _) ghalf (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul r0.le]; congr 1; ring
  have σle : g ^ (-(1 / 8) : ℝ) ≤ (n : ℝ) ^ (-(γ / 16)) := by
    refine (Real.rpow_le_rpow_of_nonpos (pp _) ghalf (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul r0.le]; congr 1; ring
  have τ0 : 0 < g ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos g0 _
  have Kτ : K * g ^ (-(1 / 4) : ℝ) ≤ ε / 8 := by
    have := mul_le_mul_of_nonneg_left τle K0.le
    linarith
  have σ4 : 40 * g ^ (-(1 / 8) : ℝ) ≤ 1 / 4 := by
    have := inv (by norm_num) c5
    linarith
  have E0 := En_nonneg hY.bisto.nonneg
  have R0 : ∀ x y, 0 ≤ scaled A g x y := fun x y => div_nonneg (ones_nonneg _ _ _) g0.le
  have Eup : ∀ f, En (scaled A g) f ≤ 2 * En Y f := fun f => by
    have h1 := (abs_le.1 (P.energy f)).2
    have h2 := mul_le_mul_of_nonneg_right σ4 (E0 f)
    linarith [E0 f]
  have Elow : ∀ f, 3 / 4 * En Y f ≤ En (scaled A g) f := fun f => by
    have h1 := (abs_le.1 (P.energy f)).1
    have h2 := mul_le_mul_of_nonneg_right σ4 (E0 f)
    linarith
  obtain ⟨G, hAG, hGY, hr, hc⟩ := regular_graph hY.bisto P.sub h0 ε0 (by linarith) hg hhY u1 (t := K * g ^ (-(1 / 4) : ℝ)) (by positivity) Kτ P.cuts Eup
  have G0 : ∀ x y, 0 ≤ scaled G h x y := fun x y => div_nonneg (ones_nonneg _ _ _) hh0.le
  have le1 : ∀ x y, ones A x y ≤ ones G x y := fun x y => by
    unfold ones
    by_cases c : A x y
    · rw [if_pos c, if_pos (hAG x y c)]
    · rw [if_neg c]; split_ifs <;> norm_num
  have EG : ∀ f, En Y f ≤ 2 * En (scaled G h) f := fun f => by
    have a1 : En (fun x y => 3 / 4 * scaled A g x y) f ≤ En (scaled G h) f := En_mono (fun x y => by
      unfold scaled
      rw [← mul_div_assoc, div_le_div_iff₀ g0 hh0]
      calc 3 / 4 * ones A x y * h = ones A x y * (3 / 4 * h) := by ring
        _ ≤ ones G x y * g := mul_le_mul (le1 x y) g34 (by positivity) (ones_nonneg _ _ _)) f
    rw [En_smul] at a1
    linarith [Elow f, E0 f]
  refine ⟨G, hGY, hr, hc, ⟨⟨⟨G0, fun x => ?_, fun y => ?_⟩, gap_half n2 hY.gap EG, hY.size, fun C hC S T hS hT => ?_⟩, fun x y hxy => ?_⟩, EG⟩
  · unfold scaled; rw [← sum_div, hr, div_self hh0.ne']
  · unfold scaled; rw [← sum_div, hc, div_self hh0.ne']
  · -- the dispersion
    have τε : g ^ (-(1 / 4) : ℝ) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
      exact (Real.one_le_rpow (by linarith) (by linarith : (0 : ℝ) ≤ γ / 2)).trans ghalf
    have hτ2 : g ^ (-(1 / 4) : ℝ) ≤ (n : ℝ) ^ (-ν) := by
      refine τle.trans (rpow_mono n1 ?_)
      linarith [min_le_left (γ / 16) (ζ / 4)]
    have degA : ∀ s : ℝ, |s / g - 1| ≤ g ^ (-(1 / 4) : ℝ) → (h - s) / h ≤ 2 * ε := fun s hs => by
      have h1 := (abs_le.1 hs).1
      have h2 : (1 - g ^ (-(1 / 4) : ℝ)) * g ≤ s := by rw [← le_div_iff₀ g0]; linarith
      rw [div_le_iff₀ hh0]
      have h3 : g ^ (-(1 / 4) : ℝ) * g ≤ ε * h := mul_le_mul hτ2 gh g0.le ε0.le
      rw [hg] at h2 h3
      linarith
    have n1' : LocalNormLE (fun x y => (ones G x y - ones A x y) / h) S T (2 * ε) := by
      refine localNorm_sub (localNorm_schur (fun x y => div_nonneg (sub_nonneg.2 (le1 x y)) hh0.le) (fun x => ?_) fun y => ?_) S T
      · rw [← sum_div, sum_sub_distrib, hr]
        refine degA _ ?_
        have := P.row x; unfold scaled at this; rwa [← sum_div] at this
      · rw [← sum_div, sum_sub_distrib, hc]
        refine degA _ ?_
        have := P.col y; unfold scaled at this; rwa [← sum_div] at this
    have σ0 : 0 ≤ 16 * g ^ (-(1 / 8) : ℝ) := by have := Real.rpow_pos_of_pos g0 (-(1 / 8)); linarith
    have n2' : LocalNormLE (scaled A g) S T (1 * ((n : ℝ) ^ (-a) + 16 * g ^ (-(1 / 8) : ℝ))) :=
      localNorm_dom (hY.dispersion C hC S T hS hT) (localNorm_sub P.norm S T) (pp _).le σ0 zero_le_one R0 fun x y => le_of_eq (by ring)
    have n3' := localNorm_dom (V := scaled G h) (c := 1) n2' n1' (by have := pp (-a); linarith) (by linarith) zero_le_one G0 fun x y => by
      have : ones A x y / h ≤ scaled A g x y := div_le_div_of_nonneg_left (ones_nonneg _ _ _) g0 gh
      rw [one_mul, sub_div]; unfold scaled at this ⊢; linarith
    intro f k
    refine (n3' f k).trans ?_
    have m1 : (n : ℝ) ^ (-(a / 2)) ≤ (n : ℝ) ^ (-min (a / 2) (min (γ / 32) (ζ / 8))) := rpow_mono n1 (neg_le_neg (min_le_left _ _))
    have m2 : (n : ℝ) ^ (-(γ / 32)) ≤ (n : ℝ) ^ (-min (a / 2) (min (γ / 32) (ζ / 8))) :=
      rpow_mono n1 (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
    have m3 : (n : ℝ) ^ (-(ν / 2)) ≤ (n : ℝ) ^ (-min (a / 2) (min (γ / 32) (ζ / 8))) := by
      refine rpow_mono n1 (neg_le_neg ((min_le_right _ _).trans (le_of_eq ?_)))
      rw [hν, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
    have tot : 1 * (1 * ((n : ℝ) ^ (-a) + 16 * g ^ (-(1 / 8) : ℝ)) + 2 * ε) ≤ (n : ℝ) ^ (-min (a / 2) (min (γ / 32) (ζ / 8))) := by linarith
    have := pow_le_pow_left₀ (by have := pp (-a); linarith) tot 2
    gcongr
  · have hG : G x y := by
      by_contra c; exact hxy (by simp [scaled, ones, c])
    have e : scaled G h x y = (h : ℝ)⁻¹ := by simp [scaled, ones, hG]
    rw [e, Real.rpow_neg r0.le]
    exact inv_anti₀ hh0 hF'

end

end Decomp.Thin
