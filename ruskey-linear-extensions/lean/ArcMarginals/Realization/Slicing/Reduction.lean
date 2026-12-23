module

public import ArcMarginals.Realization.Slicing.Correction

@[expose] public section

/-!
# Slicing from a sampling certificate
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Filter Topology

/-- The deterministic property asked of an outcome, for one copy with active sets `I`, `J`. -/
def Certificate {α β : Type} [Fintype α] [Fintype β] (W : α → β → ℝ) (I : Finset α) (J : Finset β)
    (a B D p c K : ℝ) (n : ℕ) : Prop :=
  HasBlockGap (fun x y => W x y / p) I J (c * (n : ℝ) ^ (-B)) ∧
  ∃ F : α → β → ℝ, (∀ x y, F x y ≠ 0 → x ∈ I ∧ y ∈ J) ∧
    (∀ x y, |F x y| ≤ K * (n : ℝ) ^ (-a / 4) * (W x y / p)) ∧
    (∀ x ∈ I, |∑ y ∈ J, (W x y / p + F x y) - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2))) ∧
    (∀ y ∈ J, |∑ x ∈ I, (W x y / p + F x y) - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2)))

/-- The sampling certificate. -/
def SlicingCertificate : Prop :=
  ∀ (a B D C cd p : ℝ) (k : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < p →
  ∃ cp : ℝ, 0 < cp ∧ ∀ nn : ℕ → ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (W : α → β → ℝ)
      (P : ArcMarginals.FinProd) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card α) ≤ (n : ℝ) ^ D →
      (∀ g, ((univ.filter fun z => grp z = g).card : ℝ) ≤ (Real.log n) ^ C) →
      (∀ x y, W x y ≠ 0 → grp (Sum.inl x) ≠ grp (Sum.inr y)) →
      (∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) →
      (∀ j z, P.prob (fun ω => act ω j z = true) = p) →
      (∀ ω j, (activeSet act ω j Sum.inl).card = (activeSet act ω j Sum.inr).card) →
      ∃ q : P.Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ ω, q ω ≠ 0 → ∀ j : Fin k,
          Certificate W (activeSet act ω j Sum.inl) (activeSet act ω j Sum.inr) a B D p cp K n) ∧
        (∀ ω, q ω ≤ Real.exp (ε n * (k * (Fintype.card α + Fintype.card β))) * P.weight ω) ∧
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset P.ι) (E : P.Outcome → Prop), (F.card : ℝ) ≤ (n : ℝ) ^ e →
          (∀ ω ω', (∀ i ∈ F, ω i = ω' i) → (E ω ↔ E ω')) →
          |prob q E - P.prob E| ≤ (n : ℝ) ^ (-L))

lemma card_eq_of_bistochastic {α β : Type} [Fintype α] [Fintype β] {W : α → β → ℝ}
    (h : Bistochastic₂ W) : Fintype.card β = Fintype.card α := by
  have : (Fintype.card α : ℝ) = Fintype.card β := by
    have e1 : ∑ x : α, ∑ y : β, W x y = Fintype.card α := by simp [h.row]
    have e2 : ∑ y : β, ∑ x : α, W x y = Fintype.card β := by simp [h.col]
    rw [← e1, ← e2, sum_comm]
  exact_mod_cast this.symm

theorem stepSlicing_of (h : SlicingCertificate) : StepSlicing := by
  intro a B D C cd p k ha ha1 hB hD hcd hp
  obtain ⟨cp, hcp, h⟩ := h a B D C cd p k ha ha1 hB hD hcd hp
  refine ⟨cp / 2, half_pos hcp, fun nn => ?_⟩
  obtain ⟨K, hK, ε, hε, nv, n₀, h⟩ := h nn
  -- thresholds
  have hsmall : ∀ᶠ n : ℕ in atTop, (K + 2) * (n : ℝ) ^ (-a / 4) ≤ 1 / 4 ∧
      40 * (2 : ℝ) ^ (B / D + 2) * (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-a / 4) := by
    have h1 : Tendsto (fun n : ℕ => (K + 2) * (n : ℝ) ^ (-a / 4)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show 0 < a / 4 by positivity)).comp
        tendsto_natCast_atTop_atTop).const_mul (K + 2)
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, neg_div]
    have h2 : Tendsto (fun n : ℕ => 40 * (2 : ℝ) ^ (B / D + 2) * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).const_mul
        (40 * (2 : ℝ) ^ (B / D + 2))
      rwa [mul_zero] at this
    filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
      h2.eventually_le_const one_pos, eventually_ge_atTop 1] with n e1 e2 hn
    refine ⟨e1, ?_⟩
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have e3 : (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    rw [e3, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg hn0.le _)).trans ?_
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hsmall
  refine ⟨K + 2, ε, hε, nv, max (max n₀ n₁) (max ⌈2 / cp⌉₊ 6), fun n hn => ?_⟩
  intro α β _ _ _ _ W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  have hn0' : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1' : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn6 : 6 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn2 : 2 / cp ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  obtain ⟨q, hq0, hq1, hcert, hdens, htv⟩ :=
    h n hn0' α β W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  refine ⟨q, hq0, hq1, ?_, hdens, htv⟩
  intro ω hω j
  set I := activeSet act ω j Sum.inl with hI
  set J := activeSet act ω j Sum.inr with hJ
  have memI : ∀ x, x ∈ I ↔ act ω j (Sum.inl x) = true := fun x => by simp [hI, activeSet]
  have memJ : ∀ y, y ∈ J ↔ act ω j (Sum.inr y) = true := fun y => by simp [hJ, activeSet]
  obtain ⟨hg, F, hFs, hFb, hrow, hcol⟩ := hcert ω hω j
  obtain ⟨hsm, hcorr⟩ := hn₁ n hn1'
  set t : ℝ := (n : ℝ) ^ (-a / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hKt : K * t ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_right (by linarith) ht0) hsm
  have ht4 : t ≤ 1 / 4 := le_trans (by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ K + 2 by linarith) ht0
    linarith) hsm
  set Y : α → β → ℝ := fun x y => W x y / p with hYd
  have hY0 : ∀ x y, 0 ≤ Y x y := fun x y => div_nonneg (hW.nonneg x y) hp.le
  set Z : α → β → ℝ := fun x y => if x ∈ I ∧ y ∈ J then Y x y + F x y else 0 with hZd
  have hF4 : ∀ x y, |F x y| ≤ 1 / 4 * Y x y := fun x y =>
    (hFb x y).trans (mul_le_mul_of_nonneg_right hKt (hY0 x y))
  have hZge : ∀ x ∈ I, ∀ y ∈ J, 3 / 4 * Y x y ≤ Z x y ∧ Z x y ≤ 5 / 4 * Y x y := by
    intro x hx y hy
    have h1 := abs_le.1 (hF4 x y)
    simp only [hZd, if_pos (And.intro hx hy)]
    constructor <;> linarith
  have hZ0 : ∀ x y, 0 ≤ Z x y := by
    intro x y
    by_cases hxy : x ∈ I ∧ y ∈ J
    · exact le_trans (mul_nonneg (by norm_num) (hY0 x y)) (hZge x hxy.1 y hxy.2).1
    · simp [hZd, hxy]
  have hZs : ∀ x y, Z x y ≠ 0 → x ∈ I ∧ y ∈ J := by
    intro x y hne
    by_contra hc
    exact hne (by simp only [hZd, if_neg hc])
  -- sums of `Z` are sums over the active sets
  have hsum : ∀ (G : α → β → ℝ),
      (∑ x, ∑ y, if x ∈ I ∧ y ∈ J then G x y else 0) = ∑ x ∈ I, ∑ y ∈ J, G x y := by
    intro G
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have hZrow : ∀ x ∈ I, ∑ y, Z x y = ∑ y ∈ J, (Y x y + F x y) := fun x hx => by
    simp only [hZd, hx, true_and, sum_ite_mem, univ_inter]
  have hZcol : ∀ y ∈ J, ∑ x, Z x y = ∑ x ∈ I, (Y x y + F x y) := fun y hy => by
    simp only [hZd, hy, and_true, sum_ite_mem, univ_inter]
  have hgapZ : ∀ (f : α → ℝ) (g : β → ℝ), ∃ m : ℝ,
      cp * (n : ℝ) ^ (-B) * (∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2) ≤
        ∑ x, ∑ y, Z x y * (f x - g y) ^ 2 * (4 / 3) := by
    intro f g
    obtain ⟨m, hm⟩ := hg f g
    refine ⟨m, hm.trans ?_⟩
    have e : ∑ x, ∑ y, Z x y * (f x - g y) ^ 2 * (4 / 3) =
        ∑ x ∈ I, ∑ y ∈ J, Z x y * (f x - g y) ^ 2 * (4 / 3) := by
      rw [← hsum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split_ifs with hxy
      · rfl
      · rw [show Z x y = 0 by simp only [hZd, if_neg hxy], zero_mul, zero_mul]
    rw [e]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    have h1 := mul_le_mul_of_nonneg_right (hZge x hx y hy).1 (sq_nonneg (f x - g y))
    change Y x y * (f x - g y) ^ 2 ≤ _
    linarith
  obtain ⟨L, hLb, hLrow, hLcol⟩ := balance (c := cp) (η := t) (by linarith) hD hcp
    (le_trans (by norm_num) hn6) hn2 (by exact_mod_cast hn6) hcorr hsize I J (hbal ω j)
    (card_eq_of_bistochastic hW) Z hZ0 hZs hgapZ
    (fun x hx => by rw [hZrow x hx]; exact hrow x hx)
    (fun y hy => by rw [hZcol y hy]; exact hcol y hy)
  have hL0 : ∀ x y, ¬ (x ∈ I ∧ y ∈ J) → L x y = 0 := by
    intro x y hxy
    have := hLb x y
    rw [show Z x y = 0 by simp only [hZd, if_neg hxy], mul_zero] at this
    exact abs_nonpos_iff.1 this
  have hW'0 : ∀ x y, 0 ≤ Z x y + L x y := by
    intro x y
    have h1 := (abs_le.1 (hLb x y)).1
    have h2 := mul_le_mul_of_nonneg_right ht4 (hZ0 x y)
    linarith [hZ0 x y]
  refine ⟨fun x y => Z x y + L x y, hW'0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne
    change Z x y + L x y ≠ 0 at hne
    have : x ∈ I ∧ y ∈ J := by
      by_contra hxy
      exact hne (by rw [hL0 x y hxy, add_zero]; simp only [hZd, if_neg hxy])
    exact ⟨(memI x).1 this.1, (memJ y).1 this.2⟩
  · exact fun x hx => hLrow x ((memI x).2 hx)
  · exact fun y hy => hLcol y ((memJ y).2 hy)
  · intro x y hx hy
    have hx' := (memI x).2 hx
    have hy' := (memJ y).2 hy
    have hZxy : Z x y = Y x y + F x y := by simp only [hZd, if_pos (And.intro hx' hy')]
    have h1 : |L x y| ≤ t * (5 / 4 * Y x y) :=
      (hLb x y).trans (mul_le_mul_of_nonneg_left (hZge x hx' y hy').2 ht0)
    change |Z x y + L x y - Y x y| ≤ (K + 2) * t * Y x y
    rw [hZxy, show Y x y + F x y + L x y - Y x y = F x y + L x y by ring]
    refine (abs_add_le _ _).trans ?_
    have h2 := hFb x y
    have h3 : 0 ≤ t * Y x y := mul_nonneg ht0 (hY0 x y)
    change |F x y| ≤ K * t * Y x y at h2
    linarith
  · intro f g
    obtain ⟨m, hm⟩ := hg f g
    refine ⟨m, ?_⟩
    have h1 : ∑ x ∈ I, ∑ y ∈ J, Y x y * (f x - g y) ^ 2 ≤
        ∑ x ∈ I, ∑ y ∈ J, (Z x y + L x y) * (f x - g y) ^ 2 * 2 := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      have hl := (abs_le.1 (hLb x y)).1
      have h2 := mul_le_mul_of_nonneg_right ht4 (hZ0 x y)
      have h3 := (hZge x hx y hy).1
      have h4 : Y x y ≤ (Z x y + L x y) * 2 := by linarith [hY0 x y]
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (f x - g y))
      linarith
    have h2 : ∑ x ∈ I, ∑ y ∈ J, (Z x y + L x y) * (f x - g y) ^ 2 * 2 =
        (∑ x ∈ I, ∑ y ∈ J, (Z x y + L x y) * (f x - g y) ^ 2) * 2 := by
      rw [sum_mul]; exact sum_congr rfl fun x _ => (sum_mul _ _ _).symm
    have h3 := hm.trans h1
    rw [h2] at h3
    linarith

end Realization.Slicing
