module

public import Decomp.Mask.Correct

@[expose] public section

/-!
# The restriction theorem: proof
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {P : FinProd}
  {act : P.Outcome → Finset (α ⊕ β)} {reads : α ⊕ β → Finset P.ι}

lemma slowSpace_anti (Y : α → β → ℝ) {θ θ' : ℝ} (h : θ ≤ θ') : slowSpace (placeWalk Y) θ' ≤ slowSpace (placeWalk Y) θ := by
  obtain ⟨E⟩ := exists_basis Y
  rw [E.slow, E.slow]
  exact Submodule.span_mono (Set.image_mono fun i hi => h.trans hi)

/-- Slow functions after the change of few places in each ball. -/
lemma slowGood_change {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} (hY : IsSector a B D F nn n Y) (hn : 1 ≤ n) {p θ δ r ε κ : ℝ} {j : ℕ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {S S₁ : Finset (α ⊕ β)} (h : Near Y j r S S₁) (r0 : 0 ≤ r) (ε0 : 0 ≤ ε) (he : ∀ u v, (Mw Y ^ j) u v ≤ ε)
    (hκ : 2 * (r * ε) * ((θ⁻¹ ^ j) ^ 2 * (n : ℝ) ^ B) ≤ κ) (H : SlowGood Y p θ δ S₁) : SlowGood Y p θ (2 * δ + 4 * κ) S := by
  refine slow_of_centred hY.bisto hθ1 _ (fun g m hq => ?_) fun g hg g0 => ?_
  · have e1 : ∀ x, Rf (placeWalk Y) (ind S) p (fun x => g x - m) x = Rf (placeWalk Y) (ind S) p g x := fun x => by
      unfold Rf; simp only [sub_sub_sub_cancel_right]
    simp only [En_shift, e1] at hq
    exact hq
  · obtain ⟨h1, h2⟩ := H g hg
    have E0 := En_nonneg hY.bisto.nonneg g
    have m1 := slow_mass hY.toIsWeakSector hn hθ j hg g0 (spread_nonneg hY.bisto (gapSet S S₁)) (mul_nonneg zero_le_two (mul_nonneg r0 ε0))
      (h.spread_later hY.bisto he ε0 r0 le_rfl)
    have m2 : ∑ x, spread Y (gapSet S S₁) x * g x ^ 2 ≤ κ * En Y g := by
      refine m1.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hκ E0))
    have c1 := energy_change hY.bisto S S₁ g
    have c2 := rf_change hY.bisto p S S₁ g
    have d0 : 0 ≤ δ * En Y g := (abs_nonneg _).trans h1
    have s0 : 0 ≤ ∑ x, spread Y (gapSet S S₁) x * g x ^ 2 := sum_nonneg fun x _ => mul_nonneg (spread_nonneg hY.bisto _ _) (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · have := abs_sub_le (En (cut Y S) g) (En (cut Y S₁) g) (p ^ 2 * En Y g)
      linarith
    · linarith

end

/-- **The deterministic part**: an outcome which passes the tests and is good on the slow functions has all the properties. -/
theorem restricted_of (a B D F A E ρ₁ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 4) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hA : B + D + 2 * a < A)
    (hE : 0 ≤ E) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ), IsSector a B D F nn n Y → ∀ p₀ pₛ : ℝ,
      (n : ℝ) ^ (-a / 1000) ≤ pₛ → pₛ ≤ p₀ → p₀ ≤ 1 → ∀ (P : FinProd) (act : P.Outcome → Finset (α ⊕ β)) (reads : α ⊕ β → Finset P.ι),
        MaskData a A E ρ₁ n Y P act reads p₀ → ∀ S₁ : Finset (α ⊕ β), (∀ x, |dg Y S₁ x - p₀| ≤ (n : ℝ) ^ (-a / 4)) →
          (∀ x, |((Mw Y ^ smoothing a B D E) *ᵥ fun y => defect Y p₀ S₁ y - meanDefect Y P act p₀ y) x| ≤ (n : ℝ) ^ (-(B + D + 1))) →
            SlowGood Y p₀ (pₛ / 4) (13 * (n : ℝ) ^ (-a / 2)) S₁ → ∀ S, Near Y (radius a B D) ((n : ℝ) ^ (a / 10)) S S₁ →
              Restricted a B D F nn n Y p₀ pₛ S := by
  set j₀ := radius a B D with hj₀
  set j := smoothing a B D E with hj
  set Cf : ℝ := 16 * (2 : ℝ) ^ (B / D) with hCf
  have Cf0 : 0 < Cf := by positivity
  set Cg : ℝ := Cf * (4 * j + 3) + 2 with hCg
  have Cg0 : 0 < Cg := by positivity
  have aj0 : 2 * (2 * B + D + 6) + a ≤ a * j₀ := by
    have h1 := (div_le_iff₀ ha).1 (Nat.le_ceil (2 * (2 * B + D + 6) / a))
    have h2 : (j₀ : ℝ) = ⌈2 * (2 * B + D + 6) / a⌉₊ + 1 := by rw [hj₀]; unfold radius; push_cast; ring
    rw [h2]; linarith
  have j01 : 1 ≤ j₀ := Nat.le_add_left _ _
  have j0j : j₀ ≤ j := Nat.le_add_right _ _
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ev_pow 4 (show a / 1000 < a / 8 by linarith)).and ((ev_pow 30 (show -a / 2 < -a / 3 by linarith)).and
    ((ev_pow 32 (show -a / 3 < 3 * (-a / 1000) by linarith)).and ((ev_pow 32 (show -a / 100 < -a / 1000 by linarith)).and
    ((ev_pow (160 * Cg) (show -a / 4 + 3 * (a / 1000) < -a / 10 by linarith)).and ((ev_ge 2 (show 0 < a / 10 by linarith)).and
    (eventually_ge_atTop (max 8 (max (nn ⌈(F + 1) * j₀⌉₊) (nn 0))))))))))
  refine ⟨n₀, fun n hn α β _ _ _ _ Y hY p₀ pₛ hs hsp hp1 P act reads H S₁ T1 T2 hslow S hS => ?_⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hn₀ n hn
  have n8 : 8 ≤ n := (le_max_left _ _).trans v7
  have nn1 : nn ⌈(F + 1) * j₀⌉₊ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans v7)
  have nn2 : nn 0 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans v7)
  have n1 : 1 ≤ n := by omega
  have r8 : (8 : ℝ) ≤ n := by exact_mod_cast n8
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have mono : ∀ {x y : ℝ}, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y := fun h => rpow_mono n1 h
  have gain : ∀ {x y : ℝ}, x + 1 ≤ y → 8 * (n : ℝ) ^ x ≤ (n : ℝ) ^ y := by
    intro x y h
    refine le_trans ?_ (mono h)
    rw [Real.rpow_add r0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left r8 (pp x).le
  have ps0 : 0 < pₛ := (pp _).trans_le hs
  have p0 : 0 < p₀ := ps0.trans_le hsp
  have hp : (n : ℝ) ^ (-a / 1000) ≤ p₀ := hs.trans hsp
  have pinv : 1 / p₀ ≤ (n : ℝ) ^ (a / 1000) := by
    rw [div_le_iff₀ p0]
    calc (1 : ℝ) = (n : ℝ) ^ (a / 1000) * (n : ℝ) ^ (-a / 1000) := by
          rw [rpow_mul_rpow n1, show a / 1000 + -a / 1000 = 0 by ring, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (pp _).le
  have p3 : (n : ℝ) ^ (3 * (-a / 1000)) ≤ p₀ ^ 3 := by
    have : (n : ℝ) ^ (3 * (-a / 1000)) = ((n : ℝ) ^ (-a / 1000)) ^ 3 := by rw [rpow_pow]; congr 1; push_cast; ring
    rw [this]; exact pow_le_pow_left₀ (pp _).le hp 3
  have p32 : p₀ ^ 3 ≤ p₀ ^ 2 := pow_le_pow_of_le_one p0.le hp1 (by norm_num)
  -- entries of the powers
  set ε : ℝ := (n : ℝ) ^ (-(a * j₀)) with hε
  set r : ℝ := (n : ℝ) ^ (a / 10) with hr
  have entry : ∀ u v, (Mw Y ^ j₀) u v ≤ ε := by
    intro u v
    refine (hY.Mpow_le (by omega) hF j₀ nn1 u v).trans (le_of_eq ?_)
    rw [rpow_pow]; congr 1; ring
  have entry1 : ∀ u v, (Mw Y ^ 1) u v ≤ (n : ℝ) ^ (-a) := fun u v => by rw [pow_one]; exact hY.pw_le n1 nn2 u v
  -- (i)
  have deg : ∀ x, |dg Y S x - p₀| ≤ 2 * (n : ℝ) ^ (-a / 4) := by
    intro x
    have h1 := hS.step hY.bisto j01 entry1 (pp _).le x
    rw [pow_one] at h1
    have h2 := (dg_change hY.bisto S S₁ x).trans h1
    have h3 : r * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a / 4) := by rw [hr, rpow_mul_rpow n1]; exact mono (by linarith)
    have := abs_sub_le (dg Y S x) (dg Y S₁ x) p₀
    linarith [T1 x]
  -- (ii)
  have θ0 : 0 < pₛ / 4 := by linarith
  have θinv : ((pₛ / 4)⁻¹ ^ j₀) ^ 2 ≤ (n : ℝ) ^ (a * j₀ / 4) := by
    have h1 : (pₛ / 4)⁻¹ ≤ (n : ℝ) ^ (a / 8) := by
      refine le_trans ?_ v1
      have e : (pₛ / 4)⁻¹ = 4 * (1 / pₛ) := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_iff₀ ps0]
      calc (1 : ℝ) = (n : ℝ) ^ (a / 1000) * (n : ℝ) ^ (-a / 1000) := by
            rw [rpow_mul_rpow n1, show a / 1000 + -a / 1000 = 0 by ring, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (pp _).le
    refine (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.2 θ0.le) _) (pow_le_pow_left₀ (inv_nonneg.2 θ0.le) h1 j₀) 2).trans (le_of_eq ?_)
    rw [rpow_pow, rpow_pow]; congr 1; push_cast; ring
  have slow1 : SlowGood Y p₀ (pₛ / 4) (2 * (13 * (n : ℝ) ^ (-a / 2)) + 4 * (n : ℝ) ^ (-1 : ℝ)) S := by
    refine slowGood_change hY n1 θ0 (by linarith) hS (pp _).le (pp _).le entry ?_ hslow
    have h1 := gain (show a / 10 + -(a * j₀) + (a * j₀ / 4 + B) + 1 ≤ -1 by linarith)
    have e : (n : ℝ) ^ (a / 10 + -(a * j₀) + (a * j₀ / 4 + B)) = r * ε * ((n : ℝ) ^ (a * j₀ / 4) * (n : ℝ) ^ B) := by
      rw [hr, hε, rpow_mul_rpow n1, rpow_mul_rpow n1, rpow_mul_rpow n1]
    rw [e] at h1
    have re : 0 ≤ r * ε := (mul_pos (pp _) (pp _)).le
    have h2 : r * ε * (((pₛ / 4)⁻¹ ^ j₀) ^ 2 * (n : ℝ) ^ B) ≤ r * ε * ((n : ℝ) ^ (a * j₀ / 4) * (n : ℝ) ^ B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right θinv (pp B).le) re
    have h3 : 0 ≤ r * ε * ((n : ℝ) ^ (a * j₀ / 4) * (n : ℝ) ^ B) := mul_nonneg re (mul_pos (pp _) (pp _)).le
    linarith
  have sm : 2 * (13 * (n : ℝ) ^ (-a / 2)) + 4 * (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-a / 3) := by
    have : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-a / 2) := mono (by linarith)
    linarith
  have E0 := fun g => En_nonneg hY.bisto.nonneg g
  have slow : ∀ g ∈ slowSpace (placeWalk Y) (pₛ / 4), |En (cut Y S) g - p₀ ^ 2 * En Y g| ≤ (n : ℝ) ^ (-a / 3) * En Y g ∧
      ∑ x, Rf (placeWalk Y) (ind S) p₀ g x ^ 2 ≤ (n : ℝ) ^ (-a / 3) * En Y g := fun g hg =>
    ⟨(slow1 g hg).1.trans (mul_le_mul_of_nonneg_right sm (E0 g)), (slow1 g hg).2.trans (mul_le_mul_of_nonneg_right sm (E0 g))⟩
  have small : (n : ℝ) ^ (-a / 3) ≤ p₀ ^ 3 / 32 := by linarith
  have q4 : (n : ℝ) ^ (-a / 4) ≤ (n : ℝ) ^ (-a / 100) := mono (by linarith)
  -- all functions
  have hdeg : ∀ x, p₀ / 2 ≤ ∑ y, placeWalk Y x y * ind S y := fun x => by
    have h1 := (abs_le.1 (deg x)).1
    change p₀ / 2 ≤ dg Y S x
    linarith
  have sub := slowSpace_anti Y (show pₛ / 4 ≤ p₀ / 4 by linarith)
  have EB : EnergyBound Y p₀ S := energyBound_of hY.bisto p0 small S hdeg
    (fun g hg => by
      have h1 := (abs_le.1 (slow g (sub hg)).1).1
      have h2 : (n : ℝ) ^ (-a / 3) * En Y g ≤ p₀ ^ 2 / 2 * En Y g := mul_le_mul_of_nonneg_right (by linarith [pow_pos p0 3]) (E0 g)
      linarith)
    fun g hg => (slow g (sub hg)).2
  have gap := EB.gap hY.bisto p0 hp1 (pp (-B)).le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)) hY.gap
  have ext := fun U (hU : U ⊆ S) => EB.extend hY.bisto p0 hp1 hdeg hU
  refine ⟨deg, gap, fun g hg => (slow g hg).1, fun M C hM hMS hr hc hg f => ?_, ext, fun hbal => ?_⟩
  · -- thin graphs
    by_cases C0 : 0 ≤ C
    · exact EB.thin p0 hM hMS hr hc C0 hY.bisto hg f
    · have : IsEmpty α := ⟨fun x => C0 ((sum_nonneg fun y _ => hM x y).trans (hr x))⟩
      have e : ∀ M' : α → β → ℝ, En M' f = 0 := fun M' => by unfold En; rw [univ_eq_empty, sum_empty]
      rw [e, e, mul_zero]
  -- (iv) the correction of the degrees
  obtain ⟨F₀, r₀, m1, m2, m3⟩ := H.mean
  set F₁ := corrFlow Y P act p₀ with hF₁
  have b1 : ∀ x, defect Y p₀ S x - (dv F₀ x + dv F₁ x) = (defect Y p₀ S x - meanDefect Y P act p₀ x) + r₀ x := fun x => by
    rw [meanDefect_eq hY.bisto p0, m1]; ring
  have q1 : 0 < 1 / p₀ := by positivity
  have hq1 : 1 ≤ 1 / p₀ := by rw [le_div_iff₀ p0]; linarith
  have t4 := pp (-a / 4)
  have big1 : (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a / 4) / p₀ := by
    rw [div_eq_mul_one_div]
    exact (mono (by linarith)).trans (le_mul_of_one_le_right t4.le hq1)
  have big2 : (n : ℝ) ^ (-a / 2) / p₀ ≤ (n : ℝ) ^ (-a / 4) / p₀ := div_le_div_of_nonneg_right (mono (by linarith)) p0.le
  have f1 := corrFlow_le H hY.bisto p0
  have rw1 := fun x => (hY.bisto.row x).le
  have cl1 := fun y => (hY.bisto.col y).le
  set T : ℝ := (n : ℝ) ^ (-a / 4) / p₀ with hT
  have T0 : 0 < T := div_pos t4 p0
  -- uniform bound
  have K1 : ∀ x, |defect Y p₀ S x - (dv F₀ x + dv F₁ x)| ≤ 4 * T := by
    intro x
    have d1 : |defect Y p₀ S x| ≤ 2 * T := by
      unfold defect
      rw [abs_mul, abs_mul, abs_sg, one_mul, abs_of_nonneg (ind_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _ _)).trans ?_
      have e : 1 - dg Y S x / p₀ = -((dg Y S x - p₀) / p₀) := by field_simp; ring
      rw [e, abs_neg, abs_div, abs_of_pos p0, hT, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (deg x) p0.le
    have d2 := abs_dv_le (pp (-a)).le m2 rw1 cl1 x
    have d3 := abs_dv_le (div_pos (pp (-a / 2)) p0).le f1 rw1 cl1 x
    have d4 := abs_sub (defect Y p₀ S x) (dv F₀ x + dv F₁ x)
    have d5 := abs_add_le (dv F₀ x) (dv F₁ x)
    linarith
  -- after `j` steps
  have K2 : ∀ x, |((Mw Y ^ j) *ᵥ fun x => defect Y p₀ S x - (dv F₀ x + dv F₁ x)) x| ≤ 3 * (n : ℝ) ^ (-(B + D + 2 * a)) := by
    intro x
    have split : (fun x => defect Y p₀ S x - (dv F₀ x + dv F₁ x))
        = (fun x => defect Y p₀ S₁ x - meanDefect Y P act p₀ x) + (fun x => defect Y p₀ S x - defect Y p₀ S₁ x) + r₀ := by
      funext x; rw [b1]; simp only [Pi.add_apply]; ring
    rw [split, mulVec_add, mulVec_add, Pi.add_apply, Pi.add_apply]
    have c1 := (T2 x).trans (mono (show -(B + D + 1) ≤ -(B + D + 2 * a) by linarith))
    have c3 := walk_contract hY.bisto j (fun y => (m3 y).trans (mono (show -A ≤ -(B + D + 2 * a) by linarith))) x
    have c2 : |((Mw Y ^ j) *ᵥ fun x => defect Y p₀ S x - defect Y p₀ S₁ x) x| ≤ (n : ℝ) ^ (-(B + D + 2 * a)) := by
      have s1 := hS.spread_later hY.bisto entry (pp _).le (pp _).le j0j x
      have s2 : |((Mw Y ^ j) *ᵥ fun x => defect Y p₀ S x - defect Y p₀ S₁ x) x| ≤ 3 / p₀ * ((Mw Y ^ j) *ᵥ spread Y (gapSet S S₁)) x := by
        change |∑ y, (Mw Y ^ j) x y * (defect Y p₀ S y - defect Y p₀ S₁ y)| ≤ 3 / p₀ * ∑ y, (Mw Y ^ j) x y * spread Y (gapSet S S₁) y
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (Mpow_nonneg hY.bisto _ _ _)]
        exact (mul_le_mul_of_nonneg_left (defect_change hY.bisto p0 hp1 S S₁ y) (Mpow_nonneg hY.bisto _ _ _)).trans (le_of_eq (by ring))
      have s3 : 3 / p₀ ≤ 3 * (n : ℝ) ^ (a / 1000) := by
        have e : 3 / p₀ = 3 * (1 / p₀) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left pinv (by norm_num)
      have s4 := gain (show a / 1000 + (a / 10 + -(a * j₀)) + 1 ≤ -(B + D + 2 * a) by linarith)
      have e : (n : ℝ) ^ (a / 1000 + (a / 10 + -(a * j₀))) = (n : ℝ) ^ (a / 1000) * (r * ε) := by rw [hr, hε, rpow_mul_rpow n1, rpow_mul_rpow n1]
      rw [e] at s4
      have re : 0 ≤ r * ε := (mul_pos (pp _) (pp _)).le
      have s5 : 0 ≤ (n : ℝ) ^ (a / 1000) * (r * ε) := mul_nonneg (pp _).le re
      calc _ ≤ 3 / p₀ * (2 * (r * ε)) := s2.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
        _ ≤ 3 * (n : ℝ) ^ (a / 1000) * (2 * (r * ε)) := mul_le_mul_of_nonneg_right s3 (by linarith)
        _ = 6 * ((n : ℝ) ^ (a / 1000) * (r * ε)) := by ring
        _ ≤ 8 * ((n : ℝ) ^ (a / 1000) * (r * ε)) := mul_le_mul_of_nonneg_right (by norm_num) s5
        _ ≤ _ := s4
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (((Mw Y ^ j) *ᵥ fun x => defect Y p₀ S₁ x - meanDefect Y P act p₀ x) x) (((Mw Y ^ j) *ᵥ fun x => defect Y p₀ S x - defect Y p₀ S₁ x) x)
    linarith
  -- a flow on the whole sector
  obtain ⟨F', g1, g2⟩ := flow_of_walk hB hD n1 hY.toIsWeakSector (b := fun x => defect Y p₀ S x - (dv F₀ x + dv F₁ x))
    (by rw [sum_sub_distrib, sum_add_distrib, sum_dv_zero, sum_dv_zero, sum_defect p₀ hbal]; ring) j K1 K2 (by linarith)
    (mul_nonneg (by norm_num) (pp _).le)
  set F₂ : α → β → ℝ := fun x y => F₀ x y + F₁ x y + F' x y with hF₂
  have h2 : ∀ x, dv F₂ x = defect Y p₀ S x := fun x => by
    rw [hF₂, dv_add (fun x y => F₀ x y + F₁ x y) F', dv_add, g2]; ring
  have h1 : ∀ x y, |F₂ x y| ≤ Cg * T * Y x y := by
    intro x y
    have w := hY.bisto.nonneg x y
    have a1 := (m2 x y).trans (mul_le_mul_of_nonneg_right big1 w)
    have a2 := (f1 x y).trans (mul_le_mul_of_nonneg_right big2 w)
    have a3 : Cf * (j * (4 * T) + (n : ℝ) ^ (B + D) * (3 * (n : ℝ) ^ (-(B + D + 2 * a)))) ≤ Cf * (4 * j + 3) * T := by
      have e : (n : ℝ) ^ (B + D) * (3 * (n : ℝ) ^ (-(B + D + 2 * a))) = 3 * (n : ℝ) ^ (-(2 * a)) := by
        rw [mul_left_comm, rpow_mul_rpow n1]; congr 2; ring
      have e' : (n : ℝ) ^ (-(2 * a)) ≤ T := (mono (by linarith)).trans big1
      rw [e]
      calc Cf * (j * (4 * T) + 3 * (n : ℝ) ^ (-(2 * a))) ≤ Cf * (j * (4 * T) + 3 * T) := by gcongr
        _ = _ := by ring
    have a4 := (g1 x y).trans (mul_le_mul_of_nonneg_right a3 w)
    have a5 := abs_add_le (F₀ x y + F₁ x y) (F' x y)
    have a6 := abs_add_le (F₀ x y) (F₁ x y)
    have e : Cg * T * Y x y = T * Y x y + T * Y x y + Cf * (4 * j + 3) * T * Y x y := by rw [hCg]; ring
    rw [e]
    change |F₀ x y + F₁ x y + F' x y| ≤ _
    linarith
  obtain ⟨F₃, k1, k2⟩ := correct hY.bisto (mul_pos Cg0 T0).le (show (0 : ℝ) ≤ 160 / p₀ ^ 3 by positivity) ext h1 h2
  -- the size of the correction
  have cost : Cg * T * (160 / p₀ ^ 3) * p₀ ≤ (n : ℝ) ^ (-a / 10) := by
    have e : Cg * T * (160 / p₀ ^ 3) * p₀ = 160 * Cg * ((n : ℝ) ^ (-a / 4) * (1 / p₀) ^ 3) := by rw [hT]; field_simp
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) v5
    rw [← rpow_mul_rpow n1]
    refine mul_le_mul_of_nonneg_left ?_ t4.le
    refine (pow_le_pow_left₀ q1.le pinv 3).trans (le_of_eq ?_)
    rw [rpow_pow]; congr 1; push_cast; ring
  have cp0 : ∀ x y, 0 ≤ cut Y S x y / p₀ := fun x y => div_nonneg (cut_nonneg hY.bisto.nonneg S x y) p0.le
  have close : ∀ x y, |(cut Y S x y / p₀ + F₃ x y) - cut Y S x y / p₀| ≤ (n : ℝ) ^ (-a / 10) * (cut Y S x y / p₀) := by
    intro x y
    rw [add_sub_cancel_left]
    refine (k1 x y).trans ?_
    calc Cg * T * (160 / p₀ ^ 3) * cut Y S x y = Cg * T * (160 / p₀ ^ 3) * p₀ * (cut Y S x y / p₀) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cost (cp0 x y)
  have half : (n : ℝ) ^ (-a / 10) ≤ 1 / 2 := by
    rw [show -a / 10 = -(a / 10) by ring, Real.rpow_neg r0.le, one_div]
    exact inv_anti₀ two_pos v6
  refine ⟨fun x y => cut Y S x y / p₀ + F₃ x y, close, ?_⟩
  refine sector_of_close hY (by omega) p0 hp1 (by linarith) ?_ gap (fun x y => (close x y).trans (mul_le_mul_of_nonneg_right half (cp0 x y))) (fun x hx => ?_) fun y hy => ?_
  · have h3 : 2 / p₀ ≤ 2 * (n : ℝ) ^ (a / 1000) := by
      have e : 2 / p₀ = 2 * (1 / p₀) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left pinv zero_le_two
    calc 2 / p₀ * (n : ℝ) ^ (-a) ≤ 2 * (n : ℝ) ^ (a / 1000) * (n : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right h3 (pp _).le
      _ ≤ (n : ℝ) ^ (a / 10) * (n : ℝ) ^ (a / 1000) * (n : ℝ) ^ (-a) := by gcongr
      _ = (n : ℝ) ^ (a / 10 + a / 1000 + -a) := by rw [rpow_mul_rpow n1, rpow_mul_rpow n1]
      _ ≤ _ := mono (by linarith)
  · have h3 := k2 (.inl x)
    simp only [dv, Sum.elim_inl] at h3
    rw [sum_add_distrib, h3, ← sum_div, cut_row]
    simp only [defect, sg, Sum.elim_inl, (ind_one_iff S _).2 hx, dg]; ring
  · have h3 := k2 (.inr y)
    simp only [dv, Sum.elim_inr] at h3
    have h4 : ∑ x, F₃ x y = -defect Y p₀ S (.inr y) := by rw [← h3, neg_neg]
    rw [sum_add_distrib, h4, ← sum_div, cut_col]
    simp only [defect, sg, Sum.elim_inr, (ind_one_iff S _).2 hy, dg]; ring

/-- **The restriction theorem** (Theorem 8.1 of the article). -/
theorem restrictionTheorem : RestrictionTheorem := by
  intro a B D F A E ρ₁ ha ha1 hB hD hF hA hE hρ₁
  obtain ⟨Et, ρ₂, Et0, hρ₂, ht⟩ := maskTests_poly a B D F A E ρ₁ ha ha1 hB hD hF hE hρ₁
  refine ⟨Et, ρ₂, Et0, hρ₂, fun e ρ L he hρ hL nn => ?_⟩
  obtain ⟨n₁, h₁⟩ := ht nn
  obtain ⟨n₂, h₂⟩ := slowGood_final a B D F A E ρ₁ e ρ L ha ha1 hB hD.le hF (by linarith) hE he hρ hL nn
  obtain ⟨n₃, h₃⟩ := restricted_of a B D F A E ρ₁ ha ha1 hB hD hF hA hE nn
  refine ⟨max n₁ (max n₂ n₃), fun n hn α β _ _ _ _ Y hY p₀ pₛ hs hsp hp1 P act reads H => ?_⟩
  have g1 := (le_max_left _ _).trans hn
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine ⟨_, h₁ n g1 α β Y hY p₀ (hs.trans hsp) hp1 P act reads H, fun J hJ hpass => ?_⟩
  refine le_trans ?_ (h₂ n g2 α β Y hY p₀ pₛ hs hsp hp1 P act reads H J hJ)
  obtain ⟨s, G, _, _, _, _, R⟩ := hJ
  refine finalProb_mono R.nonneg fun o ho bad good => bad fun S hS => ?_
  refine h₃ n g3 α β Y hY p₀ pₛ hs hsp hp1 P act reads H (act o.2.1) (fun x => ?_) (fun x => ?_) good S hS
  · have := hpass o ho (x, false)
    simpa [maskTests] using this
  · have := hpass o ho (x, true)
    simpa [maskTests] using this

end

end Decomp.Mask
