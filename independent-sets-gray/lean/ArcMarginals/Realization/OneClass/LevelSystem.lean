module

public import ArcMarginals.Realization.OneClass.Levels
public import ArcMarginals.Realization.SlicingEstimates.Main

@[expose] public section

/-!
# The level system obtained by slicing the packets
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClass

open Finset Filter Topology ArcMarginals

/-- A weight with `0 ≤ P ≤ M W` has local norm at most `M` times that of `W`. -/
lemma localNorm_dom {α β : Type} [Fintype α] [Fintype β] {W P : α → β → ℝ} {S : Finset α} {T : Finset β}
    {M b : ℝ} (h0 : ∀ x y, 0 ≤ P x y) (h1 : ∀ x y, P x y ≤ M * W x y) (hW : ∀ x y, 0 ≤ W x y)
    (M0 : 0 ≤ M) (h : LocalNormLE W S T b) : LocalNormLE P S T (M * b) := by
  intro f g
  have key := h (fun x => |f x|) (fun y => |g y|)
  simp only [sq_abs] at key
  set Z := ∑ x ∈ S, ∑ y ∈ T, W x y * |f x| * |g y| with hZ
  have h2 : |∑ x ∈ S, ∑ y ∈ T, P x y * f x * g y| ≤ M * Z := by
    rw [hZ, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 _ _), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 _ _) (abs_nonneg _)) (abs_nonneg _)
  have h3 : (∑ x ∈ S, ∑ y ∈ T, P x y * f x * g y) ^ 2 ≤ (M * Z) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine h3.trans ?_
  rw [mul_pow, mul_pow, mul_assoc, mul_assoc]
  rw [mul_assoc] at key
  exact mul_le_mul_of_nonneg_left key (sq_nonneg _)

/-- **Slicing into levels.** -/
theorem level_system (a B D cd : ℝ) (ha : 0 < a) (ha1 : a < 1) (hB : 1 ≤ B) (hD : 1 ≤ D) (hcd : 0 < cd)
    (k : ℕ) [NeZero k] (nn : ℕ → ℕ) :
    ∃ nn' : ℕ → ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (W : ι → ι → ℝ)
      (Γ : SimpleGraph ι) (grp : ι → G) (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g)),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card ι) ≤ (n : ℝ) ^ D →
      (∀ g, (Fintype.card (Mem grp g) : ℝ) ≤ 3 * k * Real.log n) →
      (∀ x y, W x y ≠ 0 → grp x ≠ grp y) →
      (∀ x, (Nat.card {y // Γ.Adj x y} : ℝ) ≤ (n : ℝ) ^ (D + 1)) →
      (∀ x y, W x y ≠ 0 → Γ.Adj x y) →
      ∃ q : (levelProd grp k hdiv).Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        -- density
        (∀ ω, q ω ≤ Real.exp (ε n * Fintype.card ι) * (levelProd grp k hdiv).weight ω) ∧
        -- total variation on polynomially many packets
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset G) (E : (levelProd grp k hdiv).Outcome → Prop),
          (F.card : ℝ) ≤ (n : ℝ) ^ e → (∀ ω ω', (∀ g ∈ F, ω g = ω' g) → (E ω ↔ E ω')) →
          |prob q E - (levelProd grp k hdiv).prob E| ≤ (n : ℝ) ^ (-L)) ∧
        -- every outcome is a level system
        ∀ ω, q ω ≠ 0 → ∃ P : ι → ι → ℝ,
          SystemData (a / 2) (B + 1) (D + 1) 1 nn' n (lev hdiv ω) P Γ ∧
          ∀ x y, |P x y - (if lev hdiv ω y = lev hdiv ω x + 1 then k * W x y else 0)|
            ≤ ε n * (k * W x y) := by
  classical
  have k0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨cp, cp0, h⟩ := Realization.Slicing.stepSlicing a B D 2 cd (1 / k) k ha ha1 hB hD hcd
    (by positivity)
  obtain ⟨Kw, εs, hεs, nv, ns, h⟩ := h nn
  set ε : ℕ → ℝ := fun n => 2 * k * |εs n| + |Kw| * (n : ℝ) ^ (-a / 4) with hε
  have hna : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a / 4)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < a / 4 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, neg_div] using this
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := (hεs.abs.const_mul (2 * (k : ℝ))).add (hna.const_mul |Kw|)
    simpa [hε] using this
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hpow.eventually_ge_atTop (2 * k * cd))
  have hev : ∀ᶠ n : ℕ in atTop, ns ≤ n ∧ 1 ≤ n ∧ |Kw| * (n : ℝ) ^ (-a / 4) ≤ 1 ∧
      6 * k ≤ Real.log n ∧ 1 ≤ cp * n := by
    have h1 : ∀ᶠ n : ℕ in atTop, |Kw| * (n : ℝ) ^ (-a / 4) ≤ 1 :=
      (show Tendsto (fun n : ℕ => |Kw| * (n : ℝ) ^ (-a / 4)) atTop (𝓝 0) by
        simpa using hna.const_mul |Kw|).eventually_le_const one_pos
    have h2 : Tendsto (fun n : ℕ => cp * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop cp0
    filter_upwards [eventually_ge_atTop ns, eventually_ge_atTop 1, h1, hlog.eventually_ge_atTop (6 * k),
      h2.eventually_ge_atTop 1] with n b1 b2 b3 b4 b5
    exact ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨fun C => max (nn C) N1, ε, hεt, nv, N, fun n hn ι G _ _ _ _ W Γ grp hdiv hW hdisp hgap hsize
    hgrp hinner hdeg hcont => ?_⟩
  obtain ⟨cs, c1, cK, clog, ccp⟩ := hN n hn
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast c1
  have n0 : (0 : ℝ) < n := by linarith
  set θ : ℝ := |Kw| * (n : ℝ) ^ (-a / 4) with hθ
  have θ0 : 0 ≤ θ := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg n0.le _)
  have εθ : θ ≤ ε n := by
    simp only [hε, ← hθ]
    have : 0 ≤ 2 * (k : ℝ) * |εs n| := by positivity
    linarith
  -- the data of `StepSlicing`
  have hgroup : ∀ g : (levelProd grp k hdiv).ι,
      ((univ.filter fun z => Sum.elim grp grp z = g).card : ℝ) ≤ Real.log n ^ (2 : ℝ) := by
    intro g
    have e : (univ.filter fun z => Sum.elim grp grp z = g)
        = (univ.filter fun u => grp u = g).disjSum (univ.filter fun u => grp u = g) := by
      ext z; cases z <;> simp [mem_disjSum]
    have h3 : (((univ.filter fun u => grp u = g).card : ℕ) : ℝ) ≤ 3 * k * Real.log n := by
      have := hgrp g
      rwa [Fintype.card_subtype] at this
    rw [e, card_disjSum, Real.rpow_two, sq, Nat.cast_add]
    have L0 : 0 ≤ Real.log n := Real.log_nonneg nR
    have h4 := mul_le_mul_of_nonneg_right clog L0
    linarith
  have hp : ∀ (j : Fin k) (z : ι ⊕ ι),
      (levelProd grp k hdiv).prob (fun ω => act hdiv ω j z = true) = 1 / k := by
    intro j z
    cases z with
    | inl u => simpa [act] using prob_lev hdiv u (ZMod.finEquiv k j)
    | inr v => simpa [act] using prob_lev hdiv v (ZMod.finEquiv k j + 1)
  have hIn : ∀ ω (j : Fin k), activeSet (act hdiv) ω j Sum.inl
      = levelSet (lev hdiv ω) (ZMod.finEquiv k j) := by
    intro ω j
    ext x; simp [activeSet, levelSet, act]
  have hOut : ∀ ω (j : Fin k), activeSet (act hdiv) ω j Sum.inr
      = levelSet (lev hdiv ω) (ZMod.finEquiv k j + 1) := by
    intro ω j
    ext x; simp [activeSet, levelSet, act]
  have hlev : ∀ ω i i', (levelSet (lev hdiv ω) i).card = (levelSet (lev hdiv ω) i').card := by
    intro ω i i'
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne k))
      ((card_level hdiv ω i).trans (card_level hdiv ω i').symm)
  obtain ⟨q, q0, q1, hbal, hdens, htv⟩ := h n cs ι ι W (levelProd grp k hdiv) (Sum.elim grp grp)
    (act hdiv) hW hdisp hgap hsize (fun g => by convert hgroup g; exact Iff.rfl) (fun x y hxy => hinner x y hxy)
    (fun ω ω' j z hz => by
      cases z with
      | inl u =>
        have : lev hdiv ω u = lev hdiv ω' u := by
          unfold lev; rw [show ω (grp u) = ω' (grp u) from hz]
        simp [act, this]
      | inr v =>
        have : lev hdiv ω v = lev hdiv ω' v := by
          unfold lev; rw [show ω (grp v) = ω' (grp v) from hz]
        simp [act, this])
    hp (fun ω j => by rw [hIn, hOut]; exact hlev ω _ _)
  refine ⟨q, q0, q1, fun ω => ?_, htv, fun ω hω => ?_⟩
  · refine (hdens ω).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      ((levelProd grp k hdiv).weight_nonneg ω))
    have h1 : εs n * (k * ((Fintype.card ι : ℝ) + Fintype.card ι))
        = (2 * k * εs n) * Fintype.card ι := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [hε, ← hθ]
    have := mul_le_mul_of_nonneg_left (le_abs_self (εs n)) (show 0 ≤ 2 * (k : ℝ) by positivity)
    linarith
  choose W' hW' using fun j => hbal ω hω j
  set lv := lev hdiv ω with hlv
  set idx : ZMod k → Fin k := fun i => (ZMod.finEquiv k).symm i with hidx
  have idx_spec : ∀ i, ZMod.finEquiv k (idx i) = i := fun i => (ZMod.finEquiv k).apply_symm_apply i
  set P : ι → ι → ℝ := fun x y => W' (idx (lv x)) x y with hP
  have P0 : ∀ x y, 0 ≤ P x y := fun x y => (hW' _).1 x y
  have supp : ∀ (j : Fin k) x y, W' j x y ≠ 0 → lv x = ZMod.finEquiv k j ∧ lv y = ZMod.finEquiv k j + 1 := by
    intro j x y hxy
    have := (hW' j).2.1 x y hxy
    simpa [act, ← hlv] using this
  have close : ∀ x y, |P x y - (if lv y = lv x + 1 then k * W x y else 0)| ≤ θ * (k * W x y) := by
    intro x y
    have kW : 0 ≤ (k : ℝ) * W x y := mul_nonneg k0.le (hW.nonneg x y)
    split_ifs with hxy
    · have h1 := (hW' (idx (lv x))).2.2.2.2.1 x y (by simp [act, ← hlv, idx_spec])
        (by simp [act, ← hlv, idx_spec, hxy])
      have e : W x y / (1 / (k : ℝ)) = k * W x y := by field_simp
      rw [e] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ kW)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg n0.le _)
    · have : P x y = 0 := by
        by_contra h0
        obtain ⟨h1, h2⟩ := supp _ x y h0
        rw [idx_spec] at h1 h2
        exact hxy h2
      rw [this, sub_zero, abs_zero]
      exact mul_nonneg θ0 kW
  have Pdom : ∀ x y, P x y ≤ (2 * k) * W x y := by
    intro x y
    have kW : 0 ≤ (k : ℝ) * W x y := mul_nonneg k0.le (hW.nonneg x y)
    have h1 := (abs_le.1 (close x y)).2
    have h2 := mul_le_mul_of_nonneg_right cK kW
    split_ifs at h1 <;> linarith
  have Psupp : ∀ x y, P x y ≠ 0 → W x y ≠ 0 := by
    intro x y hxy h0
    have := Pdom x y
    rw [h0, mul_zero] at this
    exact hxy (le_antisymm this (P0 x y))
  have weights : FreeWeights lv ∅ P := by
    refine ⟨P0, fun x y hxy => ?_, fun x _ => ?_, fun y _ => ?_⟩
    · obtain ⟨h1, h2⟩ := supp _ x y hxy
      rw [idx_spec] at h1 h2
      exact ⟨h2, by simp [exits], by simp [entries]⟩
    · exact (hW' (idx (lv x))).2.2.1 x (by simp [act, ← hlv, idx_spec])
    · have e : ∀ x, P x y = W' (idx (lv y - 1)) x y := by
        intro x
        have zero : ∀ j : Fin k, ZMod.finEquiv k j + 1 ≠ lv y → W' j x y = 0 := by
          intro j hj
          by_contra h0
          exact hj (supp j x y h0).2.symm
        by_cases hx : lv x + 1 = lv y
        · have : lv x = lv y - 1 := by rw [← hx]; ring
          simp only [hP, this]
        · have h1 : P x y = 0 := by
            refine zero _ ?_
            rwa [idx_spec]
          rw [h1]
          by_contra h0
          have := supp _ x y (Ne.symm h0)
          rw [idx_spec] at this
          exact hx (by rw [this.1]; ring)
      simp only [e]
      exact (hW' (idx (lv y - 1))).2.2.2.1 y (by simp [act, ← hlv, idx_spec])
  have hDD : (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := Real.rpow_le_rpow_of_exponent_le nR (by linarith)
  refine ⟨P, ⟨hlev ω, hsize.trans hDD, weights, ⟨fun x => ?_, fun y => ?_, fun C hC S T hS hT => ?_⟩,
    fun i => ?_, hdeg, fun x y hxy => Or.inr (hcont x y (Psupp x y hxy))⟩, fun x y => ?_⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)) ((hdisp.row_deg x).trans hDD)
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact Psupp x y hy
  · refine le_trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)) ((hdisp.col_deg y).trans hDD)
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact Psupp x y hx
  · have h1 := localNorm_dom P0 Pdom hW.nonneg (by positivity)
      (hdisp.localNorm C (le_trans (le_max_left _ _) hC) S T hS hT)
    have le : 2 * k * (cd * (n : ℝ) ^ (-a)) ≤ 1 * (n : ℝ) ^ (-(a / 2)) := by
      have h2 := hN1 n (le_trans (le_max_right _ _) hC)
      have e1 : (n : ℝ) ^ (-(a / 2)) = (n : ℝ) ^ (-a) * (n : ℝ) ^ (a / 2) := by
        rw [← Real.rpow_add n0]; congr 1; ring
      rw [one_mul, e1]
      have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg n0.le (-a))
      linarith
    intro f g
    refine (h1 f g).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg hcd.le (Real.rpow_nonneg n0.le _))) le 2)
      (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
  · have gap := (hW' (idx i)).2.2.2.2.2
    rw [hIn, hOut, idx_spec] at gap
    have e1 : levelSet lv i \ exits (∅ : Finset (ι × ι)) = levelSet lv i := by simp [exits]
    have e2 : levelSet lv (i + 1) \ entries (∅ : Finset (ι × ι)) = levelSet lv (i + 1) := by simp [entries]
    rw [e1, e2]
    intro f g
    obtain ⟨m, hm⟩ := gap f g
    refine ⟨m, ?_⟩
    have le : (n : ℝ) ^ (-(B + 1)) ≤ cp * (n : ℝ) ^ (-B) := by
      have e : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
        rw [neg_add, Real.rpow_add n0, Real.rpow_neg_one]
      rw [e, mul_comm cp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg n0.le _)
      rwa [inv_le_iff_one_le_mul₀ n0]
    refine le_trans (mul_le_mul_of_nonneg_right le
      (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))) (hm.trans_eq ?_)
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    have : lv x = i := (mem_filter.1 hx).2
    simp only [hP, this]
  · exact (close x y).trans
      (mul_le_mul_of_nonneg_right εθ (mul_nonneg k0.le (hW.nonneg x y)))

end Realization.OneClass
