module

public import ArcMarginals.Realization.OneClass.Ledger
public import ArcMarginals.Realization.OneClass.Finish

@[expose] public section

/-!
# The chain for one cyclic class

`stepOneClass_of_raw : OneClassRaw → StepOneClass`; `OneClassRaw` is proved in `OneClassMain/Main.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClass

open Finset Filter Topology Realization.Slicing Realization.Reduction

/-- Slicing, then theorem S: a circuit law on the pieces for every level map in the support. -/
theorem level_circuit (hS : StepSystem) (a B D cd M : ℝ) (H₀ : ℕ) (ha : 0 < a) (ha1 : a < 1)
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hcd : 0 < cd) (hM : 1 ≤ M) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ [NeZero k] (nn : ℕ → ℕ), ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (W : ι → ι → ℝ)
      (Γ : SimpleGraph ι) (grp : ι → G) (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g)),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card ι) ≤ (n : ℝ) ^ D →
      (∀ g, (Fintype.card (Mem grp g) : ℝ) ≤ 3 * k * Real.log n) →
      (∀ x y, W x y ≠ 0 → grp x ≠ grp y) →
      (∀ x, (Nat.card {y // Γ.Adj x y} : ℝ) ≤ (n : ℝ) ^ (D + 1)) →
      (∀ x y, W x y ≠ 0 → Γ.Adj x y) →
      (∀ x y, W x y ≠ 0 → (n : ℝ) ^ (-D) / 2 ≤ W x y) →
      ∃ q : (levelProd grp k hdiv).Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ ω, q ω ≤ Real.exp (ε n * Fintype.card ι) * (levelProd grp k hdiv).weight ω) ∧
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset G) (E : (levelProd grp k hdiv).Outcome → Prop),
          (F.card : ℝ) ≤ (n : ℝ) ^ e → (∀ ω ω', (∀ g ∈ F, ω g = ω' g) → (E ω ↔ E ω')) →
          |prob q E - (levelProd grp k hdiv).prob E| ≤ (n : ℝ) ^ (-L)) ∧
        ∀ ω, q ω ≠ 0 → ∃ P : ι → ι → ℝ,
          (∀ x y, |P x y - (if lev hdiv ω y = lev hdiv ω x + 1 then k * W x y else 0)|
            ≤ ε n * (k * W x y)) ∧
          ∃ ν, PieceLaw P (ε n) (4 * (n : ℝ) ^ (-M)) ν := by
  classical
  obtain ⟨k₀, cD, sx, sx0, hS⟩ := hS (a / 2) (B + 1) (D + 1) 1 M H₀ (by linarith) (by linarith)
    (by linarith) (by linarith) one_pos (by linarith)
  refine ⟨max k₀ 1, fun k hk _ nn => ?_⟩
  obtain ⟨nn', εL, hεL, nv, nL, hL⟩ := level_system a B D cd ha ha1 hB hD hcd k nn
  obtain ⟨εS, hεS, Lm, nm, nS, hS⟩ := hS k (le_trans (le_max_left _ _) hk) nn'
  set t : ℕ → ℝ := fun n => (n : ℝ) ^ (-M) * ((D + 1) * Real.log n) with ht
  set ε : ℕ → ℝ := fun n => |εL n| + 3 * |εS n| + |t n| with hε
  have htt : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-M) * Real.log x) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (show 0 < M by linarith)).tendsto_div_nhds_zero
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [Real.rpow_neg hx, div_eq_inv_mul]
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D + 1)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [ht, Function.comp]; ring
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := (hεL.abs.add (hεS.abs.const_mul 3)).add htt.abs
    simpa [hε] using this
  have hev : ∀ᶠ n : ℕ in atTop, nL ≤ n ∧ nS ≤ n ∧ 4 ≤ n ∧ |εL n| ≤ 1 / 2 ∧ |εS n| ≤ 1 := by
    have a1 : ∀ᶠ n : ℕ in atTop, |εL n| ≤ 1 / 2 :=
      (show Tendsto (fun n => |εL n|) atTop (𝓝 0) by simpa using hεL.abs).eventually_le_const
        (by norm_num)
    have a2 : ∀ᶠ n : ℕ in atTop, |εS n| ≤ 1 :=
      (show Tendsto (fun n => |εS n|) atTop (𝓝 0) by simpa using hεS.abs).eventually_le_const one_pos
    filter_upwards [eventually_ge_atTop nL, eventually_ge_atTop nS, eventually_ge_atTop 4, a1, a2]
      with n b1 b2 b3 b4 b5
    exact ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨ε, hεt, nv, N, fun n hn ι G _ _ _ _ W Γ grp hdiv hW hdisp hgap hsize hgrp hinner hdeg hcont
    hfloor => ?_⟩
  obtain ⟨cL, cS, c4, eL, eS⟩ := hN n hn
  have nR : (4 : ℝ) ≤ n := by exact_mod_cast c4
  have n0 : (0 : ℝ) < n := by linarith
  have εge : |εL n| ≤ ε n := by
    simp only [hε]; linarith [abs_nonneg (εS n), abs_nonneg (t n)]
  obtain ⟨q, q0, q1, dens, tv, hsys⟩ := hL n cL ι G W Γ grp hdiv hW hdisp hgap hsize hgrp hinner hdeg hcont
  refine ⟨q, q0, q1, fun ω => (dens ω).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    ((levelProd grp k hdiv).weight_nonneg ω)), tv, fun ω hω => ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans εge) (Nat.cast_nonneg _)
  obtain ⟨P, sys, close⟩ := hsys ω hω
  have kW : ∀ x y, 0 ≤ (k : ℝ) * W x y := fun x y => mul_nonneg (Nat.cast_nonneg _) (hW.nonneg x y)
  refine ⟨P, fun x y => (close x y).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans εge) (kW x y)),
    ?_⟩
  have P0 := sys.weights.nonneg
  have P1 : ∀ x y, P x y ≤ 1 := fun x y =>
    (single_le_sum (f := fun y => P x y) (fun y _ => P0 x y) (mem_univ y)).trans_eq
      (sys.weights.row x (by simp [exits]))
  set f : ℝ := (n : ℝ) ^ (-(D + 1)) with hf
  have f0 : 0 < f := Real.rpow_pos_of_pos n0 _
  have f1 : f ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have logf : -Real.log f = (D + 1) * Real.log n := by
    rw [hf, Real.log_rpow n0]; ring
  have floor : ∀ x y, P x y ≠ 0 → f ≤ P x y := by
    intro x y hxy
    have h := close x y
    rw [if_pos (sys.weights.supp x y hxy).1] at h
    have W0 : W x y ≠ 0 := by
      intro z
      rw [z, mul_zero, mul_zero, sub_zero] at h
      exact hxy (abs_nonpos_iff.1 h)
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have h1 := (abs_le.1 h).1
    have h2 : εL n * (k * W x y) ≤ 1 / 2 * (k * W x y) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans eL) (kW x y)
    have h3 : W x y ≤ k * W x y := le_mul_of_one_le_left (hW.nonneg x y) k1
    have h4 := hfloor x y W0
    have h5 : f ≤ (n : ℝ) ^ (-D) / 4 := by
      have e : f = (n : ℝ) ^ (-D) * (n : ℝ)⁻¹ := by
        rw [hf, neg_add, Real.rpow_add n0, Real.rpow_neg_one]
      rw [e, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) nR) (Real.rpow_nonneg n0.le _)
    linarith
  obtain ⟨Ω, _, q', R, Ps, μ, J, H, q'0, q'1, hit, hω'⟩ := hS n cS ι (lev hdiv ω) P Γ sys
  have o : ∀ ω', q' ω' ≠ 0 → Outcome (R ω') P (Ps ω') n M sx |εS n| (μ ω') (J ω') (H ω') := by
    intro ω' h
    obtain ⟨-, -, touched, -, free, close', prod, -, rep, circ⟩ := hω' ω' h
    have le : εS n ≤ |εS n| := le_abs_self _
    refine ⟨?_, free.nonneg, fun x y hx hy => (close' x y hx hy).trans
      (mul_le_mul_of_nonneg_right le (P0 x y)), ?_, ?_, circ⟩
    · exact le_trans (Nat.cast_le.2 (card_le_card subset_union_left)) touched
    · refine ⟨prod.nonneg, prod.sum_one, prod.supp, fun x hx y => (prod.marginal x hx y).trans
        (mul_le_mul_of_nonneg_right le (free.nonneg x y)), fun g => (prod.density g).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith) (Nat.cast_nonneg _))) (prod_nonneg fun _ _ => free.nonneg _ _)
    · exact ⟨rep.nonneg, rep.initial, rep.supp, fun g => (rep.density g).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le
          (Nat.cast_nonneg _))) (prod.nonneg g)), rep.touched⟩
  obtain ⟨ν, hν⟩ := system_law (n := n) (M := M) (sx := sx) (εn := |εS n|) (f := f) (by omega)
    (by linarith) sx0.le (abs_nonneg _) eS P0 P1 f0 f1 floor q'0 q'1 hit o
  have ηle : 3 * |εS n| + (n : ℝ) ^ (-M) * (-Real.log f) ≤ ε n := by
    rw [logf]
    have := le_abs_self (t n)
    simp only [hε, ht] at this ⊢
    linarith [abs_nonneg (εL n)]
  refine ⟨ν, hν.law, fun u v => (hν.marginal u v).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right ηle (P0 u v)) _), fun σ => (hν.density σ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (by linarith) (Nat.cast_nonneg _))) (prod_nonneg fun _ _ => P0 _ _)

/-! ## The remaining statement -/

/-- The arcs of `σ` carry energy at most `C Q` on the slow space of the walk of `W`. -/
def SlowEnergy {V : Type} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (C : ℝ) (σ : Equiv.Perm V) : Prop :=
  ∀ s ∈ slowSpace (placeWalk W) (1 / 2),
    ∑ x, (s (Sum.inl x) - s (Sum.inr (σ x))) ^ 2 ≤ C * Q1 W s

/-- The law of the circuit on the vertices, before the final conditioning. -/
def OneClassRaw : Prop :=
  StepSlicing → StepSystem →
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C : ℝ, 0 ≤ C ∧ ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (W : V → V → ℝ) (cls : V → ZMod 1),
      Admissible a B D nn n W 1 cls → ∃ π : Equiv.Perm V → ℝ, CircuitLaw W π ∧
        (∀ σ, π σ ≤ Real.exp (Fintype.card V + ε n * Fintype.card V) * weight W σ) ∧
        (∀ x y, |marg π x y - W x y| ≤ ε n * W x y) ∧
        prob π (fun σ => ¬ SlowEnergy W C σ) ≤ (n : ℝ) ^ (-(D + 1))

theorem stepOneClass_of_raw (hraw : OneClassRaw) : StepOneClass := by
  intro hSlice hSys a B D ha ha1 hB hD
  obtain ⟨C, C0, h⟩ := hraw hSlice hSys a B D ha ha1 hB hD
  refine ⟨max (2 * C) 8, fun nn => ?_⟩
  obtain ⟨n0, ε, hε, h⟩ := h nn
  set ε' : ℕ → ℝ := fun n => 2 * |ε n| + 4 * (n : ℝ)⁻¹ + 2 * (n : ℝ) ^ (-(D + 1)) with hε'
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(D + 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < D + 1 by linarith)).comp tendsto_natCast_atTop_atTop
  have hε't : Tendsto ε' atTop (𝓝 0) := by
    have := ((hε.abs.const_mul 2).add (hinv.const_mul 4)).add (hpow.const_mul 2)
    simpa [hε'] using this
  refine ⟨max n0 2, ε', hε't, fun n hn V _ _ W cls hW => ?_⟩
  have n2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have nR : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have n0' : (0 : ℝ) < n := by linarith
  have εge : |ε n| ≤ ε' n := by
    have : 0 ≤ (n : ℝ) ^ (-(D + 1)) := Real.rpow_nonneg n0'.le _
    have : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 n0'.le
    simp only [hε']; linarith [abs_nonneg (ε n)]
  rcases isEmpty_or_nonempty V with hV | hV
  · have one : Fintype.card (Equiv.Perm V) = 1 := by
      rw [Fintype.card_perm, Fintype.card_eq_zero]; rfl
    refine ⟨fun _ => 1, ⟨⟨fun _ => zero_le_one, ?_, fun σ _ => ⟨fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩⟩, fun σ _ i f g => ?_, fun x => isEmptyElim x, fun σ => ?_⟩⟩
    · rw [sum_const, card_univ, one, one_smul]
    · have e : classOf cls i = ∅ := Finset.eq_empty_of_isEmpty _
      rw [e, sum_empty, sum_empty, mul_zero]
    · have e : weight W σ = 1 := by
        unfold weight
        rw [Finset.eq_empty_of_isEmpty (univ : Finset V), prod_empty]
      rw [e, Fintype.card_eq_zero]
      simp
  obtain ⟨π, law, dens, marg_close, rare⟩ := h n (le_trans (le_max_left _ _) hn) V W cls hW
  have hW2 : Bistochastic₂ W := ⟨hW.bisto.nonneg, hW.bisto.row, hW.bisto.col⟩
  have W0 := hW.bisto.nonneg
  have weight0 : ∀ σ, 0 ≤ weight W σ := fun σ => prod_nonneg fun _ _ => W0 _ _
  have rare' : prob π (fun σ => ¬ Thin cls W (max (2 * C) 8) σ) ≤ (n : ℝ) ^ (-(D + 1)) := by
    refine le_trans ?_ rare
    unfold prob
    refine sum_le_sum fun σ _ => ?_
    by_cases c : SlowEnergy W C σ
    · have t : Thin cls W (max (2 * C) 8) σ := by
        intro i f g
        have e : classOf cls i = univ := filter_true_of_mem fun x _ => Subsingleton.elim _ _
        rw [e]
        exact thin_of_slow hW2 σ C0 c f g
      rw [if_neg (not_not_intro t), if_neg (not_not_intro c)]
    · rw [if_pos c]
      split_ifs <;> first | exact le_rfl | exact law.nonneg σ
  have η0 : 0 ≤ (n : ℝ) ^ (-(D + 1)) := Real.rpow_nonneg n0'.le _
  have eη : (n : ℝ) ^ (-(D + 1)) = (n : ℝ)⁻¹ * (n : ℝ) ^ (-D) := by
    rw [neg_add, Real.rpow_add n0', Real.rpow_neg_one, mul_comm]
  have η2 : (n : ℝ) ^ (-(D + 1)) ≤ 1 / 2 := by
    rw [eη, one_div]
    have h1 : (n : ℝ) ^ (-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    refine (mul_le_of_le_one_right (inv_nonneg.2 n0'.le) h1).trans (inv_anti₀ (by norm_num) nR)
  obtain ⟨π', h'⟩ := approx_of_rare (cls := cls) (C := max (2 * C) 8) (ε := |ε n|) (δ := (n : ℝ)⁻¹)
    (η := (n : ℝ) ^ (-(D + 1))) (fl := (n : ℝ) ^ (-D)) hW2 law (abs_nonneg _) (inv_nonneg.2 n0'.le)
    (fun σ => (dens σ).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)) _)) (weight0 σ)))
    (fun x y => (marg_close x y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (W0 x y)))
    hW.floor rare' η0 η2 eη.le
  exact ⟨π', h'⟩

/-- The realization theorem, from the assembly of theorem S and `OneClassRaw`. -/
theorem realization_of_system_and_raw (hSys : StepSystemAssembly) (hraw : OneClassRaw) :
    RealizationTheorem :=
  realization_of_system_and_oneClass hSys (stepOneClass_of_raw hraw)

end Realization.OneClass
