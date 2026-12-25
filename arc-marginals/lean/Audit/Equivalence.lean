module

public import Audit.Statement
public import ArcMarginals.Realization.Theorem
public import ArcMarginals.Realization.CubeAdmissible
public import ArcMarginals.Applications.Counting.Cube
public import ArcMarginals.Applications.Products.Undirected
public import ArcMarginals.Blocks.Theorem
public import ArcMarginals.Blocks.Direct.Main

@[expose] public section

/-!
# The statements of `Audit/Statement.lean` are theorems
-/

namespace Statement

open Finset Filter Topology SimpleGraph Realization

private lemma toAdmissible {V : Type} [Fintype V] [DecidableEq V] {a B D : ℝ} {nn : ℕ → ℕ} {n r : ℕ}
    {W : V → V → ℝ} {cls : V → ZMod r} (hW : Admissible a B D nn n W) (hr : 1 ≤ r) (hrD : (r : ℝ) ≤ (n : ℝ) ^ D)
    (hcard : ∀ i j : ZMod r, (univ.filter fun x => cls x = i).card = (univ.filter fun x => cls x = j).card)
    (hstep : ∀ x y, W x y ≠ 0 → cls y = cls x + 1)
    (hgap : ∀ (i : ZMod r) (f g : V → ℝ), ∃ m : ℝ,
      (n : ℝ) ^ (-B) * (∑ x ∈ univ.filter (fun x => cls x = i), (f x - m) ^ 2 +
          ∑ y ∈ univ.filter (fun y => cls y = i + 1), (g y - m) ^ 2) ≤
        ∑ x ∈ univ.filter (fun x => cls x = i), ∑ y ∈ univ.filter (fun y => cls y = i + 1),
          W x y * (f x - g y) ^ 2) :
    Realization.Admissible a B D nn n W r cls :=
  { bisto := ⟨hW.nonneg, hW.row, hW.col⟩, diag := hW.diag, size := hW.size, r_pos := hr, r_le := hrD,
    card_eq := hcard, step := hstep, gap := hgap, floor := hW.floor, localNorm := hW.localNorm }

theorem theorem_holds : Theorem := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨n₀, h⟩ := marginals_of_realization realization a B D ha ha1 hB hD nn
  refine ⟨n₀, fun n hn V _ _ W hW => ?_⟩
  obtain ⟨r, hr, hrD, cls, hcard, hstep, hgap⟩ := hW.classes
  obtain ⟨ν, hν, hm⟩ := h n hn V W r cls
    { bisto := ⟨hW.nonneg, hW.row, hW.col⟩, diag := hW.diag, size := hW.size, r_pos := hr, r_le := hrD,
      card_eq := hcard, step := hstep, gap := hgap, floor := hW.floor, localNorm := hW.localNorm }
  refine ⟨ν, hν.nonneg, hν.sum_one, hν.supp, fun x y => ?_⟩
  rw [← hm x y, sum_filter]
  unfold marg Realization.prob
  exact sum_congr rfl fun σ _ => by congr

theorem hypercubeCorollary_holds : HypercubeCorollary := by
  obtain ⟨n₀, h⟩ := Cube.cube_consequence (marginals_of_realization realization)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨ν, hν, hm⟩ := h n hn
  refine ⟨ν, hν.nonneg, hν.sum_one, fun σ hσ => ⟨(hν.supp σ hσ).1, fun x => ?_⟩, fun x y hxy => ?_⟩
  · by_contra hc
    exact (hν.supp σ hσ).2 x (if_neg hc)
  · have h1 : Cube.cubeW n x y = (n : ℝ)⁻¹ := if_pos hxy
    rw [← h1, ← hm x y, sum_filter]
    unfold marg Realization.prob
    exact sum_congr rfl fun σ _ => by congr

theorem countingTheorem : CountingTheorem := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨n₀, ε, hε, h⟩ := Applications.Counting.card_hamCircuits_ge a B D ha ha1 hB hD nn
  refine ⟨n₀, ε, hε, fun n hn V _ _ W hW S hS => ?_⟩
  obtain ⟨r, hr, hrD, cls, hcard, hstep, hgap⟩ := hW.classes
  refine (h n hn V W r cls (toAdmissible hW hr hrD hcard hstep hgap)).trans ?_
  refine Nat.cast_le.2 (card_le_card fun σ hσ => ?_)
  obtain ⟨h1, h2⟩ := Applications.Counting.mem_hamCircuits.1 hσ
  exact hS σ h1 h2

theorem directedProductCriterion : DirectedProductCriterion := by
  intro b
  obtain ⟨n₀, H⟩ := Applications.Products.product_hamiltonian_iff b
  refine ⟨n₀, fun n hn α _ _ F p h h2 hb hl hs hd hg hc => ?_⟩
  have walk : ∀ i k a a', Walk (F i) k a a' ↔ Applications.Products.Walk (F i) k a a' := by
    intro i k
    induction k with
    | zero => exact fun _ _ => Iff.rfl
    | succ k ih => exact fun a a' => exists_congr fun c => and_congr_right' (ih c a')
  exact H n hn α F p h h2 hb hl (fun i a a' => (hs i a a').imp fun k => (walk i k a a').1)
    (fun i => ⟨fun a k w => hd i a k ((walk i k a a).2 w),
      fun d w => hg i d fun a k v => w a k ((walk i k a a).1 v)⟩) hc

/-- The hypotheses `Admissible` hold for the walk on the hypercube, for every `n ≥ 2`. -/
theorem admissible_cube : ∃ nn : ℕ → ℕ, ∀ n ≥ 2,
    Admissible (1 / 4) 1 1 nn n (Realization.Cube.cubeW n) := by
  refine ⟨Realization.Cube.cubeNN, fun n hn => ?_⟩
  have h := Realization.Cube.cube_admissible hn
  exact { nonneg := h.bisto.nonneg, row := h.bisto.row, col := h.bisto.col, diag := h.diag, size := h.size,
          floor := h.floor,
          classes := ⟨2, h.r_pos, h.r_le, Realization.Cube.cubeCls, h.card_eq, h.step, h.gap⟩,
          localNorm := h.localNorm }

lemma cube_eq (n : ℕ) : cube n = ArcMarginals.Q n := by
  ext x y; rfl

theorem cubeLowerBound : CubeLowerBound := by
  intro ε hε hε1
  obtain ⟨n₀, δ, hδ, h⟩ := Applications.Counting.cube_hamiltonian_cycles
  have h1 : ∀ᶠ n in atTop, δ n < ε / 2 := hδ.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 h1
  obtain ⟨n₂, h2⟩ := exists_nat_ge (2 / ε)
  refine ⟨max n₀ (max n₁ n₂), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn0, hn1, hn2⟩ := hn
  have h3 := (h n hn0).2.1
  have e : H n = (Applications.Counting.hamEdgeSets (ArcMarginals.Q n)).ncard := by
    unfold H; rw [cube_eq]; rfl
  rw [e]
  refine le_trans ?_ h3
  have hδn := h1 n hn1
  set N := 2 ^ n with hN
  have hNε : 2 / ε ≤ (N : ℝ) := by
    refine h2.trans ?_
    exact_mod_cast hn2.trans Nat.lt_two_pow_self.le
  set x : ℝ := (1 - ε) * n / Real.exp 1 with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have h4 : (1 + ε / 2) * x ≤ (1 - δ n) * n / Real.exp 1 := by
    rw [hx, ← mul_div_assoc, ← mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Real.exp_pos _).le
    nlinarith
  have h5 : (2 : ℝ) ≤ (1 + ε / 2) ^ N := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) N)
    have := (div_le_iff₀ hε).1 hNε
    linarith
  have h6 := pow_le_pow_left₀ (mul_nonneg (by linarith) hx0) h4 N
  rw [mul_pow] at h6
  have h7 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hx0 N)
  linarith

theorem productCriterion : ProductCriterion := by
  intro b
  obtain ⟨n₀, h⟩ := Applications.Products.product_isHamiltonian_iff b
  refine ⟨n₀, fun n hn α _ _ G h2 hb hG => ?_⟩
  have e : product G = Applications.Products.piGraph G := by
    ext x y; rfl
  rw [e]
  exact h n hn α G h2 hb hG

theorem blockTheorem_holds : BlockTheorem := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨C₀, h⟩ := Blocks.block_theorem a B D ha ha1 hB hD
  obtain ⟨n₀, ε, -, h⟩ := h nn
  refine ⟨n₀, fun n hn V S _ _ _ _ row col W hW => ?_⟩
  obtain ⟨ν, hν⟩ := h n hn V S row col W
    { nonneg := hW.nonneg, row_sum := hW.row_sum, col_sum := hW.col_sum, support := hW.support, size := hW.size,
      gap := hW.gap, floor := hW.floor, localNorm := hW.localNorm, diag := hW.diag, connected := hW.connected,
      noDirect := hW.noDirect }
  refine ⟨ν, hν.law.nonneg, hν.law.sum_one, hν.law.supp, fun x y => ?_⟩
  rw [← hν.marginal x y, sum_filter]
  unfold marg Realization.prob
  exact sum_congr rfl fun σ _ => by congr

private lemma isChain_iff {V : Type} [Fintype V] [DecidableEq V] (F : Finset (V × V)) (u z : V) :
    IsChain F u z ↔ Blocks.Direct.IsChain F u z :=
  ⟨fun h => ⟨h.start, h.stop, h.path⟩, fun h => ⟨h.start, h.stop, h.path⟩⟩

private lemma imposable_iff {V S : Type} [Fintype V] [DecidableEq V] (row col : V → S) (F : Finset (V × V)) :
    Imposable row col F ↔ Blocks.Direct.Imposable row col F := by
  have e : contractedGraph row col F = Blocks.Direct.contractedGraph row col F := by
    unfold contractedGraph Blocks.Direct.contractedGraph
    simp only [isChain_iff]
  exact ⟨fun h => ⟨h.direct, h.matching, h.acyclic, e ▸ h.connected⟩,
    fun h => ⟨h.direct, h.matching, h.acyclic, e.symm ▸ h.connected⟩⟩

theorem directTheorem_holds : DirectTheorem := by
  intro a a' B D ha ha1 ha' haa hB hD nn
  obtain ⟨n₀, ε, -, h⟩ := Blocks.Direct.direct_theorem a a' B D ha ha1 ha' haa hB hD nn
  refine ⟨n₀, fun n hn V S _ _ _ _ row col W hW => ?_⟩
  have h1 := (h n hn V S row col W
    { nonneg := hW.nonneg, row_sum := hW.row_sum, col_sum := hW.col_sum, support := hW.support, size := hW.size,
      gap := hW.gap, floor := hW.floor, localNorm := hW.localNorm, diag := hW.diag, nonempty := hW.nonempty,
      passages := hW.passages }).1
  have hc : DirectCondition row col W ↔ Blocks.Direct.DirectCondition row col W := by
    unfold DirectCondition Blocks.Direct.DirectCondition
    simp only [imposable_iff]
  have hr : (∃ ν : Equiv.Perm V → ℝ, IsRealization W ν) ↔ Blocks.Direct.Realizable W := by
    constructor
    · rintro ⟨ν, h0, hs, hsupp, hm⟩
      refine ⟨ν, ⟨h0, hs, hsupp⟩, fun x y => ?_⟩
      rw [← hm x y, sum_filter]
      unfold marg Realization.prob
      exact sum_congr rfl fun σ _ => by congr
    · rintro ⟨ν, hlaw, hm⟩
      refine ⟨ν, hlaw.nonneg, hlaw.sum_one, hlaw.supp, fun x y => ?_⟩
      rw [← hm x y, sum_filter]
      unfold marg Realization.prob
      exact sum_congr rfl fun σ _ => by congr
  rw [hr, hc]
  exact h1

end Statement
