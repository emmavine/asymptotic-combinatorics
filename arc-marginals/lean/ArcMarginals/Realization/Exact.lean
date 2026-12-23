module

public import ArcMarginals.Realization.Statement

@[expose] public section

/-!
# From approximate to exact marginals

`realization_of_approximate : ApproximateTheorem → RealizationTheorem`.
-/

set_option linter.unusedSectionVars false

namespace Realization

open Finset Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The convexity lemma -/

/-- Matrices `U` with the same support as `W` and `|U - W| ≤ δ W`. -/
structure Nbhd (W U : V → V → ℝ) (δ : ℝ) : Prop where
  bisto : Bistochastic U
  close : ∀ x y, |U x y - W x y| ≤ δ * W x y

lemma Nbhd.lower {W U : V → V → ℝ} {δ : ℝ} (h : Nbhd W U δ) (x y : V) : (1 - δ) * W x y ≤ U x y := by
  have := (abs_le.1 (h.close x y)).1; linarith

lemma Nbhd.upper {W U : V → V → ℝ} {δ : ℝ} (h : Nbhd W U δ) (x y : V) : U x y ≤ (1 + δ) * W x y := by
  have := (abs_le.1 (h.close x y)).2; linarith

lemma Nbhd.ne_iff {W U : V → V → ℝ} {δ : ℝ} (h : Nbhd W U δ) (hW : ∀ x y, 0 ≤ W x y) (hδ : δ < 1)
    (x y : V) : U x y ≠ 0 ↔ W x y ≠ 0 := by
  constructor
  · intro hU h0
    have := h.upper x y
    rw [h0, mul_zero] at this
    exact hU (le_antisymm this (h.bisto.nonneg x y))
  · intro hW0
    have : 0 < (1 - δ) * W x y := mul_pos (by linarith) (lt_of_le_of_ne (hW x y) (Ne.symm hW0))
    exact (this.trans_le (h.lower x y)).ne'

/-- The marginal map, linear in the law. -/
def margL : (Equiv.Perm V → ℝ) →ₗ[ℝ] (V → V → ℝ) where
  toFun ν x y := ∑ σ, if σ x = y then ν σ else 0
  map_add' ν μ := by
    funext x y
    simp only [Pi.add_apply]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by split_ifs <;> simp
  map_smul' c ν := by
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sum]
    exact sum_congr rfl fun σ _ => by split_ifs <;> simp

lemma margL_apply (ν : Equiv.Perm V → ℝ) (x y : V) : margL ν x y = marg ν x y := by
  show (∑ σ, if σ x = y then ν σ else 0) = _
  unfold marg prob
  exact sum_congr rfl fun σ _ => by split_ifs <;> rfl

lemma marg_row {ν : Equiv.Perm V → ℝ} (h : ∑ σ, ν σ = 1) (x : V) : ∑ y, margL ν x y = 1 := by
  show ∑ y, (∑ σ : Equiv.Perm V, if σ x = y then ν σ else 0) = 1
  rw [sum_comm]
  simpa using h

lemma marg_col {ν : Equiv.Perm V → ℝ} (h : ∑ σ, ν σ = 1) (y : V) : ∑ x, margL ν x y = 1 := by
  show ∑ x, (∑ σ : Equiv.Perm V, if σ x = y then ν σ else 0) = 1
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) h
  rw [sum_eq_single (σ.symm y)]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun hc => hb (by rw [← hc, Equiv.symm_apply_apply])
  · simp

/-- If every matrix near `W` is approximately realized by a law of `good` circuits, then `W`
is exactly the marginal matrix of a law in the closed convex hull of these laws. -/
theorem convex_exact (W : V → V → ℝ) (hW : Bistochastic W) (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hε : 0 ≤ ε)
    (hεδ : ε * (1 + δ) < δ) (P : Set (Equiv.Perm V → ℝ)) (hP : P ⊆ stdSimplex ℝ (Equiv.Perm V))
    (happ : ∀ U, Nbhd W U δ → ∃ π ∈ P, (∀ x y, |marg π x y - U x y| ≤ ε * U x y) ∧
      ∀ x y, U x y = 0 → marg π x y = 0) :
    ∃ ν ∈ closure (convexHull ℝ P), ∀ x y, marg ν x y = W x y := by
  have hsub : closure (convexHull ℝ P) ⊆ stdSimplex ℝ (Equiv.Perm V) :=
    closure_minimal (convexHull_min hP (convex_stdSimplex ℝ _)) (isClosed_stdSimplex ℝ _)
  have hcpt : IsCompact (closure (convexHull ℝ P)) :=
    (isCompact_stdSimplex ℝ _).of_isClosed_subset isClosed_closure hsub
  set K : Set (V → V → ℝ) := margL '' closure (convexHull ℝ P) with hK
  have hMc : Continuous (margL (V := V)) := LinearMap.continuous_of_finiteDimensional _
  suffices W ∈ K by
    obtain ⟨ν, hν, h⟩ := this
    exact ⟨ν, hν, fun x y => by rw [← margL_apply, h]⟩
  by_contra hWK
  have hKconv : Convex ℝ K := ((convex_convexHull ℝ P).closure).linear_image margL
  have hKclosed : IsClosed K := (hcpt.image hMc).isClosed
  obtain ⟨Λ, u, hΛW, hΛK⟩ := geometric_hahn_banach_point_closed hKconv hKclosed hWK
  -- the directions: supported on `W`, zero row and column sums, relative size at most one
  set Z : Set (V → V → ℝ) := {F | (∀ x, ∑ y, F x y = 0) ∧ (∀ y, ∑ x, F x y = 0) ∧
    ∀ x y, |F x y| ≤ W x y} with hZ
  have hZ0 : (0 : V → V → ℝ) ∈ Z := ⟨by simp, by simp, fun x y => by simpa using hW.nonneg x y⟩
  have hZc : IsCompact Z := by
    have hbox : IsCompact (Set.pi Set.univ fun x => Set.pi Set.univ fun y => Set.Icc (-W x y) (W x y)) :=
      isCompact_univ_pi fun x => isCompact_univ_pi fun y => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ fun F hF x _ y _ => abs_le.1 (hF.2.2 x y)
    have e : Z = (⋂ x, {F : V → V → ℝ | ∑ y, F x y = 0}) ∩ (⋂ y, {F | ∑ x, F x y = 0}) ∩
        ⋂ x, ⋂ y, {F | |F x y| ≤ W x y} := by
      ext F; simp [hZ, and_assoc]
    rw [e]
    have hc : ∀ x y : V, Continuous fun F : V → V → ℝ => F x y := fun x y =>
      (continuous_apply y).comp (continuous_apply x)
    refine (IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun y => ?_)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le (hc x y).abs continuous_const)
    · exact isClosed_eq (continuous_finsetSum _ fun y _ => hc x y) continuous_const
    · exact isClosed_eq (continuous_finsetSum _ fun x _ => hc x y) continuous_const
  obtain ⟨F, hF, hmin⟩ := hZc.exists_isMinOn ⟨0, hZ0⟩ Λ.continuous.continuousOn
  set s : ℝ := -Λ F with hs
  have hs0 : 0 ≤ s := by
    have : Λ F ≤ Λ 0 := hmin hZ0
    rw [map_zero] at this
    linarith
  -- the dual norm bounds `Λ` on `Z`
  have hdual : ∀ G : V → V → ℝ, ∀ c : ℝ, 0 ≤ c → (∀ x, ∑ y, G x y = 0) → (∀ y, ∑ x, G x y = 0) →
      (∀ x y, |G x y| ≤ c * W x y) → Λ G ≤ c * s := by
    intro G c hc h1 h2 h3
    rcases hc.eq_or_lt with rfl | hc'
    · have : G = 0 := by
        funext x y
        simpa using abs_nonpos_iff.1 (by simpa using h3 x y)
      simp [this]
    have hmem : (-c⁻¹) • G ∈ Z := by
      refine ⟨fun x => ?_, fun y => ?_, fun x y => ?_⟩
      · simp [← mul_sum, h1 x]
      · simp [← mul_sum, h2 y]
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hc']
        rw [inv_mul_le_iff₀ hc']
        exact h3 x y
    have : Λ F ≤ Λ ((-c⁻¹) • G) := hmin hmem
    rw [map_smul, smul_eq_mul, neg_mul] at this
    have h4 : c⁻¹ * Λ G ≤ s := by rw [hs]; linarith
    rwa [inv_mul_le_iff₀ hc'] at h4
  set U : V → V → ℝ := W + δ • F with hU
  have hUapp : ∀ x y, U x y = W x y + δ * F x y := fun x y => by simp [hU]
  have hFW : ∀ x y, |δ * F x y| ≤ δ * W x y := fun x y => by
    rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (hF.2.2 x y) hδ
  have hNb : Nbhd W U δ := by
    refine ⟨⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩, fun x y => ?_⟩
    · rw [hUapp]
      have h1 := (abs_le.1 (hFW x y)).1
      have h2 := mul_le_mul_of_nonneg_right hδ1.le (hW.nonneg x y)
      linarith
    · simp only [hUapp, sum_add_distrib, ← mul_sum, hF.1, hW.row, mul_zero, add_zero]
    · simp only [hUapp, sum_add_distrib, ← mul_sum, hF.2.1, hW.col, mul_zero, add_zero]
    · rw [hUapp, add_sub_cancel_left]; exact hFW x y
  obtain ⟨π, hπ, hm, hm0⟩ := happ U hNb
  have hπ1 : ∑ σ, π σ = 1 := (hP hπ).2
  set G : V → V → ℝ := margL π - U with hG
  have hGapp : ∀ x y, G x y = marg π x y - U x y := fun x y => by simp [hG, margL_apply]
  have hG1 : Λ G ≤ ε * (1 + δ) * s := by
    refine hdual G _ (by positivity) (fun x => ?_) (fun y => ?_) fun x y => ?_
    · simp only [hG, Pi.sub_apply, sum_sub_distrib, marg_row hπ1, hNb.bisto.row, sub_self]
    · simp only [hG, Pi.sub_apply, sum_sub_distrib, marg_col hπ1, hNb.bisto.col, sub_self]
    · rw [hGapp]
      refine (hm x y).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hNb.upper x y) hε
  have hsplit : margL π = W + δ • F + G := by rw [hG, ← hU]; abel
  have hmemK : margL π ∈ K := ⟨π, subset_closure (subset_convexHull ℝ P hπ), rfl⟩
  have h1 : Λ W < Λ (margL π) := hΛW.trans (hΛK _ hmemK)
  rw [hsplit, map_add, map_add, map_smul, smul_eq_mul] at h1
  have h2 : δ * Λ F = -(δ * s) := by rw [hs]; ring
  have h3 : ε * (1 + δ) * s ≤ δ * s := mul_le_mul_of_nonneg_right hεδ.le hs0
  linarith

/-! ## The theorem -/

/-- Admissibility of the matrices near `W`: exponents `(a/2, B+1, D+1)` and a threshold function that depends
on `a` and `nn` only. -/
theorem admissible_nbhd {a B D δ : ℝ} {nn : ℕ → ℕ} {n r N : ℕ} {W U : V → V → ℝ} {cls : V → ZMod r}
    (hn : 2 ≤ n) (ha : 0 < a) (hN : (3 / 2 : ℝ) ≤ (N : ℝ) ^ (a / 2)) (hN0 : 1 ≤ N)
    (hW : Admissible a B D nn n W r cls) (hU : Nbhd W U δ) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    Admissible (a / 2) (B + 1) (D + 1) (fun C => max (nn C) N) n U r cls := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hW0 := hW.bisto.nonneg
  have hsupp := hU.ne_iff hW0 (by linarith)
  have hpow : (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- losing one power of `n` pays for a factor `1/2`
  have hhalf : ∀ e : ℝ, (n : ℝ) ^ (-(e + 1)) ≤ 1 / 2 * (n : ℝ) ^ (-e) := fun e => by
    rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hn2)
      (Real.rpow_nonneg hn0.le _)
  have hUlow : ∀ x y, 1 / 2 * W x y ≤ U x y := fun x y =>
    (mul_le_mul_of_nonneg_right (by linarith) (hW0 x y)).trans (hU.lower x y)
  refine
    { bisto := hU.bisto, diag := ?_, size := hW.size.trans hpow, r_pos := hW.r_pos,
      r_le := hW.r_le.trans hpow, card_eq := hW.card_eq,
      step := fun x y h => hW.step x y ((hsupp x y).1 h), gap := ?_, floor := ?_, localNorm := ?_ }
  · intro x
    by_contra h
    exact (hsupp x x).1 h (hW.diag x)
  · intro i f g
    obtain ⟨m, hm⟩ := hW.gap i f g
    refine ⟨m, ?_⟩
    set S := ∑ x ∈ classOf cls i, (f x - m) ^ 2 + ∑ y ∈ classOf cls (i + 1), (g y - m) ^ 2 with hS
    have hS0 : 0 ≤ S := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    calc (n : ℝ) ^ (-(B + 1)) * S ≤ (1 / 2 * (n : ℝ) ^ (-B)) * S :=
          mul_le_mul_of_nonneg_right (hhalf B) hS0
      _ = 1 / 2 * ((n : ℝ) ^ (-B) * S) := by ring
      _ ≤ 1 / 2 * ∑ x ∈ classOf cls i, ∑ y ∈ classOf cls (i + 1), W x y * (f x - g y) ^ 2 :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ ≤ _ := by
          simp only [mul_sum]
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hUlow x y) (sq_nonneg _)
  · intro x y h
    have h1 := hW.floor x y ((hsupp x y).1 h)
    exact (hhalf D).trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (hUlow x y))
  · intro C hC S T hS hT f g
    have h1 := hW.localNorm C ((le_max_left _ _).trans hC) S T hS hT (fun x => |f x|) (fun y => |g y|)
    simp only [sq_abs] at h1
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hC
    have h32 : (3 / 2 : ℝ) ≤ (n : ℝ) ^ (a / 2) :=
      hN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hNn (by linarith))
    have hb : (3 / 2) * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2)) := by
      have e : (n : ℝ) ^ (-(a / 2)) = (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (-a) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hn0.le _)
    set X := ∑ x ∈ S, ∑ y ∈ T, W x y * |f x| * |g y| with hX
    have hX0 : 0 ≤ X := sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hW0 x y) (abs_nonneg _)) (abs_nonneg _)
    have habs : |∑ x ∈ S, ∑ y ∈ T, U x y * f x * g y| ≤ (3 / 2) * X := by
      rw [hX]
      simp only [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hU.bisto.nonneg x y)]
      have h2 : U x y ≤ 3 / 2 * W x y :=
        (hU.upper x y).trans (mul_le_mul_of_nonneg_right (by linarith) (hW0 x y))
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg (f x)))
        (abs_nonneg (g y))
      exact h3.trans_eq (by ring)
    have hFG : 0 ≤ (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2 :=
      mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    calc (∑ x ∈ S, ∑ y ∈ T, U x y * f x * g y) ^ 2 ≤ ((3 / 2) * X) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (3 / 2) ^ 2 * X ^ 2 := by ring
      _ ≤ (3 / 2) ^ 2 * (((n : ℝ) ^ (-a)) ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = ((3 / 2) * (n : ℝ) ^ (-a)) ^ 2 * ((∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2) := by ring
      _ ≤ ((n : ℝ) ^ (-(a / 2))) ^ 2 * ((∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hn0.le _)) hb 2) hFG
      _ = _ := by ring

/-- The approximate theorem implies the realization theorem. -/
theorem realization_of_approximate (h : ApproximateTheorem) : RealizationTheorem := by
  intro a B D ha ha1 hB hD
  obtain ⟨C₁, h⟩ := h (a / 2) (B + 1) (D + 1) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨2 * max C₁ 0, fun nn => ?_⟩
  -- a threshold that depends on `a` only
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (3 / 2 : ℝ) ≤ (n : ℝ) ^ (a / 2) :=
    eventually_atTop.1 (((tendsto_rpow_atTop (by linarith : 0 < a / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)
  obtain ⟨n₁, ε, hε, h⟩ := h (fun C => max (nn C) (max N 1))
  set δ : ℕ → ℝ := fun n => 3 * |ε n| + 1 / n with hδ
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have := (hε.abs.const_mul 3).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [hδ] using this
  have hε' : Tendsto (fun n => |ε n| + δ n) atTop (𝓝 0) := by
    simpa using hε.abs.add hδlim
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ∀ n ≥ n₂, δ n ≤ 1 / 2 :=
    eventually_atTop.1 (hδlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max n₁ (max n₂ 2), fun n => |ε n| + δ n, hε', fun n hn V _ _ W r cls hW => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have h2n : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ0 : 0 ≤ δ n := by positivity
  have hδ2 : δ n ≤ 1 / 2 := hn₂ n hn2
  have hεδ : |ε n| * (1 + δ n) < δ n := by
    have h1 : |ε n| * (1 + δ n) ≤ |ε n| * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : (0 : ℝ) < 1 / n := by positivity
    have h3 := abs_nonneg (ε n)
    have h4 : δ n = 3 * |ε n| + 1 / n := rfl
    linarith
  set N₀ : ℝ := (Fintype.card V : ℝ) with hN₀
  have hN₀0 : 0 ≤ N₀ := Nat.cast_nonneg _
  have hW0 := hW.bisto.nonneg
  set C : ℝ := 2 * max C₁ 0 with hC
  set c : Equiv.Perm V → ℝ := fun σ => Real.exp (N₀ + (|ε n| + δ n) * N₀) * weight W σ with hc
  -- the properties of the approximate laws that pass to mixtures and limits
  set Good : Equiv.Perm V → Prop := fun σ => IsCircuit σ ∧ OnSupport W σ ∧ Thin cls W C σ with hGood
  set P : Set (Equiv.Perm V → ℝ) :=
    {π | π ∈ stdSimplex ℝ (Equiv.Perm V) ∧ (∀ σ, ¬ Good σ → π σ = 0) ∧ ∀ σ, π σ ≤ c σ} with hP
  have happ : ∀ U, Nbhd W U (δ n) → ∃ π ∈ P, (∀ x y, |marg π x y - U x y| ≤ |ε n| * U x y) ∧
      ∀ x y, U x y = 0 → marg π x y = 0 := by
    intro U hU
    have hUadm := admissible_nbhd h2n ha
      (hN (max N 1) (le_max_left _ _)) (le_max_right _ _) hW hU hδ0 hδ2
    obtain ⟨π, hπ⟩ := h n hn1 V U r cls hUadm
    have hsupp := hU.ne_iff hW0 (by linarith)
    refine ⟨π, ⟨⟨hπ.law.nonneg, hπ.law.sum_one⟩, fun σ hσ => ?_, fun σ => ?_⟩, fun x y => ?_,
      fun x y h0 => ?_⟩
    · by_contra h0
      obtain ⟨h1, h2⟩ := hπ.law.supp σ h0
      refine hσ ⟨h1, fun x => (hsupp x _).1 (h2 x), fun i f g => ?_⟩
      have h3 := hπ.thin σ h0 i f g
      set X := ∑ x ∈ classOf cls i, ∑ y, W x y * (f x - g y) ^ 2 with hX
      have hX0 : 0 ≤ X := sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hW0 x y) (sq_nonneg _)
      have h4 : ∑ x ∈ classOf cls i, ∑ y, U x y * (f x - g y) ^ 2 ≤ 2 * X := by
        rw [hX]
        simp only [mul_sum]
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((hU.upper x y).trans (mul_le_mul_of_nonneg_right (by linarith) (hW0 x y))) (sq_nonneg _)
      have h5 : 0 ≤ ∑ x ∈ classOf cls i, ∑ y, U x y * (f x - g y) ^ 2 :=
        sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hU.bisto.nonneg x y) (sq_nonneg _)
      calc _ ≤ C₁ * ∑ x ∈ classOf cls i, ∑ y, U x y * (f x - g y) ^ 2 := h3
        _ ≤ max C₁ 0 * ∑ x ∈ classOf cls i, ∑ y, U x y * (f x - g y) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h5
        _ ≤ max C₁ 0 * (2 * X) := mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
        _ = C * X := by rw [hC]; ring
    · have h1 := hπ.density σ
      have hwU : weight U σ ≤ Real.exp (δ n * N₀) * weight W σ := by
        have h2 : weight U σ ≤ ∏ x, ((1 + δ n) * W x (σ x)) :=
          Finset.prod_le_prod₀ (fun x _ => hU.bisto.nonneg _ _) fun x _ => hU.upper _ _
        refine h2.trans ?_
        rw [prod_mul_distrib, prod_const, card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x _ => hW0 _ _)
        rw [mul_comm, hN₀, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (δ n)]) _
      refine h1.trans ?_
      refine (mul_le_mul_of_nonneg_left hwU (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (prod_nonneg fun x _ => hW0 _ _)
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self (ε n)) hN₀0
      rw [← hN₀, add_mul]
      linarith
    · exact (hπ.marginal x y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hU.bisto.nonneg x y))
    · have h1 := hπ.marginal x y
      rw [h0, mul_zero, sub_zero] at h1
      exact abs_nonpos_iff.1 h1
  obtain ⟨ν, hν, hmarg⟩ := convex_exact W hW.bisto (δ n) |ε n| hδ0 (by linarith) (abs_nonneg _) hεδ P
    (fun π hπ => hπ.1) happ
  have hPc : ν ∈ P := by
    have hclosed : IsClosed P := by
      have e : P = stdSimplex ℝ (Equiv.Perm V) ∩ ((⋂ σ, ⋂ _ : ¬ Good σ, {π | π σ = 0}) ∩
          ⋂ σ, {π | π σ ≤ c σ}) := by
        ext π
        simp only [hP, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      rw [e]
      exact (isClosed_stdSimplex ℝ _).inter
        ((isClosed_iInter fun σ => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply σ) continuous_const).inter
          (isClosed_iInter fun σ => isClosed_le (continuous_apply σ) continuous_const))
    have hconv : Convex ℝ P := by
      intro π hπ π' hπ' s t hs ht hst
      refine ⟨convex_stdSimplex ℝ _ hπ.1 hπ'.1 hs ht hst, fun σ hσ => ?_, fun σ => ?_⟩
      · simp [hπ.2.1 σ hσ, hπ'.2.1 σ hσ]
      · have h1 := mul_le_mul_of_nonneg_left (hπ.2.2 σ) hs
        have h2 := mul_le_mul_of_nonneg_left (hπ'.2.2 σ) ht
        have h3 : s * c σ + t * c σ = c σ := by rw [← add_mul, hst, one_mul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    exact closure_minimal (convexHull_min subset_rfl hconv) hclosed hν
  obtain ⟨⟨hν0, hν1⟩, hνG, hνc⟩ := hPc
  have hgood : ∀ σ, ν σ ≠ 0 → Good σ := fun σ h0 => by
    by_contra h1; exact h0 (hνG σ h1)
  have hlaw : CircuitLaw W ν := ⟨hν0, hν1, fun σ h0 => ⟨(hgood σ h0).1, (hgood σ h0).2.1⟩⟩
  refine ⟨ν, hlaw, hmarg, ?_, fun σ h0 => (hgood σ h0).2.2, fun x y x' y' _ => ?_⟩
  · -- entropy
    set K : ℝ := N₀ + (|ε n| + δ n) * N₀ with hK
    have hpt : ∀ σ, ν σ * (-K - ∑ x, Real.log (W x (σ x))) ≤ Real.negMulLog (ν σ) := by
      intro σ
      rcases eq_or_ne (ν σ) 0 with h0 | h0
      · simp [h0]
      have hpos : 0 < ν σ := lt_of_le_of_ne (hν0 σ) (Ne.symm h0)
      have hWpos : ∀ x, 0 < W x (σ x) := fun x =>
        lt_of_le_of_ne (hW0 _ _) (Ne.symm ((hgood σ h0).2.1 x))
      have h1 : Real.log (ν σ) ≤ K + ∑ x, Real.log (W x (σ x)) := by
        have h2 := Real.log_le_log hpos (hνc σ)
        have h3 : weight W σ ≠ 0 := (prod_pos fun x _ => hWpos x).ne'
        rw [Real.log_mul (Real.exp_pos _).ne' h3, Real.log_exp] at h2
        unfold weight at h2
        rwa [Real.log_prod (fun x _ => (hWpos x).ne')] at h2
      rw [Real.negMulLog, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (hν0 σ)
    have hsum : ∑ σ, ν σ * ∑ x, Real.log (W x (σ x)) = ∑ x, ∑ y, W x y * Real.log (W x y) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have h1 : ∀ σ : Equiv.Perm V, ν σ * Real.log (W x (σ x)) =
          ∑ y, if σ x = y then ν σ * Real.log (W x y) else 0 := fun σ => by
        rw [sum_ite_eq]; simp
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← hmarg x y]
      unfold marg prob
      rw [sum_mul]
      exact sum_congr rfl fun σ _ => by split_ifs <;> simp
    have h2 := sum_le_sum (s := univ) fun σ _ => hpt σ
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hν1, one_mul, hsum] at h2
    have h3 : matEntropy W = -∑ x, ∑ y, W x y * Real.log (W x y) := by
      unfold matEntropy Real.negMulLog
      simp [neg_mul]
    unfold entropy
    rw [h3, ← hN₀]
    linarith
  · -- (P2)
    have hle : prob ν (fun σ => σ x = y ∧ σ x' = y') ≤ marg ν x y ∧
        prob ν (fun σ => σ x = y ∧ σ x' = y') ≤ marg ν x' y' := by
      constructor <;> refine sum_le_sum fun σ _ => ?_
      · by_cases h1 : σ x = y ∧ σ x' = y'
        · rw [if_pos h1, if_pos h1.1]
        · rw [if_neg h1]; split_ifs <;> simp [hν0 σ]
      · by_cases h1 : σ x = y ∧ σ x' = y'
        · rw [if_pos h1, if_pos h1.2]
        · rw [if_neg h1]; split_ifs <;> simp [hν0 σ]
    rw [hmarg, hmarg] at hle
    rcases eq_or_ne (W x' y') 0 with h0 | h0
    · rw [h0, mul_zero]; exact hle.2.trans_eq h0
    have h1 : 1 ≤ (n : ℝ) ^ D * W x' y' := by
      have h2 := mul_le_mul_of_nonneg_left (hW.floor x' y' h0) (Real.rpow_nonneg hn0.le D)
      rwa [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero] at h2
    refine hle.1.trans ?_
    calc W x y = W x y * 1 := (mul_one _).symm
      _ ≤ W x y * ((n : ℝ) ^ D * W x' y') := mul_le_mul_of_nonneg_left h1 (hW0 x y)
      _ = _ := by ring

end Realization
