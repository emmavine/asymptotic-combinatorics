module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Realization.Slicing.Sampling
public import ArcMarginals.Toolbox.Circuits.Main

@[expose] public section

/-!
# Marginals and matrix concentration from reversibility

`ν` is a probability on matchings and `K` a family of reversible circuit moves. The marginals of `ν` are then close to
`W`, and matrix forms concentrate, by the matrix moment inequality.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Couplings

open Finset Matrix Toolbox Toolbox.Circuits Realization.Slicing

variable {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ]

lemma theta_range : 1 / 5 ≤ theta ∧ theta ≤ 1 / 4 := by
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  have h3 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  unfold theta
  rw [h3]
  constructor <;> nlinarith

/-- What is used of the circuits. -/
structure Moves (W : ρ → χ → ℝ) (L : ℕ) (ε : ℝ) (ν : (ρ ≃ χ) → ℝ)
    (K : (ρ ≃ χ) → Circuit ρ → ℝ) : Prop where
  W0 : ∀ u v, 0 ≤ W u v
  nu0 : ∀ h, 0 ≤ ν h
  nu1 : ∑ h, ν h = 1
  K0 : ∀ h c, 0 ≤ K h c
  Ksupp : ∀ h c, K h c ≠ 0 → ν h ≠ 0
  len : ∀ h c, K h c ≠ 0 → c.rows.card ≤ 2 * L
  bal : ∀ h c, ν h * K h c = ν (c.act h) * K (c.act h) c.rev
  row : ∀ h, ν h ≠ 0 → ∀ u,
    |∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c - theta| ≤ ε
  step : ∀ h, ν h ≠ 0 → ∀ u v,
    |∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c - theta * W u (h v)| ≤
      ε * W u (h v)
  eps0 : 0 ≤ ε
  eps1 : ε ≤ 1 / 20

variable {W : ρ → χ → ℝ} {L : ℕ} {ε : ℝ} {ν : (ρ ≃ χ) → ℝ} {K : (ρ ≃ χ) → Circuit ρ → ℝ}

lemma act_rev_rev (c : Circuit ρ) (h : ρ ≃ χ) : c.rev.rev = c ∧ c.rev.act (c.act h) = h :=
  ⟨Circuit.rev_rev c, Circuit.act_rev c h⟩

/-- The involution `(h, C) ↦ (h^C, C̄)`. -/
def flipE : (ρ ≃ χ) × Circuit ρ ≃ (ρ ≃ χ) × Circuit ρ :=
  Function.Involutive.toPerm (fun p => (p.2.act p.1, p.2.rev)) fun p => by
    obtain ⟨h, c⟩ := p
    exact Prod.ext (act_rev_rev c h).2 (act_rev_rev c h).1

lemma Moves.flip_sum (M : Moves W L ε ν K) (F : (ρ ≃ χ) → Circuit ρ → ℝ) :
    ∑ h, ∑ c, ν h * K h c * F h c = ∑ h, ∑ c, ν h * K h c * F (c.act h) c.rev := by
  rw [← Fintype.sum_prod_type' (f := fun h c => ν h * K h c * F h c),
    ← Fintype.sum_prod_type' (f := fun h c => ν h * K h c * F (c.act h) c.rev),
    ← Equiv.sum_comp (flipE (ρ := ρ) (χ := χ))]
  refine sum_congr rfl fun p _ => ?_
  show ν (p.2.act p.1) * K (p.2.act p.1) p.2.rev * F (p.2.act p.1) p.2.rev = _
  rw [← M.bal]

/-- the marginals. -/
lemma Moves.marginal (M : Moves W L ε ν K) (u : ρ) (v : χ) :
    |prob ν (fun h => h u = v) - W u v| ≤ 20 * ε * W u v := by
  classical
  have hθ := theta_range
  have hε := M.eps0
  have hε1 := M.eps1
  set P := prob ν (fun h => h u = v) with hP
  have hPs : P = ∑ h : ρ ≃ χ, if h u = v then ν h else 0 := by
    rw [hP]; unfold prob
    exact sum_congr rfl fun h _ => by congr
  have hW := M.W0 u v
  have hP0 : 0 ≤ P := by
    rw [hPs]; exact sum_nonneg fun h _ => by split_ifs <;> [exact M.nu0 h; exact le_rfl]
  set F : (ρ ≃ χ) → Circuit ρ → ℝ := fun h c => if u ∈ c.rows ∧ h u = v then 1 else 0 with hF
  have hsw := M.flip_sum F
  -- the circuits through `u` when `h u = v`
  have h1 : ∑ h, ∑ c, ν h * K h c * F h c =
      ∑ h : ρ ≃ χ, (if h u = v then ν h else 0) *
        ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c := by
    refine sum_congr rfl fun h _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [hF]
    by_cases ha : u ∈ c.rows <;> by_cases hb : h u = v <;> simp [ha, hb]
  -- the circuits through the step to `h⁻¹ v`
  have h2 : ∑ h, ∑ c, ν h * K h c * F (c.act h) c.rev =
      ∑ h : ρ ≃ χ, ν h * ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = h.symm v), K h c := by
    refine sum_congr rfl fun h _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have e : c.rev.rows = c.rows := rfl
    have e' : (c.act h) u = v ↔ c.σ u = h.symm v := by
      show h (c.σ u) = v ↔ _
      exact ⟨fun h' => by rw [← h', Equiv.symm_apply_apply],
        fun h' => by rw [h', Equiv.apply_symm_apply]⟩
    simp only [hF, e, e']
    by_cases ha : u ∈ c.rows <;> by_cases hb : c.σ u = h.symm v <;> simp [ha, hb]
  have key := h1.symm.trans (hsw.trans h2)
  have hA : (theta - ε) * P ≤ ∑ h : ρ ≃ χ, (if h u = v then ν h else 0) *
        ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ∧
      ∑ h : ρ ≃ χ, (if h u = v then ν h else 0) *
        ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤ (theta + ε) * P := by
    have pt : ∀ h : ρ ≃ χ, (theta - ε) * (if h u = v then ν h else 0) ≤
        (if h u = v then ν h else 0) * ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ∧
        (if h u = v then ν h else 0) * ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤
          (theta + ε) * (if h u = v then ν h else 0) := by
      intro h
      split_ifs
      swap
      · simp
      by_cases hν : ν h = 0
      · simp [hν]
      have := abs_le.1 (M.row h hν u)
      have h0 := M.nu0 h
      constructor <;> nlinarith
    rw [hPs, mul_sum, mul_sum]
    exact ⟨sum_le_sum fun h _ => (pt h).1, sum_le_sum fun h _ => (pt h).2⟩
  have hB : (theta - ε) * W u v ≤ ∑ h : ρ ≃ χ, ν h *
        ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = h.symm v), K h c ∧
      ∑ h : ρ ≃ χ, ν h *
        ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = h.symm v), K h c ≤
          (theta + ε) * W u v := by
    have pt : ∀ h : ρ ≃ χ, ν h * ((theta - ε) * W u v) ≤
        ν h * ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = h.symm v), K h c ∧
        ν h * ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = h.symm v), K h c ≤
          ν h * ((theta + ε) * W u v) := by
      intro h
      by_cases hν : ν h = 0
      · simp [hν]
      have := abs_le.1 (M.step h hν u (h.symm v))
      rw [Equiv.apply_symm_apply] at this
      exact ⟨mul_le_mul_of_nonneg_left (by linarith [this.1]) (M.nu0 h),
        mul_le_mul_of_nonneg_left (by linarith [this.2]) (M.nu0 h)⟩
    have e : ∀ x : ℝ, x = ∑ h : ρ ≃ χ, ν h * x := fun x => by rw [← sum_mul, M.nu1, one_mul]
    constructor
    · rw [e ((theta - ε) * W u v)]; exact sum_le_sum fun h _ => (pt h).1
    · rw [e ((theta + ε) * W u v)]; exact sum_le_sum fun h _ => (pt h).2
  rw [key] at hA
  have up : (theta - ε) * P ≤ (theta + ε) * W u v := hA.1.trans hB.2
  have lo : (theta - ε) * W u v ≤ (theta + ε) * P := hB.1.trans hA.2
  have ht : 0 < theta - ε := by linarith [hθ.1]
  have ht' : 0 < theta + ε := by linarith
  have c1 : (theta + ε) ≤ (theta - ε) * (1 + 20 * ε) := by nlinarith [hθ.1]
  have c2 : (theta + ε) * (1 - 20 * ε) ≤ theta - ε := by nlinarith [hθ.1]
  have r1 : P ≤ (1 + 20 * ε) * W u v := by
    refine le_of_mul_le_mul_left (up.trans ?_) ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c1 hW
  have r2 : (1 - 20 * ε) * W u v ≤ P := by
    refine le_of_mul_le_mul_left (le_trans ?_ lo) ht'
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c2 hW
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Matrix concentration -/

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Cauchy–Schwarz for a sum of symmetric matrices. -/
lemma sq_sum_le {ι : Type*} (s : Finset ι) (B : ι → Matrix m m ℝ) (hB : ∀ i, (B i).IsHermitian) :
    ((s.card : ℝ) • (∑ i ∈ s, B i * B i) - (∑ i ∈ s, B i) * (∑ i ∈ s, B i)).PosSemidef := by
  have e : (s.card : ℝ) • (∑ i ∈ s, B i * B i) - (∑ i ∈ s, B i) * (∑ i ∈ s, B i) =
      (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s, (B i - B j)ᴴ * (B i - B j) := by
    have h1 : ∀ i j, (B i - B j)ᴴ * (B i - B j) = B i * B i - B i * B j - B j * B i + B j * B j := by
      intro i j
      rw [conjTranspose_sub, (hB i).eq, (hB j).eq]
      noncomm_ring
    have h2 : ∑ i ∈ s, ∑ _j ∈ s, B i * B i = (s.card : ℝ) • ∑ i ∈ s, B i * B i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ => by rw [sum_const, Nat.cast_smul_eq_nsmul]
    have h3 : ∑ _i ∈ s, ∑ j ∈ s, B j * B j = (s.card : ℝ) • ∑ i ∈ s, B i * B i := by
      rw [sum_const, Nat.cast_smul_eq_nsmul]
    have h4 : ∑ i ∈ s, ∑ j ∈ s, B i * B j = (∑ i ∈ s, B i) * (∑ i ∈ s, B i) := by
      rw [sum_mul_sum]
    have h5 : ∑ i ∈ s, ∑ j ∈ s, B j * B i = (∑ i ∈ s, B i) * (∑ i ∈ s, B i) := by
      rw [sum_comm, h4]
    simp only [h1, sum_add_distrib, sum_sub_distrib]
    rw [h2, h3, h4, h5]
    module
  rw [e]
  exact (posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ =>
    posSemidef_conjTranspose_mul_self _).smul (by norm_num)

/-- at a fixed order `q`. -/
lemma Moves.concentration (M : Moves W L ε ν K) (A : ρ → χ → Matrix m m ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hA : ∀ u v, (A u v).PosSemidef ∧ (η • (1 : Matrix m m ℝ) - A u v).PosSemidef)
    (hsum : (1 - ∑ u, ∑ v, W u v • A u v).PosSemidef) (q : ℕ) (hq : 2 ≤ q)
    (hqη : (q : ℝ) * (4 * L * η) ≤ 1 / 100) :
    prob ν (fun h => ¬ ((9 : ℝ) • (1 : Matrix m m ℝ) - ∑ u, A u (h u)).PosSemidef) ≤
      Fintype.card m * (2 / 9) ^ q := by
  classical
  have hθ := theta_range
  have hε := M.eps0
  have hε1 := M.eps1
  set X : (ρ ≃ χ) → Matrix m m ℝ := fun h => if ν h = 0 then 0 else ∑ u, A u (h u) with hXd
  have hX : ∀ h, (X h).PosSemidef := fun h => by
    simp only [hXd]; split_ifs
    · exact PosSemidef.zero
    · exact posSemidef_sum _ fun u _ => (hA u (h u)).1
  set K' : (ρ ≃ χ) → (ρ ≃ χ) → ℝ := fun h h' => ∑ c, if c.act h = h' then K h c else 0 with hK'
  have hK'0 : ∀ h h', 0 ≤ K' h h' := fun h h' =>
    sum_nonneg fun c _ => by split_ifs <;> [exact M.K0 h c; exact le_rfl]
  have hrev : ∀ h h', ν h * K' h h' = ν h' * K' h' h := by
    intro h h'
    simp only [hK', mul_sum]
    have invol : Function.Involutive (Circuit.rev : Circuit ρ → Circuit ρ) := Circuit.rev_rev
    rw [← Equiv.sum_comp invol.toPerm (fun c => ν h' * if c.act h' = h then K h' c else 0)]
    refine sum_congr rfl fun c _ => ?_
    show _ = ν h' * if c.rev.act h' = h then K h' c.rev else 0
    have e : c.rev.act h' = h ↔ c.act h = h' := by
      constructor
      · intro e
        have := Circuit.act_rev c.rev h'
        rwa [Circuit.rev_rev, e] at this
      · intro e
        rw [← e]; exact Circuit.act_rev c h
    simp only [e]
    split_ifs with hc
    · rw [M.bal, hc]
    · simp
  have hsumK : ∀ (h : ρ ≃ χ) (F : (ρ ≃ χ) → Matrix m m ℝ),
      ∑ h', K' h h' • F h' = ∑ c, K h c • F (c.act h) := by
    intro h F
    simp only [hK', sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    simp only [ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
  -- the difference made by one circuit
  have hdiff : ∀ h c, K h c ≠ 0 → X h - X (c.act h) =
      ∑ u ∈ c.rows, (A u (h u) - A u (h (c.σ u))) := by
    intro h c hK
    have hν := M.Ksupp h c hK
    have hν' : ν (c.act h) ≠ 0 := by
      intro h0
      have := M.bal h c
      rw [h0, zero_mul] at this
      exact mul_ne_zero hν hK this
    simp only [hXd, if_neg hν, if_neg hν', ← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ _) fun u _ hu => ?_
    show A u (h u) - A u (h (c.σ u)) = 0
    rw [Circuit.fix hu, sub_self]
  set c₀ := theta - ε with hc₀
  set b₀ := theta + ε with hb₀
  have hc0 : 0 < c₀ := by rw [hc₀]; linarith [hθ.1]
  have hb0 : 0 ≤ b₀ := by rw [hb₀]; linarith [hθ.1]
  have hb1 : b₀ ≤ 1 := by rw [hb₀]; linarith [hθ.2]
  set δ : ℝ := 4 * L * η with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  -- the two sums over circuits
  have hrowsum : ∀ (h : ρ ≃ χ), ∑ c, K h c • ∑ u ∈ c.rows, A u (h u) =
      ∑ u, (∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c) • A u (h u) := by
    intro h
    simp only [sum_smul, sum_filter, smul_sum]
    rw [sum_comm' (s := univ) (t := fun c : Circuit ρ => c.rows)
      (t' := univ) (s' := fun u => univ.filter fun c : Circuit ρ => u ∈ c.rows) (by simp)]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_filter]
    exact sum_congr rfl fun c _ => by split_ifs <;> simp
  have hstepsum : ∀ (h : ρ ≃ χ), ∑ c, K h c • ∑ u ∈ c.rows, A u (h (c.σ u)) =
      ∑ u, ∑ v, (∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c) •
        A u (h v) := by
    intro h
    simp only [smul_sum]
    rw [sum_comm' (s := univ) (t := fun c : Circuit ρ => c.rows)
      (t' := univ) (s' := fun u => univ.filter fun c : Circuit ρ => u ∈ c.rows) (by simp)]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_fiberwise (univ.filter fun c : Circuit ρ => u ∈ c.rows) (fun c => c.σ u)]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_filter, sum_smul]
    refine sum_congr rfl fun c hc => ?_
    rw [(mem_filter.1 hc).2.2]
  have hcol : ∀ (h : ρ ≃ χ), ∑ u, ∑ v, W u (h v) • A u (h v) = ∑ u, ∑ j, W u j • A u j := fun h =>
    sum_congr rfl fun u _ => Equiv.sum_comp h (fun j => W u j • A u j)
  -- bounds on the two sums, on the support
  have hrowlo : ∀ h, ν h ≠ 0 → (∑ c, K h c • (∑ u ∈ c.rows, A u (h u)) - c₀ • X h).PosSemidef := by
    intro h hν
    rw [hrowsum h, show X h = ∑ u, A u (h u) by simp only [hXd, if_neg hν], smul_sum,
      ← sum_sub_distrib]
    refine posSemidef_sum _ fun u _ => ?_
    rw [← sub_smul]
    refine (hA u (h u)).1.smul ?_
    have := (abs_le.1 (M.row h hν u)).1
    rw [hc₀]; linarith
  have hrowup : ∀ h, ν h ≠ 0 → (b₀ • X h - ∑ c, K h c • (∑ u ∈ c.rows, A u (h u))).PosSemidef := by
    intro h hν
    rw [hrowsum h, show X h = ∑ u, A u (h u) by simp only [hXd, if_neg hν], smul_sum,
      ← sum_sub_distrib]
    refine posSemidef_sum _ fun u _ => ?_
    rw [← sub_smul]
    refine (hA u (h u)).1.smul ?_
    have := (abs_le.1 (M.row h hν u)).2
    rw [hb₀]; linarith
  have hstepup : ∀ h, ν h ≠ 0 →
      (b₀ • (1 : Matrix m m ℝ) - ∑ c, K h c • (∑ u ∈ c.rows, A u (h (c.σ u)))).PosSemidef := by
    intro h hν
    have e : b₀ • (1 : Matrix m m ℝ) - ∑ c, K h c • (∑ u ∈ c.rows, A u (h (c.σ u))) =
        b₀ • (1 - ∑ u, ∑ j, W u j • A u j) +
          ∑ u, ∑ v, (b₀ * W u (h v) -
            ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c) • A u (h v) := by
      rw [hstepsum h, ← hcol h]
      simp only [sub_smul, sum_sub_distrib, mul_smul, smul_sub, smul_sum]
      abel
    rw [e]
    refine (hsum.smul hb0).add (posSemidef_sum _ fun u _ => posSemidef_sum _ fun v _ =>
      (hA u (h v)).1.smul ?_)
    have := (abs_le.1 (M.step h hν u v)).2
    rw [hb₀]; linarith
  have hKzero : ∀ h, ν h = 0 → ∀ c, K h c = 0 := fun h hν c => by
    by_contra hK
    exact M.Ksupp h c hK hν
  have hΔ : ∀ h, ((∑ h', K' h h' • (X h - X h')) - (c₀ • X h - b₀ • 1)).PosSemidef := by
    intro h
    rw [hsumK h (fun h' => X h - X h')]
    by_cases hν : ν h = 0
    · have e : X h = 0 := by simp only [hXd, if_pos hν]
      simp only [hKzero h hν, zero_smul, sum_const_zero, e, smul_zero, zero_sub, neg_neg]
      exact PosSemidef.one.smul hb0
    have e : ∑ c, K h c • (X h - X (c.act h)) =
        ∑ c, K h c • (∑ u ∈ c.rows, A u (h u)) - ∑ c, K h c • (∑ u ∈ c.rows, A u (h (c.σ u))) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      rcases eq_or_ne (K h c) 0 with h0 | h0
      · simp [h0]
      rw [hdiff h c h0, sum_sub_distrib, smul_sub]
    rw [e]
    have e2 : ∀ P Q R S : Matrix m m ℝ, P - Q - (R - S) = (P - R) + (S - Q) := fun P Q R S => by abel
    rw [e2]
    exact (hrowlo h hν).add (hstepup h hν)
  have hV : ∀ h, (δ • (X h + 1) - ∑ h', K' h h' • ((X h - X h') * (X h - X h'))).PosSemidef := by
    intro h
    rw [hsumK h (fun h' => (X h - X h') * (X h - X h'))]
    by_cases hν : ν h = 0
    · simp only [hKzero h hν, zero_smul, sum_const_zero, sub_zero]
      exact ((hX h).add PosSemidef.one).smul hδ0
    have pt : ∀ c, (K h c • ((4 * L * η) • (∑ u ∈ c.rows, A u (h u) + ∑ u ∈ c.rows, A u (h (c.σ u)))) -
        K h c • ((X h - X (c.act h)) * (X h - X (c.act h)))).PosSemidef := by
      intro c
      rcases eq_or_ne (K h c) 0 with h0 | h0
      · simp only [h0, zero_smul, sub_zero]; exact PosSemidef.zero
      rw [← smul_sub]
      refine PosSemidef.smul ?_ (M.K0 h c)
      rw [hdiff h c h0]
      set B : ρ → Matrix m m ℝ := fun u => A u (h u) - A u (h (c.σ u)) with hB
      set S := ∑ u ∈ c.rows, A u (h u) + ∑ u ∈ c.rows, A u (h (c.σ u)) with hS
      have hS0 : S.PosSemidef :=
        (posSemidef_sum _ fun u _ => (hA u (h u)).1).add
          (posSemidef_sum _ fun u _ => (hA u (h (c.σ u))).1)
      have h1 := sq_sum_le c.rows B fun u => (hA u (h u)).1.1.sub (hA u (h (c.σ u))).1.1
      have h2 : ((2 * η) • S - ∑ u ∈ c.rows, B u * B u).PosSemidef := by
        rw [hS, ← sum_add_distrib, smul_sum, ← sum_sub_distrib]
        refine posSemidef_sum _ fun u _ => ?_
        set P := A u (h u) with hP
        set Q := A u (h (c.σ u)) with hQ
        have a1 := sq_sub_le (hA u (h u)).1.1 (hA u (h (c.σ u))).1.1
        have a2 := (sq_le_smul (hA u (h u)).1 (hA u (h u)).2).smul (show (0 : ℝ) ≤ 2 by norm_num)
        have a3 := (sq_le_smul (hA u (h (c.σ u))).1 (hA u (h (c.σ u))).2).smul
          (show (0 : ℝ) ≤ 2 by norm_num)
        have e : (2 * η) • (P + Q) - B u * B u =
            ((2 : ℝ) • (P * P + Q * Q) - (P - Q) * (P - Q)) + (2 : ℝ) • (η • P - P * P) +
              (2 : ℝ) • (η • Q - Q * Q) := by
          simp only [hB, ← hP, ← hQ]
          module
        rw [e]
        exact (a1.add a2).add a3
      have hlen : (c.rows.card : ℝ) ≤ 2 * L := by exact_mod_cast M.len h c h0
      have e : (4 * L * η) • S - (∑ u ∈ c.rows, B u) * (∑ u ∈ c.rows, B u) =
          ((c.rows.card : ℝ) • (∑ u ∈ c.rows, B u * B u) -
              (∑ u ∈ c.rows, B u) * (∑ u ∈ c.rows, B u)) +
            (c.rows.card : ℝ) • ((2 * η) • S - ∑ u ∈ c.rows, B u * B u) +
            ((2 * L - c.rows.card) * (2 * η)) • S := by
        module
      rw [e]
      exact (h1.add (h2.smul (Nat.cast_nonneg _))).add
        (hS0.smul (mul_nonneg (by linarith) (by linarith)))
    have h1 := posSemidef_sum univ fun c _ => pt c
    rw [sum_sub_distrib] at h1
    have h2 : (δ • (X h + 1) - ∑ c, K h c • ((4 * L * η) •
        (∑ u ∈ c.rows, A u (h u) + ∑ u ∈ c.rows, A u (h (c.σ u))))).PosSemidef := by
      have e : ∑ c, K h c • ((4 * L * η) • (∑ u ∈ c.rows, A u (h u) + ∑ u ∈ c.rows, A u (h (c.σ u)))) =
          δ • (∑ c, K h c • (∑ u ∈ c.rows, A u (h u)) + ∑ c, K h c • (∑ u ∈ c.rows, A u (h (c.σ u)))) := by
        rw [hδ, ← sum_add_distrib, smul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [smul_comm, smul_add (K h c)]
      rw [e, ← smul_sub]
      refine PosSemidef.smul ?_ hδ0
      have e2 : ∀ P Q : Matrix m m ℝ, X h + 1 - (P + Q) =
          (b₀ • X h - P) + (b₀ • 1 - Q) + (1 - b₀) • (X h + 1) := fun P Q => by module
      rw [e2]
      exact ((hrowup h hν).add (hstepup h hν)).add
        (((hX h).add PosSemidef.one).smul (by linarith))
    have := h2.add h1
    rwa [sub_add_sub_cancel] at this
  have hmom := matrix_moment ν M.nu0 M.nu1 K' hK'0 hrev X hX hc0 hb0 hδ0 hΔ hV q hq
  have hr : max 1 ((b₀ + 2 * q * δ) / c₀) ≤ 2 := by
    refine max_le (by norm_num) ?_
    rw [div_le_iff₀ hc0, hb₀, hc₀]
    have : (q : ℝ) * δ ≤ 1 / 100 := hqη
    linarith [hθ.1]
  have h9 : (0 : ℝ) < 9 ^ q := by positivity
  have hprob : prob ν (fun h => ¬ ((9 : ℝ) • (1 : Matrix m m ℝ) - ∑ u, A u (h u)).PosSemidef) * 9 ^ q ≤
      ∑ h, ν h * trace (X h ^ q) := by
    unfold prob
    rw [sum_mul]
    refine sum_le_sum fun h _ => ?_
    have htr : 0 ≤ trace (X h ^ q) := by
      have := trace_mul_nonneg (psd_pow (hX h) q) PosSemidef.one
      simpa using this
    split_ifs with hbad
    swap
    · rw [zero_mul]; exact mul_nonneg (M.nu0 h) htr
    rcases eq_or_ne (ν h) 0 with hν | hν
    · simp [hν]
    refine mul_le_mul_of_nonneg_left (trace_pow_ge (hX h) (by norm_num) ?_ q) (M.nu0 h)
    simpa only [hXd, if_neg hν] using hbad
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ h9]
  refine hprob.trans (hmom.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hr q)
    (Nat.cast_nonneg _)

end Realization.Couplings
