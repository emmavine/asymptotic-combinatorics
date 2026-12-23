module

public import ArcMarginals.Realization.Landmarks.Build
public import ArcMarginals.Realization.Landmarks.Actions
public import ArcMarginals.Realization.Witness.Repair
public import ArcMarginals.Toolbox.Landmarks.CycleCount
public import ArcMarginals.Toolbox.Landmarks.SegmentCount

@[expose] public section

/-!
# Access to the landmarks from the reversible couplings

`stepLandmarks_of_couplings`: `StepCouplingsC Cm → StepLandmarksC Cm'` for `0 < Cm < Cm'`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Realization.Landmarks

open Finset Toolbox Toolbox.Landmarks Realization.Witness Filter Topology Matrix

lemma eventually_const_le (K y : ℝ) (hy : 0 < y) : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ) ^ y :=
  ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

/-- The walk of the free places, and its transpose, have a small local norm. -/
lemma localWalks {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} [NeZero k] {a B D cd : ℝ}
    {nn : ℕ → ℕ} {n : ℕ} {lev : ι → ZMod k} {R : Finset (ι × ι)} {Ps : ι → ι → ℝ}
    (Ld : LandmarkData a B D cd nn n lev R Ps) (Cn : ℕ) (hC : nn Cn ≤ n) :
    LocalWalk Ps n D (cd * (n : ℝ) ^ (-a)) Cn ∧
      LocalWalk (fun x y => Ps y x) n D (cd * (n : ℝ) ^ (-a)) Cn := by
  have Fw := Ld.weights
  have row : ∀ x, ∑ y, Ps x y ≤ 1 := fun x => by
    by_cases h : x ∈ exits R
    · refine le_of_eq_of_le (sum_eq_zero fun y _ => ?_) zero_le_one
      by_contra c
      exact (Fw.supp _ _ c).2.1 h
    · exact (Fw.row x h).le
  have col : ∀ y, ∑ x, Ps x y ≤ 1 := fun y => by
    by_cases h : y ∈ entries R
    · refine le_of_eq_of_le (sum_eq_zero fun x _ => ?_) zero_le_one
      by_contra c
      exact (Fw.supp _ _ c).2.2 h
    · exact (Fw.col y h).le
  refine ⟨⟨Fw.nonneg, row, Ld.dispersed.row_deg, Ld.dispersed.localNorm Cn hC⟩,
    ⟨fun x y => Fw.nonneg y x, col, Ld.dispersed.col_deg, fun S T hS hT f g => ?_⟩⟩
  have h := Ld.dispersed.localNorm Cn hC T S hT hS g f
  have e : ∑ x ∈ S, ∑ y ∈ T, Ps y x * f x * g y = ∑ x ∈ T, ∑ y ∈ S, Ps x y * g x * f y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]
  exact h.trans_eq (by ring)

/-- The repair on an empty set of pieces. -/
lemma repair_empty {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (R : Finset (ι × ι))
    (Ps : ι → ι → ℝ) (n : ℕ) (M sx εn : ℝ) (μ : Equiv.Perm ι → ℝ) (μsum : ∑ h, μ h = 1) :
    ∃ J, RepairOK R Ps n M sx εn μ J := by
  classical
  have hμ : ∀ h, μ h = 1 := fun h => by
    rw [← μsum, Fintype.sum_subsingleton _ h]
  set o : Equiv.Perm ι × Equiv.Perm ι × Finset ι := (1, 1, ∅) with ho
  have only : ∀ ω : Equiv.Perm ι × Equiv.Perm ι × Finset ι, ω = o := fun ω =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have uni : (univ : Finset (Equiv.Perm ι × Equiv.Perm ι × Finset ι)) = {o} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun ω _ => only ω⟩
  have prob1 : ∀ E : Equiv.Perm ι × Equiv.Perm ι × Finset ι → Prop, E o →
      prob (fun _ => (1 : ℝ)) E = 1 := fun E h => by
    unfold prob
    rw [uni, sum_singleton, if_pos h]
  refine ⟨fun _ => 1, fun _ => zero_le_one, fun h => ?_, fun ω _ => ?_, fun h => ?_,
    fun w _ => ?_⟩
  · rw [hμ, prob1]
    exact Subsingleton.elim _ _
  · exact ⟨fun p _ => isEmptyElim p.1, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, disjoint_left.2 fun x => isEmptyElim x⟩
  · rw [hμ, prob1 (fun ω => ω.2.1 = h) (Subsingleton.elim _ _), Fintype.card_eq_zero]
    simp
  · rw [uni, sum_singleton, one_mul]
    simp [ho]

theorem stepLandmarks_of_couplings {Cm Cm' : ℝ} (Cm0 : 0 < Cm) (hCm : Cm < Cm')
    (hC : StepCouplingsC Cm) : StepLandmarksC Cm' := by
  classical
  intro a B D cd d M t ha ha1 hB hD hcd hd hM heven hat
  obtain ⟨C₂, c₃, C20, c30, H⟩ := sec_out hC
  obtain ⟨C₁, H⟩ := H a B D ha ha1 hB hD
  have D0 : (0 : ℝ) ≤ D := by linarith
  set m1 := ⌈C₁⌉₊ with hm1
  set bn := ⌈6 * d + 2 * m1 + 2 * B + 2 * D + M + 30⌉₊ with hbn
  have bnR : 6 * d + 2 * m1 + 2 * B + 2 * D + M + 30 ≤ (bn : ℝ) := Nat.le_ceil _
  set p : ℝ := 4 * bn + 4 * m1 + 2 * B + 2 * D + M + 30 with hp
  set r0 := ⌈(p + 1) / a⌉₊ with hr0
  have ar0 : p + 1 ≤ a * r0 := by
    have := Nat.le_ceil ((p + 1) / a)
    rw [div_le_iff₀ ha] at this
    rw [mul_comm]; exact this
  set r := 2 * r0 + 1 with hr
  have t0 : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    rw [this] at hat
    simp at hat
    linarith
  obtain ⟨h2, th⟩ : ∃ h, t = 2 * h := by
    obtain ⟨h, e⟩ := heven; exact ⟨h, by omega⟩
  set Cn := ⌈D * r0 + bn + D * t⌉₊ with hCn
  have CnR : D * r0 + bn + D * t ≤ (Cn : ℝ) := Nat.le_ceil _
  refine ⟨max (max 3 (6 * t)) r, (bn : ℝ) + 1, by positivity, fun k hk c C c0 C0 nn => ?_⟩
  have k3 : 3 ≤ k := by omega
  have k6 : 6 * t ≤ k := by omega
  have rk : r ≤ k := by omega
  haveI : NeZero k := ⟨by omega⟩
  have bn1 : 1 ≤ bn := by
    have : (1 : ℝ) ≤ bn := by
      have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  obtain ⟨εc, hεc, εc0, Lm, nm, n₁, H⟩ := H cd hcd nn (bn : ℝ) (by exact_mod_cast bn1)
  have hε : Tendsto (fun n : ℕ => εc n + (n : ℝ) ^ (-M)) atTop (𝓝 0) := by
    simpa using hεc.add ((tendsto_rpow_neg_atTop hM).comp tendsto_natCast_atTop_atTop)
  refine ⟨_, hε, fun c' M₂ => Lm c' (|M₂| + 1) + 1, fun c' M₂ => nm c' (|M₂| + 1), ?_⟩
  -- the constants
  set δ : ℝ := c / (800 * t * k * (C + 1)) with hδ
  have tR : (0 : ℝ) < t := by exact_mod_cast t0
  have kR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have δ0 : 0 < δ := by positivity
  set cy : ℝ := (2 / c₃) ^ r with hcy
  set sg : ℝ := (80 * k) ^ 3 * (1 / (c₃ ^ t * (c / 2)) ^ 2) ^ 3 with hsg
  have cy0 : 0 ≤ cy := by positivity
  have sg0 : 0 ≤ sg := by positivity
  set KK : ℝ := (1 + r + 6 * t) * (cy * (2 * C₂ ^ r * (2 + 4 * r))) +
    (1 + r + 6 * t) * (sg * (2 * C₂ ^ (6 * t) * (4 + 6 * t + 24 * t))) with hKK
  have KK0 : 0 ≤ KK := by positivity
  -- the thresholds
  have ev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ nn Cn ≤ n ∧ 1000 * k + 20 * t + 20 ≤ n ∧
      |εc n| ≤ min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) ∧
      cd ^ 2 ≤ (n : ℝ) ^ (3 * a / 2) ∧ cd ^ r0 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      1 / δ ^ 2 ≤ (n : ℝ) ^ (a / 2) ∧ 1 / δ ^ 2 ≤ (n : ℝ) ^ (4 : ℝ) ∧
      16 * KK + 1 ≤ (n : ℝ) ^ (1 : ℝ) ∧ 2 * (1 + r + 6 * t) ≤ (n : ℝ) ^ (1 : ℝ) ∧
      Cm * k / (Cm' - Cm) ≤ (n : ℝ) ^ (1 : ℝ) ∧ (k : ℝ) + 1 ≤ (n : ℝ) ^ (1 : ℝ) := by
    have eε : ∀ᶠ n : ℕ in atTop, |εc n| ≤ min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) := by
      have h := hεc.abs
      rw [abs_zero] at h
      have pos : (0 : ℝ) < min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) := by
        have h1 : (0 : ℝ) < r := Nat.cast_pos.2 (show 0 < r by omega)
        exact lt_min (one_div_pos.2 (mul_pos (by norm_num) kR))
          (one_div_pos.2 (mul_pos two_pos h1))
      exact h.eventually_le_const pos
    filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop (nn Cn),
      eventually_ge_atTop (1000 * k + 20 * t + 20), eε,
      eventually_const_le (cd ^ 2) (3 * a / 2) (by linarith),
      eventually_const_le (cd ^ r0) 1 one_pos,
      eventually_const_le (1 / δ ^ 2) (a / 2) (by linarith),
      eventually_const_le (1 / δ ^ 2) 4 (by norm_num),
      eventually_const_le (16 * KK + 1) 1 one_pos,
      eventually_const_le (2 * (1 + r + 6 * t)) 1 one_pos,
      eventually_const_le (Cm * k / (Cm' - Cm)) 1 one_pos,
      eventually_const_le ((k : ℝ) + 1) 1 one_pos] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, fun n hn ι _ _ lev R Ps A Z Ld Acc => ?_⟩
  obtain ⟨e1, e2, e3, eε, ecd, ecd0, eδ1, eδ2, eK, es, eC, ek⟩ := hn₀ n hn
  have n1 : 1 ≤ n := by omega
  set x : ℝ := (n : ℝ) with hx
  have x1 : 1 ≤ x := by rw [hx]; exact_mod_cast n1
  have x0 : 0 < x := lt_of_lt_of_le zero_lt_one x1
  rw [Real.rpow_one] at ecd0 eK es eC ek
  have Wi := Ld.wiring
  have Fw := Ld.weights
  -- the sectors and the product law
  have O : ∀ s : ZMod k, SecOut (sW lev R Ps s) n B D C₁ C₂ c₃ (εc n) (bn : ℝ) Cm Lm nm :=
    fun s => (H n e1 _ _ _ (sector_data Ld s)).some
  set ν : ∀ s, (SRow lev R s ≃ SCol lev R s) → ℝ := fun s => (O s).ν with hν
  set μ := law Wi ν with hμ
  set εn : ℝ := εc n + x ^ (-M) with hεn
  have xM : 0 < x ^ (-M) := Real.rpow_pos_of_pos x0 _
  have PL : ProductLawOK R Ps εn μ :=
    productLaw_ok Wi Fw ν (fun s => (O s).ν0) (fun s => (O s).ν1) (fun s => (O s).νs) (εc0 n)
      (le_add_of_nonneg_right xM.le) (fun s => (O s).marg) (fun s => (O s).dens)
  have MC : MatrixConcC Cm' R Ps μ n (fun c' M₂ => Lm c' (|M₂| + 1) + 1)
      (fun c' M₂ => nm c' (|M₂| + 1)) := by
    intro c' M₂ hnm dd hdd Am hAm hsum
    set L := Lm c' (|M₂| + 1) with hL
    have δpos : 0 < x⁻¹ := inv_pos.2 x0
    have hη : x ^ (-(L + 1)) * (x⁻¹)⁻¹ = x ^ (-L) := by
      rw [inv_inv]
      conv_lhs => arg 2; rw [← Real.rpow_one x]
      rw [← Real.rpow_add x0]; congr 1; ring
    have slack : Cm * (1 + k * x⁻¹) ≤ Cm' := by
      have h : Cm * k ≤ x * (Cm' - Cm) := (div_le_iff₀ (sub_pos.2 hCm)).1 eC
      have h' : Cm * k * x⁻¹ ≤ Cm' - Cm := by
        rw [← div_eq_mul_inv, div_le_iff₀ x0, mul_comm (Cm' - Cm)]; exact h
      have e : Cm * (1 + k * x⁻¹) = Cm + Cm * k * x⁻¹ := by ring
      rw [e]; linarith
    have key := matrix_conc Wi Fw ν (fun s => (O s).ν0) (fun s => (O s).ν1) Cm Cm'
      (x ^ (-(L + 1))) x⁻¹ (Real.exp (-x ^ (|M₂| + 1))) Cm0.le δpos (Real.rpow_nonneg x0.le _)
      slack (fun s Bm hBm hBs => (O s).conc c' (|M₂| + 1) hnm dd hdd Bm
        (by rw [← hx, ← hL, ← hη]; exact hBm) hBs) Am hAm hsum
    refine key.trans ?_
    have h1 : x ^ M₂ ≤ x ^ |M₂| := Real.rpow_le_rpow_of_exponent_le x1 (le_abs_self _)
    have h2 : (1 : ℝ) ≤ x ^ |M₂| := Real.one_le_rpow x1 (abs_nonneg _)
    have h3 : x ^ (|M₂| + 1) = x ^ |M₂| * x := by rw [Real.rpow_add x0, Real.rpow_one]
    have h4 : x - 1 ≤ x ^ (|M₂| + 1) - x ^ M₂ := by
      rw [h3]
      have h5 : 1 * (x - 1) ≤ x ^ |M₂| * (x - 1) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      nlinarith
    have h6 : (k : ℝ) ≤ Real.exp (x - 1) := by
      have := Real.add_one_le_exp (x - 1)
      linarith
    refine (mul_le_mul_of_nonneg_right (h6.trans (Real.exp_le_exp.2 h4))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1; ring
  refine ⟨μ, ?_⟩
  suffices main : ∃ J, RepairOK R Ps n M ((bn : ℝ) + 1) εn μ J by
    obtain ⟨J, hJ⟩ := main
    exact ⟨J, PL, MC, hJ⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact repair_empty R Ps n M _ εn μ PL.sum_one
  obtain ⟨F, FP, Fex, Fen, FC, FL, FN, FOm, Fmu, FU, Fav⟩ :=
    frame_exists Wi Fw C20.le (εc0 n) O
  set Rs := n ^ bn with hRs
  set N := F.N with hN
  set L := F.L with hL
  have Rn : n ≤ Rs := le_self_pow₀ n1 (by omega)
  have R1 : 1 ≤ Rs := by omega
  have RsR : ((Rs : ℕ) : ℝ) = x ^ (bn : ℝ) := by rw [Real.rpow_natCast, hRs, Nat.cast_pow]
  have L1 : 1 ≤ L := by
    rw [FL]
    exact Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos x0 _)
  have Lle : (L : ℝ) ≤ 2 * x ^ (B + D + 4) := by
    rw [FL]
    unfold circL
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg x0.le (B + D + 4))
    have h2 : (1 : ℝ) ≤ x ^ (B + D + 4) := Real.one_le_rpow x1 (by linarith)
    linarith
  have Nle : (N : ℝ) ≤ x ^ (m1 : ℝ) := by
    rw [FN]
    refine (Nat.floor_le (Real.rpow_nonneg x0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
  -- the walks
  set b : ℝ := cd * x ^ (-a) with hb
  have b0 : 0 ≤ b := mul_nonneg hcd.le (Real.rpow_nonneg x0.le _)
  obtain ⟨LW, LWt⟩ := localWalks Ld Cn e2
  rw [← FP] at LW LWt
  set η : ℝ := x ^ (-p) with hη
  have η0 : 0 ≤ η := Real.rpow_nonneg x0.le _
  have disp : ∀ j ≥ r0, ∀ u z : ι, iterP F.P j (dlt z) u ≤ η := by
    refine disp_of_norm LW n1 D0 b0 r0 ?_ ?_
    · have : 0 ≤ D * (t : ℝ) := mul_nonneg D0 (Nat.cast_nonneg _)
      have : (0 : ℝ) ≤ bn := Nat.cast_nonneg _
      linarith
    · have e : b ^ r0 = cd ^ r0 * x ^ (-(a * r0)) := by
        rw [hb, mul_pow, ← Real.rpow_natCast (x ^ (-a)), ← Real.rpow_mul x0.le, neg_mul]
      rw [e, hη]
      refine (mul_le_mul_of_nonneg_right ecd0 (Real.rpow_nonneg x0.le _)).trans ?_
      have : x * x ^ (-(a * r0)) = x ^ (1 + -(a * r0)) := by
        rw [Real.rpow_add x0, Real.rpow_one]
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  -- losses
  set χ : ℝ := x ^ (-d) with hχ
  have χ0 : 0 < χ := Real.rpow_pos_of_pos x0 _
  set θ : ℝ := x ^ (-(a / 2)) with hθ
  have θ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith)
  have eθ : b ^ 2 ≤ θ := by
    have e : b ^ 2 = cd ^ 2 * x ^ (-(2 * a)) := by
      rw [hb, mul_pow, ← Real.rpow_natCast (x ^ (-a)), ← Real.rpow_mul x0.le]
      congr 2; push_cast; ring
    rw [e, hθ]
    refine (mul_le_mul_of_nonneg_right ecd (Real.rpow_nonneg x0.le _)).trans_eq ?_
    rw [← Real.rpow_add x0]; congr 1; ring
  have θs : θ ≤ δ ^ 2 := by
    rw [hθ, Real.rpow_neg x0.le]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [← one_div]; exact eδ1
  have θd : θ ^ (t / 2) ≤ (δ * χ) ^ 2 := by
    have th2 : t / 2 = h2 := by omega
    have e : θ ^ (t / 2) = x ^ (-(a * t / 4)) := by
      rw [th2, hθ, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]
      congr 1
      rw [th]; push_cast; ring
    have e' : (δ * χ) ^ 2 = δ ^ 2 * x ^ (-(2 * d)) := by
      rw [mul_pow, hχ, ← Real.rpow_natCast (x ^ (-d)), ← Real.rpow_mul x0.le]
      congr 2; push_cast; ring
    rw [e, e']
    have h1 : x ^ (-(a * t / 4)) ≤ x ^ (-4 + -(2 * d)) :=
      Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
    refine h1.trans ?_
    rw [Real.rpow_add x0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg x0.le _)
    rw [Real.rpow_neg x0.le]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [← one_div]; exact eδ2
  set ηl : ℝ := t * (2 * Rs * (δ * χ * (C + 1))) with hηl
  have supA : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v, iterP F.P j (ind A) v ≤ C * χ := by
    intro j h1 h2 v
    rw [FP]
    exact (Acc.accsup j h1 h2 v).1
  have supZ : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v,
      iterP (fun a b => F.P b a) j (ind Z) v ≤ C * χ := by
    intro j h1 h2 v
    rw [FP]
    exact (Acc.accsup j h1 h2 v).2
  have jt : (bn : ℝ) + D * t ≤ Cn := by
    have : 0 ≤ D * (r0 : ℝ) := mul_nonneg D0 (Nat.cast_nonneg _)
    linarith
  have lossA : ∀ U F0 : Finset ι, U.card ≤ Rs → F0.card ≤ 4 * Rs →
      ∑ u ∈ U, (iterP F.P t (ind A) u - iterP (restr F.P F0) t (ind A) u) ≤ ηl :=
    fun U F0 hU hF => loss_bound' LW n1 D0 A t Rs (Nat.cast_nonneg bn) RsR.le jt eθ θ1 δ0.le χ0.le
      C0.le θs θd supA U F0 hU hF
  have lossZ : ∀ U F0 : Finset ι, U.card ≤ Rs → F0.card ≤ 4 * Rs →
      ∑ u ∈ U, (iterP (fun a b => F.P b a) t (ind Z) u -
        iterP (restr (fun a b => F.P b a) F0) t (ind Z) u) ≤ ηl :=
    fun U F0 hU hF => loss_bound' LWt n1 D0 Z t Rs (Nat.cast_nonneg bn) RsR.le jt eθ θ1 δ0.le
      χ0.le C0.le θs θd supZ U F0 hU hF
  -- the windows
  have ε'0 : 0 ≤ εc n := εc0 n
  have ε'le : εc n ≤ min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) := (le_abs_self _).trans eε
  have εk : εc n ≤ 1 / (100 * k) := ε'le.trans (min_le_left _ _)
  have εr : εc n * r < 1 := by
    have h1 := ε'le.trans (min_le_right _ _)
    have rR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have ε1 : εc n ≤ 1 := by
    refine εk.trans ?_
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have Rk : 1000 * k ≤ Rs := by omega
  set gmin := Rs / (40 * k) with hg
  have g25 : 25 ≤ gmin := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have g0 : 0 < gmin := by omega
  have glow : (Rs : ℝ) / (80 * k) ≤ gmin := by
    have h1 := Nat.lt_div_mul_add (a := Rs) (b := 40 * k) (by omega)
    rw [← hg] at h1
    have h2 : Rs ≤ gmin * (80 * k) := by
      have e : gmin * (80 * k) = gmin * (40 * k) + gmin * (40 * k) := by ring
      have : 40 * k ≤ gmin * (40 * k) := Nat.le_mul_of_pos_left _ g0
      omega
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h2
  have hlen : 2 * t ≤ Rs / 10 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have count : (gmin : ℝ) + 2 * εc n * Rs + 4 * ηl / (c * χ) + 2 ≤ ((Rs / 10 / k : ℕ) : ℝ) := by
    have q1 : (gmin : ℝ) ≤ Rs / (40 * k) := by
      have := Nat.cast_div_le (m := Rs) (n := 40 * k) (α := ℝ)
      rw [hg]; exact_mod_cast this
    have q2 : 2 * εc n * Rs ≤ Rs / (50 * k) := by
      have := mul_le_mul_of_nonneg_right εk (Nat.cast_nonneg (α := ℝ) Rs)
      have e : (Rs : ℝ) / (50 * k) = 2 * (1 / (100 * k) * Rs) := by ring
      rw [e, mul_assoc]; linarith
    have q3 : 4 * ηl / (c * χ) = Rs / (100 * k) := by
      rw [hηl, hδ]
      have : (C + 1) ≠ 0 := by positivity
      field_simp
      ring
    have q4 : (Rs : ℝ) / (10 * k) - 2 ≤ ((Rs / 10 / k : ℕ) : ℝ) := by
      rw [Nat.div_div_eq_div_mul]
      have h1 := Nat.lt_div_mul_add (a := Rs) (b := 10 * k) (by omega)
      have h2 : (Rs : ℝ) < ((Rs / (10 * k) : ℕ) : ℝ) * (10 * k) + 10 * k := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith
    have q5 : (1000 : ℝ) ≤ Rs / k := by
      rw [le_div_iff₀ kR]; exact_mod_cast Rk
    have e1 : (Rs : ℝ) / (40 * k) = (Rs / k) / 40 := by ring
    have e2 : (Rs : ℝ) / (50 * k) = (Rs / k) / 50 := by ring
    have e3 : (Rs : ℝ) / (100 * k) = (Rs / k) / 100 := by ring
    have e4 : (Rs : ℝ) / (10 * k) = (Rs / k) / 10 := by ring
    linarith
  -- availability in the form of the two kernels
  have avail : ∀ w ∈ F.Om, ∀ S : Finset ι, S.card ≤ Rs → ∃ Ex : Finset ι,
      (Ex.card : ℝ) ≤ εc n * S.card ∧
      (∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c₃ * F.P u (w v) ≤
        ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
          ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e) ∧
      ∀ u, ¬ F.ex u → u ∉ Ex → ∑ v ∈ S ∪ Ex, F.P u (w v) ≤ 1 / 2 :=
    fun w hw S hS => Fav w hw S (le_trans (by exact_mod_cast hS) RsR.le)
  have Aex : ∀ y ∈ A, F.ex y := fun y hy => by rw [Fex]; exact Acc.subA hy
  have Zen : ∀ y ∈ Z, F.en y := fun y hy => by rw [Fen]; exact Acc.subZ hy
  have accA : ∀ v, ¬ F.ex v → c * χ ≤ iterP F.P t (ind A) v := by
    intro v hv
    rw [Fex] at hv
    rw [FP]
    exact Acc.accA v hv
  have accZ : ∀ v, ¬ F.en v → c * χ ≤ iterP (fun a b => F.P b a) t (ind Z) v := by
    intro v hv
    rw [Fen] at hv
    rw [FP]
    exact Acc.accZ v hv
  -- the two families of actions
  set cc : ℝ := 2 / c₃ with hcc
  have cc0 : 0 ≤ cc := by positivity
  set cs : ℝ := (1 / (gmin : ℝ)) ^ 3 * (1 / (c₃ ^ t * (c * χ / 2)) ^ 2) ^ 3 with hcs
  have cs0 : 0 ≤ cs := by positivity
  have r1 : 1 ≤ r := by omega
  set Ec := cycDefects F Rs r r1 rk cc cc0 with hEc
  set Es := segDefects F Rs t t0 A Z cs cs0 with hEs
  let E : Defects F (Dc ι (SCirc lev R) Rs r ⊕ Ds ι (SCirc lev R) Rs t) :=
    { valid := fun w => Sum.elim (Ec.valid w) (Es.valid w)
      supp := fun w => Sum.elim (Ec.supp w) (Es.supp w)
      circ := Sum.elim Ec.circ Es.circ
      coef := Sum.elim Ec.coef Es.coef
      idx := Sum.elim Ec.idx Es.idx
      coef0 := fun d => by cases d <;> exact (by first | exact Ec.coef0 _ | exact Es.coef0 _)
      nodup := fun w d h => by
        cases d
        · exact Ec.nodup w _ h
        · exact Es.nodup w _ h
      live := fun w d h => by
        cases d
        · exact Ec.live w _ h
        · exact Es.live w _ h
      idx_mem := fun w d h => by
        cases d
        · exact Ec.idx_mem w _ h
        · exact Es.idx_mem w _ h
      loc := fun w hw w' hw' d h ag => by
        cases d
        · exact Ec.loc w hw w' hw' _ h ag
        · exact Es.loc w hw w' hw' _ h ag }
  set s : ℕ := Rs + (r + 3 * (2 * t)) * N with hs
  set CycB : ℝ := (Rs + 1) * (F.C₂ ^ r * η * (Rs + 1 + r * (2 * N * L))) with hCyc
  set SegB : ℝ := (Rs + 1) * (F.C₂ ^ (6 * t) * (4 + 6 * t + 12 * t * L * N)) with hSeg
  have C2F : F.C₂ = C₂ := FC
  have CycB0 : 0 ≤ CycB := by rw [hCyc, C2F]; positivity
  have SegB0 : 0 ≤ SegB := by rw [hSeg, C2F]; positivity
  set G : ℝ := cy * CycB + cs * SegB with hG'
  have hGG0 : 0 ≤ G := add_nonneg (mul_nonneg cy0 CycB0) (mul_nonneg cs0 SegB0)
  have sle : (s : ℝ) ≤ (1 + r + 6 * t) * x ^ (bn : ℝ) := by
    have m1bn : (m1 : ℝ) ≤ bn := by
      have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
      linarith
    have NR : (N : ℝ) ≤ Rs := by
      rw [RsR]; exact Nle.trans (Real.rpow_le_rpow_of_exponent_le x1 m1bn)
    rw [← RsR, hs]
    push_cast
    have : ((r : ℝ) + 3 * (2 * t)) * N ≤ ((r : ℝ) + 3 * (2 * t)) * Rs :=
      mul_le_mul_of_nonneg_left NR (by positivity)
    linarith
  have s0 : 0 < s := by omega
  have tot : (s : ℝ) * G ≤ KK * x ^ (-1 - M) := by
    have R2 : (Rs : ℝ) + 1 ≤ 2 * x ^ (bn : ℝ) := by
      have : (1 : ℝ) ≤ Rs := by exact_mod_cast R1
      rw [← RsR]; linarith
    set W : ℝ := x ^ (m1 : ℝ) * x ^ (B + D + 4) with hW
    have W1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow x1 (Nat.cast_nonneg _)) (Real.one_le_rpow x1 (by linarith))
    have NL : (N : ℝ) * L ≤ 2 * W := by
      have := mul_le_mul Nle Lle (Nat.cast_nonneg _) (Real.rpow_nonneg x0.le _)
      rw [hW]; linarith
    -- cycles
    have cyc : (s : ℝ) * (cy * CycB) ≤ (1 + r + 6 * t) * (cy * (2 * C₂ ^ r * (2 + 4 * r))) *
        x ^ (-1 - M) := by
      have inner : (Rs : ℝ) + 1 + r * (2 * N * L) ≤ (2 + 4 * r) * (x ^ (bn : ℝ) * W) := by
        have b1 : (1 : ℝ) ≤ x ^ (bn : ℝ) := Real.one_le_rpow x1 (Nat.cast_nonneg _)
        have h1 : (Rs : ℝ) + 1 ≤ 2 * (x ^ (bn : ℝ) * W) :=
          R2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) W1)
            zero_le_two)
        have h2 : (r : ℝ) * (2 * N * L) ≤ (4 * r) * (x ^ (bn : ℝ) * W) := by
          have h3 : (2 : ℝ) * N * L ≤ 4 * (x ^ (bn : ℝ) * W) := by
            have := le_mul_of_one_le_left (by linarith : (0:ℝ) ≤ W) b1
            linarith
          have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) r)
          linarith
        linarith
      have h1 : CycB ≤ (2 * x ^ (bn : ℝ)) * (C₂ ^ r * η * ((2 + 4 * r) * (x ^ (bn : ℝ) * W))) := by
        rw [hCyc, C2F]
        exact mul_le_mul R2 (mul_le_mul_of_nonneg_left inner (by positivity)) (by positivity)
          (by positivity)
      have h2 := mul_le_mul sle (mul_le_mul_of_nonneg_left h1 cy0) (mul_nonneg cy0 CycB0)
        (by positivity)
      have expo : x ^ (bn : ℝ) * x ^ (bn : ℝ) * x ^ (bn : ℝ) * W * η ≤ x ^ (-1 - M) := by
        rw [hW, hη, ← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_add x0,
          ← Real.rpow_add x0, ← Real.rpow_add x0]
        refine Real.rpow_le_rpow_of_exponent_le x1 ?_
        have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ bn := Nat.cast_nonneg _
        rw [hp]; linarith
      refine h2.trans (le_of_eq_of_le (show _ = (1 + r + 6 * t) * (cy * (2 * C₂ ^ r * (2 + 4 * r))) *
        (x ^ (bn : ℝ) * x ^ (bn : ℝ) * x ^ (bn : ℝ) * W * η) by ring) ?_)
      exact mul_le_mul_of_nonneg_left expo (by positivity)
    -- segments
    have seg : (s : ℝ) * (cs * SegB) ≤
        (1 + r + 6 * t) * (sg * (2 * C₂ ^ (6 * t) * (4 + 6 * t + 24 * t))) * x ^ (-1 - M) := by
      set Y : ℝ := x ^ (-(bn : ℝ)) with hY
      set Z6 : ℝ := x ^ (6 * d) with hZ
      have csle : cs ≤ sg * (Y * Y * Y) * Z6 := by
        have g1 : 1 / (gmin : ℝ) ≤ (80 * k) * Y := by
          have h1 : (0 : ℝ) < Rs / (80 * k) := by
            have : (0 : ℝ) < Rs := by exact_mod_cast R1
            positivity
          refine (one_div_le_one_div_of_le h1 glow).trans_eq ?_
          rw [hY, Real.rpow_neg x0.le, ← RsR]
          field_simp
        have g2 : 1 / (c₃ ^ t * (c * χ / 2)) ^ 2 = 1 / (c₃ ^ t * (c / 2)) ^ 2 * x ^ (2 * d) := by
          have e : (χ ^ 2)⁻¹ = x ^ (2 * d) := by
            rw [hχ, ← Real.rpow_natCast (x ^ (-d)), ← Real.rpow_mul x0.le, ← Real.rpow_neg x0.le]
            congr 1; push_cast; ring
          rw [← e]
          field_simp
        have e6 : (x ^ (2 * d)) ^ 3 = Z6 := by
          rw [hZ, ← Real.rpow_natCast (x ^ (2 * d)), ← Real.rpow_mul x0.le]
          congr 1; push_cast; ring
        rw [hcs, g2, mul_pow (1 / (c₃ ^ t * (c / 2)) ^ 2), e6, hsg]
        have h3 := pow_le_pow_left₀ (by positivity) g1 3
        refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg (by positivity)
          (Real.rpow_nonneg x0.le _))).trans_eq ?_
        ring
      have inner : 4 + 6 * (t : ℝ) + 12 * t * L * N ≤ (4 + 6 * t + 24 * t) * W := by
        have h1 : 4 + 6 * (t : ℝ) ≤ (4 + 6 * t) * W := le_mul_of_one_le_right (by positivity) W1
        have h2 : 12 * (t : ℝ) * L * N ≤ 24 * t * W := by
          have := mul_le_mul_of_nonneg_left NL (show (0:ℝ) ≤ 12 * t by positivity)
          linarith
        linarith
      have h1 : SegB ≤ (2 * x ^ (bn : ℝ)) * (C₂ ^ (6 * t) * ((4 + 6 * t + 24 * t) * W)) := by
        rw [hSeg, C2F]
        exact mul_le_mul R2 (mul_le_mul_of_nonneg_left inner (by positivity)) (by positivity)
          (by positivity)
      have Y0 : 0 ≤ Y := Real.rpow_nonneg x0.le _
      have Z0 : 0 ≤ Z6 := Real.rpow_nonneg x0.le _
      have h2 := mul_le_mul sle (mul_le_mul csle h1 SegB0 (mul_nonneg (mul_nonneg sg0
        (mul_nonneg (mul_nonneg Y0 Y0) Y0)) Z0)) (mul_nonneg cs0 SegB0) (by positivity)
      have one : x ^ (bn : ℝ) * Y = 1 := by
        rw [hY, ← Real.rpow_add x0, add_neg_cancel, Real.rpow_zero]
      have expo : Y * Z6 * W ≤ x ^ (-1 - M) := by
        rw [hY, hZ, hW, ← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_add x0]
        refine Real.rpow_le_rpow_of_exponent_le x1 ?_
        have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
        linarith
      refine h2.trans (le_of_eq_of_le (show _ = (1 + r + 6 * t) *
        (sg * (2 * C₂ ^ (6 * t) * (4 + 6 * t + 24 * t))) *
        ((x ^ (bn : ℝ) * Y) * (x ^ (bn : ℝ) * Y) * (Y * Z6 * W)) by ring) ?_)
      rw [one, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left expo (by positivity)
    rw [hG', mul_add, hKK]
    refine (add_le_add cyc seg).trans_eq ?_
    ring
  have GK : G ≤ KK * x ^ (-1 - M) :=
    (le_mul_of_one_le_left hGG0 (by exact_mod_cast s0)).trans tot
  have KM : ∀ q : ℝ, 0 ≤ q → q ≤ 16 → q * (KK * x ^ (-1 - M)) ≤ x ^ (-M) := by
    intro q q0 q16
    have e : x ^ (-1 - M) = x⁻¹ * x ^ (-M) := by
      rw [sub_eq_add_neg, Real.rpow_add x0, Real.rpow_neg_one]
    have h1 : q * KK ≤ x := by
      have := mul_le_mul_of_nonneg_right q16 KK0
      linarith
    have h2 : q * KK * x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one x0]; exact h1
    rw [e, show q * (KK * (x⁻¹ * x ^ (-M))) = (q * KK * x⁻¹) * x ^ (-M) by ring]
    exact mul_le_of_le_one_left xM.le h2
  have small : 16 * (s : ℝ) * G ≤ 1 := by
    have h1 := (mul_le_mul_of_nonneg_left tot (show (0 : ℝ) ≤ 16 by norm_num)).trans
      (KM 16 (by norm_num) le_rfl)
    rw [mul_assoc]
    exact h1.trans (Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith))
  have G4 : 4 * G ≤ x ^ (-M) :=
    (mul_le_mul_of_nonneg_left GK (show (0 : ℝ) ≤ 4 by norm_num)).trans
      (KM 4 (by norm_num) (by norm_num))
  have sxs : x ^ (-((bn : ℝ) + 1)) ≤ 1 / (2 * (s : ℝ)) := by
    have sR : (0 : ℝ) < s := by exact_mod_cast s0
    rw [Real.rpow_neg x0.le, ← one_div]
    refine one_div_le_one_div_of_le (mul_pos two_pos sR) ?_
    rw [Real.rpow_add x0, Real.rpow_one]
    have h1 := mul_le_mul_of_nonneg_left sle (show (0 : ℝ) ≤ 2 by norm_num)
    have h2 := mul_le_mul_of_nonneg_right es (Real.rpow_nonneg x0.le (bn : ℝ))
    rw [mul_comm (x ^ (bn : ℝ)) x]
    refine h1.trans (le_of_eq_of_le (by ring) h2)
  have Fne : F.Om.Nonempty := by
    obtain ⟨h, _, hh⟩ := exists_ne_zero_of_sum_ne_zero (PL.sum_one.trans_ne one_ne_zero)
    exact ⟨h, by rw [FOm]; exact (law_supp Wi Fw ν (fun s => (O s).νs) hh).1⟩
  have hfree : ∀ w ∈ F.Om, ∀ d, E.valid w d → ∀ y ∈ E.supp w d, ¬ F.ex y := by
    intro w _ d hd y hy
    cases d with
    | inl d =>
      rcases mem_union.1 (show y ∈ cycSet w d.1 d.2.1 ∪ univ.biUnion fun i => F.U (d.2.2 i) from hy)
        with h | h
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 h
        exact hd.2.free m (mem_range.1 hm)
      · obtain ⟨i, _, h⟩ := mem_biUnion.1 h
        exact FU _ _ h
    | inr d =>
      rcases mem_union.1 (show y ∈ segSet Rs w d.1 ∪ univ.biUnion fun j => F.U (d.2.2 j) from hy)
        with h | h
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 h
        exact hd.2.free m (mem_range.1 hm)
      · obtain ⟨i, _, h⟩ := mem_biUnion.1 h
        exact FU _ _ h
  have supps : ∀ w ∈ F.Om, ∀ d, E.valid w d → (E.supp w d).card ≤ s := by
    intro w _ d hd
    cases d with
    | inl d =>
      change (cycSupp F Rs r w d).card ≤ s
      refine (cycSupp_card F Rs r).trans ?_
      rw [hs]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    | inr d =>
      change (segSupp F Rs t w d).card ≤ s
      refine (segSupp_card F Rs t).trans ?_
      rw [hs]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have kernel : ∀ w ∈ F.Om, ¬ (∀ y, ∃ m, F.ex ((w : ι → ι)^[m] y)) →
      ∃ (y : ι) (q : (Dc ι (SCirc lev R) Rs r ⊕ Ds ι (SCirc lev R) Rs t) → ℝ),
      (∀ d, 0 ≤ q d) ∧ ∑ d, q d = 1 ∧
      ∀ d, q d ≠ 0 → E.valid w d ∧ E.idx d = y ∧ q d ≤ E.coef d * wt F w (E.circ d) := by
    intro w hw bad
    push Not at bad
    obtain ⟨y, hy⟩ := bad
    set f : ι → ι := ⇑w with hf
    set l := Function.minimalPeriod f y with hl
    have per : y ∈ Function.periodicPts f := by
      refine ⟨orderOf w, orderOf_pos w, ?_⟩
      change f^[orderOf w] y = y
      rw [hf, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    have l0 : 0 < l := Function.minimalPeriod_pos_of_mem_periodicPts per
    have lp : f^[l] y = y := Function.iterate_minimalPeriod
    have inj : ∀ i < l, ∀ j < l, f^[i] y = f^[j] y → i = j := fun i hi j hj h =>
      Function.iterate_injOn_Iio_minimalPeriod hi hj h
    have free : ∀ m, ¬ F.ex (f^[m] y) := hy
    by_cases hlR : l ≤ Rs
    · have kl : k ≤ l := by
        have h := lev_iter F hw l y
        rw [← hf, lp] at h
        have : (l : ZMod k) = 0 := by
          have := congrArg (fun z => z - F.lev y) h
          simpa using this.symm
        exact Nat.le_of_dvd l0 ((ZMod.natCast_eq_zero_iff _ _).1 this)
      obtain ⟨y₀, q, q0, q1, qs⟩ := cyc_kernel F Rs r cc hw c30 hcc εr (le_trans rk kl) hlR l0 lp
        inj free (avail w hw)
      refine ⟨y₀, Sum.elim q 0, fun d => ?_, ?_, fun d hd => ?_⟩
      · cases d
        · exact q0 _
        · exact le_rfl
      · rw [Fintype.sum_sum_type]
        simp [q1]
      · cases d with
        | inl d =>
          obtain ⟨v, i, b⟩ := qs d hd
          exact ⟨⟨hw, v⟩, i, b⟩
        | inr d => exact absurd rfl hd
    · have inj' : ∀ i ≤ Rs, ∀ j ≤ Rs, f^[i] y = f^[j] y → i = j := fun i hi j hj h =>
        inj i (by omega) j (by omega) h
      obtain ⟨q, q0, q1, qs⟩ := seg_kernel F A Z Rs t w t0 hw c30 (mul_pos c0 χ0) ε'0 R1 g0 k6
        hlen count ε1 inj' free (avail w hw) accA accZ lossA lossZ
      refine ⟨y, Sum.elim 0 q, fun d => ?_, ?_, fun d hd => ?_⟩
      · cases d
        · exact le_rfl
        · exact q0 _
      · rw [Fintype.sum_sum_type]
        simp [q1]
      · cases d with
        | inl d => exact absurd rfl hd
        | inr d =>
          obtain ⟨v, i, b⟩ := qs d hd
          exact ⟨⟨hw, v⟩, i, b⟩
  have count : ∀ v, ∀ z ∈ F.Om, ∀ Df : Finset (Dc ι (SCirc lev R) Rs r ⊕ Ds ι (SCirc lev R) Rs t),
      (∀ d ∈ Df, ∃ h ∈ F.Om, E.valid h d ∧ v ∈ E.supp h d ∧ h * tl F (E.circ d) = z) →
      ∑ d ∈ Df, E.coef d * wt F z ((E.circ d).map F.rev) ≤ G := by
    intro v z hz Df hD
    have e : Df = Df.toLeft.disjSum Df.toRight := (toLeft_disjSum_toRight).symm
    rw [e, sum_disjSum, hG']
    refine add_le_add ?_ ?_
    · change ∑ d ∈ Df.toLeft, cy * wt F z ((List.ofFn d.2.2).map F.rev) ≤ cy * CycB
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (cyc_count F Rs r η η0 r0 hr disp L1 hz v _
        (fun d hd => ?_) rk) cy0
      obtain ⟨h, hh, hv, vm, ht⟩ := hD _ (mem_toLeft.1 hd)
      exact ⟨h, hh, hv.2, vm, ht⟩
    · change ∑ d ∈ Df.toRight, cs * wt F z ((segCirc Rs t d).map F.rev) ≤ cs * SegB
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (seg_count F A Z Rs t z v t0 hz Zen Aex L1 _
        (fun d hd => ?_)) cs0
      obtain ⟨h, hh, hv, vm, ht⟩ := hD _ (mem_toRight.1 hd)
      exact ⟨h, hh, hv.2, vm, ht⟩

  obtain ⟨Act, _, _, S, mu, pa, kap, ind_, Hy, hOm, hmu, hfr⟩ :=
    actions_hyp E Fne s G hGG0 supps hfree kernel count small
  have pos : ∀ h : Equiv.Perm ι, h ∈ F.Om ↔ μ h ≠ 0 := by
    intro h
    constructor
    · intro hh
      rw [hμ, ← Fmu h hh]
      exact (F.mu_pos h hh).ne'
    · intro hh
      rw [FOm]
      exact (law_supp Wi Fw ν (fun s => (O s).νs) hh).1
  refine repairOK_of_witness R Ps n M ((bn : ℝ) + 1) εn μ PL.sum_one S mu pa kap ind_ (good F) s G Hy
    (fun w => ?_) (fun h hh => ?_) (fun h hh => ?_) (fun h gd y => ?_) (fun q _ => ?_) s0 sxs G4 ?_
  · rw [hOm]
    exact ⟨fun ⟨h, hh, e⟩ => ⟨h, (pos h).1 hh, e⟩, fun ⟨h, hh, e⟩ => ⟨h, (pos h).2 hh, e⟩⟩
  · have hm := (pos h).2 hh
    rw [hmu h hm, Fmu h hm]
  · have hm := (pos h).2 hh
    rw [FOm] at hm
    exact mem_Om.1 hm
  · obtain ⟨m, hm⟩ := gd y
    rw [Fex] at hm
    refine ⟨(h ^ m) y, ⟨(m : ℤ), by rw [zpow_natCast]⟩, ?_⟩
    rwa [Equiv.Perm.coe_pow]
  · refine disjoint_left.2 fun y hy he => hfr q y hy ?_
    rw [Fex]; exact he
  · have := εc0 n
    rw [hεn]; linarith

end Realization.Landmarks

namespace Realization.Landmarks

/-- The assembly step, with one unit of slack asked from the couplings. The conclusion is `StepLandmarks`. -/
theorem stepLandmarks_of_nine (h : StepCouplingsC 9) : StepLandmarks :=
  stepLandmarks_of_couplings (by norm_num) (by norm_num : (9 : ℝ) < 10) h

/-- From `StepCouplings`: everything, with `11` instead of `10` in the concentration. -/
theorem stepLandmarksC_eleven (h : StepCouplings) : StepLandmarksC 11 :=
  stepLandmarks_of_couplings (by norm_num) (by norm_num : (10 : ℝ) < 11) h

/-- The chain of steps with the assembly of the landmarks proved. -/
theorem realization_of_steps_nine (hSlice : StepSlicing) (hCoup : StepCouplingsC 9)
    (hSys : StepSystemAssembly) (hOne : StepOneClass) (hRed : StepReduction) : RealizationTheorem :=
  realization_of_approximate
    (hRed (stepCouplings_of_C (by norm_num) hCoup)
      (hOne hSlice (hSys (stepLandmarks_of_nine hCoup))))

end Realization.Landmarks
