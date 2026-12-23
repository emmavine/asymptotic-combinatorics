module

public import RuskeySavage.Landmarks.BuildFrame
public import RuskeySavage.Landmarks.CycleCount
public import RuskeySavage.Landmarks.SegmentCount
public import RuskeySavage.Landmarks.LostMass

@[expose] public section

/-!
# The landmark theorem
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Combined

open Finset SimpleGraph RuskeySavage Combined Combined.Landmarks Filter Topology

namespace Landmarks

lemma eventually_const_le (K y : ℝ) (hy : 0 < y) : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ) ^ y :=
  ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

/-- `K (log n) n^{-a} ≤ n^{-a/2}` for large `n`, in the form used for the walks. -/
lemma eventually_theta (a : ℝ) (ha : 0 < a) (bn t : ℕ) : ∀ᶠ n : ℕ in atTop,
    8 * 2 ^ 2 * Real.logb 2 (2 * (((n ^ bn : ℕ) : ℝ) * (2 * n) ^ t)) * (n : ℝ) ^ (-a) ≤
      (n : ℝ) ^ (-(a / 2)) := by
  set K : ℝ := 32 * ((t : ℝ) + 1 + (bn + t) * Real.logb 2 1) with hK
  have h1 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (a / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith : 0 < a / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h3 := (h2.const_mul (32 * ((t : ℝ) + 1))).add
    (h1.const_mul (32 * ((bn : ℝ) + t) / Real.log 2))
  simp only [mul_zero, add_zero] at h3
  filter_upwards [h3.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n hn n1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have e : Real.logb 2 (2 * (((n ^ bn : ℕ) : ℝ) * (2 * n) ^ t)) =
      ((t : ℝ) + 1) + ((bn : ℝ) + t) * (Real.log n / Real.log 2) := by
    have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [Real.logb, Nat.cast_pow, mul_pow, Real.log_mul two_ne_zero (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    field_simp
    ring
  have split : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-(a / 2)) * (n : ℝ) ^ (-(a / 2)) := by
    rw [← Real.rpow_add n0]; congr 1; ring
  rw [e, split]
  have p : 0 ≤ (n : ℝ) ^ (-(a / 2)) := Real.rpow_nonneg n0.le _
  refine le_of_eq_of_le (show _ = (32 * ((t : ℝ) + 1) * (n : ℝ) ^ (-(a / 2)) +
      32 * ((bn : ℝ) + t) / Real.log 2 * (Real.log n / (n : ℝ) ^ (a / 2))) *
      (n : ℝ) ^ (-(a / 2)) from ?_) (mul_le_of_le_one_left p hn)
  rw [Real.rpow_neg n0.le]
  ring

end Landmarks

/-- **The landmark theorem.** -/
theorem stepLandmarks : StepLandmarks := by
  classical
  intro a B d t ha hB hd heven hat
  obtain ⟨C₂, c₃, C20, c30, H⟩ := circ_out
  obtain ⟨C₁, H⟩ := H a B ha hB
  set m1 := ⌈C₁⌉₊ with hm1
  set bn := ⌈6 * d + 2 * m1 + 2 * B + 30⌉₊ with hbn
  have bnR : 6 * d + 2 * m1 + 2 * B + 30 ≤ (bn : ℝ) := Nat.le_ceil _
  set p : ℝ := 4 * bn + 4 * m1 + 2 * B + 30 with hp
  have p0 : 0 < p := by positivity
  obtain ⟨r0, hdisp⟩ := toolDispersionSeq a p ha p0
  set r := 2 * r0 + 1 with hr
  have t0 : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    rw [this] at hat
    simp at hat
    linarith
  obtain ⟨h2, th⟩ : ∃ h, t = 2 * h := by
    obtain ⟨h, e⟩ := heven; exact ⟨h, by omega⟩
  refine ⟨max (max 3 (6 * t)) r, fun k hk c C c0 C0 => ?_⟩
  have k3 : 3 ≤ k := by omega
  have k6 : 6 * t ≤ k := by omega
  have rk : r ≤ k := by omega
  haveI : NeZero k := ⟨by omega⟩
  have bn1 : 1 ≤ bn := by
    have : (1 : ℝ) ≤ bn := by
      have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  obtain ⟨ε, hε, n₁, H⟩ := H bn bn1
  obtain ⟨n₂, hdisp⟩ := hdisp 2 one_le_two
  -- the constants
  set δ : ℝ := c / (800 * t * k * (C + 1)) with hδ
  have tR : (0 : ℝ) < t := by exact_mod_cast t0
  have kR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have δ0 : 0 < δ := by positivity
  set cy : ℝ := (2 / c₃) ^ r with hcy
  set sg : ℝ := (80 * k) ^ 3 * (1 / (c₃ ^ t * (c / 2)) ^ 2) ^ 3 with hsg
  have cy0 : 0 ≤ cy := by positivity
  have sg0 : 0 ≤ sg := by positivity
  set KK : ℝ := (1 + r + 6 * t) * (cy * (2 * C₂ ^ r * (2 + 4 * r)) +
    sg * (2 * C₂ ^ (6 * t) * (4 + 6 * t + 24 * t))) with hKK
  have KK0 : 0 ≤ KK := by positivity
  -- the thresholds
  have ev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ n₂ ≤ n ∧ 1000 * k + 20 * t + 20 ≤ n ∧
      |ε n| ≤ min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) ∧
      (8 * 2 ^ 2 * Real.logb 2 (2 * (((n ^ bn : ℕ) : ℝ) * (2 * n) ^ t)) * (n : ℝ) ^ (-a) ≤
        (n : ℝ) ^ (-(a / 2))) ∧
      1 / δ ^ 2 ≤ (n : ℝ) ^ (a / 2) ∧ 1 / δ ^ 2 ≤ (n : ℝ) ^ (4 : ℝ) ∧
      4 * KK + 1 ≤ (n : ℝ) ^ (1 : ℝ) := by
    have eε : ∀ᶠ n : ℕ in atTop, |ε n| ≤ min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) := by
      have h := hε.abs
      rw [abs_zero] at h
      have pos : (0 : ℝ) < min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) := by
        have h1 : (0 : ℝ) < r := Nat.cast_pos.2 (show 0 < r by omega)
        exact lt_min (one_div_pos.2 (mul_pos (by norm_num) kR))
          (one_div_pos.2 (mul_pos two_pos h1))
      exact h.eventually_le_const pos
    filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂,
      eventually_ge_atTop (1000 * k + 20 * t + 20), eε, eventually_theta a ha bn t,
      eventually_const_le (1 / δ ^ 2) (a / 2) (by linarith),
      eventually_const_le (1 / δ ^ 2) 4 (by norm_num),
      eventually_const_le (4 * KK + 1) 1 one_pos] with n h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, fun n hn M o P Lk ι _ inn out lev R Ws A Z D Acc => ?_⟩
  obtain ⟨e1, e2, e3, eε, eθ, eδ1, eδ2, eK⟩ := hn₀ n hn
  have n1 : 1 ≤ n := by omega
  set x : ℝ := (n : ℝ) with hx
  have x1 : 1 ≤ x := by rw [hx]; exact_mod_cast n1
  have x0 : 0 < x := lt_of_lt_of_le zero_lt_one x1
  -- the sectors
  have outs : ∀ s : Sec k o, Nonempty (CircOut
      (fun (u : Rows o out lev R s) (v : Cols o inn lev R s) => secW Ws inn out u.1 v.1)
      ⌈x ^ (B + 4)⌉₊ (n ^ bn) C₁ C₂ c₃ (ε n) n) := by
    intro s
    refine H n e1 (Rows o out lev R s) (Cols o inn lev R s) inferInstance inferInstance
      inferInstance inferInstance (fun u => (out u.1).1) (fun v => (inn v.1).1) _ ?_ ?_
      (sec_row D s) (sec_col D s) (fun u v => ⟨D.nonneg _, D.max_le _⟩) (sec_gap D s)
      (fun u v h => (key D h).2.2.2.2) (fun y => ?_) (fun y => ?_)
    · refine (D.two_rows s.1.1 s.1.2 s.2).trans_eq ?_
      exact (Fintype.card_of_subtype _ (fun y => by simp)).symm
    · have h : Fintype.card (Rows o out lev R s) ≤ Fintype.card (V n × Bool) :=
        Fintype.card_le_of_injective (fun u => out u.1) fun a b h =>
          Subtype.ext (D.pieces.out_inj h)
      refine h.trans ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · have := two_per (n := n) (fun u : Rows o out lev R s => out u.1)
        (fun a b h => Subtype.ext (D.pieces.out_inj h)) y
      exact_mod_cast le_of_eq_of_le (by congr 1) this
    · have := two_per (n := n) (fun v : Cols o inn lev R s => inn v.1)
        (fun a b h => Subtype.ext (D.pieces.inn_inj h)) y
      exact_mod_cast le_of_eq_of_le (by congr 1) this
  obtain ⟨F, FP, Fex, Fen, FC, FL, FN, FOm, Fav⟩ := frame_exists D n1 C20.le outs
  -- it is enough to find a good state
  suffices main : ∃ w ∈ F.Om, ∀ y, ∃ m, F.ex ((w : ι → ι)^[m] y) by
    obtain ⟨w, hw, good⟩ := main
    rw [FOm, mem_Omega] at hw
    refine ⟨w, hw.1, hw.2, fun y => ?_⟩
    obtain ⟨m, hm⟩ := good y
    rw [Fex] at hm
    refine ⟨(w ^ m) y, ⟨(m : ℤ), by rw [zpow_natCast]⟩, ?_⟩
    rwa [Equiv.Perm.coe_pow]
  set Rs := n ^ bn with hRs
  set N := F.N with hN
  set L := F.L with hL
  have Rn : n ≤ Rs := le_self_pow₀ n1 (by omega)
  have R1 : 1 ≤ Rs := by omega
  have RsR : ((Rs : ℕ) : ℝ) = x ^ (bn : ℝ) := by rw [Real.rpow_natCast, hRs, Nat.cast_pow]
  have L1 : 1 ≤ L := by
    rw [FL]
    exact Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos x0 _)
  have Lle : (L : ℝ) ≤ 2 * x ^ (B + 4) := by
    rw [FL]
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg x0.le (B + 4))
    have h2 : (1 : ℝ) ≤ x ^ (B + 4) := Real.one_le_rpow x1 (by linarith)
    linarith
  have Nle : (N : ℝ) ≤ x ^ (m1 : ℝ) := by
    rw [FN]
    refine (Nat.floor_le (Real.rpow_nonneg x0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
  -- the walks
  have G0 := geo D n1
  have FG : Geo F.P (fun y => (out y).1) (fun y => (inn y).1) (x ^ (-a)) := FP ▸ G0
  set η : ℝ := x ^ (-p) with hη
  have η0 : 0 ≤ η := Real.rpow_nonneg x0.le _
  have disp : ∀ j ≥ r0, ∀ u z : ι, iterP F.P j (dlt z) u ≤ η := by
    intro j hj u z
    have h := hdisp n e2 ι inferInstance (fun _ y => (out y).1) (fun _ y => (inn y).1) (fun _ => F.P)
      (fun _ u v => ⟨FG.step.nonneg u v, (FG.step.small u v).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg x0.le _) one_le_two)⟩)
      (fun _ => FG.step.row) (fun _ => FG.step.col) (fun _ => FG.step.adj)
      (fun _ y => ⟨FG.step.fib_d y, FG.step.fib_a y⟩)
      (fun _ u => by
        constructor
        · have := FG.outdeg u
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
          exact le_of_eq_of_le (by congr 2) this
        · have := FG.indeg u
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
          exact le_of_eq_of_le (by congr 2) this)
      j hj u z
    rw [seqP_eq_iterP] at h
    exact h
  -- losses
  set χ : ℝ := x ^ (-d) with hχ
  have χ0 : 0 < χ := Real.rpow_pos_of_pos x0 _
  set θ : ℝ := x ^ (-(a / 2)) with hθ
  have θ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith)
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
  have indeq : ∀ X : Finset ι, indS X = ind X := fun X => by
    funext y; unfold indS ind; congr
  have supA : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v, iterP F.P j (ind A) v ≤ C * χ := by
    intro j h1 h2 v
    have h := Acc.sup j h1 h2 v v
    rw [FP, ← indeq]
    refine le_trans (le_add_of_nonneg_right ?_) h
    exact iterP_nn (fun a b => D.nonneg _) (fun y => by unfold indS; split_ifs <;> norm_num) _ _
  have supZ : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v,
      iterP (fun a b => F.P b a) j (ind Z) v ≤ C * χ := by
    intro j h1 h2 v
    have h := Acc.sup j h1 h2 v v
    rw [FP, ← indeq]
    refine le_trans (le_add_of_nonneg_left ?_) h
    exact iterP_nn (fun a b => D.nonneg _) (fun y => by unfold indS; split_ifs <;> norm_num) _ _
  have lossA : ∀ U F0 : Finset ι, U.card ≤ Rs → F0.card ≤ 4 * Rs →
      ∑ u ∈ U, (iterP F.P t (ind A) u - iterP (restr F.P F0) t (ind A) u) ≤ ηl :=
    fun U F0 hU hF => loss_bound F.P _ _ FG.step (Real.rpow_nonneg x0.le _) n1 FG.outdeg A t Rs R1
      θ eθ θ1 δ0.le χ0.le C0.le θs θd supA U F0 hU hF
  have FGt : Proofs.StepHyp n 2 (x ^ (-a)) (fun a b => F.P b a) (fun y => (inn y).1)
      (fun y => (out y).1) :=
    ⟨fun u v => FG.step.nonneg v u, fun u v => FG.step.small v u, FG.step.col, FG.step.row,
      fun u v h => (FG.step.adj v u h).symm, FG.step.fib_a, FG.step.fib_d⟩
  have lossZ : ∀ U F0 : Finset ι, U.card ≤ Rs → F0.card ≤ 4 * Rs →
      ∑ u ∈ U, (iterP (fun a b => F.P b a) t (ind Z) u -
        iterP (restr (fun a b => F.P b a) F0) t (ind Z) u) ≤ ηl :=
    fun U F0 hU hF => loss_bound _ _ _ FGt (Real.rpow_nonneg x0.le _) n1 FG.indeg Z t Rs R1
      θ eθ θ1 δ0.le χ0.le C0.le θs θd supZ U F0 hU hF
  -- the windows
  set ε' : ℝ := max (ε n) 0 with hε'
  have ε'0 : 0 ≤ ε' := le_max_right _ _
  have ε'le : ε' ≤ min (1 / (100 * (k : ℝ))) (1 / (2 * (r : ℝ))) :=
    max_le ((le_abs_self _).trans eε) (le_min (one_div_nonneg.2 (mul_nonneg (by norm_num) kR.le))
      (one_div_nonneg.2 (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
  have εk : ε' ≤ 1 / (100 * k) := ε'le.trans (min_le_left _ _)
  have εr : ε' * r < 1 := by
    have h1 := ε'le.trans (min_le_right _ _)
    have rR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have ε1 : ε' ≤ 1 := by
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
  have count : (gmin : ℝ) + 2 * ε' * Rs + 4 * ηl / (c * χ) + 2 ≤ ((Rs / 10 / k : ℕ) : ℝ) := by
    have q1 : (gmin : ℝ) ≤ Rs / (40 * k) := by
      have := Nat.cast_div_le (m := Rs) (n := 40 * k) (α := ℝ)
      rw [hg]; exact_mod_cast this
    have q2 : 2 * ε' * Rs ≤ Rs / (50 * k) := by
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
      (Ex.card : ℝ) ≤ ε' * S.card ∧
      (∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c₃ * F.P u (w v) ≤
        ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
          ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e) ∧
      ∀ u, ¬ F.ex u → u ∉ Ex → ∑ v ∈ S ∪ Ex, F.P u (w v) ≤ 1 / 2 :=
    fun w hw S hS => Fav w hw S hS
  have Aex : ∀ y ∈ A, F.ex y := fun y hy => by rw [Fex]; exact Acc.A_exit y hy
  have Zen : ∀ y ∈ Z, F.en y := fun y hy => by rw [Fen]; exact Acc.Z_entry y hy
  have accA : ∀ v, ¬ F.ex v → c * χ ≤ iterP F.P t (ind A) v := by
    intro v hv
    rw [Fex] at hv
    rw [FP, ← indeq]
    exact Acc.accA v hv
  have accZ : ∀ v, ¬ F.en v → c * χ ≤ iterP (fun a b => F.P b a) t (ind Z) v := by
    intro v hv
    rw [Fen] at hv
    rw [FP, ← indeq]
    exact Acc.accZ v hv
  -- the two families of actions
  set cc : ℝ := 2 / c₃ with hcc
  have cc0 : 0 ≤ cc := by positivity
  set cs : ℝ := (1 / (gmin : ℝ)) ^ 3 * (1 / (c₃ ^ t * (c * χ / 2)) ^ 2) ^ 3 with hcs
  have cs0 : 0 ≤ cs := by positivity
  have r1 : 1 ≤ r := by omega
  set Ec := cycDefects F Rs r r1 rk cc cc0 with hEc
  set Es := segDefects F Rs t t0 A Z cs cs0 with hEs
  let E : Defects F (Dc ι (Circ o out lev R) Rs r ⊕ Ds ι (Circ o out lev R) Rs t) :=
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
  have small : 4 * (s : ℝ) * G < 1 := by
    have m1bn : (m1 : ℝ) ≤ bn := by
      have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
      linarith
    have NR : (N : ℝ) ≤ Rs := by
      rw [RsR]; exact Nle.trans (Real.rpow_le_rpow_of_exponent_le x1 m1bn)
    have sle : (s : ℝ) ≤ (1 + r + 6 * t) * x ^ (bn : ℝ) := by
      rw [← RsR, hs]
      push_cast
      have : ((r : ℝ) + 3 * (2 * t)) * N ≤ ((r : ℝ) + 3 * (2 * t)) * Rs :=
        mul_le_mul_of_nonneg_left NR (by positivity)
      linarith
    have R2 : (Rs : ℝ) + 1 ≤ 2 * x ^ (bn : ℝ) := by
      have : (1 : ℝ) ≤ Rs := by exact_mod_cast R1
      rw [← RsR]; linarith
    set W : ℝ := x ^ (m1 : ℝ) * x ^ (B + 4) with hW
    have W1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow x1 (Nat.cast_nonneg _)) (Real.one_le_rpow x1 (by linarith))
    have NL : (N : ℝ) * L ≤ 2 * W := by
      have := mul_le_mul Nle Lle (Nat.cast_nonneg _) (Real.rpow_nonneg x0.le _)
      rw [hW]; linarith
    -- cycles
    have cyc : (s : ℝ) * (cy * CycB) ≤ (1 + r + 6 * t) * (cy * (2 * C₂ ^ r * (2 + 4 * r))) *
        x ^ (-1 : ℝ) := by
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
      have expo : x ^ (bn : ℝ) * x ^ (bn : ℝ) * x ^ (bn : ℝ) * W * η ≤ x ^ (-1 : ℝ) := by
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
        (1 + r + 6 * t) * (sg * (2 * C₂ ^ (6 * t) * (4 + 6 * t + 24 * t))) * x ^ (-1 : ℝ) := by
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
      have expo : Y * Z6 * W ≤ x ^ (-1 : ℝ) := by
        rw [hY, hZ, hW, ← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_add x0]
        refine Real.rpow_le_rpow_of_exponent_le x1 ?_
        have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
        linarith
      refine h2.trans (le_of_eq_of_le (show _ = (1 + r + 6 * t) *
        (sg * (2 * C₂ ^ (6 * t) * (4 + 6 * t + 24 * t))) *
        ((x ^ (bn : ℝ) * Y) * (x ^ (bn : ℝ) * Y) * (Y * Z6 * W)) by ring) ?_)
      rw [one, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left expo (by positivity)
    have tot : (s : ℝ) * G ≤ KK * x ^ (-1 : ℝ) := by
      rw [hG', mul_add, hKK]
      refine (add_le_add cyc seg).trans_eq ?_
      ring
    have h1 : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
    have h2 : 4 * KK + 1 ≤ x := by rwa [Real.rpow_one] at eK
    have h3 : 4 * (KK * x⁻¹) < 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one x0]
      exact lt_of_lt_of_le (lt_add_one _) h2
    rw [h1] at tot
    linarith
  refine solve E ?_ s G hGG0 ?_ ?_ ?_ small
  · rw [FOm]; exact Omega_nonempty D
  · intro w _ d hd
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
  · -- the kernel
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
  · -- the weighted count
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

end Combined
