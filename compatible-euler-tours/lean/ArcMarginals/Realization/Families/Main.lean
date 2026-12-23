module

public import ArcMarginals.Realization.Families.Numerics

@[expose] public section

/-!
# The routed marks, and the assembly of the random network with the other ingredients
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset Filter Topology ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network
  Realization.RoutingMain Realization.System Realization.Routing

open Classical

/-- Averaging the visit bound of one routing over the law of its set of ends. -/
lemma avg {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {U : Fin 3 → ι → ι → ℝ} (hU : Mats U ftr)
    (q : Ω → ℝ) (f : Ω → ι → ℝ) {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, ∑ ω, q ω * f ω y ≤ c) (L : ℕ) (x : ι) :
    ∑ ω, q ω * (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (U i) τ (f ω) x) ≤ 288 * ((L + 1 : ℝ) * c) := by
  have lin : ∀ (i : Fin 3) τ, ∑ ω, q ω * iterP (U i) τ (f ω) x =
      iterP (U i) τ (fun y => ∑ ω, q ω * f ω y) x := by
    intro i τ
    induction τ generalizing x with
    | zero => rfl
    | succ τ ih =>
      change ∑ ω, q ω * ∑ y, U i x y * iterP (U i) τ (f ω) y =
        ∑ y, U i x y * iterP (U i) τ (fun y => ∑ ω, q ω * f ω y) y
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← ih y, mul_sum]
      exact sum_congr rfl fun ω _ => by ring
  have e : ∑ ω, q ω * (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (U i) τ (f ω) x) =
      96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), ∑ ω, q ω * iterP (U i) τ (f ω) x := by
    have e1 : ∀ ω, q ω * (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (U i) τ (f ω) x) =
        96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), q ω * iterP (U i) τ (f ω) x := by
      intro ω
      rw [mul_left_comm]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_sum]
    rw [sum_congr rfl fun ω _ => e1 ω, ← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun i _ => sum_comm
  rw [e]
  have each : ∀ i : Fin 3, ∀ τ ∈ range (L + 1), ∑ ω, q ω * iterP (U i) τ (f ω) x ≤ c := by
    intro i τ _
    rw [lin]
    exact it_le (hU.nonneg i) (hU.row i) c0 hf _ _
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => sum_le_sum (each i)
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans_eq ?_
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul, nsmul_eq_mul]
  push_cast; ring

set_option maxHeartbeats 4000000 in
theorem stepRoutedMass : StepRoutedMass := by
  intro a B D cd M H0 ha ha1 hB hD hcd hM
  obtain ⟨K⟩ := consts_exist (a := a) (B := B) (D := D) (M := M) H0 ha hB hD hM
  set F := K.F with hF
  set Jm := K.Jm
  set J3 := K.J3
  set J1 := K.J1
  set Hs := K.Hs
  set d := K.d
  set h := K.h
  set s1 := 3 * 1 * J1 + 2 * J1 with hs1
  have F3 : 3 ≤ F := by rw [hF, K.hF]; linarith
  refine ⟨d, K.e, 2 * h, Jm, K.d0, even_two_mul h, ?_, K.Jm1, K.eJ, Jm + J3 + 4,
    (3 * 1 * J1 + 2 * J1) + (1 * (1 + s1) * J3 + 2 * J3), fun k hk => ?_⟩
  · have := K.dt
    push_cast
    linarith
  refine ⟨1 / 4, 3, by norm_num, by norm_num, fun nn => ?_⟩
  -- the thresholds
  set C1 : ℝ := 48 * (16 * ((J1 + J3 : ℕ) : ℝ) * ((1 + s1 : ℕ) : ℝ) +
    2304 * ((J1 + J3 : ℕ) : ℝ) ^ 2 * ((1 + s1 : ℕ) : ℝ)) with hC1
  have C10 : 0 ≤ C1 := by positivity
  set big : ℝ := 200000 * ((k : ℝ) + 1) + 2 * (1 + s1 : ℕ) * 1000000 + (3 : ℝ) ^ h * 4 + (2 * cd) ^ h +
    2 * (D + 1) * Hs + 2 * h + 10 + ((2 * h + 1) * (200 * k + 2) + 1 : ℕ) with hbig
  have ev : ∀ᶠ n : ℕ in atTop, nn ((⌈D⌉₊ + 1) * h) ≤ n ∧ big ≤ (n : ℝ) ∧
      (4 * cd) * (C1 + 1) ≤ (n : ℝ) ^ a := by
    have la : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (nn ((⌈D⌉₊ + 1) * h)),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop big, la.eventually_ge_atTop _] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ev
  refine ⟨n0, fun n hn ι _ _ lev P Γ Sd => ?_⟩
  obtain ⟨nnC, hbigx, hcdx⟩ := hn0 n hn
  set x : ℝ := (n : ℝ) with hx
  -- what the threshold says
  have k4 : 4 ≤ k := by have := K.J31; have := K.Jm1; omega
  have p1 : (0 : ℝ) ≤ 200000 * ((k : ℝ) + 1) := by positivity
  have p2 : (0 : ℝ) ≤ 2 * ((1 + s1 : ℕ) : ℝ) * 1000000 := by positivity
  have p3 : (0 : ℝ) ≤ (3 : ℝ) ^ h * 4 := by positivity
  have p4 : (0 : ℝ) ≤ (2 * cd) ^ h := pow_nonneg (by linarith) _
  have p5 : (0 : ℝ) ≤ 2 * (D + 1) * Hs := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have p6 : (0 : ℝ) ≤ 2 * h := by positivity
  have p7 : (0 : ℝ) ≤ (((2 * h + 1) * (200 * k + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have b1 : 200000 * ((k : ℝ) + 1) ≤ x := by linarith
  have b2 : 2 * ((1 + s1 : ℕ) : ℝ) * 1000000 ≤ x := by linarith
  have b3 : (3 : ℝ) ^ h * 4 ≤ x := by linarith
  have b4 : (2 * cd) ^ h ≤ x := by linarith
  have b5 : 2 * (D + 1) * Hs + 10 ≤ x := by linarith
  have b6 : 2 * (h : ℝ) + 10 ≤ x := by linarith
  have b7 : (((2 * h + 1) * (200 * k + 2) + 1 : ℕ) : ℝ) ≤ x := by linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have x1e6 : 200000 ≤ x := by linarith
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have n2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by rw [← hx]; linarith
    exact_mod_cast this
  have h1h : 1 ≤ h := K.J11.trans K.J1h
  have H : Rank a B D cd nn n h k lev P Γ := ⟨Sd, n2, nnC, by omega, hcd, hD, hB⟩
  rcases isEmpty_or_nonempty ι with em | ne
  · refine ⟨Unit, inferInstance, fun _ => 1, fun _ => ∅, fun _ => ∅, fun _ => ∅, fun _ => zero_le_one,
      by simp, fun z => em.elim z, fun _ _ => ⟨?_, fun z => em.elim z, ?_⟩⟩
    · refine ⟨⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        ⟨fun p hp => absurd hp (notMem_empty _), fun p hp => absurd hp (notMem_empty _)⟩,
        fun p hp => absurd hp (notMem_empty _), fun j => j.elim0, fun p => p.1.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun z => em.elim z⟩⟩
    · have side : ∀ Q : ι → ι → ℝ, MSide Q (touchedBy (∅ : Finset (ι × ι))) ∅ n (2 * h) Jm d K.e (1 / 4) 3 :=
        fun Q => ⟨⟨fun v => em.elim v, fun _ _ _ v => em.elim v, fun u => em.elim u,
          fun w => em.elim w⟩, fun _ _ _ v => em.elim v⟩
      exact ⟨empty_subset _, fun z _ => notMem_empty z, empty_subset _, fun z _ => notMem_empty z,
        side P, side _⟩
  have W := H.walk
  have hU := mats W
  have cardpos : 0 < Fintype.card ι := Fintype.card_pos
  -- powers
  set χ := x ^ (-d) with hχ
  have χ0 : 0 < χ := Real.rpow_pos_of_pos x0 _
  have d2 : 2 ≤ d := by
    have := K.dH
    have h2 : (0 : ℝ) ≤ (D + 1) * Hs := by positivity
    linarith
  have χ1 : χ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith)
  set bb0 := bb cd a n with hbb
  have bpos : 0 < bb0 := by
    have := Real.rpow_pos_of_pos x0 (-a)
    exact mul_pos (by linarith) this
  have xa : 0 < x ^ a := Real.rpow_pos_of_pos x0 _
  have bbx : bb0 = 2 * cd / x ^ a := by
    rw [hbb, bb, ← hx, Real.rpow_neg x0.le, ← div_eq_mul_inv]
  have bb1 : bb0 ≤ 1 := by
    rw [bbx, div_le_one xa]
    have h1 : 4 * cd * 1 ≤ 4 * cd * (C1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- powers of the local norm
  have bbJ : ∀ J ≤ h, bb0 ^ J ≤ x ^ (1 - a * J) := by
    intro J hJ
    have e : bb0 ^ J = (2 * cd) ^ J * x ^ (-(a * J)) := by
      rw [hbb, bb, mul_pow, ← hx, ← Real.rpow_mul_natCast x0.le, neg_mul]
    have c : (2 * cd) ^ J ≤ x := by
      rcases le_total (2 * cd) 1 with c | c
      · exact (pow_le_one₀ (by linarith) c).trans x1
      · exact (pow_le_pow_right₀ c hJ).trans b4
    rw [e, sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg x0.le _)).trans_eq ?_
    rw [Real.rpow_add x0, Real.rpow_one]
  have bbh : bb0 ^ h ≤ x ^ (1 - a * h) := bbJ h le_rfl
  have ah := K.ah
  -- the length
  set L := Lm k B D n with hL
  have Lx : (L : ℝ) + 1 ≤ x ^ F := by
    have pw : 1 ≤ x ^ (B + D) := Real.one_le_rpow x1 (by linarith)
    have T : (Tm B D n : ℝ) ≤ 5 * x ^ (B + D) := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * x ^ (B + D) by positivity)
      have h2 : (Tm B D n : ℝ) < 4 * x ^ (B + D) + 1 := h1
      linarith
    have e : (L : ℝ) = (2 * (Tm B D n : ℝ) + 1) * k := by
      rw [hL, Lm]; push_cast; ring
    have h1 : (L : ℝ) + 1 ≤ (13 * k + 1) * x ^ (B + D) := by
      rw [e]
      have : (2 * (Tm B D n : ℝ) + 1) * k ≤ (11 * x ^ (B + D)) * k :=
        mul_le_mul_of_nonneg_right (by linarith) k0
      nlinarith
    refine h1.trans ?_
    rw [hF, K.hF]
    exact cst_mul x1 (by linarith) le_rfl (by positivity) le_rfl
  have L0 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
  -- balls
  have mball : ∀ r : ℕ, ((((mD D n + 1) ^ r : ℕ)) : ℝ) ≤ x ^ ((D + 1) * r) := by
    intro r
    have m : (mD D n : ℝ) ≤ x ^ D := Nat.floor_le (by linarith [H.nD])
    have m1 : (mD D n : ℝ) + 1 ≤ x ^ (D + 1) := by
      rw [Real.rpow_add x0, Real.rpow_one]
      have := H.nD
      have n2' : (2 : ℝ) ≤ x := by linarith
      nlinarith
    rw [Real.rpow_mul_natCast x0.le]
    push_cast
    exact pow_le_pow_left₀ (by positivity) m1 r
  -- the marks
  set Kk := 200 * k with hKk
  have threeh : (2 : ℝ) ^ h ≤ x := by
    have h1 : (2 : ℝ) ^ h ≤ 3 ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have h2 : (0 : ℝ) ≤ 3 ^ h := by positivity
    linarith
  set bnd := (mD D n + 1) ^ Hs * (Kk + 2) with hbnd
  have Kx : ((Kk + 2 : ℕ) : ℝ) ≤ x := by
    rw [hKk]; push_cast; linarith
  have bndx : (bnd : ℝ) ≤ x ^ ((D + 1) * Hs + 1) := by
    rw [hbnd, Nat.cast_mul, mul_comm]
    exact cst_mul x1 Kx (mball Hs) (Nat.cast_nonneg _) le_rfl
  have hbm : (bnd : ℝ) * χ ≤ 1 / 4 := by
    have h1 : (bnd : ℝ) * χ ≤ x ^ (((D + 1) * Hs + 1) + -d) := mul_rp x0 bndx le_rfl χ0.le
    have h2 : x ^ (((D + 1) * Hs + 1) + -d) ≤ x ^ (-(1 : ℝ)) := rp_le x1 (by linarith [K.dH])
    rw [Real.rpow_neg_one] at h2
    refine h1.trans (h2.trans ?_)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have small : ((((2 * h + 1) * (Kk + 2) + 1) * Fintype.card ι : ℕ) : ℝ) *
      (((bnd * bnd + 2 : ℕ) : ℝ) * Real.exp (-(χ / (8 * ((bnd * bnd + 1 : ℕ) : ℝ) *
        (2 ^ h * bb0 ^ h))))) ≤ 1 / 2 := by
    set η := 2 ^ h * bb0 ^ h with hη
    have η0 : 0 < η := mul_pos (by positivity) (pow_pos bpos h)
    have ηx : η ≤ x ^ (2 - a * h) := by
      have := cst_mul x1 threeh bbh (pow_nonneg bpos.le h) (show 1 - a * h + 1 ≤ 2 - a * h by linarith)
      exact this
    set E := 2 * ((D + 1) * (Hs : ℝ) + 1) with hE
    have E0 : 0 ≤ E := by
      have : (0 : ℝ) ≤ (D + 1) * Hs := by positivity
      rw [hE]; linarith
    have bb2 : ((bnd * bnd : ℕ) : ℝ) ≤ x ^ E := by
      rw [Nat.cast_mul, hE, two_mul]
      exact mul_rp x0 bndx bndx (Nat.cast_nonneg _)
    have one_le : (1 : ℝ) ≤ x ^ E := Real.one_le_rpow x1 E0
    have bb3 : ((bnd * bnd + 1 : ℕ) : ℝ) ≤ x ^ (E + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (2 : ℝ) * x ^ E ≤ x ^ (E + 1) := cst_mul x1 (by linarith) le_rfl (by positivity) le_rfl
      linarith
    have bb4 : ((bnd * bnd + 2 : ℕ) : ℝ) ≤ x ^ (E + 2) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      have : (3 : ℝ) * x ^ E ≤ x ^ (E + 1) := cst_mul x1 (by linarith) le_rfl (by positivity) le_rfl
      have := rp_le x1 (show E + 1 ≤ E + 2 by linarith)
      linarith
    have low : x ^ (D + 7) ≤ χ / (8 * ((bnd * bnd + 1 : ℕ) : ℝ) * η) := by
      have den : 8 * ((bnd * bnd + 1 : ℕ) : ℝ) * η ≤ x ^ (E + 1 + 1 + (2 - a * h)) := by
        have h1 : (8 : ℝ) * ((bnd * bnd + 1 : ℕ) : ℝ) ≤ x ^ (E + 1 + 1) :=
          cst_mul x1 (by linarith) bb3 (Nat.cast_nonneg _) le_rfl
        exact mul_rp x0 h1 ηx η0.le
      have den0 : 0 < 8 * ((bnd * bnd + 1 : ℕ) : ℝ) * η := by
        have : (0 : ℝ) < ((bnd * bnd + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        positivity
      rw [le_div_iff₀ den0]
      refine (mul_le_mul_of_nonneg_left den (Real.rpow_nonneg x0.le _)).trans ?_
      rw [← Real.rpow_add x0, hχ]
      refine rp_le x1 ?_
      rw [hE]
      linarith
    have card : (Fintype.card ι : ℝ) ≤ Real.exp (x ^ D) := by
      have c0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast cardpos
      rw [← Real.exp_log c0]
      exact Real.exp_le_exp.2 Sd.size
    have pre : (((2 * h + 1) * (Kk + 2) + 1 : ℕ) : ℝ) ≤ x := by rw [hKk]; exact b7
    have xexp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have powexp : ∀ y : ℝ, 0 ≤ y → y ≤ x → x ^ y ≤ Real.exp (x ^ (2 : ℝ)) := by
      intro y y0 yx
      rw [Real.rpow_def_of_pos x0]
      refine Real.exp_le_exp.2 ?_
      rw [Real.rpow_two, sq]
      exact mul_le_mul (Real.log_le_self x0.le) yx y0 x0.le
    have E2x : E + 2 ≤ x := by rw [hE]; linarith
    have prod : ((((2 * h + 1) * (Kk + 2) + 1) * Fintype.card ι : ℕ) : ℝ) * ((bnd * bnd + 2 : ℕ) : ℝ) ≤
        Real.exp (x + x ^ D + x ^ (2 : ℝ)) := by
      rw [Real.exp_add, Real.exp_add, Nat.cast_mul]
      refine mul_le_mul (mul_le_mul (pre.trans xexp) card (Nat.cast_nonneg _) (Real.exp_nonneg _))
        (bb4.trans (powexp _ (by linarith) E2x)) (Nat.cast_nonneg _) (by positivity)
    have big7 : x + x ^ D + x ^ (2 : ℝ) + 1 ≤ x ^ (D + 7) := by
      have y1 : x ≤ x ^ (D + 6) := by
        have := rp_le x1 (show (1 : ℝ) ≤ D + 6 by linarith)
        rwa [Real.rpow_one] at this
      have y2 : x ^ D ≤ x ^ (D + 6) := rp_le x1 (by linarith)
      have y3 : x ^ (2 : ℝ) ≤ x ^ (D + 6) := rp_le x1 (by linarith)
      have y4 : (1 : ℝ) ≤ x ^ (D + 6) := Real.one_le_rpow x1 (by linarith)
      have y5 : (4 : ℝ) * x ^ (D + 6) ≤ x ^ (D + 7) :=
        cst_mul x1 (by linarith) le_rfl (by positivity) (by linarith)
      linarith
    rw [← mul_assoc]
    refine (mul_le_mul prod (Real.exp_le_exp.2 (neg_le_neg low)) (Real.exp_nonneg _)
      (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    have h1 : x + x ^ D + x ^ (2 : ℝ) + -x ^ (D + 7) ≤ -1 := by linarith
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  obtain ⟨Ω0, _, q0, S, q00, q01, qx0, mk0⟩ := marks_exist H (K := Kk + 2) (Hs := Hs) (t := 2 * h) (χ := χ)
    (by omega) χ0.le χ1 bb1 bpos rfl hbm small
  -- masses
  set c0 := x ^ (3 - d) with hc0
  set cI := x ^ (F + 4 - d) with hcI
  set c3 := x ^ (F + 5 - d) with hc3
  set cIII := x ^ (2 * F + 6 - d) with hcIII
  have c00 : 0 < c0 := Real.rpow_pos_of_pos x0 _
  have c30 : 0 < c3 := Real.rpow_pos_of_pos x0 _
  have twoc : ∀ α β : ℝ, α + 1 ≤ β → x ^ (α - d) + x ^ (α - d) ≤ x ^ (β - d) := by
    intro α β h
    rw [← two_mul]
    exact cst_mul x1 (by linarith) le_rfl (Real.rpow_nonneg x0.le _) (by linarith)
  have stepL : ∀ α : ℝ, 600 * ((L + 1 : ℝ) * x ^ (α - d)) ≤ x ^ (F + α + 1 - d) := by
    intro α
    have h1 : (L + 1 : ℝ) * x ^ (α - d) ≤ x ^ (F + (α - d)) :=
      mul_rp x0 Lx le_rfl (Real.rpow_nonneg x0.le _)
    exact cst_mul x1 (by linarith) h1 (mul_nonneg L0 (Real.rpow_nonneg x0.le _)) (by linarith)
  have tiny : ∀ c : ℝ, χ ≤ c →
      2 * bb0 ^ h * Real.log (2 * ((3 ^ h * Fintype.card ι : ℕ) : ℝ)) ≤ c := by
    intro c hc
    have c0' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast cardpos
    have lg : Real.log (2 * ((3 ^ h * Fintype.card ι : ℕ) : ℝ)) ≤ x ^ (D + 1) := by
      have e : (2 : ℝ) * ((3 ^ h * Fintype.card ι : ℕ) : ℝ) = 2 * 3 ^ h * Fintype.card ι := by
        push_cast; ring
      rw [e, Real.log_mul (by positivity) c0'.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have l2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
      have l3 : (h : ℝ) * Real.log 3 ≤ h * 3 :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (Nat.cast_nonneg _)
      have xD : x ≤ x ^ D := by
        have := rp_le x1 hD
        rwa [Real.rpow_one] at this
      have h2 : (4 : ℝ) * x ^ D ≤ x ^ (D + 1) := cst_mul x1 (by linarith) le_rfl (by positivity) le_rfl
      have := Sd.size
      rw [← hx] at this
      linarith
    have lg0 : 0 ≤ Real.log (2 * ((3 ^ h * Fintype.card ι : ℕ) : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1 : 1 ≤ 3 ^ h * Fintype.card ι := Nat.mul_pos (pow_pos (by norm_num) h) cardpos
      have : (1 : ℝ) ≤ ((3 ^ h * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have h1 : bb0 ^ h * Real.log (2 * ((3 ^ h * Fintype.card ι : ℕ) : ℝ)) ≤ x ^ ((1 - a * h) + (D + 1)) :=
      mul_rp x0 bbh lg lg0
    have h2 := cst_mul (c := 2) x1 (by linarith) h1 (mul_nonneg (pow_nonneg bpos.le h) lg0)
      (show (1 - a * h) + (D + 1) + 1 ≤ -d by
        have : (0 : ℝ) ≤ (D + 1) * Hs := by positivity
        linarith)
    rw [mul_assoc]
    exact h2.trans hc
  have χc : ∀ β : ℝ, 0 ≤ β → χ ≤ x ^ (β - d) := fun β h => rp_le x1 (by linarith)
  -- the two routings are small
  have XD : (0 : ℝ) ≤ D + 1 := by linarith
  have smallR : ∀ (J R ρ s : ℕ), 1 ≤ J → J ≤ J1 + J3 → J ≤ h → 1 ≤ s → s ≤ 1 + s1 →
      2 * F + 8 + (D + 1) * (4 * ρ + R) ≤ a * J → ∀ μ : ℕ, μ ≤ 3 →
      48 * (16 * ((J : ℝ) * (s * bb0)) + 48 * ((L + 1 : ℝ) ^ 2 *
        (((s + s * (mD D n + 1) ^ R + (mD D n + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb0 ^ J)) +
      256 * μ * 3 * ((J : ℝ) ^ 2 * (s * bb0) + (L + 1 : ℝ) ^ 2 *
        (((((mD D n + 1) ^ (2 * ρ) : ℕ) : ℝ) + 1) *
          (((s + s * (mD D n + 1) ^ R + (mD D n + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb0 ^ J)))) ≤ 1 := by
    intro J R ρ s hJ1 hJ hJh hs hs' haJ μ hμ
    set m := mD D n with hm
    set β := ((s + s * (m + 1) ^ R + (m + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb0 ^ J with hβ
    set N := (((m + 1) ^ (2 * ρ) : ℕ) : ℝ) with hN
    have β0 : 0 ≤ β := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg bpos.le _)
    refine small_num (s := (s : ℝ)) (b := bb0) (N := N) (β := β)
      (X := (L + 1 : ℝ) ^ 2 * ((N + 1) * β)) β0 (Nat.cast_nonneg _) L bpos.le rfl (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast hμ) (Nat.cast_nonneg _) rfl ?_ ?_
    · have h1 : 48 * (16 * (J : ℝ) * s + 2304 * (J : ℝ) ^ 2 * s) ≤ C1 := by
        have e1 : (J : ℝ) ≤ ((J1 + J3 : ℕ) : ℝ) := Nat.cast_le.2 hJ
        have e2 : (s : ℝ) ≤ ((1 + s1 : ℕ) : ℝ) := Nat.cast_le.2 hs'
        rw [hC1]
        gcongr
      refine (mul_le_mul_of_nonneg_right h1 bpos.le).trans ?_
      rw [bbx, mul_div_assoc', div_le_iff₀ xa]
      have e1 : C1 * (2 * cd) = (2 * cd) * C1 := mul_comm _ _
      have h2 : 2 * cd * C1 ≤ 2 * cd * (C1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · have xD1 : ∀ r : ℕ, (1 : ℝ) ≤ x ^ ((D + 1) * r) := fun r =>
        Real.one_le_rpow x1 (mul_nonneg XD (Nat.cast_nonneg _))
      have e2 : N ≤ x ^ ((D + 1) * (2 * ρ : ℕ)) := mball _
      have e3 : ((s + s * (m + 1) ^ R + (m + 1) ^ (2 * ρ) : ℕ) : ℝ) ≤
          (3 * s) * x ^ ((D + 1) * R + (D + 1) * (2 * ρ : ℕ)) := by
        set X1 := x ^ ((D + 1) * R) with hX1
        set X2 := x ^ ((D + 1) * (2 * ρ : ℕ)) with hX2
        rw [Real.rpow_add x0, ← hX1, ← hX2]
        have m1 : ((((m + 1) ^ R : ℕ)) : ℝ) ≤ X1 := mball R
        have o1 : 1 ≤ X1 := xD1 R
        have o2 : 1 ≤ X2 := xD1 (2 * ρ)
        have s1' : (1 : ℝ) ≤ s := by exact_mod_cast hs
        have p12 : X1 ≤ X1 * X2 := le_mul_of_one_le_right (by linarith) o2
        have p22 : X2 ≤ X1 * X2 := le_mul_of_one_le_left (by linarith) o1
        have p00 : 1 ≤ X1 * X2 := o1.trans p12
        have q1 : (s : ℝ) ≤ s * (X1 * X2) := le_mul_of_one_le_right (Nat.cast_nonneg _) p00
        have q2 : (s : ℝ) * (((m + 1) ^ R : ℕ) : ℝ) ≤ s * (X1 * X2) :=
          mul_le_mul_of_nonneg_left (m1.trans p12) (Nat.cast_nonneg _)
        have q3 : N ≤ s * (X1 * X2) := by
          refine (e2.trans p22).trans (le_mul_of_one_le_left (by linarith) s1')
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ← hN]
        linarith
      set E2 := (D + 1) * (2 * ρ : ℕ) with hE2
      set ER := (D + 1) * (R : ℝ) with hER
      have sx : (6 * s : ℝ) * (48 * 2352 * 2) ≤ x := by
        have e : (s : ℝ) ≤ ((1 + s1 : ℕ) : ℝ) := Nat.cast_le.2 hs'
        have : (0 : ℝ) ≤ ((1 + s1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have L2 : ((L : ℝ) + 1) ^ 2 ≤ x ^ (F + F) := by
        rw [sq]; exact mul_rp x0 Lx Lx L0
      have N1 : N + 1 ≤ 2 * x ^ E2 := by
        have := xD1 (2 * ρ)
        rw [← hE2] at this
        linarith
      have βle : β ≤ (3 * s) * x ^ (ER + E2 + (1 - a * J)) := by
        rw [Real.rpow_add x0 (ER + E2), ← mul_assoc]
        exact mul_le_mul e3 (bbJ J hJh) (pow_nonneg bpos.le _) (by positivity)
      have tot : (L + 1 : ℝ) ^ 2 * ((N + 1) * β) ≤ (6 * s) * x ^ (F + F + (E2 + (ER + E2 + (1 - a * J)))) := by
        have h1 : (N + 1) * β ≤ (2 * x ^ E2) * ((3 * s) * x ^ (ER + E2 + (1 - a * J))) :=
          mul_le_mul N1 βle β0 (by positivity)
        have h2 := mul_le_mul L2 h1 (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) β0)
          (Real.rpow_nonneg x0.le _)
        refine h2.trans_eq ?_
        rw [Real.rpow_add x0 (F + F), Real.rpow_add x0 E2]
        ring
      have ex : F + F + (E2 + (ER + E2 + (1 - a * J))) ≤ -(1 : ℝ) := by
        have e : E2 + (ER + E2) = (D + 1) * (4 * ρ + R) := by
          rw [hE2, hER]; push_cast; ring
        linarith
      have fin : (6 * s : ℝ) * x ^ (-(1 : ℝ)) * (48 * 2352) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one]
        have e : (6 * s : ℝ) * x⁻¹ * (48 * 2352) = (6 * s) * (48 * 2352) / x := by
          rw [div_eq_mul_inv]; ring
        rw [e, div_le_iff₀ x0]
        linarith
      have h3 := tot.trans (mul_le_mul_of_nonneg_left (rp_le x1 ex) (by positivity))
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 48 * 2352 by norm_num)
      exact h4.trans (le_of_eq_of_le (mul_comm _ _) fin)
  have rad : Radii k h H0 Jm J3 J1 Hs :=
    ⟨K.Jm1, K.J31, K.J11, K.Jmh, K.J3h, K.J1h, K.Hsr, hk⟩
  -- one outcome of the marks
  have stage1 : ∀ ω0, q0 ω0 ≠ 0 → ∃ q1 : (∀ i, (demI H (mU_sub (lev := lev) (S ω0)) (mU_lev (S ω0)) i).Om) → ℝ,
      (∀ ω, 0 ≤ q1 ω) ∧ ∑ ω, q1 ω = 1 ∧
      (∀ ω, q1 ω ≠ 0 → Routed H (demI H (mU_sub (lev := lev) (S ω0)) (mU_lev (S ω0))) J1 (Jm + J3)
        (J3 + Jm + H0) 3 c0 ω) ∧
      ∀ y, Realization.prob q1 (fun ω => y ∈ allPts (demI H (mU_sub (lev := lev) (S ω0)) (mU_lev (S ω0))) ω) ≤
        96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (fam lev P i) τ (indS (mS lev (S ω0))) y := by
    intro ω0 h0
    have mk := mk0 ω0 h0
    have mass0 : Mass (fam lev P) h (mS lev (S ω0)) c0 := by
      intro l hl y
      refine (op_mono hU (fun z => ?_) l y).trans ((mk.mass l hl y).trans ?_)
      · unfold indS
        by_cases c : z ∈ mS lev (S ω0)
        · rw [if_pos c, if_pos (mS_sub _ c)]
        · rw [if_neg c]; split_ifs <;> norm_num
      · have h1 : (3 * ((Kk + 2 : ℕ) : ℝ)) * χ ≤ x ^ (2 - d) := by
          have h2 : (3 * ((Kk + 2 : ℕ) : ℝ)) ≤ x ^ (2 : ℝ) := by
            have : (3 : ℝ) * ((Kk + 2 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) + 1) :=
              cst_mul x1 (by linarith) (show ((Kk + 2 : ℕ) : ℝ) ≤ x ^ (1 : ℝ) by rwa [Real.rpow_one])
                (Nat.cast_nonneg _) le_rfl
            rwa [show (1 : ℝ) + 1 = 2 by norm_num] at this
          have := mul_rp x0 h2 (show χ ≤ x ^ (-d) from le_rfl) χ0.le
          rwa [← sub_eq_add_neg] at this
        have e : (2 : ℝ) ^ h * (3 * χ * ((Kk + 2 : ℕ) : ℝ)) = 2 ^ h * ((3 * ((Kk + 2 : ℕ) : ℝ)) * χ) := by ring
        rw [e]
        exact cst_mul x1 threeh h1 (mul_nonneg (by positivity) χ0.le) (by linarith)
    obtain ⟨qI, qI0, qI1, qIok, qIx⟩ := stage H (demI H (mU_sub (lev := lev) (S ω0)) (mU_lev (S ω0)))
      (J := J1) (R := Jm + J3) (ρ := J3 + Jm + H0) (μ := 3) (s := 1) K.J11 K.J1h (demI_mult H _ _) le_rfl c00
      (S_count mk (by have := rad.Hs; omega)) mass0
      (smallR J1 (Jm + J3) (J3 + Jm + H0) 1 K.J11 (by omega) K.J1h le_rfl (by omega) K.r1 3 le_rfl)
      (tiny _ (χc 3 (by norm_num))) bpos
    exact ⟨qI, qI0, by convert qI1, qIok, fun y => by convert qIx y⟩
  choose q1 q10 q11 q1ok q1x using stage1
  set Ω0' := {ω0 // q0 ω0 ≠ 0}
  set Ω1 := fun ω0 : Ω0' => {ω // q1 ω0.1 ω0.2 ω ≠ 0}
  -- one outcome of family I
  have stage2 : ∀ (ω0 : Ω0') (ω1 : Ω1 ω0), ∃ (C : Cyc lev P ((mU lev (S ω0.1)).card / 2)
      (allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1))
      (fa : {y // y ∈ mA (S ω0.1)} → Fin ((mU lev (S ω0.1)).card / 2))
      (fz : {y // y ∈ mZ (S ω0.1)} → Fin ((mU lev (S ω0.1)).card / 2))
      (_ : Apart C (mA (S ω0.1)) (mZ (S ω0.1)) fa fz)
      (q3 : (∀ i, (demIII (C := C) (fa := fa) (fz := fz) H i).Om) → ℝ),
      (∀ ω, 0 ≤ q3 ω) ∧ ∑ ω, q3 ω = 1 ∧
      (∀ ω, q3 ω ≠ 0 → Routed H (demIII (C := C) (fa := fa) (fz := fz) H) J3 Jm H0 1 c3 ω) ∧
      ∀ y, Realization.prob q3 (fun ω => y ∈ allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω) ≤
        96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1),
          iterP (fam lev P i) τ (indS (S3 C (mA (S ω0.1)) (mZ (S ω0.1)))) y := by
    intro ω0 ω1
    have mk := mk0 ω0.1 ω0.2
    have ok1 := q1ok ω0.1 ω0.2 ω1.1 ω1.2
    obtain ⟨C⟩ := cycles_exist H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1)) ω1.1 ok1.ok
    -- enough cycles
    have colsum : ∀ (M : ι → ι → ℝ), Stoch M → (∀ y, ∑ z, M z y = 1) → ∀ (T : Finset ι),
        (∀ v, iterP M h (Network.ind T) v ≤ 3 * χ) → (T.card : ℝ) ≤ Fintype.card ι * (3 * χ) := by
      intro M _ col T le
      have e : ∑ v, iterP M h (Network.ind T) v = (T.card : ℝ) := by
        rw [sum_iter col]
        simp [Network.ind]
      rw [← e]
      refine (sum_le_card_nsmul univ _ _ fun v _ => le v).trans_eq ?_
      rw [card_univ, nsmul_eq_mul]
    have test := fun c => mk.test c h le_rfl (by omega)
    have kA : ∀ c : Fin (Kk + 2), c.val ≠ 1 → kindM P c = P := fun c hc => if_neg hc
    have cardA : ((mA (S ω0.1)).card : ℝ) ≤ Fintype.card ι * (3 * χ) := by
      refine colsum P W.stoch W.col _ fun v => ?_
      have h1 := (test ⟨0, by omega⟩ v).2
      rwa [kA _ (by simp)] at h1
    have cardZ : ((mZ (S ω0.1)).card : ℝ) ≤ Fintype.card ι * (3 * χ) := by
      refine colsum (fun y z => P z y) W.stochT W.row _ fun v => ?_
      have h1 := (test ⟨1, by omega⟩ v).2
      have e : kindM P (⟨1, by omega⟩ : Fin (Kk + 2)) = fun y z => P z y := if_pos rfl
      rwa [e] at h1
    haveI : NeZero k := ⟨by omega⟩
    set l := lsize lev with hl
    have total : Fintype.card ι = k * l := by
      have e := card_eq_sum_card_fiberwise (f := lev) (s := univ) (t := univ) fun _ _ => mem_univ _
      rw [card_univ] at e
      rw [e]
      have : ∀ i ∈ (univ : Finset (ZMod k)), (univ.filter fun y => lev y = i).card = l := fun i _ =>
        H.level_card i 0
      rw [sum_congr rfl this, sum_const, card_univ, ZMod.card, smul_eq_mul]
    have perkind : ∀ c : Fin (Kk + 2), 2 ≤ c.val →
        (l : ℝ) * (χ / 4) ≤ (((S ω0.1 c).filter fun y => lev y = 0).card : ℝ) := by
      intro c c2
      set T := (S ω0.1 c).filter fun y => lev y = 0 with hT
      have colP : ∑ v, iterP P h (Network.ind T) v = (T.card : ℝ) := by
        rw [sum_iter W.col]
        simp [Network.ind]
      have le : ∀ v ∈ levelSet lev (-(h : ZMod k)), χ / 4 ≤ iterP P h (Network.ind T) v := by
        intro v hv
        have h1 := (test c v).1
        rw [kA c (by omega)] at h1
        have e : iterP P h (Network.ind (S ω0.1 c)) v = iterP P h (Network.ind T) v := by
          rw [iter_ind, iter_ind T]
          refine (sum_subset (filter_subset _ _) fun y hy hyT => ?_).symm
          by_contra nz
          refine hyT (mem_filter.2 ⟨hy, ?_⟩)
          have s : Network.ind {y} = indS ({y} : Finset ι) := funext fun z => by
            unfold Network.ind indS; split_ifs <;> rfl
          rw [s] at nz
          rw [reach_lev H nz, (mem_filter.1 hv).2, neg_add_cancel]
        rwa [e] at h1
      have h2 := card_nsmul_le_sum _ _ _ le
      rw [nsmul_eq_mul, H.level_card _ 0] at h2
      rw [← colP]
      refine h2.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => ?_)
      exact iter_nonneg W.nonneg (Network.ind_nonneg _) _ _
    have cardU : (Kk : ℝ) * ((l : ℝ) * (χ / 4)) ≤ ((mU lev (S ω0.1)).card : ℝ) := by
      set I := univ.filter fun c : Fin (Kk + 2) => 2 ≤ c.val with hI
      have cI : Kk ≤ I.card := by
        have : (univ.image fun j : Fin Kk => (⟨j.val + 2, by omega⟩ : Fin (Kk + 2))) ⊆ I := by
          intro c hc
          obtain ⟨j, -, rfl⟩ := mem_image.1 hc
          exact mem_filter.2 ⟨mem_univ _, by simp⟩
        refine le_trans (le_of_eq ?_) (card_le_card this)
        rw [card_image_of_injective, card_univ, Fintype.card_fin]
        intro i j e
        have := congrArg Fin.val e
        simp only at this
        exact Fin.ext (by omega)
      have e : mU lev (S ω0.1) = I.biUnion fun c => (S ω0.1 c).filter fun y => lev y = 0 := by
        rw [mU, filter_biUnion]
      have disj : (I : Set (Fin (Kk + 2))).PairwiseDisjoint fun c => (S ω0.1 c).filter fun y => lev y = 0 := by
        intro c _ c' _ ne
        refine disjoint_left.2 fun y hy hy' => ne ?_
        exact (mk.sep c c' y y (mem_filter.1 hy).1 (mem_filter.1 hy').1 (Near.refl _ _ _)).2
      rw [e, card_biUnion disj, Nat.cast_sum]
      refine le_trans ?_ (card_nsmul_le_sum I _ _ fun c hc => perkind c (mem_filter.1 hc).2)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 cI)
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg χ0.le (by norm_num)))
    have lχ : 1 ≤ (l : ℝ) * χ := by
      have h1 := H.level_large
      have h2 : bb0 ^ h ≤ χ := bbh.trans (rp_le x1 (by
        have : (0 : ℝ) ≤ (D + 1) * Hs := by positivity
        linarith))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    set m := (mU lev (S ω0.1)).card / 2 with hm
    have enough : ∀ T : Finset ι, (T.card : ℝ) ≤ Fintype.card ι * (3 * χ) → T.card ≤ m := by
      intro T hT
      have k4' : (4 : ℝ) ≤ k := by exact_mod_cast k4
      have h1 : ((mU lev (S ω0.1)).card : ℝ) ≤ 2 * m + 1 := by
        exact_mod_cast (show (mU lev (S ω0.1)).card ≤ 2 * m + 1 by omega)
      rw [total, Nat.cast_mul] at hT
      have e : (Kk : ℝ) * ((l : ℝ) * (χ / 4)) = 50 * ((k : ℝ) * ((l : ℝ) * χ)) := by
        rw [hKk]; push_cast; ring
      have e2 : (k : ℝ) * (l : ℝ) * (3 * χ) = 3 * ((k : ℝ) * ((l : ℝ) * χ)) := by ring
      have kl : (4 : ℝ) ≤ (k : ℝ) * ((l : ℝ) * χ) :=
        le_trans (by linarith) (mul_le_mul_of_nonneg_left lχ (Nat.cast_nonneg k))
      have : (T.card : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hA := enough _ cardA
    have hZ := enough _ cardZ
    set fa : {y // y ∈ mA (S ω0.1)} → Fin m := fun y => Fin.castLE hA ((mA (S ω0.1)).equivFin y) with hfa
    set fz : {y // y ∈ mZ (S ω0.1)} → Fin m := fun y => Fin.castLE hZ ((mZ (S ω0.1)).equivFin y) with hfz
    have ia : Function.Injective fa := (Fin.castLE_injective hA).comp (mA (S ω0.1)).equivFin.injective
    have iz : Function.Injective fz := (Fin.castLE_injective hZ).comp (mZ (S ω0.1)).equivFin.injective
    have ap := apart_of H rad mk ok1 C fa fz ia iz
    have count3 : LocalCount Γ (J3 + max Jm H0) (S3 C (mA (S ω0.1)) (mZ (S ω0.1))) (1 + s1) := by
      intro y
      have sub : (S3 C (mA (S ω0.1)) (mZ (S ω0.1))).filter
          (fun z => ∃ w : Γ.Walk y z, w.length ≤ J3 + max Jm H0) ⊆
          (mS lev (S ω0.1)).filter (fun z => ∃ w : Γ.Walk y z, w.length ≤ J3 + max Jm H0) ∪
          (ball Γ (J3 + Jm + H0) y ∩
            allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1) := by
        intro z hz
        obtain ⟨z1, z2⟩ := mem_filter.1 hz
        rcases mem_union.1 z1 with z1 | z1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_union_left _ z1, z2⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨mem_ball.2 (Near.mono z2 (by omega)), cpts_sub C z1⟩)
      refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      · exact S_count mk (by have := rad.Hs; omega) y
      · exact Routed.count H ok1 (demI_mult H _ _) rad.J11 (S_count mk (by have := rad.Hs; omega)) y
    have mass0 : Mass (fam lev P) h (mS lev (S ω0.1)) c0 := by
      intro l' hl' y
      refine (op_mono hU (fun z => ?_) l' y).trans ((mk.mass l' hl' y).trans ?_)
      · unfold indS
        by_cases c : z ∈ mS lev (S ω0.1)
        · rw [if_pos c, if_pos (mS_sub _ c)]
        · rw [if_neg c]; split_ifs <;> norm_num
      · have h1 : (3 * ((Kk + 2 : ℕ) : ℝ)) * χ ≤ x ^ (2 - d) := by
          have h2 : (3 * ((Kk + 2 : ℕ) : ℝ)) ≤ x ^ (2 : ℝ) := by
            have : (3 : ℝ) * ((Kk + 2 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) + 1) :=
              cst_mul x1 (by linarith) (show ((Kk + 2 : ℕ) : ℝ) ≤ x ^ (1 : ℝ) by rwa [Real.rpow_one])
                (Nat.cast_nonneg _) le_rfl
            rwa [show (1 : ℝ) + 1 = 2 by norm_num] at this
          have := mul_rp x0 h2 (show χ ≤ x ^ (-d) from le_rfl) χ0.le
          rwa [← sub_eq_add_neg] at this
        have e : (2 : ℝ) ^ h * (3 * χ * ((Kk + 2 : ℕ) : ℝ)) = 2 ^ h * ((3 * ((Kk + 2 : ℕ) : ℝ)) * χ) := by ring
        rw [e]
        exact cst_mul x1 threeh h1 (mul_nonneg (by positivity) χ0.le) (by linarith)
    have massI : Mass (fam lev P) h (allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1) cI := by
      intro l' hl' y
      refine (ok1.mass l' hl' y).trans ((stepL 3).trans (le_of_eq ?_))
      rw [hcI]; congr 1; ring
    have mass3 : Mass (fam lev P) h (S3 C (mA (S ω0.1)) (mZ (S ω0.1))) c3 := by
      have sub : S3 C (mA (S ω0.1)) (mZ (S ω0.1)) ⊆ mS lev (S ω0.1) ∪
          allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1 := by
        intro z hz
        rcases mem_union.1 hz with h1 | h1
        · exact mem_union_left _ (mem_union_left _ h1)
        · exact mem_union_right _ (cpts_sub C h1)
      intro l' hl' y
      refine (mass_subset hU sub mass0 massI l' hl' y).trans ?_
      have h1 : c0 ≤ x ^ (F + 4 - d) := rp_le x1 (by linarith)
      exact (add_le_add h1 le_rfl).trans (twoc (F + 4) (F + 5) (by linarith))
    have c3χ : χ ≤ c3 := χc (F + 5) (by linarith)
    obtain ⟨q3, q30, q31, q3ok, q3x⟩ := stage H (demIII (C := C) (fa := fa) (fz := fz) H) (J := J3) (R := Jm)
      (ρ := H0) (μ := 1) (s := 1 + s1) K.J31 K.J3h (demIII_mult H ap) (by norm_num) c30 count3 mass3
      (smallR J3 Jm H0 (1 + s1) K.J31 (by omega) K.J3h (by omega) le_rfl K.r3 1 (by norm_num))
      (tiny _ c3χ) bpos
    exact ⟨C, fa, fz, ap, q3, q30, by convert q31, q3ok, fun y => by convert q3x y⟩
  choose C fa fz ap q3 q30 q31 q3ok q3x using stage2
  set Ω3 := fun (ω0 : Ω0') (ω1 : Ω1 ω0) => {ω // q3 ω0 ω1 ω ≠ 0}
  -- sums over the supports
  have supp : ∀ {α : Type} [Fintype α] (q g : α → ℝ), ∑ y : {y // q y ≠ 0}, q y.1 * g y.1 = ∑ y, q y * g y := by
    intro α _ q g
    rw [← sum_subtype (univ.filter fun y => q y ≠ 0) (fun y => by simp) fun y => q y * g y]
    exact sum_filter_of_ne fun y _ h => left_ne_zero_of_mul h
  have supp1 : ∀ {α : Type} [Fintype α] (q : α → ℝ), ∑ y : {y // q y ≠ 0}, q y.1 = ∑ y, q y := by
    intro α _ q
    have h := supp q fun _ => 1
    simpa using h
  set Ω := Σ ω0 : Ω0', Σ ω1 : Ω1 ω0, Ω3 ω0 ω1
  set q : Ω → ℝ := fun ω => q0 ω.1.1 * (q1 ω.1.1 ω.1.2 ω.2.1.1 * q3 ω.1 ω.2.1 ω.2.2.1) with hq
  have net : ∀ ω : Ω, ∃ R, Net lev P (mA (S ω.1.1)) (mZ (S ω.1.1))
      (allPts (demI H (mU_sub (lev := lev) (S ω.1.1)) (mU_lev (S ω.1.1))) ω.2.1.1 ∪
        allPts (demIII (C := C ω.1 ω.2.1) (fa := fa ω.1 ω.2.1) (fz := fz ω.1 ω.2.1) H) ω.2.2.1) R :=
    fun ω => net_exists H (ap ω.1 ω.2.1) ω.2.2.1 (q3ok ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).ok
  choose R hR using net
  have total : ∀ g : Ω → ℝ, ∑ ω, q ω * g ω = ∑ ω0 : Ω0', q0 ω0.1 * ∑ ω1 : Ω1 ω0, q1 ω0.1 ω0.2 ω1.1 *
      ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 * g ⟨ω0, ω1, ω3⟩ := by
    intro g
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun ω0 _ => ?_
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun ω1 _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun ω3 _ => by simp only [hq]; ring
  have qnn : ∀ ω, 0 ≤ q ω := fun ω =>
    mul_nonneg (q00 _) (mul_nonneg (q10 _ _ _) (q30 _ _ _))
  have qsum : ∑ ω, q ω = 1 := by
    have h := total fun _ => 1
    simp only [mul_one] at h
    rw [h]
    have e3 : ∀ ω0 ω1, ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 = 1 := fun ω0 ω1 => by
      rw [supp1 (q3 ω0 ω1), q31]
    have e1 : ∀ ω0 : Ω0', ∑ ω1 : Ω1 ω0, q1 ω0.1 ω0.2 ω1.1 = 1 := fun ω0 => by
      rw [supp1 (q1 ω0.1 ω0.2), q11]
    simp only [e3, mul_one, e1]
    rw [supp1 q0, q01]
  -- the probability of being touched
  have touch : ∀ y, Realization.prob q (fun ω => y ∈ touchedBy (R ω)) ≤ x ^ (-M) := by
    intro y
    set p0 := x ^ (1 - d) with hp0
    set p2 := x ^ (F + 3 - d) with hp2
    have p00 : 0 ≤ p0 := Real.rpow_nonneg x0.le _
    have p20 : 0 ≤ p2 := Real.rpow_nonneg x0.le _
    have P0 : ∀ z, ∑ ω0 : Ω0', q0 ω0.1 * indS (mS lev (S ω0.1)) z ≤ p0 := by
      intro z
      rw [supp q0 fun ω => indS (mS lev (S ω)) z]
      have h1 : ∑ ω, q0 ω * indS (mS lev (S ω)) z ≤
          ∑ c : Fin (Kk + 2), Realization.prob q0 (fun ω => z ∈ S ω c) := by
        unfold Realization.prob
        rw [sum_comm]
        refine sum_le_sum fun ω _ => ?_
        have nn : ∀ c : Fin (Kk + 2), (0 : ℝ) ≤ @ite ℝ (z ∈ S ω c) (Classical.propDecidable _) (q0 ω) 0 :=
          fun c => by split_ifs; exacts [q00 ω, le_rfl]
        unfold indS
        split_ifs with m
        swap
        · rw [mul_zero]; exact sum_nonneg fun c _ => nn c
        obtain ⟨c, -, hc⟩ := mem_biUnion.1 (mS_sub _ m)
        rw [mul_one]
        refine le_trans ?_ (single_le_sum (fun c _ => nn c) (mem_univ c))
        exact (@if_pos (z ∈ S ω c) (Classical.propDecidable _) hc ℝ (q0 ω) 0).ge
      refine h1.trans ((sum_le_sum fun c _ => qx0 c z).trans ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (2 * ((Kk + 2 : ℕ) : ℝ)) ≤ x := by rw [hKk]; push_cast; linarith
      have h3 := cst_mul x1 h2 (show χ ≤ x ^ (-d) from le_rfl) χ0.le (show -d + 1 ≤ 1 - d by linarith)
      refine le_trans (le_of_eq ?_) h3
      ring
    have lin288 : ∀ z : ℝ, 0 ≤ z → ∀ α : ℝ, z = x ^ (α - d) → 288 * ((L + 1 : ℝ) * z) ≤ x ^ (F + α + 1 - d) := by
      intro z z0 α e
      refine le_trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg L0 z0))
        (show 600 * ((L + 1 : ℝ) * z) ≤ _ from ?_)
      rw [e]; exact stepL α
    -- family I
    have PI : ∀ z, ∑ ω0 : Ω0', q0 ω0.1 * (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1),
        iterP (fam lev P i) τ (indS (mS lev (S ω0.1))) z) ≤ p2 := by
      intro z
      refine (avg hU (fun ω0 : Ω0' => q0 ω0.1) (fun ω0 => indS (mS lev (S ω0.1))) p00 P0 L z).trans ?_
      refine (lin288 p0 p00 1 hp0).trans (rp_le x1 (by linarith))
    have inner : ∀ ω0 : Ω0', ∑ ω1 : Ω1 ω0, q1 ω0.1 ω0.2 ω1.1 * ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 *
        (if y ∈ touchedBy (R ⟨ω0, ω1, ω3⟩) then 1 else 0) ≤
        (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (fam lev P i) τ (indS (mS lev (S ω0.1))) y) +
        ∑ ω1 : Ω1 ω0, q1 ω0.1 ω0.2 ω1.1 * (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (fam lev P i) τ
          (fun z => indS (mS lev (S ω0.1)) z +
            indS (allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1) z) y) := by
      intro ω0
      set g1 : Ω1 ω0 → ℝ := fun ω1 =>
        if y ∈ allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1 then 1 else 0 with hg1
      have h1 : ∀ ω1 : Ω1 ω0, ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 *
          (if y ∈ touchedBy (R ⟨ω0, ω1, ω3⟩) then 1 else 0) ≤ g1 ω1 +
          96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (fam lev P i) τ (fun z => indS (mS lev (S ω0.1)) z +
            indS (allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1) z) y := by
        intro ω1
        set g3 : (∀ i, (demIII (C := C ω0 ω1) (fa := fa ω0 ω1) (fz := fz ω0 ω1) H i).Om) → ℝ := fun ω =>
          if y ∈ allPts (demIII (C := C ω0 ω1) (fa := fa ω0 ω1) (fz := fz ω0 ω1) H) ω then 1 else 0 with hg3
        have le : ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 * (if y ∈ touchedBy (R ⟨ω0, ω1, ω3⟩) then 1 else 0) ≤
            ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 * (g1 ω1 + g3 ω3.1) := by
          refine sum_le_sum fun ω3 _ => mul_le_mul_of_nonneg_left ?_ (q30 _ _ _)
          have n1 : 0 ≤ g1 ω1 := by rw [hg1]; dsimp only; split_ifs <;> norm_num
          have n3 : 0 ≤ g3 ω3.1 := by rw [hg3]; dsimp only; split_ifs <;> norm_num
          by_cases c : y ∈ touchedBy (R ⟨ω0, ω1, ω3⟩)
          swap
          · rw [if_neg c]; linarith
          rw [if_pos c]
          rcases mem_union.1 ((hR ⟨ω0, ω1, ω3⟩).touched c) with c1 | c1
          · have : g1 ω1 = 1 := by rw [hg1]; exact if_pos c1
            linarith
          · have : g3 ω3.1 = 1 := by rw [hg3]; exact if_pos c1
            linarith
        refine le.trans ?_
        have split : ∑ ω3 : Ω3 ω0 ω1, q3 ω0 ω1 ω3.1 * (g1 ω1 + g3 ω3.1) =
            g1 ω1 + ∑ ω, q3 ω0 ω1 ω * g3 ω := by
          simp only [mul_add, sum_add_distrib]
          rw [← sum_mul, supp1 (q3 ω0 ω1), q31, one_mul, supp (q3 ω0 ω1) g3]
        rw [split]
        refine add_le_add le_rfl ?_
        have e : ∑ ω, q3 ω0 ω1 ω * g3 ω = Realization.prob (q3 ω0 ω1)
            (fun ω => y ∈ allPts (demIII (C := C ω0 ω1) (fa := fa ω0 ω1) (fz := fz ω0 ω1) H) ω) := by
          unfold Realization.prob
          refine sum_congr rfl fun ω _ => ?_
          simp only [hg3]
          split_ifs <;> simp
        rw [e]
        refine (q3x ω0 ω1 y).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun τ _ =>
          it_mono (hU.nonneg i) (fun z => ?_) _ _) (by norm_num))
        have sub : z ∈ S3 (C ω0 ω1) (mA (S ω0.1)) (mZ (S ω0.1)) → z ∈ mS lev (S ω0.1) ∨
            z ∈ allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1 := by
          intro hz
          rcases mem_union.1 hz with h1 | h1
          · exact Or.inl (mem_union_left _ h1)
          · exact Or.inr (cpts_sub _ h1)
        unfold indS
        by_cases c : z ∈ S3 (C ω0 ω1) (mA (S ω0.1)) (mZ (S ω0.1))
        · rw [if_pos c]
          rcases sub c with c' | c'
          · rw [if_pos c']; split_ifs <;> norm_num
          · rw [if_pos c']; split_ifs <;> norm_num
        · rw [if_neg c]; split_ifs <;> norm_num
      refine (sum_le_sum fun ω1 _ => mul_le_mul_of_nonneg_left (h1 ω1) (q10 _ _ _)).trans ?_
      simp only [mul_add, sum_add_distrib]
      refine add_le_add ?_ le_rfl
      refine le_trans (le_of_eq ?_) (q1x ω0.1 ω0.2 y)
      rw [hg1]
      rw [supp (q1 ω0.1 ω0.2) fun ω => if y ∈ allPts (demI H (mU_sub (lev := lev) (S ω0.1))
        (mU_lev (S ω0.1))) ω then (1 : ℝ) else 0]
      unfold Realization.prob
      refine sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    have e : Realization.prob q (fun ω => y ∈ touchedBy (R ω)) =
        ∑ ω, q ω * (if y ∈ touchedBy (R ω) then 1 else 0) := by
      unfold Realization.prob
      refine sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [e, total]
    refine (sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left (inner ω0) (q00 _)).trans ?_
    simp only [mul_add, sum_add_distrib]
    -- family III, averaged
    have PIII : ∑ ω0 : Ω0', q0 ω0.1 * ∑ ω1 : Ω1 ω0, q1 ω0.1 ω0.2 ω1.1 * (96 * ∑ i : Fin 3,
        ∑ τ ∈ range (L + 1), iterP (fam lev P i) τ (fun z => indS (mS lev (S ω0.1)) z +
          indS (allPts (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω1.1) z) y) ≤
        x ^ (2 * F + 5 - d) := by
      set Ω01 := Σ ω0 : Ω0', Ω1 ω0
      set w : Ω01 → ℝ := fun p => q0 p.1.1 * q1 p.1.1 p.1.2 p.2.1 with hw
      set f : Ω01 → ι → ℝ := fun p z => indS (mS lev (S p.1.1)) z +
        indS (allPts (demI H (mU_sub (lev := lev) (S p.1.1)) (mU_lev (S p.1.1))) p.2.1) z with hf
      have E : ∀ z, ∑ p, w p * f p z ≤ x ^ (F + 4 - d) := by
        intro z
        rw [Fintype.sum_sigma]
        have h1 : ∀ ω0 : Ω0', ∑ ω1 : Ω1 ω0, w ⟨ω0, ω1⟩ * f ⟨ω0, ω1⟩ z ≤
            q0 ω0.1 * indS (mS lev (S ω0.1)) z + q0 ω0.1 * (96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1),
              iterP (fam lev P i) τ (indS (mS lev (S ω0.1))) z) := by
          intro ω0
          have e : ∑ ω1 : Ω1 ω0, w ⟨ω0, ω1⟩ * f ⟨ω0, ω1⟩ z = q0 ω0.1 * (indS (mS lev (S ω0.1)) z +
              ∑ ω, q1 ω0.1 ω0.2 ω * indS (allPts (demI H (mU_sub (lev := lev) (S ω0.1))
                (mU_lev (S ω0.1))) ω) z) := by
            have e1 : ∀ ω1 : Ω1 ω0, w ⟨ω0, ω1⟩ * f ⟨ω0, ω1⟩ z =
                q0 ω0.1 * (q1 ω0.1 ω0.2 ω1.1 * indS (mS lev (S ω0.1)) z +
                  q1 ω0.1 ω0.2 ω1.1 * indS (allPts (demI H (mU_sub (lev := lev) (S ω0.1))
                    (mU_lev (S ω0.1))) ω1.1) z) := fun ω1 => by
              simp only [hw, hf]; ring
            rw [sum_congr rfl fun ω1 _ => e1 ω1, ← mul_sum, sum_add_distrib, ← sum_mul,
              supp1 (q1 ω0.1 ω0.2), q11, one_mul, supp (q1 ω0.1 ω0.2) fun ω => indS (allPts
                (demI H (mU_sub (lev := lev) (S ω0.1)) (mU_lev (S ω0.1))) ω) z]
          rw [e, mul_add]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (q00 _))
          refine le_trans (le_of_eq ?_) (q1x ω0.1 ω0.2 z)
          unfold Realization.prob
          refine sum_congr rfl fun ω _ => ?_
          unfold indS
          split_ifs <;> simp
        refine (sum_le_sum fun ω0 _ => h1 ω0).trans ?_
        rw [sum_add_distrib]
        refine (add_le_add (P0 z) (PI z)).trans ?_
        have h2 : p0 ≤ x ^ (F + 3 - d) := rp_le x1 (by linarith)
        exact (add_le_add h2 le_rfl).trans (twoc (F + 3) (F + 4) (by linarith))
      have h1 := avg hU w f (Real.rpow_nonneg x0.le _) E L y
      rw [Fintype.sum_sigma] at h1
      refine le_trans (le_of_eq (sum_congr rfl fun ω0 _ => ?_)) (h1.trans
        ((lin288 _ (Real.rpow_nonneg x0.le _) (F + 4) rfl).trans (le_of_eq (by congr 1; ring))))
      rw [mul_sum]
      exact sum_congr rfl fun ω1 _ => by simp only [hw, hf]; rw [mul_assoc]
    refine (add_le_add (PI y) PIII).trans ?_
    have h2 : p2 ≤ x ^ (2 * F + 5 - d) := rp_le x1 (by linarith)
    refine (add_le_add h2 le_rfl).trans ((twoc (2 * F + 5) (2 * F + 6) (by linarith)).trans ?_)
    exact rp_le x1 (by linarith [K.dM])
  -- assembly
  refine ⟨Ω, inferInstance, q, R, fun ω => mA (S ω.1.1), fun ω => mZ (S ω.1.1), qnn, qsum, touch,
    fun ω _ => ?_⟩
  have mk := mk0 ω.1.1 ω.1.2
  have ok1 := q1ok ω.1.1 ω.1.2 ω.2.1.1 ω.2.1.2
  have ok3 := q3ok ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  have N := hR ω
  have ap' := ap ω.1 ω.2.1
  refine ⟨N.frame, fun y => ?_, ?_⟩
  · have h1 := ball_count (H0 := H0) H rad mk ok1 ap' ok3 y (touchedBy (R ω)) N.touched
    have sub : inBall Γ H0 y (touchedBy (R ω)) ⊆ ball Γ H0 y ∩ touchedBy (R ω) := by
      intro z hz
      unfold inBall at hz
      obtain ⟨z1, z2⟩ := mem_filter.1 hz
      exact mem_inter.2 ⟨mem_ball.2 z2, z1⟩
    exact (card_le_card sub).trans h1
  -- the two sides
  have same : ∀ T : Finset ι, Network.ind T = indS T := fun T => funext fun z => by
    unfold Network.ind indS; split_ifs <;> rfl
  have massD : ∀ (M : Fin 3) j, 2 * h ≤ 2 * j → ∀ v,
      iterP (fam lev P M) j (Network.ind (touchedBy (R ω))) v ≤ x ^ (K.e - d) := by
    intro M j hj v
    have hj' : h ≤ j := by omega
    have massI : Mass (fam lev P) h (allPts (demI H (mU_sub (lev := lev) (S ω.1.1))
        (mU_lev (S ω.1.1))) ω.2.1.1) cI := by
      intro l hl z
      refine (ok1.mass l hl z).trans ((stepL 3).trans (le_of_eq ?_))
      rw [hcI]; congr 1; ring
    have massIII : Mass (fam lev P) h (allPts (demIII (C := C ω.1 ω.2.1) (fa := fa ω.1 ω.2.1)
        (fz := fz ω.1 ω.2.1) H) ω.2.2.1) cIII := by
      intro l hl z
      refine (ok3.mass l hl z).trans ((stepL (F + 5)).trans (le_of_eq ?_))
      rw [hcIII]; congr 1; ring
    rw [same, iter_op]
    refine (mass_subset hU N.touched massI massIII _ (by simpa using hj') v).trans ?_
    have h1 : cI ≤ x ^ (2 * F + 6 - d) := rp_le x1 (by linarith)
    refine (add_le_add h1 le_rfl).trans ((twoc (2 * F + 6) (2 * F + 7) (by linarith)).trans ?_)
    exact rp_le x1 (by rw [K.he, ← hF]; linarith)
  have test := fun c => mk.test c
  have kA : kindM P (⟨0, by omega⟩ : Fin (Kk + 2)) = fam lev P 0 := if_neg (by simp)
  have kZ : kindM P (⟨1, by omega⟩ : Fin (Kk + 2)) = fam lev P 1 := if_pos rfl
  have touched : ∀ w ∈ touchedBy (R ω), w ∈ allPts (demI H (mU_sub (lev := lev) (S ω.1.1))
        (mU_lev (S ω.1.1))) ω.2.1.1 ∨
      w ∈ allPts (demIII (C := C ω.1 ω.2.1) (fa := fa ω.1 ω.2.1) (fz := fz ω.1 ω.2.1) H) ω.2.2.1 :=
    fun w hw => mem_union.1 (N.touched hw)
  have notboth : ∀ y ∈ mA (S ω.1.1), y ∉ mZ (S ω.1.1) := ap'.AZ
  have sideA : MSide P (touchedBy (R ω)) (mA (S ω.1.1)) n (2 * h) Jm d K.e (1 / 4) 3 := by
    refine ⟨⟨fun v => ?_, fun j j1 j2 v => ?_, fun u y hy y' hy' c c' => ?_, fun w hw y hy i i1 i2 => ?_⟩,
      fun j j1 _ v => massD 0 j j1 v⟩
    · have h1 := (test ⟨0, by omega⟩ (2 * h) (by omega) le_rfl v).1
      rw [kA, fam0] at h1
      exact le_trans (le_of_eq (by rw [hχ]; ring)) h1
    · have h1 := (test ⟨0, by omega⟩ j j1 j2 v).2
      rw [kA, fam0] at h1
      exact h1
    · rw [same] at c c'
      have n1 := reach_near H (M := 0) K.Jmh c
      have n2 := reach_near H (M := 0) K.Jmh c'
      have n3 : Near Γ Hs y y' := Near.mono (Near.trans (Near.symm n1) n2) (by have := rad.Hs; omega)
      exact (A_near (lev := lev) mk hy (mem_union_left _ (mem_union_left _ hy')) n3).1
    · rw [same]
      by_contra c
      have n1 := reach_near H (M := 0) (le_trans i2.le K.Jmh) c
      have lv := reach_lev H c
      exact clear_mark H rad mk ok1 ap' ok3 (Or.inl hy) i1 i2 n1
        ⟨fun _ => lv, fun z => absurd z (notboth y hy)⟩ (touched w hw)
  have sideZ : MSide (fun u v => P v u) (touchedBy (R ω)) (mZ (S ω.1.1)) n (2 * h) Jm d K.e (1 / 4) 3 := by
    have fm : fam lev P 1 = fun u v => P v u := rfl
    refine ⟨⟨fun v => ?_, fun j j1 j2 v => ?_, fun u y hy y' hy' c c' => ?_, fun w hw y hy i i1 i2 => ?_⟩,
      fun j j1 _ v => fm ▸ massD 1 j j1 v⟩
    · have h1 := (test ⟨1, by omega⟩ (2 * h) (by omega) le_rfl v).1
      rw [kZ, fm] at h1
      exact le_trans (le_of_eq (by rw [hχ]; ring)) h1
    · have h1 := (test ⟨1, by omega⟩ j j1 j2 v).2
      rw [kZ, fm] at h1
      exact h1
    · rw [same] at c c'
      have n1 := reach_near H (M := 1) K.Jmh (fm ▸ c)
      have n2 := reach_near H (M := 1) K.Jmh (fm ▸ c')
      have n3 : Near Γ Hs y y' := Near.mono (Near.trans (Near.symm n1) n2) (by have := rad.Hs; omega)
      exact (Z_near (lev := lev) mk hy (mem_union_left _ (mem_union_right _ hy')) n3).1
    · rw [same]
      by_contra c
      have n1 := reach_near H (M := 1) (le_trans i2.le K.Jmh) (fm ▸ c)
      have lv : lev w = lev y + i := by
        refine reach_lev H (u := y) (x := w) ?_
        have e := iter_transpose P i w y
        rw [same, same] at e
        rwa [e] at c
      exact clear_mark H rad mk ok1 ap' ok3 (Or.inr hy) i1 i2 n1
        ⟨fun z => absurd hy (notboth y z), fun _ => lv⟩ (touched w hw)
  exact ⟨N.subA, N.offA, N.subZ, N.offZ, sideA, sideZ⟩

/-- **The assembly step.** -/
theorem stepSystemAssembly : StepSystemAssembly := stepSystemAssembly_of_mass stepRoutedMass

end Realization.Families
