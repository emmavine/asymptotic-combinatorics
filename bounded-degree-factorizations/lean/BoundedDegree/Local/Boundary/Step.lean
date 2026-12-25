module

public import BoundedDegree.Local.Boundary.Main

@[expose] public section

/-!
# `BoundaryStep` (IX.4(a), (c)) and the assembly of `LocalSteps`
-/

namespace BoundedDegree.Local.Boundary

open Finset Real Filter BoundedDegree
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **`BoundaryStep`**, from Proposition XVII (`BoundaryCore`), the central integral (`CStep`) and the
cleaning. -/
theorem boundaryStep_of (D : Data) (L Δ : ℕ) {e : ℝ} (e0 : 0 ≤ e) (eρ : e < rho0)
    (hDev : ∀ N j a (G : SimpleGraph (Fin N)), D.Dev N j a G = devL L N j G)
    (hclean : CleaningStep D rho0) (hC : CStep L Δ) (hB : BoundaryCore L Δ) :
    ∃ CY0 > (0 : ℝ), ∀ CY ≥ CY0, BoundaryStep D Δ CY e := by
  obtain ⟨c1, c10, hC⟩ := hC
  obtain ⟨c2, c20, hB⟩ := hB
  set c0 : ℝ := min c1 c2 with hc0
  have c00 : 0 < c0 := lt_min c10 c20
  obtain ⟨K, hK⟩ := hC c0 c00 (min_le_left _ _)
  obtain ⟨NC, hK⟩ := hK 1 one_pos
  obtain ⟨C, C0, NB, hB⟩ := hB c0 c00 (min_le_right _ _)
  obtain ⟨NL, hclean⟩ := hclean
  refine ⟨max K 0 + C + 1, by have := le_max_right K 0; linarith, fun CY hCY => ?_⟩
  -- constants
  set β : ℝ := 2 + 5 * C ^ 2 with hβ
  set κ : ℝ := 2 * Δ * Real.exp (Δ * β) with hκ
  set K1 : ℝ := C ^ 2 * Δ + κ * (Real.exp 1 * Δ * (2 + 2 * C ^ 2)) + 2 * κ ^ 2 * (Real.exp 1 ^ 2 * Δ * C ^ 2)
    with hK1
  set K2 : ℝ := κ * (Real.exp 1 * Δ * C ^ 2) with hK2
  set A : ℝ := C + K1 + K2 + 3 * Δ ^ 2 + 32 * Δ + Δ with hA
  have κ0 : 0 ≤ κ := by positivity
  have K10 : 0 ≤ K1 := by positivity
  have K20 : 0 ≤ K2 := by positivity
  have A0 : 0 ≤ A := by positivity
  -- the thresholds on j
  have r0 : rho0 = 1 / 1000 := rfl
  have small : ∀ (c ε : ℝ), 0 < c → 0 < ε → ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ^ (-ε) ≤ 1 := by
    intro c ε c0' ε0
    have h : Tendsto (fun j : ℕ => c * (j : ℝ) ^ (-ε)) atTop (𝓝 (c * 0)) :=
      ((tendsto_rpow_neg_atTop ε0).comp tendsto_natCast_atTop_atTop).const_mul c
    rw [mul_zero] at h
    exact (h.eventually_lt_const one_pos).mono fun _ h => h.le
  set c3 : ℝ := 4 * Real.exp 1 * Δ + 2 * Real.exp (Δ * β) * (Real.exp 1 * Δ) + 2 with hc3
  have c30 : 0 < c3 := by positivity
  have ev : ∀ᶠ j : ℕ in atTop, (c3 * (j : ℝ) ^ (-(6 * rho0)) ≤ 1)
      ∧ (20 * (A + 1) * (j : ℝ) ^ (-(3 * rho0)) ≤ 1) ∧ 4 * Δ + 5 ≤ j := by
    refine ((small c3 (6 * rho0) c30 (by rw [r0]; norm_num)).and
      ((small (20 * (A + 1)) (3 * rho0) (by positivity) (by rw [r0]; norm_num)).and
        (eventually_ge_atTop (4 * Δ + 5))))
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 ev
  obtain ⟨NJ, hNJ⟩ := bN_large J0
  refine ⟨max NL (max NC (max NB NJ)), fun N hN j a hR G hG hfail _ => ?_⟩
  have hNL : NL ≤ N := le_trans (le_max_left _ _) hN
  have hNC : NC ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNB : NB ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hNJ' : NJ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hR' := hR
  obtain ⟨hbj, hjN, ha1, haΔ, hNj, hNa⟩ := hR'
  obtain ⟨s6, s3, jΔ⟩ := hJ0 j (by exact_mod_cast hNJ N hNJ' j hbj)
  have hreg : IsRegular G j := (mem_filter.1 hG).2
  obtain ⟨hcl, hL⟩ := (hclean N hNL j hbj hjN hNj).2.1 G hG hfail
  set S := D.S N j G with hS
  set n := S.card with hn
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have ja : 2 * a < j := by omega
  have aj5 : 5 ≤ a * j := le_trans (by omega : 5 ≤ j) (Nat.le_mul_of_pos_left j (by omega))
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have Δa : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
  have jN : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
  -- powers of j
  set P : ℝ → ℝ := fun x => (j : ℝ) ^ x with hP
  have Pp : ∀ x, 0 < P x := fun x => Real.rpow_pos_of_pos j0 x
  have Pm : ∀ {x y : ℝ}, x ≤ y → P x ≤ P y := fun h => Real.rpow_le_rpow_of_exponent_le j1 h
  have Pa : ∀ x y : ℝ, P (x + y) = P x * P y := fun x y => Real.rpow_add j0 x y
  -- small degrees towards the removed set
  have wle : ∀ v ∉ S, (rdeg G S v : ℝ) / j ≤ P (-(6 * rho0)) := by
    intro v hv
    have h := hcl.deg v hv
    rw [div_le_iff₀ j0]
    have e1 : P (-(6 * rho0)) * j = (j : ℝ) ^ (1 - 6 * rho0) := by
      have h1 : (j : ℝ) = P 1 := (Real.rpow_one _).symm
      conv_lhs => arg 2; rw [h1]
      rw [← Pa]; simp only [hP]; congr 1; ring
    rw [e1]; exact h
  have P60 := (Pp (-(6 * rho0))).le
  have c3le : ∀ d : ℝ, d ≤ c3 → d * P (-(6 * rho0)) ≤ 1 := fun d hd =>
    (mul_le_mul_of_nonneg_right hd P60).trans s6
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have E1 : (0 : ℝ) ≤ Real.exp 1 * Δ := by positivity
  have E2 : (0 : ℝ) ≤ 2 * Real.exp (Δ * β) * (Real.exp 1 * Δ) := by positivity
  have hw : ∀ v ∉ S, (rdeg G S v : ℝ) / j ≤ 1 / 2 := by
    intro v hv
    refine (wle v hv).trans ?_
    have := c3le 2 (by rw [hc3]; linarith)
    linarith
  have hw1 : ∀ v ∉ S, Real.exp 1 * Δ * ((rdeg G S v : ℝ) / j) ≤ 1 / 4 := by
    intro v hv
    refine (mul_le_mul_of_nonneg_left (wle v hv) E1).trans ?_
    have := c3le (4 * Real.exp 1 * Δ) (by rw [hc3]; linarith)
    linarith
  have hw2 : ∀ v ∉ S, 2 * Real.exp (Δ * (2 + 5 * C ^ 2)) * (Real.exp 1 * Δ * ((rdeg G S v : ℝ) / j)) ≤ 1 := by
    intro v hv
    rw [← hβ]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wle v hv) E1) (by positivity)).trans ?_
    have := c3le (2 * Real.exp (Δ * β) * (Real.exp 1 * Δ)) (by rw [hc3]; linarith)
    linear_combination this
  -- the central integral and Proposition XVII
  obtain ⟨I00, hlog, -⟩ := hK N hNC j a hR G hG
  set I := I0 L G j a c0 with hI
  set dev := devL L N j G with hdev
  have dev0 : 0 ≤ dev := devL_nonneg _ _ _ _
  obtain ⟨M, Ms, M0, Mrow, Md, hcore⟩ := hB N hNB j a hR G hG S hcl
  set E : ℝ := C * (n * P (-(10 * rho0)) + 1 / (N : ℝ) ^ 4) with hE
  have main := reinsert (Δ := Δ) (C := C) (I := I) (E := E) (M := M) (S := S) hreg ha1 haΔ ja aj5 hNa hNj C0 I00.le
    Ms M0 Mrow Md hw hw1 hw2 (fun l h1 h2 h3 h4 => by
      refine (hcore l h1 h2 h3 h4).trans (le_of_eq ?_)
      rw [hE, ← hn]
      congr 2
      simp only [hP]
      ring)
  rw [← hn, ← hβ, ← hκ] at main
  set W2 : ℝ := ∑ v, wS G S j v ^ 2 with hW2
  have W20 : 0 ≤ W2 := sum_nonneg fun _ _ => sq_nonneg _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the three prefactors
  set p : ℝ := a / j with hp
  have p0 : 0 < p := div_pos a0 j0
  have p2 : p ≤ 1 / 2 := by
    rw [hp, div_le_iff₀ j0]
    have : (2 : ℝ) * a ≤ j := by exact_mod_cast (by omega : 2 * a ≤ j)
    linarith
  have q0 : 0 < 1 - p := by linarith
  have V1 : ((j : ℝ) ^ a / j.descFactorial a) ^ n ≤ Real.exp (2 * a ^ 2 * n / j) := by
    have df0 : (0 : ℝ) < j.descFactorial a := by
      exact_mod_cast Nat.descFactorial_pos.2 (by omega : a ≤ j)
    have ja0 : (0 : ℝ) < (j : ℝ) - a := by
      have : (a : ℝ) < j := by exact_mod_cast (by omega : a < j)
      linarith
    have h1 : ((j : ℝ) - a) ^ a ≤ j.descFactorial a := by
      have h := Nat.pow_sub_le_descFactorial j a
      have h' : (j - a) ^ a ≤ j.descFactorial a := (Nat.pow_le_pow_left (by omega) _).trans h
      have := (Nat.cast_le (α := ℝ)).2 h'
      rwa [Nat.cast_pow, Nat.cast_sub (show a ≤ j by omega)] at this
    have h2 : (j : ℝ) ^ a / j.descFactorial a ≤ Real.exp (2 * a ^ 2 / j) := by
      have h3 : (j : ℝ) ≤ Real.exp (2 * a / j) * (j - a) := by
        have h4 := Real.add_one_le_exp (2 * a / j)
        have h5 : (j : ℝ) ≤ (2 * a / j + 1) * (j - a) := by
          have e : (2 * (a : ℝ) / j + 1) * (j - a) = j + a * (j - 2 * a) / j := by field_simp; ring
          rw [e]
          have : (2 : ℝ) * a ≤ j := by exact_mod_cast (by omega : 2 * a ≤ j)
          have : 0 ≤ (a : ℝ) * (j - 2 * a) / j := div_nonneg (mul_nonneg a0.le (by linarith)) j0.le
          linarith
        exact h5.trans (mul_le_mul_of_nonneg_right h4 ja0.le)
      rw [div_le_iff₀ df0]
      refine (pow_le_pow_left₀ j0.le h3 a).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      have e : (a : ℝ) * (2 * a / j) = 2 * a ^ 2 / j := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (div_nonneg (pow_nonneg j0.le _) df0.le) h2 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  have eSle : (eS G S : ℝ) ≤ n * j / 2 := by
    have h1 := sum_rdeg_S G S
    have h2 : ∑ u ∈ S, rdeg G S u ≤ n * j := by
      rw [hn, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun u _ => rdeg_le hreg S u
    have h3 : 2 * eS G S ≤ n * j := h1 ▸ h2
    have : (2 : ℝ) * eS G S ≤ n * j := by exact_mod_cast h3
    linarith
  have V2 : ((1 - p) ^ eS G S)⁻¹ ≤ Real.exp ((a : ℝ) * eS G S / j + a ^ 2 * n / j) := by
    have h1 : (1 - p)⁻¹ ≤ Real.exp (p + 2 * p ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ q0]
      have h2 := Real.add_one_le_exp (p + 2 * p ^ 2)
      have h3 : 1 ≤ (p + 2 * p ^ 2 + 1) * (1 - p) := by
        have h4 : 0 ≤ p ^ 2 * (1 - 2 * p) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_right h2 q0.le)
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (inv_nonneg.2 q0.le) h1 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h5 := mul_le_mul_of_nonneg_right eSle (show 0 ≤ 2 * p ^ 2 by positivity)
    have e1 : (eS G S : ℝ) * p = a * eS G S / j := by rw [hp]; ring
    have e2 : (n : ℝ) * j / 2 * (2 * p ^ 2) = a ^ 2 * n / j := by rw [hp]; field_simp
    linear_combination h5 + e1 + e2
  set lg : ℝ := Real.log j with hlg
  have lg0 : 0 ≤ lg := Real.log_nonneg j1
  set sq : ℝ := √(j : ℝ) with hsq
  have sq0 : 0 < sq := Real.sqrt_pos.2 j0
  have V3 : Hb G S a j ≤ Real.exp (-((a : ℝ) * eS G S / j) + 32 * Δ * n / sq + Δ * n * lg / sq) := by
    unfold Hb
    rw [← hn, Real.exp_le_exp, add_assoc, add_assoc]
    have sa : √(a : ℝ) ≤ a := by
      rw [Real.sqrt_le_left a0.le]
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith
    have saj : √((a : ℝ) * j) = √a * sq := by rw [Real.sqrt_mul a0.le]
    have sa0 : 0 < √(a : ℝ) := Real.sqrt_pos.2 a0
    have asa : (a : ℝ) / √a = √a := Real.div_sqrt
    refine add_le_add le_rfl (add_le_add ?_ ?_)
    · have e : 32 * (√((a : ℝ) * j))⁻¹ * ((a * n : ℕ) : ℝ) = 32 * (a / √a) * n / sq := by
        rw [saj, Nat.cast_mul]; field_simp
      rw [e, asa]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sa.trans Δa) (by norm_num)) n0) sq0.le
    · have e1 : √(((a * n : ℕ) : ℝ) * ((n : ℝ) / j)) = √a * n / sq := by
        have h : ((a * n : ℕ) : ℝ) * ((n : ℝ) / j) = (√a * n / sq) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt a0.le, hsq, Real.sq_sqrt j0.le, Nat.cast_mul]; ring
        rw [h, Real.sqrt_sq (div_nonneg (mul_nonneg sa0.le n0) sq0.le)]
      have l1 : Real.log (1 / (√((a : ℝ) * j))⁻¹) / 2 ≤ lg := by
        rw [one_div, inv_inv, Real.log_sqrt (mul_nonneg a0.le j0.le)]
        have h : Real.log ((a : ℝ) * j) ≤ 2 * lg := by
          rw [Real.log_mul a0.ne' j0.ne']
          have : Real.log a ≤ lg := Real.log_le_log a0 (by exact_mod_cast (by omega : a ≤ j))
          linarith
        linarith
      rw [e1]
      refine (mul_le_mul_of_nonneg_right l1 (div_nonneg (mul_nonneg sa0.le n0) sq0.le)).trans ?_
      have e : lg * (√a * n / sq) = √a * n * lg / sq := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sa.trans Δa) n0) lg0) sq0.le
  -- the total exponent
  set T : ℝ := n * P (-(10 * rho0)) with hT
  have T0 : 0 ≤ T := mul_nonneg n0 (Pp _).le
  have X1 : cc * (Zf G a : ℝ) / Bf N j a
      ≤ 2 * I * Real.exp (C * T + C / (N : ℝ) ^ 4 + 3 * a ^ 2 * n / j + 32 * Δ * n / sq + Δ * n * lg / sq
          + K1 * W2 + K2 * n / j) := by
    refine main.trans ?_
    have m1 : ((j : ℝ) ^ a / j.descFactorial a) ^ n / (1 - p) ^ eS G S * Hb G S a j
        ≤ Real.exp (2 * a ^ 2 * n / j + ((a : ℝ) * eS G S / j + a ^ 2 * n / j)
            + (-((a : ℝ) * eS G S / j) + 32 * Δ * n / sq + Δ * n * lg / sq)) := by
      rw [div_eq_mul_inv, Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul V1 V2 (inv_nonneg.2 (pow_nonneg q0.le _)) (Real.exp_pos _).le) V3
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have e1 : 2 * I * Real.exp E * ((j : ℝ) ^ a / j.descFactorial a) ^ n / (1 - p) ^ eS G S * Hb G S a j
        = 2 * I * Real.exp E * (((j : ℝ) ^ a / j.descFactorial a) ^ n / (1 - p) ^ eS G S * Hb G S a j) := by
      ring
    rw [e1]
    have I20 : 0 ≤ 2 * I := mul_nonneg zero_le_two I00.le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1
      (mul_nonneg I20 (Real.exp_pos _).le)) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc (2 * I), ← Real.exp_add, mul_assoc (2 * I), ← Real.exp_add]
    congr 2
    rw [hE, hK1, hK2]
    ring
  -- L_S
  set R : ℝ := ∑ v ∈ Sᶜ.filter (fun v => (j : ℝ) ^ (1 - 12 * rho0) ≤ rdeg G S v), (rdeg G S v : ℝ) with hRd
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have LS : D.L N j G = n * P (1 - 6 * rho0) + R := by rw [hL]; rfl
  have rsum : ∑ v ∈ Sᶜ, (rdeg G S v : ℝ) ≤ n * j := by
    have e1 : ∑ v, rdeg G S v = n * j := by
      have h : ∀ v, rdeg G S v = ∑ u ∈ S, (if G.Adj v u then 1 else 0) := fun v => by
        rw [rdeg_eq, card_filter]
      simp only [h]
      rw [sum_comm, hn, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_filter]
      refine Eq.trans ?_ (nbr_card hreg u)
      exact congrArg card (filter_congr fun v _ => G.adj_comm _ _)
    have h2 : ∑ v ∈ Sᶜ, rdeg G S v ≤ n * j := (sum_le_sum_of_subset (subset_univ _)).trans_eq e1
    exact_mod_cast h2
  have W2le : W2 ≤ n * P (-(12 * rho0)) + R * P (-1 - 6 * rho0) := by
    have h1 : W2 = ∑ v ∈ Sᶜ, ((rdeg G S v : ℝ) / j) ^ 2 := by
      rw [hW2]
      refine (sum_subset (subset_univ (Sᶜ)) fun v _ hv => ?_).symm.trans (sum_congr rfl fun v hv => ?_)
      · rw [mem_compl, not_not] at hv; simp [wS, hv]
      · simp only [wS, if_neg (mem_compl.1 hv)]
    have jm : (j : ℝ)⁻¹ = P (-1) := (Real.rpow_neg_one _).symm
    have pt : ∀ v ∈ Sᶜ, ((rdeg G S v : ℝ) / j) ^ 2
        ≤ (rdeg G S v : ℝ) * (P (-(12 * rho0)) / j)
          + (if (j : ℝ) ^ (1 - 12 * rho0) ≤ rdeg G S v then (rdeg G S v : ℝ) * P (-1 - 6 * rho0) else 0) := by
      intro v hv
      have hv' := mem_compl.1 hv
      have r0' : (0 : ℝ) ≤ rdeg G S v := Nat.cast_nonneg _
      have e : ((rdeg G S v : ℝ) / j) ^ 2 = (rdeg G S v : ℝ) * ((rdeg G S v : ℝ) / j / j) := by
        field_simp
      rw [e]
      split_ifs with h
      · have h1 : (rdeg G S v : ℝ) / j / j ≤ P (-1 - 6 * rho0) := by
          have h2 := div_le_div_of_nonneg_right (wle v hv') j0.le
          have e2 : P (-(6 * rho0)) / j = P (-1 - 6 * rho0) := by
            rw [div_eq_mul_inv, jm, ← Pa]; congr 1; ring
          rwa [e2] at h2
        have h3 := mul_le_mul_of_nonneg_left h1 r0'
        have h4 : 0 ≤ (rdeg G S v : ℝ) * (P (-(12 * rho0)) / j) :=
          mul_nonneg r0' (div_nonneg (Pp _).le j0.le)
        linarith
      · rw [add_zero]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ j0.le) r0'
        rw [div_le_iff₀ j0]
        have e2 : P (-(12 * rho0)) * j = (j : ℝ) ^ (1 - 12 * rho0) := by
          have h1 : (j : ℝ) = P 1 := (Real.rpow_one _).symm
          conv_lhs => arg 2; rw [h1]
          rw [← Pa]; simp only [hP]; congr 1; ring
        rw [e2]; exact (not_le.1 h).le
    rw [h1]
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_filter, ← sum_mul, ← hRd]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_right rsum (div_nonneg (Pp _).le j0.le)).trans_eq ?_
    field_simp
  -- everything is at most L_S / (2 λ)
  have r6 : 6 * rho0 = 6 / 1000 := by rw [r0]; norm_num
  have invj : (j : ℝ)⁻¹ ≤ P (-(10 * rho0)) := by
    rw [← Real.rpow_neg_one]; exact Pm (by rw [r0]; norm_num)
  have invsq : sq⁻¹ = P (-(1 / 2)) := by
    rw [hsq, Real.sqrt_eq_rpow]; simp only [hP]; rw [Real.rpow_neg j0.le]
  have invsq' : sq⁻¹ ≤ P (-(10 * rho0)) := by rw [invsq]; exact Pm (by rw [r0]; norm_num)
  have lgsq : lg / sq ≤ 4 * P (-(10 * rho0)) := by
    have h := Real.log_le_rpow_div j0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have h' : lg ≤ 4 * P (1 / 4) := by
      refine h.trans_eq ?_
      simp only [hP]; ring
    rw [div_eq_mul_inv, invsq]
    refine (mul_le_mul_of_nonneg_right h' (Pp _).le).trans ?_
    rw [mul_assoc, ← Pa]
    exact mul_le_mul_of_nonneg_left (Pm (by rw [r0]; norm_num)) (by norm_num)
  set Z : ℝ := n * P (-(10 * rho0)) + R * P (-1 - 6 * rho0) with hZ
  have Z0 : 0 ≤ Z := add_nonneg T0 (mul_nonneg R0 (Pp _).le)
  have W2Z : W2 ≤ Z := by
    refine W2le.trans (add_le_add (mul_le_mul_of_nonneg_left (Pm ?_) n0) le_rfl)
    rw [r0]; norm_num
  have TZ : T ≤ Z := le_add_of_nonneg_right (mul_nonneg R0 (Pp _).le)
  have nj : (n : ℝ) / j ≤ Z := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left invj n0).trans TZ
  have nsq : (n : ℝ) / sq ≤ Z := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left invsq' n0).trans TZ
  have nlg : (n : ℝ) * lg / sq ≤ 4 * Z := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left lgsq n0).trans ?_
    have e : (n : ℝ) * (4 * P (-(10 * rho0))) = 4 * T := by rw [hT]; ring
    rw [e]; linarith
  have expo : C * T + 3 * a ^ 2 * n / j + 32 * Δ * n / sq + Δ * n * lg / sq + K1 * W2 + K2 * n / j
      ≤ 4 * A * Z := by
    have h1 := mul_le_mul_of_nonneg_left TZ C0
    have h2 : 3 * (a : ℝ) ^ 2 * n / j ≤ 3 * Δ ^ 2 * Z := by
      rw [mul_div_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0.le Δa 2) (by norm_num)) nj
        (div_nonneg n0 j0.le) (by positivity)
    have h3 : 32 * (Δ : ℝ) * n / sq ≤ 32 * Δ * Z := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left nsq (by positivity)
    have h4 : (Δ : ℝ) * n * lg / sq ≤ Δ * (4 * Z) := by
      have e : (Δ : ℝ) * n * lg / sq = Δ * (n * lg / sq) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left nlg (Nat.cast_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left W2Z K10
    have h6 : K2 * n / j ≤ K2 * Z := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left nj K20
    have h7 : 0 ≤ (C + K1 + K2 + 3 * (Δ : ℝ) ^ 2 + 32 * Δ) * Z := mul_nonneg (by positivity) Z0
    have h8 : 0 ≤ (Δ : ℝ) * Z := mul_nonneg (Nat.cast_nonneg _) Z0
    rw [hA]
    linarith
  have final : 4 * A * Z ≤ D.L N j G / (2 * lam e j) := by
    have lp : 0 < lam e j := Real.rpow_pos_of_pos j0 _
    rw [le_div_iff₀ (mul_pos two_pos lp), LS]
    have lP : lam e j = P (1 + e) := rfl
    have small8 : 8 * A * P (-(3 * rho0)) ≤ 1 := by
      have h : 8 * A ≤ 20 * (A + 1) := by linarith
      exact (mul_le_mul_of_nonneg_right h (Pp _).le).trans s3
    have t1 : 8 * A * P (-(10 * rho0)) * P (1 + e) ≤ P (1 - 6 * rho0) := by
      have h : P (-(10 * rho0)) * P (1 + e) ≤ P (-(3 * rho0)) * P (1 - 6 * rho0) := by
        rw [← Pa, ← Pa]; exact Pm (by rw [r0] at eρ ⊢; linarith)
      have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * A by positivity)
      have h2 := mul_le_mul_of_nonneg_right small8 (Pp (1 - 6 * rho0)).le
      linear_combination h1 + h2
    have t2 : 8 * A * P (-1 - 6 * rho0) * P (1 + e) ≤ 1 := by
      rw [mul_assoc, ← Pa]
      refine le_trans (mul_le_mul_of_nonneg_left (Pm ?_) (by positivity)) small8
      rw [r0] at eρ ⊢; linarith
    have h1 := mul_le_mul_of_nonneg_left t1 n0
    have h2 := mul_le_mul_of_nonneg_left t2 R0
    rw [hZ, lP]
    linear_combination h1 + h2
  -- conclusion
  have Bf0 : 0 < Bf N j a := Bf_pos N j a
  have cc0 : 0 < cc := cc_pos
  have Xe : Xv j a G = (cc * (Zf G a : ℝ) / Bf N j a) / (cc * Real.exp (uu a / N)) := by
    unfold Xv
    field_simp
  have den : 0 < cc * Real.exp (uu a / N) := mul_pos cc0 (Real.exp_pos _)
  have N4 : C / (N : ℝ) ^ 4 ≤ C * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ C0
    have h1 : ((N : ℝ) ^ 4)⁻¹ ≤ ((j : ℝ) ^ 4)⁻¹ := by
      exact inv_anti₀ (pow_pos j0 _) (pow_le_pow_left₀ j0.le jN 4)
    refine h1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_neg j0.le]
    exact Real.rpow_le_rpow_of_exponent_le j1 (by norm_num)
  have J32 : 0 ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg j0.le _
  have cen : 2 * I ≤ cc * Real.exp (uu a / N) * Real.exp (max K 0 * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    have h1 := (abs_le.1 hlog).2
    have h2 : K * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ))) ≤ max K 0 * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg dev0 J32)
    have I20 : 0 < 2 * I / cc := div_pos (mul_pos two_pos I00) cc0
    have h3 : 2 * I / cc ≤ Real.exp (uu a / N + max K 0 * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      rw [← Real.log_le_iff_le_exp I20]; linarith
    rw [div_le_iff₀ cc0, Real.exp_add] at h3
    linear_combination h3
  have Yle : max K 0 * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ))) + C * (j : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ Yv D CY N j a G := by
    unfold Yv
    rw [hDev, ← hdev]
    have h1 := mul_le_mul_of_nonneg_right hCY (add_nonneg dev0 J32)
    have h2 : 0 ≤ C * dev := mul_nonneg C0 dev0
    have h3 : (max K 0 + C + 1) * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ)))
        = max K 0 * (dev + (j : ℝ) ^ (-(3 / 2 : ℝ))) + C * (j : ℝ) ^ (-(3 / 2 : ℝ))
          + (C * dev + (dev + (j : ℝ) ^ (-(3 / 2 : ℝ)))) := by ring
    linarith
  rw [Xe, div_le_iff₀ den]
  refine X1.trans ?_
  refine (mul_le_mul_of_nonneg_right cen (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp (Yv D CY N j a G + D.L N j G / (2 * lam e j)))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) den.le
  linarith

/-- **`LocalSteps`** from `CStep` (§ 8) and `BoundaryCore` (§ 9, Proposition XVII with removed vertices). -/
theorem localSteps_of (hC : ∀ L Δ : ℕ, 4 ≤ L → CStep L Δ) (hB : ∀ L Δ : ℕ, 2000 < tau0 * (L + 1) → BoundaryCore L Δ) :
    LocalSteps := by
  intro Δ
  obtain ⟨L, hLd⟩ : ∃ L : ℕ, L = 2 * 10 ^ 16 + 4 := ⟨_, rfl⟩
  have hL4 : 4 ≤ L := by omega
  have hL : 2000 < tau0 * (L + 1) := by
    rw [hLd]; push_cast; norm_num [tau0]
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = alph L / 40 := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; exact div_pos (alph_pos L) (by norm_num)
  have ω1 : ω ≤ 1 / 1000000 := by
    have h : alph L ≤ 1 / 60000 := by
      unfold alph
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      linarith
    rw [hω]; linarith
  obtain ⟨D, hD⟩ : ∃ D : Data, D = cleanData (fun N j _ G => devL L N j G) rho0 := ⟨_, rfl⟩
  have hDev : ∀ N j a (G : SimpleGraph (Fin N)), D.Dev N j a G = devL L N j G := by
    intro N j a G; rw [hD]; rfl
  have r0 : rho0 = 1 / 1000 := rfl
  have hclean : CleaningStep D rho0 := by
    rw [hD]; exact cleaningStep _ (by rw [r0]; norm_num) (by rw [r0]; norm_num)
  have pat : PatternStep D Δ ω :=
    patternStep_of_mean D (fam L) (by funext N j a G; rw [hDev, devF_fam]) Δ ω0 (hω ▸ meanStep L)
  obtain ⟨C1, C10, cen⟩ := centralStep_of_steps D L Δ hL hDev hclean (Polymers.zStep Δ) (hC L Δ hL4) (Zones.kStep Δ)
  obtain ⟨C2, C20, bnd⟩ := boundaryStep_of D L Δ (e := ω / 2) (by linarith) (by rw [r0]; linarith) hDev hclean
    (hC L Δ hL4) (hB L Δ hL)
  refine ⟨D, rho0, ω, ω / 2, max C1 C2, by rw [r0]; norm_num, by linarith, by linarith, by linarith,
    by rw [r0]; linarith, by rw [r0]; norm_num, lt_max_of_lt_left C10, pat, hclean, ?_,
    bnd _ (le_max_right _ _)⟩
  obtain ⟨N0, cen⟩ := cen
  refine ⟨N0, fun N hN j a hR G hG hf hr => ?_⟩
  obtain ⟨h1, h2⟩ := cen N hN j a hR G hG hf hr
  refine ⟨h1, h2.trans ?_⟩
  unfold Yv
  refine mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg ?_ ?_)
  · rw [hDev]; exact devL_nonneg _ _ _ _
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end

end BoundedDegree.Local.Boundary
