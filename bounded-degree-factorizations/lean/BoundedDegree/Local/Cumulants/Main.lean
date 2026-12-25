module

public import BoundedDegree.Local.Cumulants.Deriv
public import BoundedDegree.Local.Cumulants.Laplace2

@[expose] public section

/-!
# `CStep`: the central integral (§ 8)
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory Filter
open scoped Real Classical Topology Nat
open BoundedDegree.Cum

noncomputable section

/-- Cauchy estimates and the order five Taylor remainder. -/
lemma taylor5 {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) :
    (∀ k : ℕ, ‖iteratedDeriv k f 0 / (k ! : ℂ)‖ ≤ M / R ^ k) ∧
    ∀ x : ℂ, ‖x‖ ≤ R / 2 →
      ‖f x - ∑ k ∈ range 5, iteratedDeriv k f 0 / (k ! : ℂ) * x ^ k‖ ≤ 2 * M * (‖x‖ / R) ^ 5 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) (by simp [abs_of_pos hR]))
  have hc : ∀ k : ℕ, ‖iteratedDeriv k f 0 / (k ! : ℂ)‖ ≤ M / R ^ k := by
    intro k
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hf hM
    have hk : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hk]
    exact h.trans (le_of_eq (by ring))
  refine ⟨hc, fun x hx => ?_⟩
  set q : ℝ := ‖x‖ / R with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hR]; linarith
  have hmem : x ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hmem
  have hs' : HasSum (fun k => iteratedDeriv k f 0 / (k ! : ℂ) * x ^ k) (f x) := by
    refine hs.congr_fun fun k => ?_
    simp only [sub_zero, smul_eq_mul]
    ring
  have h5 := (hasSum_nat_add_iff' 5).2 hs'
  have hg : HasSum (fun k => M * q ^ 5 * q ^ k) (M * q ^ 5 * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one q0 (by linarith)).mul_left _
  have hb : ∀ k, ‖iteratedDeriv (k + 5) f 0 / ((k + 5) ! : ℂ) * x ^ (k + 5)‖ ≤ M * q ^ 5 * q ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hc _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_add, add_comm 5 k, hq, div_pow]
    ring
  rw [← h5.tsum_eq]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have h2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

/-- The pattern counts are deterministically `O(N/j)`. -/
lemma dev_le (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ) (G : SimpleGraph (Fin N)), IsRegular G j →
    4 ≤ j → j ≤ N - 1 → devL L N j G ≤ C * (N / j) := by
  set B : ℝ := 2 ^ L * (1 + 2 ^ L) with hB
  refine ⟨(Fintype.card (FamIdx L) : ℝ) * (1 + B), by positivity, fun N j G hG hj hjN => ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjle : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
  have hNj : 1 ≤ (N : ℝ) / j := (one_le_div hj0).2 hjle
  have key : ∀ i : FamIdx L, |(fam L i).T N j G - (fam L i).t N j| ≤ (1 + B) * (N / j) := by
    intro i
    obtain ⟨hml, hconn, hloop, hadm⟩ := i.2
    change (fam L i).m + (fam L i).l ≤ L at hml
    change (fam L i).Connected at hconn
    change ¬(fam L i).hasLoop at hloop
    change (fam L i).Admissible at hadm
    generalize fam L i = F at *
    -- connectivity
    set s0 : Fin F.adjL.length ⊕ Fin F.cstL.length → Fin F.v :=
      Sum.elim (fun k => (F.adjL.get k).1) (fun k => (F.cstL.get k).1) with hs0
    set s1 : Fin F.adjL.length ⊕ Fin F.cstL.length → Fin F.v :=
      Sum.elim (fun k => (F.adjL.get k).2) (fun k => (F.cstL.get k).2) with hs1
    have hC : Conn s0 s1 := by
      intro P hP ⟨u, hu⟩ w
      have step : ∀ x y, (SimpleGraph.fromEdgeSet
          {e | ∃ p ∈ F.adjL ++ F.cstL, s(p.1, p.2) = e}).Adj x y → P x → P y := by
        intro x y hxy hx
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        obtain ⟨⟨p, hp, hpe⟩, _⟩ := hxy
        have hpP : P p.1 ↔ P p.2 := by
          rcases List.mem_append.1 hp with hp | hp
          · obtain ⟨k, hk⟩ := List.mem_iff_get.1 hp
            have := hP (Sum.inl k)
            simpa only [hs0, hs1, Sum.elim_inl, hk] using this
          · obtain ⟨k, hk⟩ := List.mem_iff_get.1 hp
            have := hP (Sum.inr k)
            simpa only [hs0, hs1, Sum.elim_inr, hk] using this
        rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h2]; exact hpP.1 (h1 ▸ hx)
        · rw [← h1]; exact hpP.2 (h2 ▸ hx)
      have hr := (SimpleGraph.reachable_iff_reflTransGen u w).1 (hconn.preconnected u w)
      induction hr with
      | refl => exact hu
      | tail _ h ih => exact step _ _ h ih
    have hne : Nonempty (Fin F.v) := hconn.nonempty
    have hcardI : Fintype.card (Fin F.adjL.length ⊕ Fin F.cstL.length) = F.m + F.l := by
      simp [Pattern.m, Pattern.l]
    have hvle : F.v ≤ F.m + F.l + 1 := by
      have h1 := SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one hconn
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      refine h1.trans (Nat.add_le_add_right ?_ 1)
      have h2 : (SimpleGraph.fromEdgeSet
          {e | ∃ p ∈ F.adjL ++ F.cstL, s(p.1, p.2) = e}).edgeSet
          ⊆ (((F.adjL ++ F.cstL).map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin F.v))) := by
        intro e he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at he
        obtain ⟨p, hp, hpe⟩ := he.1
        exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, hpe⟩))
      refine (Nat.card_mono (finite_toSet _) h2).trans ?_
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simp [Pattern.m, Pattern.l])
    have hT0 : 0 ≤ F.T N j G := by
      unfold Pattern.T
      rw [if_neg hloop]
      refine div_nonneg (sum_nonneg fun f _ => List.prod_nonneg fun x hx => ?_) (by positivity)
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
      positivity
    have hT : F.T N j G ≤ N / j := by
      set adj : Fin F.adjL.length ⊕ Fin F.cstL.length → Prop := fun i => i.isLeft = true with hadj
      have hpl := placements_le G hG (by omega) (by omega) adj s0 s1 hC
        (by rw [hcardI, Fintype.card_fin]; omega)
      have ha : (univ.filter adj).card = F.m := by
        have e : univ.filter adj = univ.map (Function.Embedding.inl :
            Fin F.adjL.length ↪ Fin F.adjL.length ⊕ Fin F.cstL.length) := by
          ext x; cases x <;> simp [hadj]
        rw [e, card_map, card_univ, Fintype.card_fin]; rfl
      have hb : (univ.filter fun i => ¬adj i).card = F.l := by
        have e : (univ.filter fun i => ¬adj i) = univ.map (Function.Embedding.inr :
            Fin F.cstL.length ↪ Fin F.adjL.length ⊕ Fin F.cstL.length) := by
          ext x; cases x <;> simp [hadj]
        rw [e, card_map, card_univ, Fintype.card_fin]; rfl
      rw [ha, hb, hcardI, Fintype.card_fin] at hpl
      set c := (univ.filter fun f : Fin F.v → Fin N => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card
        with hc
      have hsum : (∑ f : Fin F.v ↪ Fin N,
          (F.adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod) ≤ c := by
        have e : ∀ f : Fin F.v ↪ Fin N,
            (F.adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod
              ≤ if (∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))) then 1 else 0 := by
          intro f
          split_ifs with h
          · refine le_of_eq (List.prod_eq_one fun x hx => ?_)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            obtain ⟨k, hk⟩ := List.mem_iff_get.1 hp
            have := h (Sum.inl k) rfl
            simp only [hs0, hs1, Sum.elim_inl, hk] at this
            rw [if_pos this]
          · refine le_of_eq (List.prod_eq_zero ?_)
            simp only [not_forall] at h
            obtain ⟨x, hx, hn⟩ := h
            rcases x with k | k
            · refine List.mem_map.2 ⟨F.adjL.get k, List.get_mem _ _, ?_⟩
              simp only [hs0, hs1, Sum.elim_inl] at hn
              rw [if_neg hn]
            · simp [hadj] at hx
        refine (sum_le_sum fun f _ => e f).trans ?_
        rw [sum_boole, hc, Nat.cast_le]
        refine card_le_card_of_injOn (fun f => (f : Fin F.v → Fin N)) (fun f hf => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        rw [mem_coe, mem_filter] at hf ⊢
        exact ⟨mem_univ _, hf.2⟩
      have hpos : (0 : ℝ) < (j : ℝ) ^ F.m * (N : ℝ) ^ F.l := by positivity
      have h1 : F.T N j G ≤ (c : ℝ) / ((j : ℝ) ^ F.m * (N : ℝ) ^ F.l) / (N : ℝ) ^ F.z := by
        unfold Pattern.T
        rw [if_neg hloop, pow_add, ← mul_assoc, ← div_div]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum hpos.le) (by positivity)
      refine h1.trans ((div_le_div_of_nonneg_right hpl (by positivity)).trans ?_)
      unfold Pattern.z
      split_ifs with hz
      · have e : F.m + F.l + 1 - F.v = 0 := by
          have : 0 < F.v := Fin.pos_iff_nonempty.2 hne
          omega
        rw [e, pow_zero, div_one, pow_one, div_self hN0.ne']
        exact hNj
      · rw [pow_zero, div_one]
        refine div_le_div_of_nonneg_left hN0.le hj0 ?_
        refine le_self_pow₀ (by exact_mod_cast (show 1 ≤ j by omega)) ?_
        have : 0 < F.v := Fin.pos_iff_nonempty.2 hne
        omega
    have ht : |F.t N j| ≤ B := by
      unfold Pattern.t
      rw [if_neg hloop]
      have hum : F.u ≤ F.m := by
        unfold Pattern.u Pattern.H Pattern.m
        exact (List.toFinset_card_le _).trans (by simp)
      have huL : F.u ≤ L := by omega
      have hadm' : F.v ≤ F.u + F.l + F.z := hadm.resolve_left hloop
      have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
      have hN2 : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N ≤ 2 * (N - 1) by omega)
      have hjN1 : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hjN
      have h1j : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have i1 : (F.iota : ℝ) ≤ 2 ^ L := by
        have : F.iota ≤ 2 ^ F.u := by
          unfold Pattern.iota Pattern.u
          refine (card_filter_le _ _).trans ?_
          rw [card_powersetCard]
          exact Nat.choose_le_two_pow _ _
        exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) huL)
      have i2 : |1 - (F.iota : ℝ) * (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ))| ≤ 1 + 2 ^ L := by
        have a1 : 0 ≤ 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) :=
          sub_nonneg.2 (one_div_le_one_div_of_le hj0 hjN1)
        have a2 : 1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ) ≤ 1 := by
          have := (div_le_one hj0).2 h1j
          have : 0 ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
          linarith
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_mul, Nat.abs_cast, abs_of_nonneg a1]
        have := mul_le_mul i1 a2 a1 (by positivity)
        linarith
      have i3 : |(N.descFactorial F.v : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ F.u
          / ((j : ℝ) ^ F.m * (N : ℝ) ^ (F.l + F.z))| ≤ 2 ^ L := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        have d1 : (N.descFactorial F.v : ℝ) ≤ (N : ℝ) ^ (F.u + (F.l + F.z)) := by
          have : N.descFactorial F.v ≤ N ^ (F.u + (F.l + F.z)) :=
            (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        have d2 : (N : ℝ) ^ F.u * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ F.u ≤ 2 ^ L * (j : ℝ) ^ F.m := by
          rw [← mul_pow]
          have : (N : ℝ) * ((j : ℝ) / ((N - 1 : ℕ) : ℝ)) ≤ 2 * j := by
            rw [mul_div_assoc', div_le_iff₀ hN1]
            have := mul_le_mul_of_nonneg_right hN2 hj0.le
            linarith
          refine (pow_le_pow_left₀ (by positivity) this _).trans ?_
          rw [mul_pow]
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) huL) (pow_le_pow_right₀ h1j hum)
            (by positivity) (by positivity)
        refine (mul_le_mul_of_nonneg_right d1 (by positivity)).trans ?_
        rw [pow_add]
        have := mul_le_mul_of_nonneg_right d2 (show (0 : ℝ) ≤ (N : ℝ) ^ (F.l + F.z) by positivity)
        refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
      rw [abs_mul, hB]
      exact mul_le_mul i3 i2 (abs_nonneg _) (by positivity)
    have hB0 : 0 ≤ B := by positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hT0]
    have := mul_le_mul_of_nonneg_left hNj hB0
    linarith
  have : devL L N j G ≤ ∑ _i : FamIdx L, (1 + B) * ((N : ℝ) / j) := sum_le_sum fun i _ => key i
  refine this.trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

lemma rpow_32 {j : ℝ} (hj : 1 ≤ j) : (j ^ 2)⁻¹ ≤ j ^ (-(3 / 2 : ℝ)) ∧ j ^ (-(3 / 2 : ℝ)) ≤ j⁻¹ := by
  have j0 : (0 : ℝ) ≤ j := by linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_neg j0]
    exact Real.rpow_le_rpow_of_exponent_le hj (by norm_num)
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hj (by norm_num)

set_option maxHeartbeats 2000000 in
/-- **(C), § 8**, for `L ≥ 4`. -/
theorem cStep {L Δ : ℕ} (hL : 4 ≤ L) : CStep L Δ := by
  obtain ⟨R, hR, K0, hK0, hmom⟩ := moment_bounds Δ
  obtain ⟨E0, hE0, S0⟩ := S0_est Δ L hL K0 hK0
  obtain ⟨E1, hE1, S1⟩ := S1_est Δ L hL K0 hK0
  obtain ⟨E2, hE2, S2⟩ := S2_est Δ L hL K0 hK0
  obtain ⟨E2', hE2', S2'⟩ := S2_det Δ L hL K0 hK0
  obtain ⟨E3, hE3, S34⟩ := S34_est Δ L K0 hK0
  obtain ⟨Cm, hCm, mest⟩ := moment_est Δ
  obtain ⟨Cd, hCd, hdev⟩ := dev_le L
  set W : ℝ := Wm K0 Δ L with hWm
  have hW1 : 1 ≤ W := one_le_Wm hK0
  set CM : ℝ := 1 + (L : ℝ) * (2 * L + 1) * W with hCM
  have hCM1 : 1 ≤ CM := by
    have : 0 ≤ (L : ℝ) * (2 * L + 1) * W := by
      have : 0 ≤ W := by linarith
      positivity
    linarith
  set Cr : ℝ := CM * (1 / R ^ 3 + 1 / R ^ 4 + 2 / R ^ 5) with hCr
  have hCr0 : 0 < Cr := by
    refine mul_pos (by linarith) ?_
    positivity
  refine ⟨min (min 1 (R / 2)) (1 / (4 * Cr)), lt_min (lt_min one_pos (by linarith)) (by positivity),
    fun c0 hc0 hcmax => ?_⟩
  have hc1 : c0 ≤ 1 := hcmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcR : c0 ≤ R / 2 := hcmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcCr : c0 * Cr ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (hcmax.trans (min_le_right _ _)) hCr0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  set Cb : ℝ := 2 + E0 + E1 + E2 + E3 + 10 * Cm + Cm + 2 * CM / R ^ 5 with hCb
  have hCb0 : 0 ≤ 2 * CM / R ^ 5 := by
    have : 0 ≤ CM := by linarith
    positivity
  have hCb1 : 1 ≤ Cb := by linarith
  obtain ⟨Kp, δ, N1, hKp, hδ, hN1, lp⟩ := Lap.lap_precise Cb c0 hCb1 hc0 hc1
  obtain ⟨N2, hN2, lr⟩ := Lap.lap_rough c0 hc0
  obtain ⟨δ0, hδ0, hδ01, hδ0δ⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ δ0 ≤ δ :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, min_le_left _ _⟩
  set Kr : ℝ := (2 + E1 ^ 2 * (1 + Cd) + E1 * E1 + E0 + 2 + 4) * (2 / δ0) + E1 ^ 2 * (1 + Cd) + E0 with hKr
  have hKr0 : 0 ≤ Kr := by
    have : 0 ≤ 2 / δ0 := by positivity
    positivity
  set K : ℝ := Kp + Kr with hK
  have hK0' : 0 ≤ K := by linarith
  refine ⟨K, fun ε hε => ?_⟩
  set B : ℝ := 4 * (Δ : ℝ) + 4 + 4 * E2' + 4 * E2 + 2 / δ0 + 2 * K * Cd / ε with hB
  obtain ⟨Nb, hbN⟩ := bN_large B
  refine ⟨max Nb (⌈max (max N1 N2) (max (2 * K / ε) (4 * E2))⌉₊), fun N hN j a hr G hG => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hr
  have hNb : Nb ≤ N := (le_max_left _ _).trans hN
  have hNr : max (max N1 N2) (max (2 * K / ε) (4 * E2)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  simp only [max_le_iff] at hNr
  obtain ⟨⟨hNN1, hNN2⟩, hNε, -⟩ := hNr
  have hBj := hbN N hNb j hbj
  have hKCd : 0 ≤ 2 * K * Cd / ε := by positivity
  have h2δ : 0 ≤ 2 / δ0 := by positivity
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hj4Δ : 4 * Δ ≤ j := by
    have : ((4 * Δ : ℕ) : ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  have hG' : IsRegular G j := (mem_filter.1 hG).2
  have h : Ctx Δ N j a G K0 R := ⟨hG', ha1, haΔ, hj4Δ, hjN, hK0, hR, fun x hx => hmom j a ha1 haΔ hj4Δ x hx⟩
  have j0 := h.jpos
  have N0 := h.Npos
  have jN := h.jleN
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := h.j4; omega)
  have hA : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  set D : ℝ := devL L N j G with hD
  have D0 : 0 ≤ D := devL_nonneg _ _ _ _
  have hDd : D ≤ Cd * (N / j) := hdev N j G hG' h.j4 hjN
  set τ : ℝ := D + (j : ℝ) ^ (-(3 / 2 : ℝ)) with hτ
  obtain ⟨r1, r2⟩ := rpow_32 j1
  have r0 : 0 ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg j0.le _
  have τ0 : 0 ≤ τ := by linarith
  have hinv : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ j1
  have hinv0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
  -- the function
  set S : ℂ → ℂ := Sr L G j a 0 with hS
  have hder : ∀ r ≤ 3, ∀ x : ℂ, ‖x‖ ≤ R → HasDerivAt (Sr L G j a r) (Sr L G j a (r + 1) x) x :=
    fun r hr x hx => hasDerivAt_Sr h hx hr
  have hdiff : DiffContOnCl ℂ S (Metric.ball 0 R) := by
    refine DifferentiableOn.diffContOnCl fun x hx => ?_
    rw [closure_ball _ hR.ne', Metric.mem_closedBall, dist_zero_right] at hx
    exact (hder 0 (by norm_num) x hx).differentiableAt.differentiableWithinAt
  have hbound : ∀ x : ℂ, ‖x‖ ≤ R → ‖S x‖ ≤ CM * N := by
    intro x hx
    obtain ⟨h1, -, -⟩ := h.mom x hx
    rw [hS]
    unfold Sr
    have a1 : ‖(N : ℂ) * Lg j a 0 x‖ ≤ N := by
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
      have := Complex.norm_log_one_add_half_le_self (z := psi j a x - 1) h1
      rw [show 1 + (psi j a x - 1) = psi j a x by ring] at this
      exact this.trans (by linarith)
    have a2 : ∀ k ∈ range L, ‖((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) 0 v x‖ ≤ (2 * L + 1) * (W * N) := by
      intro k hk
      rw [mem_range] at hk
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
        (by exact_mod_cast (k + 1).factorial_pos))).trans ?_
      have a3 : ∀ v ∈ range (2 * (k + 1) + 1), ‖Ev G j a (k + 1) 0 v x‖ ≤ W * N := by
        intro v hv
        rw [mem_range] at hv
        have := Ev_det h (L := L) (n := k + 1) (r := 0) (v := v) (Nat.succ_pos k) (by omega)
          (by norm_num) (by omega) hx 0 (fun _ _ _ _ _ => Nat.zero_le _)
        simpa using this
      refine (norm_sum_le _ _).trans ((sum_le_sum a3).trans ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      exact_mod_cast (show 2 * (k + 1) + 1 ≤ 2 * L + 1 by omega)
    refine (norm_add_le _ _).trans ((add_le_add a1 ((norm_sum_le _ _).trans (sum_le_sum a2))).trans
      (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul, hCM]
    ring
  have hit : ∀ r ≤ 4, iteratedDeriv r S =ᶠ[𝓝 0] Sr L G j a r := by
    intro r
    induction r with
    | zero => intro _; rw [iteratedDeriv_zero]
    | succ r ih =>
      intro hr
      rw [iteratedDeriv_succ]
      refine (ih (by omega)).deriv.trans ?_
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hR) fun x hx => ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact (hder r (by omega) x hx.le).deriv
  have hit0 : ∀ r ≤ 4, iteratedDeriv r S 0 = Sr L G j a r 0 := fun r hr => (hit r hr).eq_of_nhds
  obtain ⟨hcau, htay⟩ := taylor5 hR hdiff (M := CM * N) (fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hbound z hz.le)
  set d : ℕ → ℝ := fun k => (Sr L G j a k 0).re with hd
  have hcoef : ∀ k ≤ 4, |d k / (k ! : ℝ)| ≤ CM * N / R ^ k := by
    intro k hk
    have := (abs_re_le_norm _).trans (hcau k)
    rwa [hit0 k hk, Complex.div_natCast_re] at this
  -- real Taylor expansion
  have htayr : ∀ x : ℝ, |x| ≤ c0 → |(S x).re - (d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3
      + d 4 / 24 * x ^ 4)| ≤ 2 * CM / R ^ 5 * N * |x| ^ 5 := by
    intro x hx
    have hxR : ‖(x : ℂ)‖ ≤ R / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans hcR
    have h1 := (abs_re_le_norm _).trans (htay x hxR)
    have e : (∑ k ∈ range 5, iteratedDeriv k S 0 / (k ! : ℂ) * (x : ℂ) ^ k).re
        = d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4 := by
      have e1 : ∀ k ≤ 4, (iteratedDeriv k S 0 / (k ! : ℂ) * (x : ℂ) ^ k).re = d k / (k ! : ℝ) * x ^ k := by
        intro k hk
        rw [hit0 k hk, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.div_natCast_re]
      rw [Complex.re_sum]
      simp only [sum_range_succ, sum_range_zero, zero_add]
      rw [e1 0 (by norm_num), e1 1 (by norm_num), e1 2 (by norm_num), e1 3 (by norm_num),
        e1 4 le_rfl]
      norm_num [Nat.factorial]
    rw [sub_re, e] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, div_pow]
    ring
  set φ0 : ℝ → ℝ := fun x => -(N * x ^ 2 / 2) + (S x).re with hφ
  have hI0 : I0 L G j a c0 = Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ0 x) := by
    unfold I0
    refine congrArg _ (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_)
    have hx' : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_le.2 hx
      linarith
    simp only [hφ, hS]
    rw [Strunc_eq_Sr h hx']
  have hcont : ContinuousOn φ0 (Set.Icc (-c0) c0) := by
    refine (by fun_prop : Continuous fun x : ℝ => -((N : ℝ) * x ^ 2 / 2)).continuousOn.add ?_
    refine continuous_re.comp_continuousOn (hdiff.continuousOn.comp continuous_ofReal.continuousOn
      fun x hx => ?_)
    rw [closure_ball _ hR.ne', Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs]
    have := abs_le.2 hx
    linarith
  -- the estimates on the derivatives
  have nre : ∀ (z : ℂ) (t b : ℝ), ‖z - (t : ℂ)‖ ≤ b → |z.re - t| ≤ b := by
    intro z t b hz
    refine le_trans ?_ hz
    rw [← Complex.ofReal_re t, ← sub_re, Complex.ofReal_re]
    exact abs_re_le_norm _
  have b0 : |d 0 - (1 / 4 + (-1 / 4 + 2 / (3 * a)) / N)| ≤ E0 * (D + 1 / (j : ℝ) ^ 2) :=
    nre _ _ _ (S0 N j a G R h)
  have b1 : |d 1| ≤ E1 * (D + 1 / (j : ℝ)) := (abs_re_le_norm _).trans (S1 N j a G R h)
  have b2 : |d 2 + (N + 2 / a)| ≤ E2 * (N * (D + 1 / (j : ℝ) ^ 2)) := by
    have := nre (Sr L G j a 2 0) (-(N + 2 / a)) (E2 * (N * (D + 1 / (j : ℝ) ^ 2)))
      (by rw [Complex.ofReal_neg, sub_neg_eq_add]; exact S2 N j a G R h)
    rwa [sub_neg_eq_add] at this
  have b2' : |d 2 + N| ≤ N / 4 := by
    have := nre (Sr L G j a 2 0) (-N) (E2' * (N / j))
      (by rw [Complex.ofReal_neg, Complex.ofReal_natCast, sub_neg_eq_add]; exact S2' N j a G R h)
    rw [sub_neg_eq_add] at this
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ j0]
    have h1 : 4 * E2' ≤ j := by linarith
    have := mul_le_mul_of_nonneg_right h1 N0.le
    linarith
  have hinvj : (1 : ℝ) / j = (j : ℝ)⁻¹ := one_div _
  have b34 : ∀ r, r = 3 ∨ r = 4 → ∀ t : ℝ, Lg j a r 0 = (t : ℂ) →
      |d r - N * t| ≤ E3 * (N * (D + 1 / (j : ℝ))) := by
    intro r hr t ht
    refine nre _ _ _ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← ht]
    exact S34 N j a G R h r hr
  have b3 := b34 3 (Or.inl rfl) _ (Lg3 h)
  have b4 := b34 4 (Or.inr rfl) _ (Lg4 h)
  -- rest of order three
  have hrest : ∀ x : ℝ, |x| ≤ c0 → |φ0 x - (d 0 + d 1 * x + (d 2 - N) / 2 * x ^ 2)|
      ≤ N * x ^ 2 / 4 := by
    intro x hx
    have x1 : |x| ≤ 1 := hx.trans hc1
    have c3 := hcoef 3 (by norm_num)
    have c4 := hcoef 4 le_rfl
    norm_num [Nat.factorial] at c3 c4
    have t5 := htayr x hx
    have e : φ0 x - (d 0 + d 1 * x + (d 2 - N) / 2 * x ^ 2)
        = ((S x).re - (d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4))
          + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4 := by
      simp only [hφ]; ring
    rw [e]
    have a3 : |d 3 / 6 * x ^ 3| ≤ CM * N / R ^ 3 * |x| ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right c3 (by positivity)
    have a4 : |d 4 / 24 * x ^ 4| ≤ CM * N / R ^ 4 * |x| ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul c4 (pow_le_pow_of_le_one (abs_nonneg _) x1 (by norm_num)) (by positivity)
        (le_trans (by positivity) c4)
    have a5 : 2 * CM / R ^ 5 * N * |x| ^ 5 ≤ 2 * CM / R ^ 5 * N * |x| ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) x1 (by norm_num))
        (mul_nonneg hCb0 N0.le)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (t5.trans a5) a3)) a4).trans ?_)
    have e2 : 2 * CM / R ^ 5 * N * |x| ^ 3 + CM * N / R ^ 3 * |x| ^ 3 + CM * N / R ^ 4 * |x| ^ 3
        = (|x| * Cr) * (N * x ^ 2) := by
      rw [← sq_abs x, hCr]; ring
    rw [e2]
    have : |x| * Cr ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hx hCr0.le).trans hcCr
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
  have hup : ∀ x : ℝ, |x| ≤ c0 → φ0 x ≤ d 0 + d 1 * x - N * x ^ 2 / 2 := by
    intro x hx
    have h1 := (abs_le.1 (hrest x hx)).2
    have h2 := (abs_le.1 b2').2
    have := mul_le_mul_of_nonneg_right (show d 2 ≤ -(3 * N / 4) by linarith only [h2]) (sq_nonneg x)
    have : 0 ≤ (N : ℝ) * x ^ 2 := by positivity
    linarith
  have hlo : ∀ x : ℝ, |x| ≤ c0 → d 0 + d 1 * x - 3 / 2 * N * x ^ 2 ≤ φ0 x := by
    intro x hx
    have h1 := (abs_le.1 (hrest x hx)).1
    have h2 := (abs_le.1 b2').1
    have := mul_le_mul_of_nonneg_right (show -(5 * N / 4) ≤ d 2 by linarith only [h2]) (sq_nonneg x)
    have : 0 ≤ (N : ℝ) * x ^ 2 := by positivity
    linarith
  -- logarithms
  have hcc : ∀ I : ℝ, 0 < I → Real.log (2 * I / cc) = Real.log I + Real.log 2 / 2 - 1 / 4 := by
    intro I hI
    unfold cc
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hI.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt (by norm_num), Real.log_exp]
    ring
  have third : |K * τ| ≤ ε * N := by
    rw [abs_of_nonneg (mul_nonneg hK0' τ0)]
    have h1 : τ ≤ Cd * (N / j) + 1 := add_le_add hDd (r2.trans hinv)
    refine (mul_le_mul_of_nonneg_left h1 hK0').trans ?_
    have h2 : K * (Cd * (N / j)) ≤ ε * N / 2 := by
      rw [show K * (Cd * ((N : ℝ) / j)) = (K * Cd) * N / j by ring, div_le_iff₀ j0]
      have h3 : 2 * K * Cd / ε ≤ j := by linarith
      rw [div_le_iff₀ hε] at h3
      have := mul_le_mul_of_nonneg_right h3 N0.le
      linarith
    have h4 : K ≤ ε * N / 2 := by
      rw [div_le_iff₀ hε] at hNε
      linarith
    linarith
  suffices hmain : 0 < I0 L G j a c0 ∧
      |Real.log (2 * I0 L G j a c0 / cc) - uu a / N| ≤ K * τ from ⟨hmain.1, hmain.2, third⟩
  rw [hI0]
  have N8 : (1 : ℝ) ≤ N := by linarith
  have huu : |uu a| ≤ 1 := by
    unfold uu
    have : 1 / (12 * (a : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have : 0 ≤ 1 / (12 * (a : ℝ)) := by positivity
    rw [abs_le]; constructor <;> linarith
  by_cases hcase : D < δ0 / 2
  · -- small deviation
    set η : ℝ := D + 1 / (j : ℝ) with hη
    have η0 : 0 ≤ η := by rw [hη, hinvj]; linarith
    have hjδ : (j : ℝ)⁻¹ ≤ δ0 / 2 := by
      have h1 : 2 / δ0 ≤ j := by linarith
      have := inv_anti₀ (by positivity) h1
      rwa [inv_div] at this
    have ηδ : η ≤ δ := by rw [hη, hinvj]; linarith
    have τδ : τ ≤ δ := by rw [hτ]; linarith
    have a1a : (1 : ℝ) / a ≤ 1 := (div_le_one (by linarith)).2 hA
    have hsq : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 hA
    have hsq2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
    obtain ⟨m2e, m3e, m4e⟩ := mest j a ha1 haΔ hj4Δ
    set α : ℝ := 1 / (3 * Real.sqrt a) with hα
    set β : ℝ := -1 / (4 * a) with hβ
    set g : ℝ := (N - d 2) / (2 * N) with hg
    have hα1 : |α| ≤ 1 := by
      rw [hα, abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    have hβ1 : |β| ≤ 1 := by
      rw [hβ, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 4 * a),
        div_le_one (by positivity)]
      linarith
    have hγ1 : |(1 : ℝ) / a| ≤ 1 := by rwa [abs_of_nonneg (by positivity)]
    have c1 : 1 / ((N : ℝ) * Real.sqrt N) ≤ τ := by
      refine le_trans ?_ (show (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ τ by linarith)
      have e : 1 / ((N : ℝ) * Real.sqrt N) = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg N0.le, one_div, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add N0, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [e]
      exact Real.rpow_le_rpow_of_nonpos j0 jN (by norm_num)
    have hNinv : 1 / (N : ℝ) ≤ (j : ℝ)⁻¹ := by rw [one_div]; exact inv_anti₀ j0 jN
    have c2 : η / N ≤ τ := by
      have e : η / N = D * (1 / N) + (j : ℝ)⁻¹ * (1 / N) := by rw [hη, hinvj]; ring
      rw [e, hτ]
      refine add_le_add (mul_le_of_le_one_right D0 ((div_le_one N0).2 N8)) ?_
      refine (mul_le_mul_of_nonneg_left hNinv hinv0).trans (le_trans (le_of_eq ?_) r1)
      rw [pow_two, mul_inv]
    have c3 : η ^ 2 / N ≤ Cb * τ := by
      have D1 : D ≤ 1 := by linarith
      have h1 : η ≤ 2 := by rw [hη, hinvj]; linarith
      have h2 : η ^ 2 / N ≤ 2 * (η / N) := by
        rw [mul_div_assoc', pow_two]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 η0) N0.le
      refine h2.trans ((mul_le_mul_of_nonneg_left c2 (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by linarith) τ0))
    have c4 : |g - 1 - 1 / a / N| ≤ Cb * τ := by
      have e : g - 1 - 1 / a / N = -(d 2 + (N + 2 / a)) / (2 * N) := by rw [hg]; field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_le_iff₀ (by positivity)]
      refine b2.trans ?_
      have h1 : D + 1 / (j : ℝ) ^ 2 ≤ τ := by rw [hτ, one_div]; linarith
      have h2 : E2 * (D + 1 / (j : ℝ) ^ 2) ≤ Cb * τ :=
        mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 N0.le
      have h4 : 0 ≤ Cb * τ * N := mul_nonneg (mul_nonneg (by linarith) τ0) N0.le
      linarith
    have c5 : |d 1| ≤ Cb * η := b1.trans (mul_le_mul_of_nonneg_right (by linarith) η0)
    have hNη : 0 ≤ (N : ℝ) * η := mul_nonneg N0.le η0
    have hjη : (j : ℝ)⁻¹ ≤ η := by rw [hη, hinvj]; linarith
    have c6 : |d 3 / 6 - N * α| ≤ Cb * N * η := by
      have h1 : |m3 j a - 6 * α| ≤ Cm * η := by
        have e : 6 * α = 2 / Real.sqrt a := by rw [hα]; field_simp; ring
        rw [e]
        refine m3e.trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hjη (by linarith)
      have e : d 3 / 6 - N * α = (d 3 - N * m3 j a) / 6 + N * (m3 j a - 6 * α) / 6 := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h2 := mul_le_mul_of_nonneg_left h1 N0.le
      have h3 : (E3 + Cm) * (N * η) ≤ Cb * (N * η) := mul_le_mul_of_nonneg_right (by linarith) hNη
      have h4 : 0 ≤ E3 * (N * η) := mul_nonneg hE3 hNη
      have h5 : 0 ≤ Cm * (N * η) := mul_nonneg (by linarith) hNη
      have b3' : |d 3 - N * m3 j a| ≤ E3 * (N * η) := b3
      linarith
    have c7 : |d 4 / 24 - N * β| ≤ Cb * N * η := by
      set M4 : ℝ := m4 j a - 3 * m2 j ^ 2 with hM4
      have h1 : |M4 - 24 * β| ≤ 10 * Cm * η := by
        have e : M4 - 24 * β = (m4 j a - (3 - 6 / a)) - 3 * ((m2 j + 1) * (m2 j - 1)) := by
          rw [hM4, hβ]; field_simp; ring
        have hm2 : |m2 j - 1| ≤ 3 := by
          have h1 : (4 : ℝ) ≤ j := by exact_mod_cast h.j4
          have e2 : m2 j - 1 = -((2 * j - 1) / (j - 1)) := by
            unfold m2
            have : (j : ℝ) - 1 ≠ 0 := by intro hc; linarith
            field_simp; ring
          rw [e2, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_le_iff₀ (by linarith)]
          linarith
        have h2 : Cm / j ≤ Cm * η := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hjη (by linarith)
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h3 := mul_le_mul (m2e.trans h2) hm2 (abs_nonneg _) (mul_nonneg (by linarith) η0)
        have h4 := m4e.trans h2
        linarith
      have e : d 4 / 24 - N * β = (d 4 - N * M4) / 24 + N * (M4 - 24 * β) / 24 := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have h2 := mul_le_mul_of_nonneg_left h1 N0.le
      have h3 : (E3 + 10 * Cm) * (N * η) ≤ Cb * (N * η) := mul_le_mul_of_nonneg_right (by linarith) hNη
      have h4 : 0 ≤ E3 * (N * η) := mul_nonneg hE3 hNη
      have h5 : 0 ≤ Cm * (N * η) := mul_nonneg (by linarith) hNη
      have b4' : |d 4 - N * M4| ≤ E3 * (N * η) := b4
      linarith
    have c8 : ∀ x : ℝ, |x| ≤ c0 → |φ0 x - (d 0 + d 1 * x - g * N * x ^ 2 + d 3 / 6 * x ^ 3
        + d 4 / 24 * x ^ 4)| ≤ Cb * N * |x| ^ 5 := by
      intro x hx
      have e : φ0 x - (d 0 + d 1 * x - g * N * x ^ 2 + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4)
          = (S x).re - (d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4) := by
        simp only [hφ, hg]; field_simp; ring
      rw [e]
      refine (htayr x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ N0.le)
        (by positivity))
      linarith
    obtain ⟨p1, p2⟩ := lp N hNN1 φ0 (d 0) (d 1) g (d 3 / 6) (d 4 / 24) α β (1 / a) η τ hcont η0 ηδ
      τ0 τδ c1 c2 c3 hγ1 c4 hα1 hβ1 c5 c6 c7 c8 hup
    refine ⟨p1, ?_⟩
    set I : ℝ := Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ0 x) with hI
    have hα2 : α ^ 2 = 1 / (9 * a) := by rw [hα, div_pow, mul_pow, hsq2]; ring
    have key : Real.log (2 * I / cc) - uu a / N
        = (Real.log I - (d 0 - Real.log 2 / 2 - 1 / a / (2 * N) + (3 * β / 4 + 15 * α ^ 2 / 16) / N))
          + (d 0 - (1 / 4 + (-1 / 4 + 2 / (3 * a)) / N)) := by
      rw [hcc I p1, hα2, hβ]
      unfold uu
      field_simp
      ring
    rw [key]
    have h1 : |d 0 - (1 / 4 + (-1 / 4 + 2 / (3 * a)) / N)| ≤ E0 * τ := by
      refine b0.trans (mul_le_mul_of_nonneg_left ?_ hE0)
      rw [hτ, one_div]; linarith
    refine (abs_add_le _ _).trans ((add_le_add p2 h1).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ τ0
    have : E0 ≤ Kr := by
      have : 0 ≤ (2 + E1 ^ 2 * (1 + Cd) + E1 * E1 + E0 + 2 + 4) * (2 / δ0) := by positivity
      have : 0 ≤ E1 ^ 2 * (1 + Cd) := by positivity
      linarith
    linarith
  · -- large deviation
    push Not at hcase
    obtain ⟨p1, p2⟩ := lr N hNN2 φ0 (d 0) (d 1) hcont hlo hup
    refine ⟨p1, ?_⟩
    set I : ℝ := Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ0 x) with hI
    have hs : d 1 ^ 2 / (2 * N) ≤ E1 ^ 2 * (1 + Cd) * D + E1 ^ 2 * (1 + Cd) := by
      have h1 : |d 1| ≤ E1 * (D + (j : ℝ)⁻¹) := by rw [← hinvj]; exact b1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      rw [div_le_iff₀ (by positivity)]
      refine h2.trans ?_
      have h3 : D + (j : ℝ)⁻¹ ≤ (1 + Cd) * (N / j) := by
        have h4 : (j : ℝ)⁻¹ ≤ N / j := by
          rw [div_eq_mul_inv]; exact le_mul_of_one_le_left hinv0 N8
        linarith
      have h5 : (D + (j : ℝ)⁻¹) ^ 2 ≤ (D + 1) * ((1 + Cd) * N) := by
        rw [pow_two]
        refine mul_le_mul (by linarith) (h3.trans ?_) (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_left (div_le_self N0.le j1) (by linarith)
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg E1)).trans ?_
      have : 0 ≤ E1 ^ 2 * (1 + Cd) * N * (D + 1) := by
        have : 0 ≤ D + 1 := by linarith
        positivity
      linarith
    have h0 : |d 0 - 1 / 4| ≤ E0 * D + E0 + 2 := by
      have h1 : |(-1 / 4 + 2 / (3 * (a : ℝ))) / N| ≤ 1 := by
        rw [abs_div, Nat.abs_cast, div_le_one N0]
        have h3 : 2 / (3 * (a : ℝ)) ≤ 2 / 3 := by
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have h4 : 0 ≤ 2 / (3 * (a : ℝ)) := by positivity
        refine le_trans (abs_le.2 ⟨?_, ?_⟩) N8 <;> linarith
      have h2 : E0 * (D + 1 / (j : ℝ) ^ 2) ≤ E0 * D + E0 := by
        have : 1 / (j : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ j1)
        have := mul_le_mul_of_nonneg_left this hE0
        linarith
      have e : d 0 - 1 / 4 = (d 0 - (1 / 4 + (-1 / 4 + 2 / (3 * a)) / N))
          + (-1 / 4 + 2 / (3 * a)) / N := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith [b0.trans h2])
    have hl2 : |Real.log 2 / 2| ≤ 1 := by
      have := Real.log_two_lt_d9
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      rw [abs_le]; constructor <;> linarith
    have huuN : |uu a / N| ≤ 1 := by
      rw [abs_div, Nat.abs_cast, div_le_one N0]
      exact huu.trans N8
    have key : Real.log (2 * I / cc) - uu a / N
        = (Real.log I - d 0) + (d 0 - 1 / 4) + Real.log 2 / 2 - uu a / N := by
      rw [hcc I p1]; ring
    rw [key]
    set c : ℝ := 2 + E1 ^ 2 * (1 + Cd) + E1 * E1 + E0 + 2 with hc
    set c' : ℝ := E1 ^ 2 * (1 + Cd) + E0 with hc'
    have hsum : |(Real.log I - d 0) + (d 0 - 1 / 4) + Real.log 2 / 2 - uu a / N|
        ≤ (c + 4) + c' * D := by
      have h1 := p2.trans (add_le_add_right hs 2)
      refine (abs_sub _ _).trans ?_
      refine (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h1 h0)) hl2)) huuN).trans ?_
      have : 0 ≤ E1 * E1 := mul_nonneg hE1 hE1
      rw [hc, hc']
      linarith
    refine hsum.trans ?_
    have hKD : Kr * D ≤ K * τ := mul_le_mul (by linarith) (by linarith) D0 hK0'
    refine le_trans ?_ hKD
    have hcc0 : 0 ≤ c := by positivity
    have h1 : 1 ≤ D * (2 / δ0) := by
      rw [mul_div_assoc', le_div_iff₀ hδ0]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c + 4 by linarith)
    have e : Kr * D = (c + 4) * (D * (2 / δ0)) + c' * D := by
      rw [hKr, hc, hc']; ring
    rw [e]
    linarith

end

end BoundedDegree.Local
