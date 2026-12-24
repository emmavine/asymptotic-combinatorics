module

public import DenseHost.Norm.Step10
public import DenseHost.ZeroFree.Main
public import DenseHost.Existence.Main

@[expose] public section

/-!
# Proposition 9.3 (ii) (`Prop93`), from `Section4b` and `Section5`

The exceptional mass lemma on the complete graph, then a first order expansion on the other graphs.
-/

namespace DenseHost.Reference

open Finset Filter Matrix OneFactorizations OneFactorizations.Sequential DenseHost.Exceptional
open scoped Classical Topology Nat

noncomputable section

set_option maxHeartbeats 1000000 in
theorem prop93 (h4b : Section4b) (h5 : Section5) : Prop93 := by
  intro κ hκ hκ3
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (κ * 10 ^ 6) (1 / 20) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by norm_num)
  have hδ' : δ < 1 / 10 := by rw [hδdef]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hkap : kap δ ≤ κ := by
    have : δ ≤ κ * 10 ^ 6 := hδdef ▸ min_le_left _ _
    unfold kap; rw [div_le_iff₀ (by positivity)]; linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨ρ0, hρ00, -, hρ03, l, hex⟩ := exceptional h5 (1 / 2) hhalf δ hδ hδ'
  obtain ⟨ln, hln, hnorm⟩ := norm_small (1 / 2) hhalf δ hδ hδ'
  have hlnr : (1 : ℝ) ≤ ln := by exact_mod_cast hln
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min ρ0 (δ / (4 * ln)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min hρ00 (by positivity)
  have hρρ : ρ ≤ ρ0 := hρdef ▸ min_le_left _ _
  have hρl : ρ ≤ δ / (4 * ln) := hρdef ▸ min_le_right _ _
  obtain ⟨La, hLa⟩ := section4a κ ρ hκ hκ3 hρ (hρρ.trans hρ03)
  refine ⟨max La (max l (2 * ln)), fun L hL => ?_⟩
  obtain ⟨C4, hC4⟩ := hLa L (by omega)
  obtain ⟨Cx, hCx, n2, hex⟩ := hex ρ hρ hρρ L (by omega) 1 one_pos
  obtain ⟨n1, hnorm⟩ := hnorm ρ hρ hρl L (by omega)
  obtain ⟨S, Ca, a, ha, h4bev⟩ := h4b L
  obtain ⟨ω, hω, h8⟩ := section8 L (1 / 2) hhalf δ hδ hδ'
  obtain ⟨C8, j8, n8, h8⟩ := h8 1
  obtain ⟨ω', hω'def⟩ : ∃ w : ℝ, w = min ω (1 / 2) := ⟨_, rfl⟩
  have hω' : 0 < ω' := by rw [hω'def]; exact lt_min hω (by norm_num)
  have hω'ω : ω' ≤ ω := hω'def ▸ min_le_left _ _
  have hω'1 : ω' ≤ 1 := by rw [hω'def]; exact (min_le_right _ _).trans (by norm_num)
  refine ⟨ω', hω', ?_⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈2 / ω⌉₊ := ⟨_, rfl⟩
  have hmω : 2 ≤ ω * m := by
    have := Nat.le_ceil (2 / ω)
    rw [← hmdef, div_le_iff₀ hω] at this
    linarith
  -- the motifs
  have hF : ∀ F : Motif L, F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := fun F =>
    ⟨F.2.1, Motifs.v_le_edges F.2.1 F.2.2.1⟩
  have hio : ∀ F : Motif L, 0 ≤ iota F.1.2 := fun F => sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∑ F : Motif L, iota F.1.2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hIdef]; exact sum_nonneg fun F _ => hio F
  have hIF : ∀ F : Motif L, iota F.1.2 ≤ I := fun F => by
    rw [hIdef]; exact single_le_sum (f := fun F : Motif L => iota F.1.2) (fun F _ => hio F) (mem_univ F)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * (1 + I) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  choose K3 hK30 hK3 using fun s : Option (Motif L) →₀ ℕ => mono_lip s hB0
  have haa : ∀ n s, |a n s| ≤ |Ca| := fun n s => (ha n s).trans (le_abs_self _)
  obtain ⟨C3, hC3def⟩ : ∃ C3 : ℝ, C3 = ∑ s ∈ S, |Ca| * K3 s := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3def]; exact sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (hK30 s)
  -- constants
  obtain ⟨E0, hE0def⟩ : ∃ E : ℝ, E = Real.exp (|C4| + C3) := ⟨_, rfl⟩
  have hE00 : 0 < E0 := hE0def ▸ Real.exp_pos _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = E0 * (|C4| + C3 * |C8|) + |C8| * m ! + Cx * 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    exact add_nonneg (add_nonneg (mul_nonneg hE00.le (add_nonneg (abs_nonneg _) (mul_nonneg hC30 (abs_nonneg _))))
      (by positivity)) (mul_nonneg hCx two_pos.le)
  refine ⟨16 * A + C3 * |C8|, ?_⟩
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  obtain ⟨C7, n7, h7⟩ := Existence.section7aWeak (1 / 2) hhalf δ hδ hδ'
  have hsmallT : Tendsto (fun n : ℕ => A * (((2 * n : ℕ) : ℝ) ^ (-κ) + ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ)))) atTop
      (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (-κ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hκ).comp hNt
    have t2 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop one_pos).comp hNt
    have := (t1.add t2).const_mul A
    rwa [add_zero, mul_zero] at this
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n1 ≤ n ∧ n2 ≤ n ∧ n8 ≤ n ∧ n7 ≤ n) ∧ 2 ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ) ∧
      (j8 : ℝ) + 1 ≤ ((2 * n : ℕ) : ℝ) ^ κ ∧
      A * (((2 * n : ℕ) : ℝ) ^ (-κ) + ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ))) ≤ 1 / 16 :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop n1).and ((eventually_ge_atTop n2).and
      ((eventually_ge_atTop n8).and (eventually_ge_atTop n7))))).and
      ((((tendsto_rpow_atTop (show 0 < 1 - δ by linarith)).comp hNt).eventually_ge_atTop 2).and
        ((((tendsto_rpow_atTop hκ).comp hNt).eventually_ge_atTop _).and
          (hsmallT.eventually_le_const (by norm_num))))
  filter_upwards [hev, hC4, h4bev] with n hn hC4n h4bn j hjκ hjd
  obtain ⟨⟨hnpos, hn1, hn2, hn8, hn7⟩, h2N, hj8κ, hsmall⟩ := hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN' : ((2 * n : ℕ) : ℝ) = (N : ℝ) := by rw [hNdef]
  have hdg : dg n = N - 1 := by rw [hNdef]; try rfl
  have htop : IsHost (1 / 2) δ (⊤ : SimpleGraph (Fin (2 * n))) (dg n) :=
    host_complete (by omega) h2N
  have hjr : (1 : ℝ) ≤ j := by
    have : (0 : ℝ) ≤ j8 := Nat.cast_nonneg _
    linarith
  have hj1 : 1 ≤ j := by exact_mod_cast hjr
  have hjr0 : (0 : ℝ) < j := by linarith
  have hj8 : j8 ≤ j := by
    have : (j8 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hbj : blk δ n ≤ j := by
    unfold blk
    rw [Nat.ceil_le]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by rw [← hNdef]; exact hN1r) hkap) hjκ
  have hft : factors (⊤ : SimpleGraph (Fin (2 * n))) j = regs (2 * n) j := by simp [factors]
  have hs : 0 < (regs (2 * n) j).card := by
    rw [← hft]
    have h := h7 n hn7 (dg n) ⊤ htop j hjd
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, zero_mul] at h
    exact absurd h (not_le.2 (Real.exp_pos _))
  have hsr : (0 : ℝ) < (regs (2 * n) j).card := by exact_mod_cast hs
  -- the value of the polynomial on the model
  obtain ⟨P, hP⟩ : ∃ P : ℝ → (Motif L → ℝ) → ℝ, P = fun x T =>
      (N : ℝ) * ∑ s ∈ S, a n s * mono s x (fun F => T F / N) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Motif L → ℝ, w = fun F => tref F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) (dg n) j :=
    ⟨_, rfl⟩
  have hx0 : (0 : ℝ) ≤ 1 / j := by positivity
  have hx1 : (1 : ℝ) / j ≤ 1 := (div_le_one hjr0).2 hjr
  have hwB : ∀ F : Motif L, |w F / N| ≤ B := by
    intro F
    have hg : 1 / 2 * ((2 * n : ℕ) : ℝ) ≤ (dg n : ℝ) := by
      rw [hN', hdg, Nat.cast_sub (by omega), Nat.cast_one]
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have h1 := embs_div_le (hF F).1 (hF F).2 (⊤ : SimpleGraph (Fin (2 * n))) htop.regular hhalf (by omega) hg
    have h0 : 0 ≤ inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (dg n : ℝ) ^ F.1.2.edgeFinset.card := by
      unfold inj; positivity
    have hgj : (j : ℝ) ≤ dg n := by exact_mod_cast hjd
    have h2 : (0 : ℝ) ≤ 1 / j - 1 / dg n := sub_nonneg.2 (one_div_le_one_div_of_le hjr0 hgj)
    have h3 : (1 : ℝ) / j - 1 / dg n ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / dg n := by positivity
      linarith
    have h4 : iota F.1.2 * (1 / (j : ℝ) - 1 / dg n) ≤ I := (mul_le_of_le_one_right (hio F) h3).trans (hIF F)
    have h5' : 0 ≤ iota F.1.2 * (1 / (j : ℝ) - 1 / dg n) := mul_nonneg (hio F) h2
    have h6 : |w F| ≤ B := by
      rw [hw]
      dsimp only
      unfold tref
      rw [abs_mul, abs_of_nonneg h0, hBdef]
      refine mul_le_mul (h1.trans (by norm_num)) ?_ (abs_nonneg _) two_pos.le
      rw [abs_le]; constructor <;> linarith
    rw [abs_div, abs_of_pos hNr]
    exact (div_le_self (abs_nonneg _) hN1r).trans h6
  have hΛ : ∀ H ∈ regs (2 * n) j, |Ptaylor L n j H - P (1 / (j : ℝ)) w| ≤
      C3 * Dev L ⊤ (dg n) j H := by
    intro H hH
    have hHr : IsRegular H j := isRegular_iff.2 hH
    have hT : ∀ F : Motif L, |Tm F.1.2 j H / N| ≤ B := fun F => by
      rw [hNdef]
      exact (Tm_div_mem (hF F).1 (hF F).2 H hHr (by omega) (by omega)).trans hB1
    have e : Ptaylor L n j H = P (1 / (j : ℝ)) (fun F => Tm F.1.2 j H) := by
      rw [h4bn j hj1 hjd H hH, hP, hNdef]
      rfl
    have hsum : (N : ℝ) * ∑ F : Motif L, |Tm F.1.2 j H / N - w F / N| = Dev L ⊤ (dg n) j H := by
      unfold Dev
      rw [mul_sum, hw]
      refine sum_congr rfl fun F _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hNr, mul_div_cancel₀ _ hNr.ne']
    rw [e, hP, ← hsum]
    dsimp only
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hNr]
    have h3 : |∑ s ∈ S, (a n s * mono s (1 / (j : ℝ)) (fun F => Tm F.1.2 j H / N) -
          a n s * mono s (1 / (j : ℝ)) (fun F => w F / N))| ≤
        C3 * ∑ F : Motif L, |Tm F.1.2 j H / N - w F / N| := by
      rw [hC3def, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul (haa n s) (hK3 s _ _ _ hx0 hx1 hT hwB) (abs_nonneg _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 hNr.le).trans_eq ?_
    ring
  -- Section 8
  have h8' := h8 n hn8 (dg n) ⊤ htop j hj8 hjd
  unfold Enu at h8'
  rw [div_le_iff₀ (by rw [hft]; exact hsr)] at h8'
  have h8'' := h8'.trans (mul_le_mul_of_nonneg_right (le_abs_self C8) (Nat.cast_nonneg _))
  have hD0 : ∀ H : SimpleGraph (Fin (2 * n)), 0 ≤ Dev L ⊤ (dg n) j H := fun H => sum_nonneg fun _ _ => abs_nonneg _
  have hDsum : ∑ H ∈ regs (2 * n) j, Dev L ⊤ (dg n) j H ≤
      |C8| * (j : ℝ) ^ (-(1 + ω)) * (regs (2 * n) j).card := by
    have h1 : ∀ H ∈ regs (2 * n) j, Dev L ⊤ (dg n) j H ≤
        (j : ℝ) ^ (-(1 + ω)) * Real.exp (1 * (j : ℝ) ^ (1 + ω) * Dev L ⊤ (dg n) j H) := by
      intro H _
      rw [Real.rpow_neg hjr0.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hjr0 _), one_mul, mul_comm]
      linarith [Real.add_one_le_exp ((j : ℝ) ^ (1 + ω) * Dev L ⊤ (dg n) j H)]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    rw [hft] at h8''
    refine (mul_le_mul_of_nonneg_left h8'' (Real.rpow_nonneg hjr0.le _)).trans_eq (by ring)
  have hEΛ : |Emu (2 * n) j (Ptaylor L n j) - P (1 / (j : ℝ)) w| ≤ C3 * |C8| * (j : ℝ) ^ (-(1 + ω)) := by
    have e : Emu (2 * n) j (Ptaylor L n j) - P (1 / (j : ℝ)) w =
        (∑ H ∈ regs (2 * n) j, (Ptaylor L n j H - P (1 / (j : ℝ)) w)) / (regs (2 * n) j).card := by
      unfold Emu
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hsr.ne']
    rw [e, abs_div, abs_of_pos hsr, div_le_iff₀ hsr]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hΛ).trans ?_)
    rw [← mul_sum, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hDsum.trans_eq (by ring)) hC30
  -- the average of `Z`
  have hP0 : (0 : ℝ) < ((matchings (2 * n)).card : ℝ) * pdens n j ^ n := by
    refine mul_pos (by exact_mod_cast Entropy.card_matchings_pos hnpos) (pow_pos ?_ _)
    unfold pdens
    exact div_pos hjr0 (by exact_mod_cast (show 0 < dg n by omega))
  obtain ⟨P0, hP0def⟩ : ∃ P0 : ℝ, P0 = ((matchings (2 * n)).card : ℝ) * pdens n j ^ n := ⟨_, rfl⟩
  rw [← hP0def] at hP0 ⊢
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = P0 * Real.exp (P (1 / (j : ℝ)) w) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ mul_pos hP0 (Real.exp_pos _)
  set exc : SimpleGraph (Fin (2 * n)) → Prop := fun H =>
    1 < Dev L ⊤ (dg n) j H ∨ 3 * (j : ℝ) ^ (-ρ) < opNorm (centred H j) with hexc
  have hgood : ∑ H ∈ (regs (2 * n) j).filter (fun H => ¬exc H), |(Z H : ℝ) / r - 1| ≤
      (E0 * (|C4| * ((N : ℝ) ^ 4)⁻¹ + C3 * |C8| * (j : ℝ) ^ (-(1 + ω)))) * (regs (2 * n) j).card := by
    have hN4 : (0 : ℝ) ≤ ((N : ℝ) ^ 4)⁻¹ := by positivity
    have hN41 : ((N : ℝ) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1r)
    have h1 : ∀ H ∈ (regs (2 * n) j).filter (fun H => ¬exc H), |(Z H : ℝ) / r - 1| ≤
        E0 * (|C4| * ((N : ℝ) ^ 4)⁻¹ + C3 * Dev L ⊤ (dg n) j H) := by
      intro H hH
      obtain ⟨hHS, hne⟩ := mem_filter.1 hH
      rw [hexc] at hne
      have hD : Dev L ⊤ (dg n) j H ≤ 1 := not_lt.1 fun h => hne (Or.inl h)
      have hnm : opNorm (centred H j) ≤ 3 * (j : ℝ) ^ (-ρ) := not_lt.1 fun h => hne (Or.inr h)
      have hκ2 : ((2 * n : ℕ) : ℝ) ^ κ / 2 ≤ j :=
        (half_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hjκ
      obtain ⟨hZ, hlog⟩ := hC4n j hκ2 hjd H hHS hnm
      rw [← hP0def, hN'] at hlog
      have hZr : (0 : ℝ) < (Z H : ℝ) / r := div_pos (by exact_mod_cast hZ) hr0
      have hX : |Real.log ((Z H : ℝ) / r)| ≤ |C4| * ((N : ℝ) ^ 4)⁻¹ + C3 * Dev L ⊤ (dg n) j H := by
        have e : Real.log ((Z H : ℝ) / r) =
            (Real.log (Z H) - (Real.log P0 + Ptaylor L n j H)) + (Ptaylor L n j H - P (1 / (j : ℝ)) w) := by
          rw [Real.log_div (by exact_mod_cast hZ.ne') hr0.ne', hr, Real.log_mul hP0.ne' (Real.exp_pos _).ne',
            Real.log_exp]
          ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add
          (hlog.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN4)) (hΛ H hHS))
      have hX1 : |Real.log ((Z H : ℝ) / r)| ≤ |C4| + C3 :=
        hX.trans (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hN41) (mul_le_of_le_one_right hC30 hD))
      have h2 := abs_exp_sub_one_le' (Real.log ((Z H : ℝ) / r))
      rw [Real.exp_log hZr] at h2
      refine h2.trans ?_
      rw [mul_comm, hE0def]
      exact mul_le_mul (Real.exp_le_exp.2 hX1) hX (abs_nonneg _) (Real.exp_pos _).le
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE00.le
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, add_mul, mul_comm (|C4| * ((N : ℝ) ^ 4)⁻¹)]
    refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
      (mul_nonneg (abs_nonneg _) hN4)) ?_
    rw [mul_assoc C3, mul_assoc C3]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun H _ _ => hD0 H).trans hDsum) hC30
  have hfrac : (((regs (2 * n) j).filter exc).card : ℝ) ≤
      |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ * (regs (2 * n) j).card := by
    have h := exc_fraction (m := m) (ρ := ρ) (C8 := C8) (g := dg n) (L := L) (j := j) (⊤ : SimpleGraph (Fin (2 * n)))
      hjr (by rw [hft]; exact hsr) hmω h8'' (hnorm n hn1 (dg n) ⊤ htop j hbj hjd)
    rw [hft] at h
    convert h
  have hmass : ∑ H ∈ (regs (2 * n) j).filter exc, (Z H : ℝ) ≤
      (Cx * (((j : ℝ) ^ 2)⁻¹ + ((N : ℝ) ^ 4)⁻¹)) * ∑ H ∈ regs (2 * n) j, (Z H : ℝ) := by
    have h := hex n hn2 (dg n) ⊤ htop j hbj hjd
    rw [hft, hN'] at h
    convert h
  -- orders of magnitude
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (j : ℝ) ^ (-(1 + ω')) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ((N : ℝ) ^ 4)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hjr0.le _
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have huω : (j : ℝ) ^ (-(1 + ω)) ≤ u := hu ▸ Real.rpow_le_rpow_of_exponent_le hjr (by linarith)
  have hu2 : ((j : ℝ) ^ 2)⁻¹ ≤ u := by
    rw [hu, ← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_neg hjr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hjr (by push_cast; linarith)
  have htot : E0 * (|C4| * v + C3 * |C8| * (j : ℝ) ^ (-(1 + ω))) + |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ +
      Cx * (((j : ℝ) ^ 2)⁻¹ + v) ≤ A * (u + v) := by
    have c38 : 0 ≤ C3 * |C8| := mul_nonneg hC30 (abs_nonneg _)
    have k1 : E0 * (|C4| * v + C3 * |C8| * (j : ℝ) ^ (-(1 + ω))) ≤ E0 * (|C4| + C3 * |C8|) * (u + v) := by
      rw [mul_assoc E0]
      refine mul_le_mul_of_nonneg_left ?_ hE00.le
      have q1 := mul_le_mul_of_nonneg_left huω c38
      have q2 := mul_nonneg (abs_nonneg C4) hu0
      have q3 := mul_nonneg c38 hv0
      linear_combination q1 + q2 + q3
    have hmf : (0 : ℝ) ≤ |C8| * m ! := by positivity
    have k2 : |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ ≤ |C8| * m ! * (u + v) :=
      mul_le_mul_of_nonneg_left (by linarith) hmf
    have k3 : Cx * (((j : ℝ) ^ 2)⁻¹ + v) ≤ Cx * 2 * (u + v) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hCx
    rw [hAdef]
    linear_combination k1 + k2 + k3
  have huv : A * (u + v) ≤ 1 / 16 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hA0) hsmall
    rw [hN'] at hjκ ⊢
    refine add_le_add ?_ ?_
    · have h1 : u ≤ (j : ℝ) ^ (-(1 : ℝ)) := hu ▸ Real.rpow_le_rpow_of_exponent_le hjr (by linarith)
      refine h1.trans ?_
      rw [Real.rpow_neg_one, Real.rpow_neg hNr.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNr _) hjκ
    · rw [hv, Real.rpow_neg_one]
      refine inv_anti₀ hNr ?_
      exact le_self_pow₀ hN1r (by norm_num)
  rw [← hv] at hgood hmass
  have h := average_step (regs (2 * n) j) exc (fun H => (Z H : ℝ)) (fun _ => Nat.cast_nonneg _) hr0 hs
    (mul_nonneg hCx (add_nonneg (by positivity) hv0)) hgood hfrac hmass (htot.trans (huv.trans (by norm_num)))
  have hzb : (∑ y ∈ regs (2 * n) j, (Z y : ℝ)) / (regs (2 * n) j).card = zbar (2 * n) j := rfl
  rw [hzb] at h
  have hW : |zbar (2 * n) j / r - 1| ≤ 8 * (A * (u + v)) := by
    have h0 : 0 ≤ (∑ x ∈ regs (2 * n) j, |(Z x : ℝ) / zbar (2 * n) j - 1|) / (regs (2 * n) j).card :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hsr.le
    linarith
  have hW2 : |zbar (2 * n) j / r - 1| ≤ 1 / 2 := hW.trans (by linarith)
  have hW0 : 0 < zbar (2 * n) j / r := by
    have := (abs_le.1 hW2).1
    linarith
  have hz0 : 0 < zbar (2 * n) j := by
    have := mul_pos hW0 hr0
    rwa [div_mul_cancel₀ _ hr0.ne'] at this
  have hlogW : |Real.log (zbar (2 * n) j / r)| ≤ 2 * |zbar (2 * n) j / r - 1| := by
    obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = zbar (2 * n) j / r := ⟨_, rfl⟩
    rw [← hWdef] at hW0 hW2 ⊢
    have h1 := Real.log_le_sub_one_of_pos hW0
    have h2 := Real.one_sub_inv_le_log_of_pos hW0
    have hWh : 1 / 2 ≤ W := by
      have := (abs_le.1 hW2).1
      linarith
    have h3 : |1 - W⁻¹| ≤ 2 * |W - 1| := by
      have e : 1 - W⁻¹ = (W - 1) / W := by field_simp
      rw [e, abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
      have := mul_le_mul_of_nonneg_left hWh (show 0 ≤ 2 * |W - 1| by positivity)
      linarith
    rw [abs_le]
    constructor
    · linarith [(abs_le.1 h3).1]
    · linarith [le_abs_self (W - 1), abs_nonneg (W - 1)]
  have e : Real.log (zbar (2 * n) j) - Real.log P0 - Emu (2 * n) j (Ptaylor L n j) =
      Real.log (zbar (2 * n) j / r) - (Emu (2 * n) j (Ptaylor L n j) - P (1 / (j : ℝ)) w) := by
    rw [Real.log_div hz0.ne' hr0.ne', hr, Real.log_mul hP0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [e, ← hu, hN']
  refine (abs_sub _ _).trans ?_
  have h1 : |Real.log (zbar (2 * n) j / r)| ≤ 16 * (A * (u + v)) := by linarith
  have h2 : |Emu (2 * n) j (Ptaylor L n j) - P (1 / (j : ℝ)) w| ≤ C3 * |C8| * u :=
    hEΛ.trans (mul_le_mul_of_nonneg_left huω (mul_nonneg hC30 (abs_nonneg _)))
  have hv2 : v ≤ ((N : ℝ) ^ 2)⁻¹ := hv ▸ inv_anti₀ (pow_pos hNr 2) (pow_le_pow_right₀ hN1r (by omega))
  have h3 := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ 16 * A by linarith)
  have h4 := mul_nonneg (mul_nonneg hC30 (abs_nonneg C8)) (show 0 ≤ ((N : ℝ) ^ 2)⁻¹ by positivity)
  linear_combination h1 + h2 + h3 + h4

end

end DenseHost.Reference
