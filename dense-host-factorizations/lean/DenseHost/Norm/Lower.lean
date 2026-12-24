module

public import DenseHost.Norm.Chain
public import DenseHost.Norm.Counts
public import DenseHost.Norm.Step10
public import DenseHost.Norm.Step6
public import DenseHost.Reference.Conc
public import DenseHost.ZeroFree.Main
public import DenseHost.Known
public import DenseHost.Existence.Section8

@[expose] public section

/-!
# The lower bound of Section 11
-/

namespace DenseHost

open Finset Filter Matrix Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Reference
  DenseHost.Exceptional DenseHost.Host
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 1000000 in
/-- `γ = log (Z(G)/z_g) = O(N^(-δ))`. -/
lemma gam_bound (h4b : Section4b) (h93 : Prop93) (c₀ : ℝ) (hc : 0 < c₀) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 10) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))),
      IsHost c₀ δ G g → |gam n g G| ≤ C * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hκ3 : kap δ ≤ 1 / 3 := by
    unfold kap; rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have hδ3 : δ ≤ 1 / 3 := by linarith
  obtain ⟨La, hLa⟩ := section4a (kap δ) δ hκ hκ3 hδ hδ3
  obtain ⟨Lc, hLc⟩ := h93 (kap δ) hκ hκ3
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = max La Lc := ⟨_, rfl⟩
  obtain ⟨C4, hC4⟩ := hLa L (by omega)
  obtain ⟨ω', hω', C9, hC9⟩ := hLc L (by omega)
  obtain ⟨S, Ca, a, ha, h4bev⟩ := h4b L
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨ω, hω, h8⟩ := section8 L (1 / 2) hhalf δ hδ hδ'
  obtain ⟨C8, j8, n8, h8⟩ := h8 1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₀ 1 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (lt_min hc one_pos) two_pos
  have hch : c ≤ 1 / 2 := by
    rw [hcdef]; exact div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have hc1 : c ≤ 1 := by linarith
  have hcc : c ≤ c₀ := by rw [hcdef]; linarith [min_le_left c₀ 1, lt_min hc one_pos]
  obtain ⟨M, hM0, hM⟩ := count_near L (τc := 1) hc0 hc1 zero_le_one
  -- the motifs
  have hF : ∀ F : Motif L, F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := fun F =>
    ⟨F.2.1, Motifs.v_le_edges F.2.1 F.2.2.1⟩
  have hio : ∀ F : Motif L, 0 ≤ iota F.1.2 := fun F => sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∑ F : Motif L, iota F.1.2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hIdef]; exact sum_nonneg fun F _ => hio F
  have hIF : ∀ F : Motif L, iota F.1.2 ≤ I := fun F => by
    rw [hIdef]; exact single_le_sum (f := fun F : Motif L => iota F.1.2) (fun F _ => hio F) (mem_univ F)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = c⁻¹ * (1 + I) := ⟨_, rfl⟩
  have hci : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).2 hc1
  have hB1 : 1 ≤ B := by rw [hBdef]; exact one_le_mul_of_one_le_of_one_le hci (by linarith)
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hci0 : 0 ≤ c⁻¹ := zero_le_one.trans hci
  choose K3 hK30 hK3 using fun s : Option (Motif L) →₀ ℕ => mono_lip s hB0
  have haa : ∀ n s, |a n s| ≤ |Ca| := fun n s => (ha n s).trans (le_abs_self _)
  obtain ⟨C3, hC3def⟩ : ∃ C3 : ℝ, C3 = ∑ s ∈ S, |Ca| * K3 s := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3def]; exact sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (hK30 s)
  refine ⟨|C4| + C3 * ∑ _F : Motif L, (M + c⁻¹ * I * c⁻¹) + C3 * |C8| * c⁻¹ + |C9| * (c⁻¹ + 1), ?_⟩
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n8 ≤ n) ∧ 2 ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ) ∧
      c⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (1 - kap δ) ∧ ((j8 : ℝ) + 1) * c⁻¹ ≤ ((2 * n : ℕ) : ℝ) :=
    ((eventually_gt_atTop 0).and (eventually_ge_atTop n8)).and
      ((((tendsto_rpow_atTop (show 0 < 1 - δ by linarith)).comp hNt).eventually_ge_atTop 2).and
        ((((tendsto_rpow_atTop (show 0 < 1 - kap δ by linarith)).comp hNt).eventually_ge_atTop _).and
          (hNt.eventually_ge_atTop _)))
  filter_upwards [hev, hC4, hC9, h4bev] with n hn hC4n hC9n h4bn g G hG
  obtain ⟨⟨hnpos, hn8⟩, h2N, hκN, hj8N⟩ := hn
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hGc : IsHost c δ G g := hG.mono (by omega) hcc le_rfl
  obtain ⟨hg1, hgN1⟩ := host_degree hc0 hnpos hGc
  have hgd : g ≤ dg n := hgN1
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
  have hgr1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hcg : c * (2 * n : ℕ) ≤ (g : ℝ) := hGc.dense
  have hci_g : (g : ℝ)⁻¹ ≤ c⁻¹ * ((2 * n : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc0 hNr) hcg
  have hgκ : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ g := by
    refine le_trans ?_ hcg
    have h1 := mul_le_mul_of_nonneg_left hκN (mul_nonneg hc0.le (Real.rpow_nonneg hNr.le (kap δ)))
    have e : c * ((2 * n : ℕ) : ℝ) ^ kap δ * ((2 * n : ℕ) : ℝ) ^ (1 - kap δ) = c * (2 * n : ℕ) := by
      rw [mul_assoc, ← Real.rpow_add hNr, add_sub_cancel, Real.rpow_one]
    have e' : c * ((2 * n : ℕ) : ℝ) ^ kap δ * c⁻¹ = ((2 * n : ℕ) : ℝ) ^ kap δ := by
      field_simp
    rwa [e, e'] at h1
  have hj8g : j8 ≤ g := by
    have h1 := mul_le_mul_of_nonneg_left hj8N hc0.le
    have e : c * (((j8 : ℝ) + 1) * c⁻¹) = (j8 : ℝ) + 1 := by field_simp
    rw [e] at h1
    have : (j8 : ℝ) ≤ g := by linarith
    exact_mod_cast this
  have hNδ0 : 0 ≤ ((2 * n : ℕ) : ℝ) ^ (-δ) := Real.rpow_nonneg hNr.le _
  have hNi : ((2 * n : ℕ) : ℝ)⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have htop : IsHost (1 / 2) δ (⊤ : SimpleGraph (Fin (2 * n))) (dg n) := host_complete (by omega) h2N
  have hGreg : G ∈ regs (2 * n) g := isRegular_iff.1 hG.regular
  -- the polynomial in the host
  have hnm : opNorm (centred G g) ≤ 3 * (g : ℝ) ^ (-δ) := by
    have h1 : ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ (g : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hgr (by exact_mod_cast (show g ≤ 2 * n by omega)) (by linarith)
    have h2 := Real.rpow_nonneg hgr.le (-δ)
    linarith [hG.norm_le]
  obtain ⟨hZ, hlog⟩ := hC4n g ((half_le_self (Real.rpow_nonneg hNr.le _)).trans hgκ) hgd G hGreg hnm
  have h93g := hC9n g hgκ hgd
  -- the value of the polynomial on the model
  obtain ⟨P, hP⟩ : ∃ P : (Motif L → ℝ) → ℝ, P = fun T =>
      ((2 * n : ℕ) : ℝ) * ∑ s ∈ S, a n s * mono s (1 / (g : ℝ)) (fun F => T F / (2 * n : ℕ)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Motif L → ℝ, w = fun F => tref F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) (dg n) g := ⟨_, rfl⟩
  have hx0 : (0 : ℝ) ≤ 1 / g := by positivity
  have hx1 : (1 : ℝ) / g ≤ 1 := (div_le_one hgr).2 hgr1
  have hcd : c * (2 * n : ℕ) ≤ (dg n : ℝ) := hcg.trans (by exact_mod_cast hgd)
  have hα : ∀ F : Motif L, 0 ≤ inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (dg n : ℝ) ^ F.1.2.edgeFinset.card ∧
      inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (dg n : ℝ) ^ F.1.2.edgeFinset.card ≤ c⁻¹ := fun F =>
    ⟨by unfold inj; positivity,
      embs_div_le (hF F).1 (hF F).2 (⊤ : SimpleGraph (Fin (2 * n))) htop.regular hc0 (by omega) hcd⟩
  have hdi : (0 : ℝ) ≤ 1 / g - 1 / dg n := sub_nonneg.2 (one_div_le_one_div_of_le hgr (by exact_mod_cast hgd))
  have hdi1 : (1 : ℝ) / g - 1 / dg n ≤ (g : ℝ)⁻¹ := by
    have : (0 : ℝ) ≤ 1 / dg n := by positivity
    rw [inv_eq_one_div]; linarith
  have hwB : ∀ F : Motif L, |w F / (2 * n : ℕ)| ≤ B := by
    intro F
    have h3 : (1 : ℝ) / g - 1 / dg n ≤ 1 := hdi1.trans (inv_le_one_of_one_le₀ hgr1)
    have h4 : iota F.1.2 * (1 / (g : ℝ) - 1 / dg n) ≤ I := (mul_le_of_le_one_right (hio F) h3).trans (hIF F)
    have h5 : 0 ≤ iota F.1.2 * (1 / (g : ℝ) - 1 / dg n) := mul_nonneg (hio F) hdi
    have h6 : |w F| ≤ B := by
      rw [hw]
      dsimp only
      unfold tref
      rw [abs_mul, abs_of_nonneg (hα F).1, hBdef]
      refine mul_le_mul (hα F).2 ?_ (abs_nonneg _) hci0
      rw [abs_le]; constructor <;> linarith
    rw [abs_div, abs_of_pos hNr]
    exact (div_le_self (abs_nonneg _) hN1r).trans h6
  have hΛ : ∀ H ∈ regs (2 * n) g, |Ptaylor L n g H - P w| ≤ C3 * ∑ F : Motif L, |Tm F.1.2 g H - w F| := by
    intro H hH
    have hHr : IsRegular H g := isRegular_iff.2 hH
    have hT : ∀ F : Motif L, |Tm F.1.2 g H / (2 * n : ℕ)| ≤ B := fun F =>
      (Tm_div_mem (hF F).1 (hF F).2 H hHr (by omega) (by omega)).trans hB1
    have e : Ptaylor L n g H = P (fun F => Tm F.1.2 g H) := by
      rw [h4bn g hg1 hgd H hH, hP]; rfl
    have hsum : ((2 * n : ℕ) : ℝ) * ∑ F : Motif L, |Tm F.1.2 g H / (2 * n : ℕ) - w F / (2 * n : ℕ)| =
        ∑ F : Motif L, |Tm F.1.2 g H - w F| := by
      rw [mul_sum]
      refine sum_congr rfl fun F _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hNr, mul_div_cancel₀ _ hNr.ne']
    rw [e, hP, ← hsum]
    dsimp only
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hNr]
    have h3 : |∑ s ∈ S, (a n s * mono s (1 / (g : ℝ)) (fun F => Tm F.1.2 g H / (2 * n : ℕ)) -
          a n s * mono s (1 / (g : ℝ)) (fun F => w F / (2 * n : ℕ)))| ≤
        C3 * ∑ F : Motif L, |Tm F.1.2 g H / (2 * n : ℕ) - w F / (2 * n : ℕ)| := by
      rw [hC3def, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul (haa n s) (hK3 s _ _ _ hx0 hx1 hT hwB) (abs_nonneg _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 hNr.le).trans_eq ?_
    ring
  -- the host against the model
  have hGw : ∑ F : Motif L, |Tm F.1.2 g G - w F| ≤
      (∑ _F : Motif L, (M + c⁻¹ * I * c⁻¹)) * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    rw [sum_mul]
    refine sum_le_sum fun F _ => ?_
    have h1 := hM (2 * n) g G δ hδ.le (by linarith) (by omega) hG.regular hcg (by omega)
      (by rw [one_mul]; exact hG.norm_le) F
    have e : Tm F.1.2 g G - w F = (inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card - Dk (2 * n) F) +
        inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (dg n : ℝ) ^ F.1.2.edgeFinset.card *
          (iota F.1.2 * (1 / (g : ℝ) - 1 / dg n)) := by
      rw [hw]
      unfold Tm tref Dk
      dsimp only
      rw [inj_top]
      unfold dg
      ring
    have h2 : |inj F.1.2 (⊤ : SimpleGraph (Fin (2 * n))) / (dg n : ℝ) ^ F.1.2.edgeFinset.card *
        (iota F.1.2 * (1 / (g : ℝ) - 1 / dg n))| ≤ c⁻¹ * I * c⁻¹ * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hα F).1, abs_of_nonneg (hio F), abs_of_nonneg hdi]
      have h3 : 1 / (g : ℝ) - 1 / dg n ≤ c⁻¹ * ((2 * n : ℕ) : ℝ) ^ (-δ) :=
        hdi1.trans (hci_g.trans (mul_le_mul_of_nonneg_left hNi hci0))
      refine (mul_le_mul (hα F).2 (mul_le_mul (hIF F) h3 hdi hI0) (mul_nonneg (hio F) hdi) hci0).trans_eq ?_
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  -- the mean of the polynomial in the complete graph
  have h8' := h8 n hn8 (dg n) ⊤ htop g hj8g hgd
  have hft : factors (⊤ : SimpleGraph (Fin (2 * n))) g = regs (2 * n) g := by simp [factors]
  have hs : 0 < (regs (2 * n) g).card := card_pos.2 ⟨G, hGreg⟩
  have hsr : (0 : ℝ) < (regs (2 * n) g).card := by exact_mod_cast hs
  unfold Enu at h8'
  rw [hft, div_le_iff₀ hsr] at h8'
  have h8'' := h8'.trans (mul_le_mul_of_nonneg_right (le_abs_self C8) hsr.le)
  have hgω : (g : ℝ) ^ (-(1 + ω)) ≤ c⁻¹ * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    have h1 : (g : ℝ) ^ (-(1 + ω)) ≤ (g : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hgr1 (by linarith)
    exact h1.trans (hci_g.trans (mul_le_mul_of_nonneg_left hNi hci0))
  have hDsum : ∑ H ∈ regs (2 * n) g, Dev L ⊤ (dg n) g H ≤
      |C8| * (g : ℝ) ^ (-(1 + ω)) * (regs (2 * n) g).card := by
    have h1 : ∀ H ∈ regs (2 * n) g, Dev L ⊤ (dg n) g H ≤
        (g : ℝ) ^ (-(1 + ω)) * Real.exp (1 * (g : ℝ) ^ (1 + ω) * Dev L ⊤ (dg n) g H) := by
      intro H _
      rw [Real.rpow_neg hgr.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hgr _), one_mul, mul_comm]
      linarith [Real.add_one_le_exp ((g : ℝ) ^ (1 + ω) * Dev L ⊤ (dg n) g H)]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h8'' (Real.rpow_nonneg hgr.le _)).trans_eq (by ring)
  have hEΛ : |Emu (2 * n) g (Ptaylor L n g) - P w| ≤ C3 * |C8| * (g : ℝ) ^ (-(1 + ω)) := by
    have e : Emu (2 * n) g (Ptaylor L n g) - P w =
        (∑ H ∈ regs (2 * n) g, (Ptaylor L n g H - P w)) / (regs (2 * n) g).card := by
      unfold Emu
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hsr.ne']
    rw [e, abs_div, abs_of_pos hsr, div_le_iff₀ hsr]
    have h1 : ∀ H ∈ regs (2 * n) g, |Ptaylor L n g H - P w| ≤ C3 * Dev L ⊤ (dg n) g H := fun H hH => by
      refine (hΛ H hH).trans_eq ?_
      unfold Dev; rw [hw]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
    rw [← mul_sum, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hDsum.trans_eq (by ring)) hC30
  -- conclusion
  have hzb : 0 < zbar (2 * n) g := zbar_pos hnpos hg1 hgd
  have hP0 : (0 : ℝ) < ((matchings (2 * n)).card : ℝ) * pdens n g ^ n := by
    refine mul_pos (by exact_mod_cast Entropy.card_matchings_pos hnpos) (pow_pos ?_ _)
    unfold pdens
    exact div_pos hgr (by exact_mod_cast (show 0 < dg n by omega))
  have e : gam n g G =
      (Real.log (Z G) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) + Ptaylor L n g G)) +
      (Ptaylor L n g G - P w) + (P w - Emu (2 * n) g (Ptaylor L n g)) -
      (Real.log (zbar (2 * n) g) - Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) -
        Emu (2 * n) g (Ptaylor L n g)) := by
    unfold gam
    rw [Real.log_div (by exact_mod_cast hZ.ne') hzb.ne']
    ring
  have t1 : |Real.log (Z G) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) + Ptaylor L n g G)| ≤
      |C4| * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    refine hlog.trans ?_
    refine mul_le_mul (le_abs_self _) (le_trans ?_ hNi) (by positivity) (abs_nonneg _)
    exact inv_anti₀ hNr (le_self_pow₀ hN1r (by norm_num))
  have t2 : |Ptaylor L n g G - P w| ≤
      C3 * (∑ _F : Motif L, (M + c⁻¹ * I * c⁻¹)) * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    rw [mul_assoc]
    exact (hΛ G hGreg).trans (mul_le_mul_of_nonneg_left hGw hC30)
  have t3 : |P w - Emu (2 * n) g (Ptaylor L n g)| ≤ C3 * |C8| * c⁻¹ * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    rw [abs_sub_comm]
    refine hEΛ.trans ?_
    rw [mul_assoc (C3 * |C8|)]
    exact mul_le_mul_of_nonneg_left hgω (mul_nonneg hC30 (abs_nonneg _))
  have t4 : |Real.log (zbar (2 * n) g) - Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) -
        Emu (2 * n) g (Ptaylor L n g)| ≤ |C9| * (c⁻¹ + 1) * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
    refine h93g.trans ?_
    rw [mul_assoc |C9|]
    refine mul_le_mul (le_abs_self _) ?_ (add_nonneg (Real.rpow_nonneg hgr.le _) (by positivity)) (abs_nonneg _)
    rw [add_mul, one_mul]
    refine add_le_add ?_ (le_trans ?_ hNi)
    · have h1 : (g : ℝ) ^ (-(1 + ω')) ≤ (g : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hgr1 (by linarith)
      exact h1.trans (hci_g.trans (mul_le_mul_of_nonneg_left hNi hci0))
    · exact inv_anti₀ hNr (le_self_pow₀ hN1r (by norm_num))
  rw [e]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3))
    t4).trans_eq ?_
  ring

/-- `1 - ∑ a_i ≤ ∏ x_i` when `x_i ≥ 1 - a_i`, `0 ≤ a_i`, `0 ≤ x_i` and `∑ a_i ≤ 1`. -/
lemma one_sub_sum_le_prod (s : Finset ℕ) (x a : ℕ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxa : ∀ i ∈ s, 1 - a i ≤ x i) (h1 : ∑ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [sum_insert hk] at h1 ⊢
    rw [prod_insert hk]
    have hak := ha k (mem_insert_self _ _)
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => ha i (mem_insert_of_mem hi)
    have h := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hx i (mem_insert_of_mem hi))
      (fun i hi => hxa i (mem_insert_of_mem hi)) (by linarith)
    have h2 := mul_le_mul (hxa k (mem_insert_self _ _)) h (by linarith) (hx k (mem_insert_self _ _))
    have h3 := mul_nonneg hak hS
    nlinarith

lemma abs_exp_sub_one_le_two {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| :=
  Real.abs_exp_sub_one_le hx

lemma num_lower {s t u ε : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (hu0 : 0 < u) (huε : 3 * u ≤ ε) (hsst : s ≤ t / 10000)
    (htu : t ≤ u / 100) (hu1 : u ≤ 1 / 100) : (1 - ε) ≤ (1 - s) * (1 - s) * ((1 - 2 * u) * (1 - 19 * t)) := by
  have h1s : 0 ≤ 1 - s := by linarith only [hsst, htu, hu1]
  have p1 : 1 - 2 * s ≤ (1 - s) * (1 - s) := by nlinarith only [sq_nonneg s]
  have p2 : 1 - 2 * u - 19 * t ≤ (1 - 2 * u) * (1 - 19 * t) := by
    have := mul_nonneg hu0.le ht0.le
    nlinarith only [this]
  have p3 : 0 ≤ 1 - 2 * u - 19 * t := by linarith only [htu, hu1]
  have p4 := mul_le_mul p1 p2 p3 (mul_nonneg h1s h1s)
  have p5 : 1 - ε ≤ (1 - 2 * s) * (1 - 2 * u - 19 * t) := by
    have q1 : 0 ≤ s * (2 * u + 19 * t) := mul_nonneg hs0.le (by linarith only [hu0, ht0])
    have q2 : 2 * s + 2 * u + 19 * t ≤ 3 * u := by linarith only [hsst, htu, hu0]
    nlinarith only [q1, q2, huε]
  exact p5.trans p4

set_option maxHeartbeats 6000000 in
/-- **The lower bound of Section 11.** -/
theorem lowerHost (h4b : Section4b) (h5 : Section5) : LowerHost := by
  intro ε hε c₀ hc δ hδ hδ'
  have h93 : Prop93 := Reference.prop93 h4b h5
  have s6 := step6 h5 known_smallBlock
  have s9 := step9'_of_prop93 h93 section4a h4b
  have s10 := section10 h5 s9
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = min ε 1 / 100 := ⟨_, rfl⟩
  have hu0 : 0 < u := hudef ▸ div_pos (lt_min hε one_pos) (by norm_num)
  have hu1 : u ≤ 1 / 100 := hudef ▸ div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have huε : 3 * u ≤ ε := by
    have := min_le_left ε 1
    linarith [lt_min hε one_pos]
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = u ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = u ^ 4 := ⟨_, rfl⟩
  have ht0 : 0 < t := htdef ▸ pow_pos hu0 2
  have hs0 : 0 < s := hsdef ▸ pow_pos hu0 4
  have htu : t ≤ u / 100 := by
    rw [htdef, sq]
    have := mul_le_mul_of_nonneg_left hu1 hu0.le
    linarith
  have ht1 : t ≤ 1 / 10000 := by linarith
  have hst : s = t ^ 2 := by rw [hsdef, htdef]; ring
  have hsst : s ≤ t / 10000 := by
    rw [hst, sq]
    have := mul_le_mul_of_nonneg_left ht1 ht0.le
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₀ 1 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (lt_min hc one_pos) two_pos
  have hch : c ≤ 1 / 2 := by
    rw [hcdef]; exact div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have hc1 : c ≤ 1 := by linarith
  have hc2 : 2 * c ≤ c₀ := by rw [hcdef]; linarith [min_le_left c₀ 1]
  -- the statements used
  obtain ⟨ρ, hρ, hρδ, L, -, C9, hC9, -, -, h3⟩ := s9 c₀ hc δ hδ hδ' (δ / 2) (by positivity) 0
  obtain ⟨n3, h3⟩ := h3 s hs0
  obtain ⟨n10, h10⟩ := s10 s hs0 c₀ hc δ hδ hδ'
  obtain ⟨n6, h6⟩ := s6 s hs0 c₀ hc δ hδ hδ'
  obtain ⟨Cg, hCg⟩ := gam_bound h4b h93 c₀ hc δ hδ hδ'
  obtain ⟨Cd, hCd0, hCd⟩ := begin_dev L hc0 hc1
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hκδ : kap δ ≤ δ / 10 := by unfold kap; linarith
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hbt : Tendsto (fun n : ℕ => blk δ n) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hκ).comp hNt)
  have hdec : ∀ A : ℝ, ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, A * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ e := by
    intro A e he
    have h1 : Tendsto (fun n : ℕ => A * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show 0 < δ / 2 by positivity)).comp hNt).const_mul A
      rwa [mul_zero] at this
    exact h1.eventually_le_const he
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n3 ≤ n ∧ n10 ≤ n ∧ n6 ≤ n) ∧ 1 ≤ blk δ n ∧
      (2 * c⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (1 - kap δ) ∧ 2 ≤ ((2 * n : ℕ) : ℝ) ^ (δ - kap δ)) ∧
      (2 * C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ s ∧ 2 * |Cg| * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ s ∧
        5 / c * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ 3) :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop n3).and ((eventually_ge_atTop n10).and
      (eventually_ge_atTop n6)))).and ((hbt.eventually_ge_atTop 1).and
      (((((tendsto_rpow_atTop (show 0 < 1 - kap δ by linarith)).comp hNt).eventually_ge_atTop _).and
        (((tendsto_rpow_atTop (show 0 < δ - kap δ by linarith)).comp hNt).eventually_ge_atTop 2)).and
        ((hdec _ s hs0).and ((hdec _ s hs0).and (hdec _ 3 (by norm_num))))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hCg)
  refine ⟨n₀, fun n hn g G hG => ?_⟩
  obtain ⟨⟨⟨hnpos, hnn3, hnn10, hnn6⟩, hb1, ⟨hbc, hbδ⟩, hsC, hsg, h53⟩, hCgn⟩ := hn₀ n hn
  obtain ⟨b, hbdef⟩ : ∃ b, b = blk δ n := ⟨_, rfl⟩
  rw [← hbdef] at hb1
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hGr : IsRegular G g := hG.regular
  obtain ⟨hg1, hgN1⟩ := host_degree hc hnpos hG
  have hgN : g ≤ 2 * n := by omega
  -- the size of the block
  have hbr : (b : ℝ) ≤ 2 * ((2 * n : ℕ) : ℝ) ^ kap δ := by
    have h1 : (b : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ + 1 := by
      rw [hbdef]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hNr.le _)).le
    have h2 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ := Real.one_le_rpow hN1r hκ.le
    linarith
  have hbcN : (b : ℝ) ≤ c * (2 * n : ℕ) := by
    refine hbr.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hbc (mul_nonneg hc0.le (Real.rpow_nonneg hNr.le (kap δ)))
    have e1 : c * ((2 * n : ℕ) : ℝ) ^ kap δ * ((2 * n : ℕ) : ℝ) ^ (1 - kap δ) = c * (2 * n : ℕ) := by
      rw [mul_assoc, ← Real.rpow_add hNr, add_sub_cancel, Real.rpow_one]
    have e2 : c * ((2 * n : ℕ) : ℝ) ^ kap δ * (2 * c⁻¹) = 2 * ((2 * n : ℕ) : ℝ) ^ kap δ := by
      field_simp
    rwa [e1, e2] at h1
  have h2cg : 2 * c * (2 * n : ℕ) ≤ (g : ℝ) := (mul_le_mul_of_nonneg_right hc2 hNr.le).trans hG.dense
  have h2b : 2 * b ≤ g := by
    have : 2 * (b : ℝ) ≤ g := by linarith
    exact_mod_cast this
  have hbg : b ≤ g := by omega
  have hbN : (b : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ) := by
    refine hbr.trans ?_
    have h1 : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ - kap δ) :=
      hbδ.trans (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith))
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNr.le _)).trans_eq ?_
    rw [← Real.rpow_add hNr]; congr 1; ring
  have hbNδ : ∀ A : ℝ, 0 ≤ A → (b : ℝ) * (A * ((2 * n : ℕ) : ℝ) ^ (-δ)) ≤ 2 * A * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) := by
    intro A hA
    have h1 : ((2 * n : ℕ) : ℝ) ^ kap δ * ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hNr]
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hbr (mul_nonneg hA (Real.rpow_nonneg hNr.le (-δ)))
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * A by linarith)
    linear_combination h2 + h3
  -- Section 10 and Section 6
  obtain ⟨hne, hsum10⟩ := h10 n hnn10 g G hG
  rw [← hbdef] at hsum10
  obtain ⟨-, hEf, hEf2⟩ := h6 n hnn6 g G hG
  rw [← hbdef] at hEf hEf2
  obtain ⟨e, he0, hesum, he⟩ := h3 n hnn3 g G hG
  rw [← hbdef] at hesum he
  obtain ⟨aa, haa⟩ : ∃ aa : ℕ → ℝ, aa = fun j => |zs G j / rref n g G j - 1| := ⟨_, rfl⟩
  have haa0 : ∀ j, 0 ≤ aa j := fun j => by rw [haa]; exact abs_nonneg _
  have hsum10' : ∑ j ∈ Icc b g, er G j + ∑ j ∈ Icc b g, aa j ≤ s := by
    rw [← sum_add_distrib, haa]
    exact hsum10
  have herS : ∑ j ∈ Icc b g, er G j ≤ s := le_trans (le_add_of_nonneg_right (sum_nonneg fun j _ => haa0 j)) hsum10'
  have haaS : ∑ j ∈ Icc b g, aa j ≤ s := le_trans (le_add_of_nonneg_left (sum_nonneg fun j _ => er_nonneg)) hsum10'
  have hs1 : s < 1 := by linarith
  have hzs : ∀ j, b ≤ j → j ≤ g → 0 < zs G j := by
    intro j h1 h2
    exact zs_pos (hne j h2) (lt_of_le_of_lt ((single_le_sum (f := fun j => er G j) (fun _ _ => er_nonneg)
      (mem_Icc.2 ⟨h1, h2⟩)).trans herS) hs1)
  have hr : ∀ j, 1 ≤ j → j ≤ g → 0 < rref n g G j := by
    intro j h1 h2
    unfold rref
    exact mul_pos (zbar_pos hnpos h1 (show j ≤ 2 * n - 1 by omega)) (Real.exp_pos _)
  -- the beginning of the process
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun m => 4 * (e (g - m) + C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ)) +
      2 * aa (g - m) := ⟨_, rfl⟩
  have hτ0 : ∀ m, 0 ≤ τ m := fun m => by
    rw [hτ]
    have := he0 (g - m)
    have := haa0 (g - m)
    have : 0 ≤ C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ) := mul_nonneg (mul_nonneg hC9 hCd0) (Real.rpow_nonneg hNr.le _)
    dsimp only; linarith
  have hreind : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∑ m ∈ range b, f (g - m) ≤ ∑ j ∈ Icc b g, f j := by
    intro f hf
    have hinj : Set.InjOn (fun m => g - m) (range b) := by
      intro x hx y hy h
      simp only [coe_range, Set.mem_Iio] at hx hy h
      omega
    rw [← sum_image (f := f) hinj]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun m hm => ?_) fun _ _ _ => hf _
    rw [mem_range] at hm
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hCdN : (b : ℝ) * (C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ)) ≤ s := by
    refine (hbNδ _ (mul_nonneg hC9 hCd0)).trans ?_
    rw [← mul_assoc 2 C9 Cd]
    exact hsC
  have hτsum : ∑ m ∈ range b, τ m ≤ 10 * s := by
    have h1 := (hreind e he0).trans hesum
    have h2 := (hreind aa haa0).trans haaS
    have e1 : ∑ m ∈ range b, τ m = 4 * ∑ m ∈ range b, e (g - m) +
        4 * ((b : ℝ) * (C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ))) + 2 * ∑ m ∈ range b, aa (g - m) := by
      rw [hτ, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [e1]
    linarith
  have hτ1 : ∀ m < b, τ m ≤ 10 * s := fun m hm =>
    (single_le_sum (fun k _ => hτ0 k) (mem_range.2 hm)).trans hτsum
  have h10s : 10 * s ≤ t / 1000 := by linarith
  have hZτ : ∀ m < b, ∀ H ∈ factors G (g - m), |(Z H : ℝ) / zs G (g - m) - 1| ≤ τ m := by
    intro m hm H hH
    have hmg : m ≤ g := by omega
    have hhc : c * (2 * n : ℕ) ≤ ((g - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmg]
      have : (m : ℝ) ≤ b := by exact_mod_cast hm.le
      linarith
    have hmN : (m : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ) := le_trans (by exact_mod_cast hm.le) hbN
    have hj1 : 1 ≤ g - m := by omega
    have hbj : b ≤ g - m := by omega
    have hhr : (0 : ℝ) < ((g - m : ℕ) : ℝ) := by exact_mod_cast hj1
    have hnm : opNorm (centred H (g - m)) ≤ 3 * ((g - m : ℕ) : ℝ) ^ (-ρ) := by
      have h1 := begin_norm hc0 (by omega) hGr hH hmg hg1 hgN hhc hmN hG.norm_le
      refine h1.trans ?_
      have h2 : ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ ((g - m : ℕ) : ℝ) ^ (-ρ) := by
        have h3 : ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) ≤ ((2 * n : ℕ) : ℝ) ^ (-ρ) :=
          Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
        exact h3.trans (Real.rpow_le_rpow_of_nonpos hhr (by exact_mod_cast (show g - m ≤ 2 * n by omega))
          (by linarith))
      have h4 : ((2 * n : ℕ) : ℝ) ^ (-δ) =
          ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) * ((2 * n : ℕ) : ℝ) ^ (-(δ / 2)) := by
        rw [← Real.rpow_add hNr]; congr 1; ring
      rw [h4, ← mul_assoc]
      exact mul_le_mul h53 h2 (Real.rpow_nonneg hNr.le _) (by norm_num)
    obtain ⟨hZ, hlog⟩ := he (g - m) hbj (Nat.sub_le _ _) H hH hnm
    have hD := hCd (2 * n) g m G H δ hδ.le (by linarith) (by omega) hGr hH hmg hgN hhc hmN hG.norm_le
    have hrj := hr (g - m) hj1 (Nat.sub_le _ _)
    have hzj := hzs (g - m) hbj (Nat.sub_le _ _)
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.log ((Z H : ℝ) / rref n g G (g - m)) := ⟨_, rfl⟩
    have hXb : |X| ≤ e (g - m) + C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ) := by
      rw [hX]
      refine hlog.trans (add_le_add le_rfl ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hD hC9
    have hej : e (g - m) ≤ s := (single_le_sum (fun k _ => he0 k) (mem_Icc.2 ⟨hbj, Nat.sub_le _ _⟩)).trans hesum
    have haj : aa (g - m) ≤ s := (single_le_sum (fun k _ => haa0 k) (mem_Icc.2 ⟨hbj, Nat.sub_le _ _⟩)).trans haaS
    have hCs : C9 * Cd * ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ s := by
      refine le_trans (le_mul_of_one_le_left ?_ (by exact_mod_cast hb1)) hCdN
      exact mul_nonneg (mul_nonneg hC9 hCd0) (Real.rpow_nonneg hNr.le _)
    have hX1 : |X| ≤ 1 := by linarith
    have hexp := abs_exp_sub_one_le_two hX1
    have hZr : (0 : ℝ) < (Z H : ℝ) / rref n g G (g - m) := div_pos (by exact_mod_cast hZ) hrj
    have hZe : (Z H : ℝ) = Real.exp X * rref n g G (g - m) := by
      rw [hX, Real.exp_log hZr, div_mul_cancel₀ _ hrj.ne']
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = zs G (g - m) / rref n g G (g - m) := ⟨_, rfl⟩
    have hya : |y - 1| = aa (g - m) := by rw [haa, hy]
    have hy0 : 0 < y := hy ▸ div_pos hzj hrj
    have hy2 : 1 / 2 ≤ y := by
      have h1 := (abs_le.1 (hya.le.trans haj)).1
      linarith
    have e2 : (Z H : ℝ) / zs G (g - m) - 1 = ((Real.exp X - 1) - (y - 1)) / y := by
      rw [hZe, hy]
      field_simp
      ring
    rw [e2, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    refine (abs_sub _ _).trans ?_
    rw [hya]
    have h1 : τ m * (1 / 2) ≤ τ m * y := mul_le_mul_of_nonneg_left hy2 (hτ0 m)
    refine le_trans ?_ h1
    rw [hτ]
    dsimp only
    linarith
  -- the process
  obtain ⟨wt, hwt⟩ : ∃ wt : ℕ → SimpleGraph (Fin (2 * n)) → ℝ,
      wt = fun j H => max 0 (1 - |(Z H : ℝ) / zs G j - 1|) := ⟨_, rfl⟩
  have hwt0 : ∀ j H, 0 ≤ wt j H := fun j H => by rw [hwt]; exact le_max_left _ _
  have hwt1 : ∀ j H, wt j H ≤ 1 := fun j H => by
    rw [hwt]
    exact max_le zero_le_one (by linarith [abs_nonneg ((Z H : ℝ) / zs G j - 1)])
  have hwtZ : ∀ j H, Z H = 0 → wt j H = 0 := fun j H h => by
    rw [hwt]; simp [h]
  obtain ⟨rho, hrho0, hrhoS⟩ : ∃ rho : ℕ → SimpleGraph (Fin (2 * n)) → ℝ,
      (rho 0 = fun H => if H = G then 1 else 0) ∧
      ∀ m, rho (m + 1) = T fun H => wt (g - m) H * rho m H :=
    ⟨fun m => Nat.rec (fun H => if H = G then 1 else 0) (fun k r => T fun H => wt (g - k) H * r H) m,
      rfl, fun _ => rfl⟩
  have hrho : ∀ m H, 0 ≤ rho m H := by
    intro m
    induction m with
    | zero => intro H; rw [hrho0]; dsimp only; split <;> norm_num
    | succ m ih =>
      intro H; rw [hrhoS]
      exact T_nonneg (fun K => mul_nonneg (hwt0 _ _) (ih K)) H
  have hGG : factors G g = {G} := by
    ext H
    rw [mem_singleton, mem_factors]
    constructor
    · rintro ⟨h1, h2⟩
      exact eq_of_le_of_regular (isRegular_iff.1 hGr) h1 h2
    · rintro rfl
      exact ⟨isRegular_iff.1 hGr, le_rfl⟩
  have hsupp : ∀ m ≤ g, ∀ H, H ∉ factors G (g - m) → rho m H = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ H hH
      rw [Nat.sub_zero, hGG, mem_singleton] at hH
      rw [hrho0]; simp [hH]
    | succ m ih =>
      intro hm H hH
      rw [hrhoS, T_eq_sum]
      refine sum_eq_zero fun σ hσ => ?_
      have h1 : H ⊔ Sequential.mg σ ∉ factors G (g - m) := by
        intro h
        refine hH (mem_factors.2 ?_)
        have h' := mem_factors.1 h
        have h2 := h'.1
        rw [show g - m = g - (m + 1) + 1 by omega] at h2
        have h3 := sdiff_regs h2 (sup_sdiff_mg hσ).1
        rw [(sup_sdiff_mg hσ).2] at h3
        exact ⟨h3, le_sup_left.trans h'.2⟩
      rw [ih (by omega) _ h1, mul_zero, zero_div]
  obtain ⟨mass, hmass⟩ : ∃ mass : ℕ → ℝ, mass = fun m => ∑ H, rho m H := ⟨_, rfl⟩
  have hmassS : ∀ m, mass (m + 1) = ∑ H, wt (g - m) H * rho m H := by
    intro m
    rw [hmass]
    dsimp only
    rw [hrhoS]
    refine sum_T_eq fun H h => ?_
    rw [hwtZ _ _ h, zero_mul]
  have hmass0 : mass 0 = 1 := by
    rw [hmass]
    dsimp only
    rw [hrho0, sum_ite_eq' univ, if_pos (mem_univ _)]
  have hmassa : ∀ m, mass (m + 1) ≤ mass m := by
    intro m
    rw [hmassS, hmass]
    exact sum_le_sum fun H _ => mul_le_of_le_one_left (hrho m H) (hwt1 _ _)
  -- the mass after `b` steps
  have hmassb : ∀ m ≤ b, 1 - ∑ k ∈ range m, τ k ≤ mass m := by
    intro m
    induction m with
    | zero => intro _; rw [sum_range_zero, sub_zero, hmass0]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : (1 - τ m) * mass m ≤ mass (m + 1) := by
        rw [hmassS, hmass]
        dsimp only
        rw [mul_sum]
        refine sum_le_sum fun H _ => ?_
        by_cases hH : H ∈ factors G (g - m)
        swap
        · rw [hsupp m (by omega) H hH]; simp
        refine mul_le_mul_of_nonneg_right ?_ (hrho m H)
        rw [hwt]
        refine le_trans ?_ (le_max_right _ _)
        linarith [hZτ m (by omega) H hH]
      have hm1 : mass m ≤ 1 := by
        rw [← hmass0]
        exact antitone_nat_of_succ_le (f := mass) hmassa (Nat.zero_le m)
      have h3 := mul_le_mul_of_nonneg_left hm1 (hτ0 m)
      rw [sum_range_succ]
      linarith
  -- the density after `b` steps
  obtain ⟨Pl, hPl⟩ : ∃ Pl : ℕ → ℝ, Pl = fun m => ∏ k ∈ range m, ((1 - τ k) * zs G (g - k)) := ⟨_, rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ Ph : ℕ → ℝ, Ph = fun m => ∏ k ∈ range m, ((1 + τ k) * zs G (g - k)) := ⟨_, rfl⟩
  have hτh : ∀ k < b, 0 < 1 - τ k := fun k hk => by
    have := hτ1 k hk
    linarith
  have hPlpos : ∀ m ≤ b, 0 < Pl m := by
    intro m hm
    rw [hPl]
    refine prod_pos fun k hk => ?_
    rw [mem_range] at hk
    exact mul_pos (hτh k (by omega)) (hzs _ (by omega) (Nat.sub_le _ _))
  have hrholt : ∀ m ≤ b, ∀ K, rho m K ≤
      if K ∈ factors G (g - m) then (Col m (G \ K) : ℝ) / Pl m else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ K
      rw [hrho0, Nat.sub_zero, hGG]
      simp only [mem_singleton]
      by_cases h : K = G
      · rw [if_pos h, if_pos h, h, sdiff_self, col_zero_bot, hPl]
        simp
      · rw [if_neg h, if_neg h]
    | succ m ih =>
      intro hm K
      have hm' : m < b := by omega
      have hPm := hPlpos m (by omega)
      have hPs : Pl (m + 1) = Pl m * ((1 - τ m) * zs G (g - m)) := by
        rw [hPl]; dsimp only; rw [prod_range_succ]
      split_ifs with hK
      swap
      · rw [hsupp (m + 1) (by omega) K hK]
      rw [hrhoS, T_eq_sum]
      have hzm := hzs (g - m) (by omega) (Nat.sub_le _ _)
      have h1τ := hτh m hm'
      have hsub : PM (G \ K) ⊆ PM Kᶜ := by
        intro σ hσ
        have h := mem_PM.1 hσ
        exact mem_PM.2 ⟨h.1, fun v => ⟨(h.2 v).1.ne, (h.2 v).2⟩⟩
      have hz : ∀ σ ∈ PM Kᶜ, σ ∉ PM (G \ K) → wt (g - m) (K ⊔ Sequential.mg σ) * rho m (K ⊔ Sequential.mg σ) /
          Z (K ⊔ Sequential.mg σ) = 0 := by
        intro σ hσ hn'
        have h1 : K ⊔ Sequential.mg σ ∉ factors G (g - m) := by
          intro h
          refine hn' (mem_PM.2 ⟨(mem_PM.1 hσ).1, fun v => ⟨(mem_factors.1 h).2 (Or.inr
            ((Sequential.mg_adj (mem_PM.1 hσ).1 _ _).2 rfl)), fun hk => ((mem_PM.1 hσ).2 v).2 hk⟩⟩)
        rw [hsupp m (by omega) _ h1, mul_zero, zero_div]
      rw [← sum_subset hsub hz, Col_succ, Nat.cast_sum, sum_div]
      refine sum_le_sum fun σ hσ => ?_
      have hσ' := hsub hσ
      have e1 : (G \ K) \ Sequential.mg σ = G \ (K ⊔ Sequential.mg σ) := sdiff_sdiff_left
      rw [e1]
      have hR0 : 0 ≤ (Col m (G \ (K ⊔ Sequential.mg σ)) : ℝ) / Pl (m + 1) :=
        div_nonneg (Nat.cast_nonneg _) (hPlpos (m + 1) hm).le
      by_cases hK' : K ⊔ Sequential.mg σ ∈ factors G (g - m)
      swap
      · rw [hsupp m (by omega) _ hK', mul_zero, zero_div]
        exact hR0
      have hZl : (1 - τ m) * zs G (g - m) ≤ Z (K ⊔ Sequential.mg σ) := by
        have h1 := (abs_le.1 (hZτ m hm' _ hK')).1
        have h2 : 1 - τ m ≤ (Z (K ⊔ Sequential.mg σ) : ℝ) / zs G (g - m) := by linarith
        rwa [le_div_iff₀ hzm] at h2
      have hZ0 : (0 : ℝ) < Z (K ⊔ Sequential.mg σ) := lt_of_lt_of_le (mul_pos h1τ hzm) hZl
      have hih := ih (by omega) (K ⊔ Sequential.mg σ)
      rw [if_pos hK'] at hih
      have h3 : wt (g - m) (K ⊔ Sequential.mg σ) * rho m (K ⊔ Sequential.mg σ) ≤
          (Col m (G \ (K ⊔ Sequential.mg σ)) : ℝ) / Pl m :=
        (mul_le_of_le_one_left (hrho _ _) (hwt1 _ _)).trans hih
      refine (div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hPm.le) h3 (mul_pos h1τ hzm) hZl).trans_eq ?_
      rw [hPs, div_div]
  have hSle : ∀ m ≤ b, ∑ K ∈ factors G m, (Col m K : ℝ) ≤ Ph m := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : factors G 0 ⊆ {⊥} := by
        intro H hH
        rw [mem_singleton]
        have h := mem_regs.1 (mem_factors.1 hH).1
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro huv
        have h1 := card_eq_zero.1 (h u)
        have h2 : v ∈ univ.filter (H.Adj u) := mem_filter.2 ⟨mem_univ _, huv⟩
        rw [h1] at h2
        simp at h2
      refine (sum_le_sum_of_subset_of_nonneg h0 fun _ _ _ => Nat.cast_nonneg _).trans ?_
      rw [sum_singleton, col_zero_bot, hPh]
      simp
    | succ m ih =>
      intro hm
      have hm' : m < b := by omega
      have h1 := ih (by omega)
      have hzm := hzs (g - m) (by omega) (Nat.sub_le _ _)
      have h2 : ∑ K ∈ factors G m, (Col m K : ℝ) * Z (G \ K) ≤
          (∑ K ∈ factors G m, (Col m K : ℝ)) * ((1 + τ m) * zs G (g - m)) := by
        rw [sum_mul]
        refine sum_le_sum fun K hK => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h3 := mem_factors.1 hK
        have h4 : G \ K ∈ factors G (g - m) :=
          mem_factors.2 ⟨isRegular_iff.1 (deg_sdiff hGr (isRegular_iff.2 h3.1) h3.2), sdiff_le⟩
        have h5 := (abs_le.1 (hZτ m hm' _ h4)).2
        have h6 : (Z (G \ K) : ℝ) / zs G (g - m) ≤ 1 + τ m := by linarith
        rwa [div_le_iff₀ hzm] at h6
      have e1 : Ph (m + 1) = Ph m * ((1 + τ m) * zs G (g - m)) := by
        rw [hPh]; dsimp only; rw [prod_range_succ]
      rw [sum_Col_succ, e1]
      refine h2.trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg ?_ hzm.le))
      linarith [hτ0 m]
  -- the first moment of `f_b`
  have hP : ∀ k ≤ g, 0 < Pz (2 * n) k := fun k hk => Pz_pos hnpos (by omega)
  have hFb : (0 : ℝ) < (factors G b).card := by exact_mod_cast hne b hbg
  have hcb : (factors G (g - b)).card = (factors G b).card := by
    have h := card_compl hGr hbg
    exact h.symm
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Enu G b (fun H => (ff (2 * n) b H - 1) ^ 2) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := hv ▸ div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hv3 : v ≤ 3 * s := by
    have e1 : v = Enu G b (fun H => ff (2 * n) b H ^ 2) - 2 * Enu G b (ff (2 * n) b) + 1 := by
      rw [hv]
      unfold Enu
      have h : ∑ H ∈ factors G b, (ff (2 * n) b H - 1) ^ 2 = ∑ H ∈ factors G b, ff (2 * n) b H ^ 2 -
          2 * ∑ H ∈ factors G b, ff (2 * n) b H + (factors G b).card := by
        rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun H _ => by push_cast; ring
      rw [h, add_div, sub_div, div_self hFb.ne']
      ring
    have h1 := (abs_le.1 hEf).1
    have h2 := (abs_le.1 hEf2).2
    rw [e1]; linarith
  have hsqv : Enu G b (fun H => |ff (2 * n) b H - 1|) ≤ 2 * t := by
    have h0 : 0 ≤ Enu G b (fun H => |ff (2 * n) b H - 1|) :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have h1 : Enu G b (fun H => |ff (2 * n) b H - 1|) ^ 2 ≤ v := by
      rw [hv]
      unfold Enu
      rw [div_pow, div_le_iff₀ (pow_pos hFb 2)]
      have h := sq_sum_le_card_mul_sum_sq (s := factors G b) (f := fun H => |ff (2 * n) b H - 1|)
      simp only [sq_abs] at h
      refine h.trans_eq ?_
      field_simp
    have h2 : v ≤ (2 * t) ^ 2 := by
      have h3 : s = t ^ 2 := hst
      nlinarith [sq_nonneg t]
    have h4 := abs_le_of_sq_le_sq (h1.trans h2) (by linarith : (0 : ℝ) ≤ 2 * t)
    rwa [abs_of_nonneg h0] at h4
  have hEfl : 1 - 2 * t ≤ Enu G b (ff (2 * n) b) := by
    have e1 : Enu G b (ff (2 * n) b) - 1 = (∑ H ∈ factors G b, (ff (2 * n) b H - 1)) / (factors G b).card := by
      unfold Enu
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hFb.ne']
    have h1 : |Enu G b (ff (2 * n) b) - 1| ≤ 2 * t := by
      rw [e1, abs_div, abs_of_pos hFb]
      refine le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hFb.le) ?_
      exact hsqv
    linarith [(abs_le.1 h1).1]
  have hFP : (factors G b).card * Pz (2 * n) b * (1 - 2 * t) ≤ Ph b := by
    have h1 := hSle b le_rfl
    have e1 : ∑ K ∈ factors G b, (Col b K : ℝ) =
        (factors G b).card * Pz (2 * n) b * Enu G b (ff (2 * n) b) := by
      unfold Enu ff
      rw [← sum_div]
      have := (hP b hbg).ne'
      field_simp
    rw [e1] at h1
    exact le_trans (mul_le_mul_of_nonneg_left hEfl (mul_nonneg hFb.le (hP b hbg).le)) h1
  -- the ratio of the two products
  have hτb : ∑ k ∈ range b, τ k ≤ t / 1000 := hτsum.trans h10s
  have hhl : Ph b ≤ (1 + t) * Pl b := by
    have hz : 0 < ∏ k ∈ range b, zs G (g - k) := prod_pos fun k hk => by
      rw [mem_range] at hk
      exact hzs _ (by omega) (Nat.sub_le _ _)
    have h1 : ∏ k ∈ range b, (1 + τ k) ≤ Real.exp (∑ k ∈ range b, τ k) := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun k _ => by linarith [hτ0 k]) fun k _ => by
        rw [add_comm]; exact Real.add_one_le_exp _
    have h2 : Real.exp (∑ k ∈ range b, τ k) ≤ 1 + t / 500 := by
      have h3 : 0 ≤ ∑ k ∈ range b, τ k := sum_nonneg fun k _ => hτ0 k
      have h4 := abs_exp_sub_one_le_two (x := ∑ k ∈ range b, τ k) (by rw [abs_of_nonneg h3]; linarith)
      rw [abs_of_nonneg h3] at h4
      linarith [le_abs_self (Real.exp (∑ k ∈ range b, τ k) - 1)]
    have h5 : 1 - t / 1000 ≤ ∏ k ∈ range b, (1 - τ k) := by
      have h6 := one_sub_sum_le_prod (range b) (fun k => 1 - τ k) τ (fun k _ => hτ0 k)
        (fun k hk => (hτh k (mem_range.1 hk)).le) (fun _ _ => le_rfl) (by linarith)
      linarith
    rw [hPh, hPl]
    dsimp only
    rw [prod_mul_distrib, prod_mul_distrib, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((h1.trans h2).trans ?_) hz.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by linarith))
    have h7 : t * t ≤ t * (1 / 10000) := mul_le_mul_of_nonneg_left ht1 ht0.le
    nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (1 + t) / (1 - 2 * t) := ⟨_, rfl⟩
  have h2t : 0 < 1 - 2 * t := by linarith
  have hκ0 : 0 ≤ κ := hκdef ▸ div_nonneg (by linarith) h2t.le
  have hκ1 : 1 ≤ κ := by rw [hκdef, one_le_div h2t]; linarith
  have hκ4 : κ ≤ 1 + 4 * t := by
    rw [hκdef, div_le_iff₀ h2t]
    have h7 : t * t ≤ t * (1 / 10000) := mul_le_mul_of_nonneg_left ht1 ht0.le
    nlinarith
  have hPlP : Pz (2 * n) b * (factors G b).card ≤ κ * Pl b := by
    rw [hκdef, div_mul_eq_mul_div, le_div_iff₀ h2t]
    refine le_trans (le_of_eq (by ring)) (hFP.trans hhl)
  -- the excess after `b` steps
  obtain ⟨ex, hex⟩ : ∃ ex : ℕ → ℝ, ex = fun m => ∑ H, max 0 (rho m H - nu G (g - m) H) := ⟨_, rfl⟩
  have hexb : ex b ≤ 14 * t := by
    have h1 : ex b ≤ ∑ K ∈ factors G (g - b), ((factors G b).card : ℝ)⁻¹ *
        max 0 (κ * ff (2 * n) b (G \ K) - 1) := by
      rw [hex]
      dsimp only
      rw [← sum_subset (subset_univ (factors G (g - b)))]
      swap
      · intro K _ hK
        rw [hsupp b hbg K hK]
        exact max_eq_left (by linarith [nu_nonneg (G := G) (j := g - b) K])
      refine sum_le_sum fun K hK => ?_
      have h2 := hrholt b le_rfl K
      rw [if_pos hK] at h2
      have hnu : nu G (g - b) K = ((factors G b).card : ℝ)⁻¹ := by
        unfold nu; rw [if_pos hK, hcb]
      rw [hnu]
      have hff0 : 0 ≤ ff (2 * n) b (G \ K) := by
        unfold ff; exact div_nonneg (Nat.cast_nonneg _) (hP b hbg).le
      have h3 : (Col b (G \ K) : ℝ) / Pl b ≤ ((factors G b).card : ℝ)⁻¹ * (κ * ff (2 * n) b (G \ K)) := by
        have h4 : (Col b (G \ K) : ℝ) = ff (2 * n) b (G \ K) * Pz (2 * n) b := by
          unfold ff; rw [div_mul_cancel₀ _ (hP b hbg).ne']
        rw [h4, div_le_iff₀ (hPlpos b le_rfl), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hFb]
        have h5 := mul_le_mul_of_nonneg_left hPlP hff0
        linear_combination h5
      refine max_le (mul_nonneg (inv_nonneg.2 hFb.le) (le_max_left _ _)) ?_
      have h6 := mul_le_mul_of_nonneg_left (le_max_right 0 (κ * ff (2 * n) b (G \ K) - 1))
        (inv_nonneg.2 hFb.le)
      linarith [h2.trans h3]
    rw [sum_compl hGr (show g - b ≤ g by omega) fun H => ((factors G b).card : ℝ)⁻¹ *
      max 0 (κ * ff (2 * n) b H - 1), show g - (g - b) = b by omega, ← mul_sum] at h1
    have h2 : ∑ H ∈ factors G b, max 0 (κ * ff (2 * n) b H - 1) ≤
        κ * ∑ H ∈ factors G b, |ff (2 * n) b H - 1| + (factors G b).card * (κ - 1) := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun H _ => max_le (add_nonneg (mul_nonneg hκ0 (abs_nonneg _)) (by linarith)) ?_
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (ff (2 * n) b H - 1)) hκ0
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hFb.le)).trans ?_)
    have e1 : ((factors G b).card : ℝ)⁻¹ * (κ * ∑ H ∈ factors G b, |ff (2 * n) b H - 1| +
        (factors G b).card * (κ - 1)) = κ * Enu G b (fun H => |ff (2 * n) b H - 1|) + (κ - 1) := by
      unfold Enu
      field_simp
    rw [e1]
    have h3 := mul_le_mul (show κ ≤ 2 by linarith) hsqv
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) two_pos.le
    linarith
  -- the middle of the process
  have hstep : ∀ m, b ≤ m → m + 1 ≤ g - b →
      ex (m + 1) - mass (m + 1) ≤ ex m - mass m + (2 * er G (g - m) + er G (m + 1)) := by
    intro m hbm hm
    obtain ⟨i, hi⟩ : ∃ i, g - m = i + 1 := ⟨g - m - 1, by omega⟩
    have hi' : g - (m + 1) = i := by omega
    have hmi : g - i = m + 1 := by omega
    obtain ⟨V, hV⟩ : ∃ V : SimpleGraph (Fin (2 * n)) → ℝ, V = fun H => wt (i + 1) H * rho m H := ⟨_, rfl⟩
    have hm1 : mass (m + 1) = ∑ H, V H := by rw [hmassS, hi, hV]
    have hr1 : rho (m + 1) = T V := by rw [hrhoS, hi, hV]
    have a : (∑ H, max 0 (V H - nu G (i + 1) H)) + (mass m - mass (m + 1)) ≤ ex m + er G (i + 1) := by
      rw [hm1, hmass, hex]
      unfold er
      dsimp only
      rw [← sum_nu_mul, hi, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun H _ => ?_
      have h1 := hrho m H
      have h2 := nu_nonneg (G := G) (j := i + 1) H
      have h3 := hwt0 (i + 1) H
      have h4 := hwt1 (i + 1) H
      have h5 : 1 - wt (i + 1) H ≤ |(Z H : ℝ) / zs G (i + 1) - 1| := by
        have := le_max_right 0 (1 - |(Z H : ℝ) / zs G (i + 1) - 1|)
        rw [hwt]; dsimp only; linarith
      have h6 := le_max_left 0 (rho m H - nu G (i + 1) H)
      have h7 := le_max_right 0 (rho m H - nu G (i + 1) H)
      have h8 := mul_le_mul_of_nonneg_left h5 h2
      have h9 := mul_le_mul_of_nonneg_left (show rho m H ≤
        nu G (i + 1) H + max 0 (rho m H - nu G (i + 1) H) by linarith) (sub_nonneg.2 h4)
      have h10' := mul_nonneg h3 h6
      have h11 := mul_nonneg h2 (abs_nonneg ((Z H : ℝ) / zs G (i + 1) - 1))
      simp only [hV]
      rcases le_total (wt (i + 1) H * rho m H - nu G (i + 1) H) 0 with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]
        have := mul_le_of_le_one_left h1 h4
        linarith
    have bb : ex (m + 1) ≤ (∑ H, max 0 (V H - nu G (i + 1) H)) + (er G (i + 1) + er G (m + 1)) := by
      have hT := T_nu hGr (i := i) (by omega) (hne _ (by omega)) (hne _ (by omega))
        (hzs _ (by omega) (by omega)) (hzs _ (by omega) (by omega))
      rw [hmi] at hT
      refine le_trans ?_ (add_le_add
        (sum_T_le (ρ := fun H => max 0 (V H - nu G (i + 1) H)) fun H => le_max_left _ _) hT)
      rw [hex]
      dsimp only
      rw [hi', hr1, ← sum_add_distrib]
      refine sum_le_sum fun K _ => ?_
      have h1 : T V K ≤ T (nu G (i + 1)) K + T (fun H => max 0 (V H - nu G (i + 1) H)) K := by
        rw [← T_add]
        refine T_mono (fun H => ?_) K
        have := le_max_right 0 (V H - nu G (i + 1) H)
        linarith
      refine max_le (add_nonneg (T_nonneg (fun H => le_max_left _ _) K) (abs_nonneg _)) ?_
      have := le_abs_self (T (nu G (i + 1)) K - nu G i K)
      linarith
    rw [hi]
    linarith
  have htel : ex (g - b) - mass (g - b) ≤ ex b - mass b + 3 * ∑ j ∈ Icc b g, er G j := by
    have key : ∀ m, b ≤ m → m ≤ g - b → ex m - mass m ≤
        ex b - mass b + ∑ k ∈ Ico b m, (2 * er G (g - k) + er G (k + 1)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        intro h
        rw [sum_Ico_succ_top hm]
        linarith [ih (by omega), hstep m hm h]
    refine (key _ (by omega) le_rfl).trans (add_le_add le_rfl ?_)
    have reindex : ∀ f : ℕ → ℕ, Set.InjOn f (Ico b (g - b)) → (∀ k ∈ Ico b (g - b), f k ∈ Icc b g) →
        ∑ k ∈ Ico b (g - b), er G (f k) ≤ ∑ j ∈ Icc b g, er G j := by
      intro f hf hmem
      rw [← sum_image (f := fun j => er G j) hf]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmem) fun _ _ _ => er_nonneg
    have h1 := reindex (fun k => g - k)
      (fun x hx y hy h => by
        simp only [coe_Ico, Set.mem_Ico] at hx hy h
        omega)
      (fun k hk => by rw [mem_Ico] at hk; rw [mem_Icc]; omega)
    have h2 := reindex (fun k => k + 1) (fun x _ y _ h => Nat.add_right_cancel h)
      (fun k hk => by rw [mem_Ico] at hk; rw [mem_Icc]; omega)
    rw [sum_add_distrib, ← mul_sum]
    linarith
  -- the end of the process
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, R = fun j => Pz (2 * n) b * ∏ l ∈ Ioc b j, zs G l := ⟨_, rfl⟩
  have hR0 : ∀ j ≤ g, 0 < R j := by
    intro j hj
    rw [hR]
    refine mul_pos (hP b hbg) (prod_pos fun l hl => ?_)
    rw [mem_Ioc] at hl
    exact hzs l (by omega) (by omega)
  have hchain : ∀ m ≤ g - b, ∑ H, rho m H * ((Col (g - m) H : ℝ) / R (g - m)) ≤ (Col g G : ℝ) / R g := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hrho0]
      simp only [Nat.sub_zero, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' univ, if_pos (mem_univ _)]
    | succ m ih =>
      intro hm
      refine le_trans ?_ (ih (by omega))
      obtain ⟨i, hi⟩ : ∃ i, g - m = i + 1 := ⟨g - m - 1, by omega⟩
      have hi' : g - (m + 1) = i := by omega
      rw [hrhoS, hi', hi]
      rw [sum_T_mul]
      refine sum_le_sum fun H _ => ?_
      have hbi : b ≤ i := by omega
      have hz := hzs (i + 1) (by omega) (by omega)
      have hRs : R (i + 1) = R i * zs G (i + 1) := by
        rw [hR]; dsimp only; rw [prod_Ioc_succ_top hbi, mul_assoc]
      have hRi := hR0 i (by omega)
      have hsum : ∑ σ ∈ PM H, (Col i (H \ Sequential.mg σ) : ℝ) / R i =
          zs G (i + 1) * ((Col (i + 1) H : ℝ) / R (i + 1)) := by
        rw [← sum_div, hRs, Col_succ, Nat.cast_sum]
        field_simp
      rw [hsum]
      have hff : 0 ≤ (Col (i + 1) H : ℝ) / R (i + 1) :=
        div_nonneg (Nat.cast_nonneg _) (hR0 _ (by omega)).le
      have key : wt (i + 1) H / Z H * zs G (i + 1) ≤ 1 := by
        rcases eq_or_ne (Z H) 0 with h0 | h0
        · simp [hwtZ _ _ h0]
        have hZ : (0 : ℝ) < Z H := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hw : wt (i + 1) H ≤ Z H / zs G (i + 1) := by
          rw [hwt]
          refine max_le (div_nonneg (Nat.cast_nonneg _) hz.le) ?_
          have := le_abs_self (1 - (Z H : ℝ) / zs G (i + 1))
          rw [abs_sub_comm] at this
          linarith
        rw [div_mul_eq_mul_div, div_le_one hZ]
        rwa [le_div_iff₀ hz] at hw
      have hmul := mul_le_mul_of_nonneg_right key (mul_nonneg (hrho m H) hff)
      rw [one_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      ring
  have hfin : (1 - 2 * u) * (mass (g - b) - (v / (2 * u) ^ 2 + ex (g - b))) ≤ (Col g G : ℝ) / R g := by
    have hm : g - b ≤ g := Nat.sub_le _ _
    have hgb : g - (g - b) = b := by omega
    have h := hchain _ le_rfl
    rw [hgb] at h
    have hRb : R b = Pz (2 * n) b := by
      rw [hR]; dsimp only; rw [Ioc_self, prod_empty, mul_one]
    rw [hRb] at h
    refine le_trans ?_ h
    have hff : ∀ H : SimpleGraph (Fin (2 * n)), 0 ≤ ff (2 * n) b H := by
      intro H
      unfold ff; exact div_nonneg (Nat.cast_nonneg _) (hP b hbg).le
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * u := ⟨_, rfl⟩
    have hd0 : 0 < d := by linarith
    have hd1 : d ≤ 1 := by linarith
    rw [← hd]
    obtain ⟨bad, hbad⟩ : ∃ bad : SimpleGraph (Fin (2 * n)) → ℝ,
        bad = fun H => (ff (2 * n) b H - 1) ^ 2 / d ^ 2 := ⟨_, rfl⟩
    have hbad0 : ∀ H, 0 ≤ bad H := fun H => by rw [hbad]; positivity
    have hpt : ∀ H, (1 - d) * (rho (g - b) H -
          (nu G b H * bad H + max 0 (rho (g - b) H - nu G b H)))
        ≤ rho (g - b) H * ((Col b H : ℝ) / Pz (2 * n) b) := by
      intro H
      change _ ≤ rho (g - b) H * ff (2 * n) b H
      have hr' := hrho (g - b) H
      have hmu := nu_nonneg (G := G) (j := b) H
      have hR' := mul_nonneg hr' (hff H)
      have hexx := le_max_left 0 (rho (g - b) H - nu G b H)
      have hmb := mul_nonneg hmu (hbad0 H)
      rcases le_or_gt (1 - d) (ff (2 * n) b H) with hg | hg
      · have h1 := mul_le_mul_of_nonneg_left hg hr'
        have h2 := mul_nonneg (sub_nonneg.2 hd1) (add_nonneg hmb hexx)
        linarith
      · have h1 : 1 ≤ bad H := by
          simp only [hbad]
          rw [one_le_div (by positivity)]
          nlinarith
        have h2 : rho (g - b) H ≤ nu G b H * bad H + max 0 (rho (g - b) H - nu G b H) := by
          have := le_mul_of_one_le_right hmu h1
          linarith [le_max_right 0 (rho (g - b) H - nu G b H)]
        refine le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hd1) ?_) hR'
        linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun H _ => hpt H)
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_nu_mul]
    have e1 : Enu G b bad = v / d ^ 2 := by
      rw [hv]
      unfold Enu
      simp only [hbad]
      rw [← sum_div, div_right_comm]
    have e2 : ex (g - b) = ∑ H, max 0 (rho (g - b) H - nu G b H) := by
      rw [hex]; dsimp only; rw [hgb]
    rw [e1, e2, hmass]
  -- conclusion
  have hmono : mass (g - b) ≤ mass b :=
    antitone_nat_of_succ_le (f := mass) hmassa (by omega : b ≤ g - b)
  have hlow : 1 - 19 * t ≤ mass (g - b) - (v / (2 * u) ^ 2 + ex (g - b)) := by
    have h1 := hmassb b le_rfl
    have h2 : v / (2 * u) ^ 2 ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      have e1 : t * (2 * u) ^ 2 = 4 * s := by rw [htdef, hsdef]; ring
      rw [e1]; linarith
    linarith
  have hRg : R g ≤ (Col g G : ℝ) / ((1 - 2 * u) * (1 - 19 * t)) := by
    have h1 : (1 - 2 * u) * (1 - 19 * t) ≤ (Col g G : ℝ) / R g :=
      (mul_le_mul_of_nonneg_left hlow (by linarith)).trans hfin
    have h2 : 0 < (1 - 2 * u) * (1 - 19 * t) := mul_pos (by linarith) (by linarith)
    rw [le_div_iff₀ (hR0 g le_rfl)] at h1
    rw [le_div_iff₀ h2, mul_comm]
    exact h1
  -- the reference product
  have hzr : Pz (2 * n) g * Real.exp (((g - b : ℕ) : ℝ) * gam n g G) * (1 - s) ≤ R g := by
    have e1 : Pz (2 * n) g = Pz (2 * n) b * ∏ l ∈ Ioc b g, zbar (2 * n) l := by
      unfold Pz
      have h1 : Icc 1 g = Icc 1 b ∪ Ioc b g := by
        ext x; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      rw [h1, prod_union]
      rw [disjoint_left]
      intro x h2 h3
      rw [mem_Icc] at h2
      rw [mem_Ioc] at h3
      omega
    have e2 : ∏ l ∈ Ioc b g, rref n g G l =
        (∏ l ∈ Ioc b g, zbar (2 * n) l) * Real.exp (((g - b : ℕ) : ℝ) * gam n g G) := by
      unfold rref
      rw [prod_mul_distrib, prod_const, Nat.card_Ioc, ← Real.exp_nat_mul]
    have h2 : 1 - s ≤ ∏ l ∈ Ioc b g, (zs G l / rref n g G l) := by
      have hsub : Ioc b g ⊆ Icc b g := Ioc_subset_Icc_self
      have h3 : ∑ l ∈ Ioc b g, aa l ≤ s :=
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => haa0 _).trans haaS
      have h4 := one_sub_sum_le_prod (Ioc b g) (fun l => zs G l / rref n g G l) aa (fun l _ => haa0 l)
        (fun l hl => by
          rw [mem_Ioc] at hl
          exact div_nonneg zs_nonneg (hr l (by omega) hl.2).le)
        (fun l _ => by
          have h5 := neg_abs_le (zs G l / rref n g G l - 1)
          rw [haa]; dsimp only; linarith) (by linarith)
      linarith
    have h6 : ∏ l ∈ Ioc b g, zs G l =
        (∏ l ∈ Ioc b g, rref n g G l) * ∏ l ∈ Ioc b g, (zs G l / rref n g G l) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun l hl => ?_
      rw [mem_Ioc] at hl
      rw [mul_div_cancel₀ _ (hr l (by omega) hl.2).ne']
    rw [e1, hR]
    dsimp only
    rw [h6, e2, mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hP b hbg).le
    have h7 : (0 : ℝ) ≤ (∏ l ∈ Ioc b g, zbar (2 * n) l) * Real.exp (((g - b : ℕ) : ℝ) * gam n g G) := by
      refine mul_nonneg (prod_nonneg fun l hl => ?_) (Real.exp_pos _).le
      rw [mem_Ioc] at hl
      exact (zbar_pos hnpos (by omega) (show l ≤ 2 * n - 1 by omega)).le
    exact le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_left h2 h7) (le_of_eq (by ring)))
  have hγ : (b : ℝ) * |gam n g G| ≤ s := by
    have h1 := hCgn g G hG
    have h2 : |gam n g G| ≤ |Cg| * ((2 * n : ℕ) : ℝ) ^ (-δ) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hNr.le _))
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ((hbNδ _ (abs_nonneg _)).trans hsg)
  have hRstar : Rstar n g G * (1 - s) ≤ Pz (2 * n) g * Real.exp (((g - b : ℕ) : ℝ) * gam n g G) := by
    have e1 : Rstar n g G = Pz (2 * n) g * Real.exp (((g - b : ℕ) : ℝ) * gam n g G) *
        Real.exp (((b - 1 : ℕ) : ℝ) * gam n g G) := by
      unfold Rstar
      rw [mul_assoc, ← Real.exp_add, ← add_mul]
      congr 3
      have h : g - 1 = g - b + (b - 1) := by omega
      rw [h, Nat.cast_add]
    have h2 : Real.exp (((b - 1 : ℕ) : ℝ) * gam n g G) * (1 - s) ≤ 1 := by
      have h3 : ((b - 1 : ℕ) : ℝ) * gam n g G ≤ s := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (abs_nonneg _)).trans hγ
      have h4 : 1 - s ≤ Real.exp (-s) := by
        linarith [Real.add_one_le_exp (-s)]
      have h5 := mul_le_mul (Real.exp_le_exp.2 h3) h4 (by linarith) (Real.exp_pos _).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
    rw [e1, mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (hP g le_rfl).le (Real.exp_pos _).le) h2
  have hRs0 : 0 < Rstar n g G := Rstar_pos hnpos (by omega) G
  have h1s : 0 ≤ 1 - s := by linarith
  have h2 : Rstar n g G * ((1 - s) * (1 - s)) ≤ R g := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hRstar h1s).trans hzr
  have h3 := num_lower hs0 ht0 hu0 huε hsst htu hu1
  rw [le_div_iff₀ hRs0]
  have h4 : 0 < (1 - 2 * u) * (1 - 19 * t) := mul_pos (by linarith only [hu1]) (by linarith only [ht1])
  have h5 := (h2.trans hRg)
  rw [le_div_iff₀ h4] at h5
  refine le_trans (mul_le_mul_of_nonneg_right h3 hRs0.le) (le_trans (le_of_eq (by ring)) h5)

end

end DenseHost
