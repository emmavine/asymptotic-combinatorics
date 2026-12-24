module

public import DenseHost.Norm.Moment
public import DenseHost.Hosts
public import DenseHost.Reference.HomCount

@[expose] public section

/-!
# The beginning of the process: `G` minus at most `2b` matchings

Such a graph has a small norm and its motif counts are those of the reference, up to `O(N^(-δ))`.
-/

namespace DenseHost

open Finset Filter Matrix OneFactorizations OneFactorizations.Sequential DenseHost.Reference DenseHost.Exceptional
  DenseHost.Motifs
open scoped Classical Topology

noncomputable section

/-- The value of the normalised count of a motif in `K_N`. -/
def Dk {L : ℕ} (N : ℕ) (F : Motif L) : ℝ :=
  (N.descFactorial F.1.1.val : ℝ) / ((N - 1 : ℕ) : ℝ) ^ F.1.2.edgeFinset.card

/-- A bound for the difference between a count in a host and the value in `K_N`. -/
lemma count_near (L : ℕ) {c τc : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hτc : 0 ≤ τc) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N g : ℕ) (G : SimpleGraph (Fin N)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 2 ≤ N → IsRegular G g →
      c * N ≤ g → g ≤ N → opNorm (centred G g) ≤ τc * (N : ℝ) ^ (-δ) →
        ∀ F : Motif L, |inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card - Dk N F| ≤ M * (N : ℝ) ^ (-δ) := by
  obtain ⟨C, hC⟩ : ∃ C : Motif L → ℝ, C = fun F => F.1.2.edgeFinset.card * c⁻¹ ^ F.1.2.edgeFinset.card * τc +
      ((F.1.1.val : ℝ) ^ 2 * c⁻¹ ^ 2 + (2 ^ F.1.2.edgeFinset.card * ((F.1.1.val : ℝ) ^ 2 + F.1.1.val + 1) + 1)) :=
    ⟨_, rfl⟩
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hC0 : ∀ F, 0 ≤ C F := fun F => by rw [hC]; positivity
  refine ⟨∑ F, C F, sum_nonneg fun F _ => hC0 F, fun N g G δ hδ hδ1 hN hG hg hgN hτ F => ?_⟩
  have hF : F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := ⟨F.2.1, v_le_edges F.2.1 F.2.2.1⟩
  have h := motif_count hc hc1 F.1.2 hF.1 hF.2 G hG hN hg hgN hτ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNδ : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-δ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  unfold Dk
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (single_le_sum (fun F _ => hC0 F) (mem_univ F))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  rw [hC]
  dsimp only
  rw [add_mul, div_eq_mul_one_div]
  refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hNδ ?_)
  positivity

/-- The norm of a `(g - m)`-factor, `m ≤ b` small. -/
lemma begin_norm {N g m : ℕ} {G H : SimpleGraph (Fin N)} {c δ : ℝ} (hc : 0 < c) (hN : 0 < N) (hG : IsRegular G g)
    (hH : H ∈ factors G (g - m)) (hm : m ≤ g) (hg : 0 < g) (hgN : g ≤ N) (hh : c * N ≤ ((g - m : ℕ) : ℝ))
    (hmN : (m : ℝ) ≤ (N : ℝ) ^ (1 - δ)) (hτ : opNorm (centred G g) ≤ (N : ℝ) ^ (-δ)) :
    opNorm (centred H (g - m)) ≤ 5 / c * (N : ℝ) ^ (-δ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hH' := mem_factors.1 hH
  have hHr : IsRegular H (g - m) := isRegular_iff.2 hH'.1
  have hh0 : (0 : ℝ) < ((g - m : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hc hNr) hh
  have hh0' : 0 < g - m := by exact_mod_cast hh0
  have hgh : (g : ℝ) / (g - m : ℕ) ≤ 1 / c := by
    rw [div_le_div_iff₀ hh0 hc]
    have h1 : (g : ℝ) ≤ N := by exact_mod_cast hgN
    have h2 := mul_le_mul_of_nonneg_right h1 hc.le
    linarith
  have hNδ : 0 ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg hNr.le _
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have e : H = G := eq_of_le_of_regular (isRegular_iff.1 hG) (by simpa using hH'.1) hH'.2
    rw [e, Nat.sub_zero]
    refine hτ.trans (le_mul_of_one_le_left hNδ ?_)
    rw [one_le_div hc]
    have h1 : c * N ≤ N := by
      refine hh.trans ?_
      exact_mod_cast (show g - 0 ≤ N by omega)
    have h2 : c * N ≤ 1 * N := by rwa [one_mul]
    linarith [le_of_mul_le_mul_right h2 hNr]
  obtain ⟨R, hR⟩ : ∃ R, R = G \ H := ⟨_, rfl⟩
  have hRr : IsRegular R m := by
    have h := deg_sdiff hG hHr hH'.2
    rw [hR]
    rwa [show g - (g - m) = m by omega] at h
  have hRle : R ≤ G := hR ▸ sdiff_le
  have hHR : H = G \ R := by rw [hR, sdiff_sdiff_right_self, inf_eq_right.2 hH'.2]
  have h := norm_sdiff G R hRle (i := m) (h := g - m) hm hg hh0' rfl h0
  rw [← hHR] at h
  refine h.trans ?_
  have hR2 : opNorm (centred R m) ≤ 2 := by
    have e : centred R m = (m : ℝ)⁻¹ • DenseHost.adj R + -(of fun _ _ : Fin N => (N : ℝ)⁻¹) := by
      ext u w
      simp only [centred, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, one_div]
      ring
    rw [e]
    refine (opNorm_add_le _ _).trans ?_
    rw [opNorm_neg, opNorm_smul, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (opNorm_adj_le hRr) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) m))
    rw [inv_mul_cancel₀ (by positivity)] at h1
    linarith [opNorm_J N]
  have p1 : (g : ℝ) / (g - m : ℕ) * opNorm (centred G g) ≤ 1 / c * (N : ℝ) ^ (-δ) :=
    mul_le_mul hgh hτ (opNorm_nonneg _) (by positivity)
  have p2 : (m : ℝ) / (g - m : ℕ) * opNorm (centred R m) ≤ 4 / c * (N : ℝ) ^ (-δ) := by
    have q1 : (m : ℝ) / (g - m : ℕ) ≤ (N : ℝ) ^ (1 - δ) / (c * N) :=
      div_le_div₀ (Real.rpow_nonneg hNr.le _) hmN (mul_pos hc hNr) hh
    have q2 : (N : ℝ) ^ (1 - δ) / (c * N) = 1 / c * (N : ℝ) ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hNr, Real.rpow_one]; field_simp
    refine (mul_le_mul (q1.trans q2.le) hR2 (opNorm_nonneg _) (mul_nonneg (by positivity) hNδ)).trans ?_
    have e : 1 / c * (N : ℝ) ^ (-δ) * 2 = 2 / c * (N : ℝ) ^ (-δ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc.le) hNδ
  refine (add_le_add p1 p2).trans_eq ?_
  ring

/-- `Δ(H) = O(N^(-δ))` at the beginning of the process. -/
lemma begin_dev (L : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N g m : ℕ) (G H : SimpleGraph (Fin N)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 2 ≤ N → IsRegular G g →
      H ∈ factors G (g - m) → m ≤ g → g ≤ N → c * N ≤ ((g - m : ℕ) : ℝ) → (m : ℝ) ≤ (N : ℝ) ^ (1 - δ) →
        opNorm (centred G g) ≤ (N : ℝ) ^ (-δ) → Dev L G g (g - m) H ≤ C * (N : ℝ) ^ (-δ) := by
  obtain ⟨M1, hM1, h1⟩ := count_near L (τc := 1) hc hc1 zero_le_one
  obtain ⟨M2, hM2, h2⟩ := count_near L (τc := 5 / c) hc hc1 (by positivity)
  have hio : ∀ F : Motif L, 0 ≤ iota F.1.2 := fun F => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  refine ⟨∑ F : Motif L, (M2 + M1 + c⁻¹ * iota F.1.2 * c⁻¹), sum_nonneg fun F _ => ?_,
    fun N g m G H δ hδ hδ1 hN hG hH hm hgN hh hmN hτ => ?_⟩
  · exact add_nonneg (add_nonneg hM2 hM1) (mul_nonneg (mul_nonneg hci (hio F)) hci)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh0 : (0 : ℝ) < ((g - m : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hc hNr) hh
  have hh0' : 0 < g - m := by exact_mod_cast hh0
  have hg : 0 < g := by omega
  have hHr : IsRegular H (g - m) := isRegular_iff.2 (mem_factors.1 hH).1
  have hcg : c * N ≤ (g : ℝ) := hh.trans (by exact_mod_cast Nat.sub_le _ _)
  have hHn := begin_norm hc (by omega) hG hH hm hg hgN hh hmN hτ
  unfold Dev
  rw [sum_mul]
  refine sum_le_sum fun F _ => ?_
  have a := h2 N (g - m) H δ hδ hδ1 hN hHr hh (by omega) hHn F
  have b := h1 N g G δ hδ hδ1 hN hG hcg hgN (by rwa [one_mul]) F
  have hF : F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := ⟨F.2.1, v_le_edges F.2.1 F.2.2.1⟩
  have hα1 := embs_div_le hF.1 hF.2 G hG hc (by omega) hcg
  have hα0 : 0 ≤ inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card := by unfold inj; positivity
  have hcorr : |inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card * (iota F.1.2 * (1 / ((g - m : ℕ) : ℝ) - 1 / g))| ≤
      c⁻¹ * iota F.1.2 * c⁻¹ * (N : ℝ) ^ (-δ) := by
    have p1 : (0 : ℝ) ≤ 1 / ((g - m : ℕ) : ℝ) - 1 / g :=
      sub_nonneg.2 (one_div_le_one_div_of_le hh0 (by exact_mod_cast Nat.sub_le _ _))
    have p2 : 1 / ((g - m : ℕ) : ℝ) - 1 / g ≤ c⁻¹ * (N : ℝ) ^ (-δ) := by
      have q1 : 1 / ((g - m : ℕ) : ℝ) ≤ 1 / (c * N) := one_div_le_one_div_of_le (mul_pos hc hNr) hh
      have q2 : 1 / (c * N) = c⁻¹ * (N : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div, mul_inv]
      have q3 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have q4 : (0 : ℝ) ≤ 1 / g := by positivity
      have q5 := mul_le_mul_of_nonneg_left q3 hci
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (hio F), abs_of_nonneg p1]
    refine (mul_le_mul hα1 (mul_le_mul_of_nonneg_left p2 (hio F)) (mul_nonneg (hio F) p1) hci).trans_eq ?_
    ring
  have e : Tm F.1.2 (g - m) H - tref F.1.2 G g (g - m) =
      (inj F.1.2 H / ((g - m : ℕ) : ℝ) ^ F.1.2.edgeFinset.card - Dk N F) -
        (inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card - Dk N F) +
        inj F.1.2 G / (g : ℝ) ^ F.1.2.edgeFinset.card * (iota F.1.2 * (1 / ((g - m : ℕ) : ℝ) - 1 / g)) := by
    unfold Tm tref; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add a b) hcorr).trans_eq ?_
  ring

end

end DenseHost
