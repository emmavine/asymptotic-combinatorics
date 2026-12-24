module

public import HamiltonDecompositions.Consistency
public import TwoFactorizations.ComparisonTaylor

/-!
# The comparison of the Taylor polynomials

The colour computation of the project `twoFactorizations` (`Cmp.per_graph`) holds for every two-factorization, hence for
every Hamilton decomposition: only the last step, which contains the polynomial `Λ_G`, is repeated.
-/

@[expose] public section

namespace HamiltonDecompositions.Cmp

open Finset Filter
open OneFactorizations (regs Emu Word)
open OneFactorizations.Sequential (inj Cyc sum_inv_sq)
open TwoFactorizations (unionOn union avgSub bsize Admissible Xw unionOn_mem_regs tendsto_bsize mul_bsize_le
  pdens)
open TwoFactorizations.Cmp (Uw per_graph Xw_nonneg)
open scoped Classical Topology

noncomputable section

/-- The comparison of the two averages of the Taylor polynomial. -/
def TaylorComparison : Prop :=
  ∀ L : ℕ, ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, Admissible w) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ T ∈ facts (2 * n + 1) n,
      ∑ j ∈ Ioc (bsize n) n,
          (avgSub j T (Ptaylor L n j) - Emu (2 * n + 1) (2 * j) (Ptaylor L n j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w T

theorem taylorComparison (inc : TwoFactorizations.InclusionExpansion) (tpl : Templates) : TaylorComparison := by
  intro L
  obtain ⟨K, v, F, hcyc, hF, C0, hC⟩ := tpl L
  have γ : ∀ i, Cyc (F i) := fun i => Classical.choice (hcyc i)
  have hpg := fun i => per_graph (F i) (γ i) (hF i) inc (le_max_right C0 0)
  choose D hD0 hD using hpg
  set U : Finset Word := univ.biUnion fun i => Uw (F i) (γ i) with hU
  set C : ℝ := ∑ i, D i with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => hD0 i
  refine ⟨U, C, ?_, hC0, ?_⟩
  · intro w hw
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hw
    exact (mem_filter.1 hi).2
  intro ε hε
  have hN : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hsmall : Tendsto (fun n => C / (bsize n : ℝ) + C * ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C / (bsize n : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp tendsto_bsize).const_div_atTop _
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hN).const_mul C
    simpa using h1.add h2
  filter_upwards [hC, eventually_all.2 hD, hsmall.eventually_le_const hε,
    tendsto_bsize.eventually_ge_atTop 1, mul_bsize_le 1] with n hn hDn hsm hb hbn
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  have hT' := facts_sub hT
  set b := bsize n with hbdef
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNdef
  set X : ℝ := ∑ w ∈ U, Xw w T with hX
  have hX0 : 0 ≤ X := sum_nonneg fun w _ => Xw_nonneg _ _
  have hbd : b ≤ n := by omega
  have hN0 : (0 : ℝ) < N := by positivity
  have hstep : ∀ j ∈ Ioc b n,
      avgSub j T (Ptaylor L n j) - Emu (2 * n + 1) (2 * j) (Ptaylor L n j) ≤
        C * (((j : ℝ) ^ 2)⁻¹ * (1 + X) + N ^ (-(3 / 2 : ℝ))) := by
    intro j hj
    rw [mem_Ioc] at hj
    obtain ⟨κ, c, hc, hP⟩ := hn j hj.1.le hj.2
    have hcard : (0 : ℝ) < (powersetCard j (univ : Finset (Fin n))).card := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hj.2
    have hR : (0 : ℝ) < (regs (2 * n + 1) (2 * j)).card := by exact_mod_cast card_pos.2 (regs_nonempty hj.2)
    have h1 : avgSub j T (Ptaylor L n j) = κ + ∑ i, c i * avgSub j T (inj (F i)) := by
      have h : ∀ S ∈ powersetCard j (univ : Finset (Fin n)),
          Ptaylor L n j (unionOn T S) = κ + ∑ i, c i * inj (F i) (unionOn T S) := fun S hS => by
        refine hP _ ?_
        have := unionOn_mem_regs hTp.two S
        rwa [(mem_powersetCard.1 hS).2] at this
      unfold avgSub
      rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hcard.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have h2 : Emu (2 * n + 1) (2 * j) (Ptaylor L n j) = κ + ∑ i, c i * Emu (2 * n + 1) (2 * j) (inj (F i)) := by
      unfold Emu
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hR.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib, hCdef, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hci : |c i| * N ^ Nat.card (F i).ConnectedComponent * ((2 * j : ℕ) : ℝ) ^ (F i).edgeFinset.card
        ≤ max C0 0 * N :=
      (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le)
    have h3 := hDn i j hj.1.le hj.2 T hT' (c i) hci
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) le_rfl) (hD0 i))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => Xw_nonneg _ _
    exact subset_biUnion_of_mem (fun i => Uw (F i) (γ i)) (mem_univ i)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h4 := sum_inv_sq (b := b) (d := n) (by omega) hbd
  have h5 : ((n - b : ℕ) : ℝ) * N ^ (-(3 / 2 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := by
    have h6 : ((n - b : ℕ) : ℝ) ≤ N := by
      rw [hNdef]; exact_mod_cast (by omega : n - b ≤ 2 * n + 1)
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]; norm_num
  have h7 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + X)) h5) hC0
  refine h7.trans ?_
  have e1 : C * ((b : ℝ)⁻¹ * (1 + X) + N ^ (-(1 / 2 : ℝ)))
      = (C / (b : ℝ) + C * N ^ (-(1 / 2 : ℝ))) + C / b * X := by ring
  rw [e1]
  exact add_le_add hsm le_rfl

end

end HamiltonDecompositions.Cmp
