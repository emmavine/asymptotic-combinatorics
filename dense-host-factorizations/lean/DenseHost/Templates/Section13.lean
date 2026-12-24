module

public import DenseHost.Templates.Final
public import DenseHost.Blocks.FieldRemFinal
public import DenseHost.Reference.Conc
public import DenseHost.OpNorm
public import OneFactorizations.MeanExpansion.Main
public import OneFactorizations.Inclusion.Expansion
public import OneFactorizations.MeanBound.NormTail

@[expose] public section

/-!
# Lemma 13.2 from the shape of `Λ` (Section 4b), without porting the mean expansion

The mean of the Taylor polynomial over the `j`-regular graphs is, up to `o(1/N)`, a polynomial of degree at most `2`
in `y = (N-1)/j`. It is known for `y ∈ [1, 2)` (library), hence it is known for every bounded `y`.
-/

namespace DenseHost.Templates

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Reference
open scoped Classical Topology

noncomputable section

/-! ## Averages -/

lemma emu_sum {ι : Type*} (M j : ℕ) (S : Finset ι) (f : ι → SimpleGraph (Fin M) → ℝ) :
    Emu M j (fun H => ∑ i ∈ S, f i H) = ∑ i ∈ S, Emu M j (f i) := by
  unfold Emu; rw [sum_comm, sum_div]

lemma emu_mul (M j : ℕ) (c : ℝ) (f : SimpleGraph (Fin M) → ℝ) : Emu M j (fun H => c * f H) = c * Emu M j f := by
  unfold Emu; rw [← mul_sum, mul_div_assoc]

lemma emu_congr {M j : ℕ} {f g : SimpleGraph (Fin M) → ℝ} (h : ∀ H ∈ regs M j, f H = g H) :
    Emu M j f = Emu M j g := by
  unfold Emu; rw [sum_congr rfl h]

lemma emu_le {M j : ℕ} {f g : SimpleGraph (Fin M) → ℝ} (h : ∀ H ∈ regs M j, f H ≤ g H) :
    Emu M j f ≤ Emu M j g := by
  unfold Emu; exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma emu_abs (M j : ℕ) (f : SimpleGraph (Fin M) → ℝ) : |Emu M j f| ≤ Emu M j fun H => |f H| := by
  unfold Emu
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma emu_const {M j : ℕ} (h : (regs M j).Nonempty) (c : ℝ) : Emu M j (fun _ => c) = c := by
  have : ((regs M j).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
  unfold Emu; rw [sum_const, nsmul_eq_mul]; field_simp

lemma emu_sub (M j : ℕ) (f g : SimpleGraph (Fin M) → ℝ) :
    Emu M j (fun H => f H - g H) = Emu M j f - Emu M j g := by
  unfold Emu; rw [sum_sub_distrib, sub_div]

lemma emu_add (M j : ℕ) (f g : SimpleGraph (Fin M) → ℝ) :
    Emu M j (fun H => f H + g H) = Emu M j f + Emu M j g := by
  unfold Emu; rw [sum_add_distrib, add_div]

lemma regs_ne {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hjd : j ≤ dg n) : (regs (2 * n) j).Nonempty := by
  have h := zbar_pos hn (j := j) hj hjd
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  unfold zbar Emu at h
  rw [h0] at h
  simp at h

/-! ## Elementary limits -/

lemma tN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)

lemma ev_le_N (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ ((2 * n : ℕ) : ℝ) := tN.eventually_ge_atTop B

lemma ev_rpow_le {e : ℝ} (he : 0 < e) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, B * ((2 * n : ℕ) : ℝ) ^ (-e) ≤ η := by
  have h : Tendsto (fun n : ℕ => B * ((2 * n : ℕ) : ℝ) ^ (-e)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop he).comp tN).const_mul B
  exact h.eventually_le_const hη

lemma ev_div_le (B : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, B / ((2 * n : ℕ) : ℝ) ≤ η :=
  (tN.const_div_atTop B).eventually_le_const hη

/-! ## Norm of a random regular graph of dense degree -/

lemma centred_of_normBound {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hjd : j ≤ dg n) (H : SimpleGraph (Fin (2 * n)))
    (h : NormBound n j H) : opNorm (centred H j) ≤ 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) + 1 / (dg n : ℝ) := by
  set M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of fun u v => Ymat H (pdens n j) u v / (2 * n : ℕ) with hM
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hd1 : 1 ≤ dg n := hj.trans hjd
  have d0 : (0 : ℝ) < (dg n : ℝ) := by exact_mod_cast hd1
  have N0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hNd : ((2 * n : ℕ) : ℝ) = (dg n : ℝ) + 1 := by
    unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc0 : 0 ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have nM : opNorm M ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) := by
    refine (opNorm_le_iff M hc0).2 fun x => ?_
    exact h x
  have eM : centred H j = (((2 * n : ℕ) : ℝ) / (dg n : ℝ)) • M + (-(1 / (dg n : ℝ))) • DenseHost.proj (2 * n) := by
    ext u v
    have hpinv : (pdens n j)⁻¹ = (dg n : ℝ) / j := by rw [pdens, inv_div]
    simp only [hM, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, centred, adj, DenseHost.proj,
      smul_eq_mul, Ymat, hpinv]
    rw [hNd]
    have d1 : (dg n : ℝ) + 1 ≠ 0 := by positivity
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.irrefl, if_true, if_false]
      field_simp
      ring
    · by_cases hA : H.Adj u v
      · simp only [if_neg huv, if_pos hA]; field_simp; ring
      · simp only [if_neg huv, if_neg hA]; field_simp; ring
  have hN2 : ((2 * n : ℕ) : ℝ) / (dg n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ d0, hNd]
    have : (1 : ℝ) ≤ dg n := by exact_mod_cast hd1
    linarith
  rw [eM]
  refine (opNorm_add_le _ _).trans ?_
  rw [opNorm_smul, opNorm_smul, abs_neg, abs_of_nonneg (div_nonneg N0.le d0.le),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (dg n : ℝ))]
  refine add_le_add (mul_le_mul hN2 nM (opNorm_nonneg _) zero_le_two) ?_
  exact (mul_le_mul_of_nonneg_left (opNorm_proj_le (N := 2 * n)) (by positivity)).trans_eq (mul_one _)

/-! ## Subgraph counts at dense degree -/

/-- The value of `T_F` on typical regular graphs. -/
def tval (n : ℕ) {v : ℕ} (F : SimpleGraph (Fin v)) : ℝ :=
  ((2 * n).descFactorial v : ℝ) / ((2 * n - 1 : ℕ) : ℝ) ^ F.edgeFinset.card

lemma tval_bound {n v : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin v)) (hve : v ≤ F.edgeFinset.card) :
    0 ≤ tval n F ∧ tval n F ≤ 2 ^ F.edgeFinset.card := by
  have d0 : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - 1)
  refine ⟨div_nonneg (Nat.cast_nonneg _) (pow_nonneg d0.le _), ?_⟩
  unfold tval
  rw [div_le_iff₀ (pow_pos d0 _), ← mul_pow]
  have h1 : (2 * n).descFactorial v ≤ (2 * (2 * n - 1)) ^ F.edgeFinset.card :=
    (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) v).trans
      (Nat.pow_le_pow_right (by omega) hve))
  exact_mod_cast h1

/-- The product of the counts has the expected mean. -/
lemma mean_prod {c1 : ℝ} (hc1 : 0 < c1) (hc11 : c1 ≤ 1) {ι : Type*} [Fintype ι] (v : ι → ℕ)
    (F : ∀ i, SimpleGraph (Fin (v i))) (hF : ∀ i, (F i).Connected) (hve : ∀ i, v i ≤ (F i).edgeFinset.card)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, c1 * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      |Emu (2 * n) j (fun H => ∏ i, Tm (F i) j H) - ∏ i, tval n (F i)| ≤ η := by
  set B : ℝ := c1⁻¹ + ∑ i, 2 ^ (F i).edgeFinset.card with hB
  have hB0 : 0 ≤ B := add_nonneg (inv_nonneg.2 hc1.le) (sum_nonneg fun _ _ => by positivity)
  have htB : ∀ i, (2 : ℝ) ^ (F i).edgeFinset.card ≤ B := fun i => by
    rw [hB]
    exact (single_le_sum (f := fun i => (2 : ℝ) ^ (F i).edgeFinset.card) (fun _ _ => by positivity)
      (mem_univ i)).trans (le_add_of_nonneg_left (inv_nonneg.2 hc1.le))
  obtain ⟨K, hK0, hK⟩ := prod_sub_le (univ : Finset ι) hB0
  obtain ⟨η1, hη1def⟩ : ∃ x : ℝ, x = η / 2 / (K + 1) := ⟨_, rfl⟩
  have hη1 : 0 < η1 := by rw [hη1def]; positivity
  obtain ⟨CT, hCT⟩ := MeanBound.normTailRegular 1
  obtain ⟨a, hadef⟩ : ∃ a : ι → ℝ, a = fun i => (F i).edgeFinset.card * c1⁻¹ ^ (F i).edgeFinset.card := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ι → ℝ, b = fun i => (v i : ℝ) ^ 2 * c1⁻¹ ^ 2 +
      (2 ^ (F i).edgeFinset.card * ((v i : ℝ) ^ 2 + v i + 1) + 1) := ⟨_, rfl⟩
  have ha0 : ∀ i, 0 ≤ a i := fun i => by rw [hadef]; positivity
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ i, b i / ((2 * n : ℕ) : ℝ) ≤ η1 / 2 :=
    eventually_all.2 fun i => ev_div_le _ (half_pos hη1)
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ i,
      a i * 2 * (c1 ^ (-(1 / 3 : ℝ)) * ((2 * n : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ≤ η1 / 4 := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [ev_rpow_le (show (0 : ℝ) < 1 / 3 by norm_num) (a i * 2 * c1 ^ (-(1 / 3 : ℝ)))
      (show 0 < η1 / 4 by positivity)] with n hn
    rwa [← mul_assoc]
  have h3 : ∀ᶠ n : ℕ in atTop, ∀ i, a i * 2 / ((2 * n : ℕ) : ℝ) ≤ η1 / 4 :=
    eventually_all.2 fun i => ev_div_le _ (by positivity)
  have h4 : ∀ᶠ n : ℕ in atTop, 2 * B ^ (Fintype.card ι) * |CT| / ((2 * n : ℕ) : ℝ) ≤ η / 2 :=
    ev_div_le _ (half_pos hη)
  have h5 : ∀ᶠ n : ℕ in atTop, c1⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (1 - 1 / 200 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 200)).comp tN).eventually_ge_atTop _
  filter_upwards [hCT, h1, h2, h3, h4, h5, eventually_ge_atTop 2] with n hCTn h1n h2n h3n h4n h5n hn j hj hjd
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  have j0 : (0 : ℝ) < j := lt_of_lt_of_le (mul_pos hc1 N0) hj
  have j1 : 1 ≤ j := by exact_mod_cast j0
  have jN : j ≤ 2 * n := by unfold dg at hjd; omega
  have hbs : bsize n ≤ j := by
    have h6 : N ^ (1 / 200 : ℝ) ≤ c1 * N := by
      have h7 : N ^ (1 - 1 / 200 : ℝ) * N ^ (1 / 200 : ℝ) = N := by
        rw [← Real.rpow_add N0]; norm_num
      have h8 := mul_le_mul_of_nonneg_right h5n (Real.rpow_nonneg N0.le (1 / 200))
      rw [h7] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 hc1.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc1.ne', one_mul] at h9
    have h10 : (bsize n : ℝ) ≤ j := by
      refine le_trans ?_ (h6.trans hj)
      unfold bsize
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact_mod_cast h10
  have hne := regs_ne (n := n) (j := j) (by omega) j1 hjd
  have htv : ∀ i, |tval n (F i)| ≤ B := fun i => by
    have := tval_bound (n := n) (by omega) (F i) (hve i)
    rw [abs_of_nonneg this.1]; exact this.2.trans (htB i)
  have hbd : ∀ H ∈ regs (2 * n) j, ∀ i, |Tm (F i) j H| ≤ B := by
    intro H hH i
    have hreg : IsRegular H j := by
      unfold regs at hH; exact (mem_filter.1 hH).2
    have h0 : 0 ≤ Tm (F i) j H := by
      unfold Tm inj; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg j0.le _)
    rw [abs_of_nonneg h0]
    refine (embs_div_le (hF i) (hve i) H hreg hc1 (by omega) hj).trans ?_
    rw [hB]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hmain : ∀ H ∈ regs (2 * n) j, |∏ i, Tm (F i) j H - ∏ i, tval n (F i)| ≤
      K * η1 + 2 * B ^ (Fintype.card ι) * (if NormBound n j H then 0 else 1) := by
    intro H hH
    by_cases hnb : NormBound n j H
    · rw [if_pos hnb, mul_zero, add_zero]
      refine hK _ _ η1 hη1.le (hbd H hH) htv fun i => ?_
      have hreg : IsRegular H j := by
        unfold regs at hH; exact (mem_filter.1 hH).2
      have hτ := centred_of_normBound (by omega) j1 hjd H hnb
      have hm := motif_count (g := j) (c1 := c1) hc1 hc11 (F i) (hF i) (hve i) H hreg (by omega) hj jN hτ
      refine (le_of_eq ?_).trans (hm.trans ?_)
      · rfl
      have hj13 : (j : ℝ) ^ (-(1 / 3 : ℝ)) ≤ c1 ^ (-(1 / 3 : ℝ)) * N ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.mul_rpow hc1.le N0.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc1 N0) hj (by norm_num)
      have hdg : 1 / (dg n : ℝ) ≤ 2 / N := by
        have e1 : N = (dg n : ℝ) + 1 := by
          rw [hN]; unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have d1 : (1 : ℝ) ≤ dg n := by exact_mod_cast (show 1 ≤ dg n by unfold dg; omega)
        rw [div_le_div_iff₀ (by linarith) N0, e1]; linarith
      have e2 : a i = (F i).edgeFinset.card * c1⁻¹ ^ (F i).edgeFinset.card := by rw [hadef]
      have e3 : b i = (v i : ℝ) ^ 2 * c1⁻¹ ^ 2 +
          (2 ^ (F i).edgeFinset.card * ((v i : ℝ) ^ 2 + v i + 1) + 1) := by rw [hbdef]
      rw [← e2, ← e3]
      have h6 : a i * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) + 1 / (dg n : ℝ)) ≤
          a i * 2 * (c1 ^ (-(1 / 3 : ℝ)) * N ^ (-(1 / 3 : ℝ))) + a i * 2 / N := by
        have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hj13 zero_le_two) hdg) (ha0 i)
        refine this.trans_eq ?_
        ring
      linarith [h1n i, h2n i, h3n i]
    · rw [if_neg hnb, mul_one]
      have hb1 : |∏ i, Tm (F i) j H| ≤ B ^ (Fintype.card ι) := by
        rw [← card_univ]; exact abs_prod_le' _ _ (hbd H hH)
      have hb2 : |∏ i, tval n (F i)| ≤ B ^ (Fintype.card ι) := by
        rw [← card_univ]; exact abs_prod_le' _ _ htv
      have := abs_sub (∏ i, Tm (F i) j H) (∏ i, tval n (F i))
      have : 0 ≤ K * η1 := mul_nonneg hK0 hη1.le
      linarith
  have e0 : Emu (2 * n) j (fun H => ∏ i, Tm (F i) j H) - ∏ i, tval n (F i) =
      Emu (2 * n) j (fun H => ∏ i, Tm (F i) j H - ∏ i, tval n (F i)) := by
    rw [emu_sub, emu_const hne]
  rw [e0]
  refine (emu_abs _ _ _).trans ((emu_le hmain).trans ?_)
  rw [emu_add, emu_const hne, emu_mul]
  have htail := hCTn j hbs hjd
  rw [pow_one] at htail
  have htail' : Emu (2 * n) j (fun G => if NormBound n j G then 0 else 1) ≤ |CT| * N⁻¹ :=
    htail.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 N0.le))
  have h6 := mul_le_mul_of_nonneg_left htail' (show 0 ≤ 2 * B ^ (Fintype.card ι) by positivity)
  have h7 : 2 * B ^ (Fintype.card ι) * (|CT| * N⁻¹) = 2 * B ^ (Fintype.card ι) * |CT| / N := by ring
  have h8 : K * η1 ≤ η / 2 := by
    rw [hη1def]
    have : K * (η / 2 / (K + 1)) = η / 2 * (K / (K + 1)) := by ring
    rw [this]
    refine mul_le_of_le_one_right (half_pos hη).le ((div_le_one (by positivity)).2 (by linarith))
  linarith [h4n]

/-- One count, to the precision `o(1/N)`: the inclusion expansion. -/
lemma mean_one {c1 : ℝ} (hc1 : 0 < c1) {v : ℕ} (F : SimpleGraph (Fin v)) (hve : v ≤ F.edgeFinset.card)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, c1 * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      |Emu (2 * n) j (fun H => Tm F j H) - tval n F * (1 - iota F * (1 / j - 1 / dg n))| ≤
        η / ((2 * n : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := Inclusion.inclusionExpansion v F
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ^ F.edgeFinset.card * |C| * c1⁻¹ ^ 2 / ((2 * n : ℕ) : ℝ) ≤ η / 2 :=
    ev_div_le _ (half_pos hη)
  have h3 : ∀ᶠ n : ℕ in atTop, 2 ^ F.edgeFinset.card * |C| * ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η / 2 :=
    ev_rpow_le (by norm_num) _ (half_pos hη)
  have h5 : ∀ᶠ n : ℕ in atTop, c1⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (1 - 1 / 200 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 200)).comp tN).eventually_ge_atTop _
  filter_upwards [hC, h2, h3, h5, eventually_ge_atTop 2] with n hCn h2n h3n h5n hn j hj hjd
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  have j0 : (0 : ℝ) < j := lt_of_lt_of_le (mul_pos hc1 N0) hj
  have j1 : 1 ≤ j := by exact_mod_cast j0
  have d0 : (0 : ℝ) < (dg n : ℝ) := by exact_mod_cast (show 0 < dg n by unfold dg; omega)
  have hbs : bsize n ≤ j := by
    have h6 : N ^ (1 / 200 : ℝ) ≤ c1 * N := by
      have h7 : N ^ (1 - 1 / 200 : ℝ) * N ^ (1 / 200 : ℝ) = N := by
        rw [← Real.rpow_add N0]; norm_num
      have h8 := mul_le_mul_of_nonneg_right h5n (Real.rpow_nonneg N0.le (1 / 200))
      rw [h7] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 hc1.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc1.ne', one_mul] at h9
    have h10 : (bsize n : ℝ) ≤ j := by
      refine le_trans ?_ (h6.trans hj)
      unfold bsize
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact_mod_cast h10
  set p := pdens n j with hp
  have p0 : 0 < p := by rw [hp]; exact div_pos j0 d0
  set t := 1 - iota F * (1 / j - 1 / dg n) with ht
  set E := C * (((j : ℝ) ^ 2)⁻¹ + N ^ (-(3 / 2 : ℝ))) with hE
  set e := F.edgeFinset.card with he
  have hsum : Emu (2 * n) j (fun H => Tm F j H) =
      (∑ φ : Fin v ↪ Fin (2 * n), Emu (2 * n) j (fun G => if F.map φ ≤ G then 1 else 0)) / (j : ℝ) ^ e := by
    have : (fun H : SimpleGraph (Fin (2 * n)) => Tm F j H) = fun H => ((j : ℝ) ^ e)⁻¹ *
        ∑ φ : Fin v ↪ Fin (2 * n), (if F.map φ ≤ H then (1 : ℝ) else 0) := by
      funext H
      unfold Tm inj
      rw [sum_boole, div_eq_inv_mul]
    rw [this, emu_mul, emu_sum, div_eq_inv_mul]
  have hcard : (Fintype.card (Fin v ↪ Fin (2 * n)) : ℝ) = ((2 * n).descFactorial v : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hdg : ((2 * n - 1 : ℕ) : ℝ) = (dg n : ℝ) := rfl
  have hpj : p ^ e / (j : ℝ) ^ e = 1 / (dg n : ℝ) ^ e := by
    rw [hp, pdens, div_pow]; field_simp
  have hmain : Emu (2 * n) j (fun H => Tm F j H) - tval n F * t =
      (∑ φ : Fin v ↪ Fin (2 * n), (Emu (2 * n) j (fun G => if F.map φ ≤ G then 1 else 0) / p ^ e - t)) *
        (1 / (dg n : ℝ) ^ e) := by
    rw [hsum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, ← sum_div, ← hpj]
    unfold tval
    rw [hdg, ← he]
    have h1 : (p ^ e) ≠ 0 := (pow_pos p0 _).ne'
    have h4 : ((2 * n).descFactorial v : ℝ) / (dg n : ℝ) ^ e =
        ((2 * n).descFactorial v : ℝ) * (p ^ e / (j : ℝ) ^ e) := by rw [hpj]; ring
    rw [h4]
    field_simp
  have hbound : |∑ φ : Fin v ↪ Fin (2 * n), (Emu (2 * n) j (fun G => if F.map φ ≤ G then 1 else 0) / p ^ e - t)| ≤
      ((2 * n).descFactorial v : ℝ) * E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hcard, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun φ _ => hCn j hbs hjd φ
  rw [hmain, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (dg n : ℝ) ^ e)]
  refine (mul_le_mul_of_nonneg_right hbound (by positivity)).trans ?_
  have htv := tval_bound (n := n) (by omega) F hve
  have e1 : ((2 * n).descFactorial v : ℝ) * E * (1 / (dg n : ℝ) ^ e) = tval n F * E := by
    unfold tval; rw [hdg, ← he]; ring
  rw [e1]
  have hE' : E ≤ |C| * (c1⁻¹ ^ 2 / N ^ 2 + N ^ (-(1 / 2 : ℝ)) / N) := by
    have h6 : ((j : ℝ) ^ 2)⁻¹ ≤ c1⁻¹ ^ 2 / N ^ 2 := by
      have h7 : (c1 * N) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (mul_pos hc1 N0).le hj 2
      refine (inv_anti₀ (pow_pos (mul_pos hc1 N0) 2) h7).trans_eq ?_
      rw [mul_pow, mul_inv, inv_pow, div_eq_mul_inv]
    have h8 : N ^ (-(3 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) / N := by
      rw [eq_div_iff N0.ne']
      conv_lhs => arg 2; rw [← Real.rpow_one N]
      rw [← Real.rpow_add N0]; norm_num
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg (by positivity)
      (Real.rpow_nonneg N0.le _))).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact add_le_add h6 h8.le
  refine (mul_le_mul_of_nonneg_left (le_refl E) htv.1).trans ?_
  have h9 : tval n F * E ≤ 2 ^ e * (|C| * (c1⁻¹ ^ 2 / N ^ 2 + N ^ (-(1 / 2 : ℝ)) / N)) := by
    refine (mul_le_mul_of_nonneg_left hE' htv.1).trans (mul_le_mul_of_nonneg_right htv.2 ?_)
    exact mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg N0.le _) N0.le))
  refine h9.trans ?_
  have e2 : 2 ^ e * (|C| * (c1⁻¹ ^ 2 / N ^ 2 + N ^ (-(1 / 2 : ℝ)) / N)) =
      (2 ^ e * |C| * c1⁻¹ ^ 2 / N + 2 ^ e * |C| * N ^ (-(1 / 2 : ℝ))) / N := by ring
  rw [e2]
  exact div_le_div_of_nonneg_right (by linarith) N0.le

end

end DenseHost.Templates
