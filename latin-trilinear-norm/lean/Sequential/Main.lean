module

public import Sequential.Statement
public import OneFactorizations.Final

/-!
# Proofs of the statements

The relative entropy of the first `d - b` rounds tends to zero: it is a step (`col_equiv_product`) of the proof of the
asymptotic number of one-factorizations (folder `OneFactorizations/`). The rest is Pinsker's inequality and a marginalisation.
-/

@[expose] public section


namespace Sequential

open Filter Finset Equiv OneFactorizations
open scoped Classical Topology

noncomputable section

variable {N k m t : ℕ}

/-! ## The dictionary -/

lemma isSchedule_iff (σ : Fin k → Perm (Fin N)) : IsSchedule σ ↔ OneFactorizations.IsPartial σ :=
  ⟨fun h => ⟨h.1, fun i j hij => h.2 i j hij⟩, fun h => ⟨h.1, fun i j hij => h.2 hij⟩⟩

lemma uniformLaw_aux (M : ℕ) (h : M = k + m) (hM : M = N - 1) (σ : Fin k → Perm (Fin N)) :
    Nat.card {F : Fin M → Perm (Fin N) // ((∀ i, Sequential.IsMatching (F i)) ∧
        ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v) ∧ ∀ i : Fin k, ∃ j : Fin M, (j : ℕ) = i ∧ F j = σ i}
      = (compl σ m).card := by
  subst h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e : (univ.filter fun F : Fin (k + m) → Perm (Fin N) => ((∀ i, Sequential.IsMatching (F i)) ∧
      ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v) ∧ ∀ i : Fin k, ∃ j : Fin (k + m), (j : ℕ) = i ∧ F j = σ i)
        = (facts N (k + m)).filter fun F => F ∘ Fin.castAdd m = σ := by
    ext F
    simp only [facts, mem_filter, mem_univ, true_and]
    have key : ∀ (L : ℕ) (hL : L = N - 1) (G : Fin L → Perm (Fin N)),
        ((∀ i, Sequential.IsMatching (G i)) ∧ ∀ u v : Fin N, u ≠ v → ∃! i, G i u = v)
          ↔ OneFactorizations.IsPartial G := by
      intro L hL G
      subst hL
      exact OneFactorizations.isOneFactorization_iff G
    rw [key _ hM F]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      funext i
      obtain ⟨j, hj, e⟩ := h i
      have : j = Fin.castAdd m i := Fin.ext (by simpa using hj)
      rw [Function.comp_apply, ← this, e]
    · intro h i
      exact ⟨Fin.castAdd m i, by simp, congrFun h i⟩
  rw [e, card_filter]
  have h1 := sum_compl (k := k) (m := m) (N := N) (fun F => if F ∘ Fin.castAdd m = σ then (1 : ℝ) else 0)
  have h2 : ∀ σ' : Fin k → Perm (Fin N), ∀ τ : Fin m → Perm (Fin N), Fin.append σ' τ ∘ Fin.castAdd m = σ' :=
    fun σ' τ => funext fun i => by simp
  simp only [h2, sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_ite_eq' univ σ, if_pos (mem_univ _), sum_boole] at h1
  rw [sum_boole]
  exact_mod_cast h1.symm

lemma uniformLaw_eq (h : k + m = N - 1) (σ : Fin k → Perm (Fin N)) : uniformLaw N k σ = pStar σ := by
  rw [pStar_eq h, uniformLaw, card_facts_top]
  congr 1
  exact_mod_cast uniformLaw_aux (N - 1) h.symm rfl σ

lemma available_eq {σ : Fin k → Perm (Fin N)} (hσ : OneFactorizations.IsPartial σ) (i : Fin k) :
    available σ i = Z (rem (pre σ i)) := by
  unfold available Z
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext τ
  simp only [matchings, mem_filter, mem_univ, true_and]
  refine and_congr_right fun hτ => ?_
  simp only [rem_adj (isPartial_pre hσ i)]
  constructor
  · intro h v
    refine ⟨(hτ.1 v).symm, fun j e => ?_⟩
    exact h (Fin.castLE i.isLt.le j) (Fin.mk_lt_of_lt_val j.isLt) v e.symm
  · intro h j hj v e
    exact (h v).2 ⟨j.val, hj⟩ e.symm

lemma seqLaw_eq (σ : Fin k → Perm (Fin N)) : seqLaw N k σ = qW σ := by
  unfold seqLaw qW
  by_cases h : IsSchedule σ
  · have h' := (isSchedule_iff σ).1 h
    rw [if_pos h, if_pos h']
    exact prod_congr rfl fun i _ => by rw [available_eq h']
  · rw [if_neg h, if_neg (fun h' => h ((isSchedule_iff σ).2 h'))]

/-! ## Pinsker -/

lemma pinsker {α : Type*} (s : Finset α) (p q : α → ℝ) (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (h1 : ∑ a ∈ s, p a = 1) (h2 : ∑ a ∈ s, q a ≤ 1) (hac : ∀ a ∈ s, 0 < p a → 0 < q a) :
    ∑ a ∈ s, |p a - q a| ≤ 2 * Real.sqrt (∑ a ∈ s, p a * Real.log (p a / q a)) := by
  set K := ∑ a ∈ s, p a * Real.log (p a / q a) with hK
  have pt : ∀ a ∈ s, 2 * p a - 2 * (Real.sqrt (p a) * Real.sqrt (q a)) ≤ p a * Real.log (p a / q a) := by
    intro a ha
    rcases (hp a ha).lt_or_eq with h | h
    swap
    · rw [← h]; simp
    have hqa := hac a ha h
    have x0 : 0 < Real.sqrt (p a) := Real.sqrt_pos.2 h
    have y0 : 0 < Real.sqrt (q a) := Real.sqrt_pos.2 hqa
    have l := Real.log_le_sub_one_of_pos (div_pos y0 x0)
    have e : Real.log (p a / q a) = -(2 * Real.log (Real.sqrt (q a) / Real.sqrt (p a))) := by
      rw [Real.log_div y0.ne' x0.ne', Real.log_sqrt h.le, Real.log_sqrt hqa.le, Real.log_div h.ne' hqa.ne']
      ring
    have ex : p a * (Real.sqrt (q a) / Real.sqrt (p a)) = Real.sqrt (p a) * Real.sqrt (q a) := by
      conv_lhs => arg 1; rw [← Real.mul_self_sqrt h.le]
      field_simp
    have := mul_le_mul_of_nonneg_left l h.le
    rw [mul_sub, mul_one, ex] at this
    rw [e]; linarith
  have hsum := sum_le_sum pt
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, ← hK] at hsum
  have sq : ∀ a ∈ s, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2
      = p a + q a - 2 * (Real.sqrt (p a) * Real.sqrt (q a)) := fun a ha => by
    rw [sub_sq, Real.sq_sqrt (hp a ha), Real.sq_sqrt (hq a ha)]; ring
  have sq' : ∀ a ∈ s, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2
      = p a + q a + 2 * (Real.sqrt (p a) * Real.sqrt (q a)) := fun a ha => by
    rw [add_sq, Real.sq_sqrt (hp a ha), Real.sq_sqrt (hq a ha)]; ring
  have A : ∑ a ∈ s, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 ≤ K := by
    rw [sum_congr rfl sq, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1]
    linarith
  have B : ∑ a ∈ s, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2 ≤ 4 := by
    rw [sum_congr rfl sq', sum_add_distrib, sum_add_distrib, ← mul_sum, h1]
    have c : ∑ a ∈ s, Real.sqrt (p a) * Real.sqrt (q a) ≤ ∑ a ∈ s, (p a + q a) / 2 := by
      refine sum_le_sum fun a ha => ?_
      have := sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a))
      rw [sq a ha] at this; linarith
    rw [← sum_div, sum_add_distrib, h1] at c
    linarith
  have K0 : 0 ≤ K := le_trans (sum_nonneg fun _ _ => sq_nonneg _) A
  have cs := sum_mul_sq_le_sq_mul_sq s (fun a => |Real.sqrt (p a) - Real.sqrt (q a)|)
    (fun a => Real.sqrt (p a) + Real.sqrt (q a))
  simp only [sq_abs] at cs
  have e : ∑ a ∈ s, |p a - q a|
      = ∑ a ∈ s, |Real.sqrt (p a) - Real.sqrt (q a)| * (Real.sqrt (p a) + Real.sqrt (q a)) := by
    refine sum_congr rfl fun a ha => ?_
    have e : p a - q a = (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) := by
      linear_combination -(Real.mul_self_sqrt (hp a ha)) + Real.mul_self_sqrt (hq a ha)
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [← e] at cs
  have h := cs.trans (mul_le_mul A B (sum_nonneg fun _ _ => sq_nonneg _) K0)
  refine le_of_sq_le_sq (h.trans (le_of_eq ?_)) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt K0]; ring

/-! ## Marginals -/

lemma sum_snoc {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] (f : (Fin (k + 1) → α) → M) :
    ∑ σ, f σ = ∑ σ : Fin k → α, ∑ x : α, f (Fin.snoc (α := fun _ => α) σ x) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

lemma pStar_marginal (h : k + 1 + m = N - 1) (σ : Fin k → Perm (Fin N)) :
    pStar σ = ∑ x, pStar (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) := by
  have h' : k + (1 + m) = N - 1 := by omega
  have a := Epre_eq_avgF (N := N) h (fun τ => if Fin.init (α := fun _ => Perm (Fin N)) τ = σ then (1 : ℝ) else 0)
  have b := Epre_eq_avgF (N := N) h' (fun τ => if τ = σ then (1 : ℝ) else 0)
  have key : ∀ (L L' : ℕ) (hL : L = k + 1 + m) (hL' : L' = L) (g : (Fin k → Perm (Fin N)) → ℝ)
      (h1 : k ≤ L) (h2 : k ≤ L'),
      avgF N L (fun F => g fun i => F (Fin.castLE h1 i))
        = avgF N L' (fun F => g fun i => F (Fin.castLE h2 i)) := by
    intro L L' _ hL' g _ _
    subst hL'; rfl
  have c : Epre N (k + 1) (fun τ => if Fin.init (α := fun _ => Perm (Fin N)) τ = σ then (1 : ℝ) else 0)
      = Epre N k (fun τ => if τ = σ then (1 : ℝ) else 0) := by
    rw [a, b]
    exact key (k + 1 + m) (k + (1 + m)) rfl (by omega) (fun τ => if τ = σ then (1 : ℝ) else 0)
      (by omega) (by omega)
  unfold Epre at c
  rw [sum_snoc] at c
  simp only [Fin.init_snoc, mul_ite, mul_one, mul_zero] at c
  rw [sum_ite_eq' univ σ, if_pos (mem_univ _)] at c
  rw [← c, sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]

lemma qW_marginal_le (σ : Fin k → Perm (Fin N)) :
    ∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) ≤ qW σ := by
  simp only [qW_snoc]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_right (qW_nonneg σ) mul_inv_le_one

/-- The marginal of `(P, Q)` at time `k` on the first `t` rounds, `Q'` being the marginal of `Q`. -/
lemma marginal (hk : k ≤ N - 1) (ht : t ≤ k) :
    ∃ Q' : (Fin t → Perm (Fin N)) → ℝ, (∀ σ, Q' σ ≤ qW σ) ∧ ∑ σ, Q' σ = ∑ τ : Fin k → Perm (Fin N), qW τ ∧
      ∑ σ, |pStar σ - Q' σ| ≤ ∑ τ : Fin k → Perm (Fin N), |pStar τ - qW τ| := by
  induction ht using Nat.decreasingInduction with
  | self => exact ⟨qW, fun _ => le_rfl, rfl, le_rfl⟩
  | of_succ j hj ih =>
    obtain ⟨Q', h1, h2, h3⟩ := ih
    obtain ⟨m, hm⟩ : ∃ m, j + 1 + m = N - 1 := ⟨N - 1 - (j + 1), by omega⟩
    refine ⟨fun σ => ∑ x, Q' (Fin.snoc (α := fun _ => Perm (Fin N)) σ x), fun σ => ?_, ?_, ?_⟩
    · exact (sum_le_sum fun x _ => h1 _).trans (qW_marginal_le σ)
    · rw [← h2, sum_snoc Q']
    · refine le_trans ?_ h3
      rw [sum_snoc (fun σ => |pStar σ - Q' σ|)]
      refine sum_le_sum fun σ _ => ?_
      rw [pStar_marginal hm σ, ← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _

/-- The distance at time `t ≤ k` is controlled by the relative entropy at time `k`. -/
lemma sum_abs_le (hne : (facts N (N - 1)).Nonempty) (hk : k + m = N - 1) (ht : t ≤ k) :
    ∑ σ : Fin t → Perm (Fin N), |pStar σ - qW σ| ≤ 4 * Real.sqrt (Kent N k) := by
  have D : ∑ τ : Fin k → Perm (Fin N), |pStar τ - qW τ| ≤ 2 * Real.sqrt (Kent N k) := by
    refine pinsker univ pStar qW (fun _ _ => pStar_nonneg _) (fun _ _ => qW_nonneg _)
      (sum_pStar hk hne) (sum_qW_le k) fun _ _ h => (qW_pos_of_pStar_pos h).2
  obtain ⟨Q', h1, h2, h3⟩ := marginal (N := N) (k := k) (t := t) (by omega) ht
  have mass : 1 - ∑ τ : Fin k → Perm (Fin N), qW τ ≤ ∑ τ : Fin k → Perm (Fin N), |pStar τ - qW τ| := by
    rw [← sum_pStar hk hne, ← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_abs_self _
  have tri : ∑ σ : Fin t → Perm (Fin N), |pStar σ - qW σ|
      ≤ ∑ σ : Fin t → Perm (Fin N), (|pStar σ - Q' σ| + (qW σ - Q' σ)) := by
    refine sum_le_sum fun σ _ => ?_
    have h := abs_sub_le (pStar σ) (Q' σ) (qW σ)
    rwa [abs_sub_comm (Q' σ), abs_of_nonneg (sub_nonneg.2 (h1 σ))] at h
  rw [sum_add_distrib, sum_sub_distrib, h2] at tri
  have := sum_qW_le (N := N) t
  linarith

/-! ## The theorems -/

/-- The relative entropy of the first `d - b` rounds, from the proof of the main theorem. -/
theorem tendsto_Kn : Tendsto Kn atTop (𝓝 0) := by
  have hsmall : SmallBlock := SmallBlocks.stepSmallBlock GaussEstimate.stepGauss
  have hgain : EntropyGain := Entropy.stepGain (SmallBlocks.stepTwoBlocks hsmall)
  have hcomp : Comparison := Cumulants.stepComparison Inclusion.inclusionExpansion MeanBound.normTailRegular
    stepNormColours ClusterExpansion.stepZeroFree
  have hlow : LowerBound := OneFactorizations.Sequential.stepLower hsmall MeanBound.concentration
  exact (col_equiv_product hlow hgain hcomp Entropy.stepXw).1

lemma blockSize_eq (n : ℕ) : blockSize (2 * n) = bsize n := rfl

theorem theoremEntropy : TheoremEntropy := by
  refine tendsto_Kn.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := bsize_le_dg hn
  unfold Kn Kent relEnt
  rw [blockSize_eq]
  change ∑ σ : Fin (2 * n - 1 - bsize n) → Perm (Fin (2 * n)), _ = _
  refine sum_congr rfl fun σ _ => ?_
  rw [uniformLaw_eq (m := bsize n) (by unfold dg at hb; omega), seqLaw_eq]

lemma sum_abs_small (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize (2 * n) ≤ 2 * n - 1 →
    (∀ σ : Fin t → Perm (Fin (2 * n)), uniformLaw (2 * n) t σ = pStar σ) ∧
    ∑ σ : Fin t → Perm (Fin (2 * n)), pStar σ = 1 ∧
    ∑ σ : Fin t → Perm (Fin (2 * n)), |pStar σ - qW σ| ≤ ε := by
  have h : ∀ᶠ n in atTop, Kn n ≤ (ε / 4) ^ 2 := tendsto_Kn.eventually_le_const (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨n₀, fun n hn t ht => ?_⟩
  obtain ⟨hK, n0⟩ := hn₀ n hn
  rw [blockSize_eq] at ht
  have hne : (facts (2 * n) (2 * n - 1)).Nonempty := card_pos.1 (card_facts_pos n0)
  have hb := bsize_le_dg n0
  unfold dg at hb
  have e : t + (2 * n - 1 - t) = 2 * n - 1 := by omega
  refine ⟨fun σ => uniformLaw_eq e σ, sum_pStar e hne, ?_⟩
  refine (sum_abs_le (k := 2 * n - 1 - bsize n) (m := bsize n) hne (by omega) (by omega)).trans ?_
  have h := Real.sqrt_le_sqrt (show Kent (2 * n) (2 * n - 1 - bsize n) ≤ (ε / 4) ^ 2 from hK)
  rw [Real.sqrt_sq (by positivity)] at h
  linarith

theorem theoremTV : TheoremTV := by
  intro ε hε
  obtain ⟨n₀, h⟩ := sum_abs_small ε hε
  refine ⟨n₀, fun n hn t ht => ?_⟩
  obtain ⟨e, _, s⟩ := h n hn t ht
  unfold tvDist
  simp only [e, seqLaw_eq]
  have := sum_nonneg (s := (univ : Finset (Fin t → Perm (Fin (2 * n))))) fun σ _ => abs_nonneg (pStar σ - qW σ)
  linarith

theorem theoremSurvival : TheoremSurvival := by
  intro ε hε
  obtain ⟨n₀, h⟩ := sum_abs_small ε hε
  refine ⟨n₀, fun n hn t ht => ?_⟩
  obtain ⟨_, one, s⟩ := h n hn t ht
  simp only [seqLaw_eq]
  have : ∑ σ : Fin t → Perm (Fin (2 * n)), (pStar σ - qW σ) ≤ ε :=
    (sum_le_sum fun _ _ => le_abs_self _).trans s
  rw [sum_sub_distrib, one] at this
  linarith

theorem theoremTVLinear : TheoremTVLinear := by
  intro κ hκ ε hε
  obtain ⟨n₀, h⟩ := theoremTV ε hε
  have big : ∀ᶠ n : ℕ in atTop, κ * (2 * n : ℕ) + (blockSize (2 * n) : ℝ) ≤ (2 * n - 1 : ℕ) := by
    have c : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
    have δ0 : 0 < (1 - κ) / 2 := by linarith
    have s := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 199 / 200 by norm_num)).comp c).eventually_le_const δ0
    filter_upwards [s, c.eventually_ge_atTop (2 / (1 - κ)), eventually_gt_atTop 0] with n h1 h2 hn
    have N0 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have hb : (blockSize (2 * n) : ℝ) ≤ (1 - κ) / 2 * (2 * n : ℕ) := by
      refine (Nat.floor_le (Real.rpow_nonneg N0.le _)).trans ?_
      have e : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)
          = ((2 * n : ℕ) : ℝ) ^ (-(199 / 200) : ℝ) * (2 * n : ℕ) := by
        conv_rhs => arg 2; rw [← Real.rpow_one ((2 * n : ℕ) : ℝ)]
        rw [← Real.rpow_add N0]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 N0.le
    have one : 1 ≤ (1 - κ) / 2 * (2 * n : ℕ) := by
      rw [div_le_iff₀ (by linarith)] at h2
      linarith
    have e : ((2 * n - 1 : ℕ) : ℝ) = (2 * n : ℕ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e]; linarith
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 big
  refine ⟨max n₀ n₁, fun n hn t ht => h n (le_trans (le_max_left _ _) hn) t ?_⟩
  have := h1 n (le_trans (le_max_right _ _) hn)
  have key : (t : ℝ) + blockSize (2 * n) ≤ (2 * n - 1 : ℕ) := by linarith
  exact_mod_cast key

end

end Sequential
