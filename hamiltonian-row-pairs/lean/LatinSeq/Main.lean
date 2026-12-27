module

public import LatinSeq.Entropy.Gain
public import LatinSeq.Common

@[expose] public section

/-!
# From the intermediate results to the statements

`Results` collects the intermediate results, `theorems_of_results` deduces the statements of `Statement.lean`.
`Results` is an explicit hypothesis here; `LatinSeq/Theorem.lean` proves all of its fields.
-/

namespace LatinSeq

open Filter Finset Equiv
open scoped Classical Topology

noncomputable section

variable {n k m t : ℕ}

/-! ## The dictionary -/

lemma isRectangle_iff (σ : Fin k → Perm (Fin n)) : IsRectangle σ ↔ IsPartial σ :=
  ⟨fun h i j hij => h i j hij, fun h i j hij => h hij⟩

lemma uniformLaw_eq (hk : k ≤ n) (σ : Fin k → Perm (Fin n)) : uniformLaw n k σ = pStar σ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [pStar_eq hm.symm, uniformLaw, card_facts_top]
  congr 1
  have aux : ∀ (M : ℕ) (_ : M = k + m) (hM : M = n),
      Nat.card {F : Fin M → Perm (Fin n) // (∀ c s : Fin n, ∃! i, F i c = s) ∧
        ∀ i : Fin k, ∃ j : Fin M, (j : ℕ) = i ∧ F j = σ i} = (compl σ m).card := by
    intro M h hM
    subst h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have key : ∀ (L : ℕ) (_ : L = n) (G : Fin L → Perm (Fin n)), (∀ c s : Fin n, ∃! i, G i c = s) ↔ IsPartial G := by
      intro L hL G
      subst hL
      exact isLatinSquare_iff G
    have e : (univ.filter fun F : Fin (k + m) → Perm (Fin n) => (∀ c s : Fin n, ∃! i, F i c = s) ∧
        ∀ i : Fin k, ∃ j : Fin (k + m), (j : ℕ) = i ∧ F j = σ i)
          = (facts n (k + m)).filter fun F => F ∘ Fin.castAdd m = σ := by
      ext F
      simp only [facts, mem_filter, mem_univ, true_and]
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
    have h1 := sum_compl (k := k) (m := m) (n := n) (fun F => if F ∘ Fin.castAdd m = σ then (1 : ℝ) else 0)
    have h2 : ∀ σ' : Fin k → Perm (Fin n), ∀ τ : Fin m → Perm (Fin n), Fin.append σ' τ ∘ Fin.castAdd m = σ' :=
      fun σ' τ => funext fun i => by simp
    simp only [h2, sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    rw [sum_ite_eq' univ σ, if_pos (mem_univ _), sum_boole] at h1
    rw [sum_boole]
    exact_mod_cast h1.symm
  exact_mod_cast aux n hm rfl

lemma available_eq (σ : Fin k → Perm (Fin n)) (i : Fin k) : available σ i = Z (rem (pre σ i)) := by
  unfold available Z
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, rem_apply]
  constructor
  · intro h v j e
    exact h (Fin.castLE i.isLt.le j) (Fin.mk_lt_of_lt_val j.isLt) v e.symm
  · intro h j hj v e
    exact h v ⟨j.val, hj⟩ e.symm

lemma seqLaw_eq (σ : Fin k → Perm (Fin n)) : seqLaw n k σ = qW σ := by
  unfold seqLaw qW
  by_cases h : IsRectangle σ
  · rw [if_pos h, if_pos ((isRectangle_iff σ).1 h)]
    exact prod_congr rfl fun i _ => by rw [available_eq]
  · rw [if_neg h, if_neg (fun h' => h ((isRectangle_iff σ).2 h'))]

lemma relEnt_eq (hk : k ≤ n) : relEnt n k = Kent n k :=
  sum_congr rfl fun σ _ => by rw [uniformLaw_eq hk, seqLaw_eq]

/-! ## The two laws are probabilities, and the conventions hide nothing -/

theorem sum_uniformLaw (ht : t ≤ n) : ∑ σ : Fin t → Perm (Fin n), uniformLaw n t σ = 1 := by
  rw [← sum_pStar ht]; exact sum_congr rfl fun σ _ => uniformLaw_eq ht σ

/-- The row by row construction never gets stuck. -/
theorem sum_seqLaw (ht : t ≤ n) : ∑ σ : Fin t → Perm (Fin n), seqLaw n t σ = 1 := by
  rw [← sum_qW t ht]; exact sum_congr rfl fun σ _ => seqLaw_eq σ

/-- Absolute continuity: the quotient in `relEnt` never has a zero denominator where it matters. -/
theorem seqLaw_pos (ht : t ≤ n) {σ : Fin t → Perm (Fin n)} (h : 0 < uniformLaw n t σ) : 0 < seqLaw n t σ := by
  rw [uniformLaw_eq ht] at h
  rw [seqLaw_eq]
  exact (qW_pos_of_pStar_pos h).2

theorem relEnt_nonneg (ht : t ≤ n) : 0 ≤ relEnt n t := by rw [relEnt_eq ht]; exact Kent_nonneg ht

theorem relEnt_mono (ht : t ≤ k) (hk : k ≤ n) : relEnt n t ≤ relEnt n k := by
  rw [relEnt_eq (ht.trans hk), relEnt_eq hk]; exact Kent_mono ht hk

/-- Pinsker: the distance is at most the square root of the relative entropy. -/
theorem tvDist_le (ht : t ≤ n) : tvDist n t ≤ Real.sqrt (relEnt n t) := by
  have D := Sequential.pinsker (univ : Finset (Fin t → Perm (Fin n))) (uniformLaw n t) (seqLaw n t)
    (fun σ _ => by rw [uniformLaw_eq ht]; exact pStar_nonneg σ) (fun σ _ => by rw [seqLaw_eq]; exact qW_nonneg σ)
    (sum_uniformLaw ht) (sum_seqLaw ht).le fun σ _ h => seqLaw_pos ht h
  unfold tvDist
  change _ ≤ 2 * Real.sqrt (relEnt n t) at D
  linarith

/-! ## The statements from `K → 0` -/

theorem entropy_of_Kn (h : Tendsto Kn atTop (𝓝 0)) : TheoremEntropy := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.eventually_le_const hε)
  refine ⟨n₀, fun n hn t ht => ?_⟩
  have h1 := relEnt_mono (n := n) (show t ≤ n - bsize n by change t + bsize n ≤ n at ht; omega) (Nat.sub_le _ _)
  rw [relEnt_eq (Nat.sub_le n (bsize n))] at h1
  exact h1.trans (hn₀ n hn)

/-- `κ n + b ≤ n` for `n` large. -/
lemma linear_range (κ : ℝ) (hκ : κ < 1) : ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ t : ℕ, (t : ℝ) ≤ κ * n → t + blockSize n ≤ n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - κ))
  have hκ' : 0 < 1 - κ := by linarith
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (eventually_mul_bsize_le m)
  refine ⟨n₁, fun n hn t ht => ?_⟩
  have hb : ((m * bsize n : ℕ) : ℝ) ≤ n := by exact_mod_cast h1 n hn
  push_cast at hb
  have hb0 : (0 : ℝ) ≤ bsize n := Nat.cast_nonneg _
  rw [div_lt_iff₀ hκ'] at hm
  have h2 : (bsize n : ℝ) ≤ (1 - κ) * n := by
    nlinarith [mul_le_mul_of_nonneg_left hb hκ'.le, mul_le_mul_of_nonneg_right hm.le hb0]
  have : (t : ℝ) + bsize n ≤ n := by linarith
  exact_mod_cast this

theorem entropyLinear_of_entropy (h : TheoremEntropy) : TheoremEntropyLinear := by
  intro κ hκ ε hε
  obtain ⟨n₀, h0⟩ := h ε hε
  obtain ⟨n₁, h1⟩ := linear_range κ hκ
  exact ⟨max n₀ n₁, fun n hn t ht =>
    h0 n (le_trans (le_max_left _ _) hn) t (h1 n (le_trans (le_max_right _ _) hn) t ht)⟩

theorem tv_of_entropy (h : TheoremEntropy) : TheoremTV := by
  intro ε hε
  obtain ⟨n₀, h0⟩ := h (ε ^ 2) (by positivity)
  refine ⟨n₀, fun n hn t ht => (tvDist_le (by omega)).trans ?_⟩
  rw [← Real.sqrt_sq hε.le]
  exact Real.sqrt_le_sqrt (h0 n hn t ht)

theorem tvLinear_of_tv (h : TheoremTV) : TheoremTVLinear := by
  intro κ hκ ε hε
  obtain ⟨n₀, h0⟩ := h ε hε
  obtain ⟨n₁, h1⟩ := linear_range κ hκ
  exact ⟨max n₀ n₁, fun n hn t ht =>
    h0 n (le_trans (le_max_left _ _) hn) t (h1 n (le_trans (le_max_right _ _) hn) t ht)⟩

/-! ## The assembly -/

/-- The inputs and the steps. -/
structure Results : Prop where
  avoid : Avoid
  normExp : NormTailExp
  moments : StepMoments
  inclusion : StepInclusion
  normRegular : StepNormRegular
  normColours : NormTailColours
  countVariance : StepCountVariance
  zeroFree : ZeroFree
  templates : Templates
  taylorVariance : StepTaylorVariance
  dense : StepDense
  meanUpper : StepMeanUpper
  concentration : StepConcentration
  sparse : SparseUpper
  gauss : GaussUpper
  gaussTail : GaussTail
  smallBlock : StepSmallBlock
  twoBlocks : StepTwoBlocks
  comparison : StepComparison
  xw : StepXw
  lower : StepLower

theorem tendsto_Kn_of (R : Results) :
    Tendsto Kn atTop (𝓝 0) ∧ Tendsto (fun n => (numLatin n : ℝ) / Pz n n) atTop (𝓝 1) := by
  have mom := R.moments R.normExp
  have incl := R.inclusion mom
  have norm := R.normRegular mom
  have cvar := R.countVariance mom
  have var := R.taylorVariance cvar R.templates
  have dense := R.dense R.normExp R.zeroFree R.templates var
  have mean := R.meanUpper incl norm cvar R.zeroFree R.templates var dense
  have conc := R.concentration norm R.zeroFree var dense mean
  have small := R.smallBlock R.avoid R.gauss R.gaussTail R.sparse
  exact tendsto_Kn_of_results (R.lower R.avoid small conc) (Entropy.stepGain (R.twoBlocks R.avoid small))
    (R.comparison incl norm R.normColours R.zeroFree R.templates) (R.xw R.avoid)

theorem theorems_of_results (R : Results) :
    TheoremEntropy ∧ TheoremEntropyLinear ∧ TheoremTV ∧ TheoremTVLinear := by
  have h := entropy_of_Kn (tendsto_Kn_of R).1
  exact ⟨h, entropyLinear_of_entropy h, tv_of_entropy h, tvLinear_of_tv (tv_of_entropy h)⟩

end

end LatinSeq
