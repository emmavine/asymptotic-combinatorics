module

public import OneFactorizations.ColourNorm.ZeroReduction

@[expose] public section

/-!
# The norm bound for a random set of colours

Norm bound for the union of a uniform random `j`-set of colours of a one-factorization. `tr M^{2m}` is a sum over words
of colours; independent selectors of density `p = j/d` kill the words with a letter used once; conditioning on `|S| = j`
costs `d + 1` (binomial mode); the operator norm is bounded by the trace through log-convexity of `‖M^k x‖²`.
-/

namespace OneFactorizations

open Finset Filter Equiv Matrix
open scoped Classical

noncomputable section

/-! ## Independent selectors -/

section Selectors

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Probability of `S` when every element is selected independently with probability `p`. -/
def weight (p : ℝ) (S : Finset β) : ℝ := ∏ c : β, if c ∈ S then p else 1 - p

/-- The centred selector. -/
def centred (p : ℝ) (S : Finset β) (c : β) : ℝ := (if c ∈ S then 1 else 0) - p

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset β) : 0 ≤ weight p S :=
  prod_nonneg fun c _ => by split <;> linarith

theorem sum_weight_prod {ι : Type*} [Fintype ι] (p : ℝ) (w : ι → β) :
    ∑ S : Finset β, weight p S * ∏ k, centred p S (w k) =
      ∏ c : β, (p * (1 - p) ^ (univ.filter fun k => w k = c).card +
        (1 - p) * (-p) ^ (univ.filter fun k => w k = c).card) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  have h : ∏ k, centred p S (w k) =
      ∏ c : β, ((if c ∈ S then 1 else 0) - p) ^ (univ.filter fun k => w k = c).card := by
    rw [← prod_fiberwise' univ w (fun c => centred p S c)]
    simp only [prod_const, centred]
  rw [h, weight, ← prod_mul_distrib, ← compl_eq_univ_sdiff,
    ← prod_mul_prod_compl S (fun c => (if c ∈ S then p else 1 - p) *
      ((if c ∈ S then 1 else 0) - p) ^ (univ.filter fun k => w k = c).card)]
  congr 1
  · exact prod_congr rfl fun c hc => by simp only [ite_eq_left hc]
  · refine prod_congr rfl fun c hc => ?_
    rw [mem_compl] at hc
    simp only [ite_eq_right hc, zero_sub]

theorem abs_moment_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    |p * (1 - p) ^ k + (1 - p) * (-p) ^ k| ≤ p := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : (1 - p) ^ k ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one h1 (by linarith) hk
  have h3 : p ^ k ≤ p ^ 2 := pow_le_pow_of_le_one hp hp1 hk
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg hp, abs_of_nonneg h1]
  have h4 := mul_le_mul_of_nonneg_left h2 hp
  have h5 := mul_le_mul_of_nonneg_left h3 h1
  nlinarith [mul_nonneg hp h1]

/-- Every letter of `w` is used at least twice. -/
def Doubled {ι : Type*} [Fintype ι] (w : ι → β) : Prop :=
  ∀ c ∈ univ.image w, 2 ≤ (univ.filter fun k => w k = c).card

theorem abs_sum_weight_prod_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (w : ι → β) :
    |∑ S : Finset β, weight p S * ∏ k, centred p S (w k)| ≤
      if Doubled w then p ^ (univ.image w).card else 0 := by
  rw [sum_weight_prod]
  split_ifs with h
  · rw [abs_prod, ← prod_const, ← prod_subset (subset_univ (univ.image w))]
    · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c hc => abs_moment_le hp hp1 (h c hc)
    · intro c _ hc
      have : (univ.filter fun k => w k = c) = ∅ :=
        filter_eq_empty_iff.2 fun k _ hk => hc (mem_image.2 ⟨k, mem_univ _, hk⟩)
      simp [this]
  · unfold Doubled at h
    push Not at h
    obtain ⟨c, hc, h2⟩ := h
    obtain ⟨k, _, hk⟩ := mem_image.1 hc
    have h1 : (univ.filter fun k => w k = c).card = 1 := by
      have : 0 < (univ.filter fun k => w k = c).card :=
        card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩
      omega
    rw [prod_eq_zero (mem_univ c), abs_zero]
    rw [h1]
    ring

/-- Number of words with all letters doubled, weighted by `p ^ (number of letters)`. -/
theorem sum_doubled_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 0 ≤ p) {m : ℕ}
    (hι : Fintype.card ι = 2 * m) (hj : 1 ≤ p * Fintype.card β) :
    (∑ w : ι → β, if Doubled w then p ^ (univ.image w).card else 0) ≤
      (m + 1) * (m : ℝ) ^ (2 * m) * (p * Fintype.card β) ^ m := by
  set s : Finset (Finset β) := (range (m + 1)).biUnion fun t => powersetCard t univ with hs
  have step : ∀ w : ι → β, (if Doubled w then p ^ (univ.image w).card else 0) ≤
      ∑ T ∈ s, if (∀ k, w k ∈ T) then p ^ T.card else 0 := by
    intro w
    have hnn : ∀ T ∈ s, (0 : ℝ) ≤ if (∀ k, w k ∈ T) then p ^ T.card else 0 := by
      intro T _; split
      · positivity
      · exact le_rfl
    split_ifs with h
    swap
    · exact sum_nonneg hnn
    have hcard : (univ.image w).card ≤ m := by
      have h1 := card_eq_sum_card_image w univ
      have h2 := card_nsmul_le_sum (univ.image w)
        (fun c => (univ.filter fun k => w k = c).card) 2 h
      rw [← h1, card_univ, hι, smul_eq_mul] at h2
      omega
    have hmem : univ.image w ∈ s :=
      mem_biUnion.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le hcard),
        mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
    refine le_trans (le_of_eq ?_) (single_le_sum hnn hmem)
    rw [ite_eq_left fun k => mem_image_of_mem w (mem_univ k)]
  refine (sum_le_sum fun w _ => step w).trans ?_
  rw [sum_comm]
  have inner : ∀ T : Finset β, (∑ w : ι → β, if (∀ k, w k ∈ T) then p ^ T.card else 0) =
      (T.card : ℝ) ^ (2 * m) * p ^ T.card := by
    intro T
    have e : (univ.filter fun w : ι → β => ∀ k, w k ∈ T) = Fintype.piFinset fun _ => T := by
      ext w; simp
    rw [← sum_filter, sum_const, e, Fintype.card_piFinset, prod_const, card_univ, hι,
      nsmul_eq_mul, Nat.cast_pow]
  rw [sum_congr rfl fun T _ => inner T, hs, sum_biUnion]
  swap
  · intro a _ b _ hab
    exact (pairwise_disjoint_powersetCard (univ : Finset β)) hab
  have level : ∀ t ∈ range (m + 1),
      ∑ T ∈ powersetCard t (univ : Finset β), (T.card : ℝ) ^ (2 * m) * p ^ T.card ≤
        (m : ℝ) ^ (2 * m) * (p * Fintype.card β) ^ m := by
    intro t ht
    rw [mem_range] at ht
    have htm : t ≤ m := by omega
    rw [sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).2], sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul]
    have h1 : ((Fintype.card β).choose t : ℝ) ≤ (Fintype.card β : ℝ) ^ t := by
      exact_mod_cast Nat.choose_le_pow (Fintype.card β) t
    have h2 : (t : ℝ) ^ (2 * m) ≤ (m : ℝ) ^ (2 * m) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast htm) _
    calc ((Fintype.card β).choose t : ℝ) * ((t : ℝ) ^ (2 * m) * p ^ t)
        ≤ (Fintype.card β : ℝ) ^ t * ((m : ℝ) ^ (2 * m) * p ^ t) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (pow_nonneg hp _)) (by positivity)
            (by positivity)
      _ = (m : ℝ) ^ (2 * m) * (p * Fintype.card β) ^ t := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj htm) (by positivity)
  refine (sum_le_sum level).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

end Selectors

/-! ## The binomial mode -/

theorem binomial_mode (d j : ℕ) (hj : j ≤ d) :
    d ^ d ≤ (d + 1) * (d.choose j * j ^ j * (d - j) ^ (d - j)) := by
  set t : ℕ → ℕ := fun k => d.choose k * j ^ k * (d - j) ^ (d - k) with ht
  have key : ∀ k, k < d →
      t (k + 1) * ((k + 1) * (d - j)) = t k * ((d - k) * j) := by
    intro k hk
    have h1 : d - k = (d - (k + 1)) + 1 := by omega
    have h2 := Nat.choose_succ_right_eq d k
    simp only [ht]
    calc d.choose (k + 1) * j ^ (k + 1) * (d - j) ^ (d - (k + 1)) * ((k + 1) * (d - j))
        = (d.choose (k + 1) * (k + 1)) * j ^ (k + 1) *
            (d - j) ^ ((d - (k + 1)) + 1) := by ring
      _ = d.choose k * j ^ k * (d - j) ^ (d - k) * ((d - k) * j) := by rw [h2, ← h1]; ring
  have up : ∀ k, k < j → t k ≤ t (k + 1) := by
    intro k hk
    rcases Nat.eq_or_lt_of_le hj with h | h
    · have h0 : t k = 0 := by
        simp only [ht]
        rw [h, Nat.sub_self, zero_pow (by omega : d - k ≠ 0), mul_zero]
      omega
    have hle : (k + 1) * (d - j) ≤ (d - k) * j := by
      have : d - j ≤ d - k := by omega
      calc (k + 1) * (d - j) ≤ j * (d - k) := Nat.mul_le_mul (by omega) this
        _ = (d - k) * j := Nat.mul_comm _ _
    refine Nat.le_of_mul_le_mul_right (c := (k + 1) * (d - j)) ?_
      (Nat.mul_pos (by omega) (by omega))
    rw [key k (by omega)]
    exact Nat.mul_le_mul_left _ hle
  have down : ∀ k, j ≤ k → k < d → t (k + 1) ≤ t k := by
    intro k hk hkd
    have hle : (d - k) * j ≤ (k + 1) * (d - j) := by
      have h1 : (d - k) * j ≤ (d - j) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      exact h1.trans_eq (Nat.mul_comm _ _)
    rcases Nat.eq_or_lt_of_le hj with h | h
    · omega
    refine Nat.le_of_mul_le_mul_right (c := (k + 1) * (d - j)) ?_
      (Nat.mul_pos (by omega) (by omega))
    rw [key k hkd]
    exact Nat.mul_le_mul_left _ hle
  have hmax : ∀ k ∈ range (d + 1), t k ≤ t j := by
    intro k hk
    rw [mem_range] at hk
    rcases le_total k j with h | h
    · have : ∀ i, i ≤ j → k ≤ i → t k ≤ t i := by
        intro i hij hki
        induction i, hki using Nat.le_induction with
        | base => exact le_rfl
        | succ i _ ih => exact (ih (by omega)).trans (up i (by omega))
      exact this j le_rfl h
    · have : ∀ i, j ≤ i → i ≤ d → t i ≤ t j := by
        intro i hji
        induction i, hji using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ i hi ih => exact fun h => (down i hi (by omega)).trans (ih (by omega))
      exact this k h (by omega)
  have hsum : ∑ k ∈ range (d + 1), t k = d ^ d := by
    have h := add_pow j (d - j) d
    rw [Nat.add_sub_cancel' hj] at h
    rw [h]
    exact sum_congr rfl fun k _ => by simp only [ht, Nat.cast_id]; ring
  have := sum_le_card_nsmul (range (d + 1)) t (t j) hmax
  rwa [hsum, card_range, smul_eq_mul] at this

theorem weight_mode (d j : ℕ) (hd : 0 < d) (hj : j ≤ d) :
    1 ≤ (d + 1 : ℝ) * (d.choose j * (((j : ℝ) / d) ^ j * (1 - (j : ℝ) / d) ^ (d - j))) := by
  have h := binomial_mode d j hj
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (1 : ℝ) - (j : ℝ) / d = ((d - j : ℕ) : ℝ) / d := by
    rw [Nat.cast_sub hj]; field_simp
  have e2 : (d : ℝ) ^ j * (d : ℝ) ^ (d - j) = (d : ℝ) ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e, div_pow, div_pow, div_mul_div_comm, e2, mul_div_assoc', mul_div_assoc',
    one_le_div (by positivity), ← mul_assoc (d.choose j : ℝ)]
  exact_mod_cast h

/-! ## Operator norm and trace -/

section Trace

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pow_le_of_logConvex (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k)
    (h : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2)) (m : ℕ) (hm : 1 ≤ m) :
    a 1 ^ m ≤ a 0 ^ (m - 1) * a m := by
  rcases (h0 1).eq_or_lt with h1 | h1
  · rw [← h1, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (h0 _) _) (h0 _)
  have hpos0 : 0 < a 0 := by
    rcases (h0 0).eq_or_lt with h2 | h2
    · have := h 0
      rw [← h2, zero_mul] at this
      nlinarith
    · exact h2
  have ratio : ∀ k, 0 < a k ∧ a 1 * a k ≤ a 0 * a (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hpos0, (mul_comm _ _).le⟩
    | succ k ih =>
      obtain ⟨hk, hr⟩ := ih
      have hk1 : 0 < a (k + 1) := by
        have := mul_pos h1 hk
        exact pos_of_mul_pos_right (this.trans_le hr) hpos0.le
      refine ⟨hk1, ?_⟩
      have h2 := mul_le_mul_of_nonneg_left (h k) hpos0.le
      have h3 := mul_le_mul_of_nonneg_right hr hk1.le
      refine le_of_mul_le_mul_left ?_ hk
      nlinarith
  have main : ∀ k, a 1 ^ k * a 0 ≤ a 0 ^ k * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := mul_le_mul_of_nonneg_left ih h1.le
      have h3 := mul_le_mul_of_nonneg_left (ratio k).2 (pow_nonneg hpos0.le k)
      calc a 1 ^ (k + 1) * a 0 = a 1 * (a 1 ^ k * a 0) := by ring
        _ ≤ a 1 * (a 0 ^ k * a k) := h2
        _ = a 0 ^ k * (a 1 * a k) := by ring
        _ ≤ a 0 ^ k * (a 0 * a (k + 1)) := h3
        _ = a 0 ^ (k + 1) * a (k + 1) := by ring
  refine le_of_mul_le_mul_right ((main m).trans_eq ?_) hpos0
  have e : a 0 ^ m = a 0 ^ (m - 1) * a 0 := by rw [← pow_succ]; congr 1; omega
  rw [e]; ring

/-- `‖M x‖² ≤ τ² ‖x‖²` as soon as `tr (Mᵐ)ᵀ Mᵐ ≤ τ^{2m}`, `M` symmetric. -/
theorem sq_norm_mulVec_le (M : Matrix V V ℝ) (hM : Mᵀ = M) (m : ℕ) (hm : 1 ≤ m) (τ : ℝ)
    (h : ∑ u, ∑ v, (M ^ m) u v ^ 2 ≤ (τ ^ 2) ^ m) (x : V → ℝ) :
    ∑ u, (M *ᵥ x) u ^ 2 ≤ τ ^ 2 * ∑ u, x u ^ 2 := by
  set a : ℕ → ℝ := fun k => ∑ u, ((M ^ k) *ᵥ x) u ^ 2 with ha
  have h0 : ∀ k, 0 ≤ a k := fun k => sum_nonneg fun _ _ => sq_nonneg _
  have adj : ∀ y z : V → ℝ, ∑ u, (M *ᵥ y) u * z u = ∑ u, y u * (M *ᵥ z) u := by
    intro y z
    change (M *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (M *ᵥ z)
    rw [dotProduct_mulVec, ← mulVec_transpose, hM]
  have hstep : ∀ k, (M ^ (k + 1)) *ᵥ x = M *ᵥ ((M ^ k) *ᵥ x) := fun k => by
    rw [mulVec_mulVec, ← pow_succ']
  have hc : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
    intro k
    have e : a (k + 1) = ∑ u, ((M ^ k) *ᵥ x) u * ((M ^ (k + 2)) *ᵥ x) u := by
      simp only [ha]
      rw [hstep (k + 1), ← adj, ← hstep k]
      exact sum_congr rfl fun u _ => sq _
    rw [e]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hfrob : a m ≤ (∑ u, ∑ v, (M ^ m) u v ^ 2) * a 0 := by
    have e : a 0 = ∑ u, x u ^ 2 := by simp [ha]
    rw [e, sum_mul]
    refine sum_le_sum fun u _ => ?_
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : a 1 = ∑ u, (M *ᵥ x) u ^ 2 := by simp [ha]
  have h2 : a 0 = ∑ u, x u ^ 2 := by simp [ha]
  rw [← h1, ← h2]
  have key := pow_le_of_logConvex a h0 hc m hm
  have h3 : a 1 ^ m ≤ (τ ^ 2 * a 0) ^ m := by
    refine key.trans ((mul_le_mul_of_nonneg_left (hfrob.trans
      (mul_le_mul_of_nonneg_right h (h0 0))) (pow_nonneg (h0 0) _)).trans_eq ?_)
    have e : a 0 ^ m = a 0 ^ (m - 1) * a 0 := by rw [← pow_succ]; congr 1; omega
    rw [mul_pow, e]; ring
  exact le_of_pow_le_pow_left₀ (by omega) (mul_nonneg (sq_nonneg _) (h0 0)) h3

end Trace

/-! ## Words of colours -/

section Words

variable {N d : ℕ}

/-- The product of the permutations of the word `w`, the first letter acting last. -/
def wordPerm (F : Fin d → Perm (Fin N)) : {m : ℕ} → (Fin m → Fin d) → Perm (Fin N)
  | 0, _ => 1
  | _ + 1, w => wordPerm F (Fin.tail w) * F (w 0)

/-- The weighted sum of the colour matrices. -/
def colourMatrix (F : Fin d → Perm (Fin N)) (a : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v => ∑ c, if F c u = v then a c else 0

theorem colourMatrix_pow (F : Fin d → Perm (Fin N)) (a : Fin d → ℝ) (m : ℕ) (u v : Fin N) :
    (colourMatrix F a ^ m) u v =
      ∑ w : Fin m → Fin d, if (wordPerm F w)⁻¹ v = u then ∏ k, a (w k) else 0 := by
  have main : ∀ (m : ℕ) (u v : Fin N), (colourMatrix F a ^ m) u v =
      ∑ w : Fin m → Fin d, if wordPerm F w u = v then ∏ k, a (w k) else 0 := by
    intro m
    induction m with
    | zero => intro u v; simp [wordPerm, Matrix.one_apply]
    | succ m ih =>
      intro u v
      rw [pow_succ', Matrix.mul_apply]
      simp only [ih]
      simp only [colourMatrix, Matrix.of_apply, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true, mul_sum, mul_ite, mul_zero]
      rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => sum_congr rfl fun w _ => ?_
      simp [Fin.consEquiv, wordPerm, Fin.prod_univ_succ]
  rw [main]
  refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
  rw [Perm.inv_eq_iff_eq, eq_comm]

theorem sum_sq_colourMatrix_pow (F : Fin d → Perm (Fin N)) (a : Fin d → ℝ) (m : ℕ) :
    ∑ u, ∑ v, (colourMatrix F a ^ m) u v ^ 2 =
      ∑ w : Fin m ⊕ Fin m → Fin d,
        ((univ.filter fun v => (wordPerm F (w ∘ Sum.inl))⁻¹ v =
          (wordPerm F (w ∘ Sum.inr))⁻¹ v).card : ℝ) * ∏ k, a (w k) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin d)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  have h : ∀ v : Fin N, ∑ u, (colourMatrix F a ^ m) u v ^ 2 =
      ∑ w : Fin m → Fin d, ∑ w' : Fin m → Fin d,
        if (wordPerm F w)⁻¹ v = (wordPerm F w')⁻¹ v then
          (∏ k, a (w k)) * ∏ k, a (w' k) else 0 := by
    intro v
    simp only [colourMatrix_pow, sq, Fintype.sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w' _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_congr rfl fun v _ => h v, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w' _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Fintype.prod_sum_type]
  simp [Equiv.sumArrowEquivProdArrow, Function.comp_def]
  exact Or.inl rfl

/-- The trace moment bound, summed over the sets of exactly `j` colours. -/
theorem sum_trace_le (F : Fin d → Perm (Fin N)) (j m : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) :
    ∑ S ∈ powersetCard j (univ : Finset (Fin d)),
        ∑ u, ∑ v, (colourMatrix F (centred (j / d) S) ^ m) u v ^ 2 ≤
      (d + 1) * d.choose j * (N * ((m + 1) * (m : ℝ) ^ (2 * m) * (j : ℝ) ^ m)) := by
  have hd : 0 < d := lt_of_lt_of_le hj hjd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set p : ℝ := j / d with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hd']; exact_mod_cast hjd
  have hpd : p * Fintype.card (Fin d) = j := by
    rw [Fintype.card_fin, hp, div_mul_cancel₀ _ hd'.ne']
  set T : Finset (Fin d) → ℝ := fun S => ∑ u, ∑ v, (colourMatrix F (centred p S) ^ m) u v ^ 2
    with hT
  have hT0 : ∀ S, 0 ≤ T S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set μ : ℝ := p ^ j * (1 - p) ^ (d - j) with hμ
  have hmode : 1 ≤ (d + 1 : ℝ) * (d.choose j * μ) := weight_mode d j hd hjd
  have hμ0 : 0 ≤ μ := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hw : ∀ S ∈ powersetCard j (univ : Finset (Fin d)), weight p S = μ := by
    intro S hS
    have hc := (mem_powersetCard.1 hS).2
    rw [weight, hμ, prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hc,
      filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, hc]
  have hE : ∑ S : Finset (Fin d), weight p S * T S ≤
      N * ((m + 1) * (m : ℝ) ^ (2 * m) * (j : ℝ) ^ m) := by
    have e : ∑ S : Finset (Fin d), weight p S * T S =
        ∑ w : Fin m ⊕ Fin m → Fin d,
          ((univ.filter fun v => (wordPerm F (w ∘ Sum.inl))⁻¹ v =
            (wordPerm F (w ∘ Sum.inr))⁻¹ v).card : ℝ) *
          ∑ S : Finset (Fin d), weight p S * ∏ k, centred p S (w k) := by
      simp only [hT, sum_sq_colourMatrix_pow, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun S _ => by ring
    rw [e]
    have h1 := sum_doubled_le (β := Fin d) (ι := Fin m ⊕ Fin m) hp0 (m := m)
      (by simp [two_mul]) (by rw [hpd]; exact_mod_cast hj)
    rw [hpd] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N))
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have h2 := (le_abs_self _).trans (abs_sum_weight_prod_le hp0 hp1 w)
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans
        (abs_sum_weight_prod_le hp0 hp1 w)))
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  have hsub : μ * ∑ S ∈ powersetCard j (univ : Finset (Fin d)), T S ≤
      ∑ S : Finset (Fin d), weight p S * T S := by
    rw [mul_sum, sum_congr rfl fun S hS => by rw [← hw S hS]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun S _ _ => mul_nonneg (weight_nonneg hp0 hp1 S) (hT0 S)
  have h2 := mul_le_mul_of_nonneg_left (hsub.trans hE)
    (by positivity : (0 : ℝ) ≤ (d + 1) * d.choose j)
  have hs0 : 0 ≤ ∑ S ∈ powersetCard j (univ : Finset (Fin d)), T S :=
    sum_nonneg fun S _ => hT0 S
  refine le_trans (le_mul_of_one_le_left hs0 hmode) (le_of_eq_of_le ?_ h2)
  ring

end Words

/-! ## Assembly -/

theorem sum_colour_eq {n : ℕ} (F : Fin (dg n) → Perm (Fin (2 * n))) (hF : IsPartial F)
    {u v : Fin (2 * n)} (h : u ≠ v) (a : Fin (dg n) → ℝ) :
    ∃ c, F c u = v ∧ (∑ c', if F c' u = v then a c' else 0) = a c ∧
      ∀ c', F c' u = v → c' = c := by
  obtain ⟨c, hc, huniq⟩ := ((isOneFactorization_iff F).2 hF).2 u v h
  refine ⟨c, hc, ?_, huniq⟩
  rw [sum_eq_single c, ite_eq_left hc]
  · exact fun b _ hb => ite_eq_right fun h => hb (huniq b h)
  · exact fun h => absurd (mem_univ c) h

theorem colourMatrix_transpose {N d : ℕ} (F : Fin d → Perm (Fin N)) (hF : ∀ c, IsMatching (F c))
    (a : Fin d → ℝ) : (colourMatrix F a)ᵀ = colourMatrix F a := by
  ext u v
  simp only [transpose_apply, colourMatrix, of_apply]
  refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  constructor <;> intro h <;> rw [← h] <;> exact (hF c).2 _

theorem Ymat_eq {n j : ℕ} (F : Fin (dg n) → Perm (Fin (2 * n))) (hF : IsPartial F)
    (S : Finset (Fin (dg n))) (hp : pdens n j ≠ 0) (u v : Fin (2 * n)) :
    Ymat (colourGraphOn F S) (pdens n j) u v =
      colourMatrix F (centred (pdens n j) S) u v / pdens n j := by
  unfold Ymat colourMatrix
  rw [of_apply]
  split_ifs with h hadj
  · subst h
    rw [sum_eq_zero fun c _ => ite_eq_right ((hF.1 c).1 u), zero_div]
  all_goals
    obtain ⟨c, hc, hsum, huniq⟩ := sum_colour_eq F hF h (centred (pdens n j) S)
    rw [hsum]
    rw [colourGraphOn_adj hF] at hadj
    unfold centred
  · obtain ⟨i, hi, hiv⟩ := hadj
    rw [ite_eq_left (huniq i hiv ▸ hi)]
    field_simp
  · have hcS : c ∉ S := fun hcS => hadj ⟨c, hcS, hc⟩
    rw [ite_eq_right hcS]
    field_simp
    ring

theorem stepNormColours : StepNormColours := by
  intro K
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 200 * (K + 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 * q := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨(m + 1) * (m : ℝ) ^ (2 * m) * 2 ^ q, ?_⟩
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hb hn
    F hF j hj hjd
  have hFP : IsPartial F := mem_facts.1 hF
  have hj1 : 1 ≤ j := hb.trans hj
  have hd : 0 < dg n := lt_of_lt_of_le hj1 hjd
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hd0 : (0 : ℝ) < dg n := by exact_mod_cast hd
  have hp0 : 0 < pdens n j := by unfold pdens; positivity
  have hNd : (dg n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast (show dg n + 1 = 2 * n by unfold dg at *; omega)
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [← hNd]; positivity
  -- the threshold
  set τ : ℝ := (j : ℝ) ^ ((2 : ℝ) / 3) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hj0 _
  have hτm : (τ ^ 2) ^ m = (j : ℝ) ^ (4 * q) := by
    rw [← pow_mul, hτ, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le,
      ← Real.rpow_natCast (j : ℝ) (4 * q)]
    congr 1
    rw [hm]; push_cast; ring
  have hτm0 : 0 < (τ ^ 2) ^ m := by positivity
  set T : Finset (Fin (dg n)) → ℝ :=
    fun S => ∑ u, ∑ v, (colourMatrix F (centred (pdens n j) S) ^ m) u v ^ 2 with hT
  have hT0 : ∀ S, 0 ≤ T S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have good : ∀ S : Finset (Fin (dg n)), T S ≤ (τ ^ 2) ^ m →
      NormBound n j (colourGraphOn F S) := by
    intro S hS x
    have h := sq_norm_mulVec_le _ (colourMatrix_transpose F hFP.1 (centred (pdens n j) S)) m
      hm1 τ hS x
    have hpN : (j : ℝ) ≤ pdens n j * N := by
      unfold pdens
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      exact mul_le_mul_of_nonneg_left (by linarith) hj0.le
    have e : ∀ u, ∑ v, Ymat (colourGraphOn F S) (pdens n j) u v / ((2 * n : ℕ) : ℝ) * x v =
        (colourMatrix F (centred (pdens n j) S) *ᵥ x) u / (pdens n j * N) := by
      intro u
      simp only [mulVec, dotProduct]
      rw [sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [Ymat_eq F hFP S hp0.ne', ← hN]
      field_simp
    simp only [e, div_pow]
    rw [← sum_div, div_le_iff₀ (by positivity)]
    refine h.trans ?_
    have h1 : τ ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) * (pdens n j * N) := by
      have e1 : τ = (j : ℝ) ^ (-(1 / 3 : ℝ)) * j := by
        rw [hτ]
        conv_rhs => arg 2; rw [← Real.rpow_one (j : ℝ)]
        rw [← Real.rpow_add hj0]
        norm_num
      rw [e1]
      exact mul_le_mul_of_nonneg_left hpN (by positivity)
    have h2 := pow_le_pow_left₀ hτ0.le h1 2
    rw [mul_pow] at h2
    refine (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
    ring
  have ind : ∀ S : Finset (Fin (dg n)),
      (if NormBound n j (colourGraphOn F S) then (0 : ℝ) else 1) ≤ T S / (τ ^ 2) ^ m := by
    intro S
    split_ifs with h
    · exact div_nonneg (hT0 S) hτm0.le
    · rw [one_le_div hτm0]
      exact (not_le.1 fun hle => h (good S hle)).le
  have htr := sum_trace_le F j m hj1 hjd
  rw [hNd, ← hN] at htr
  have hC : (0 : ℝ) < (dg n).choose j := by exact_mod_cast Nat.choose_pos hjd
  unfold avgSub
  rw [card_powersetCard, card_univ, Fintype.card_fin, div_le_iff₀ hC]
  refine (sum_le_sum fun S _ => ind S).trans ?_
  rw [← sum_div, div_le_iff₀ hτm0]
  refine htr.trans ?_
  -- `N^(K+2) ≤ 2^q j^q`
  have hNj : N ^ (K + 2) ≤ 2 ^ q * (j : ℝ) ^ q := by
    rw [hq]; exact pow_le_of_bsize_le hb hj (K + 2)
  rw [hτm]
  have hjm : (j : ℝ) ^ (4 * q) = (j : ℝ) ^ m * (j : ℝ) ^ q := by
    rw [← pow_add]; congr 1; omega
  rw [hjm]
  set A : ℝ := (m + 1) * (m : ℝ) ^ (2 * m) with hA
  have hA0 : 0 ≤ A := by positivity
  have hJ : 0 ≤ (j : ℝ) ^ m := by positivity
  generalize (j : ℝ) ^ m = J at *
  have e : A * 2 ^ q * (N ^ K)⁻¹ * ((dg n).choose j : ℝ) * (J * (j : ℝ) ^ q) =
      N * ((dg n).choose j : ℝ) * (N * (A * J)) * ((2 ^ q * (j : ℝ) ^ q) / N ^ (K + 2)) := by
    rw [pow_add]
    field_simp
  rw [e]
  refine le_mul_of_one_le_right (by positivity) ?_
  rwa [one_le_div (by positivity)]

end

end OneFactorizations
