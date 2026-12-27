module

public import TwoFactorizations.ZeroDiscMoments

/-!
# The sum over the 2-factors as a Gaussian moment (first half of the identity)
-/

@[expose] public section

namespace TwoFactorizations

open Finset MvPolynomial
open OneFactorizations (regs)
open OneFactorizations.ClusterExpansion (haf Qf sz ex fct ind)
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The pairs `a < b`. -/
def upairs (N : ℕ) : Finset (Fin N × Fin N) := univ.filter fun q => q.1 < q.2

lemma sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin N → Fin N → M) :
    ∑ a, ∑ b, f a b = ∑ a, f a a + ∑ q ∈ upairs N, (f q.1 q.2 + f q.2 q.1) := by
  rw [← Fintype.sum_prod_type']
  have h1 : (univ : Finset (Fin N × Fin N)) =
      ((univ.filter fun q : Fin N × Fin N => q.1 = q.2) ∪ upairs N) ∪ (upairs N).image Prod.swap := by
    ext q
    simp only [mem_univ, true_iff, mem_union, mem_filter, true_and, upairs, mem_image]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨q.swap, h, Prod.swap_swap q⟩
  have d1 : Disjoint (univ.filter fun q : Fin N × Fin N => q.1 = q.2) (upairs N) := by
    rw [disjoint_left]
    intro q h h'
    exact (mem_filter.1 h').2.ne (mem_filter.1 h).2
  have d2 : Disjoint ((univ.filter fun q : Fin N × Fin N => q.1 = q.2) ∪ upairs N)
      ((upairs N).image Prod.swap) := by
    rw [disjoint_left]
    intro q h h'
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h'
    have hr' := (mem_filter.1 hr).2
    rcases mem_union.1 h with h | h
    · exact hr'.ne' (mem_filter.1 h).2
    · exact lt_asymm hr' (mem_filter.1 h).2
  have e : ∑ q ∈ univ.filter fun q : Fin N × Fin N => q.1 = q.2, f q.1 q.2 = ∑ a, f a a := by
    refine sum_bij' (fun q _ => q.1) (fun a _ => (a, a)) (fun _ _ => mem_univ _) (fun a _ => by simp)
      (fun q hq => ?_) (fun _ _ => rfl) (fun q hq => ?_)
    · exact Prod.ext rfl (mem_filter.1 hq).2
    · rw [(mem_filter.1 hq).2]
  conv_lhs => rw [h1]
  rw [sum_union d2, sum_union d1, sum_image (fun _ _ _ _ h => Prod.swap_injective h), e, sum_add_distrib,
    add_assoc]
  rfl

/-- The exponent `2 · 1_U`. -/
def two (U : Finset (Fin N)) : Fin N → ℕ := fun a => if a ∈ U then 2 else 0

/-- `p(x₁², …, x_N²)`. -/
def sq (p : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ := aeval (fun a => X a ^ 2) p

lemma sq_monomial (s : Fin N →₀ ℕ) (c : ℂ) : sq (monomial s c) = monomial (s + s) c := by
  unfold sq
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine prod_congr rfl fun a _ => ?_
  rw [Finsupp.add_apply, ← pow_mul, two_mul]

lemma prod_monomial {ι : Type*} (s : Finset ι) (e : ι → Fin N →₀ ℕ) (c : ι → ℂ) :
    ∏ i ∈ s, monomial (e i) (c i) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, monomial_mul]

lemma ex_ind_add (U : Finset (Fin N)) : ex (ind U) + ex (ind U) = ex (two U) := by
  ext a
  by_cases h : a ∈ U <;> simp [ex_apply, ind, two, h]

lemma sum_single_two (A : Finset (Fin N)) : ∑ a ∈ A, Finsupp.single a 2 = ex (two A) := by
  ext b
  rw [Finsupp.finsetSum_apply, ex_apply]
  simp [Finsupp.single_apply, two]

lemma two_sub (U A : Finset (Fin N)) (h : A ⊆ U) : ex (two U) - ex (two A) = ex (two (U \ A)) := by
  ext a
  simp only [Finsupp.tsub_apply, ex_apply, two, Finset.mem_sdiff]
  by_cases h1 : a ∈ A
  · simp [h1, h h1]
  · simp [h1]

lemma two_le_two (U A : Finset (Fin N)) : ex (two A) ≤ ex (two U) ↔ A ⊆ U := by
  constructor
  · intro h a ha
    have := h a
    simp only [ex_apply, two, if_pos ha] at this
    by_contra hU
    rw [if_neg hU] at this
    omega
  · intro h a
    simp only [ex_apply, two]
    by_cases ha : a ∈ A
    · rw [if_pos ha, if_pos (h ha)]
    · rw [if_neg ha]; exact Nat.zero_le _

/-- Extraction of the coefficient of `x^{2·1}` in `f · g(x²)`. -/
lemma coeff_mul_sq (f g : MvPolynomial (Fin N) ℂ) :
    (f * sq g).coeff (ex (two univ)) =
      ∑ U ∈ (univ : Finset (Fin N)).powerset, g.coeff (ex (ind U)) * f.coeff (ex (two Uᶜ)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [sq_monomial, coeff_mul_monomial']
    by_cases h : s + s ≤ ex (two univ)
    · rw [if_pos h]
      set U : Finset (Fin N) := univ.filter fun a => s a = 1 with hU
      have hs : s = ex (ind U) := by
        ext a
        have := h a
        simp only [Finsupp.add_apply, ex_apply, two, mem_univ, if_true] at this
        rw [ex_apply]
        unfold ind
        split_ifs with ha
        · exact (mem_filter.1 ha).2
        · have : s a ≠ 1 := fun e => ha (mem_filter.2 ⟨mem_univ _, e⟩)
          omega
      rw [sum_eq_single U]
      · rw [← hs, coeff_monomial, if_pos rfl, mul_comm]
        congr 2
        rw [hs, ex_ind_add, two_sub _ _ (subset_univ _), compl_eq_univ_sdiff]
      · intro V _ hV
        rw [coeff_monomial, if_neg, zero_mul]
        intro e
        apply hV
        ext a
        have h1 := DFunLike.congr_fun (hs.symm.trans e) a
        simp only [ex_apply, ind] at h1
        by_cases h2 : a ∈ V <;> by_cases h3 : a ∈ U <;> simp [h2, h3] at h1 ⊢
      · exact fun hc => absurd (mem_powerset.2 (subset_univ _)) hc
    · rw [if_neg h]
      symm
      refine sum_eq_zero fun U _ => ?_
      rw [coeff_monomial, if_neg, zero_mul]
      intro e
      apply h
      rw [e, ex_ind_add]
      exact (two_le_two _ _).2 (subset_univ _)
  | add p q hp hq =>
    have : sq (p + q) = sq p + sq q := map_add _ _ _
    rw [this, mul_add, MvPolynomial.coeff_add, hp, hq, ← sum_add_distrib]
    exact sum_congr rfl fun U _ => by rw [MvPolynomial.coeff_add, add_mul]

/-- `∏_a (1 - x_a²/2)`. -/
lemma prod_half : ∏ a : Fin N, (1 + monomial (Finsupp.single a 2) (-(1 / 2) : ℂ)) =
    ∑ A ∈ (univ : Finset (Fin N)).powerset, monomial (ex (two A)) ((-(1 / 2) : ℂ) ^ A.card) := by
  rw [prod_one_add]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_monomial, sum_single_two, prod_const]

lemma coeff_mul_half (f : MvPolynomial (Fin N) ℂ) (V : Finset (Fin N)) :
    (f * ∏ a : Fin N, (1 + monomial (Finsupp.single a 2) (-(1 / 2) : ℂ))).coeff (ex (two V)) =
      ∑ A ∈ V.powerset, (-(1 / 2) : ℂ) ^ A.card * f.coeff (ex (two (V \ A))) := by
  rw [prod_half, mul_sum, coeff_sum]
  simp only [coeff_mul_monomial', two_le_two]
  rw [← sum_filter]
  have : (univ : Finset (Fin N)).powerset.filter (fun A => A ⊆ V) = V.powerset := by
    ext A; simp
  rw [this]
  refine sum_congr rfl fun A hA => ?_
  rw [two_sub _ _ (mem_powerset.1 hA), mul_comm]

lemma sz_two (U : Finset (Fin N)) : sz (two U) = 2 * U.card := by
  unfold sz two
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]

lemma sz_ind (U : Finset (Fin N)) : sz (ind U) = U.card := by
  unfold sz ind
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]

lemma fct_two (U : Finset (Fin N)) : fct (two U) = 2 ^ U.card := by
  unfold fct two
  have : ∀ a : Fin N, (((if a ∈ U then 2 else 0 : ℕ)).factorial : ℂ) = if a ∈ U then 2 else 1 := by
    intro a; split_ifs <;> simp [Nat.factorial]
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]

lemma fct_ind (U : Finset (Fin N)) : fct (ind U) = 1 := by
  unfold fct ind
  refine prod_eq_one fun a _ => ?_
  split_ifs <;> simp

/-! ## The 2-factors -/

/-- The exponent of the monomial `x_u x_v`. -/
def pr (q : Fin N × Fin N) : Fin N →₀ ℕ := Finsupp.single q.1 1 + Finsupp.single q.2 1

lemma sum_pr_apply (S : Finset (Fin N × Fin N)) (v : Fin N) :
    (∑ q ∈ S, pr q) v = (S.filter fun q => q.1 = v).card + (S.filter fun q => q.2 = v).card := by
  rw [Finsupp.finsetSum_apply]
  simp only [pr, Finsupp.add_apply, Finsupp.single_apply]
  rw [sum_add_distrib, sum_boole, sum_boole]
  rfl

lemma mem_edgePairs' {F : SimpleGraph (Fin N)} {q : Fin N × Fin N} :
    q ∈ edgePairs F ↔ q.1 < q.2 ∧ F.Adj q.1 q.2 := by
  simp [edgePairs]

lemma edgePairs_subset (F : SimpleGraph (Fin N)) : edgePairs F ⊆ upairs N := fun _ hq =>
  mem_filter.2 ⟨mem_univ _, (mem_edgePairs'.1 hq).1⟩

lemma degree_edgePairs (F : SimpleGraph (Fin N)) (v : Fin N) :
    (∑ q ∈ edgePairs F, pr q) v = (univ.filter fun u => F.Adj v u).card := by
  rw [sum_pr_apply]
  have h1 : ((edgePairs F).filter fun q => q.1 = v).card =
      (univ.filter fun u => F.Adj v u ∧ v < u).card := by
    refine card_bij' (fun q _ => q.2) (fun u _ => (v, u)) (fun q hq => ?_) (fun u hu => ?_)
      (fun q hq => ?_) (fun _ _ => rfl)
    · rw [mem_filter, mem_edgePairs'] at hq
      obtain ⟨⟨hlt, hadj⟩, rfl⟩ := hq
      exact mem_filter.2 ⟨mem_univ _, hadj, hlt⟩
    · have h := (mem_filter.1 hu).2
      exact mem_filter.2 ⟨mem_edgePairs'.2 ⟨h.2, h.1⟩, rfl⟩
    · exact Prod.ext (mem_filter.1 hq).2.symm rfl
  have h2 : ((edgePairs F).filter fun q => q.2 = v).card =
      (univ.filter fun u => F.Adj v u ∧ u < v).card := by
    refine card_bij' (fun q _ => q.1) (fun u _ => (u, v)) (fun q hq => ?_) (fun u hu => ?_)
      (fun q hq => ?_) (fun _ _ => rfl)
    · rw [mem_filter, mem_edgePairs'] at hq
      obtain ⟨⟨hlt, hadj⟩, rfl⟩ := hq
      exact mem_filter.2 ⟨mem_univ _, hadj.symm, hlt⟩
    · have h := (mem_filter.1 hu).2
      exact mem_filter.2 ⟨mem_edgePairs'.2 ⟨h.2, h.1.symm⟩, rfl⟩
    · exact Prod.ext rfl (mem_filter.1 hq).2.symm
  rw [h1, h2, ← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_or_gt_of_ne h.ne with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [disjoint_left]
    intro u h h'
    exact lt_asymm (mem_filter.1 h).2.2 (mem_filter.1 h').2.2

lemma mem_regs_iff_pr (F : SimpleGraph (Fin N)) :
    F ∈ regs N 2 ↔ ∑ q ∈ edgePairs F, pr q = ex (two univ) := by
  rw [mem_regs, Finsupp.ext_iff]
  refine forall_congr' fun v => ?_
  rw [degree_edgePairs, ex_apply, two, if_pos (mem_univ v)]

/-- The coefficient of `x^{2·1}` in `∏_{u<v} (1 + w_uv x_u x_v)`. -/
lemma coeff_prod_pairs (w : Fin N → Fin N → ℂ) :
    (∏ q ∈ upairs N, (1 + monomial (pr q) (w q.1 q.2))).coeff (ex (two univ)) =
      ∑ F ∈ regs N 2, ∏ q ∈ edgePairs F, w q.1 q.2 := by
  rw [prod_one_add, coeff_sum]
  simp only [prod_monomial, coeff_monomial]
  rw [← sum_filter]
  symm
  have hS : ∀ S ∈ (upairs N).powerset, edgePairs (SimpleGraph.fromRel fun a b => (a, b) ∈ S) = S := by
    intro S hS
    ext q
    rw [mem_edgePairs', SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h, _, h' | h'⟩
      · exact h'
      · have := (mem_filter.1 (mem_powerset.1 hS h')).2
        exact absurd h (lt_asymm this)
    · intro h
      have := (mem_filter.1 (mem_powerset.1 hS h)).2
      exact ⟨this, this.ne, Or.inl h⟩
  have hF : ∀ F : SimpleGraph (Fin N), (SimpleGraph.fromRel fun a b => (a, b) ∈ edgePairs F) = F := by
    intro F
    ext a b
    rw [SimpleGraph.fromRel_adj, mem_edgePairs', mem_edgePairs']
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.2
      · exact h.2.symm
    · intro h
      rcases lt_or_gt_of_ne h.ne with h' | h'
      · exact ⟨h.ne, Or.inl ⟨h', h⟩⟩
      · exact ⟨h.ne, Or.inr ⟨h', h.symm⟩⟩
  refine sum_bij' (fun F _ => edgePairs F) (fun S _ => SimpleGraph.fromRel fun a b => (a, b) ∈ S)
    (fun F hF' => ?_) (fun S h => ?_) (fun F _ => hF F) (fun S h => hS S (mem_filter.1 h).1)
    (fun _ _ => rfl)
  · exact mem_filter.2 ⟨mem_powerset.2 (edgePairs_subset F), (mem_regs_iff_pr F).1 hF'⟩
  · rw [mem_filter] at h
    rw [mem_regs_iff_pr, hS S h.1]
    exact h.2

/-- The double-edge covariance. -/
def C1 (w : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ := fun a b => if a = b then 0 else -(w a b) ^ 2 / 2

/-- The sum over the 2-factors with edge weights `w`, `w` symmetric with `1` on the diagonal. -/
theorem sum_twoFactors (w : Fin N → Fin N → ℂ) (hsym : ∀ a b, w a b = w b a) (hdiag : ∀ a, w a a = 1) :
    ∑ F ∈ regs N 2, ∏ q ∈ edgePairs F, w q.1 q.2 =
      ∑ U ∈ (univ : Finset (Fin N)).powerset, haf (C1 w) (ind U) *
        ∑ A ∈ Uᶜ.powerset, (-(1 / 2) : ℂ) ^ A.card * (haf w (two (Uᶜ \ A)) / 2 ^ (Uᶜ \ A).card) := by
  set π := Ideal.Quotient.mk (I3 N) with hπ
  set y : Fin N × Fin N → MvPolynomial (Fin N) ℂ ⧸ I3 N := fun q => π (monomial (pr q) (w q.1 q.2))
    with hy
  set x : Fin N → MvPolynomial (Fin N) ℂ ⧸ I3 N := fun a => π (X a) with hx
  have hx3 : ∀ a, x a ^ 3 = 0 := by
    intro a
    rw [hx]
    dsimp only
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, X_pow_eq_monomial]
    exact Ideal.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩
  have hyx : ∀ q, y q = π (C (w q.1 q.2)) * (x q.1 * x q.2) := by
    intro q
    rw [hy, hx]
    dsimp only
    rw [← map_mul, ← map_mul]
    congr 1
    rw [X, X, monomial_mul, C_mul_monomial, mul_one, mul_one]
    rfl
  have hy3 : ∀ q, y q ^ 3 = 0 := by
    intro q
    rw [hyx, mul_pow, mul_pow, hx3, zero_mul, mul_zero]
  have hynil : ∀ q, IsNilpotent (y q) := fun q => ⟨3, hy3 q⟩
  set z : Fin N × Fin N → MvPolynomial (Fin N) ℂ ⧸ I3 N := fun q => -(π (C (1 / 2)) * y q ^ 2) with hz
  have hz2 : ∀ q, z q ^ 2 = 0 := by
    intro q
    have : y q ^ 4 = 0 := by rw [pow_succ, hy3, zero_mul]
    rw [hz]
    dsimp only
    linear_combination (π (C (1 / 2))) ^ 2 * this
  have hznil : ∀ q, IsNilpotent (z q) := fun q => ⟨2, hz2 q⟩
  set v : Fin N → MvPolynomial (Fin N) ℂ ⧸ I3 N := fun a => -(π (C (1 / 2)) * x a ^ 2) with hv
  have hv2 : ∀ a, v a ^ 2 = 0 := by
    intro a
    have : x a ^ 4 = 0 := by rw [pow_succ, hx3, zero_mul]
    rw [hv]
    dsimp only
    linear_combination (π (C (1 / 2))) ^ 2 * this
  have hvnil : ∀ a, IsNilpotent (v a) := fun a => ⟨2, hv2 a⟩
  have hC : π (C (1 / 2)) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin N) ℂ ⧸ I3 N) = π (C 2) by rw [map_ofNat, map_ofNat], ← map_mul,
      ← map_mul]
    norm_num
  -- one factor
  have hfac : ∀ q, π (1 + monomial (pr q) (w q.1 q.2)) =
      IsNilpotent.exp (y q) * IsNilpotent.exp (z q) := by
    intro q
    have e1 : IsNilpotent.exp (z q) = 1 + z q := by
      rw [IsNilpotent.exp_eq_sum (hz2 q)]
      simp [sum_range_succ]
    have e2 : IsNilpotent.exp (y q) = 1 + y q + (2⁻¹ : ℚ) • y q ^ 2 := by
      rw [IsNilpotent.exp_eq_sum (hy3 q)]
      simp [sum_range_succ, Nat.factorial]
    have e3 : (2⁻¹ : ℚ) • y q ^ 2 = π (C (1 / 2)) * y q ^ 2 := by
      have h : (2 : ℚ) • ((2⁻¹ : ℚ) • y q ^ 2) = y q ^ 2 := by
        rw [smul_smul]; norm_num
      rw [two_smul] at h
      linear_combination (π (C (1 / 2))) * h - ((2⁻¹ : ℚ) • y q ^ 2) * hC
    have h3 := hy3 q
    rw [map_add, map_one, e1, e2, e3, hz]
    change 1 + y q = _
    have h4 : y q ^ 4 = 0 := by rw [pow_succ, h3, zero_mul]
    linear_combination (π (C (1 / 2)) * π (C (1 / 2))) * h4 + (π (C (1 / 2))) * h3
  -- the sum of the exponents
  have hQw : π (Qf w) = ∑ q ∈ upairs N, y q - ∑ a, v a := by
    unfold Qf
    rw [map_sum]
    simp only [map_sum]
    rw [sum_pairs (fun a b => π (C (w a b / 2) * (X a * X b)))]
    have h1 : ∀ a, π (C (w a a / 2) * (X a * X a)) = -v a := by
      intro a
      rw [hv, hx, hdiag]
      dsimp only
      rw [neg_neg, ← map_pow, ← map_mul, pow_two]
    have h2 : ∀ q : Fin N × Fin N, π (C (w q.1 q.2 / 2) * (X q.1 * X q.2)) +
        π (C (w q.2 q.1 / 2) * (X q.2 * X q.1)) = y q := by
      intro q
      rw [hsym q.2 q.1, mul_comm (X q.2), ← map_add, ← add_mul, ← map_add, add_halves, hyx, hx]
      dsimp only
      rw [map_mul, map_mul]
    rw [sum_congr rfl fun a _ => h1 a, sum_congr rfl fun q _ => h2 q, sum_neg_distrib]
    ring
  have hsqC : π (sq (Qf (C1 w))) = ∑ q ∈ upairs N, z q := by
    unfold sq Qf
    rw [map_sum, map_sum]
    simp only [map_sum]
    rw [sum_pairs (fun a b => π (aeval (fun a => X a ^ 2) (C (C1 w a b / 2) * (X a * X b))))]
    have h1 : ∀ a, π (aeval (fun a => X a ^ 2) (C (C1 w a a / 2) * (X a * X a))) = 0 := by
      intro a
      simp [C1]
    rw [sum_eq_zero fun a _ => h1 a, zero_add]
    refine sum_congr rfl fun q hq => ?_
    have hne : q.1 ≠ q.2 := (mem_filter.1 hq).2.ne
    have h2 : C1 w q.2 q.1 = C1 w q.1 q.2 := by
      unfold C1
      rw [hsym q.2 q.1]
      simp only [eq_comm]
    rw [h2, ← map_add]
    have h3 : aeval (fun a => X a ^ 2) (C (C1 w q.1 q.2 / 2) * (X q.1 * X q.2) +
        C (C1 w q.1 q.2 / 2) * (X q.2 * X q.1)) =
        C (C1 w q.1 q.2) * (X q.1 ^ 2 * X q.2 ^ 2) := by
      simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq]
      rw [mul_comm (X q.2 ^ 2), ← add_mul, ← map_add, add_halves]
    rw [← map_add (aeval (fun a : Fin N => (X a : MvPolynomial (Fin N) ℂ) ^ 2)), h3]
    change _ = -(π (C (1 / 2)) * y q ^ 2)
    rw [hyx, hx]
    dsimp only
    rw [C1, if_neg hne]
    have h4 : (C (-(w q.1 q.2) ^ 2 / 2) : MvPolynomial (Fin N) ℂ) = -(C (1 / 2) * C (w q.1 q.2) ^ 2) := by
      rw [← map_pow, ← map_mul, ← map_neg]
      congr 1
      ring
    rw [h4]
    simp only [map_mul, map_neg, map_pow]
    ring
  -- exponentials of the two quadratic forms
  have hexp : ∀ p : MvPolynomial (Fin N) ℂ, p ^ (N + 1) ∈ I3 N →
      IsNilpotent.exp (π p) = π (∑ r ∈ range (N + 1), C ((r.factorial : ℂ)⁻¹) * p ^ r) := by
    intro p hp
    have h0 : π p ^ (N + 1) = 0 := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hp
    rw [IsNilpotent.exp_eq_sum h0, map_sum]
    refine sum_congr rfl fun r _ => ?_
    have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have h1 : (r.factorial : ℚ) • ((r.factorial : ℚ)⁻¹ • π p ^ r) = π p ^ r := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast r.factorial_ne_zero), one_smul]
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h1
    have h2 : π (C ((r.factorial : ℂ)⁻¹)) * (r.factorial : MvPolynomial (Fin N) ℂ ⧸ I3 N) = 1 := by
      rw [← map_natCast π, ← map_natCast (C : ℂ →+* MvPolynomial (Fin N) ℂ), ← map_mul, ← map_mul,
        inv_mul_cancel₀ hr, map_one, map_one]
    rw [map_mul, map_pow]
    linear_combination (π (C ((r.factorial : ℂ)⁻¹))) * h1 - ((r.factorial : ℚ)⁻¹ • π p ^ r) * h2
  have hmemW : Qf w ^ (N + 1) ∈ I3 N := hom_mem_I3 ((Qf_hom w).pow _) (by omega)
  have hmemC : sq (Qf (C1 w)) ^ (N + 1) ∈ I3 N := by
    have h : (sq (Qf (C1 w))).IsHomogeneous (2 * 2) := by
      refine (Qf_hom (C1 w)).aeval _ fun a => ?_
      exact isHomogeneous_X_pow a 2
    exact hom_mem_I3 (h.pow _) (by omega)
  have key : π (∏ q ∈ upairs N, (1 + monomial (pr q) (w q.1 q.2))) =
      π (expQf w * (∏ a : Fin N, (1 + monomial (Finsupp.single a 2) (-(1 / 2) : ℂ))) *
        sq (expQf (C1 w))) := by
    rw [map_prod, prod_congr rfl fun q _ => hfac q, prod_mul_distrib,
      ← exp_sum_nil (upairs N) y hynil, ← exp_sum_nil (upairs N) z hznil, ← hsqC]
    have h1 : ∑ q ∈ upairs N, y q = π (Qf w) + ∑ a, v a := by rw [hQw]; ring
    have hW : IsNilpotent (π (Qf w)) :=
      ⟨N + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hmemW⟩
    have h2 : ∀ a, IsNilpotent.exp (v a) = π (1 + monomial (Finsupp.single a 2) (-(1 / 2) : ℂ)) := by
      intro a
      rw [IsNilpotent.exp_eq_sum (hv2 a)]
      have : π (monomial (Finsupp.single a 2) (-(1 / 2) : ℂ)) = v a := by
        rw [hv, hx]
        dsimp only
        rw [← map_pow, ← map_mul, ← map_neg, X_pow_eq_monomial, C_mul_monomial, mul_one, map_neg]
      rw [map_add, map_one, this]
      simp [sum_range_succ]
    rw [h1, IsNilpotent.exp_add_of_commute (Commute.all _ _) hW (isNilpotent_sum fun a _ => hvnil a),
      exp_sum_nil _ v hvnil, prod_congr rfl fun a _ => h2 a, hexp _ hmemW, hexp _ hmemC, map_mul, map_mul,
      map_prod]
    unfold expQf sq
    simp only [map_sum, map_mul, map_pow, aeval_C, algebraMap_eq]
  have h := coeff_eq_of_mk key (ex (two univ)) (fun a => by
    rw [ex_apply, two, if_pos (mem_univ a)])
  rw [coeff_prod_pairs, coeff_mul_sq] at h
  rw [h]
  refine sum_congr rfl fun U _ => ?_
  rw [coeff_expQf (C1 w) (ind U) (by rw [sz_ind]; have := card_le_univ U; simp at this; omega), fct_ind,
    div_one, coeff_mul_half]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [coeff_expQf w (two _) (by
    rw [sz_two]; have := card_le_univ (Uᶜ \ A); simp only [Fintype.card_fin] at this; omega), fct_two]

end

end TwoFactorizations
