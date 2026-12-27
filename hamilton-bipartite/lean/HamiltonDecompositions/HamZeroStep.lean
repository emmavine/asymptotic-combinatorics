module

public import HamiltonDecompositions.HamZeroComb
public import HamiltonDecompositions.HamZeroCluster
public import TwoFactorizations.ZeroDiscStepB

/-!
# `clusterStep`

`Lpoly` is written with a Gaussian field on `2N` sites, tilted to the covariance `Γ = W (1 + W)⁻¹`, and the
minors of `K = Ω (1 - Ω)⁻¹`; then the abstract estimate of `HamZeroCluster` applies.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter Matrix Metric
open OneFactorizations (regs Ymat)
open OneFactorizations.ClusterExpansion (haf haf_wick haf_zero E mom gs hs us en beta beta_nonneg Bd Adm
  Adm2 conv ind e1 mom_en mom_gauss adm2_of_bound gs_bound en_bound hs_bound bd_of_norm mkSetup row_pow
  row_le_norm expand mk_conv mk_us mk_one hs_mul_gs)
open TwoFactorizations (bsize NormBound edgePairs pdens Ym norm_Ym det_log E_diff Ymat_row_zero)
open HamiltonDecompositions.HamZero
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-! ## The coefficient sequences -/

def d0 : ℕ → ℂ := Pi.single 0 1

abbrev cOne : ℕ → ℂ := OneFactorizations.ClusterExpansion.one

lemma conv_d0 (f : ℕ → ℂ) : conv d0 f = f := by
  funext m
  unfold conv d0
  rw [sum_eq_single (0, m)]
  · simp
  · intro q hq h
    have : q.1 ≠ 0 := by
      intro h0
      rw [HasAntidiagonal.mem_antidiagonal, h0, zero_add] at hq
      exact h (Prod.ext h0 hq)
    rw [Pi.single_eq_of_ne this, zero_mul]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (zero_add m)) h

lemma conv_one_hs : conv cOne hs = us := by
  have h : PowerSeries.mk (conv cOne hs) = PowerSeries.mk us := by rw [mk_conv, mk_one, mk_us]
  funext m
  simpa using congrArg (PowerSeries.coeff m) h

lemma conv_hs_gs : conv hs gs = en := by
  have h : PowerSeries.mk (conv hs gs) = PowerSeries.mk en := by rw [mk_conv, hs_mul_gs]
  funext m
  simpa using congrArg (PowerSeries.coeff m) h

lemma conv_assoc' (f g h : ℕ → ℂ) : conv (conv f g) h = conv f (conv g h) := by
  have e : PowerSeries.mk (conv (conv f g) h) = PowerSeries.mk (conv f (conv g h)) := by
    rw [mk_conv, mk_conv, mk_conv, mk_conv, mul_assoc]
  funext m
  simpa using congrArg (PowerSeries.coeff m) e

lemma adm2_fin {ρ : ℝ} (f : ℕ → ℂ) (s : Finset ℕ) (h : ∀ m ∉ s, f m = 0) : Adm2 ρ f :=
  summable_of_ne_finset_zero (s := s) fun m hm => by rw [h m hm, norm_zero, zero_mul, zero_mul]

lemma adm2_d0 (ρ : ℝ) : Adm2 ρ d0 := adm2_fin d0 {0} fun m hm => Pi.single_eq_of_ne (by simpa using hm) _

lemma adm2_one' (ρ : ℝ) : Adm2 ρ cOne := adm2_fin cOne (range 2) fun m hm => by
  rw [mem_range] at hm
  unfold cOne OneFactorizations.ClusterExpansion.one
  rw [if_neg (by omega)]

lemma gev_hs : TwoFactorizations.Gev 1 2 hs := fun m => by
  rw [one_mul]; exact hs_bound m

lemma adm2_hs {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ 1 / 16) : Adm2 ρ hs := gev_hs.adm2 zero_le_two h0 (by linarith)

lemma adm2_us {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ 1 / 16) : Adm2 ρ us := by
  have h8 : 8 * ρ ≤ 1 / 2 := by linarith
  refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun m => ?_)
    (OneFactorizations.ClusterExpansion.us_le h0) ((OneFactorizations.ClusterExpansion.bs_summable h0 h8).mul_left _))
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg h0 _)) (by positivity)

/-! ## The sites -/

/-- The covariance on the `2N` sites. -/
def W2 (Ω : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
  (fromBlocks 0 Ω Ω 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section W2

variable (Ω : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N)

lemma symm_s0 : finSumFinEquiv.symm (s0 i) = Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
lemma symm_s1 : finSumFinEquiv.symm (s1 i) = Sum.inr i := finSumFinEquiv_symm_apply_natAdd i

@[simp] lemma W2_00 : W2 Ω (s0 i) (s0 j) = 0 := by simp [W2, symm_s0]
@[simp] lemma W2_01 : W2 Ω (s0 i) (s1 j) = Ω i j := by simp [W2, symm_s0, symm_s1]
@[simp] lemma W2_10 : W2 Ω (s1 i) (s0 j) = Ω i j := by simp [W2, symm_s0, symm_s1]
@[simp] lemma W2_11 : W2 Ω (s1 i) (s1 j) = 0 := by simp [W2, symm_s1]

end W2

lemma sum_sites {M : Type*} [AddCommMonoid M] (f : Fin (N + N) → M) :
    ∑ a, f a = ∑ i, f (s0 i) + ∑ i, f (s1 i) := Fin.sum_univ_add f

lemma prod_sites {M : Type*} [CommMonoid M] (f : Fin (N + N) → M) :
    ∏ a, f a = (∏ i, f (s0 i)) * ∏ i, f (s1 i) := Fin.prod_univ_add f

lemma site_ind (P : Fin (N + N) → Prop) (h0 : ∀ i, P (s0 i)) (h1 : ∀ i, P (s1 i)) (a) : P a := by
  rcases site_cases a with h | h <;> rw [h]
  exacts [h0 _, h1 _]

lemma W2_symm {Ω : Matrix (Fin N) (Fin N) ℂ} (h : ∀ a b, Ω a b = Ω b a) (a b : Fin (N + N)) :
    W2 Ω a b = W2 Ω b a := by
  induction a using site_ind <;> induction b using site_ind <;> simp [h]

lemma W2_row_zero {Ω : Matrix (Fin N) (Fin N) ℂ} (h : ∀ a b, Ω a b = Ω b a) (hr : ∀ a, ∑ b, Ω a b = 0)
    (d : Fin (N + N)) : ∑ c, W2 Ω c d = 0 := by
  have hc : ∀ j, ∑ i, Ω i j = 0 := fun j => by
    rw [← hr j]; exact sum_congr rfl fun i _ => h i j
  induction d using site_ind <;> rw [sum_sites] <;> simp [hc]

lemma norm_le_of_mulVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Fin M → ℂ, ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]
  exact h x.ofLp

lemma sum_sq_mulVec (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  have h := OneFactorizations.ClusterExpansion.norm_mulVec_le A x
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)] at h2

lemma norm_W2 (Ω : Matrix (Fin N) (Fin N) ℂ) : ‖W2 Ω‖ ≤ ‖Ω‖ := by
  refine norm_le_of_mulVec _ (norm_nonneg _) fun x => ?_
  set x0 : Fin N → ℂ := fun i => x (s0 i) with hx0
  set x1 : Fin N → ℂ := fun i => x (s1 i) with hx1
  have e0 : ∀ i, (W2 Ω *ᵥ x) (s0 i) = (Ω *ᵥ x1) i := fun i => by
    simp only [mulVec, dotProduct, sum_sites, W2_00, W2_01, zero_mul, sum_const_zero, zero_add, hx1]
  have e1' : ∀ i, (W2 Ω *ᵥ x) (s1 i) = (Ω *ᵥ x0) i := fun i => by
    simp only [mulVec, dotProduct, sum_sites, W2_10, W2_11, zero_mul, sum_const_zero, add_zero, hx0]
  rw [sum_sites, sum_sites (fun a => ‖x a‖ ^ 2)]
  simp only [e0, e1']
  refine (add_le_add (sum_sq_mulVec Ω x1) (sum_sq_mulVec Ω x0)).trans_eq ?_
  simp only [hx0, hx1]
  ring

lemma W2_row {Ω : Matrix (Fin N) (Fin N) ℂ} {T : ℝ} (h : ∀ a, ∑ b, ‖Ω a b‖ ≤ T) (a : Fin (N + N)) :
    ∑ b, ‖W2 Ω a b‖ ≤ T := by
  induction a using site_ind <;> rw [sum_sites] <;> simpa using h _

/-! ## The expectation of `∏ (1 + a) (1 + b)` -/

/-- The arcs with sources `A` and targets `B`. -/
def MAB (Ω : Matrix (Fin N) (Fin N) ℂ) (A B : Finset (Fin N)) : ℂ :=
  ∑ D ∈ (arcsIn univ).filter (fun D => D.image Prod.fst = A ∧ D.image Prod.snd = B), ∏ q ∈ D, Ω q.1 q.2

/-- The set of sites with first components in `A` and second in `B`. -/
def USet (A B : Finset (Fin N)) : Finset (Fin (N + N)) := A.image s0 ∪ B.image s1

lemma mem_U0 (A B : Finset (Fin N)) (i : Fin N) : s0 i ∈ USet A B ↔ i ∈ A := by
  simp [USet, s0_inj.eq_iff, s1_ne_s0]

lemma mem_U1 (A B : Finset (Fin N)) (i : Fin N) : s1 i ∈ USet A B ↔ i ∈ B := by
  simp [USet, s1_inj.eq_iff, s0_ne_s1]

lemma haf_step (Ω : Matrix (Fin N) (Fin N) ℂ) (hsym : ∀ a b, Ω a b = Ω b a) (U : Finset (Fin (N + N)))
    {c : Fin (N + N)} (hc : c ∈ U) :
    haf (W2 Ω) (ind U) = ∑ d ∈ U.erase c, W2 Ω c d * haf (W2 Ω) (ind ((U.erase c).erase d)) := by
  have h1 : ind U = ind (U.erase c) + e1 c := by
    funext a
    by_cases ha : a = c
    · subst ha; simp [ind, e1, hc]
    · simp [ind, e1, ha]
  rw [h1, haf_wick _ (W2_symm hsym), sum_ite_eq_zero]
  refine sum_congr rfl fun d hd => ?_
  have h2 : ind (U.erase c) d = 1 := by simp only [ind, if_pos hd]
  have h3 : ind (U.erase c) - e1 d = ind ((U.erase c).erase d) := by
    funext a
    by_cases ha : a = d
    · subst ha
      simp [ind, e1, hd]
    · simp [ind, e1, ha]
  rw [h2, h3, Nat.cast_one, mul_one]
where
  sum_ite_eq_zero : ∑ d, W2 Ω c d * (ind (U.erase c) d : ℂ) * haf (W2 Ω) (ind (U.erase c) - e1 d) =
      ∑ d ∈ U.erase c, W2 Ω c d * (ind (U.erase c) d : ℂ) * haf (W2 Ω) (ind (U.erase c) - e1 d) := by
    symm
    refine sum_subset (subset_univ _) fun d _ hd => ?_
    have : ind (U.erase c) d = 0 := by simp only [ind, if_neg hd]
    rw [this, Nat.cast_zero, mul_zero, zero_mul]

lemma MAB_empty (Ω : Matrix (Fin N) (Fin N) ℂ) (B : Finset (Fin N)) : MAB Ω ∅ B = if B = ∅ then 1 else 0 := by
  have h : (arcsIn (univ : Finset (Fin N))).filter (fun D => D.image Prod.fst = ∅ ∧ D.image Prod.snd = B) =
      if B = ∅ then {∅} else ∅ := by
    ext D
    rw [mem_filter, image_eq_empty]
    split_ifs with hB
    · rw [mem_singleton]
      refine ⟨fun h => h.2.1, fun h => ?_⟩
      subst h
      refine ⟨mem_arcsIn.2 ⟨by simp, by simp, by simp, by simp⟩, rfl, by rw [hB, image_empty]⟩
    · simp only [notMem_empty, iff_false, not_and]
      intro _ h
      subst h
      rw [image_empty]
      exact Ne.symm hB
  unfold MAB
  rw [h]
  split_ifs
  · rw [sum_singleton, prod_empty]
  · rw [sum_empty]

/-- The recursion of the sum over arcs. -/
lemma MAB_step (Ω : Matrix (Fin N) (Fin N) ℂ) (hd : ∀ v, Ω v v = 0) (A B : Finset (Fin N)) {a : Fin N}
    (ha : a ∈ A) : MAB Ω A B = ∑ b ∈ B, Ω a b * MAB Ω (A.erase a) (B.erase b) := by
  set F : Finset (Fin N) → Finset (Fin N) → Finset (Finset (Fin N × Fin N)) := fun A B =>
    (arcsIn univ).filter fun D => D.image Prod.fst = A ∧ D.image Prod.snd = B with hF
  have key : ∀ D ∈ F A B, ∃ b ∈ B, (a, b) ∈ D := by
    intro D hD
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hD
    rw [← h1, mem_image] at ha
    obtain ⟨q, hq, hqa⟩ := ha
    refine ⟨q.2, h2 ▸ mem_image_of_mem _ hq, ?_⟩
    rwa [← hqa]
  have hsplit : F A B = B.biUnion fun b => (F A B).filter fun D => (a, b) ∈ D := by
    ext D
    rw [mem_biUnion]
    constructor
    · intro hD
      obtain ⟨b, hb, h⟩ := key D hD
      exact ⟨b, hb, mem_filter.2 ⟨hD, h⟩⟩
    · rintro ⟨b, -, h⟩
      exact (mem_filter.1 h).1
  have hdisj : (B : Set (Fin N)).PairwiseDisjoint fun b => (F A B).filter fun D => (a, b) ∈ D := by
    intro b _ b' _ hne
    refine disjoint_left.2 fun D h h' => hne ?_
    obtain ⟨hD, h1⟩ := mem_filter.1 h
    have h2 := (mem_filter.1 h').2
    have hP := (mem_arcsIn.1 (mem_filter.1 hD).1).2
    exact congrArg Prod.snd (hP.2.1 (mem_coe.2 h1) (mem_coe.2 h2) rfl)
  change ∑ D ∈ F A B, ∏ q ∈ D, Ω q.1 q.2 = _
  rw [hsplit, sum_biUnion hdisj]
  refine sum_congr rfl fun b hb => ?_
  change _ = Ω a b * ∑ D ∈ F (A.erase a) (B.erase b), ∏ q ∈ D, Ω q.1 q.2
  by_cases hab : a = b
  · rw [← hab, hd, zero_mul]
    refine sum_eq_zero fun D hD => ?_
    obtain ⟨hD1, h⟩ := mem_filter.1 hD
    exact absurd rfl ((mem_arcsIn.1 (mem_filter.1 hD1).1).2.1 _ h)
  rw [mul_sum]
  have hnot : ∀ D ∈ F (A.erase a) (B.erase b), (a, b) ∉ D := by
    intro D hD h
    have h1 := (mem_filter.1 hD).2.1
    have h2 : a ∈ D.image Prod.fst := mem_image.2 ⟨(a, b), h, rfl⟩
    rw [h1] at h2
    exact (mem_erase.1 h2).1 rfl
  symm
  refine sum_bij (fun D _ => insert (a, b) D) (fun D hD => ?_) (fun D1 h1 D2 h2 h => ?_)
    (fun D hD => ?_) fun D hD => ?_
  · obtain ⟨hDa, h1, h2⟩ := mem_filter.1 hD
    obtain ⟨-, hP⟩ := mem_arcsIn.1 hDa
    have n1 : ∀ q ∈ D, q.1 ≠ a := fun q hq h => by
      have h3 : q.1 ∈ D.image Prod.fst := mem_image_of_mem _ hq
      rw [h1, h] at h3
      exact (mem_erase.1 h3).1 rfl
    have n2 : ∀ q ∈ D, q.2 ≠ b := fun q hq h => by
      have h3 : q.2 ∈ D.image Prod.snd := mem_image_of_mem _ hq
      rw [h2, h] at h3
      exact (mem_erase.1 h3).1 rfl
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_arcsIn.2 ⟨fun q _ => ⟨mem_univ _, mem_univ _⟩, ?_, ?_, ?_⟩, ?_, ?_⟩,
      mem_insert_self _ _⟩
    · intro q hq
      rcases mem_insert.1 hq with rfl | h
      exacts [hab, hP.1 q h]
    · intro x hx y hy hxy
      rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx' <;> rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy'
      · rfl
      · exact absurd hxy.symm (n1 y hy')
      · exact absurd hxy (n1 x hx')
      · exact hP.2.1 (mem_coe.2 hx') (mem_coe.2 hy') hxy
    · intro x hx y hy hxy
      rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx' <;> rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy'
      · rfl
      · exact absurd hxy.symm (n2 y hy')
      · exact absurd hxy (n2 x hx')
      · exact hP.2.2 (mem_coe.2 hx') (mem_coe.2 hy') hxy
    · rw [image_insert, h1]
      exact insert_erase ha
    · rw [image_insert, h2]
      exact insert_erase hb
  · have := congrArg (fun X => Finset.erase X (a, b)) h
    simpa only [erase_insert (hnot D1 h1), erase_insert (hnot D2 h2)] using this
  · obtain ⟨hD1, hmem⟩ := mem_filter.1 hD
    obtain ⟨hDa, h1, h2⟩ := mem_filter.1 hD1
    obtain ⟨-, hP⟩ := mem_arcsIn.1 hDa
    refine ⟨D.erase (a, b), mem_filter.2 ⟨mem_arcsIn.2 ⟨fun q _ => ⟨mem_univ _, mem_univ _⟩,
      hP.mono (erase_subset _ _)⟩, ?_, ?_⟩, insert_erase hmem⟩
    · ext x
      rw [mem_image, mem_erase, ← h1, mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hne, hqD⟩ := mem_erase.1 hq
        exact ⟨fun h => hne (hP.2.1 (mem_coe.2 hqD) (mem_coe.2 hmem) h), q, hqD, rfl⟩
      · rintro ⟨hne, q, hq, rfl⟩
        exact ⟨q, mem_erase.2 ⟨fun h => hne (by rw [h]), hq⟩, rfl⟩
    · ext x
      rw [mem_image, mem_erase, ← h2, mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hne, hqD⟩ := mem_erase.1 hq
        exact ⟨fun h => hne (hP.2.2 (mem_coe.2 hqD) (mem_coe.2 hmem) h), q, hqD, rfl⟩
      · rintro ⟨hne, q, hq, rfl⟩
        exact ⟨q, mem_erase.2 ⟨fun h => hne (by rw [h]), hq⟩, rfl⟩
  · rw [prod_insert (hnot D hD)]

lemma haf_U (Ω : Matrix (Fin N) (Fin N) ℂ) (hsym : ∀ a b, Ω a b = Ω b a) (hd : ∀ v, Ω v v = 0)
    (A B : Finset (Fin N)) : haf (W2 Ω) (ind (USet A B)) = MAB Ω A B := by
  induction A using Finset.strongInduction generalizing B with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [MAB_empty]
      split_ifs with hB
      · have : ind (USet (∅ : Finset (Fin N)) B) = 0 := by
          funext x
          simp [ind, USet, hB]
        rw [this]; exact haf_zero _
      · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hB
        rw [haf_step Ω hsym (USet ∅ B) ((mem_U1 _ _ _).2 hb)]
        refine sum_eq_zero fun d hd' => ?_
        obtain ⟨-, hdU⟩ := mem_erase.1 hd'
        have : W2 Ω (s1 b) d = 0 := by
          unfold USet at hdU
          rw [image_empty, empty_union, mem_image] at hdU
          obtain ⟨j, -, rfl⟩ := hdU
          exact W2_11 _ _ _
        rw [this, zero_mul]
    · have hc : s0 a ∈ USet A B := (mem_U0 _ _ _).2 ha
      have himg : (USet A B).erase (s0 a) = USet (A.erase a) B := by
        ext x
        induction x using site_ind with
        | h0 i => simp [mem_U0, s0_inj.eq_iff]
        | h1 i => simp [mem_U1, s1_ne_s0]
      have himg1 : ∀ b, (USet (A.erase a) B).erase (s1 b) = USet (A.erase a) (B.erase b) := by
        intro b
        ext x
        induction x using site_ind with
        | h0 i => simp [mem_U0, s0_ne_s1]
        | h1 i => simp [mem_U1, s1_inj.eq_iff]
      rw [haf_step Ω hsym _ hc, himg, MAB_step Ω hd A B ha]
      unfold USet
      rw [sum_union, sum_image s0_inj.injOn, sum_image s1_inj.injOn]
      · rw [sum_eq_zero fun i _ => by rw [W2_00, zero_mul], zero_add]
        refine sum_congr rfl fun b _ => ?_
        rw [W2_01]
        change Ω a b * haf (W2 Ω) (ind ((USet (A.erase a) B).erase (s1 b))) = _
        rw [himg1, ih _ (erase_ssubset ha)]
      · refine disjoint_left.2 fun x h h' => ?_
        obtain ⟨i, -, rfl⟩ := mem_image.1 h
        obtain ⟨j, -, h''⟩ := mem_image.1 h'
        exact s1_ne_s0 _ _ h''

/-- **`E_W ∏_{v ∈ T} (1 + a_v) (1 + b_v) = PI(T)`.** -/
lemma E_W2 (Ω : Matrix (Fin N) (Fin N) ℂ) (hsym : ∀ a b, Ω a b = Ω b a) (hd : ∀ v, Ω v v = 0)
    (T : Finset (Fin N)) :
    E (W2 Ω) (fun a => if vtx a ∈ T then cOne else d0) = PI Ω T := by
  set φ : Fin (N + N) → ℕ → ℂ := fun a => if vtx a ∈ T then cOne else d0 with hφ
  set I : Finset (Finset (Fin N) × Finset (Fin N)) := T.powerset ×ˢ T.powerset with hI
  have hinj : Set.InjOn (fun p : Finset (Fin N) × Finset (Fin N) => ind (USet p.1 p.2)) I := by
    intro p _ q _ h
    have key : ∀ x, x ∈ USet p.1 p.2 ↔ x ∈ USet q.1 q.2 := fun x => by
      have := congrFun h x
      unfold ind at this
      by_cases h1 : x ∈ USet p.1 p.2 <;> by_cases h2 : x ∈ USet q.1 q.2 <;> simp_all
    refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
    · rw [← mem_U0 p.1 p.2, ← mem_U0 q.1 q.2, key]
    · rw [← mem_U1 p.1 p.2, ← mem_U1 q.1 q.2, key]
  have hval : ∀ p ∈ I, (∏ a, φ a (ind (USet p.1 p.2) a)) * haf (W2 Ω) (ind (USet p.1 p.2)) = MAB Ω p.1 p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_powerset] at h1 h2
    have : ∀ a, φ a (ind (USet p.1 p.2) a) = 1 := by
      intro a
      have hsub : a ∈ USet p.1 p.2 → vtx a ∈ T := by
        induction a using site_ind with
        | h0 i => rw [mem_U0, vtx_s0]; exact fun h => h1 h
        | h1 i => rw [mem_U1, vtx_s1]; exact fun h => h2 h
      simp only [hφ]
      unfold ind
      by_cases hU : a ∈ USet p.1 p.2
      · rw [if_pos hU, if_pos (hsub hU)]; rfl
      · rw [if_neg hU]
        split_ifs
        · rfl
        · exact Pi.single_eq_same _ _
    rw [prod_eq_one fun a _ => this a, one_mul, haf_U Ω hsym hd]
  have hsupp : ∀ n : Fin (N + N) → ℕ, n ∉ I.image (fun p => ind (USet p.1 p.2)) →
      (∏ a, φ a (n a)) * haf (W2 Ω) n = 0 := by
    intro n hn
    by_contra h0
    have h1 := prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
    have hle : ∀ a, n a ≤ 1 ∧ (n a = 1 → vtx a ∈ T) := by
      intro a
      have h2 := h1 a (mem_univ a)
      simp only [hφ] at h2
      split_ifs at h2 with hT
      · refine ⟨?_, fun _ => hT⟩
        by_contra h3
        exact h2 (by unfold cOne OneFactorizations.ClusterExpansion.one; rw [if_neg h3])
      · have : n a = 0 := by
          by_contra h3
          exact h2 (Pi.single_eq_of_ne h3 _)
        omega
    refine hn (mem_image.2 ⟨(univ.filter fun i => n (s0 i) = 1, univ.filter fun i => n (s1 i) = 1), ?_, ?_⟩)
    · refine mem_product.2 ⟨mem_powerset.2 fun i hi => ?_, mem_powerset.2 fun i hi => ?_⟩
      · have := (hle (s0 i)).2 (mem_filter.1 hi).2
        rwa [vtx_s0] at this
      · have := (hle (s1 i)).2 (mem_filter.1 hi).2
        rwa [vtx_s1] at this
    · funext a
      have := (hle a).1
      induction a using site_ind with
      | h0 i =>
        simp only [ind, mem_U0, mem_filter, mem_univ, true_and]
        split_ifs <;> omega
      | h1 i =>
        simp only [ind, mem_U1, mem_filter, mem_univ, true_and]
        split_ifs <;> omega
  unfold E
  rw [tsum_eq_sum hsupp, sum_image hinj, sum_congr rfl hval]
  unfold PI
  rw [← sum_fiberwise_of_maps_to (g := fun D : Finset (Fin N × Fin N) => (D.image Prod.fst, D.image Prod.snd))
    (t := I)]
  swap
  · intro D hD
    obtain ⟨h, -⟩ := mem_arcsIn.1 hD
    refine mem_product.2 ⟨mem_powerset.2 fun x hx => ?_, mem_powerset.2 fun x hx => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx; exact (h q hq).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx; exact (h q hq).2
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  rw [mem_powerset] at h1 h2
  unfold MAB
  refine sum_congr ?_ fun _ _ => rfl
  ext D
  rw [mem_filter, mem_filter, mem_arcsIn, mem_arcsIn, Prod.ext_iff]
  constructor
  · rintro ⟨⟨-, hP⟩, e1', e2'⟩
    refine ⟨⟨fun q hq => ⟨h1 ?_, h2 ?_⟩, hP⟩, e1', e2'⟩
    · rw [← e1']; exact mem_image_of_mem _ hq
    · rw [← e2']; exact mem_image_of_mem _ hq
  · rintro ⟨⟨-, hP⟩, e1', e2'⟩
    exact ⟨⟨fun q _ => ⟨mem_univ _, mem_univ _⟩, hP⟩, e1', e2'⟩

/-! ## The representation -/

/-- The change of covariance. -/
lemma E_tilt {M : ℕ} (W Γ : Fin M → Fin M → ℂ) (hWs : ∀ a b, W a b = W b a) (hΓs : ∀ a b, Γ a b = Γ b a)
    (hrow : ∀ d, ∑ c, W c d = 0) {δ ρ : ℝ} (hδ : 0 < δ) (hW : Bd W δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hsolve : ∀ y v : Fin M → ℂ, (∀ c, y c = ∑ d, W c d * (v d - y d)) → ∀ c, y c = ∑ d, Γ c d * v d)
    (f : Fin M → ℕ → ℂ) (hf : ∀ a, Adm2 ρ (f a)) (hfh : ∀ a, Adm2 ρ (conv (f a) hs)) :
    E W f = mom W gs 0 * E Γ (fun a => conv (f a) hs) := by
  have hen : Adm2 ρ en := adm2_of_bound en_bound hρ0.le (by linarith)
  have hgs : Adm2 ρ gs := adm2_of_bound gs_bound hρ0.le (by linarith)
  have hgs' : Adm2 (2 * ρ) gs := adm2_of_bound gs_bound (by positivity) (by linarith)
  have s1 : E W f = E W (fun a => conv (f a) en) := by
    rw [TwoFactorizations.E_conv_sites hδ hW hρ f en hf hen]
    refine tsum_congr fun n => ?_
    rw [mom_en hWs hrow hδ hW hρ hen]
  have s2 : E W (fun a => conv (f a) en) = E W (fun a => conv (conv (f a) hs) gs) := by
    congr 1
    funext a
    rw [conv_assoc', conv_hs_gs]
  have s3 : E W (fun a => conv (conv (f a) hs) gs) = mom W gs 0 * E Γ (fun a => conv (f a) hs) := by
    rw [TwoFactorizations.E_conv_sites hδ hW hρ _ gs hfh hgs]
    unfold E
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mom_gauss hWs hΓs hδ hW hρ hρ0 hgs hgs' hsolve]
    ring
  rw [s1, s2, s3]

/-- `X(V)` for the covariance `Γ` and the matrix `K`. -/
def Xf (Γ : Fin (N + N) → Fin (N + N) → ℂ) (K : Fin N → Fin N → ℂ) (V : Finset (Fin N)) : ℂ :=
  ∑ S ∈ V.powerset, dK K S * ∑ R ∈ S.powerset, (-1) ^ R.card * E Γ (phiH us hs V R 0)

/-- **The representation of `Lpoly`.** -/
lemma rep (B : Fin N → Fin N → ℂ) (Ω K : Matrix (Fin N) (Fin N) ℂ) (Γ : Fin (N + N) → Fin (N + N) → ℂ)
    (z : ℂ) (hΩ : ∀ a b, Ω a b = z * B a b) (hsym : ∀ a b, Ω a b = Ω b a) (hd : ∀ v, Ω v v = 0)
    (hrow : ∀ a, ∑ b, Ω a b = 0) (hK : (1 - Ω) * (1 + K) = 1) (hΓs : ∀ a b, Γ a b = Γ b a)
    {δ ρ : ℝ} (hδ : 0 < δ) (hW : Bd (W2 Ω) δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 16)
    (hsolve : ∀ y v : Fin (N + N) → ℂ, (∀ c, y c = ∑ d, W2 Ω c d * (v d - y d)) →
      ∀ c, y c = ∑ d, Γ c d * v d) :
    (Lpoly B).eval z = (1 - Ω).det * mom (W2 Ω) gs 0 * Xf Γ K univ := by
  set Q : Finset (Fin N) → ℂ := fun R => E Γ (phiH us hs univ R 0) with hQ
  have hPI : ∀ R : Finset (Fin N), PI Ω Rᶜ = mom (W2 Ω) gs 0 * Q R := by
    intro R
    rw [← E_W2 Ω hsym hd]
    set f : Fin (N + N) → ℕ → ℂ := fun a => if vtx a ∈ Rᶜ then cOne else d0 with hf
    have hfh : ∀ a, conv (f a) hs = phiH us hs univ R 0 a := by
      intro a
      unfold phiH
      by_cases h : vtx a ∈ R
      · rw [if_pos h]
        simp only [hf, mem_compl, h, not_true_eq_false, if_false, conv_d0]
      · rw [if_neg h, if_pos (mem_univ _)]
        simp only [hf, mem_compl, h, not_false_eq_true, if_true, conv_one_hs]
    have hf1 : ∀ a, Adm2 ρ (f a) := fun a => by
      simp only [hf]; split_ifs
      exacts [adm2_one' ρ, adm2_d0 ρ]
    have hf2 : ∀ a, Adm2 ρ (conv (f a) hs) := fun a => by
      by_cases h : vtx a ∈ R
      · simp only [hf, mem_compl, h, not_true_eq_false, if_false, conv_d0]
        exact adm2_hs hρ0.le hρ1
      · simp only [hf, mem_compl, h, not_false_eq_true, if_true, conv_one_hs]
        exact adm2_us hρ0.le hρ1
    rw [E_tilt (W2 Ω) Γ (W2_symm hsym) hΓs (W2_row_zero hsym hrow) hδ hW hρ hρ0 hρ1 hsolve f hf1 hf2,
      funext hfh]
  have hL : (Lpoly B).eval z = ∑ S ∈ LF N, 2 ^ pathsS S * ∏ q ∈ S, Ω q.1 q.2 := by
    unfold Lpoly
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun S _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
    congr 1
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun q _ => by rw [hΩ, mul_comm]
  have hdet : ∀ R : Finset (Fin N), (-1 : ℂ) ^ R.card *
      ((1 - Ω).det * ∑ S ∈ univ.filter (fun S => R ⊆ S), dK K S) =
        (Matrix.of fun i j : R => -Ω i.1 j.1).det := by
    intro R
    have e : (Matrix.of fun i j : R => -Ω i.1 j.1) = -(Matrix.of fun i j : R => Ω i.1 j.1) := rfl
    rw [e, det_neg, Fintype.card_coe]
    congr 1
    exact sum_det_above Ω K hK R
  rw [hL, ← sum_det_PI Ω hsym hd]
  have hX : Xf Γ K univ = ∑ R : Finset (Fin N), (-1 : ℂ) ^ R.card * Q R *
      ∑ S ∈ univ.filter (fun S => R ⊆ S), dK K S := by
    unfold Xf
    simp only [mul_sum, sum_filter]
    rw [powerset_univ, sum_comm' (t' := univ) (s' := fun R => univ.filter fun S => R ⊆ S)]
    · refine sum_congr rfl fun R _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      split_ifs
      · simp only [hQ]; ring
      · rw [mul_zero]
    · intro S R
      simp [mem_powerset]
  rw [hX, mul_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [hPI, ← hdet R]
  ring

end

end HamiltonDecompositions
