module

public import GrayFine.Capacity.Symmetric
public import Gray.VdW.SourceStableReindex

/-!
# Lemma 3.4

The variables are the edges. The product over one side of the elementary symmetric polynomials of the stars is
multiaffine and real stable; so is the product over the other side. Their coefficient pairing counts the subgraphs
with the prescribed degrees, and the coefficient inequality of Anari and Oveis Gharan bounds it below by the two
capacities, which are products of the one-variable bounds of `Symmetric`.
-/

@[expose] public section

open Finset Real MvPolynomial BeyondBethe SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace GrayFine
namespace Cap

section Stable

variable {σ : Type*} [Fintype σ]

/-- Elementary symmetric polynomial in the variables of `T`. -/
def ep (T : Finset σ) (k : ℕ) : MvPolynomial σ ℝ := ∑ S ∈ T.powersetCard k, ∏ i ∈ S, X i

/-- Real stability of the elementary symmetric functions, by the theorem of Gauss and Lucas. -/
lemma esymm_ne_zero (T : Finset σ) {k : ℕ} (hk : k ≤ T.card) (z : σ → ℂ) (hz : ∀ i, 0 < (z i).im) :
    ∑ S ∈ T.powersetCard k, ∏ i ∈ S, z i ≠ 0 := by
  set f : Polynomial ℂ := ∏ i ∈ T, (Polynomial.X + Polynomial.C (z i)) with hf
  have hH : Convex ℝ {w : ℂ | w.im < 0} := convex_halfSpace_im_lt 0
  have hmon : f.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
  have hdeg : f.natDegree = T.card := by
    rw [hf, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
    simp
  have hroot : ∀ g : Polynomial ℂ, (∀ w, g.IsRoot w → w.im < 0) → 0 < g.natDegree →
      ∀ w, g.derivative.IsRoot w → w.im < 0 := by
    intro g hg hpos w hw
    have hd0 : g.derivative ≠ 0 := by
      intro h
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h
      omega
    have h1 : w ∈ g.derivative.rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      exact ⟨hd0, by simpa using hw⟩
    have h2 := Polynomial.rootSet_derivative_subset_convexHull_rootSet
      (Polynomial.natDegree_pos_iff_degree_pos.mp hpos) h1
    refine convexHull_min ?_ hH h2
    intro x hx
    rw [Polynomial.mem_rootSet] at hx
    exact hg x (by simpa using hx.2)
  have hiter : ∀ m, m ≤ k → (∀ w, (Polynomial.derivative^[m] f).IsRoot w → w.im < 0) := by
    intro m
    induction m with
    | zero =>
      intro _ w hw
      rw [Function.iterate_zero_apply, hf, Polynomial.isRoot_prod] at hw
      obtain ⟨i, -, hi⟩ := hw
      have : w + z i = 0 := by simpa using hi
      have e : w = -z i := eq_neg_of_add_eq_zero_left this
      rw [e, Complex.neg_im]
      exact neg_neg_of_pos (hz i)
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply']
      refine hroot _ (ih (by omega)) ?_
      have hc : (Polynomial.derivative^[m] f).coeff (T.card - m) ≠ 0 := by
        rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (by omega), ← hdeg,
          hmon.coeff_natDegree, nsmul_eq_mul, mul_one]
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
      have := Polynomial.le_natDegree_of_ne_zero hc
      omega
  intro h0
  have hc : f.coeff k = ∑ S ∈ T.powersetCard (T.card - k), ∏ i ∈ S, z i := by
    have := Finset.prod_X_add_C_coeff T z hk
    rw [hf, this]
  -- apply the above to the complementary order
  have hk' : T.card - k ≤ T.card := Nat.sub_le _ _
  have key : (Polynomial.derivative^[T.card - k] f).eval 0 = 0 := by
    have hc' : f.coeff (T.card - k) = ∑ S ∈ T.powersetCard k, ∏ i ∈ S, z i := by
      have := Finset.prod_X_add_C_coeff T z hk'
      rw [hf, this, Nat.sub_sub_self hk]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, hc', h0, smul_zero]
  have hiter' : ∀ w, (Polynomial.derivative^[T.card - k] f).IsRoot w → w.im < 0 := by
    have all : ∀ m, m ≤ T.card → (∀ w, (Polynomial.derivative^[m] f).IsRoot w → w.im < 0) := by
      intro m
      induction m with
      | zero => exact fun _ => hiter 0 (Nat.zero_le _)
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply']
        refine hroot _ (ih (by omega)) ?_
        have hc : (Polynomial.derivative^[m] f).coeff (T.card - m) ≠ 0 := by
          rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (by omega), ← hdeg,
            hmon.coeff_natDegree, nsmul_eq_mul, mul_one]
          exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
        have := Polynomial.le_natDegree_of_ne_zero hc
        omega
    exact all _ hk'
  have := hiter' 0 key
  simp at this

lemma ep_stable {T : Finset σ} {k : ℕ} (hk : k ≤ T.card) : IsRealStable (ep T k) := by
  intro z hz
  have : (ep T k).eval₂ (algebraMap ℝ ℂ) z = ∑ S ∈ T.powersetCard k, ∏ i ∈ S, z i := by
    simp only [ep, eval₂_sum, eval₂_prod, eval₂_X]
  rw [this]
  exact esymm_ne_zero T hk z hz

lemma prod_stable {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial σ ℝ) (h : ∀ i ∈ s, IsRealStable (p i)) :
    IsRealStable (∏ i ∈ s, p i) := by
  induction s using Finset.induction with
  | empty =>
    intro z _
    simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

end Stable

/-! ## One side of the bipartite graph -/

section Side

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] (pj : σ → κ) (T : Finset κ) (b : κ → ℕ)

def star (u : κ) : Finset σ := univ.filter fun e => pj e = u

def poly : MvPolynomial σ ℝ := ∏ u ∈ T, ep (star pj u) (b u)

/-- The sets of variables with `b u` elements in each star. -/
def fam : Finset (Finset σ) := univ.filter fun S => ∀ u ∈ T, (S ∩ star pj u).card = b u

lemma mem_fam {S : Finset σ} : S ∈ fam pj T b ↔ ∀ u ∈ T, (S ∩ star pj u).card = b u := by
  unfold fam
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

def ex (S : Finset σ) : σ →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

lemma ex_apply (S : Finset σ) (i : σ) : ex S i = if i ∈ S then 1 else 0 := by
  rw [ex, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma ex_injective : Function.Injective (ex : Finset σ → σ →₀ ℕ) := by
  intro S S' h
  ext i
  have := congrArg (fun f : σ →₀ ℕ => f i) h
  simp only [ex_apply] at this
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp_all

variable (hpj : ∀ e, pj e ∈ T)
include hpj

lemma poly_eq : poly pj T b = ∑ S ∈ fam pj T b, monomial (ex S) 1 := by
  have hmono : ∀ S : Finset σ, ∏ i ∈ S, (X i : MvPolynomial σ ℝ) = monomial (ex S) 1 := by
    intro S
    rw [ex, monomial_sum_one]
    rfl
  unfold poly ep
  rw [prod_sum]
  have hdisj : ∀ f ∈ T.pi fun u => (star pj u).powersetCard (b u),
      (T.attach : Set {u // u ∈ T}).PairwiseDisjoint fun u => f u.1 u.2 := by
    intro f hf u _ u' _ huu
    rw [mem_pi] at hf
    refine disjoint_left.mpr fun e he he' => huu (Subtype.ext ?_)
    have h1 := (mem_powersetCard.mp (hf u.1 u.2)).1 he
    have h2 := (mem_powersetCard.mp (hf u'.1 u'.2)).1 he'
    simp only [star, mem_filter, mem_univ, true_and] at h1 h2
    rw [← h1, h2]
  have hsub : ∀ f ∈ T.pi fun u => (star pj u).powersetCard (b u), ∀ u (hu : u ∈ T),
      (T.attach.biUnion fun u => f u.1 u.2) ∩ star pj u = f u hu := by
    intro f hf u hu
    rw [mem_pi] at hf
    ext e
    simp only [mem_inter, mem_biUnion, mem_attach, true_and]
    constructor
    · rintro ⟨⟨⟨u', hu'⟩, he⟩, hs⟩
      have h1 := (mem_powersetCard.mp (hf u' hu')).1 he
      simp only [star, mem_filter, mem_univ, true_and] at h1 hs
      subst h1
      subst hs
      exact he
    · exact fun he => ⟨⟨⟨u, hu⟩, he⟩, (mem_powersetCard.mp (hf u hu)).1 he⟩
  refine sum_bij (fun f _ => T.attach.biUnion fun u => f u.1 u.2) ?_ ?_ ?_ ?_
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _, fun u hu => ?_⟩
    rw [hsub f hf u hu]
    exact (mem_powersetCard.mp (mem_pi.mp hf u hu)).2
  · intro f hf g hg h
    funext u hu
    rw [← hsub f hf u hu, ← hsub g hg u hu, h]
  · intro S hS
    have hS' := (mem_filter.mp hS).2
    have hmem : (fun u (_ : u ∈ T) => S ∩ star pj u) ∈ T.pi fun u => (star pj u).powersetCard (b u) :=
      mem_pi.mpr fun u hu => mem_powersetCard.mpr ⟨inter_subset_right, hS' u hu⟩
    refine ⟨_, hmem, ?_⟩
    ext e
    simp only [mem_biUnion, mem_attach, true_and, mem_inter, star, mem_filter, mem_univ]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨⟨pj e, hpj e⟩, h, rfl⟩⟩
  · intro f hf
    rw [← hmono, prod_biUnion (hdisj f hf)]

lemma coeff_poly (d : σ →₀ ℕ) : (poly pj T b).coeff d = if d ∈ (fam pj T b).image ex then 1 else 0 := by
  rw [poly_eq pj T b hpj, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    rw [sum_eq_single S (fun S' _ h' => if_neg fun e => h' (ex_injective e)) (fun h => absurd hS h), if_pos rfl]
  · exact sum_eq_zero fun S hS => if_neg fun e => h (mem_image.mpr ⟨S, hS, e⟩)

lemma support_poly : (poly pj T b).support = (fam pj T b).image ex := by
  ext d
  rw [mem_support_iff, coeff_poly pj T b hpj]
  split_ifs with h <;> simp [h]

lemma poly_nonneg : HasNonnegativeCoefficients (poly pj T b) := by
  intro d
  rw [coeff_poly pj T b hpj]
  split_ifs <;> norm_num

lemma poly_multiaffine : IsMultiaffine (poly pj T b) := by
  intro i
  rw [degreeOf_le_iff]
  intro m hm
  rw [support_poly pj T b hpj] at hm
  obtain ⟨S, -, rfl⟩ := mem_image.mp hm
  rw [ex_apply]
  split_ifs <;> omega

lemma poly_homogeneous : (poly pj T b).IsHomogeneous (∑ u ∈ T, b u) := by
  refine IsHomogeneous.prod _ _ _ fun u _ => ?_
  refine IsHomogeneous.sum _ _ _ fun S hS => ?_
  have h := IsHomogeneous.prod S (fun i => (X i : MvPolynomial σ ℝ)) (fun _ => 1) fun i _ => isHomogeneous_X ℝ i
  rw [sum_const, smul_eq_mul, mul_one, (mem_powersetCard.mp hS).2] at h
  exact h

end Side

/-- The sets counted by both sides. -/
def both {σ κ κ' : Type*} [Fintype σ] [DecidableEq σ] (pj : σ → κ) (T : Finset κ) (b : κ → ℕ) (pj' : σ → κ') (T' : Finset κ')
    (b' : κ' → ℕ) : Finset (Finset σ) := (fam pj T b).filter fun S => S ∈ fam pj' T' b'

lemma mem_both {σ κ κ' : Type*} [Fintype σ] [DecidableEq σ] (pj : σ → κ) (T : Finset κ) (b : κ → ℕ) (pj' : σ → κ') (T' : Finset κ')
    (b' : κ' → ℕ) (S : Finset σ) : S ∈ both pj T b pj' T' b' ↔ S ∈ fam pj T b ∧ S ∈ fam pj' T' b' := by
  unfold both
  exact mem_filter

lemma inner_eq {σ κ κ' : Type*} [Fintype σ] [DecidableEq σ] (pj : σ → κ) (T : Finset κ) (b : κ → ℕ) (pj' : σ → κ') (T' : Finset κ')
    (b' : κ' → ℕ) (hpj : ∀ e, pj e ∈ T) (hpj' : ∀ e, pj' e ∈ T') :
    coefficientInnerProduct (poly pj T b) (poly pj' T' b') = ((both pj T b pj' T' b').card : ℝ) := by
  have h1 : coefficientInnerProduct (poly pj T b) (poly pj' T' b') =
      ∑ d ∈ (poly pj T b).support.filter (fun d => d ∈ (poly pj' T' b').support),
        (poly pj T b).coeff d * (poly pj' T' b').coeff d := by
    unfold coefficientInnerProduct
    congr
  have e : (poly pj T b).support.filter (fun d => d ∈ (poly pj' T' b').support) =
      (both pj T b pj' T' b').image ex := by
    rw [support_poly pj T b hpj, support_poly pj' T' b' hpj']
    ext d
    simp only [mem_filter, mem_image, mem_both]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, S', hS', h⟩
      exact ⟨S, ⟨hS, ex_injective h ▸ hS'⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hS'⟩, rfl⟩
      exact ⟨⟨S, hS, rfl⟩, S, hS', rfl⟩
  rw [h1, e, sum_image fun S _ S' _ h => ex_injective h, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_both] at hS
  rw [coeff_poly pj T b hpj, coeff_poly pj' T' b' hpj', if_pos (mem_image_of_mem _ hS.1),
    if_pos (mem_image_of_mem _ hS.2), mul_one]

/-! ## Capacity of one side -/

lemma exp_vertexTerm {n k : ℕ} (h : k ≤ n) :
    exp (vertexTerm n k) = (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  have h1 : exp ((k : ℝ) * log ((k : ℝ) / n)) = ((k : ℝ) / n) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have : (0 : ℝ) < (k : ℝ) / n := div_pos (by exact_mod_cast hk) (by exact_mod_cast hk.trans_le h)
    rw [exp_nat_mul, exp_log this]
  have h2 : exp (((n - k : ℕ) : ℝ) * log (1 - (k : ℝ) / n)) = (1 - (k : ℝ) / n) ^ (n - k) := by
    rcases Nat.eq_zero_or_pos (n - k) with h0 | hk
    · rw [h0]
      simp
    have hkn : k < n := by omega
    have : (0 : ℝ) < 1 - (k : ℝ) / n := by
      have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hkn
      rw [sub_pos, div_lt_one hn]
      exact_mod_cast hkn
    rw [exp_nat_mul, exp_log this]
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos h
  unfold vertexTerm
  rw [exp_add, exp_add, exp_log hc, h1, h2]

lemma capacity_poly {σ κ : Type*} [Fintype σ] (pj : σ → κ) (T : Finset κ) (b : κ → ℕ) (hpj : ∀ e, pj e ∈ T)
    (α : σ → ℝ) (hα : ∀ e, 0 ≤ α e ∧ α e ≤ 1) (hsum : ∀ u ∈ T, ∑ e ∈ star pj u, α e = b u) :
    exp (∑ u ∈ T, (vertexTerm (star pj u).card (b u) + ∑ e ∈ star pj u, hh (α e))) ≤
      polynomialCapacity α (poly pj T b) := by
  refine le_csInf ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have hm : 0 < realMonomial z α := prod_pos fun e _ => rpow_pos_of_pos (hz e) _
  rw [le_div_iff₀ hm]
  have hsplit : realMonomial z α = ∏ u ∈ T, ∏ e ∈ star pj u, z e ^ α e :=
    (prod_fiberwise_of_maps_to (s := univ) (t := T) (g := pj) (fun e _ => hpj e) fun e => z e ^ α e).symm
  have heval : (poly pj T b).eval z = ∏ u ∈ T, Sym.es z (star pj u) (b u) := by
    simp only [poly, ep, map_prod, map_sum, eval_X, Sym.es]
  rw [hsplit, heval, exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun u _ => mul_nonneg (exp_pos _).le
    (prod_nonneg fun e _ => (rpow_pos_of_pos (hz e) _).le)) fun u hu => ?_
  have hk : b u ≤ (star pj u).card := by
    have h := sum_le_sum (s := star pj u) (f := α) (g := fun _ => (1 : ℝ)) fun e _ => (hα e).2
    rw [hsum u hu, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  rw [exp_add, exp_vertexTerm hk]
  exact Sym.es_ge hz (star pj u) (b u) α (fun e _ => hα e) (hsum u hu)

end Cap

set_option maxHeartbeats 1000000 in
/-- **Lemma 3.4.** -/
theorem capacity : Capacity := by
  intro α _ G c hc y hys hy01 hy0 b hyb
  set σ := {p : α × α // G.Adj p.1 p.2 ∧ c p.1 = true} with hσ
  set L : Finset α := univ.filter fun u => c u = true with hL
  set R : Finset α := univ.filter fun u => ¬ c u = true with hR
  set pjl : σ → α := fun e => e.1.1 with hpjl
  set pjr : σ → α := fun e => e.1.2 with hpjr
  have hcr : ∀ e : σ, ¬ c e.1.2 = true := by
    intro e h
    exact hc _ _ e.2.1 (e.2.2.trans h.symm)
  have hmemL : ∀ e : σ, pjl e ∈ L := fun e => mem_filter.mpr ⟨mem_univ _, e.2.2⟩
  have hmemR : ∀ e : σ, pjr e ∈ R := fun e => mem_filter.mpr ⟨mem_univ _, hcr e⟩
  set a : σ → ℝ := fun e => y e.1.1 e.1.2 with ha
  have ha01 : ∀ e, 0 ≤ a e ∧ a e ≤ 1 := fun e => hy01 _ _
  -- a sum over the star of a vertex is a sum over all vertices
  have hstarL : ∀ u ∈ L, ∀ g : α → ℝ, (∀ v, ¬ G.Adj u v → g v = 0) →
      ∑ e ∈ Cap.star pjl u, g e.1.2 = ∑ v, g v := by
    intro u hu g hg
    have hcu : c u = true := (mem_filter.mp hu).2
    rw [← sum_filter_of_ne (s := univ) (p := fun v => G.Adj u v) fun v _ h => by_contra fun h' => h (hg v h')]
    refine sum_bij (fun e _ => e.1.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      have h : e.1.1 = u := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, h ▸ e.2.1⟩
    · intro e he e' he' h
      have h1 : e.1.1 = u := (mem_filter.mp he).2
      have h2 : e'.1.1 = u := (mem_filter.mp he').2
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
    · intro v hv
      exact ⟨⟨(u, v), (mem_filter.mp hv).2, hcu⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hstarR : ∀ v ∈ R, ∀ g : α → ℝ, (∀ u, ¬ G.Adj v u → g u = 0) →
      ∑ e ∈ Cap.star pjr v, g e.1.1 = ∑ u, g u := by
    intro v hv g hg
    have hcv : ¬ c v = true := (mem_filter.mp hv).2
    rw [← sum_filter_of_ne (s := univ) (p := fun u => G.Adj v u) fun u _ h => by_contra fun h' => h (hg u h')]
    refine sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      have h : e.1.2 = v := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, h ▸ e.2.1.symm⟩
    · intro e he e' he' h
      have h1 : e.1.2 = v := (mem_filter.mp he).2
      have h2 : e'.1.2 = v := (mem_filter.mp he').2
      exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
    · intro u hu
      have hadj : G.Adj u v := ((mem_filter.mp hu).2).symm
      have hcu : c u = true := by
        have := hc u v hadj
        revert this hcv
        cases c u <;> cases c v <;> simp
      exact ⟨⟨(u, v), hadj, hcu⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hdegL : ∀ u ∈ L, (Cap.star pjl u).card = deg G u := by
    intro u hu
    have h := hstarL u hu (fun v => if G.Adj u v then 1 else 0) fun v h => if_neg h
    rw [sum_boole, sum_boole] at h
    have h' : (Cap.star pjl u).filter (fun e => G.Adj u e.1.2) = Cap.star pjl u :=
      filter_true_of_mem fun e he => by
        have h1 : e.1.1 = u := (mem_filter.mp he).2
        exact h1 ▸ e.2.1
    rw [h'] at h
    have h'' : (Cap.star pjl u).card = (univ.filter fun v => G.Adj u v).card := by exact_mod_cast h
    rw [h'']
    unfold deg
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hdegR : ∀ v ∈ R, (Cap.star pjr v).card = deg G v := by
    intro v hv
    have h := hstarR v hv (fun u => if G.Adj v u then 1 else 0) fun u h => if_neg h
    rw [sum_boole, sum_boole] at h
    have h' : (Cap.star pjr v).filter (fun e => G.Adj v e.1.1) = Cap.star pjr v :=
      filter_true_of_mem fun e he => by
        have h1 : e.1.2 = v := (mem_filter.mp he).2
        exact h1 ▸ e.2.1.symm
    rw [h'] at h
    have h'' : (Cap.star pjr v).card = (univ.filter fun u => G.Adj v u).card := by exact_mod_cast h
    rw [h'']
    unfold deg
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp
  have hsumL : ∀ u ∈ L, ∑ e ∈ Cap.star pjl u, a e = b u := by
    intro u hu
    have e1 : ∑ e ∈ Cap.star pjl u, a e = ∑ e ∈ Cap.star pjl u, y u e.1.2 :=
      sum_congr rfl fun e he => by
        have h1 : e.1.1 = u := (mem_filter.mp he).2
        simp only [ha, h1]
    rw [e1, hstarL u hu (fun v => y u v) fun v h => hy0 u v h, hyb]
  have hsumR : ∀ v ∈ R, ∑ e ∈ Cap.star pjr v, a e = b v := by
    intro v hv
    have e1 : ∑ e ∈ Cap.star pjr v, a e = ∑ e ∈ Cap.star pjr v, y v e.1.1 :=
      sum_congr rfl fun e he => by
        have h1 : e.1.2 = v := (mem_filter.mp he).2
        simp only [ha, h1]
        exact hys _ _
    rw [e1, hstarR v hv (fun u => y v u) fun u h => hy0 v u h, hyb]
  -- the two polynomials
  have hble : ∀ (pj : σ → α) (T : Finset α), (∀ u ∈ T, ∑ e ∈ Cap.star pj u, a e = b u) →
      ∀ u ∈ T, b u ≤ (Cap.star pj u).card := by
    intro pj T h u hu
    have h1 := sum_le_sum (s := Cap.star pj u) (f := a) (g := fun _ => (1 : ℝ)) fun e _ => (ha01 e).2
    rw [h u hu, sum_const, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have htot : ∀ (pj : σ → α) (T : Finset α), (∀ e, pj e ∈ T) → (∀ u ∈ T, ∑ e ∈ Cap.star pj u, a e = b u) →
      ∑ e, a e = ((∑ u ∈ T, b u : ℕ) : ℝ) := by
    intro pj T hm h
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := pj) (fun e _ => hm e) a, Nat.cast_sum]
    exact sum_congr rfl h
  have hdeq : ∑ u ∈ L, b u = ∑ v ∈ R, b v := by
    have := (htot pjl L hmemL hsumL).symm.trans (htot pjr R hmemR hsumR)
    exact_mod_cast this
  have key := anariOveisGharanStableCoefficient (σ := σ) (Cap.poly pjl L b) (Cap.poly pjr R b) (∑ u ∈ L, b u) a
    (Cap.poly_nonneg pjl L b hmemL) (Cap.poly_nonneg pjr R b hmemR)
    (Cap.poly_multiaffine pjl L b hmemL) (Cap.poly_multiaffine pjr R b hmemR)
    (Cap.prod_stable _ _ fun u hu => Cap.ep_stable (hble pjl L hsumL u hu))
    (Cap.prod_stable _ _ fun u hu => Cap.ep_stable (hble pjr R hsumR u hu))
    (Cap.poly_homogeneous pjl L b hmemL) (hdeq ▸ Cap.poly_homogeneous pjr R b hmemR) ha01
    (htot pjl L hmemL hsumL)
  rw [Cap.inner_eq pjl L b pjr R b hmemL hmemR] at key
  have capL := Cap.capacity_poly pjl L b hmemL a ha01 hsumL
  have capR := Cap.capacity_poly pjr R b hmemR a ha01 hsumR
  have hbd : stableBoundaryFactor a = exp (-∑ e, hh (a e)) := by
    rw [← sum_neg_distrib, exp_sum]
    unfold stableBoundaryFactor
    refine prod_congr rfl fun e _ => ?_
    have one : ∀ x : ℝ, 0 ≤ x → x ^ x = exp (x * log x) := by
      intro x hx
      rcases hx.eq_or_lt with h | h
      · rw [← h]
        simp
      rw [rpow_def_of_pos h, mul_comm]
    rw [one _ (ha01 e).1, one _ (sub_nonneg.mpr (ha01 e).2), ← exp_add]
    congr 1
    unfold hh
    ring
  -- the two halves
  set H := ∑ e, hh (a e) with hH
  have hHL : ∑ u ∈ L, ∑ e ∈ Cap.star pjl u, hh (a e) = H :=
    sum_fiberwise_of_maps_to (s := univ) (t := L) (g := pjl) (fun e _ => hmemL e) fun e => hh (a e)
  have hHR : ∑ v ∈ R, ∑ e ∈ Cap.star pjr v, hh (a e) = H :=
    sum_fiberwise_of_maps_to (s := univ) (t := R) (g := pjr) (fun e _ => hmemR e) fun e => hh (a e)
  have hh0 : hh 0 = 0 := by simp [hh]
  have htwo : ∑ u, ∑ v, hh (y u v) = 2 * H := by
    rw [← sum_filter_add_sum_filter_not univ (fun u => c u = true), two_mul]
    congr 1
    · rw [← hHL]
      refine sum_congr rfl fun u hu => ?_
      rw [← hstarL u hu (fun v => hh (y u v)) fun v h => by rw [hy0 u v h, hh0]]
      refine sum_congr rfl fun e he => ?_
      have h1 : e.1.1 = u := (mem_filter.mp he).2
      simp only [ha, h1]
    · rw [← hHR]
      refine sum_congr rfl fun v hv => ?_
      rw [← hstarR v hv (fun u => hh (y v u)) fun u h => by rw [hy0 v u h, hh0]]
      refine sum_congr rfl fun e he => ?_
      have h1 : e.1.2 = v := (mem_filter.mp he).2
      simp only [ha, h1]
      rw [hys]
  set VL := ∑ u ∈ L, vertexTerm (deg G u) (b u) with hVL
  set VR := ∑ v ∈ R, vertexTerm (deg G v) (b v) with hVR
  have hV : ∑ v, vertexTerm (deg G v) (b v) = VL + VR :=
    (sum_filter_add_sum_filter_not univ (fun u => c u = true) _).symm
  have eL : ∑ u ∈ L, (vertexTerm (Cap.star pjl u).card (b u) + ∑ e ∈ Cap.star pjl u, hh (a e)) = VL + H := by
    have h1 : ∑ u ∈ L, vertexTerm (Cap.star pjl u).card (b u) = VL := by
      rw [hVL]
      exact sum_congr rfl fun u hu => congrArg (fun n => vertexTerm n (b u)) (hdegL u hu)
    exact sum_add_distrib.trans (congrArg₂ (· + ·) h1 hHL)
  have eR : ∑ v ∈ R, (vertexTerm (Cap.star pjr v).card (b v) + ∑ e ∈ Cap.star pjr v, hh (a e)) = VR + H := by
    have h1 : ∑ v ∈ R, vertexTerm (Cap.star pjr v).card (b v) = VR := by
      rw [hVR]
      exact sum_congr rfl fun v hu => congrArg (fun n => vertexTerm n (b v)) (hdegR v hu)
    exact sum_add_distrib.trans (congrArg₂ (· + ·) h1 hHR)
  rw [eL] at capL
  rw [eR] at capR
  set N := (Cap.both pjl L b pjr R b).card with hN
  have main : exp (H + (VL + VR)) ≤ (N : ℝ) := by
    refine le_trans ?_ key
    rw [hbd]
    have : exp (H + (VL + VR)) = exp (-H) * exp (VL + H) * exp (VR + H) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left capL (exp_pos _).le) capR (exp_pos _).le
      (mul_nonneg (exp_pos _).le ((exp_pos _).le.trans capL))
  -- the sets counted are subgraphs with the prescribed degrees
  set F := univ.filter fun X : SimpleGraph α => X ≤ G ∧ ∀ v, deg X v = b v with hF
  have hNF : N ≤ F.card := by
    set φ : Finset σ → SimpleGraph α := fun S => SimpleGraph.fromRel fun u v => ∃ e ∈ S, e.1 = (u, v) with hφ
    have hadj : ∀ (S : Finset σ) u v, (φ S).Adj u v ↔ ∃ e ∈ S, e.1 = (u, v) ∨ e.1 = (v, u) := by
      intro S u v
      simp only [hφ, fromRel_adj]
      constructor
      · rintro ⟨-, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
        exacts [⟨e, he, Or.inl h⟩, ⟨e, he, Or.inr h⟩]
      · rintro ⟨e, he, h | h⟩
        · refine ⟨?_, Or.inl ⟨e, he, h⟩⟩
          have := e.2.1
          rw [h] at this
          exact this.ne
        · refine ⟨?_, Or.inr ⟨e, he, h⟩⟩
          have := e.2.1
          rw [h] at this
          exact this.ne'
    have hle : ∀ S, φ S ≤ G := by
      intro S u v h
      obtain ⟨e, -, h' | h'⟩ := (hadj S u v).mp h
      · have := e.2.1
        rw [h'] at this
        exact this
      · have := e.2.1
        rw [h'] at this
        exact this.symm
    have hrec : ∀ (S : Finset σ) (e : σ), (φ S).Adj e.1.1 e.1.2 ↔ e ∈ S := by
      intro S e
      rw [hadj]
      constructor
      · rintro ⟨e', he', h | h⟩
        · have : e' = e := Subtype.ext h
          exact this ▸ he'
        · have h1 := e'.2.2
          rw [h] at h1
          exact absurd h1 (hcr e)
      · exact fun he => ⟨e, he, Or.inl rfl⟩
    have hdegS : ∀ S ∈ Cap.both pjl L b pjr R b, ∀ w, deg (φ S) w = b w := by
      intro S hS w
      rw [Cap.mem_both] at hS
      have hS1 := (Cap.mem_fam pjl L b).mp hS.1
      have hS2 := (Cap.mem_fam pjr R b).mp hS.2
      have hdeg : deg (φ S) w = (univ.filter fun v => (φ S).Adj w v).card := by
        unfold deg
        rw [← Set.ncard_coe_finset]
        congr 1
        ext v
        simp
      have hno : ∀ v, ¬ G.Adj w v → (if (φ S).Adj w v then (1 : ℝ) else 0) = 0 :=
        fun v h => if_neg fun h' => h (hle S h')
      have hcount : ∑ v, (if (φ S).Adj w v then (1 : ℝ) else 0) = (deg (φ S) w : ℝ) := by
        rw [hdeg, sum_boole]
      have key2 : ∑ v, (if (φ S).Adj w v then (1 : ℝ) else 0) = b w := by
        by_cases hcw : c w = true
        · have hw : w ∈ L := mem_filter.mpr ⟨mem_univ _, hcw⟩
          rw [← hstarL w hw _ hno, ← hS1 w hw, inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun e he => ?_
          have h1 : e.1.1 = w := (mem_filter.mp he).2
          rw [← h1]
          simp only [hrec, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        · have hw : w ∈ R := mem_filter.mpr ⟨mem_univ _, hcw⟩
          rw [← hstarR w hw _ hno, ← hS2 w hw, inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun e he => ?_
          have h1 : e.1.2 = w := (mem_filter.mp he).2
          rw [← h1]
          simp only [(φ S).adj_comm e.1.2, hrec, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact_mod_cast hcount.symm.trans key2
    refine card_le_card_of_injOn φ (fun S hS => ?_) fun S _ S' _ h => ?_
    · exact mem_filter.mpr ⟨mem_univ _, hle S, hdegS S hS⟩
    · ext e
      rw [← hrec S e, ← hrec S' e, h]
  have hpos : (0 : ℝ) < N := (exp_pos _).trans_le main
  have hN0 : 0 < N := by exact_mod_cast hpos
  refine ⟨card_pos.mp (hN0.trans_le hNF), ?_⟩
  have e2 : (∑ u, ∑ v, hh (y u v)) / 2 + ∑ v, vertexTerm (deg G v) (b v) = H + (VL + VR) := by
    rw [htwo, hV]
    ring
  rw [e2, ← log_exp (H + (VL + VR))]
  exact log_le_log (exp_pos _) (main.trans (by exact_mod_cast hNF))

end GrayFine
