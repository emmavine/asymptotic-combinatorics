module

public import DenseHost.Blocks.TypFinal

@[expose] public section

/-!
# `StepPerm`, part 1: the field `Phi` and its bounds
-/

namespace DenseHost.Blocks

open Finset Equiv MeasureTheory Filter Matrix OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

variable {N k M : ℕ}

/-! ## Real matching sums -/

/-- The weighted sum of the matchings of `U`, real weights. -/
def mhr (W : Fin M → Fin M → ℝ) (U : Finset (Fin M)) : ℝ :=
  ∑ σ ∈ mOn U, ∏ v ∈ U.filter (fun v => v < σ v), W v (σ v)

lemma mh_ofReal (W : Fin M → Fin M → ℝ) (U : Finset (Fin M)) :
    mh (fun a b => (W a b : ℂ)) U = (mhr W U : ℂ) := by
  unfold mh mhr
  push_cast
  rfl

lemma mhr_scale (W : Fin M → Fin M → ℝ) (s : ℝ) (U : Finset (Fin M)) :
    mhr (fun a b => s ^ 2 * W a b) U = s ^ U.card * mhr W U := by
  unfold mhr
  rw [mul_sum]
  by_cases hU : Even U.card
  · refine sum_congr rfl fun σ hσ => ?_
    have h : (U.filter fun v => v < σ v).card = U.card / 2 := by
      have h1 := mh_const (M := M) 2 U
      -- half of the points are the smaller end of their pair
      have h2 : ∀ τ ∈ mOn U, 2 * (U.filter fun v => v < τ v).card = U.card := by
        intro τ hτ
        have hinv : ∀ v, τ (τ v) = v := (mem_mOn.1 hτ).1
        have hfix : ∀ v ∈ U, τ v ≠ v := fun v hv => ((mem_mOn.1 hτ).2 v).2 hv
        have hb : (U.filter fun v => v < τ v).card = (U.filter fun v => ¬ v < τ v).card := by
          refine card_bij' (fun v _ => τ v) (fun v _ => τ v) (fun v hv => ?_) (fun v hv => ?_)
            (fun v _ => hinv v) (fun v _ => hinv v)
          · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
            refine mem_filter.2 ⟨mOn_apply_mem hτ hv1, ?_⟩
            rw [hinv]; exact not_lt.2 hv2.le
          · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
            refine mem_filter.2 ⟨mOn_apply_mem hτ hv1, ?_⟩
            rw [hinv]; exact lt_of_le_of_ne (not_lt.1 hv2) (hfix v hv1)
        have := card_filter_add_card_filter_not (s := U) (fun v => v < τ v)
        omega
      have := h2 σ hσ
      omega
    rw [prod_mul_distrib, prod_const, h, ← pow_mul, Nat.two_mul_div_two_of_even hU]
  · have : mOn U = ∅ := by rw [← card_eq_zero, card_mOn, if_neg hU]
    rw [this, sum_empty, sum_empty]

lemma mhr_odd (W : Fin M → Fin M → ℝ) {U : Finset (Fin M)} (hU : ¬ Even U.card) : mhr W U = 0 := by
  have : mOn U = ∅ := by rw [← card_eq_zero, card_mOn, if_neg hU]
  rw [mhr, this, sum_empty]

/-! ## The field -/

/-- The polynomial of one cell. -/
def cellK (c : ℝ) (W : Fin M → Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  ∑ T ∈ S.powerset, c ^ (S \ T).card * mhr W T

/-- The field. -/
def Phi (W : Fin N → Fin N → ℝ) (y : Mat k) : ℝ :=
  ∑ σ : Fin N → Perm (Fin k), ∏ p : Fin k × Fin k, cellK (y p) W (cell σ p.1 p.2)

/-- The places used at a vertex by the permutation `σ`. -/
def gr (σ : Perm (Fin k)) : Finset (Fin k × Fin k) := univ.filter fun p => σ p.1 = p.2

/-- The coefficient of the monomial `D` in the permanent. -/
def cD (y : Mat k) (D : Finset (Fin k × Fin k)) : ℝ :=
  ∑ σ : Perm (Fin k), if D ⊆ gr σ then ∏ p ∈ gr σ \ D, y p else 0

lemma prod_gr (y : Mat k) (σ : Perm (Fin k)) : ∏ p ∈ gr σ, y p = tp y σ := by
  have h : gr σ = univ.image fun i => (i, σ i) := by
    ext ⟨i, j⟩
    simp [gr]
  rw [h, prod_image fun a _ b _ hab => (Prod.ext_iff.1 hab).1]
  rfl

/-- The expansion of the field over the monomials at each vertex. -/
lemma Phi_expand (W : Fin N → Fin N → ℝ) (y : Mat k) :
    Phi W y = ∑ D : Fin N → Finset (Fin k × Fin k),
      (∏ v, cD y (D v)) * ∏ p : Fin k × Fin k, mhr W (univ.filter fun v => p ∈ D v) := by
  set m : (Fin N → Finset (Fin k × Fin k)) → ℝ := fun D =>
    ∏ p : Fin k × Fin k, mhr W (univ.filter fun v => p ∈ D v) with hm
  have one : ∀ σ : Fin N → Perm (Fin k), ∏ p : Fin k × Fin k, cellK (y p) W (cell σ p.1 p.2) =
      ∑ D : Fin N → Finset (Fin k × Fin k),
        (∏ v, if D v ⊆ gr (σ v) then ∏ p ∈ gr (σ v) \ D v, y p else 0) * m D := by
    intro σ
    unfold cellK
    rw [prod_univ_sum]
    have rhs : ∑ D : Fin N → Finset (Fin k × Fin k),
        (∏ v, if D v ⊆ gr (σ v) then ∏ p ∈ gr (σ v) \ D v, y p else 0) * m D =
        ∑ D ∈ Fintype.piFinset (fun v => (gr (σ v)).powerset),
          (∏ v, ∏ p ∈ gr (σ v) \ D v, y p) * m D := by
      refine (sum_subset (subset_univ _) fun D _ hD => ?_).symm.trans (sum_congr rfl fun D hD => ?_)
      · rw [Fintype.mem_piFinset] at hD
        push Not at hD
        obtain ⟨v, hv⟩ := hD
        rw [mem_powerset] at hv
        rw [prod_eq_zero (mem_univ v) (if_neg hv), zero_mul]
      · rw [Fintype.mem_piFinset] at hD
        refine congrArg (· * m D) (prod_congr rfl fun v _ => ?_)
        rw [if_pos (mem_powerset.1 (hD v))]
    rw [rhs]
    have mc : ∀ (v : Fin N) (p : Fin k × Fin k), v ∈ cell σ p.1 p.2 ↔ p ∈ gr (σ v) := by
      intro v p; simp [cell, gr]
    refine sum_bij' (fun T _ v => univ.filter fun p => v ∈ T p) (fun D _ p => univ.filter fun v => p ∈ D v)
      (fun T hT => ?_) (fun D hD => ?_) (fun T _ => ?_) (fun D _ => ?_) (fun T hT => ?_)
    · rw [Fintype.mem_piFinset] at hT ⊢
      intro v
      refine mem_powerset.2 fun p hp => ?_
      exact (mc v p).1 (mem_powerset.1 (hT p) (mem_filter.1 hp).2)
    · rw [Fintype.mem_piFinset] at hD ⊢
      intro p
      refine mem_powerset.2 fun v hv => ?_
      exact (mc v p).2 (mem_powerset.1 (hD v) (mem_filter.1 hv).2)
    · funext p; ext v; simp
    · funext v; ext p; simp
    · rw [Fintype.mem_piFinset] at hT
      rw [prod_mul_distrib, hm]
      dsimp only
      congr 1
      swap
      · refine prod_congr rfl fun p _ => congrArg (mhr W) ?_
        ext v; simp
      have h1 : ∀ p : Fin k × Fin k, y p ^ (cell σ p.1 p.2 \ T p).card =
          ∏ v, if v ∈ cell σ p.1 p.2 \ T p then y p else 1 := by
        intro p
        rw [prod_ite_mem, univ_inter, prod_const]
      have h2 : ∀ v : Fin N, ∏ p ∈ gr (σ v) \ (univ.filter fun p => v ∈ T p), y p =
          ∏ p : Fin k × Fin k, if v ∈ cell σ p.1 p.2 \ T p then y p else 1 := by
        intro v
        rw [prod_ite, prod_const_one, mul_one]
        refine prod_congr ?_ fun _ _ => rfl
        ext p
        have e := mc v p
        rw [mem_filter]
        refine Iff.trans ?_ (and_iff_right (mem_univ p)).symm
        rw [Finset.mem_sdiff, Finset.mem_sdiff, e, mem_filter, and_iff_right (mem_univ p)]

      rw [prod_congr rfl fun p _ => h1 p, prod_congr rfl fun v _ => h2 v, Finset.prod_comm]
  unfold Phi
  rw [sum_congr rfl fun σ _ => one σ, Finset.sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [← sum_mul]
  refine congrArg (· * m D) ?_
  unfold cD
  rw [Fintype.prod_sum]

/-! ## The bound of the field -/

lemma cD_empty (y : Mat k) : cD y ∅ = per y := by
  unfold cD per
  refine sum_congr rfl fun σ _ => ?_
  rw [if_pos (empty_subset _), sdiff_empty, prod_gr]

lemma abs_cD_le (y : Mat k) (D : Finset (Fin k × Fin k)) : |cD y D| ≤ cD (fun p => |y p|) D := by
  unfold cD
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
  split_ifs
  · rw [abs_prod]
  · rw [abs_zero]

lemma cD_sum (z : Mat k) (t : ℝ) :
    ∑ D : Finset (Fin k × Fin k), cD z D * t ^ D.card = per (fun p => z p + t) := by
  unfold cD per
  simp only [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← prod_gr (fun p => z p + t) σ, prod_congr rfl fun p _ => add_comm (z p) t, prod_add]
  simp only [ite_mul, zero_mul, prod_const]
  rw [sum_ite, sum_const_zero, add_zero]
  refine sum_congr (by ext D; simp) fun D _ => mul_comm _ _

/-- The bound `B` of the field at one vertex. -/
def Bf (y : Mat k) (t : ℝ) : ℝ :=
  |per y| + (per (fun p => |y p| + t) - per (fun p => |y p|))

lemma sum_abs_cD (y : Mat k) (t : ℝ) (ht : 0 ≤ t) :
    ∑ D : Finset (Fin k × Fin k), |cD y D| * t ^ D.card ≤ Bf y t := by
  set z : Mat k := fun p => |y p| with hz
  have h1 := cD_sum z t
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin k × Fin k))), cD_empty, card_empty, pow_zero,
    mul_one] at h1
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin k × Fin k))), cD_empty, card_empty, pow_zero,
    mul_one]
  unfold Bf
  refine add_le_add le_rfl ?_
  rw [← hz, ← h1, add_sub_cancel_left]
  exact sum_le_sum fun D _ => mul_le_mul_of_nonneg_right (abs_cD_le y D) (pow_nonneg ht _)

lemma Phi_abs_le (W : Fin N → Fin N → ℝ) (y : Mat k) {t : ℝ} (ht : 0 ≤ t)
    (hW : ∀ T : Finset (Fin N), |mhr W T| ≤ t ^ T.card) : |Phi W y| ≤ Bf y t ^ N := by
  have hpow : ∀ D : Fin N → Finset (Fin k × Fin k),
      ∏ p : Fin k × Fin k, t ^ (univ.filter fun v => p ∈ D v).card = ∏ v, t ^ (D v).card := by
    intro D
    have h1 : ∀ p : Fin k × Fin k, t ^ (univ.filter fun v => p ∈ D v).card =
        ∏ v, if p ∈ D v then t else 1 := by
      intro p; rw [prod_ite, prod_const_one, mul_one, prod_const]
    have h2 : ∀ v : Fin N, t ^ (D v).card = ∏ p : Fin k × Fin k, if p ∈ D v then t else 1 := by
      intro v; rw [prod_ite_mem, univ_inter, prod_const]
    rw [prod_congr rfl fun p _ => h1 p, prod_congr rfl fun v _ => h2 v, Finset.prod_comm]
  rw [Phi_expand]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ D : Fin N → Finset (Fin k × Fin k),
      |(∏ v, cD y (D v)) * ∏ p : Fin k × Fin k, mhr W (univ.filter fun v => p ∈ D v)| ≤
        ∏ v, (|cD y (D v)| * t ^ (D v).card) := by
    intro D
    rw [abs_mul, abs_prod, abs_prod, prod_mul_distrib, ← hpow D]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hW _)
      (prod_nonneg fun _ _ => abs_nonneg _)
  refine (sum_le_sum fun D _ => h D).trans ?_
  have e : ∑ D : Fin N → Finset (Fin k × Fin k), ∏ v, (|cD y (D v)| * t ^ (D v).card) =
      (∑ D : Finset (Fin k × Fin k), |cD y D| * t ^ D.card) ^ N := by
    rw [← Fin.prod_const, Fintype.prod_sum]
  rw [e]
  exact pow_le_pow_left₀ (sum_nonneg fun D _ => mul_nonneg (abs_nonneg _) (pow_nonneg ht _))
    (sum_abs_cD y t ht) N

/-! ## The bound of `Bf` -/

lemma per_nonneg' {z : Mat k} (hz : ∀ p, 0 ≤ z p) : 0 ≤ per z :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hz _

lemma per_le_pow (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) :
    per x ≤ k ! * (Real.sqrt (GaussEstimate.sq x) / k) ^ k := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases h0 : GaussEstimate.sq x = 0
  · rw [eq_zero_of_sq h0, per_zero (by omega)]; positivity
  obtain ⟨r, y, r0, y0, ys, rfl⟩ := radial hk hx h0
  rw [per_smul, sq_smul, ys, show r ^ 2 * (k : ℝ) ^ 2 = (r * k) ^ 2 by ring,
    Real.sqrt_sq (by positivity), mul_div_cancel_right₀ r (by positivity : (k : ℝ) ≠ 0), mul_comm (k ! : ℝ)]
  exact mul_le_mul_of_nonneg_left (per_le_sphere hk y0 ys) (by positivity)

/-- Convexity of the permanent in a constant shift. -/
lemma per_shift {z : Mat k} (hz : ∀ p, 0 ≤ z p) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hts : t ≤ s) :
    per (fun p => z p + t) - per z ≤ t / s * per (fun p => z p + s) := by
  have h : ∀ u : ℝ, per (fun p => z p + u) - per z =
      ∑ D ∈ (univ : Finset (Finset (Fin k × Fin k))).erase ∅, cD z D * u ^ D.card := by
    intro u
    rw [← cD_sum, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin k × Fin k))), cD_empty, card_empty,
      pow_zero, mul_one, add_sub_cancel_left]
  have c0 : ∀ D, 0 ≤ cD z D := fun D => sum_nonneg fun σ _ => by
    split_ifs
    · exact prod_nonneg fun _ _ => hz _
    · exact le_rfl
  have h1 : per (fun p => z p + t) - per z ≤ t / s * (per (fun p => z p + s) - per z) := by
    rw [h, h, mul_sum]
    refine sum_le_sum fun D hD => ?_
    have hD0 : D.card ≠ 0 := fun h => (mem_erase.1 hD).1 (card_eq_zero.1 h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hD0
    have h2 : t ^ D.card ≤ t / s * s ^ D.card := by
      rw [hn, pow_succ, pow_succ, show t / s * (s ^ n * s) = s ^ n * t by field_simp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts n) ht
    refine (mul_le_mul_of_nonneg_left h2 (c0 D)).trans_eq (by ring)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg ht hs.le))
  linarith [per_nonneg' hz]

lemma Bf_le (hk : 3 ≤ k) (y : Mat k) {t : ℝ} (ht : 0 ≤ t) (htk : t * k ≤ 1) :
    Bf y t ≤ |per y| + k ! * (t * k) * (Real.sqrt (GaussEstimate.sq y) / k + 1 / k) ^ k := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  set z : Mat k := fun p => |y p| with hz
  have z0 : ∀ p, 0 ≤ z p := fun p => abs_nonneg _
  have sz : GaussEstimate.sq z = GaussEstimate.sq y := sq_abs' y
  have h := per_shift z0 ht (s := 1 / k) (by positivity) (by rw [le_div_iff₀ k0]; exact htk)
  unfold Bf
  refine add_le_add le_rfl (h.trans ?_)
  rw [div_div_eq_mul_div, div_one]
  have h1 := per_le_pow hk (x := fun p => z p + 1 / k) fun p => add_nonneg (z0 p) (by positivity)
  have h2 : Real.sqrt (GaussEstimate.sq (fun p => z p + 1 / k)) ≤ Real.sqrt (GaussEstimate.sq y) + 1 := by
    have s0 : 0 ≤ Real.sqrt (GaussEstimate.sq y) := Real.sqrt_nonneg _
    rw [Real.sqrt_le_left (by positivity)]
    have cs : (∑ p, z p) ^ 2 ≤ (k : ℝ) ^ 2 * GaussEstimate.sq y := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k × Fin k))) (f := z)
      rw [card_univ, Fintype.card_prod, Fintype.card_fin] at this
      refine this.trans_eq ?_
      rw [← sz]
      push_cast [GaussEstimate.sq]
      ring
    have cs' : ∑ p, z p ≤ k * Real.sqrt (GaussEstimate.sq y) := by
      have e : ((k : ℝ) * Real.sqrt (GaussEstimate.sq y)) ^ 2 = (k : ℝ) ^ 2 * GaussEstimate.sq y := by
        rw [mul_pow, Real.sq_sqrt (sq_nonneg' _)]
      exact le_of_sq_le_sq (cs.trans_eq e.symm) (mul_nonneg k0.le s0)
    have e1 : GaussEstimate.sq (fun p => z p + 1 / k) = GaussEstimate.sq y + 2 / k * (∑ p, z p) + 1 := by
      rw [← sz]
      unfold GaussEstimate.sq
      simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [e1, add_sq, Real.sq_sqrt (sq_nonneg' _)]
    have := mul_le_mul_of_nonneg_left cs' (show (0 : ℝ) ≤ 2 / k by positivity)
    have e2 : 2 / (k : ℝ) * (k * Real.sqrt (GaussEstimate.sq y)) = 2 * Real.sqrt (GaussEstimate.sq y) * 1 := by
      field_simp
    linarith
  have h3 : (Real.sqrt (GaussEstimate.sq (fun p => z p + 1 / k)) / k) ^ k ≤
      (Real.sqrt (GaussEstimate.sq y) / k + 1 / k) ^ k := by
    refine pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) k0.le) ?_ k
    rw [← add_div]
    exact div_le_div_of_nonneg_right h2 k0.le
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    (mul_nonneg ht k0.le)).trans_eq (by ring)

/-- The field bound against the main term, away from the good signs. -/
lemma Bf_decay (hk : 3 ≤ k) (y : Mat k) {t g : ℝ} (ht : 0 ≤ t) (htg : 4 * Real.exp 1 * (t * k) ≤ g)
    (hg : g ≤ 1 / 2)
    (hper : |per y| ≤ k ! * Real.exp ((GaussEstimate.sq y - (k : ℝ) ^ 2) / (2 * k) - g)) :
    Bf y t ≤ k ! * Real.exp ((GaussEstimate.sq y - (k : ℝ) ^ 2) / (2 * k) - g / 2) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have tk0 : 0 ≤ t * k := mul_nonneg ht k0.le
  have g0 : 0 ≤ g := le_trans (by positivity) htg
  have htk : t * k ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * Real.exp 1 by linarith) tk0
    linarith
  set r : ℝ := Real.sqrt (GaussEstimate.sq y) / k with hr
  have r0 : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) k0.le
  set A : ℝ := (GaussEstimate.sq y - (k : ℝ) ^ 2) / (2 * k) with hA
  have eA : A = k * (r ^ 2 - 1) / 2 := by
    rw [hA, hr, div_pow, Real.sq_sqrt (sq_nonneg' _)]
    field_simp
  have h1 : (r + 1 / k) ^ k ≤ Real.exp (A + 1) := by
    have h2 : r + 1 / k ≤ Real.exp (r + 1 / k - 1) := by
      have := Real.add_one_le_exp (r + 1 / k - 1); linarith
    refine (pow_le_pow_left₀ (by positivity) h2 k).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e : (k : ℝ) * (r + 1 / k - 1) = k * (r - 1) + 1 := by field_simp; ring
    rw [e, eA]
    have := mul_nonneg k0.le (sq_nonneg (r - 1))
    linarith
  have F0 : (0 : ℝ) ≤ k ! := Nat.cast_nonneg _
  refine (Bf_le hk y ht htk).trans ?_
  rw [← hr]
  have h3 : (k ! : ℝ) * (t * k) * (r + 1 / k) ^ k ≤ k ! * Real.exp A * (Real.exp 1 * (t * k)) := by
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg F0 tk0)).trans_eq ?_
    rw [Real.exp_add]; ring
  refine (add_le_add hper h3).trans ?_
  have h4 : Real.exp (-g) + Real.exp 1 * (t * k) ≤ Real.exp (-(g / 2)) := by
    have h5 : Real.exp (-(g / 2)) - Real.exp (-g) = Real.exp (-g) * (Real.exp (g / 2) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    have h6 : g / 2 ≤ Real.exp (g / 2) - 1 := by linarith [Real.add_one_le_exp (g / 2)]
    have h7 : 1 / 2 ≤ Real.exp (-g) := by linarith [Real.add_one_le_exp (-g)]
    have h8 := mul_le_mul h7 h6 (by positivity) (Real.exp_nonneg _)
    linarith
  have h9 := mul_le_mul_of_nonneg_left h4 (mul_nonneg F0 (Real.exp_nonneg A))
  rw [sub_eq_add_neg A g, sub_eq_add_neg A (g / 2), Real.exp_add, Real.exp_add]
  linarith

/-- The integrable bound of one factor. -/
lemma Bf_quarter (hk : 3 ≤ k) (y : Mat k) {t : ℝ} (ht : 0 ≤ t) (htk : t * k ≤ 1) :
    Bf y t ≤ k ! * Real.exp (GaussEstimate.sq y / (3 * k) + 2) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  set r : ℝ := Real.sqrt (GaussEstimate.sq y) / k with hr
  have r0 : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) k0.le
  have F0 : (0 : ℝ) ≤ k ! := Nat.cast_nonneg _
  have hp : |per y| ≤ k ! * r ^ k := by
    refine (abs_per_le y).trans ((per_le_pow hk (x := fun p => |y p|) fun p => abs_nonneg _).trans_eq ?_)
    rw [sq_abs']
  have h1 : r ^ k ≤ (r + 1 / k) ^ k :=
    pow_le_pow_left₀ r0 (le_add_of_nonneg_right (by positivity)) k
  have h2 : (r + 1 / k) ^ k ≤ Real.exp (GaussEstimate.sq y / (3 * k) + 1) := by
    set x : ℝ := r + 1 / k with hx
    have x0 : 0 < x := add_pos_of_nonneg_of_pos r0 (by positivity)
    have lg : Real.log x ≤ x ^ 2 / 4 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < x ^ 2 / 2 by positivity)
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at h1
      have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      push_cast at h1
      linarith
    rw [← Real.log_le_iff_le_exp (pow_pos x0 _), Real.log_pow]
    refine (mul_le_mul_of_nonneg_left lg k0.le).trans ?_
    have e : GaussEstimate.sq y / (3 * k) = k * r ^ 2 / 3 := by
      rw [hr, div_pow, Real.sq_sqrt (sq_nonneg' _)]
      field_simp
    have h3 : x ^ 2 ≤ 4 / 3 * r ^ 2 + 4 * (1 / k) ^ 2 := by
      rw [hx]; nlinarith [sq_nonneg (r - 3 * (1 / (k : ℝ)))]
    have h4 := mul_le_mul_of_nonneg_left h3 k0.le
    have h5 : (k : ℝ) * (1 / k) ^ 2 ≤ 1 := by
      rw [show (k : ℝ) * (1 / k) ^ 2 = 1 / k by field_simp, div_le_one k0]; linarith
    rw [e]
    linarith
  refine (Bf_le hk y ht htk).trans ?_
  rw [← hr]
  have h3 : (k ! : ℝ) * (t * k) * (r + 1 / k) ^ k ≤ k ! * (r + 1 / k) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right F0 htk) (pow_nonneg (by positivity) _)
  refine (add_le_add (hp.trans (mul_le_mul_of_nonneg_left h1 F0)) h3).trans ?_
  have h4 : Real.exp (GaussEstimate.sq y / (3 * k) + 2) =
      Real.exp (GaussEstimate.sq y / (3 * k) + 1) * Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h5 := mul_le_mul_of_nonneg_left h2 F0
  have h6 := mul_le_mul_of_nonneg_left e2 (mul_nonneg F0 (Real.exp_nonneg (GaussEstimate.sq y / (3 * k) + 1)))
  rw [h4, ← mul_assoc]
  linarith

end

end DenseHost.Blocks
