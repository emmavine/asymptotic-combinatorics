module

public import DenseHost.Blocks.FieldSeries
public import DenseHost.Blocks.FieldMain

@[expose] public section

/-!
# `FieldRem`, part 2: the remainder weight as a power series; low orders and coefficient bounds
-/

namespace DenseHost.Blocks

open Finset Filter Equiv MvPolynomial DenseHost.Blocks.Series OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

variable {k : ℕ}

/-- The off-diagonal part of the Hessian of `per` over `per`. -/
def HH (y : Mat k) (p q : Fin k × Fin k) : ℝ := if p = q then 0 else cD y {p, q} / per y

lemma VV_eq (y : Mat k) (p q : Fin k × Fin k) : VV y p q = HH y p q - mm y p * mm y q := rfl

def PP (y : Mat k) : MvPolynomial (Fin k × Fin k) ℂ :=
  ∑ D : Finset (Fin k × Fin k), C ((cD y D / per y : ℝ) : ℂ) * ∏ p ∈ D, X p

def PP' (y : Mat k) : MvPolynomial (Fin k × Fin k) ℝ :=
  ∑ D : Finset (Fin k × Fin k), C (cD y D / per y) * ∏ p ∈ D, X p

def LL (y : Mat k) : MvPolynomial (Fin k × Fin k) ℂ := ∑ p, C (mm y p : ℂ) * X p

def QQ (y : Mat k) : MvPolynomial (Fin k × Fin k) ℂ := C (1 / 2) * ∑ p, ∑ q, C (VV y p q : ℂ) * X p * X q

def WW (y : Mat k) : MvPolynomial (Fin k × Fin k) ℂ := -(LL y + QQ y)

def WW' (y : Mat k) : MvPolynomial (Fin k × Fin k) ℝ :=
  (∑ p, C |mm y p| * X p) + C (1 / 2) * ∑ p, ∑ q, C |VV y p q| * X p * X q

/-- The coefficients of the remainder weight. -/
def co (y : Mat k) (α : (Fin k × Fin k) →₀ ℕ) : ℂ := cf (PP y) (WW y) α

/-- The facts about `y` near `1` which are used. -/
structure NearY (y : Mat k) : Prop where
  lo : ∀ p, 1 / 2 ≤ y p
  per0 : 0 < per y
  m1 : ∀ p, |mm y p| ≤ 1
  V1 : ∀ p q, |VV y p q| ≤ 1

lemma NearY.cD0 {y : Mat k} (h : NearY y) (D : Finset (Fin k × Fin k)) : 0 ≤ cD y D / per y := by
  refine div_nonneg (sum_nonneg fun σ _ => ?_) h.per0.le
  split_ifs
  exacts [prod_nonneg fun p _ => le_trans (by norm_num) (h.lo p), le_rfl]

lemma nearY_of (y : Mat k) {ρ : ℝ} (hρ : 0 ≤ ρ) (hk : 3 ≤ k) (hkρ : (k : ℝ) * ρ ≤ 1 / 8)
    (hy : ∀ p, |y p - 1| ≤ ρ) : NearY y := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have ρ1 : ρ ≤ 1 / 8 := (le_mul_of_one_le_left hρ (by linarith)).trans hkρ
  obtain ⟨py, near⟩ := near_one y hρ (by omega) hkρ hy
  have ylo : ∀ p, 1 / 2 ≤ y p := fun p => by have := (abs_le.1 (hy p)).1; linarith
  have key : ∀ D : Finset (Fin k × Fin k), 0 ≤ cD y D / per y ∧
      cD y D / per y ≤ 2 * (cD (1 : Mat k) D / per (1 : Mat k)) := by
    intro D
    have h0 : 0 ≤ cD y D / per y := by
      refine div_nonneg (sum_nonneg fun σ _ => ?_) py.le
      split_ifs
      exacts [prod_nonneg fun p _ => le_trans (by norm_num) (ylo p), le_rfl]
    refine ⟨h0, ?_⟩
    have h1 := (abs_le.1 (near D)).2
    have h2 : 0 ≤ cD (1 : Mat k) D / per (1 : Mat k) := by
      refine div_nonneg (sum_nonneg fun σ _ => ?_) (by rw [per_one]; positivity)
      split_ifs
      exacts [prod_nonneg fun p _ => by simp, le_rfl]
    have h3 := mul_le_mul_of_nonneg_right (show 8 * (k : ℝ) * ρ ≤ 1 by linarith) h2
    linarith
  have m01 : ∀ p, 0 ≤ mm y p ∧ mm y p ≤ 1 := by
    intro p
    have h := key {p}
    rw [cD_one_single] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [mul_one_div, div_le_one k0]; linarith
  have H01 : ∀ p q, 0 ≤ HH y p q ∧ HH y p q ≤ 1 := by
    intro p q
    unfold HH
    split_ifs with hpq
    · exact ⟨le_rfl, zero_le_one⟩
    have h := key {p, q}
    rw [cD_one_pair hpq] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have kk : (6 : ℝ) ≤ (k : ℝ) * k - k := by nlinarith
    split_ifs
    · rw [mul_one_div, div_le_one (by linarith)]; linarith
    · norm_num
  refine ⟨ylo, py, fun p => ?_, fun p q => ?_⟩
  · rw [abs_of_nonneg (m01 p).1]; exact (m01 p).2
  · rw [VV_eq, abs_le]
    have h1 := H01 p q
    have h2 := mul_le_mul (m01 p).2 (m01 q).2 (m01 q).1 zero_le_one
    have h3 := mul_nonneg (m01 p).1 (m01 q).1
    constructor <;> linarith

/-! ## Majorants -/

lemma norm_ofReal_le_abs (a : ℝ) : ‖(a : ℂ)‖ ≤ |a| := by rw [Complex.norm_real, Real.norm_eq_abs]

lemma maj_P {y : Mat k} (h : NearY y) : Maj (PP y) (PP' y) := by
  refine maj_sum _ _ _ fun D _ => (maj_C _ _ ?_).mul (maj_prod _ _ _ fun p _ => maj_X p)
  exact (norm_ofReal_le_abs _).trans_eq (abs_of_nonneg (h.cD0 D))

lemma maj_half : ‖(1 / 2 : ℂ)‖ ≤ (1 / 2 : ℝ) := by norm_num

lemma maj_W (y : Mat k) : Maj (WW y) (WW' y) := by
  refine Maj.neg (Maj.add ?_ ?_)
  · exact maj_sum _ _ _ fun p _ => (maj_C _ _ (norm_ofReal_le_abs _)).mul (maj_X p)
  · refine (maj_C _ _ maj_half).mul (maj_sum _ _ _ fun p _ => maj_sum _ _ _ fun q _ => ?_)
    exact ((maj_C _ _ (norm_ofReal_le_abs _)).mul (maj_X p)).mul (maj_X q)

lemma low_lin {R : Type} [CommRing R] (a : Fin k × Fin k → R) :
    Low 1 (∑ p, C (a p) * X p : MvPolynomial (Fin k × Fin k) R) :=
  low_sum _ _ fun p _ => low_C_mul _ (low_X p)

lemma low_quad {R : Type} [CommRing R] (b : R) (a : Fin k × Fin k → Fin k × Fin k → R) :
    Low 2 (C b * ∑ p, ∑ q, C (a p q) * X p * X q : MvPolynomial (Fin k × Fin k) R) :=
  low_C_mul _ (low_sum _ _ fun p _ => low_sum _ _ fun q _ =>
    (low_C_mul _ (low_X p)).mul (low_X q) le_rfl)

lemma low_W' (y : Mat k) : Low 1 (WW' y) := (low_lin _).add ((low_quad _ _).mono one_le_two)

lemma low_W (y : Mat k) : Low 1 (WW y) := ((low_lin _).add ((low_quad _ _).mono one_le_two)).neg

/-! ## Low orders -/

lemma sum_pairs {R : Type} [AddCommMonoid R] (f : Finset (Fin k × Fin k) → R) :
    ∑ p, ∑ q, (if p = q then 0 else f {p, q}) =
      ∑ D ∈ (univ : Finset (Fin k × Fin k)).powersetCard 2, (f D + f D) := by
  rw [← Fintype.sum_prod_type']
  have h : ∑ x : (Fin k × Fin k) × (Fin k × Fin k), (if x.1 = x.2 then 0 else f {x.1, x.2}) =
      ∑ x ∈ (univ : Finset (Fin k × Fin k)).offDiag, f {x.1, x.2} := by
    rw [sum_ite, sum_const_zero, zero_add]
    exact sum_congr (by ext x; simp [mem_offDiag]) fun _ _ => rfl
  rw [h]
  have maps : ∀ x ∈ (univ : Finset (Fin k × Fin k)).offDiag,
      ({x.1, x.2} : Finset (Fin k × Fin k)) ∈ (univ : Finset (Fin k × Fin k)).powersetCard 2 := by
    intro x hx
    rw [mem_offDiag] at hx
    exact mem_powersetCard.2 ⟨subset_univ _, card_pair hx.2.2⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hD).2
  have e : (univ : Finset (Fin k × Fin k)).offDiag.filter (fun x => ({x.1, x.2} : Finset _) = {a, b}) =
      {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, h⟩
      have hu : u ∈ ({a, b} : Finset _) := h ▸ mem_insert_self _ _
      have hv : v ∈ ({a, b} : Finset _) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [absurd rfl huv, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl huv]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨hab, rfl⟩, ⟨hab.symm, pair_comm _ _⟩]
  have ne : ((a, b) : (Fin k × Fin k) × (Fin k × Fin k)) ≠ (b, a) := fun h => hab (Prod.mk.injEq .. ▸ h).1
  rw [e, sum_pair ne]
  simp only [pair_comm b a]

lemma low_PP {y : Mat k} (hp : per y ≠ 0) : Low 3 (PP y * Series.tr (WW y) 2 - 1) := by
  set f : Finset (Fin k × Fin k) → MvPolynomial (Fin k × Fin k) ℂ :=
    fun D => C ((cD y D / per y : ℝ) : ℂ) * ∏ p ∈ D, X p with hf
  set a : MvPolynomial (Fin k × Fin k) ℂ := C (1 / 2) with ha
  have h2 : 2 * a = 1 := by
    rw [ha, show (2 : MvPolynomial (Fin k × Fin k) ℂ) = C 2 from (map_ofNat C 2).symm, ← map_mul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, map_one]
  set S : MvPolynomial (Fin k × Fin k) ℂ := ∑ D ∈ (univ : Finset (Fin k × Fin k)).powersetCard 2, f D with hS
  set T : MvPolynomial (Fin k × Fin k) ℂ :=
    ∑ D ∈ (univ : Finset (Finset (Fin k × Fin k))).filter (fun D => 3 ≤ D.card), f D with hT
  set L := LL y with hL
  -- the decomposition of `PP`
  have h0 : f ∅ = 1 := by
    simp only [hf, cD_empty, prod_empty, mul_one]
    rw [div_self hp, Complex.ofReal_one, map_one]
  have h1 : ∑ D ∈ (univ : Finset (Fin k × Fin k)).powersetCard 1, f D = L := by
    rw [powersetCard_one, sum_map, hL]
    refine sum_congr rfl fun p _ => ?_
    simp only [Function.Embedding.coeFn_mk, hf, prod_singleton]
    rfl
  have hP : PP y = 1 + L + S + T := by
    have split : ∀ D : Finset (Fin k × Fin k), f D = (if D.card = 0 then f D else 0) +
        (if D.card = 1 then f D else 0) + (if D.card = 2 then f D else 0) + (if 3 ≤ D.card then f D else 0) := by
      intro D
      rcases h : D.card with _ | _ | _ | n <;> simp
    have pc : ∀ j, ∑ D : Finset (Fin k × Fin k), (if D.card = j then f D else 0) =
        ∑ D ∈ (univ : Finset (Fin k × Fin k)).powersetCard j, f D := by
      intro j
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext D; simp
    show ∑ D, f D = _
    rw [sum_congr rfl fun D _ => split D]
    simp only [sum_add_distrib, pc]
    rw [powersetCard_zero, sum_singleton, h0, h1, ← hS, ← sum_filter, ← hT]
  have hQ : QQ y = S - a * L ^ 2 := by
    have e1 : ∑ p, ∑ q, C (VV y p q : ℂ) * X p * X q =
        (∑ p, ∑ q, C (HH y p q : ℂ) * X p * X q) - L ^ 2 := by
      rw [hL, _root_.sq, LL, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [VV_eq]; push_cast; rw [map_sub, map_mul]; ring
    have e2 : ∑ p, ∑ q, C (HH y p q : ℂ) * X p * X q = 2 * S := by
      have : ∀ p q : Fin k × Fin k, C (HH y p q : ℂ) * X p * X q = if p = q then 0 else f {p, q} := by
        intro p q
        unfold HH
        split_ifs with h
        · simp
        simp only [hf]
        rw [prod_pair h, mul_assoc]
      simp only [this]
      rw [sum_pairs, hS, mul_sum]
      exact sum_congr rfl fun D _ => (two_mul _).symm
    unfold QQ
    rw [← ha, e1, e2]
    linear_combination S * h2
  have htr : Series.tr (WW y) 2 = 1 + WW y + a * WW y ^ 2 := by
    unfold Series.tr
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, inv_one, map_one,
      pow_zero, pow_one, mul_one, one_mul]
    have e2 : C (algebraMap ℚ ℂ ((2 : ℕ) : ℚ)⁻¹) = a := by
      rw [ha]; congr 1; norm_num
    rw [e2]
  set R : MvPolynomial (Fin k × Fin k) ℂ := L * S - a * L ^ 3 + a * (S - a * L ^ 2) ^ 2 with hR
  have htr2 : Series.tr (WW y) 2 = 1 - L + (L ^ 2 - S) + R := by
    rw [htr, WW, ← hL, hQ, hR]
    linear_combination (L ^ 2 + L * S - a * L ^ 3) * h2
  have main : PP y * Series.tr (WW y) 2 - 1 =
      (L ^ 3 - 2 * L * S + S * L ^ 2 - S ^ 2) + (1 + L + S) * R + T * Series.tr (WW y) 2 := by
    rw [hP, htr2]; ring
  have lL : Low 1 L := low_lin _
  have lS : Low 2 S := low_sum _ _ fun D hD => by
    have h := low_prod_X (R := ℂ) D
    rw [(mem_powersetCard.1 hD).2] at h
    exact low_C_mul _ h
  have lT : Low 3 T := low_sum _ _ fun D hD => low_C_mul _ ((low_prod_X D).mono (mem_filter.1 hD).2)
  have lL2 : Low 2 (L ^ 2) := by rw [_root_.sq]; exact lL.mul lL le_rfl
  have lL3 : Low 3 (L ^ 3) := by rw [pow_succ]; exact lL2.mul lL le_rfl
  have lLS : Low 3 (L * S) := lL.mul lS le_rfl
  have lQ : Low 2 (S - a * L ^ 2) := lS.sub (low_C_mul _ lL2)
  have lR : Low 3 R := by
    refine (lLS.sub (low_C_mul _ lL3)).add (low_C_mul _ ?_)
    rw [_root_.sq]; exact lQ.mul lQ (by norm_num)
  rw [main]
  refine Low.add (Low.add ?_ ?_) (lT.mul (low_zero _) le_rfl)
  · refine ((lL3.sub ?_).add (lS.mul lL2 (by norm_num))).sub ?_
    · rw [mul_assoc, two_mul]; exact lLS.add lLS
    · rw [_root_.sq]; exact lS.mul lS (by norm_num)
  · exact (low_zero _).mul lR (by omega)

lemma co_low {y : Mat k} (hp : per y ≠ 0) (α : (Fin k × Fin k) →₀ ℕ) (h : Series.dg α ≤ 2) :
    co y α = if α = 0 then 1 else 0 := by
  unfold co
  rw [← coeff_stable (PP y) (WW y) (low_W y) α h]
  have := low_PP hp α (by omega)
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at this
  rw [this, MvPolynomial.coeff_one]
  simp [eq_comm]

/-! ## The series and its coefficients -/

lemma eval_PP (y : Mat k) (z : Fin k × Fin k → ℂ) :
    eval z (PP y) = perC (fun p => (y p : ℂ) + z p) / (per y : ℂ) := by
  unfold PP
  rw [perC_add, map_sum, sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [map_mul, eval_C, map_prod]
  simp only [eval_X]
  push_cast; ring

lemma hasSum_uu {y : Mat k} (h : NearY y) (z : Fin k × Fin k → ℂ) :
    HasSum (fun α => co y α * mon z α) (uu y z) := by
  have H := hasSum_cf (maj_P h) (maj_W y) (low_W' y) (low_W y) z
  have e : eval z (PP y) * Complex.exp (eval z (WW y)) = uu y z := by
    unfold uu
    rw [eval_PP]
    congr 2
    simp only [WW, LL, QQ, map_neg, map_add, map_sum, map_mul, eval_C, eval_X]
    ring
  rw [e] at H
  exact H

lemma eval_PP' (y : Mat k) (t : Fin k × Fin k → ℝ) :
    eval t (PP' y) = per (fun p => y p + t p) / per y := by
  have cast : ∀ z : Fin k × Fin k → ℝ, perC (fun p => (z p : ℂ)) = (per z : ℂ) := by
    intro z
    unfold perC per tp
    push_cast; rfl
  have h := perC_add y (fun p => (t p : ℂ))
  have e : (fun p => (y p : ℂ) + (t p : ℂ)) = fun p => (((fun q => y q + t q) p : ℝ) : ℂ) := by
    funext p; push_cast; rfl
  rw [e, cast] at h
  have h' : per (fun q => y q + t q) = ∑ D : Finset (Fin k × Fin k), cD y D * ∏ p ∈ D, t p := by
    exact_mod_cast h
  unfold PP'
  rw [h', map_sum, sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [map_mul, eval_C, map_prod]
  simp only [eval_X]
  ring

/-- The majorant of the weight at a nonnegative point. -/
lemma major_le {y : Mat k} (h : NearY y) (t : Fin k × Fin k → ℝ) (ht : ∀ p, 0 ≤ t p) :
    eval t (PP' y) * Real.exp (eval t (WW' y)) ≤ Real.exp (3 * ∑ p, t p + (∑ p, t p) ^ 2 / 2) := by
  have h1 : eval t (PP' y) ≤ Real.exp (2 * ∑ p, t p) := by
    rw [eval_PP', div_le_iff₀ h.per0]
    unfold per tp
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    have y0 : ∀ p, 0 ≤ y p := fun p => le_trans (by norm_num) (h.lo p)
    have h2 : ∏ i, (y (i, σ i) + t (i, σ i)) ≤ ∏ i, (Real.exp (2 * t (i, σ i)) * y (i, σ i)) := by
      refine prod_le_prod₀ (fun i _ => add_nonneg (y0 _) (ht _)) fun i _ => ?_
      have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t (i, σ i))) (y0 (i, σ i))
      have h4 := mul_le_mul_of_nonneg_left (h.lo (i, σ i)) (ht (i, σ i))
      linarith
    refine h2.trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (prod_nonneg fun i _ => y0 _)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have inj : Function.Injective fun i : Fin k => (i, σ i) := fun a b h => (Prod.mk.injEq .. ▸ h).1
    calc ∑ i, t (i, σ i) = ∑ p ∈ univ.image (fun i : Fin k => (i, σ i)), t p := by
          rw [sum_image fun a _ b _ h => inj h]
      _ ≤ ∑ p, t p := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => ht p
  have h2 : eval t (WW' y) ≤ ∑ p, t p + (∑ p, t p) ^ 2 / 2 := by
    have e : eval t (WW' y) = ∑ p, |mm y p| * t p + 1 / 2 * ∑ p, ∑ q, |VV y p q| * t p * t q := by
      simp only [WW', map_add, map_sum, map_mul, eval_C, eval_X]
    rw [e, _root_.sq, sum_mul_sum]
    refine add_le_add (sum_le_sum fun p _ => ?_) ?_
    · exact (mul_le_mul_of_nonneg_right (h.m1 p) (ht p)).trans_eq (one_mul _)
    rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun q _ => ?_) zero_le_two
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (h.V1 p q) (mul_nonneg (ht p) (ht q))).trans_eq (one_mul _)
  have P0 : 0 ≤ eval t (PP' y) := by
    rw [eval_PP']
    refine div_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => ?_) h.per0.le
    exact add_nonneg (le_trans (by norm_num) (h.lo _)) (ht _)
  refine (mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1; ring

lemma sqrt_fact_le (n : ℕ) : Real.sqrt n.factorial ≤ Real.sqrt n ^ n := by
  have h : (n.factorial : ℝ) ≤ (Real.sqrt n ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast Nat.factorial_le_pow n
  refine (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

/-- **Coefficient bound.** -/
lemma co_beta_le {y : Mat k} (h : NearY y) (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : (Fin k × Fin k) →₀ ℕ) :
    ‖co y α‖ * ∏ p, beta ρ (α p) ≤ (Real.exp 4 * k * ρ) ^ Series.dg α := by
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  set t : Fin k × Fin k → ℝ := fun p => Real.sqrt (α p) / k with htd
  have t0 : ∀ p, 0 ≤ t p := fun p => div_nonneg (Real.sqrt_nonneg _) k0.le
  set d : ℝ := (Series.dg α : ℝ) with hd
  have dsum : ∑ p, (α p : ℝ) = d := by rw [hd]; unfold Series.dg; push_cast; rfl
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have st : ∑ p, t p ≤ d := by
    rw [← dsum]
    refine sum_le_sum fun p _ => ?_
    refine (div_le_self (Real.sqrt_nonneg _) kR).trans ?_
    rcases Nat.eq_zero_or_pos (α p) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ α p := by exact_mod_cast h0
      exact Real.sqrt_le_iff.2 ⟨by linarith, le_self_pow₀ this two_ne_zero⟩
  have st2 : (∑ p, t p) ^ 2 ≤ d := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k × Fin k))) (f := fun p => Real.sqrt (α p))
    simp only [Real.sq_sqrt (Nat.cast_nonneg _), dsum, card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul] at h1
    have e : ∑ p, t p = (∑ p, Real.sqrt (α p)) / k := by simp only [htd, sum_div]
    rw [e, div_pow, div_le_iff₀ (by positivity)]
    refine h1.trans_eq (by ring)
  have S := sum_cf_le (maj_P h) (maj_W y) (low_W' y) t t0 {α}
  rw [sum_singleton] at S
  have S2 : cf (PP' y) (WW' y) α * mon t α ≤ Real.exp 4 ^ Series.dg α := by
    refine S.trans ((major_le h t t0).trans ?_)
    rw [← Real.exp_nat_mul, ← hd]
    refine Real.exp_le_exp.2 ?_
    linarith
  have B : ∏ p, beta ρ (α p) ≤ (k * ρ) ^ Series.dg α * mon t α := by
    have e : (k * ρ) ^ Series.dg α * mon t α = ∏ p, (Real.sqrt (α p) ^ α p * ρ ^ α p) := by
      unfold Series.dg mon
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [← mul_pow, ← mul_pow]
      congr 1
      simp only [htd]
      field_simp
    rw [e]
    refine prod_le_prod₀ (fun p _ => beta_nonneg hρ _) fun p _ => ?_
    exact mul_le_mul_of_nonneg_right (sqrt_fact_le _) (pow_nonneg hρ _)
  have n1 := norm_cf (maj_P h) (maj_W y) (low_W' y) α
  have c0 : 0 ≤ cf (PP' y) (WW' y) α := (norm_nonneg _).trans n1
  refine (mul_le_mul n1 B (prod_nonneg fun p _ => beta_nonneg hρ _) c0).trans ?_
  rw [mul_left_comm, mul_assoc (Real.exp 4), mul_pow (Real.exp 4), mul_comm (Real.exp 4 ^ Series.dg α)]
  exact mul_le_mul_of_nonneg_left S2 (pow_nonneg (mul_nonneg k0.le hρ) _)

lemma sum_pow_dg_le (A : Finset ((Fin k × Fin k) →₀ ℕ)) (hk : 1 ≤ k) :
    ∑ α ∈ A, (1 / (2 * (k : ℝ) ^ 2)) ^ Series.dg α ≤ 3 := by
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s : ℝ := 1 / (2 * (k : ℝ) ^ 2) with hs
  have s0 : 0 ≤ s := by positivity
  have s1 : s ≤ 1 / 2 := by
    rw [hs]
    refine one_div_le_one_div_of_le two_pos ?_
    have := one_le_pow₀ (n := 2) kR
    linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ α ∈ A, ∀ p, α p < M :=
    ⟨(A.sup fun α => univ.sup fun p => α p) + 1, fun α hα p => Nat.lt_succ_of_le
      ((le_sup (f := fun p => α p) (mem_univ p)).trans (le_sup (f := fun α => univ.sup fun p => α p) hα))⟩
  have h1 : ∑ α ∈ A, s ^ Series.dg α = ∑ f ∈ A.image (fun α : (Fin k × Fin k) →₀ ℕ => (DFunLike.coe α : Fin k × Fin k → ℕ)), ∏ p, s ^ f p := by
    rw [sum_image fun a _ b _ h => DFunLike.coe_injective h]
    exact sum_congr rfl fun α _ => (prod_pow_eq_pow_sum _ _ _).symm
  have h2 : A.image (fun α : (Fin k × Fin k) →₀ ℕ => (DFunLike.coe α : Fin k × Fin k → ℕ)) ⊆ Fintype.piFinset fun _ => range M := by
    intro f hf
    obtain ⟨α, hα, rfl⟩ := mem_image.1 hf
    exact Fintype.mem_piFinset.2 fun p => mem_range.2 (hM α hα p)
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun f _ _ => prod_nonneg fun p _ => pow_nonneg s0 _).trans ?_
  rw [← prod_univ_sum (fun _ => range M) fun _ j => s ^ j, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin]
  have geo : ∑ j ∈ range M, s ^ j ≤ 1 + 2 * s := by
    have s2 : s < 1 := by linarith
    have h3 := (summable_geometric_of_lt_one s0 s2).sum_le_tsum (range M) fun j _ => pow_nonneg s0 j
    rw [tsum_geometric_of_lt_one s0 s2] at h3
    refine h3.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left s1 s0
    nlinarith
  refine (pow_le_pow_left₀ (sum_nonneg fun j _ => pow_nonneg s0 j) (geo.trans
    (by linarith [Real.add_one_le_exp (2 * s)] : 1 + 2 * s ≤ Real.exp (2 * s))) _).trans ?_
  rw [← Real.exp_nat_mul]
  have e : ((k * k : ℕ) : ℝ) * (2 * s) = 1 := by
    have : (k : ℝ) ≠ 0 := by positivity
    rw [hs]; push_cast; field_simp
  rw [e]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- **Weight of one vertex.** -/
lemma vertex_sum_le {y : Mat k} (h : NearY y) (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : 2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * ρ) ≤ 1) (A : Finset ((Fin k × Fin k) →₀ ℕ)) (hA : 0 ∉ A) :
    ∑ α ∈ A, ‖co y α‖ * ∏ p, beta ρ (α p) ≤ 3 * (2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * ρ)) ^ 3 := by
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := Real.exp 4 * k * ρ with hxd
  have x0 : 0 ≤ x := by positivity
  set X0 : ℝ := 2 * (k : ℝ) ^ 2 * x with hX
  have X00 : 0 ≤ X0 := by positivity
  set s : ℝ := 1 / (2 * (k : ℝ) ^ 2) with hs
  have s0 : 0 ≤ s := by positivity
  have xs : x = X0 * s := by
    have : (k : ℝ) ≠ 0 := by positivity
    rw [hX, hs]; field_simp
  have term : ∀ α ∈ A, ‖co y α‖ * ∏ p, beta ρ (α p) ≤ X0 ^ 3 * s ^ Series.dg α := by
    intro α hα
    have α0 : α ≠ 0 := fun h => hA (h ▸ hα)
    rcases le_or_gt (Series.dg α) 2 with h2 | h2
    · rw [co_low h.per0.ne' α h2, if_neg α0, norm_zero, zero_mul]
      positivity
    refine (co_beta_le h hk hρ α).trans ?_
    rw [← hxd, xs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one X00 hx h2) (pow_nonneg s0 _)
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum, mul_comm 3]
  exact mul_le_mul_of_nonneg_left (sum_pow_dg_le A hk) (pow_nonneg X00 _)

end

end DenseHost.Blocks
