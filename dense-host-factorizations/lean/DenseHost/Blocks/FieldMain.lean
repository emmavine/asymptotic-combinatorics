module

public import DenseHost.Blocks.FieldDet
public import DenseHost.Blocks.Final6

@[expose] public section

/-!
# `FieldNear`, part 4: the determinant; `FieldRem → FieldNear`
-/

namespace DenseHost.Blocks

open Finset Filter Equiv MeasureTheory Matrix OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical Matrix.Norms.L2Operator

noncomputable section

variable {N k M : ℕ}

/-- **The remaining estimate**: the tilted Gaussian average of the remainder weights is close to `1`. -/
def FieldRem : Prop := Unif fun _ δ ε n g G k => 3 ≤ k → ∀ y : Mat k,
  (∀ p, |y p - 1| ≤ ((2 * n : ℕ) : ℝ) ^ (-(δ / 8))) →
  ∀ (M : ℕ) (e : Fin (2 * n) × (Fin k × Fin k) ≃ Fin M) (s : Fin (2 * n) → ℂ)
    (Q : Fin (2 * n) → Fin (2 * n) → ℝ) (l : Fin (2 * n) → ℝ)
    (E : Fin k × Fin k → Fin k × Fin k → ℝ) (μ : Fin k × Fin k → ℝ) (c : Fin M → ℝ),
    (∀ a, s a ^ 2 = (l a : ℂ)) →
    (∀ u v, ∑ a, l a * Q u a * Q v a = (k : ℝ) * centred G g u v) →
    (∀ a b, ∑ u, Q u a * Q u b = if a = b then 1 else 0) →
    (∀ p q, ∑ r, E p r * E q r = if p = q then 1 else 0) →
    (∀ p q, ∑ r, μ r * E p r * E q r = VV y p q) →
    (∀ a, |l a| ≤ k * ((2 * n : ℕ) : ℝ) ^ (-δ)) →
    (∀ a r, c (e (a, r)) = l a * μ r) → (∀ i, |c i| ≤ 1 / 2) →
    ‖gint (I := Fin M) (fun h => ∏ v, uu y (zv e s Q E (fun i => h i / Real.sqrt (1 - c i)) v)) - 1‖ ≤ ε

/-! ## Spectral sums -/

lemma sum_eig {ι : Type} [Fintype ι] [DecidableEq ι] (A Q : ι → ι → ℝ) (l : ι → ℝ)
    (hA : ∀ u v, ∑ a, l a * Q u a * Q v a = A u v)
    (ho : ∀ a b, ∑ u, Q u a * Q u b = if a = b then 1 else 0) :
    ∑ a, l a = ∑ u, A u u ∧ ∑ a, l a ^ 2 = ∑ u, ∑ v, A u v ^ 2 := by
  have h1 : ∀ a, ∑ u, Q u a * Q u a = 1 := fun a => by rw [ho, if_pos rfl]
  constructor
  · symm
    calc ∑ u, A u u = ∑ u, ∑ a, l a * (Q u a * Q u a) :=
          sum_congr rfl fun u _ => by
            rw [← hA]; exact sum_congr rfl fun a _ => by ring
      _ = ∑ a, l a * ∑ u, Q u a * Q u a := by
          rw [Finset.sum_comm]; simp only [mul_sum]
      _ = ∑ a, l a := by simp only [h1, mul_one]
  · symm
    calc ∑ u, ∑ v, A u v ^ 2 = ∑ u, ∑ v, ∑ a, ∑ b, (l a * l b) * ((Q u a * Q u b) * (Q v a * Q v b)) := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          rw [_root_.sq, ← hA, sum_mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ b, (l a * l b) * ((∑ u, Q u a * Q u b) * ∑ v, Q v a * Q v b) := by
          rw [sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [sum_mul_sum, mul_sum]
          exact sum_congr rfl fun u _ => by rw [mul_sum]
      _ = ∑ a, l a ^ 2 := by
          refine sum_congr rfl fun a _ => ?_
          simp only [ho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, _root_.sq]

/-! ## The values at `1` and near `1` -/

/-- Two places in different rows and columns. -/
def Cmp (p q : Fin k × Fin k) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2

lemma per_one : per (1 : Mat k) = k ! := by
  unfold per tp
  simp [Fintype.card_perm]

lemma cD_one (D : Finset (Fin k × Fin k)) :
    cD (1 : Mat k) D = ((univ.filter fun σ : Perm (Fin k) => D ⊆ gr σ).card : ℝ) := by
  unfold cD
  simp

lemma cD_one_single (p : Fin k × Fin k) : cD (1 : Mat k) {p} / per (1 : Mat k) = 1 / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast p.1.pos
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h : (univ.filter fun σ : Perm (Fin k) => {p} ⊆ gr σ) = E1 p.1 p.2 := by
    refine filter_congr fun σ _ => ?_
    simp [gr]
  rw [cD_one, per_one, h, div_eq_div_iff F0.ne' k0.ne', one_mul, mul_comm]
  exact_mod_cast card_E1 p.1 p.2

lemma cD_one_pair {p q : Fin k × Fin k} (hpq : p ≠ q) :
    cD (1 : Mat k) {p, q} / per (1 : Mat k) = if Cmp p q then 1 / ((k : ℝ) * k - k) else 0 := by
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h : (univ.filter fun σ : Perm (Fin k) => {p, q} ⊆ gr σ) = E2 p.1 q.1 p.2 q.2 := by
    refine filter_congr fun σ _ => ?_
    simp [gr, insert_subset_iff]
  rw [cD_one, per_one, h]
  split_ifs with hc
  · have := qE_E2 hc.1 hc.2
    unfold qE at this
    exact this
  · have : E2 p.1 q.1 p.2 q.2 = ∅ := by
      refine filter_eq_empty_iff.2 fun σ _ hσ => hc ⟨fun h1 => hpq ?_, fun h2 => hpq ?_⟩
      · refine Prod.ext h1 ?_
        rw [← hσ.1, ← hσ.2, h1]
      · refine Prod.ext (σ.injective ?_) h2
        rw [hσ.1, hσ.2, h2]
    rw [this, card_empty, Nat.cast_zero, zero_div]

/-- The Hessian at `1`. -/
def V1 (p q : Fin k × Fin k) : ℝ := (if Cmp p q then 1 / ((k : ℝ) * k - k) else 0) - 1 / (k : ℝ) ^ 2

lemma count_Cmp : ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, (if Cmp p q then (1 : ℝ) else 0) =
    ((k : ℝ) * k - k) ^ 2 := by
  have row : ∀ i : Fin k, ∑ j : Fin k, (if i ≠ j then (1 : ℝ) else 0) = (k : ℝ) - 1 := by
    intro i
    have h : ∀ j : Fin k, (if i ≠ j then (1 : ℝ) else 0) = 1 - if i = j then 1 else 0 := by
      intro j; split_ifs <;> simp_all
    simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq, mem_univ, if_true,
      nsmul_eq_mul, mul_one]
  have h : ∀ p : Fin k × Fin k, ∑ q : Fin k × Fin k, (if Cmp p q then (1 : ℝ) else 0) = ((k : ℝ) - 1) ^ 2 := by
    intro p
    have e : ∀ q : Fin k × Fin k, (if Cmp p q then (1 : ℝ) else 0) =
        (if p.1 ≠ q.1 then 1 else 0) * (if p.2 ≠ q.2 then 1 else 0) := by
      intro q; unfold Cmp; split_ifs <;> simp_all
    simp only [e]
    rw [Fintype.sum_prod_type]
    dsimp only
    refine (Finset.sum_mul_sum univ univ (fun x => if p.1 ≠ x then (1 : ℝ) else 0)
      (fun y => if p.2 ≠ y then (1 : ℝ) else 0)).symm.trans ?_
    rw [row, row, _root_.sq]
  simp only [h, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma sum_V1_sq (hk : 3 ≤ k) : ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, V1 p q ^ 2 = 2 / (k : ℝ) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have k1 : (k : ℝ) - 1 ≠ 0 := by
    intro h; linarith
  have kk : (k : ℝ) * k - k ≠ 0 := by
    rw [show (k : ℝ) * k - k = k * (k - 1) by ring]; exact mul_ne_zero k0 k1
  set a : ℝ := 1 / ((k : ℝ) * k - k) with ha
  set b : ℝ := 1 / (k : ℝ) ^ 2 with hb
  have h : ∀ p q : Fin k × Fin k, V1 p q ^ 2 = (a ^ 2 - 2 * a * b) * (if Cmp p q then 1 else 0) + b ^ 2 := by
    intro p q
    unfold V1
    rw [← ha, ← hb]
    split_ifs <;> ring
  simp only [h, sum_add_distrib, ← mul_sum, count_Cmp, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  rw [ha, hb]
  push_cast
  field_simp
  ring

lemma ratio_near {a b a0 b0 lo hi : ℝ} (b00 : 0 < b0) (a00 : 0 ≤ a0) (lo0 : 0 < lo)
    (ha1 : lo * a0 ≤ a) (ha2 : a ≤ hi * a0) (hb1 : lo * b0 ≤ b) (hb2 : b ≤ hi * b0)
    {t : ℝ} (h1 : (1 - t) * hi ≤ lo) (h2 : hi ≤ (1 + t) * lo) (t1 : t ≤ 1) (t0 : 0 ≤ t) :
    |a / b - a0 / b0| ≤ t * (a0 / b0) := by
  have b0' : 0 < b := lt_of_lt_of_le (mul_pos lo0 b00) hb1
  have hi0 : 0 ≤ hi := by
    have := nonneg_of_mul_nonneg_left (le_trans (mul_nonneg lo0.le b00.le) (hb1.trans hb2)) b00
    exact this
  have r0 : 0 ≤ a0 / b0 := div_nonneg a00 b00.le
  have e : a0 = a0 / b0 * b0 := by rw [div_mul_cancel₀ _ b00.ne']
  rw [abs_le]
  constructor
  · have : (1 - t) * (a0 / b0) ≤ a / b := by
      rw [le_div_iff₀ b0']
      have h3 := mul_le_mul_of_nonneg_left hb2 (mul_nonneg (show 0 ≤ 1 - t by linarith) r0)
      have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg r0 b00.le)
      have h5 : (1 - t) * (a0 / b0) * (hi * b0) = (1 - t) * hi * (a0 / b0 * b0) := by ring
      have h6 : lo * (a0 / b0 * b0) = lo * a0 := by rw [← e]
      linarith
    linarith
  · have : a / b ≤ (1 + t) * (a0 / b0) := by
      rw [div_le_iff₀ b0']
      have h3 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (show 0 ≤ 1 + t by linarith) r0)
      have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg r0 b00.le)
      have h5 : (1 + t) * (a0 / b0) * (lo * b0) = (1 + t) * lo * (a0 / b0 * b0) := by ring
      have h6 : hi * (a0 / b0 * b0) = hi * a0 := by rw [← e]
      linarith
    linarith

/-- The first two orders of `log per` near `1`. -/
lemma near_one (y : Mat k) {ρ : ℝ} (hρ : 0 ≤ ρ) (hk : 1 ≤ k) (hkρ : (k : ℝ) * ρ ≤ 1 / 8)
    (hy : ∀ p, |y p - 1| ≤ ρ) :
    0 < per y ∧ ∀ D : Finset (Fin k × Fin k),
      |cD y D / per y - cD (1 : Mat k) D / per (1 : Mat k)| ≤ 8 * k * ρ * (cD (1 : Mat k) D / per (1 : Mat k)) := by
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ρ1 : ρ ≤ 1 / 8 := (le_mul_of_one_le_left hρ kR).trans hkρ
  set lo : ℝ := (1 - ρ) ^ k with hlo
  set hi : ℝ := (1 + ρ) ^ k with hhi
  have lo0 : 0 < lo := pow_pos (by linarith) _
  have ylo : ∀ p, 1 - ρ ≤ y p := fun p => by have := (abs_le.1 (hy p)).1; linarith
  have yhi : ∀ p, y p ≤ 1 + ρ := fun p => by have := (abs_le.1 (hy p)).2; linarith
  have bounds : ∀ D : Finset (Fin k × Fin k), lo * cD (1 : Mat k) D ≤ cD y D ∧ cD y D ≤ hi * cD (1 : Mat k) D := by
    intro D
    have h : ∀ σ : Perm (Fin k), lo ≤ ∏ p ∈ gr σ \ D, y p ∧ ∏ p ∈ gr σ \ D, y p ≤ hi := by
      intro σ
      have hc : (gr σ \ D).card ≤ k := by
        refine (card_le_card sdiff_subset).trans ?_
        have e : gr σ = univ.image fun i => (i, σ i) := by
          ext ⟨i, j⟩; simp [gr]
        rw [e]
        exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
      constructor
      · refine (pow_le_pow_of_le_one (by linarith) (by linarith) hc).trans ?_
        rw [← prod_const]
        exact prod_le_prod₀ (fun _ _ => by linarith) fun p _ => ylo p
      · refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ 1 + ρ by linarith) hc)
        rw [← prod_const]
        exact prod_le_prod₀ (fun p _ => le_trans (by linarith) (ylo p)) fun p _ => yhi p
    rw [cD_one, card_filter, Nat.cast_sum, mul_sum, mul_sum]
    unfold cD
    constructor
    · refine sum_le_sum fun σ _ => ?_
      split_ifs
      · rw [Nat.cast_one, mul_one]; exact (h σ).1
      · simp
    · refine sum_le_sum fun σ _ => ?_
      split_ifs
      · rw [Nat.cast_one, mul_one]; exact (h σ).2
      · simp
  have pb := bounds ∅
  rw [cD_empty, cD_empty] at pb
  have p1 : 0 < per (1 : Mat k) := by rw [per_one]; exact_mod_cast Nat.factorial_pos k
  have py : 0 < per y := lt_of_lt_of_le (mul_pos lo0 p1) pb.1
  refine ⟨py, fun D => ?_⟩
  have hi2 : hi ≤ 1 + 2 * (k * ρ) := by
    have h1 : hi ≤ Real.exp (k * ρ) := by
      rw [hhi, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ]) k
    refine h1.trans ?_
    have h2 := Real.abs_exp_sub_one_le (x := k * ρ)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (show 0 ≤ (k : ℝ) * ρ by positivity)] at h2
    have := (le_abs_self _).trans h2
    linarith
  have lo2 : 1 - k * ρ ≤ lo := by
    have h := one_add_mul_le_pow (a := -ρ) (by linarith) k
    rw [hlo, sub_eq_add_neg 1 ρ]
    refine le_trans (le_of_eq ?_) h
    ring
  have u0 : 0 ≤ (k : ℝ) * ρ := by positivity
  set u : ℝ := k * ρ with hu
  have hi0 : 0 < hi := pow_pos (by linarith) _
  refine ratio_near p1 (sum_nonneg fun σ _ => by split_ifs <;> simp) lo0 (bounds D).1 (bounds D).2 pb.1 pb.2
    ?_ ?_ (by rw [show 8 * (k : ℝ) * ρ = 8 * u by rw [hu]; ring]; linarith)
    (by positivity)
  · rw [show 8 * (k : ℝ) * ρ = 8 * u by rw [hu]; ring]
    have h1 := mul_le_mul_of_nonneg_left hi2 (show 0 ≤ 1 - 8 * u by linarith)
    have := mul_nonneg u0 u0
    linarith
  · rw [show 8 * (k : ℝ) * ρ = 8 * u by rw [hu]; ring]
    have h1 := mul_le_mul_of_nonneg_left lo2 (show 0 ≤ 1 + 8 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_left hkρ u0
    linarith

/-- `tr V` and `tr V²` near `1`. -/
lemma traces (y : Mat k) {ρ : ℝ} (hρ : 0 ≤ ρ) (hk : 3 ≤ k) (hkρ : (k : ℝ) * ρ ≤ 1 / 8)
    (hy : ∀ p, |y p - 1| ≤ ρ) :
    |∑ p, VV y p p + 1| ≤ 24 * k * ρ ∧ |∑ p, ∑ q, VV y p q ^ 2 - 2 / (k : ℝ)| ≤ 1000 * (k : ℝ) ^ 4 * ρ ∧
      ∑ p, ∑ q, VV y p q ^ 2 ≤ 16 * (k : ℝ) ^ 4 := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  obtain ⟨py, near⟩ := near_one y hρ (by omega) hkρ hy
  set u : ℝ := k * ρ with hu
  have u0 : 0 ≤ u := by positivity
  have hm : ∀ p, |mm y p - 1 / k| ≤ 8 * u * (1 / k) := by
    intro p
    have h := near {p}
    rw [cD_one_single] at h
    refine h.trans_eq (by rw [hu]; ring)
  have ik : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) kR
  have ik0 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hm2 : ∀ p, |mm y p| ≤ 2 / k := by
    intro p
    have h := abs_le.1 (hm p)
    have := mul_le_mul_of_nonneg_right (show 8 * u ≤ 1 by linarith) ik0
    have m0 : 0 ≤ mm y p := by
      have := h.1; linarith
    rw [abs_of_nonneg m0, show 2 / (k : ℝ) = 1 / k + 1 / k by ring]
    linarith [h.2]
  have hmm : ∀ p q, |mm y p * mm y q - 1 / (k : ℝ) ^ 2| ≤ 24 * u * (1 / (k : ℝ) ^ 2) := by
    intro p q
    have e : mm y p * mm y q - 1 / (k : ℝ) ^ 2 =
        (mm y p - 1 / k) * mm y q + (1 / k) * (mm y q - 1 / k) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ik0]
    have h1 := mul_le_mul (hm p) (hm2 q) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hm q) ik0
    refine (add_le_add h1 h2).trans_eq ?_
    ring
  have diag : ∀ p, VV y p p = -(mm y p * mm y p) := by
    intro p; unfold VV; rw [if_pos rfl, zero_sub]
  have kk : 0 < (k : ℝ) * k - k := by nlinarith
  have kk2 : 1 / ((k : ℝ) * k - k) ≤ 1 / k := one_div_le_one_div_of_le k0 (by nlinarith)
  have Hp : ∀ p q, |VV y p q - V1 p q| ≤ 32 * u * (1 / k) := by
    intro p q
    unfold VV V1
    have key : |(if p = q then 0 else cD y {p, q} / per y) - (if Cmp p q then 1 / ((k : ℝ) * k - k) else 0)| ≤
        8 * u * (1 / k) := by
      by_cases hpq : p = q
      · have : ¬ Cmp p q := fun h => h.1 (by rw [hpq])
        rw [if_pos hpq, if_neg this, sub_zero, abs_zero]
        positivity
      rw [if_neg hpq]
      have h := near {p, q}
      rw [cD_one_pair hpq] at h
      refine h.trans ?_
      rw [show 8 * (k : ℝ) * ρ = 8 * u by rw [hu]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · exact kk2
      · exact ik0
    have h2 := hmm p q
    have e : (if p = q then 0 else cD y {p, q} / per y) - mm y p * mm y q -
        ((if Cmp p q then 1 / ((k : ℝ) * k - k) else 0) - 1 / (k : ℝ) ^ 2) =
        ((if p = q then 0 else cD y {p, q} / per y) - (if Cmp p q then 1 / ((k : ℝ) * k - k) else 0)) -
          (mm y p * mm y q - 1 / (k : ℝ) ^ 2) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add key h2).trans ?_)
    have h3 : 1 / (k : ℝ) ^ 2 ≤ 1 / k :=
      one_div_le_one_div_of_le k0 (le_self_pow₀ (by linarith) two_ne_zero)
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 24 * u by positivity)
    linarith
  have V1b : ∀ p q : Fin k × Fin k, |V1 p q| ≤ 2 / k := by
    intro p q
    unfold V1
    have h3 : 1 / (k : ℝ) ^ 2 ≤ 1 / k :=
      one_div_le_one_div_of_le k0 (le_self_pow₀ (by linarith) two_ne_zero)
    have h4 : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
    have h5 : 2 / (k : ℝ) = 1 / k + 1 / k := by ring
    have h6 : 0 ≤ 1 / ((k : ℝ) * k - k) := (one_div_pos.2 kk).le
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have Vb : ∀ p q, |VV y p q| ≤ 6 / k := by
    intro p q
    have h := abs_sub_abs_le_abs_sub (VV y p q) (V1 p q)
    have h1 := Hp p q
    have h2 := V1b p q
    have h3 := mul_le_mul_of_nonneg_right (show 32 * u ≤ 4 by linarith) ik0
    have h4 : 6 / (k : ℝ) = 4 * (1 / k) + 2 / k := by ring
    linarith
  have card2 : (univ : Finset (Fin k × Fin k)).card = k * k := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · have e : ∑ p, VV y p p + 1 = -∑ p : Fin k × Fin k, (mm y p * mm y p - 1 / (k : ℝ) ^ 2) := by
      simp only [diag, sum_neg_distrib, sum_sub_distrib, sum_const, card2, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => hmm p p).trans_eq ?_)
    rw [sum_const, card2, nsmul_eq_mul, hu]
    push_cast
    field_simp
  · rw [← sum_V1_sq hk, ← sum_sub_distrib]
    have h : ∀ p q : Fin k × Fin k, |VV y p q ^ 2 - V1 p q ^ 2| ≤ 256 * u * (1 / k) * (1 / k) := by
      intro p q
      rw [sq_sub_sq, abs_mul]
      have h1 : |VV y p q + V1 p q| ≤ 8 / k := by
        refine (abs_add_le _ _).trans ((add_le_add (Vb p q) (V1b p q)).trans_eq (by ring))
      refine (mul_le_mul h1 (Hp p q) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ p : Fin k × Fin k, |∑ q, VV y p q ^ 2 - ∑ q, V1 p q ^ 2| ≤
        ∑ _q : Fin k × Fin k, 256 * u * (1 / k) * (1 / k) := by
      intro p
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => h p q)
    refine (sum_le_sum fun p _ => ?_).trans_eq (?_ : ∑ _p : Fin k × Fin k,
      ∑ _q : Fin k × Fin k, 256 * u * (1 / k) * (1 / k) = 256 * (k : ℝ) ^ 3 * ρ)
      |>.trans ?_
    · exact h2 p
    · simp only [sum_const, card2, nsmul_eq_mul, hu]
      push_cast
      field_simp
    · have h3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_right h3 hρ
      have h4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 * ρ := by positivity
      linarith
  · have h : ∀ p q : Fin k × Fin k, VV y p q ^ 2 ≤ 4 := by
      intro p q
      have h1 : |VV y p q| ≤ 2 := by
        refine (Vb p q).trans ?_
        rw [div_le_iff₀ k0]; linarith
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at this
      linarith
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => h p q).trans ?_
    simp only [sum_const, card2, nsmul_eq_mul]
    push_cast
    have h4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    refine le_trans (le_of_eq (by ring)) (show 4 * (k : ℝ) ^ 4 ≤ 16 * (k : ℝ) ^ 4 by linarith)

/-! ## The determinant -/

lemma log_quad {x : ℝ} (hx : |x| ≤ 1 / 2) : |-(Real.log (1 - x)) / 2 - (x / 2 + x ^ 2 / 4)| ≤ |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by linarith) 2
  rw [sum_range_succ, sum_range_succ, sum_range_zero] at h
  norm_num at h
  have h2 : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |x|) by linarith) (pow_nonneg (abs_nonneg x) 3)
    linarith
  have h3 := h.trans h2
  rw [show -(Real.log (1 - x)) / 2 - (x / 2 + x ^ 2 / 4) = -((x + x ^ 2 / 2 + Real.log (1 - x)) / 2) by ring,
    abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

lemma prod_sqrt_inv {ι : Type} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, c i < 1) :
    ∏ i, (Real.sqrt (1 - c i))⁻¹ = Real.exp (∑ i, -(Real.log (1 - c i)) / 2) := by
  rw [Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  have h : 0 < 1 - c i := by linarith [hc i]
  rw [neg_div, Real.exp_neg, ← Real.log_sqrt h.le, Real.exp_log (Real.sqrt_pos.2 h)]

/-- The sum of the squares of the centred matrix of a regular graph. -/
lemma sum_centred (G : SimpleGraph (Fin N)) {g : ℕ} (hreg : IsRegular G g) (hN : 0 < N) (hg : 0 < g) :
    ∑ u, centred G g u u = -1 ∧ ∑ u, ∑ v, centred G g u v ^ 2 = (N : ℝ) / g - 1 ∧
      ∀ u, ∑ v, centred G g u v = 0 := by
  have NR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have gR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have deg : ∀ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = g := by
    intro u
    rw [sum_boole, hreg u]
  refine ⟨?_, ?_, fun u => ?_⟩
  · have h : ∀ u, centred G g u u = -(1 / N) := by
      intro u
      simp [centred, adj]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have h : ∀ u v, centred G g u v ^ 2 =
        (if G.Adj u v then (1 : ℝ) else 0) * (1 / (g : ℝ) ^ 2 - 2 / (g * N)) + 1 / (N : ℝ) ^ 2 := by
      intro u v
      simp only [centred, adj, of_apply]
      split_ifs <;> ring
    simp only [h, sum_add_distrib, ← sum_mul, deg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have h : ∀ v, centred G g u v = (if G.Adj u v then (1 : ℝ) else 0) / g - 1 / N := by
      intro v; simp [centred, adj]
    simp only [h, sum_sub_distrib, ← sum_div, deg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

set_option maxHeartbeats 2000000 in
theorem fieldNear_of_rem (H : FieldRem) : FieldNear := by
  intro c₀ hc δ hδ hδ1 ε hε
  set t : ℝ := δ / 10 ^ 6 with ht
  have t0 : 0 < t := by positivity
  set ε' : ℝ := min ε 1 with hε'
  have ε0 : 0 < ε' := lt_min hε one_pos
  have ε1 : ε' ≤ 1 := min_le_right _ _
  set C : ℝ := 1000000 * (1 + 1 / c₀) with hC
  have C0 : 0 < C := by
    have : 0 < 1 / c₀ := by positivity
    positivity
  obtain ⟨n₁, hn₁⟩ := H c₀ hc δ hδ hδ1 (ε' / 4) (by positivity)
  have E := (ev_rpow (e := δ / 8 - 9 * t) (τ := ε' / (10 * C)) (by rw [ht]; linarith) (by positivity)).and <|
    eventually_ge_atTop 1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 E
  refine ⟨max n₀ n₁, fun n hn g G hG k hk1 hkT hk3 y hy => ?_⟩
  obtain ⟨E1', hn1⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
  have FR := hn₁ n (le_trans (le_max_right _ _) hn) g G hG k hk1 hkT hk3 y hy
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 2 ≤ 2 * n)
  have N0 : 0 < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  have hNnat : 0 < 2 * n := by omega
  set T : ℝ := Tn δ n with hT
  have eT : T = N ^ t := rfl
  have T1 : 1 ≤ T := by rw [eT]; exact Real.one_le_rpow N1 t0.le
  have Tp : ∀ j : ℕ, T ^ j = N ^ (t * j) := fun j => by rw [eT, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have k0 : (0 : ℝ) < k := by linarith
  have kpow : ∀ j : ℕ, (k : ℝ) ^ j ≤ 2 ^ j * T ^ j := fun j => by
    rw [← mul_pow]; exact pow_le_pow_left₀ k0.le hkT j
  have gN : c₀ * N ≤ g := hG.dense
  have gR : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) gN
  have hg : 0 < g := by exact_mod_cast gR
  have hp : pp n g = (g : ℝ) / N := rfl
  have gle : g ≤ 2 * n := by
    obtain ⟨u⟩ : Nonempty (Fin (2 * n)) := ⟨⟨0, hNnat⟩⟩
    rw [← hG.regular u]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  set q : ℝ := N / g - 1 with hq
  have q0 : 0 ≤ q := by
    rw [hq, sub_nonneg, le_div_iff₀ gR, one_mul, hN]; exact_mod_cast gle
  have qc : q ≤ 1 / c₀ := by
    have h1 : N / g ≤ 1 / c₀ := by
      rw [div_le_div_iff₀ gR hc, one_mul, mul_comm]; exact gN
    linarith
  set β : ℝ := N ^ (-δ) with hβd
  have β0 : 0 < β := Real.rpow_pos_of_pos N0 _
  set ρ : ℝ := N ^ (-(δ / 8)) with hρd
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos N0 _
  have βρ : β ≤ ρ := Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
  have T9ρ : C * (T ^ 9 * ρ) ≤ ε' / 10 := by
    have e : T ^ 9 * ρ = N ^ (-(δ / 8 - 9 * t)) := by
      rw [Tp, hρd, ← Real.rpow_add N0]; congr 1; push_cast; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left E1' C0.le).trans_eq ?_
    field_simp
  have k9ρ : C * ((k : ℝ) ^ 9 * ρ) ≤ 512 * (ε' / 10) := by
    have h1 := mul_le_mul_of_nonneg_right ((kpow 9).trans_eq (show (2 : ℝ) ^ 9 * T ^ 9 = 512 * T ^ 9 by norm_num)) ρ0.le
    have h2 := mul_le_mul_of_nonneg_left h1 C0.le
    linarith
  have k9ρ1 : (k : ℝ) ^ 9 * ρ ≤ 512 / 1000000 := by
    have h1 : 1000000 ≤ C := by
      rw [hC]
      have : 0 ≤ 1 / c₀ := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k : ℝ) ^ 9 * ρ by positivity)
    linarith
  have kk6 : ∀ j : ℕ, j ≤ 9 → (k : ℝ) ^ j * ρ ≤ (k : ℝ) ^ 9 * ρ := fun j hj =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) ρ0.le
  have hkρ : (k : ℝ) * ρ ≤ 1 / 8 := by
    have := kk6 1 (by norm_num)
    rw [pow_one] at this
    linarith
  obtain ⟨py, _⟩ := near_one y ρ0.le (by omega : 1 ≤ k) hkρ hy
  obtain ⟨trV, trV2, trV2b⟩ := traces y ρ0.le hk3 hkρ hy
  obtain ⟨cd, c2, crow⟩ := sum_centred G hG.regular hNnat hg
  set W : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v => (k : ℝ) * centred G g u v with hW
  have Wsym : ∀ u v, W u v = W v u := fun u v => by simp only [hW, sym_centred G g u v]
  have Wrow : ∀ u, ∑ v, W u v = 0 := fun u => by simp only [hW, ← mul_sum, crow, mul_zero]
  have Vsym : ∀ p q : Fin k × Fin k, VV y p q = VV y q p := by
    intro p q
    unfold VV
    rw [pair_comm p q, mul_comm (mm y p)]
    exact congrArg (· - _) (if_congr eq_comm rfl rfl)
  obtain ⟨Q, l, hQ, hQo', hQo⟩ := eig W Wsym
  obtain ⟨Ee, μ, hμ, hEo, hEo'⟩ := eig (VV y) Vsym
  set s : Fin (2 * n) → ℂ := fun a => (l a : ℂ) ^ (1 / 2 : ℂ) with hsd
  have hs : ∀ a, s a ^ 2 = (l a : ℂ) := by
    intro a
    have := Complex.cpow_nat_inv_pow (l a : ℂ) two_ne_zero
    rw [hsd]
    simpa [one_div] using this
  set M := Fintype.card (Fin (2 * n) × (Fin k × Fin k)) with hM
  set e : Fin (2 * n) × (Fin k × Fin k) ≃ Fin M := Fintype.equivFin _ with he
  set c : Fin M → ℝ := fun i => l (e.symm i).1 * μ (e.symm i).2 with hcd
  have hcv : ∀ a r, c (e (a, r)) = l a * μ r := fun a r => by
    simp only [hcd, e.symm_apply_apply]
  have hQc : ∀ a b : Fin (2 * n), ∑ u, Q u a * Q u b = if a = b then 1 else 0 := fun a b => by
    convert hQo a b
  have hEc : ∀ a b : Fin k × Fin k, ∑ u, Ee u a * Ee u b = if a = b then 1 else 0 := fun a b => by
    convert hEo' a b
  have hEr : ∀ a b : Fin k × Fin k, ∑ u, Ee a u * Ee b u = if a = b then 1 else 0 := fun a b => by
    convert hEo a b
  -- the eigenvalues are small
  have lb : ∀ a, |l a| ≤ k * β := by
    intro a
    set R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := centred G g with hR
    have nRc : ‖R.map Complex.ofReal‖ ≤ β := norm_map_le R β0.le hG.norm_le
    have h := bd_of_norm _ nRc (fun u => (Q u a : ℂ))
    have h1 : ∑ u, ‖(Q u a : ℂ)‖ ^ 2 = 1 := by
      have : ∀ u, ‖(Q u a : ℂ)‖ ^ 2 = Q u a * Q u a := fun u => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, _root_.sq]
      simp only [this, hQo, if_true]
    have h2 : ∑ u, ∑ v, W u v * (Q u a * Q v a) = l a := by
      have h3 : ∀ u, ∑ v, W u v * (Q u a * Q v a) = l a * (Q u a * Q u a) := by
        intro u
        have : ∑ v, W u v * Q v a = l a * Q u a := by
          calc ∑ v, W u v * Q v a = ∑ b, (l b * Q u b) * ∑ v, Q v b * Q v a := by
                simp only [← hQ, sum_mul, mul_sum]
                rw [Finset.sum_comm]
                exact sum_congr rfl fun b _ => sum_congr rfl fun v _ => by ring
            _ = l a * Q u a := by
                simp only [hQo, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
        calc ∑ v, W u v * (Q u a * Q v a) = Q u a * ∑ v, W u v * Q v a := by
              rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
          _ = l a * (Q u a * Q u a) := by rw [this]; ring
      simp only [h3, ← mul_sum, hQo, if_true, mul_one]
    have h4 : ∑ u, ∑ v, (R.map Complex.ofReal) u v * ((Q u a : ℂ) * (Q v a : ℂ)) =
        ((∑ u, ∑ v, R u v * (Q u a * Q v a) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h4, h1, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    have h5 : l a = k * ∑ u, ∑ v, R u v * (Q u a * Q v a) := by
      rw [← h2, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by simp only [hW]; ring
    rw [h5, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h k0.le
  -- traces
  have muS := sum_eig (VV y) Ee μ hμ hEc
  have lS := sum_eig W Q l hQ hQc
  have trW : ∑ a, l a = -k := by
    rw [lS.1]
    simp only [hW, ← mul_sum, cd]; ring
  have trW2 : ∑ a, l a ^ 2 = (k : ℝ) ^ 2 * q := by
    rw [lS.2, hq, hN, ← c2, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by simp only [hW]; ring
  have mub : ∀ r, |μ r| ≤ 4 * (k : ℝ) ^ 2 := by
    intro r
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : μ r ^ 2 ≤ ∑ r, μ r ^ 2 :=
      single_le_sum (f := fun r => μ r ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
    rw [muS.2] at h1
    refine h1.trans (trV2b.trans_eq (by ring))
  have cb : ∀ i, |c i| ≤ 4 * (k : ℝ) ^ 3 * ρ := by
    intro i
    rw [hcd]
    simp only [abs_mul]
    refine (mul_le_mul (lb _) (mub _) (abs_nonneg _) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left βρ (show (0 : ℝ) ≤ 4 * (k : ℝ) ^ 3 by positivity)
    linarith
  have c12 : ∀ i, |c i| ≤ 1 / 2 := by
    intro i
    have := kk6 3 (by norm_num)
    refine (cb i).trans ?_
    linarith
  have c1 : ∀ i, c i < 1 := fun i => lt_of_le_of_lt ((le_abs_self _).trans (c12 i)) (by norm_num)
  -- the factorisation
  have F := field_factor e W Wsym Wrow y py s Q l hs Ee μ hQ hQc hEr hEc hμ c hcv c1
  have G1 := FR M e s Q l Ee μ c hs hQ (fun a b => by convert hQc a b) hEr hμ lb hcv c12
  set Gv : ℂ := gint (I := Fin M) (fun h => ∏ v, uu y (zv e s Q Ee (fun i => h i / Real.sqrt (1 - c i)) v)) with hGv
  -- the determinant
  set S : ℝ := ∑ i, -(Real.log (1 - c i)) / 2 with hS
  have sumc : ∀ f : ℝ → ℝ, ∑ i, f (c i) = ∑ a, ∑ r, f (l a * μ r) := by
    intro f
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [hcv]
  have s1 : ∑ i, c i = (-(k : ℝ)) * ∑ p, VV y p p := by
    rw [sumc fun x => x, ← sum_mul_sum, trW, muS.1]
  have s2 : ∑ i, c i ^ 2 = ((k : ℝ) ^ 2 * q) * ∑ p, ∑ r, VV y p r ^ 2 := by
    rw [sumc fun x => x ^ 2]
    simp only [mul_pow]
    rw [← sum_mul_sum, trW2, muS.2]
  have err : |S - (k : ℝ) / (2 * pp n g)| ≤ ε' / 10 := by
    have h1 : |S - ((∑ i, c i) / 2 + (∑ i, c i ^ 2) / 4)| ≤ 4 * (k : ℝ) ^ 3 * ρ * ∑ i, c i ^ 2 := by
      rw [hS, sum_div, sum_div, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (log_quad (c12 i)).trans ?_)
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (cb i) (sq_nonneg _)
    have target : (k : ℝ) / (2 * pp n g) = k / 2 + k * q / 2 := by
      rw [hp, hq]
      field_simp
      ring
    set e1 : ℝ := ∑ p, VV y p p + 1 with he1
    set e2 : ℝ := ∑ p, ∑ r, VV y p r ^ 2 - 2 / (k : ℝ) with he2
    have m1 : (∑ i, c i) / 2 + (∑ i, c i ^ 2) / 4 - (k : ℝ) / (2 * pp n g) =
        -(k * e1) / 2 + (k : ℝ) ^ 2 * q * e2 / 4 := by
      rw [s1, s2, target, show ∑ p, VV y p p = e1 - 1 by rw [he1]; ring,
        show ∑ p, ∑ r, VV y p r ^ 2 = e2 + 2 / (k : ℝ) by rw [he2]; ring]
      field_simp
      ring
    have b1 : |-(k * e1) / 2| ≤ 12 * ((k : ℝ) ^ 9 * ρ) := by
      rw [abs_div, abs_neg, abs_mul, Nat.abs_cast, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h := mul_le_mul_of_nonneg_left trV k0.le
      have := kk6 2 (by norm_num)
      have e : (k : ℝ) * (24 * k * ρ) = 24 * ((k : ℝ) ^ 2 * ρ) := by ring
      linarith
    have b2' : |(k : ℝ) ^ 2 * q * e2 / 4| ≤ 250 * (1 / c₀) * ((k : ℝ) ^ 6 * ρ) := by
      rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) ^ 2 * q by positivity),
        abs_of_pos (show (0 : ℝ) < 4 by norm_num), div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left qc (sq_nonneg _)) trV2 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have b2 : |(k : ℝ) ^ 2 * q * e2 / 4| ≤ 250 * (1 / c₀) * ((k : ℝ) ^ 9 * ρ) :=
      b2'.trans (mul_le_mul_of_nonneg_left (kk6 6 (by norm_num)) (by positivity))
    have b3 : 4 * (k : ℝ) ^ 3 * ρ * ∑ i, c i ^ 2 ≤ 64 * (1 / c₀) * ((k : ℝ) ^ 9 * ρ) := by
      rw [s2]
      have h1 : (k : ℝ) ^ 2 * q * ∑ p, ∑ r, VV y p r ^ 2 ≤ (k : ℝ) ^ 2 * (1 / c₀) * (16 * (k : ℝ) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left qc (sq_nonneg _)) trV2b
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (k : ℝ) ^ 3 * ρ by positivity)).trans_eq ?_
      ring
    have tri : |S - (k : ℝ) / (2 * pp n g)| ≤ |S - ((∑ i, c i) / 2 + (∑ i, c i ^ 2) / 4)| +
        |-(k * e1) / 2 + (k : ℝ) ^ 2 * q * e2 / 4| := by
      rw [← m1]
      exact abs_sub_le _ _ _
    have tri2 := abs_add_le (-(k * e1) / 2) ((k : ℝ) ^ 2 * q * e2 / 4)
    have fin : (12 + 314 * (1 / c₀)) * ((k : ℝ) ^ 9 * ρ) ≤ ε' / 10 := by
      have h1 : (12 + 314 * (1 / c₀)) * 512 ≤ C := by
        rw [hC]
        have : 0 ≤ 1 / c₀ := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k : ℝ) ^ 9 * ρ by positivity)
      linarith
    linarith
  -- conclusion
  have D : ∏ i, (Real.sqrt (1 - c i))⁻¹ = Real.exp S := prod_sqrt_inv c c1
  set Ex : ℝ := Real.exp (k / (2 * pp n g)) with hEx
  set η : ℝ := S - k / (2 * pp n g) with hη
  have eS : Real.exp S = Ex * Real.exp η := by
    rw [hEx, ← Real.exp_add, hη]; ring_nf
  have eF : ((Phi W y - Ex * per y ^ (2 * n) : ℝ) : ℂ) =
      ((Ex * per y ^ (2 * n) : ℝ) : ℂ) * ((Real.exp η : ℂ) * Gv - 1) := by
    rw [Complex.ofReal_sub, F, D, eS]
    push_cast
    ring
  have P0 : 0 < Ex * per y ^ (2 * n) := mul_pos (Real.exp_pos _) (pow_pos py _)
  have key : ‖(Real.exp η : ℂ) * Gv - 1‖ ≤ ε' := by
    have h1 : |Real.exp η - 1| ≤ ε' / 5 := by
      have := Real.abs_exp_sub_one_le (x := η) (err.trans (by linarith))
      linarith
    have h2 : (Real.exp η : ℂ) * Gv - 1 = (Real.exp η : ℂ) * (Gv - 1) + ((Real.exp η - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h3 : Real.exp η ≤ 2 := by
      have := (abs_le.1 h1).2; linarith
    have h4 := mul_le_mul h3 G1 (norm_nonneg _) zero_le_two
    linarith
  have h := congrArg (fun z : ℂ => ‖z‖) eF
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  change |Phi W y - Ex * per y ^ (2 * n)| ≤ ε * (Ex * per y ^ (2 * n))
  rw [h, abs_of_pos (Real.exp_pos _ : 0 < Ex), abs_of_pos (pow_pos py _), mul_comm ε]
  exact mul_le_mul_of_nonneg_left (key.trans (min_le_left _ _)) P0.le

end

end DenseHost.Blocks
