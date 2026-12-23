module

public import Mathlib

/-!
# One colour: interlacing sets

`Conf N m` is the set of increasing `m`-tuples in `{1, …, N}`. The interlacing relation
`x₁ ≤ y₁ < x₂ ≤ y₂ < ⋯ < x_m ≤ y_m` has explicit positive eigenvectors, determinants of cosines
and sines.
-/

@[expose] public section

open scoped Real
open Finset Matrix

namespace RibbonTilings

variable {N m : ℕ}

def cset (N m : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ => Icc (1 : ℤ) N).filter fun x => StrictMono x

abbrev Cf (N m : ℕ) := {x // x ∈ cset N m}

lemma mem_cset {x : Fin m → ℤ} : x ∈ cset N m ↔ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ StrictMono x := by
  simp [cset, Fintype.mem_piFinset]

def Il (x y : Fin m → ℤ) : Prop := ∀ i, x i ≤ y i ∧ ∀ j, i < j → y i < x j

instance : DecidableRel (Il (m := m)) := fun _ _ => by unfold Il; infer_instance

noncomputable def th (N : ℕ) (j : ℕ) : ℝ := (2 * j + 1) * π / (2 * N + 1)

noncomputable def cosM (N m : ℕ) (x : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => Real.cos (th N j * (x i - 1 / 2))

noncomputable def sinM (N m : ℕ) (y : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => Real.sin (th N j * y i)

noncomputable def sig (N m : ℕ) : ℝ := ∏ j : Fin m, (2 * Real.sin (th N j / 2))⁻¹

lemma sin_half_pos (j : Fin m) (h : m ≤ N) : 0 < Real.sin (th N j / 2) := by
  have hj : (j : ℕ) < N := lt_of_lt_of_le j.isLt h
  have h1 : (2 * ((j : ℕ) : ℝ) + 1) < 2 * N + 1 := by
    have : 2 * (j : ℕ) + 1 < 2 * N + 1 := by omega
    exact_mod_cast this
  refine Real.sin_pos_of_pos_of_lt_pi (by unfold th; positivity) ?_
  unfold th
  rw [div_div, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

lemma sig_pos (h : m ≤ N) : 0 < sig N m :=
  prod_pos fun j _ => inv_pos.2 (mul_pos two_pos (sin_half_pos j h))

private lemma sum_Ico_sin (θ : ℝ) (a : ℤ) :
    ∀ b, a ≤ b → (∑ v ∈ Ico a b, Real.sin (θ * v)) * (2 * Real.sin (θ / 2))
      = Real.cos (θ * (a - 1 / 2)) - Real.cos (θ * (b - 1 / 2)) := by
  intro b hb
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  clear hb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring]
    set b := a + (k : ℤ) with hb
    have e : Ico a (b + 1) = insert b (Ico a b) := by
      ext v; simp only [mem_Ico, mem_insert]; omega
    rw [e, sum_insert (by simp), add_mul, ih]
    have h1 : θ * (b - 1 / 2) = θ * b - θ / 2 := by ring
    have h2 : θ * (((b + 1 : ℤ) : ℝ) - 1 / 2) = θ * b + θ / 2 := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

private lemma sum_Ioc_cos (θ : ℝ) (a : ℤ) :
    ∀ b, a ≤ b → (∑ v ∈ Ioc a b, Real.cos (θ * (v - 1 / 2))) * (2 * Real.sin (θ / 2))
      = Real.sin (θ * b) - Real.sin (θ * a) := by
  intro b hb
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  clear hb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring]
    set b := a + (k : ℤ) with hb
    have e : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
      ext v; simp only [mem_Ioc, mem_insert]; omega
    rw [e, sum_insert (by simp), add_mul, ih]
    have h1 : θ * (((b + 1 : ℤ) : ℝ) - 1 / 2) = θ * b + θ / 2 := by push_cast; ring
    have h2 : θ * ((b + 1 : ℤ) : ℝ) = (θ * b + θ / 2) + θ / 2 := by push_cast; ring
    have h3 : Real.sin (θ * (b : ℝ)) = Real.sin ((θ * b + θ / 2) - θ / 2) := by
      congr 1; ring
    rw [h1, h2, h3]
    generalize θ * (b : ℝ) + θ / 2 = u
    rw [Real.sin_add u (θ / 2), Real.sin_sub u (θ / 2)]; ring

/-- Determinant of a matrix whose rows are sums over finite sets. -/
lemma det_sum_rows (s : Fin m → Finset ℤ) (f : ℤ → Fin m → ℝ) :
    (Matrix.of fun i j => ∑ v ∈ s i, f v j).det
      = ∑ y ∈ Fintype.piFinset s, (Matrix.of fun i j => f (y i) j).det := by
  have h := (Matrix.detRowAlternating (R := ℝ) (n := Fin m)).toMultilinearMap.map_sum_finset
    (fun (_ : Fin m) (v : ℤ) => f v) s
  have e : (fun i => ∑ v ∈ s i, f v) = Matrix.of fun i j => ∑ v ∈ s i, f v j := by
    funext i j; simp [Finset.sum_apply]
  rw [e] at h
  exact h

/-- Upper bidiagonal matrix `r_i - r_{i+1}`. -/
private def bidiag (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k => if k = i then 1 else if (k : ℕ) = i + 1 then -1 else 0

private lemma det_bidiag : (bidiag m).det = 1 := by
  rw [det_of_upperTriangular]
  · exact prod_eq_one fun i _ => by simp [bidiag]
  · intro i j hij
    change j < i at hij
    have h1 : j ≠ i := hij.ne
    have h2 : (j : ℕ) ≠ i + 1 := by rw [Fin.lt_def] at hij; omega
    simp [bidiag, h1, h2]

private lemma bidiag_mul (M : Fin m → Fin m → ℝ) (i j : Fin m) :
    (bidiag m * Matrix.of M) i j
      = M i j - if h : (i : ℕ) + 1 < m then M ⟨i + 1, h⟩ j else 0 := by
  have e : ∀ k, bidiag m i k * M k j
      = (if k = i then M k j else 0) - (if (k : ℕ) = i + 1 then M k j else 0) := by
    intro k
    unfold bidiag
    simp only [Matrix.of_apply]
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : (k : ℕ) = i + 1 <;> simp [h1, h2]
  simp only [Matrix.mul_apply, Matrix.of_apply, e, sum_sub_distrib]
  rw [sum_ite_eq' univ i (fun k => M k j), if_pos (mem_univ _)]
  congr 1
  split_ifs with h
  · rw [sum_eq_single (⟨i + 1, h⟩ : Fin m)]
    · simp
    · intro k _ hk
      exact if_neg fun hc => hk (Fin.ext hc)
    · simp
  · exact sum_eq_zero fun k _ => if_neg fun hc => h (by have := k.isLt; omega)

/-- Lower bidiagonal matrix `r_i - r_{i-1}`. -/
private def bidiag' (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k => if k = i then 1 else if (k : ℕ) + 1 = i then -1 else 0

private lemma det_bidiag' : (bidiag' m).det = 1 := by
  rw [det_of_lowerTriangular]
  · exact prod_eq_one fun i _ => by simp [bidiag']
  · intro i j hij
    change OrderDual.toDual j < OrderDual.toDual i at hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h1 : j ≠ i := hij.ne'
    have h2 : (j : ℕ) + 1 ≠ i := by rw [Fin.lt_def] at hij; omega
    simp [bidiag', h1, h2]

private lemma bidiag'_mul (M : Fin m → Fin m → ℝ) (i j : Fin m) :
    (bidiag' m * Matrix.of M) i j
      = M i j - if h : 0 < (i : ℕ) then M ⟨i - 1, by omega⟩ j else 0 := by
  have e : ∀ k, bidiag' m i k * M k j
      = (if k = i then M k j else 0) - (if (k : ℕ) + 1 = i then M k j else 0) := by
    intro k
    unfold bidiag'
    simp only [Matrix.of_apply]
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : (k : ℕ) + 1 = i <;> simp [h1, h2]
  simp only [Matrix.mul_apply, Matrix.of_apply, e, sum_sub_distrib]
  rw [sum_ite_eq' univ i (fun k => M k j), if_pos (mem_univ _)]
  congr 1
  split_ifs with h
  · rw [sum_eq_single (⟨i - 1, by omega⟩ : Fin m)]
    · rw [if_pos (by simp only; omega)]
    · intro k _ hk
      exact if_neg fun hc => hk (Fin.ext (by simp only; omega))
    · simp
  · exact sum_eq_zero fun k _ => if_neg fun hc => h (by omega)

/-- First eigen-relation. -/
lemma sum_sin_det (h : m ≤ N) (x : Cf N m) :
    ∑ y : Cf N m, (if Il x.1 y.1 then (sinM N m y.1).det else 0)
      = sig N m * (cosM N m x.1).det := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨hxI, hxm⟩ := mem_cset.1 hx
  simp only
  set nx : Fin m → ℤ := fun i => if h : (i : ℕ) + 1 < m then x ⟨i + 1, h⟩ else N + 1 with hnx
  have xnx : ∀ i, x i < nx i := by
    intro i
    simp only [hnx]
    split_ifs with h1
    · exact hxm (by rw [Fin.lt_def]; simp)
    · have := (hxI i).2; omega
  have nxle : ∀ i j : Fin m, i < j → nx i ≤ x j := by
    intro i j hij
    rw [Fin.lt_def] at hij
    have h1 : (i : ℕ) + 1 < m := by have := j.isLt; omega
    simp only [hnx, dif_pos h1]
    exact hxm.monotone (by rw [Fin.le_def]; simp; omega)
  have nxN : ∀ i, nx i ≤ N + 1 := by
    intro i
    simp only [hnx]
    split_ifs
    · have := (hxI ⟨i + 1, by assumption⟩).2; omega
    · exact le_rfl
  have mem : ∀ y : Fin m → ℤ, y ∈ Fintype.piFinset (fun i => Ico (x i) (nx i)) ↔
      y ∈ cset N m ∧ Il x y := by
    intro y
    rw [Fintype.mem_piFinset, mem_cset]
    simp only [mem_Ico]
    constructor
    · intro hy
      have il : Il x y := fun i => ⟨(hy i).1, fun j hij => lt_of_lt_of_le (hy i).2 (nxle i j hij)⟩
      refine ⟨⟨fun i => ?_, fun i j hij => lt_of_lt_of_le ((il i).2 j hij) (il j).1⟩, il⟩
      have := (hxI i).1
      have := (hy i).1
      have := (hy i).2
      have := nxN i
      omega
    · rintro ⟨⟨hyI, -⟩, il⟩ i
      refine ⟨(il i).1, ?_⟩
      simp only [hnx]
      split_ifs with h1
      · exact (il i).2 _ (by rw [Fin.lt_def]; simp)
      · have := (hyI i).2; omega
  have lhs : ∑ y : Cf N m, (if Il x y.1 then (sinM N m y.1).det else 0)
      = ∑ y ∈ Fintype.piFinset (fun i => Ico (x i) (nx i)), (sinM N m y).det := by
    rw [← sum_subtype (cset N m) (fun _ => Iff.rfl)
      (fun y => if Il x y then (sinM N m y).det else 0), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    rw [mem_filter, mem]
  rw [lhs]
  unfold sinM
  rw [← det_sum_rows _ (fun v (j : Fin m) => Real.sin (th N j * v))]
  have key : (Matrix.of fun (i j : Fin m) => ∑ v ∈ Ico (x i) (nx i), Real.sin (th N j * v))
      = bidiag m * Matrix.of (fun (i j : Fin m) => (2 * Real.sin (th N j / 2))⁻¹ * cosM N m x i j) := by
    ext i j
    rw [bidiag_mul]
    have hs : 2 * Real.sin (th N j / 2) ≠ 0 := (mul_pos two_pos (sin_half_pos j h)).ne'
    have e := sum_Ico_sin (th N j) (x i) (nx i) (xnx i).le
    rw [Matrix.of_apply, ← mul_left_inj' hs, e]
    have c1 : (2 * Real.sin (th N j / 2))⁻¹ * cosM N m x i j * (2 * Real.sin (th N j / 2))
        = Real.cos (th N j * (x i - 1 / 2)) := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]; rfl
    rw [sub_mul, c1]
    congr 1
    simp only [hnx]
    split_ifs with h1
    · rw [mul_comm ((2 * Real.sin (th N j / 2))⁻¹), mul_assoc, inv_mul_cancel₀ hs, mul_one]; rfl
    · have : th N j * (((N : ℤ) + 1 : ℤ) - 1 / 2) = (2 * ((j : ℕ) : ℝ) + 1) * π / 2 := by
        have h0 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        unfold th; push_cast; field_simp; ring
      rw [this, zero_mul, Real.cos_eq_zero_iff]
      exact ⟨(j : ℕ), by push_cast; ring⟩
  rw [key, det_mul, det_bidiag, one_mul]
  exact det_mul_row (fun j : Fin m => (2 * Real.sin (th N j / 2))⁻¹) (cosM N m x)

/-- Second eigen-relation. -/
lemma sum_cos_det (h : m ≤ N) (y : Cf N m) :
    ∑ x : Cf N m, (if Il x.1 y.1 then (cosM N m x.1).det else 0)
      = sig N m * (sinM N m y.1).det := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨hyI, hym⟩ := mem_cset.1 hy
  simp only
  set pv : Fin m → ℤ := fun i => if h : 0 < (i : ℕ) then y ⟨i - 1, by omega⟩ else 0 with hpv
  have pvy : ∀ i, pv i < y i := by
    intro i
    simp only [hpv]
    split_ifs with h1
    · exact hym (by rw [Fin.lt_def]; simp; omega)
    · have := (hyI i).1; omega
  have ypv : ∀ i j : Fin m, i < j → y i ≤ pv j := by
    intro i j hij
    rw [Fin.lt_def] at hij
    have h1 : 0 < (j : ℕ) := by omega
    simp only [hpv, dif_pos h1]
    exact hym.monotone (by rw [Fin.le_def]; simp; omega)
  have pv0 : ∀ i, 0 ≤ pv i := by
    intro i
    simp only [hpv]
    split_ifs
    · have := (hyI ⟨i - 1, by omega⟩).1; omega
    · exact le_rfl
  have mem : ∀ x : Fin m → ℤ, x ∈ Fintype.piFinset (fun i => Ioc (pv i) (y i)) ↔
      x ∈ cset N m ∧ Il x y := by
    intro x
    rw [Fintype.mem_piFinset, mem_cset]
    simp only [mem_Ioc]
    constructor
    · intro hx
      have il : Il x y := fun i => ⟨(hx i).2, fun j hij => lt_of_le_of_lt (ypv i j hij) (hx j).1⟩
      refine ⟨⟨fun i => ?_, fun i j hij => lt_of_le_of_lt (il i).1 ((il i).2 j hij)⟩, il⟩
      have := (hyI i).2
      have := (hx i).1
      have := (hx i).2
      have := pv0 i
      omega
    · rintro ⟨⟨hxI, -⟩, il⟩ i
      refine ⟨?_, (il i).1⟩
      simp only [hpv]
      split_ifs with h1
      · exact (il ⟨i - 1, by omega⟩).2 i (by rw [Fin.lt_def]; simp; omega)
      · have := (hxI i).1; omega
  have lhs : ∑ x : Cf N m, (if Il x.1 y then (cosM N m x.1).det else 0)
      = ∑ x ∈ Fintype.piFinset (fun i => Ioc (pv i) (y i)), (cosM N m x).det := by
    rw [← sum_subtype (cset N m) (fun _ => Iff.rfl)
      (fun x => if Il x y then (cosM N m x).det else 0), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    rw [mem_filter, mem]
  rw [lhs]
  unfold cosM
  rw [← det_sum_rows _ (fun v (j : Fin m) => Real.cos (th N j * (v - 1 / 2)))]
  have key : (Matrix.of fun (i j : Fin m) => ∑ v ∈ Ioc (pv i) (y i),
        Real.cos (th N j * (v - 1 / 2)))
      = bidiag' m * Matrix.of (fun (i j : Fin m) => (2 * Real.sin (th N j / 2))⁻¹ * sinM N m y i j) := by
    ext i j
    rw [bidiag'_mul]
    have hs : 2 * Real.sin (th N j / 2) ≠ 0 := (mul_pos two_pos (sin_half_pos j h)).ne'
    have e := sum_Ioc_cos (th N j) (pv i) (y i) (pvy i).le
    rw [Matrix.of_apply, ← mul_left_inj' hs, e]
    have c1 : ∀ z : ℝ, (2 * Real.sin (th N j / 2))⁻¹ * z * (2 * Real.sin (th N j / 2)) = z := by
      intro z
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rw [sub_mul, c1]
    congr 1
    simp only [hpv]
    split_ifs with h1
    · rw [c1]; rfl
    · simp
  rw [key, det_mul, det_bidiag', one_mul]
  exact det_mul_row (fun j : Fin m => (2 * Real.sin (th N j / 2))⁻¹) (sinM N m y)

/-! ## Signs -/

private noncomputable def chP (e : ℝ) (j : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.U ℝ j + Polynomial.C e * Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)

private lemma chP_degree (e : ℝ) (j : ℕ) :
    (chP e j).natDegree = j ∧ (chP e j).coeff j = 2 ^ j := by
  have h1 : (Polynomial.Chebyshev.U ℝ j).natDegree = j := by simp
  have h2 : (Polynomial.Chebyshev.U ℝ j).coeff j = 2 ^ j := by
    have := Polynomial.Chebyshev.leadingCoeff_U_natCast (R := ℝ) j
    rwa [Polynomial.leadingCoeff, h1] at this
  have h3 : (Polynomial.C e * Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).degree < j := by
    refine lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le le_rfl).trans (zero_add _).le)) ?_
    rcases j with _ | j
    · simp
    · have : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℕ) := by push_cast; ring
      rw [this, Polynomial.Chebyshev.degree_U_natCast]
      exact_mod_cast Nat.lt_succ_self j
  have h4 : (chP e j).coeff j = 2 ^ j := by
    unfold chP
    rw [Polynomial.coeff_add, h2, Polynomial.coeff_eq_zero_of_degree_lt h3, add_zero]
  refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [h4]; positivity)), h4⟩
  unfold chP
  refine Polynomial.natDegree_add_le_of_degree_le h1.le ?_
  exact Polynomial.natDegree_le_of_degree_le h3.le

private noncomputable def vsign (m : ℕ) : ℝ := ∏ i : Fin m, ∏ _j ∈ Ioi i, (-1 : ℝ)

/-- A determinant of polynomials in `cos (2 α_i)` has the sign `vsign`. -/
private lemma chP_det_pos (e : ℝ) (α : Fin m → ℝ) (h0 : ∀ i, 0 < α i) (h1 : ∀ i, α i < π / 2)
    (hm : StrictMono α) :
    0 < vsign m * (Matrix.of fun i j : Fin m => (chP e j).eval (Real.cos (2 * α i))).det := by
  set v : Fin m → ℝ := fun i => Real.cos (2 * α i) with hv
  set C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (chP e j).coeff i with hC
  have hCdet : 0 < C.det := by
    rw [det_of_upperTriangular]
    · refine prod_pos fun i _ => ?_
      simp only [hC, Matrix.of_apply, (chP_degree e i).2]
      positivity
    · intro i j hij
      simp only [hC, Matrix.of_apply]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [(chP_degree e _).1]
      exact_mod_cast hij
  have hV : 0 < vsign m * (vandermonde v).det := by
    rw [det_vandermonde, vsign, ← prod_mul_distrib]
    refine prod_pos fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_pos fun j hj => ?_
    have hij : α i < α j := hm (mem_Ioi.1 hj)
    have : v j < v i := by
      refine Real.strictAntiOn_cos ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by linarith)
      · linarith [h0 i]
      · linarith [h1 i]
      · linarith [h0 j]
      · linarith [h1 j]
    linarith
  have := eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v
    (fun j : Fin m => chP e j) (fun j => (chP_degree e j).1.le)
  rw [this, det_mul, ← mul_assoc]
  exact mul_pos hV hCdet

private lemma chP_sin (j : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) :
    Real.sin ((2 * j + 1) * α) = Real.sin α * (chP 1 j).eval (Real.cos (2 * α)) := by
  have hs : Real.sin (2 * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩).ne'
  have a := Polynomial.Chebyshev.U_real_cos (2 * α) (j : ℤ)
  have b := Polynomial.Chebyshev.U_real_cos (2 * α) ((j : ℤ) - 1)
  have key : (chP 1 j).eval (Real.cos (2 * α)) * Real.sin (2 * α)
      = Real.sin ((2 * j + 1) * α + α) + Real.sin ((2 * j + 1) * α - α) := by
    unfold chP
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, one_mul, add_mul, a, b]
    congr 2 <;> push_cast <;> ring
  rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul] at key
  refine mul_right_cancel₀ hc ?_
  linear_combination (-1 / 2 : ℝ) * key

private lemma chP_cos (j : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) :
    Real.cos ((2 * j + 1) * α) = Real.cos α * (chP (-1) j).eval (Real.cos (2 * α)) := by
  have hs : Real.sin α ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
  have a := Polynomial.Chebyshev.U_real_cos (2 * α) (j : ℤ)
  have b := Polynomial.Chebyshev.U_real_cos (2 * α) ((j : ℤ) - 1)
  have key : (chP (-1) j).eval (Real.cos (2 * α)) * Real.sin (2 * α)
      = Real.sin ((2 * j + 1) * α + α) - Real.sin ((2 * j + 1) * α - α) := by
    unfold chP
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, add_mul, mul_assoc, a, b,
      neg_one_mul, ← sub_eq_add_neg]
    congr 2 <;> push_cast <;> ring
  rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul] at key
  refine mul_right_cancel₀ hs ?_
  linear_combination (-1 / 2 : ℝ) * key

private lemma sin_det_pos (y : Cf N m) : 0 < vsign m * (sinM N m y.1).det := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨hyI, hym⟩ := mem_cset.1 hy
  simp only
  set α : Fin m → ℝ := fun i => π * y i / (2 * N + 1) with hα
  have h0 : ∀ i, 0 < α i := by
    intro i
    have : (1 : ℝ) ≤ y i := by exact_mod_cast (hyI i).1
    exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  have h1 : ∀ i, α i < π / 2 := by
    intro i
    have : (y i : ℝ) ≤ N := by exact_mod_cast (hyI i).2
    simp only [hα]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hm : StrictMono α := fun i j hij => by
    have : (y i : ℝ) < y j := by exact_mod_cast hym hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this Real.pi_pos) (by positivity)
  have e : sinM N m y = Matrix.of fun i j => Real.sin (α i) *
      (Matrix.of fun i j : Fin m => (chP 1 j).eval (Real.cos (2 * α i))) i j := by
    ext i j
    simp only [sinM, Matrix.of_apply]
    rw [← chP_sin _ (h0 i) (h1 i)]
    congr 1
    simp only [th, hα]; ring
  rw [e, det_mul_column, mul_left_comm]
  exact mul_pos (prod_pos fun i _ => Real.sin_pos_of_pos_of_lt_pi (h0 i)
    (by linarith [h1 i, Real.pi_pos])) (chP_det_pos 1 α h0 h1 hm)

private lemma cos_det_pos (x : Cf N m) : 0 < vsign m * (cosM N m x.1).det := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨hxI, hxm⟩ := mem_cset.1 hx
  simp only
  set α : Fin m → ℝ := fun i => π * (x i - 1 / 2) / (2 * N + 1) with hα
  have h0 : ∀ i, 0 < α i := by
    intro i
    have : (1 : ℝ) ≤ x i := by exact_mod_cast (hxI i).1
    exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  have h1 : ∀ i, α i < π / 2 := by
    intro i
    have : (x i : ℝ) ≤ N := by exact_mod_cast (hxI i).2
    simp only [hα]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hm : StrictMono α := fun i j hij => by
    have : (x i : ℝ) < x j := by exact_mod_cast hxm hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) (by positivity)
  have e : cosM N m x = Matrix.of fun i j => Real.cos (α i) *
      (Matrix.of fun i j : Fin m => (chP (-1) j).eval (Real.cos (2 * α i))) i j := by
    ext i j
    simp only [cosM, Matrix.of_apply]
    rw [← chP_cos _ (h0 i) (h1 i)]
    congr 1
    simp only [th, hα]; ring
  rw [e, det_mul_column, mul_left_comm]
  exact mul_pos (prod_pos fun i _ => Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h0 i, Real.pi_pos], h1 i⟩) (chP_det_pos (-1) α h0 h1 hm)

/-- **The one-colour laws.** Positive vectors exchanged by the interlacing matrix. -/
theorem exists_eigen (h : m ≤ N) : ∃ a b : Cf N m → ℝ, (∀ x, 0 < a x) ∧ (∀ y, 0 < b y) ∧
    (∀ x, ∑ y, (if Il x.1 y.1 then b y else 0) = sig N m * a x) ∧
    (∀ y, ∑ x, (if Il x.1 y.1 then a x else 0) = sig N m * b y) := by
  refine ⟨fun x => vsign m * (cosM N m x.1).det, fun y => vsign m * (sinM N m y.1).det,
    cos_det_pos, sin_det_pos, fun x => ?_, fun y => ?_⟩
  · rw [mul_left_comm, ← sum_sin_det h x, mul_sum]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  · rw [mul_left_comm, ← sum_cos_det h y, mul_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp

end RibbonTilings
