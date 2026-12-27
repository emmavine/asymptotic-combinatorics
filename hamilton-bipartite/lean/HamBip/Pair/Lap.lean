module

public import Mathlib

/-!
# Determinants of rooted Laplacians

`LA N r`: the Laplacian of the weights `N j j' ≥ 0`, with the row of the root `r` replaced by the unit vector. Its determinant is
nonnegative (`det_LA_nonneg`) and monotone in the weights (`det_LA_le`): it is linear in each row, with nonnegative coefficients.
`det_model`: the value for the weights `q` between two sets of `k` letters, without the pairs of equal letters.
-/

@[expose] public section

namespace HamBip.Pair

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The row of one arc from `j` to `j'`. -/
def arc (j j' : V) : V → ℝ := Pi.single j 1 - Pi.single j' 1

/-- The Laplacian with the root `r`. -/
def LA (N : V → V → ℝ) (r : V) : Matrix V V ℝ := Matrix.of fun j => if j = r then Pi.single j 1 else ∑ j', N j j' • arc j j'

theorem LA_root (N : V → V → ℝ) (r : V) : LA N r r = Pi.single r 1 := by
  show (if r = r then Pi.single r 1 else _) = _
  rw [if_pos rfl]

theorem LA_row (N : V → V → ℝ) {r j : V} (h : j ≠ r) : LA N r j = ∑ j', N j j' • arc j j' := by
  show (if j = r then Pi.single j 1 else _) = _
  rw [if_neg h]

theorem LA_apply (N : V → V → ℝ) {r j : V} (h : j ≠ r) (w : V) : LA N r j w = (if w = j then ∑ j', N j j' else 0) - N j w := by
  have e0 : LA N r j w = (∑ j', N j j' • arc j j') w := congrFun (LA_row N h) w
  rw [e0, Finset.sum_apply]
  have e : ∀ j', (N j j' • arc j j') w = (if w = j then N j j' else 0) - if w = j' then N j j' else 0 := by
    intro j'
    rw [Pi.smul_apply, arc, Pi.sub_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [sum_congr rfl fun j' _ => e j', sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
  congr 1
  split_ifs
  · rfl
  · exact sum_const_zero

/-- **The determinant is nonnegative**: `(1 - s) I + s L` is strictly diagonally dominant for `s < 1`. -/
theorem det_LA_nonneg {N : V → V → ℝ} (h : ∀ j j', 0 ≤ N j j') (r : V) : 0 ≤ (LA N r).det := by
  by_contra neg
  push Not at neg
  let f : ℝ → ℝ := fun s => ((1 - s) • (1 : Matrix V V ℝ) + s • LA N r).det
  have c : Continuous f := by
    refine Continuous.matrix_det ?_
    exact ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have f0 : f 0 = 1 := by simp [f]
  have f1 : f 1 = (LA N r).det := by simp [f]
  obtain ⟨s, ⟨s0, s1⟩, hs⟩ : (0 : ℝ) ∈ f '' Set.Icc 0 1 :=
    intermediate_value_Icc' zero_le_one c.continuousOn ⟨by rw [f1]; exact neg.le, by rw [f0]; exact zero_le_one⟩
  have s1' : s < 1 := lt_of_le_of_ne s1 fun e => by rw [e, f1] at hs; exact neg.ne hs
  refine det_ne_zero_of_sum_row_lt_diag (A := (1 - s) • (1 : Matrix V V ℝ) + s • LA N r) (fun j => ?_) hs
  by_cases hj : j = r
  · have off : ∀ w ∈ univ.erase j, ‖((1 - s) • (1 : Matrix V V ℝ) + s • LA N r) j w‖ = 0 := by
      intro w hw
      have ne : j ≠ w := (mem_erase.1 hw).1.symm
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne ne, hj, LA_root, Pi.single_apply,
        if_neg (fun e => ne (hj.trans e.symm))]
      simp
    rw [sum_congr rfl off, sum_const_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, hj, LA_root,
      Pi.single_eq_same]
    norm_num
  · have off : ∀ w ∈ univ.erase j, ‖((1 - s) • (1 : Matrix V V ℝ) + s • LA N r) j w‖ = s * N j w := by
      intro w hw
      have ne : w ≠ j := (mem_erase.1 hw).1
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne ne.symm, LA_apply N hj, if_neg ne]
      simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, norm_mul, norm_neg]
      rw [Real.norm_of_nonneg s0, Real.norm_of_nonneg (h _ _)]
    have e : ∑ w ∈ univ.erase j, N j w = (∑ w, N j w) - N j j := by rw [← add_sum_erase _ _ (mem_univ j)]; ring
    rw [sum_congr rfl off, ← mul_sum, e, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, LA_apply N hj, if_pos rfl]
    refine lt_of_lt_of_le ?_ (Real.le_norm_self _)
    simp only [smul_eq_mul, mul_one]
    linarith

/-- The determinant is linear in the weights of one row. -/
theorem det_LA_update (N : V → V → ℝ) {r j : V} (hj : j ≠ r) (w : V → ℝ) :
    (LA (Function.update N j w) r).det = ∑ j', w j' * (LA (Function.update N j (Pi.single j' 1)) r).det := by
  have e : ∀ w : V → ℝ, LA (Function.update N j w) r = (LA N r).updateRow j (∑ j', w j' • arc j j') := by
    intro w
    ext i x
    by_cases hi : i = j
    · subst hi
      rw [Matrix.updateRow_self]
      refine (congrFun (LA_row _ hj) x).trans ?_
      rw [Function.update_self]
    · rw [Matrix.updateRow_ne hi]
      by_cases hr : i = r
      · subst hr; exact (congrFun (LA_root _ _) x).trans (congrFun (LA_root _ _) x).symm
      · refine (congrFun (LA_row _ hr) x).trans (Eq.trans ?_ (congrFun (LA_row _ hr) x).symm)
        rw [Function.update_of_ne hi]
  have s : ∀ j', ∑ x, (Pi.single j' (1 : ℝ) : V → ℝ) x • arc j x = arc j j' := by
    intro j'
    rw [sum_eq_single j']
    · rw [Pi.single_eq_same, one_smul]
    · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_smul]
    · exact fun q => absurd (mem_univ _) q
  let φ : (V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' (fun row => ((LA N r).updateRow j row).det)
    ⟨fun a b => Matrix.det_updateRow_add _ _ _ _, fun c a => Matrix.det_updateRow_smul _ _ _ _⟩
  have φe : ∀ row, ((LA N r).updateRow j row).det = φ row := fun _ => rfl
  rw [e, φe, map_sum]
  refine sum_congr rfl fun j' _ => ?_
  rw [map_smul, smul_eq_mul, e, s, φe]

/-- **Monotonicity.** -/
theorem det_LA_le {N N' : V → V → ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ j j', 0 ≤ N j j') (h' : ∀ j j', 0 ≤ N' j j') (r : V)
    (le : ∀ j, j ≠ r → ∀ j', N j j' ≤ c * N' j j') : (LA N r).det ≤ c ^ (Fintype.card V - 1) * (LA N' r).det := by
  let H : Finset V → V → V → ℝ := fun s j => if j ∈ s then N j else N' j
  have H0 : ∀ s j j', 0 ≤ H s j j' := fun s j j' => by simp only [H]; split_ifs; exacts [h _ _, h' _ _]
  have main : ∀ s : Finset V, r ∉ s → (LA (H s) r).det ≤ c ^ s.card * (LA N' r).det := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [H]
    | insert j s hj ih =>
      intro hr
      have jr : j ≠ r := fun e => hr (e ▸ mem_insert_self _ _)
      have ih := ih fun q => hr (mem_insert_of_mem q)
      have e1 : H (insert j s) = Function.update (H s) j (N j) := by
        funext i
        by_cases hi : i = j
        · subst hi; rw [Function.update_self]; exact if_pos (mem_insert_self _ _)
        · rw [Function.update_of_ne hi]; simp only [H, mem_insert, hi, false_or]
      have e2 : H s = Function.update (H s) j (N' j) := by
        funext i
        by_cases hi : i = j
        · subst hi; rw [Function.update_self]; exact if_neg hj
        · rw [Function.update_of_ne hi]
      have nn : ∀ j', 0 ≤ (LA (Function.update (H s) j (Pi.single j' 1)) r).det := by
        intro j'
        refine det_LA_nonneg (fun a b => ?_) r
        by_cases ha : a = j
        · subst ha; rw [Function.update_self, Pi.single_apply]; split_ifs <;> norm_num
        · rw [Function.update_of_ne ha]; exact H0 _ _ _
      have step : (LA (H (insert j s)) r).det ≤ c * (LA (H s) r).det := by
        rw [e1, det_LA_update _ jr]
        nth_rw 2 [e2]
        rw [det_LA_update _ jr, mul_sum]
        refine sum_le_sum fun j' _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le j jr j') (nn j')
      rw [card_insert_of_notMem hj, pow_succ', mul_assoc]
      exact step.trans (mul_le_mul_of_nonneg_left ih c0)
  have e : LA N r = LA (H (univ.erase r)) r := by
    ext i x
    by_cases hr : i = r
    · subst hr; exact (congrFun (LA_root _ _) x).trans (congrFun (LA_root _ _) x).symm
    · refine (congrFun (LA_row _ hr) x).trans (Eq.trans ?_ (congrFun (LA_row _ hr) x).symm)
      have : H (univ.erase r) i = N i := if_pos (mem_erase.2 ⟨hr, mem_univ _⟩)
      rw [this]
  have m := main (univ.erase r) (notMem_erase _ _)
  rwa [← e, card_erase_of_mem (mem_univ _), card_univ] at m

/-! ## The model -/

variable {k : ℕ}

/-- The weight `q` between two different letters of the two sides. -/
def mod (q : ℝ) : Fin k ⊕ Fin k → Fin k ⊕ Fin k → ℝ
  | .inl i, .inr j => if i = j then 0 else q
  | .inr i, .inl j => if i = j then 0 else q
  | _, _ => 0

theorem mod_nonneg {q : ℝ} (q0 : 0 ≤ q) (x y : Fin k ⊕ Fin k) : 0 ≤ mod q x y := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [mod] <;> (try split_ifs) <;> first | exact le_rfl | exact q0

theorem sum_ne (i : Fin k) (q : ℝ) : ∑ j, (if i = j then 0 else q) = q * ((k : ℝ) - 1) := by
  have e : ∀ j, (if i = j then 0 else q) = q - if i = j then q else 0 := fun j => by split_ifs <;> ring
  rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The determinant of the model.** -/
theorem det_model (hk : 3 ≤ k) (q : ℝ) (j₀ : Fin k) :
    (LA (mod q) (.inr j₀)).det = (q * ((k : ℝ) - 1)) ^ (2 * k - 1) * (1 / k * (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (k - 1)) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have k0 : (k : ℝ) ≠ 0 := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = q * ((k : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / ((k : ℝ) - 1) ^ 2 := ⟨_, rfl⟩
  have s1 : 1 - s ≠ 0 := by
    have : s ≤ 1 / 4 := by
      rw [hs]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  -- the normalised matrix
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if i = j then 0 else -(1 / ((k : ℝ) - 1))
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if i = j₀ then 0 else B i j
  let d : Fin k ⊕ Fin k → ℝ := fun x => if x = .inr j₀ then 1 else p
  have fac : LA (mod q) (.inr j₀) = Matrix.diagonal d * Matrix.fromBlocks 1 B C 1 := by
    ext x y
    rw [Matrix.diagonal_mul]
    by_cases hx : x = .inr j₀
    · subst hx
      rw [LA_root]
      rcases y with j | j
      · simp [d, C, Matrix.fromBlocks_apply₂₁]
      · simp only [d, if_true, one_mul, Matrix.fromBlocks_apply₂₂, Pi.single_apply, Matrix.one_apply, Sum.inr.injEq]
        exact if_congr eq_comm rfl rfl
    · rw [LA_apply _ hx]
      simp only [d, if_neg hx]
      rcases x with i | i <;> rcases y with j | j
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fintype.sum_sum_type]
        simp only [mod, sum_const_zero, zero_add, sum_ne, sub_zero, Sum.inl.injEq, ← hp]
        by_cases e : i = j
        · rw [if_pos e, if_pos e.symm, mul_one]
        · rw [if_neg e, if_neg (Ne.symm e), mul_zero]
      · rw [Matrix.fromBlocks_apply₁₂]
        simp only [mod, reduceCtorEq, if_false, B, Matrix.of_apply]
        split_ifs
        · ring
        · rw [hp]; field_simp; ring
      · have ne : i ≠ j₀ := fun e => hx (by rw [e])
        rw [Matrix.fromBlocks_apply₂₁]
        simp only [mod, reduceCtorEq, if_false, C, B, Matrix.of_apply, if_neg ne]
        split_ifs
        · ring
        · rw [hp]; field_simp; ring
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fintype.sum_sum_type]
        simp only [mod, sum_const_zero, add_zero, sum_ne, sub_zero, Sum.inr.injEq, ← hp]
        by_cases e : i = j
        · rw [if_pos e, if_pos e.symm, mul_one]
        · rw [if_neg e, if_neg (Ne.symm e), mul_zero]
  have dd : ∏ x, d x = p ^ (2 * k - 1) := by
    rw [← mul_prod_erase univ d (mem_univ (.inr j₀))]
    have e : ∀ x ∈ univ.erase (Sum.inr j₀ : Fin k ⊕ Fin k), d x = p := fun x hx => if_neg (mem_erase.1 hx).1
    rw [prod_congr rfl e, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_sum, Fintype.card_fin]
    simp only [d, if_true, one_mul]
    congr 1; omega
  -- the Schur complement
  let D : Fin k → ℝ := fun i => if i = j₀ then 1 else 1 - s
  let u : Fin k → ℝ := fun i => if i = j₀ then 0 else (1 - s)⁻¹
  let v : Fin k → ℝ := fun _ => -(s * ((k : ℝ) - 2))
  have sch : 1 - C * B = Matrix.diagonal D * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [univ_unique, sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    by_cases hi : i = j₀
    · simp only [C, D, u, hi, if_true, Matrix.of_apply, zero_mul, sum_const_zero, sub_zero, add_zero, one_mul]
    · have e : ∑ x, C i x * B x j = s * ((k : ℝ) - 2) + if i = j then s else 0 := by
        have e1 : ∀ x, C i x * B x j = s - (if i = x then s else 0) - (if x = j then s else 0) + (if i = x then (if i = j then s else 0) else 0) := by
          intro x
          simp only [C, B, Matrix.of_apply, if_neg hi]
          by_cases a : i = x
          · subst a
            by_cases b : i = j
            · simp [b]
            · simp [b]
          · by_cases b : x = j
            · subst b; simp [a]
            · simp only [a, b, if_false, hs]; field_simp; ring
        rw [sum_congr rfl fun x _ => e1 x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', sum_ite_eq,
          if_pos (mem_univ _), if_pos (mem_univ _), if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [e]
      simp only [D, u, v, if_neg hi, Matrix.one_apply]
      split_ifs <;> field_simp <;> ring
  have dD : ∏ i, D i = (1 - s) ^ (k - 1) := by
    rw [← mul_prod_erase univ D (mem_univ j₀)]
    have e : ∀ x ∈ univ.erase j₀, D x = 1 - s := fun x hx => if_neg (mem_erase.1 hx).1
    rw [prod_congr rfl e, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp only [D, if_true, one_mul]
  have dot : 1 + v ⬝ᵥ u = 1 / k := by
    have e : v ⬝ᵥ u = -(s * ((k : ℝ) - 2)) * ((1 - s)⁻¹ * ((k : ℝ) - 1)) := by
      unfold dotProduct
      have e1 : ∀ i, v i * u i = -(s * ((k : ℝ) - 2)) * (if j₀ = i then 0 else (1 - s)⁻¹) := fun i => by
        simp only [v, u]; congr 1; exact if_congr eq_comm rfl rfl
      rw [sum_congr rfl fun i _ => e1 i, ← mul_sum, sum_ne]
    have e2 : 1 - s = k * ((k : ℝ) - 2) / ((k : ℝ) - 1) ^ 2 := by rw [hs]; field_simp; ring
    have k2 : (k : ℝ) - 2 ≠ 0 := by linarith
    rw [e, e2, hs]; field_simp; ring
  rw [fac, Matrix.det_mul, Matrix.det_diagonal, dd, Matrix.det_fromBlocks_one₁₁, sch, Matrix.det_mul, Matrix.det_diagonal, dD,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dot, hp, hs]
  ring

end

end HamBip.Pair
