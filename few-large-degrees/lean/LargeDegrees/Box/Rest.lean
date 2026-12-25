module

public import LargeDegrees.Box.Skeleton

@[expose] public section

/-!
# Lemma R: the entries of the cubic tensor which are not all equal are small
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  Filter
open scoped Real

noncomputable section

open scoped Classical

variable {N s d : ℕ}

/-! ### The operator `T - I - κ₀ Π` -/

lemma UH_left (H : SimpleGraph (Fin N)) : (UH H)ᵀ * UH H = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.1 (isHerm H).eigenvectorUnitary.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

lemma UH_right (H : SimpleGraph (Fin N)) : UH H * (UH H)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.1 (isHerm H).eigenvectorUnitary.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- An eigenvalue is `s` with a constant eigenvector, or is at most `ρ` with an eigenvector of sum zero. -/
lemma eig_cases {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {ρ : ℝ} (hsp : SpecBound H ρ)
    (hρs : ρ < s) (i : Fin N) :
    (muH H i = s ∧ ∀ a b, UH H a i = UH H b i) ∨ (muH H i ≠ s ∧ ∑ a, UH H a i = 0 ∧ |muH H i| ≤ ρ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set u : Fin N → ℝ := fun a => UH H a i with hu
  have hev : H.adjMatrix ℝ *ᵥ u = muH H i • u := by
    have h := (isHerm H).mulVec_eigenvectorBasis i
    have e : u = ⇑((isHerm H).eigenvectorBasis i) := by
      funext a; exact (isHerm H).eigenvectorUnitary_apply a i
    rw [e]; exact h
  have hnorm : ∑ a, u a ^ 2 = 1 := by
    have h := congrFun (congrFun (UH_left H) i) i
    rw [Matrix.mul_apply, one_apply_eq] at h
    rw [← h]; exact sum_congr rfl fun a _ => by rw [transpose_apply, sq]
  have hcol : ∀ v, ∑ w, H.adjMatrix ℝ w v = s := fun v => by
    rw [← adj_row hH v]
    exact sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply, H.adj_comm]
  have hsum : muH H i * ∑ a, u a = s * ∑ a, u a := by
    have h : ∑ a, (H.adjMatrix ℝ *ᵥ u) a = s * ∑ a, u a := by
      simp only [mulVec, dotProduct]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_mul, hcol]
    rw [hev] at h
    rw [mul_sum]; simpa using h
  have hquad : ∀ x : Fin N → ℝ, H.adjMatrix ℝ *ᵥ x = muH H i • x → ∑ a, x a = 0 → |muH H i| ≠ 0 →
      (∑ a, x a ^ 2) ≠ 0 → |muH H i| ≤ ρ := by
    intro x hx h0 _ hne
    have h1 : quad H x = muH H i * ∑ a, x a ^ 2 := by
      have e : quad H x = ∑ a, x a * (H.adjMatrix ℝ *ᵥ x) a := by
        simp only [quad, mulVec, dotProduct, mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [e, hx, mul_sum]
      exact sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    have h2 := hsp x h0
    have h3 : 0 < ∑ a, x a ^ 2 := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hne)
    rw [h1, abs_mul, abs_of_pos h3] at h2
    exact le_of_mul_le_mul_right h2 h3
  have hρ0 : 0 ≤ ρ ∨ ∀ x : Fin N → ℝ, ∑ a, x a = 0 → ∑ a, x a ^ 2 = 0 := by
    by_cases h : 0 ≤ ρ
    · exact Or.inl h
    refine Or.inr fun x hx => ?_
    have h1 := hsp x hx
    have h2 : 0 ≤ ∑ a, x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h3 := (abs_nonneg _).trans h1
    by_contra h4
    have h5 := mul_neg_of_neg_of_pos (not_le.1 h) (lt_of_le_of_ne h2 (Ne.symm h4))
    linarith
  by_cases hμ : muH H i = s
  · refine Or.inl ⟨hμ, ?_⟩
    set m := (∑ a, u a) / N with hm
    set x : Fin N → ℝ := fun a => u a - m with hx
    have x0 : ∑ a, x a = 0 := by
      rw [hx, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]; field_simp; ring
    have xev : H.adjMatrix ℝ *ᵥ x = muH H i • x := by
      have e : x = u - fun _ => m := rfl
      have c : (H.adjMatrix ℝ *ᵥ fun _ => m) = fun _ => (s : ℝ) * m := by
        funext a
        simp only [mulVec, dotProduct]
        rw [← sum_mul, adj_row hH]
      rw [e, mulVec_sub, hev, c, hμ]
      funext a; simp [mul_sub]
    have z : ∑ a, x a ^ 2 = 0 := by
      by_contra hne
      have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      rcases eq_or_lt_of_le s0 with h | h
      · rcases hρ0 with hr | hr
        · linarith
        · exact hne (hr x x0)
      · have := hquad x xev x0 (by rw [hμ, abs_of_pos h]; exact h.ne') hne
        rw [hμ, abs_of_pos h] at this
        linarith
    have hx0 : ∀ a, u a = m := by
      intro a
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 z a (mem_univ _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    intro a b
    exact (hx0 a).trans (hx0 b).symm
  · have h0 : ∑ a, u a = 0 := by
      have : (muH H i - s) * ∑ a, u a = 0 := by linear_combination hsum
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hμ)
    refine Or.inr ⟨hμ, h0, ?_⟩
    by_cases hz : |muH H i| = 0
    · rcases hρ0 with hr | hr
      · rw [hz]; exact hr
      · have := hr u h0; rw [hnorm] at this; exact absurd this one_ne_zero
    exact hquad u hev h0 hz (by rw [hnorm]; exact one_ne_zero)

lemma inv_sqrt_sub_one {x : ℝ} (hx : |x| ≤ 1 / 2) : |(Real.sqrt (1 + x))⁻¹ - 1| ≤ |x| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  set r := Real.sqrt (1 + x) with hr
  have r2 : r ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have r0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have rh : 7 / 10 ≤ r := by
    rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
  have key : 1 ≤ r * (1 + r) := by
    have := mul_le_mul rh (show 17 / 10 ≤ 1 + r by linarith) (by norm_num) r0.le
    linarith
  have e : (r⁻¹ - 1) * (r * (1 + r)) = -x := by
    have e1 : (r⁻¹ - 1) * (r * (1 + r)) = 1 - r ^ 2 := by field_simp; ring
    rw [e1, r2]; ring
  have h3 : |r⁻¹ - 1| * (r * (1 + r)) = |x| := by
    have h4 : |(r⁻¹ - 1) * (r * (1 + r))| = |r⁻¹ - 1| * (r * (1 + r)) := by
      rw [abs_mul, abs_of_pos (show 0 < r * (1 + r) by positivity)]
    rw [← h4, e, abs_neg]
  calc |r⁻¹ - 1| ≤ |r⁻¹ - 1| * (r * (1 + r)) := le_mul_of_one_le_right (abs_nonneg _) key
    _ = |x| := h3

/-- `κ₀ = 2^(-1/2) - 1`. -/
def kap0 : ℝ := (Real.sqrt 2)⁻¹ - 1

lemma kap0_sq : kap0 ^ 2 ≤ 1 / 4 := by
  have h := inv_sqrt_sub_one (x := 1) 
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h4 : (2 : ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ := inv_anti₀ (by positivity) h2
  have h5 : -(1 / 2) ≤ kap0 := by
    have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    unfold kap0; linarith
  have h6 : kap0 ≤ 0 := by unfold kap0; linarith
  have := mul_nonneg (show 0 ≤ kap0 + 1 / 2 by linarith) (show 0 ≤ 1 / 2 - kap0 by linarith)
  linarith

/-- `K v = T v - v - κ₀ (mean v) 1`. -/
def Kv (H : SimpleGraph (Fin N)) (s : ℕ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun a => (Tm H s *ᵥ v) a - v a - kap0 * ((∑ b, v b) / N)

lemma Kv_bound {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {ρ : ℝ} (hsp : SpecBound H ρ)
    (hs : 0 < s) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ s / 2) (v : Fin N → ℝ) :
    ∑ a, Kv H s v a ^ 2 ≤ (ρ / s) ^ 2 * ∑ a, v a ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hρs : ρ < s := by linarith
  set U := UH H with hU
  set f : Fin N → ℝ := fun i => (Real.sqrt (1 + muH H i / s))⁻¹ with hf
  set χ : Fin N → ℝ := fun i => if muH H i = s then 1 else 0 with hχ
  set c : Fin N → ℝ := Uᵀ *ᵥ v with hc
  have hv : U *ᵥ c = v := by rw [hc, mulVec_mulVec, UH_right, one_mulVec]
  have hproj : (Uᵀ *ᵥ fun _ => (∑ b, v b) / N) = fun i => χ i * c i := by
    funext i
    have l : (Uᵀ *ᵥ fun _ => (∑ b, v b) / N) i = (∑ a, U a i) * ((∑ b, v b) / N) := by
      simp only [mulVec, dotProduct, transpose_apply, sum_mul]
    rw [l, hχ]
    rcases eig_cases hH hN hsp hρs i with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · dsimp only
      rw [if_pos h1, one_mul]
      set α := U ⟨0, hN⟩ i with hα
      have hα' : ∀ a, U a i = α := fun a => h2 a ⟨0, hN⟩
      have : c i = α * ∑ b, v b := by
        rw [hc]
        simp only [mulVec, dotProduct, transpose_apply, hα', ← mul_sum]
      rw [this]
      simp only [hα', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · dsimp only
      rw [if_neg h1, zero_mul, hU, h2, zero_mul]
  have hKv : Kv H s v = U *ᵥ fun i => (f i - 1 - kap0 * χ i) * c i := by
    have hP : (fun _ : Fin N => (∑ b, v b) / N) = U *ᵥ fun i => χ i * c i := by
      rw [← hproj, mulVec_mulVec, UH_right, one_mulVec]
    have hT : Tm H s *ᵥ v = U *ᵥ fun i => f i * c i := by
      rw [Tm, cj, ← mulVec_mulVec, ← mulVec_mulVec, ← hU, ← hc]
      congr 1
      funext i; rw [mulVec_diagonal]
    have e : (fun i => (f i - 1 - kap0 * χ i) * c i)
        = (fun i => f i * c i) - c - kap0 • fun i => χ i * c i := by
      funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, mulVec_sub, mulVec_sub, mulVec_smul, ← hT, hv, ← hP]
    rfl
  have iso : ∀ w : Fin N → ℝ, ∑ a, (U *ᵥ w) a ^ 2 = ∑ i, w i ^ 2 := by
    intro w
    have h : (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, UH_left, one_mulVec]
    simpa only [dotProduct, ← sq] using h
  have hcv : ∑ i, c i ^ 2 = ∑ a, v a ^ 2 := by rw [← hv, iso]
  have hb : ∀ i, |f i - 1 - kap0 * χ i| ≤ ρ / s := by
    intro i
    rcases eig_cases hH hN hsp hρs i with ⟨h1, _⟩ | ⟨h1, _, h3⟩
    · have : f i - 1 - kap0 * χ i = 0 := by
        rw [hf, hχ]; dsimp only
        rw [if_pos h1, h1, div_self hs'.ne', kap0]; norm_num
      rw [this, abs_zero]; exact div_nonneg hρ0 hs'.le
    · have h4 : |muH H i / s| ≤ ρ / s := by
        rw [abs_div, abs_of_pos hs']; exact div_le_div_of_nonneg_right h3 hs'.le
      have h5 : ρ / s ≤ 1 / 2 := by rw [div_le_iff₀ hs']; linarith
      rw [hf, hχ]; dsimp only
      rw [if_neg h1, mul_zero, sub_zero]
      exact (inv_sqrt_sub_one (h4.trans h5)).trans h4
  rw [hKv, iso, ← hcv, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
  rwa [sq_abs] at this

/-! ### Three-fold sums -/

section tensor

variable {ι : Type*} (E : Finset ι)

/-- `∑_e x_e ⊗ y_e ⊗ w_e`. -/
def T3 (x y w : ι → Fin N → ℝ) (a b c : Fin N) : ℝ := ∑ e ∈ E, x e a * y e b * w e c

/-- The sum of the squares of the entries. -/
def S3 (t : Fin N → Fin N → Fin N → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, t a b c ^ 2

/-- `‖X‖_op² ≤ C`. -/
def OpB (x : ι → Fin N → ℝ) (C : ℝ) : Prop := ∀ v : ι → ℝ, ∑ a, (∑ e ∈ E, v e * x e a) ^ 2 ≤ C * ∑ e ∈ E, v e ^ 2

/-- `|x_e|²`. -/
def nq (x : ι → Fin N → ℝ) (e : ι) : ℝ := ∑ a, x e a ^ 2

lemma sum_nq (y w : ι → Fin N → ℝ) (C : ℝ) :
    ∑ b, ∑ c, C * ∑ e ∈ E, (y e b * w e c) ^ 2 = C * ∑ e ∈ E, nq y e * nq w e := by
  simp only [← mul_sum]
  congr 1
  rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [nq, nq, sum_mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

variable {E} {x y w : ι → Fin N → ℝ} {C : ℝ}

lemma S3_op1 (h : OpB E x C) : S3 (T3 E x y w) ≤ C * ∑ e ∈ E, nq y e * nq w e := by
  rw [← sum_nq, S3, sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (h fun e => y e b * w e c)
  rw [T3]; congr 1; exact sum_congr rfl fun e _ => by ring

lemma S3_op2 (h : OpB E y C) : S3 (T3 E x y w) ≤ C * ∑ e ∈ E, nq x e * nq w e := by
  rw [← sum_nq, S3]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (h fun e => x e a * w e c)
  rw [T3]; congr 1; exact sum_congr rfl fun e _ => by ring

lemma S3_op3 (h : OpB E w C) : S3 (T3 E x y w) ≤ C * ∑ e ∈ E, nq x e * nq y e := by
  rw [← sum_nq, S3]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (h fun e => x e a * y e b)
  rw [T3]

end tensor

/-! ### The bound for a fixed host -/

/-- The indicator of the edge. -/
def bb (H : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) (a : Fin N) : ℝ := inc H a e

lemma bb_eq {H : SimpleGraph (Fin N)} {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) (a : Fin N) :
    bb H e a = if a ∈ e then 1 else 0 := by
  have h : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.1 he
  rw [bb, inc, of_apply, SimpleGraph.incMatrix_apply']
  refine if_congr ?_ rfl rfl
  exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

lemma bb_mul {H : SimpleGraph (Fin N)} {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) (a : Fin N) :
    bb H e a ^ 2 = bb H e a := by
  rw [bb_eq he]; split_ifs <;> norm_num

lemma bb_nonneg {H : SimpleGraph (Fin N)} {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) (a : Fin N) :
    0 ≤ bb H e a := by
  rw [bb_eq he]; split_ifs <;> norm_num

lemma sum_bb_vertex {H : SimpleGraph (Fin N)} {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) : ∑ a, bb H e a = 2 := by
  have h : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.1 he
  simp only [bb_eq he]
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := H.ne_of_adj h
    rw [sum_boole]
    have : (univ.filter fun a => a ∈ s(u, v)) = {u, v} := by
      ext a; simp
    rw [this, card_pair huv]; norm_num

lemma sum_bb_pair {H : SimpleGraph (Fin N)} (a b : Fin N) :
    ∑ e ∈ H.edgeFinset, bb H e a * bb H e b
      = if a = b then (H.degree a : ℝ) else H.adjMatrix ℝ a b := by
  have h1 : ∀ e ∈ H.edgeFinset, bb H e a * bb H e b = if a ∈ e ∧ b ∈ e then 1 else 0 := by
    intro e he
    rw [bb_eq he, bb_eq he]
    by_cases ha : a ∈ e <;> by_cases hb : b ∈ e <;> simp [ha, hb]
  rw [sum_congr rfl h1, sum_boole]
  split_ifs with hab
  · subst hab
    have : (H.edgeFinset.filter fun e => a ∈ e ∧ a ∈ e) = H.incidenceFinset a := by
      rw [H.incidenceFinset_eq_filter]; exact filter_congr fun e _ => by simp
    rw [this, H.card_incidenceFinset_eq_degree]
  · have : (H.edgeFinset.filter fun e => a ∈ e ∧ b ∈ e) = if H.Adj a b then {s(a, b)} else ∅ := by
      ext e
      rw [mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_and_mem_iff hab]
      split_ifs with h
      · rw [mem_singleton]
        exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
      · simp only [notMem_empty, iff_false]
        rintro ⟨h', rfl⟩; exact h h'
    rw [this, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp

lemma sum_bb_edge {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (a : Fin N) : ∑ e ∈ H.edgeFinset, bb H e a = s := by
  have h : ∑ e ∈ H.edgeFinset, bb H e a = ∑ e ∈ H.edgeFinset, bb H e a * bb H e a :=
    sum_congr rfl fun e he => by rw [← sq, bb_mul he]
  rw [h, sum_bb_pair, if_pos rfl, isRegular_iff_degree.1 hH]

/-- The sum over the not all equal entries. -/
def nte (t : Fin N → Fin N → Fin N → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, if a = b ∧ b = c then 0 else t a b c ^ 2

lemma main_term {H : SimpleGraph (Fin N)} (hH : IsRegular H s) :
    nte (T3 H.edgeFinset (bb H) (bb H) (bb H)) ≤ 4 * N * s := by
  have hle : ∀ a b c : Fin N, ¬(a = b ∧ b = c) → T3 H.edgeFinset (bb H) (bb H) (bb H) a b c ≤ 1 := by
    intro a b c h
    have key : ∀ (p q : Fin N), p ≠ q → ∑ e ∈ H.edgeFinset, bb H e p * bb H e q ≤ 1 := by
      intro p q hpq
      rw [sum_bb_pair, if_neg hpq, SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    have le1 : ∀ e ∈ H.edgeFinset, ∀ p, bb H e p ≤ 1 := fun e he p => by
      rw [bb_eq he]; split_ifs <;> norm_num
    by_cases hab : a = b
    · have hbc : b ≠ c := fun e => h ⟨hab, e⟩
      refine le_trans (sum_le_sum fun e he => ?_) (key b c hbc)
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (bb_nonneg he _) (bb_nonneg he _)) (le1 e he _)
    · refine le_trans (sum_le_sum fun e he => ?_) (key a b hab)
      exact mul_le_of_le_one_right (mul_nonneg (bb_nonneg he _) (bb_nonneg he _)) (le1 e he _)
  have h0 : ∀ a b c, 0 ≤ T3 H.edgeFinset (bb H) (bb H) (bb H) a b c := fun a b c =>
    sum_nonneg fun e he => mul_nonneg (mul_nonneg (bb_nonneg he _) (bb_nonneg he _)) (bb_nonneg he _)
  have h1 : nte (T3 H.edgeFinset (bb H) (bb H) (bb H))
      ≤ ∑ a, ∑ b, ∑ c, T3 H.edgeFinset (bb H) (bb H) (bb H) a b c := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
    split_ifs with h
    · exact h0 a b c
    · rw [sq]; exact mul_le_of_le_one_left (h0 a b c) (hle a b c h)
  refine h1.trans (le_of_eq ?_)
  have h2 : ∑ a, ∑ b, ∑ c, T3 H.edgeFinset (bb H) (bb H) (bb H) a b c
      = ∑ e ∈ H.edgeFinset, (∑ a, bb H e a) * (∑ b, bb H e b) * (∑ c, bb H e c) := by
    simp only [T3]
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm, sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun b _ => by rw [mul_sum]
  have h3 : (2 : ℝ) * H.edgeFinset.card = N * s := by exact_mod_cast two_card_edges hH
  rw [h2, sum_congr rfl fun e he => by rw [sum_bb_vertex he], sum_const, nsmul_eq_mul]
  linear_combination 4 * h3

lemma nte_le_S3 (t : Fin N → Fin N → Fin N → ℝ) : nte t ≤ S3 t := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma nte_nonneg (t : Fin N → Fin N → Fin N → ℝ) : 0 ≤ nte t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The eleven pieces. -/
lemma nte_split (t : Fin N → Fin N → Fin N → ℝ) (p : Fin 11 → Fin N → Fin N → Fin N → ℝ) (κ : ℝ)
    (h : ∀ a b c, t a b c = κ * ∑ j, p j a b c) : nte t ≤ κ ^ 2 * (11 * ∑ j, nte (p j)) := by
  have e : ∑ j, nte (p j) = ∑ a, ∑ b, ∑ c, ∑ j, (if a = b ∧ b = c then 0 else p j a b c ^ 2) := by
    simp only [nte]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_comm
  rw [e, nte]
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  split_ifs
  · simp
  · rw [h, mul_pow, ← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => p j a b c)
    simpa using this

theorem rest_fixed {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 16 ≤ N) (hsN : s ≤ N) (hs : 0 < s)
    (hd : 0 < d) (hds : d < s) {L : ℝ} (hL : 1 ≤ L) (hsp : SpecBound H (Real.sqrt N * L))
    (hρ : Real.sqrt N * L ≤ s / 2) :
    nte (Fc H s d) ≤ 11 * 800 * N ^ 2 * L ^ 2 * c3 s d ^ 2 / (LL s d * s) ^ 3 := by
  have hNpos : 0 < N := by omega
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  set ρ := Real.sqrt N * L with hρdef
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hρ2 : ρ ^ 2 = N * L ^ 2 := by rw [hρdef, mul_pow, Real.sq_sqrt hN0.le]
  have hLL : 0 < LL s d := by
    have h1 : (0 : ℝ) < d / s := div_pos (by exact_mod_cast hd) hs'
    have h2 : (d : ℝ) / s < 1 := by rw [div_lt_one hs']; exact_mod_cast hds
    exact mul_pos h1 (by linarith)
  set u := LL s d * s with hu
  have hu0 : 0 < u := mul_pos hLL hs'
  set r := (Real.sqrt u)⁻¹ with hr
  have r0 : 0 ≤ r := inv_nonneg.2 (Real.sqrt_nonneg _)
  have r2 : r ^ 2 = u⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hu0.le]
  set E := H.edgeFinset with hE
  have hcard : (2 : ℝ) * E.card = N * s := by exact_mod_cast two_card_edges hH
  set z0 : ℝ := r * (kap0 * (2 / N)) with hz0
  set m : Sym2 (Fin N) → Fin N → ℝ := fun e a => r * bb H e a with hm
  set z : Sym2 (Fin N) → Fin N → ℝ := fun _ _ => z0 with hz
  set k : Sym2 (Fin N) → Fin N → ℝ := fun e a => r * Kv H s (bb H e) a with hk
  set y : Sym2 (Fin N) → Fin N → ℝ := fun e a => m e a + z e a with hy
  set l : Sym2 (Fin N) → Fin N → ℝ := fun e a => ell H s d e a with hl
  have hsplit : ∀ e ∈ E, ∀ a, l e a = y e a + k e a := by
    intro e he a
    have h2 := sum_bb_vertex he
    have h3 : ell H s d e a = r * (Tm H s *ᵥ bb H e) a := rfl
    simp only [hl, hy, hm, hz, hk, hz0, Kv]
    rw [h3, h2]; ring
  -- norms
  have r20 : 0 ≤ r ^ 2 := sq_nonneg _
  have nm : ∀ e ∈ E, nq m e = 2 * r ^ 2 := by
    intro e he
    simp only [nq, hm, mul_pow, ← mul_sum]
    rw [sum_congr rfl fun a _ => bb_mul he a, sum_bb_vertex he, mul_comm]
  have hz2 : z0 ^ 2 ≤ r ^ 2 / N ^ 2 := by
    have e : z0 ^ 2 = r ^ 2 / N ^ 2 * (4 * kap0 ^ 2) := by rw [hz0]; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by linarith [kap0_sq])
  have nz : ∀ e, nq z e ≤ r ^ 2 := by
    intro e
    simp only [nq, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hz2 hN0.le).trans ?_
    have e1 : (N : ℝ) * (r ^ 2 / N ^ 2) = r ^ 2 / N := by field_simp
    rw [e1]
    exact div_le_self r20 (by linarith)
  have hρs : (ρ / s) ^ 2 ≤ 1 / 4 := by
    have h1 : ρ / s ≤ 1 / 2 := by rw [div_le_iff₀ hs']; linarith
    have := pow_le_pow_left₀ (div_nonneg hρ0 hs'.le) h1 2
    linarith
  have nk : ∀ e ∈ E, nq k e ≤ r ^ 2 := by
    intro e he
    simp only [nq, hk, mul_pow, ← mul_sum]
    have h1 := Kv_bound hH hNpos hsp hs hρ0 hρ (bb H e)
    rw [sum_congr rfl fun a _ => bb_mul he a, sum_bb_vertex he] at h1
    exact mul_le_of_le_one_right r20 (h1.trans (by linarith))
  have nadd : ∀ (p q : Sym2 (Fin N) → Fin N → ℝ) (e), nq (fun e a => p e a + q e a) e ≤ 2 * (nq p e + nq q e) := by
    intro p q e
    simp only [nq]
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun a _ => by nlinarith [sq_nonneg (p e a - q e a)]
  have ny : ∀ e ∈ E, nq y e ≤ 16 * r ^ 2 := by
    intro e he
    refine (nadd m z e).trans ?_
    have := nz e
    rw [nm e he]; linarith
  have nl : ∀ e ∈ E, nq l e ≤ 16 * r ^ 2 := by
    intro e he
    have h1 : nq l e = nq (fun e a => y e a + k e a) e := by
      simp only [nq]; exact sum_congr rfl fun a _ => by rw [hsplit e he]
    have h2 : nq y e ≤ 6 * r ^ 2 := by
      refine (nadd m z e).trans ?_
      have := nz e
      rw [nm e he]; linarith
    rw [h1]
    refine (nadd y k e).trans ?_
    have := nk e he
    linarith
  have nq0 : ∀ (p : Sym2 (Fin N) → Fin N → ℝ) e, 0 ≤ nq p e := fun p e => sum_nonneg fun _ _ => sq_nonneg _
  -- the operator norm of the rows `k`
  set C := r ^ 2 * (2 * ρ ^ 2 / s) with hC
  have hC0 : 0 ≤ C := by positivity
  have opk : OpB E k C := by
    intro v
    set w : Fin N → ℝ := fun a => ∑ e ∈ E, v e * bb H e a with hw
    have lin : ∀ a, ∑ e ∈ E, v e * k e a = r * Kv H s w a := by
      intro a
      have hT : (Tm H s *ᵥ w) a = ∑ e ∈ E, v e * (Tm H s *ᵥ bb H e) a := by
        simp only [mulVec, dotProduct, hw, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun e _ => sum_congr rfl fun b _ => by ring
      have hS : ∑ b, w b = ∑ e ∈ E, v e * ∑ b, bb H e b := by
        simp only [hw, mul_sum]; exact sum_comm
      simp only [hk, Kv]
      rw [hT, hS]
      simp only [hw]
      rw [sum_div, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun e _ => by ring
    have h1 := Kv_bound hH hNpos hsp hs hρ0 hρ w
    have h2 : ∑ a, w a ^ 2 ≤ 2 * s * ∑ e ∈ E, v e ^ 2 := by
      have h3 : ∀ a, w a ^ 2 ≤ s * ∑ e ∈ E, bb H e a * v e ^ 2 := by
        intro a
        have cs := sum_mul_sq_le_sq_mul_sq E (fun e => bb H e a) (fun e => bb H e a * v e)
        have e1 : ∑ e ∈ E, bb H e a * (bb H e a * v e) = w a :=
          sum_congr rfl fun e he => by rw [← mul_assoc, ← sq, bb_mul he, mul_comm]
        have e2 : ∑ e ∈ E, bb H e a ^ 2 = s := by
          rw [sum_congr rfl fun e he => bb_mul he a, sum_bb_edge hH]
        have e3 : ∑ e ∈ E, (bb H e a * v e) ^ 2 = ∑ e ∈ E, bb H e a * v e ^ 2 :=
          sum_congr rfl fun e he => by rw [mul_pow, bb_mul he]
        rwa [e1, e2, e3] at cs
      refine (sum_le_sum fun a _ => h3 a).trans (le_of_eq ?_)
      rw [← mul_sum, sum_comm, mul_comm (2 : ℝ), mul_assoc]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_mul, sum_bb_vertex he]
    simp only [lin, mul_pow]
    rw [← mul_sum, hC, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) r20
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp
  -- the three terms with `k`
  have kbound : ∀ (p q : Sym2 (Fin N) → Fin N → ℝ), (∀ e ∈ E, nq p e ≤ 16 * r ^ 2) →
      (∀ e ∈ E, nq q e ≤ 16 * r ^ 2) → C * ∑ e ∈ E, nq p e * nq q e ≤ 256 * N * ρ ^ 2 * r ^ 6 := by
    intro p q hp hq
    have h1 : ∑ e ∈ E, nq p e * nq q e ≤ E.card * (16 * r ^ 2 * (16 * r ^ 2)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun e he => mul_le_mul (hp e he) (hq e he) (nq0 _ _) (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 hC0).trans (le_of_eq ?_)
    have e : (E.card : ℝ) = N * s / 2 := by linarith
    rw [e, hC]; field_simp; ring
  have K1 : nte (T3 E k l l) ≤ 256 * N * ρ ^ 2 * r ^ 6 :=
    (nte_le_S3 _).trans ((S3_op1 opk).trans (kbound l l nl nl))
  have K2 : nte (T3 E y k l) ≤ 256 * N * ρ ^ 2 * r ^ 6 :=
    (nte_le_S3 _).trans ((S3_op2 opk).trans (kbound y l ny nl))
  have K3 : nte (T3 E y y k) ≤ 256 * N * ρ ^ 2 * r ^ 6 :=
    (nte_le_S3 _).trans ((S3_op3 opk).trans (kbound y y ny ny))
  -- the main term
  have M0 : nte (T3 E m m m) ≤ 4 * N * s * r ^ 6 := by
    have h : nte (T3 E m m m) = r ^ 6 * nte (T3 E (bb H) (bb H) (bb H)) := by
      have e : ∀ a b c, T3 E m m m a b c = r ^ 3 * T3 E (bb H) (bb H) (bb H) a b c := by
        intro a b c
        rw [T3, T3, mul_sum]
        exact sum_congr rfl fun e _ => by simp only [hm]; ring
      simp only [nte, mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      split_ifs
      · rw [mul_zero]
      · rw [e]; ring
    rw [h, mul_comm _ (r ^ 6)]
    exact mul_le_mul_of_nonneg_left (main_term hH) (by positivity)
  -- the terms with `z` and two `m`
  have Qsq : ∑ b : Fin N, ∑ c, (∑ e ∈ E, bb H e b * bb H e c) ^ 2 ≤ 2 * N * s ^ 2 := by
    have h1 : ∀ b c : Fin N, (∑ e ∈ E, bb H e b * bb H e c) ^ 2
        = (if b = c then (s : ℝ) ^ 2 else 0) + H.adjMatrix ℝ b c := by
      intro b c
      rw [hE, sum_bb_pair]
      split_ifs with h
      · subst h
        rw [isRegular_iff_degree.1 hH, SimpleGraph.adjMatrix_apply, if_neg (H.irrefl), add_zero]
      · rw [SimpleGraph.adjMatrix_apply, zero_add]; split_ifs <;> norm_num
    simp only [h1, sum_add_distrib, adj_row hH]
    simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (s : ℝ) ≤ s ^ 2 := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hN0.le
    linarith
  have zmm : ∀ t : Fin N → Fin N → Fin N → ℝ,
      S3 t = N * ((z0 * r ^ 2) ^ 2 * ∑ b : Fin N, ∑ c, (∑ e ∈ E, bb H e b * bb H e c) ^ 2) →
      nte t ≤ 2 * s ^ 2 * r ^ 6 := by
    intro t ht
    refine (nte_le_S3 _).trans (ht.le.trans ?_)
    have h1 : (z0 * r ^ 2) ^ 2 ≤ r ^ 2 / N ^ 2 * r ^ 4 := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right hz2 (by positivity)
    have h2 := mul_le_mul h1 Qsq (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left h2 hN0.le).trans (le_of_eq ?_)
    field_simp
  have ent : ∀ b c : Fin N, ∀ a : Fin N, (∑ e ∈ E, z0 * (r * bb H e b) * (r * bb H e c))
      = z0 * r ^ 2 * ∑ e ∈ E, bb H e b * bb H e c := by
    intro b c _
    rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  have Z1 : nte (T3 E z m m) ≤ 2 * s ^ 2 * r ^ 6 := by
    refine zmm _ ?_
    have e : ∀ a b c, T3 E z m m a b c = z0 * r ^ 2 * ∑ e ∈ E, bb H e b * bb H e c := by
      intro a b c
      rw [T3, mul_sum]; exact sum_congr rfl fun e _ => by simp only [hz, hm]; ring
    simp only [S3, e, mul_pow, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have Z2 : nte (T3 E m z m) ≤ 2 * s ^ 2 * r ^ 6 := by
    refine zmm _ ?_
    have e : ∀ a b c, T3 E m z m a b c = z0 * r ^ 2 * ∑ e ∈ E, bb H e a * bb H e c := by
      intro a b c
      rw [T3, mul_sum]; exact sum_congr rfl fun e _ => by simp only [hz, hm]; ring
    simp only [S3, e, mul_pow, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have Z3 : nte (T3 E m m z) ≤ 2 * s ^ 2 * r ^ 6 := by
    refine zmm _ ?_
    have e : ∀ a b c, T3 E m m z a b c = z0 * r ^ 2 * ∑ e ∈ E, bb H e a * bb H e b := by
      intro a b c
      rw [T3, mul_sum]; exact sum_congr rfl fun e _ => by simp only [hz, hm]; ring
    simp only [S3, e, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  -- two `z` and one `m`
  have one : ∀ c : Fin N, ∑ e ∈ E, z0 * z0 * (r * bb H e c) = z0 ^ 2 * r * s := by
    intro c
    rw [← sum_bb_edge hH c, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  have zzm : ∀ t : Fin N → Fin N → Fin N → ℝ, (∀ a b c, t a b c = z0 ^ 2 * r * s) →
      nte t ≤ s ^ 2 / N * r ^ 6 := by
    intro t ht
    refine (nte_le_S3 _).trans ?_
    simp only [S3, ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := pow_le_pow_left₀ (sq_nonneg z0) hz2 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) ^ 3 * (r ^ 2 * s ^ 2) by positivity)
    have e1 : (N : ℝ) * (N * (N * (z0 ^ 2 * r * s) ^ 2)) = N ^ 3 * (r ^ 2 * s ^ 2) * (z0 ^ 2) ^ 2 := by ring
    have e2 : (N : ℝ) ^ 3 * (r ^ 2 * s ^ 2) * (r ^ 2 / N ^ 2) ^ 2 = s ^ 2 / N * r ^ 6 := by field_simp
    rw [e1, ← e2]; exact h2
  have W1 : nte (T3 E z z m) ≤ s ^ 2 / N * r ^ 6 := zzm _ fun a b c => by
    rw [T3, ← one c]
  have W2 : nte (T3 E z m z) ≤ s ^ 2 / N * r ^ 6 := zzm _ fun a b c => by
    rw [T3, ← one b]; exact sum_congr rfl fun e _ => by simp only [hz, hm]; ring
  have W3 : nte (T3 E m z z) ≤ s ^ 2 / N * r ^ 6 := zzm _ fun a b c => by
    rw [T3, ← one a]; exact sum_congr rfl fun e _ => by simp only [hz, hm]; ring
  have W4 : nte (T3 E z z z) ≤ s ^ 2 / N * r ^ 6 := by
    refine (nte_le_S3 _).trans ?_
    have e : ∀ a b c, T3 E z z z a b c = E.card * z0 ^ 3 := by
      intro a b c
      simp only [T3, hz, sum_const, nsmul_eq_mul]; ring
    have ec : (E.card : ℝ) = N * s / 2 := by linarith
    simp only [S3, e, ec, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := pow_le_pow_left₀ (sq_nonneg z0) hz2 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) ^ 5 * s ^ 2 / 4 by positivity)
    have e1 : (N : ℝ) * (N * (N * (N * s / 2 * z0 ^ 3) ^ 2)) = N ^ 5 * s ^ 2 / 4 * (z0 ^ 2) ^ 3 := by ring
    have e2 : (N : ℝ) ^ 5 * s ^ 2 / 4 * (r ^ 2 / N ^ 2) ^ 3 = s ^ 2 / N * r ^ 6 / 4 := by field_simp
    rw [e1]
    refine h2.trans ?_
    rw [e2]
    have : 0 ≤ (s : ℝ) ^ 2 / N * r ^ 6 := by positivity
    linarith
  -- assembly
  set p : Fin 11 → Fin N → Fin N → Fin N → ℝ :=
    ![T3 E m m m, T3 E z m m, T3 E m z m, T3 E m m z, T3 E z z m, T3 E z m z, T3 E m z z, T3 E z z z,
      T3 E k l l, T3 E y k l, T3 E y y k] with hp
  have hdec : ∀ a b c, Fc H s d a b c = -c3 s d * ∑ j, p j a b c := by
    intro a b c
    rw [Fc, ← hE]
    congr 1
    have h1 : ∀ e ∈ E, ell H s d e a * ell H s d e b * ell H s d e c
        = m e a * m e b * m e c + z e a * m e b * m e c + m e a * z e b * m e c + m e a * m e b * z e c
          + z e a * z e b * m e c + z e a * m e b * z e c + m e a * z e b * z e c + z e a * z e b * z e c
          + k e a * l e b * l e c + y e a * k e b * l e c + y e a * y e b * k e c := by
      intro e he
      have ea : ell H s d e a = y e a + k e a := hsplit e he a
      have eb : ell H s d e b = y e b + k e b := hsplit e he b
      have ec : ell H s d e c = y e c + k e c := hsplit e he c
      have lb : l e b = y e b + k e b := hsplit e he b
      have lc : l e c = y e c + k e c := hsplit e he c
      rw [ea, eb, ec, lb, lc]; simp only [hy]; ring
    rw [sum_congr rfl h1]
    simp only [hp, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, T3,
      sum_add_distrib]
    ring
  have h1 := nte_split (Fc H s d) p (-c3 s d) hdec
  have h2 : ∑ j, nte (p j) ≤ r ^ 6 * (800 * N ^ 2 * L ^ 2) := by
    have h3 : ∑ j, nte (p j) ≤ 4 * N * s * r ^ 6 + 3 * (2 * s ^ 2 * r ^ 6) + 4 * (s ^ 2 / N * r ^ 6)
        + 3 * (256 * N * ρ ^ 2 * r ^ 6) := by
      simp only [hp, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linarith
    refine h3.trans ?_
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have b1 : (N : ℝ) * s ≤ N ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hsN' hN0.le
    have b2 : (s : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hs'.le hsN' 2
    have b3 : (s : ℝ) ^ 2 / N ≤ N ^ 2 := (div_le_self (sq_nonneg _) (by linarith)).trans b2
    have b4 : (N : ℝ) ^ 2 ≤ N ^ 2 * L ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hL2
    have key : 4 * N * s + 6 * s ^ 2 + 4 * (s ^ 2 / N) + 768 * N * ρ ^ 2 ≤ 800 * N ^ 2 * L ^ 2 := by
      have e : 768 * (N : ℝ) * ρ ^ 2 = 768 * (N ^ 2 * L ^ 2) := by rw [hρ2]; ring
      have : (0 : ℝ) ≤ N ^ 2 * L ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ r ^ 6 by positivity)
    linarith
  refine h1.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 11 by norm_num))
    (sq_nonneg (-c3 s d))
  refine h4.trans (le_of_eq ?_)
  have r6 : r ^ 6 = (u ^ 3)⁻¹ := by
    rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, r2, inv_pow]
  rw [r6]; ring

/-- **Lemma R**, strong form (exponent `-1/2`). -/
theorem rest_strong : Ev fun N s d H =>
    6 * ∑ a, ∑ b, ∑ c, (if a = b ∧ b = c then (0 : ℝ) else Fc H s d a b c ^ 2) ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  intro ω hω
  have ev : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ 1 ≤ Real.log N ∧ ω N ≤ Real.log N ∧
      800 * Real.log N ^ 5 ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧ Real.log N ^ 2 ≤ Real.sqrt N := by
    have lg : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have pw : ∀ q c : ℕ, ∀ p : ℝ, 0 < p → 0 < c → ∀ᶠ N : ℕ in atTop, (c : ℝ) * Real.log N ^ q ≤ (N : ℝ) ^ p := by
      intro q c p hp hc
      have hc' : (0 : ℝ) < (c : ℝ)⁻¹ := by
        have : (0 : ℝ) < c := by exact_mod_cast hc
        positivity
      have h := (isLittleO_log_rpow_rpow_atTop (q : ℝ) hp).bound hc'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h, lg.eventually_ge_atTop 0] with N h1 h0
      rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg h0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h1
      have : (0 : ℝ) < c := by exact_mod_cast hc
      have h2 := mul_le_mul_of_nonneg_left h1 this.le
      rwa [mul_inv_cancel_left₀ this.ne'] at h2
    filter_upwards [eventually_ge_atTop 16, lg.eventually_ge_atTop 1, hω.isLittleO.bound one_pos,
      pw 5 800 (1 / 2) (by norm_num) (by norm_num), pw 2 1 (1 / 2) (by norm_num) one_pos]
      with N a b c e f
    have L0 : (0 : ℝ) ≤ Real.log N := by linarith
    refine ⟨a, b, ?_, by exact_mod_cast e, ?_⟩
    · rw [one_mul, Real.norm_of_nonneg L0] at c
      exact le_trans (Real.le_norm_self _) c
    · rw [Real.sqrt_eq_rpow]; simpa using f
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN s d hsN hd hsd H hHm hsp => ?_⟩
  obtain ⟨N16, L1, hwL, h5, h2⟩ := h₀ N hN
  set L := Real.log N with hL
  have hH : IsRegular H s := mem_regs.1 hHm
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have L0 : 0 < L := by linarith
  have w0 : 0 < ω N := lt_of_lt_of_le one_pos (hω.one_le N)
  have hNL : (N : ℝ) / L ≤ N / ω N := div_le_div_of_nonneg_left N0.le w0 hwL
  have hNL0 : 0 < (N : ℝ) / L := by positivity
  have hdL : (N : ℝ) / L ≤ d := hNL.trans hd
  have hsdL : (N : ℝ) / L ≤ (s : ℝ) - d := hNL.trans hsd
  have hd0R : (0 : ℝ) < d := lt_of_lt_of_le hNL0 hdL
  have hsdR : (d : ℝ) < s := by linarith
  have hd0 : 0 < d := by exact_mod_cast hd0R
  have hds : d < s := by exact_mod_cast hsdR
  have hs0 : 0 < s := by omega
  have hs0R : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs2 : 2 * ((N : ℝ) / L) ≤ s := by linarith
  have hρ : Real.sqrt N * L ≤ s / 2 := by
    have h3 : Real.sqrt N * L ≤ N / L := by
      rw [le_div_iff₀ L0, mul_assoc, ← sq]
      exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (le_of_eq (Real.mul_self_sqrt N0.le))
    linarith
  have main := rest_fixed (d := d) hH N16 (by omega) hs0 hd0 hds L1 hsp hρ
  change 6 * nte (Fc H s d) ≤ _
  set l : ℝ := (d : ℝ) / s with hl
  have hLam : LL s d = l * (1 - l) := rfl
  have l0 : 0 < l := div_pos hd0R hs0R
  have l1 : l < 1 := by rw [hl, div_lt_one hs0R]; exact hsdR
  have hLL : 0 < LL s d := mul_pos l0 (by linarith)
  have hLs : (N : ℝ) / (2 * L) ≤ LL s d * s := by
    have e : LL s d * s = d * ((s : ℝ) - d) / s := by rw [hLam, hl]; field_simp
    have e2 : (N : ℝ) / (2 * L) = (N / L) / 2 := by field_simp
    rw [e, e2, le_div_iff₀ hs0R]
    rcases le_total (d : ℝ) ((s : ℝ) - d) with h | h
    · have h1 := mul_le_mul hdL (show (s : ℝ) / 2 ≤ (s : ℝ) - d by linarith) (by positivity) hd0R.le
      linarith
    · have h1 := mul_le_mul (show (s : ℝ) / 2 ≤ (d : ℝ) by linarith) hsdL hNL0.le hd0R.le
      linarith
  have hc3 : c3 s d ^ 2 ≤ LL s d ^ 2 / 36 := by
    have h1 : (1 - 2 * l) ^ 2 ≤ 1 := by
      have := mul_nonneg l0.le (show 0 ≤ 1 - l by linarith)
      linarith
    have e : c3 s d ^ 2 = LL s d ^ 2 / 36 * (1 - 2 * l) ^ 2 := by rw [c3, ← hl]; ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) h1
  set Λ := LL s d with hΛ
  set u := Λ * s with hu
  have hu0 : 0 < u := mul_pos hLL hs0R
  have h6 : 6 * nte (Fc H s d) ≤ 1600 * N ^ 2 * L ^ 2 / (u * s ^ 2) := by
    refine (mul_le_mul_of_nonneg_left main (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
    have h7 : c3 s d ^ 2 / u ^ 3 ≤ (Λ ^ 2 / 36) / u ^ 3 := div_le_div_of_nonneg_right hc3 (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 6 * (11 * 800 * (N : ℝ) ^ 2 * L ^ 2) by positivity)
    have e1 : 6 * (11 * 800 * (N : ℝ) ^ 2 * L ^ 2 * c3 s d ^ 2 / u ^ 3)
        = 6 * (11 * 800 * (N : ℝ) ^ 2 * L ^ 2) * (c3 s d ^ 2 / u ^ 3) := by ring
    have e2 : 6 * (11 * 800 * (N : ℝ) ^ 2 * L ^ 2) * ((Λ ^ 2 / 36) / u ^ 3)
        = (4400 / 3) * (N ^ 2 * L ^ 2 / (u * s ^ 2)) := by
      rw [hu]; field_simp; ring
    have e3 : 1600 * (N : ℝ) ^ 2 * L ^ 2 / (u * s ^ 2) = 1600 * (N ^ 2 * L ^ 2 / (u * s ^ 2)) := by ring
    have h9 : 0 ≤ (N : ℝ) ^ 2 * L ^ 2 / (u * s ^ 2) := by positivity
    rw [e1, e3]
    refine h8.trans ?_
    rw [e2]; linarith
  refine h6.trans ?_
  have h10 : 2 * (N : ℝ) ^ 3 / L ^ 3 ≤ u * s ^ 2 := by
    have h11 := pow_le_pow_left₀ (by positivity) hs2 2
    have h12 := mul_le_mul hLs h11 (sq_nonneg _) hu0.le
    refine le_trans (le_of_eq ?_) h12
    field_simp
  have h13 : 1600 * (N : ℝ) ^ 2 * L ^ 2 / (u * s ^ 2) ≤ 800 * L ^ 5 / N := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h10).trans (le_of_eq ?_)
    field_simp; ring
  refine h13.trans ?_
  rw [div_le_iff₀ N0]
  refine h5.trans (le_of_eq ?_)
  have e : (N : ℝ) ^ (-(1 / 2) : ℝ) * N = (N : ℝ) ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
  rw [e, ← Real.rpow_add N0]; norm_num

/-- **Lemma R.** -/
theorem restBound : RestBound := by
  intro ω hω
  obtain ⟨N₀, h⟩ := rest_strong ω hω
  refine ⟨max N₀ 1, fun N hN s d hsN hd hsd H hHm hsp => ?_⟩
  refine (h N (le_trans (le_max_left _ _) hN) s d hsN hd hsd H hHm hsp).trans ?_
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

end

end LargeDegrees.Box
