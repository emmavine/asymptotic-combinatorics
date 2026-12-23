module

public import RuskeySavage.Flow.GreedyCovering
public import RuskeySavage.Flow.Obstruction
public import RuskeySavage.Tools.Walk
public import RuskeySavage.Tools.Dispersion

@[expose] public section

/-!
# The representatives

The walk of the weight `Y` is symmetrised into `A_{uv} = Y_{uv} / √(r_u r_v)`. The projection keeps the
eigenvalues of modulus at least `ξ = q⁴`; its evaluations have a polynomially small norm by the
dispersion of the walk, and the covering lemma gives the two predictable families.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Filter Topology Matrix

variable {n : ℕ} {M : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ}

/-- `√r_v`. -/
noncomputable def sr (Y : Sym2 (V n) → ℝ) (v : V n) : ℝ := Real.sqrt (wdeg Y v)

/-- The symmetrised walk. -/
noncomputable def symA (Y : Sym2 (V n) → ℝ) : Matrix (V n) (V n) ℝ :=
  Matrix.of fun u v => Y s(u, v) / (sr Y u * sr Y v)

lemma symA_transpose : (symA Y)ᵀ = symA Y := by
  ext u v
  simp only [symA, transpose_apply, of_apply, Sym2.eq_swap (a := v), mul_comm (sr Y v)]

section
variable (hr : ∀ v, 0 < wdeg Y v)
include hr

lemma sr_pos (v : V n) : 0 < sr Y v := Real.sqrt_pos.2 (hr v)

lemma sr_sq (v : V n) : sr Y v ^ 2 = wdeg Y v := Real.sq_sqrt (hr v).le

/-- One step of the walk in symmetric coordinates. -/
lemma pstep_eq (g : V n → ℝ) (v : V n) :
    pw Y g v = (symA Y *ᵥ fun u => sr Y u * g u) v / sr Y v := by
  rw [pw_apply]
  simp only [mulVec, dotProduct, symA, of_apply, sum_div]
  refine sum_congr rfl fun u _ => ?_
  have h1 := (sr_pos hr u).ne'
  have h2 := (sr_pos hr v).ne'
  rw [walkOf, ← sr_sq hr v]
  field_simp

lemma iterP_eq (j : ℕ) (g : V n → ℝ) (v : V n) :
    iterP (walkOf Y) j g v = (symA Y ^ j *ᵥ fun u => sr Y u * g u) v / sr Y v := by
  induction j generalizing v with
  | zero =>
    simp only [pow_zero, one_mulVec, iterP]
    exact (mul_div_cancel_left₀ _ (sr_pos hr v).ne').symm
  | succ j ih =>
    have e : iterP (walkOf Y) (j + 1) g v = pw Y (iterP (walkOf Y) j g) v := rfl
    have e2 : (fun u => sr Y u * iterP (walkOf Y) j g u) =
        symA Y ^ j *ᵥ fun u => sr Y u * g u := by
      funext u
      rw [ih u, mul_div_cancel₀ _ (sr_pos hr u).ne']
    rw [e, pstep_eq hr, e2, mulVec_mulVec, ← pow_succ']

/-- The entries of `A^j` from the entries of `P^j`. -/
lemma pow_entry (j : ℕ) (u v : V n) :
    (symA Y ^ j) v u = sr Y v * iterP (walkOf Y) j (fun w => if w = u then 1 else 0) v / sr Y u := by
  rw [iterP_eq hr]
  have e : (fun w => sr Y w * if w = u then (1:ℝ) else 0) = Pi.single u (sr Y u) := by
    funext w
    by_cases h : w = u
    · subst h; simp
    · simp [h]
  rw [e, mulVec_single]
  have h1 := (sr_pos hr u).ne'
  have h2 := (sr_pos hr v).ne'
  simp only [Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  field_simp

/-- The eigenvalues of the symmetrised walk are in `[-1, 1]`. -/
lemma eig_le_one (hY : IsWeight (freeE M) Y) {U : Matrix (V n) (V n) ℝ} {lam : V n → ℝ}
    (hU : Uᵀ * U = 1) (hA : symA Y = Mf U lam) (i : V n) : |lam i| ≤ 1 := by
  set x : V n → ℝ := U *ᵥ Pi.single i 1 with hx
  have hcoord : Uᵀ *ᵥ x = Pi.single i 1 := by rw [hx, mulVec_mulVec, hU, one_mulVec]
  have hform : ∑ u, x u * (symA Y *ᵥ x) u = lam i := by
    rw [hA, sum_Mf_form, hcoord]
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => by simp [hk])]
    simp
  have hnorm : ∑ u, x u ^ 2 = 1 := by
    have h1 := sum_mulVec_sq U (Pi.single i (1:ℝ))
    rw [hU, one_mulVec] at h1
    rw [← hx] at h1
    rw [h1, sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => by simp [hk])]
    simp
  set g : V n → ℝ := fun u => x u / sr Y u with hg
  have hxg : (fun u => sr Y u * g u) = x := funext fun u => mul_div_cancel₀ _ (sr_pos hr u).ne'
  have h1 : ∑ u, wdeg Y u * g u ^ 2 = 1 := by
    rw [← hnorm]
    exact sum_congr rfl fun u _ => by
      rw [← sr_sq hr u, ← mul_pow, hg, mul_div_cancel₀ _ (sr_pos hr u).ne']
  have h2 : ∑ u, wdeg Y u * (g u * Proofs.pstep (walkOf Y) g u) = lam i := by
    rw [← hform]
    refine sum_congr rfl fun u _ => ?_
    have e : Proofs.pstep (walkOf Y) g u = pw Y g u := rfl
    rw [e, pstep_eq hr, hxg, ← sr_sq hr u, hg]
    have := (sr_pos hr u).ne'
    field_simp
  have h3 := inner_add_nonneg hY g
  have h4 := energy_eq_inner hY g
  have h5 := energy_nonneg hY g
  rw [h1, h2] at h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- `‖(1 - Π) x‖² ≤ 2 ⟨x, (1 - A) x⟩`. -/
lemma proj_one {U : Matrix (V n) (V n) ℝ} {lam : V n → ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hlam : ∀ i, |lam i| ≤ 1) {ξ : ℝ} (hξ : ξ ≤ 1 / 2) (x : V n → ℝ) :
    ∑ i, (x i - (Mf U (fun i => if ξ ≤ |lam i| then 1 else 0) *ᵥ x) i) ^ 2 ≤
      2 * (∑ i, x i ^ 2 - ∑ i, x i * (Mf U lam *ᵥ x) i) := by
  set h : V n → ℝ := fun i => if ξ ≤ |lam i| then 0 else 1 with hh
  have e1 : (fun i => x i - (Mf U (fun i => if ξ ≤ |lam i| then 1 else 0) *ᵥ x) i) =
      Mf U h *ᵥ x := by
    have e : Mf U h = Mf U (fun _ => 1) - Mf U (fun i => if ξ ≤ |lam i| then 1 else 0) := by
      unfold Mf
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 2
      congr 1
      funext i
      simp only [hh]; split_ifs <;> simp
    funext i
    rw [e, sub_mulVec, Mf_one hU', one_mulVec, Pi.sub_apply]
  have e2 : ∑ i, (x i - (Mf U (fun i => if ξ ≤ |lam i| then 1 else 0) *ᵥ x) i) ^ 2 =
      ∑ i, h i ^ 2 * (Uᵀ *ᵥ x) i ^ 2 := by
    rw [← sum_Mf_sq hU]
    exact sum_congr rfl fun i _ => by rw [← congrFun e1 i]
  rw [e2, sum_Mf_form, ← sum_sq_coord hU' x, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := abs_le.1 (hlam i)
  have h2 : h i ^ 2 ≤ 2 * (1 - lam i) := by
    simp only [hh]
    split_ifs with h3
    · linarith
    · have := (abs_lt.1 (not_le.1 h3)).2
      linarith
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((Uᵀ *ᵥ x) i))
  linarith

end

/-- Changing the set on `D` costs at most the mass of `D`. -/
lemma cutE_change (hY : IsWeight (freeE M) Y) (S ψ : Finset (V n)) :
    cutE Y ψ ≤ cutE Y S + ∑ v ∈ symmDiff S ψ, wdeg Y v := by
  set D := symmDiff S ψ with hD
  have h01 : ∀ (T : Finset (V n)) w, hatA T w = 0 ∨ hatA T w = 1 := fun T w => by
    unfold hatA; split_ifs <;> simp
  have hsame : ∀ w, w ∉ D → hatA ψ w = hatA S w := by
    intro w hw
    have : w ∈ ψ ↔ w ∈ S := by
      rw [hD, mem_symmDiff, not_or, not_and_not_right, not_and_not_right] at hw
      exact ⟨hw.2, hw.1⟩
    unfold hatA
    simp only [this]
  set F : Sym2 (V n) → ℝ := fun e => if ∃ w ∈ e, w ∈ D then Y e else 0 with hF
  have h1 : ∀ e, Y e * sqDiff (hatA ψ) e ≤ Y e * sqDiff (hatA S) e + F e := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      have hF0 : 0 ≤ F s(u, v) := by
        simp only [hF]; split_ifs
        exacts [hY.nonneg _, le_rfl]
      have hS0 : 0 ≤ Y s(u, v) * sqDiff (hatA S) s(u, v) :=
        mul_nonneg (hY.nonneg _) (by rw [sqDiff_mk]; exact sq_nonneg _)
      by_cases h : ∃ w ∈ s(u, v), w ∈ D
      · have : sqDiff (hatA ψ) s(u, v) ≤ 1 := by
          rw [sqDiff_mk]
          rcases h01 ψ u with a | a <;> rcases h01 ψ v with b | b <;> rw [a, b] <;> norm_num
        have h2 := mul_le_mul_of_nonneg_left this (hY.nonneg s(u, v))
        have h3 : F s(u, v) = Y s(u, v) := if_pos h
        linarith
      · have hu : u ∉ D := fun c => h ⟨u, Sym2.mem_mk_left _ _, c⟩
        have hv : v ∉ D := fun c => h ⟨v, Sym2.mem_mk_right _ _, c⟩
        have : sqDiff (hatA ψ) s(u, v) = sqDiff (hatA S) s(u, v) := by
          rw [sqDiff_mk, sqDiff_mk, hsame u hu, hsame v hv]
        rw [this]; linarith
  have h2 : ∑ e, F e ≤ ∑ v ∈ D, wdeg Y v := by
    have hb : ∀ e, F e ≤ ∑ v ∈ D, if v ∈ e then Y e else 0 := by
      intro e
      have hnn : ∀ v ∈ D, 0 ≤ if v ∈ e then Y e else 0 := fun v _ => by
        split_ifs
        exacts [hY.nonneg _, le_rfl]
      simp only [hF]
      split_ifs with h
      · obtain ⟨w, hw, hwD⟩ := h
        refine le_trans (le_of_eq (if_pos hw).symm) (single_le_sum hnn hwD)
      · exact sum_nonneg hnn
    refine (sum_le_sum fun e _ => hb e).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun v _ => le_of_eq ?_
    rw [← sum_filter]
    unfold wdeg
    symm
    refine sum_bij (fun u _ => s(v, u)) (fun u _ => mem_filter.2 ⟨mem_univ _, Sym2.mem_mk_left _ _⟩)
      (fun a _ b _ h => Sym2.congr_right.1 h) (fun e he => ?_) (fun _ _ => rfl)
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 (mem_filter.1 he).2
    exact ⟨u, mem_univ _, rfl⟩
  unfold cutE energy
  refine le_trans (sum_le_sum fun e _ => h1 e) ?_
  rw [sum_add_distrib]
  linarith

/-- The subset whose transform is the Boolean function `b`. -/
noncomputable def unhat (b : V n → ℝ) : Finset (V n) := univ.filter fun v => (IsEvenV v ↔ 1 / 2 ≤ b v)

lemma hatA_unhat (b : V n → ℝ) (v : V n) : hatA (unhat b) v = if 1 / 2 ≤ b v then 1 else 0 := by
  have hm : v ∈ unhat b ↔ (IsEvenV v ↔ 1 / 2 ≤ b v) := by simp [unhat]
  unfold hatA
  by_cases hv : IsEvenV v
  · by_cases h : (1:ℝ) / 2 ≤ b v
    · rw [if_pos hv, if_pos (hm.2 (iff_of_true hv h)), if_pos h]
    · rw [if_pos hv, if_neg (fun c => h ((hm.1 c).1 hv)), if_neg h]
  · by_cases h : (1:ℝ) / 2 ≤ b v
    · rw [if_neg hv, if_neg (fun c => hv ((hm.1 c).2 h)), if_pos h]
    · rw [if_neg hv, if_pos (hm.2 (iff_of_false hv h)), if_neg h]

end Combined.Flow
