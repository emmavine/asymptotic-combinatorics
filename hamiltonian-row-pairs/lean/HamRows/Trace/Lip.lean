module

public import HamRows.Trace.Main
public import Variance.Mean.Sg
public import Variance.Row.Mgf

/-!
# `T_2` and `T_3` are sums of Lipschitz functions of a part of the columns

The columns are cut into seven parts. `NN h S σ` is the matrix `A° Mᵀ` with the columns outside `S` replaced by zero.
-/

@[expose] public section

namespace HamRows.Trc

open Finset Equiv Intercalates
open Variance.Mean (SG sg_sum sg_congr sg_mono)

variable {n : ℕ} {h : List (Perm (Fin n))}

def part7 (n p : ℕ) : Finset (Fin n) := univ.filter fun c => c.val % 7 = p

theorem card_part7 (p : ℕ) : (part7 n p).card ≤ n / 7 + 1 := by
  have sub : (part7 n p).image Fin.val ⊆ (range (n / 7 + 1)).image fun k => p + 7 * k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have r := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / 7, mem_range.2 ?_, by rw [← r]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at this

noncomputable def NN (h : List (Perm (Fin n))) (S : Finset (Fin n)) (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun c d => if d ∈ S then Ac h c (σ d) else 0

theorem sum_NN (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    (show Matrix (Fin n) (Fin n) ℝ from fun c d => Ac h c (σ d)) = ∑ p : Fin 7, NN h (part7 n p) σ := by
  ext c d
  rw [Matrix.sum_apply]
  symm
  refine (sum_eq_single (⟨d.val % 7, Nat.mod_lt _ (by norm_num)⟩ : Fin 7) ?_ ?_).trans ?_
  · intro p _ q
    exact if_neg fun m => q (Fin.ext (mem_filter.1 m).2.symm)
  · exact fun q => absurd (mem_univ _) q
  · have m : d ∈ part7 n (d.val % 7) := mem_filter.2 ⟨mem_univ _, rfl⟩
    exact if_pos m

section
variable {C : ℝ} (hh : Rect h) (hn : 0 < n) (ht : 1000 * h.length ≤ n) (C0 : 0 < C) (sp : Spec C h)
include hh hn ht

theorem abs_NN (S : Finset (Fin n)) (σ : Perm (Fin n)) (c d : Fin n) : |NN h S σ c d| ≤ 1 := by
  unfold NN
  split_ifs
  · exact Nrm.abs_Ac hh hn (by omega) c _
  · rw [abs_zero]; exact zero_le_one

theorem row_NN (S : Finset (Fin n)) (σ : Perm (Fin n)) (d : Fin n) : Spectre.norm2 (fun c => NN h S σ d c) ≤ √n := by
  unfold Spectre.norm2
  refine Real.sqrt_le_sqrt ((sum_le_sum fun s _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])))
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_NN hh hn ht S σ d s)

/-- **One factor changes**: only the columns on which `σ` and `τ` differ contribute. -/
theorem trace_diff (S : Finset (Fin n)) (σ τ : Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (hX : ∀ d, Spectre.norm2 (fun c => X d c) ≤ ρ) :
    |((NN h S σ - NN h S τ) * X).trace| ≤ 2 * √n * ρ * (S.filter fun c => σ c ≠ τ c).card := by
  have e : ((NN h S σ - NN h S τ) * X).trace = ∑ d ∈ S.filter fun c => σ c ≠ τ c, ∑ c, (Ac h c (σ d) - Ac h c (τ d)) * X d c := by
    have e1 : ((NN h S σ - NN h S τ) * X).trace = ∑ d, ∑ c, (NN h S σ c d - NN h S τ c d) * X d c := by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => Matrix.mul_apply
    rw [e1, sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    have z : ∑ d ∈ univ.filter (fun d => ¬d ∈ S), ∑ c, (NN h S σ c d - NN h S τ c d) * X d c = 0 := by
      refine sum_eq_zero fun d hd => sum_eq_zero fun c _ => ?_
      have hd := (mem_filter.1 hd).2
      unfold NN
      rw [if_neg hd, if_neg hd]; ring
    rw [z, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun d hd => ?_
    split_ifs with q
    · refine sum_congr rfl fun c _ => ?_
      unfold NN
      rw [if_pos hd, if_pos hd]
    · refine sum_eq_zero fun c _ => ?_
      unfold NN
      rw [not_not.1 q, sub_self, zero_mul]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * √n * ρ) fun d _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])))
  refine abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ (fun c => Ac h c (σ d) - Ac h c (τ d)) fun c => X d c).trans ?_) (by positivity)
  rw [mul_pow]
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (sum_le_sum (g := fun _ => (2 : ℝ) ^ 2) fun c _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]))
    have a := Nrm.abs_Ac hh hn (by omega) c (σ d)
    have b := Nrm.abs_Ac hh hn (by omega) c (τ d)
    rw [abs_le] at a b
    exact sq_le_sq' (by linarith) (by linarith)
  · rw [← Det.norm2_sq]
    exact pow_le_pow_left₀ (Det.norm2_nonneg _) (hX d) 2

include C0 sp

/-- The rows of a product of two factors. -/
theorem row_NN2 (S S' : Finset (Fin n)) (σ τ : Perm (Fin n)) (d : Fin n) :
    Spectre.norm2 (fun c => (NN h S σ * NN h S' τ) d c) ≤ C * n := by
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have q : √(n : ℝ) * √n = n := Real.mul_self_sqrt nR.le
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = fun c => (NN h S σ * NN h S' τ) d c := ⟨_, rfl⟩
  rw [← hv]
  have v0 := Det.norm2_nonneg v
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = fun s => if τ.symm s ∈ S' then v (τ.symm s) else 0 := ⟨_, rfl⟩
  have a := sp (fun e => NN h S σ d e) y
  have e : ∑ e, ∑ s, NN h S σ d e * Ac h e s * y s = Spectre.norm2 v ^ 2 := by
    have e1 : ∀ e, ∑ s, NN h S σ d e * Ac h e s * y s = ∑ c, NN h S σ d e * NN h S' τ e c * v c := by
      intro e
      rw [← Equiv.sum_comp τ]
      refine sum_congr rfl fun c _ => ?_
      rw [hy]
      simp only [Equiv.symm_apply_apply]
      unfold NN
      split_ifs <;> ring
    rw [sum_congr rfl fun e _ => e1 e, sum_comm, Det.norm2_sq]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, ← Matrix.mul_apply, sq]
    nth_rw 2 [hv]
  have ny : Spectre.norm2 y ≤ Spectre.norm2 v := by
    unfold Spectre.norm2
    refine Real.sqrt_le_sqrt ?_
    rw [← Equiv.sum_comp τ]
    refine sum_le_sum fun c _ => ?_
    rw [hy]
    simp only [Equiv.symm_apply_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  rw [e] at a
  have h1 := (le_abs_self _).trans a
  have h2 : C * √n * (Spectre.norm2 (fun e => NN h S σ d e) * Spectre.norm2 y) ≤ C * √n * (√n * Spectre.norm2 v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (row_NN hh hn ht S σ d) ny (Det.norm2_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  have h3 : Spectre.norm2 v * Spectre.norm2 v ≤ C * n * Spectre.norm2 v := by
    calc _ = Spectre.norm2 v ^ 2 := by ring
      _ ≤ C * √n * (√n * Spectre.norm2 v) := h1.trans h2
      _ = C * (√n * √n) * Spectre.norm2 v := by ring
      _ = _ := by rw [q]
  rcases v0.eq_or_lt with z | z
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_right h3 z

omit C0 sp in
theorem lip2 (S1 S2 : Finset (Fin n)) (σ τ : Perm (Fin n)) : |(NN h S1 σ * NN h S2 σ).trace - (NN h S1 τ * NN h S2 τ).trace| ≤
    4 * n * ((S1 ∪ S2).filter fun c => σ c ≠ τ c).card := by
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have q : √(n : ℝ) * √n = n := Real.mul_self_sqrt nR.le
  have e : (NN h S1 σ * NN h S2 σ).trace - (NN h S1 τ * NN h S2 τ).trace =
      ((NN h S1 σ - NN h S1 τ) * NN h S2 σ).trace + ((NN h S2 σ - NN h S2 τ) * NN h S1 τ).trace := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (NN h S2 σ) (NN h S1 τ),
      Matrix.trace_mul_comm (NN h S2 τ) (NN h S1 τ)]
    ring
  have mono : ∀ S ⊆ S1 ∪ S2, ((S.filter fun c => σ c ≠ τ c).card : ℝ) ≤ ((S1 ∪ S2).filter fun c => σ c ≠ τ c).card := fun S hS => by
    exact_mod_cast card_le_card (filter_subset_filter _ hS)
  have a := trace_diff hh hn ht S1 σ τ (NN h S2 σ) (Real.sqrt_nonneg _) (row_NN hh hn ht S2 σ)
  have b := trace_diff hh hn ht S2 σ τ (NN h S1 τ) (Real.sqrt_nonneg _) (row_NN hh hn ht S1 τ)
  have q2 : 2 * √(n : ℝ) * √n = 2 * n := by rw [mul_assoc, q]
  rw [q2] at a b
  have a' := mul_le_mul_of_nonneg_left (mono S1 subset_union_left) (by positivity : (0 : ℝ) ≤ 2 * n)
  have b' := mul_le_mul_of_nonneg_left (mono S2 subset_union_right) (by positivity : (0 : ℝ) ≤ 2 * n)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem lip3 (S1 S2 S3 : Finset (Fin n)) (σ τ : Perm (Fin n)) :
    |(NN h S1 σ * NN h S2 σ * NN h S3 σ).trace - (NN h S1 τ * NN h S2 τ * NN h S3 τ).trace| ≤
    6 * C * (√n * n) * ((S1 ∪ S2 ∪ S3).filter fun c => σ c ≠ τ c).card := by
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (NN h S1 σ * NN h S2 σ * NN h S3 σ).trace - (NN h S1 τ * NN h S2 τ * NN h S3 τ).trace =
      ((NN h S1 σ - NN h S1 τ) * (NN h S2 σ * NN h S3 σ)).trace + ((NN h S2 σ - NN h S2 τ) * (NN h S3 σ * NN h S1 τ)).trace +
        ((NN h S3 σ - NN h S3 τ) * (NN h S1 τ * NN h S2 τ)).trace := by
    simp only [Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_cycle (NN h S2 σ) (NN h S3 σ) (NN h S1 τ), Matrix.trace_mul_cycle (NN h S2 τ) (NN h S3 σ) (NN h S1 τ),
      Matrix.trace_mul_cycle (NN h S3 σ) (NN h S1 τ) (NN h S2 τ), Matrix.trace_mul_cycle (NN h S2 τ) (NN h S3 σ) (NN h S1 τ),
      Matrix.trace_mul_cycle (NN h S3 τ) (NN h S1 τ) (NN h S2 τ), Matrix.trace_mul_cycle (NN h S2 τ) (NN h S3 τ) (NN h S1 τ)]
    ring
  have mono : ∀ S ⊆ S1 ∪ S2 ∪ S3, ((S.filter fun c => σ c ≠ τ c).card : ℝ) ≤ ((S1 ∪ S2 ∪ S3).filter fun c => σ c ≠ τ c).card := fun S hS => by
    exact_mod_cast card_le_card (filter_subset_filter _ hS)
  have r0 : 0 ≤ C * (n : ℝ) := by positivity
  have a := trace_diff hh hn ht S1 σ τ (NN h S2 σ * NN h S3 σ) r0 (row_NN2 hh hn ht C0 sp S2 S3 σ σ)
  have b := trace_diff hh hn ht S2 σ τ (NN h S3 σ * NN h S1 τ) r0 (row_NN2 hh hn ht C0 sp S3 S1 σ τ)
  have c := trace_diff hh hn ht S3 σ τ (NN h S1 τ * NN h S2 τ) r0 (row_NN2 hh hn ht C0 sp S1 S2 τ τ)
  have k0 : (0 : ℝ) ≤ 2 * √n * (C * n) := by positivity
  have a' := mul_le_mul_of_nonneg_left (mono S1 (subset_union_left.trans subset_union_left)) k0
  have b' := mul_le_mul_of_nonneg_left (mono S2 (subset_union_right.trans subset_union_left)) k0
  have c' := mul_le_mul_of_nonneg_left (mono S3 subset_union_right) k0
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

end

/-! ## The variances -/

theorem Tr_two_parts (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    Tr 2 h σ = ∑ x : Fin 7 × Fin 7, (NN h (part7 n x.1) σ * NN h (part7 n x.2) σ).trace := by
  unfold Tr
  rw [sum_NN, sq, sum_mul_sum, Matrix.trace_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun p _ => Matrix.trace_sum _ _

theorem Tr_three_parts (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    Tr 3 h σ = ∑ x : (Fin 7 × Fin 7) × Fin 7, (NN h (part7 n x.1.1) σ * NN h (part7 n x.1.2) σ * NN h (part7 n x.2) σ).trace := by
  unfold Tr
  rw [sum_NN, pow_succ, sq, sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum, Matrix.trace_sum]

theorem sg_traces : ∃ K > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
    SG (hostG h) (Tr 2 h) (K * (n : ℝ) ^ 3) ∧ ∀ C > (0 : ℝ), Spec C h → SG (hostG h) (Tr 3 h) (K * C ^ 2 * (n : ℝ) ^ 4) := by
  obtain ⟨C₂, n₀, M⟩ := Variance.Row.rowMgf
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = max C₂ 1 := ⟨_, rfl⟩
  have Cm0 : 0 < Cm := by rw [hCm]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨343 ^ 2 * (Cm * 36), by positivity, max n₀ 42, fun n hn h hh ht => ?_⟩
  have hn2 : 42 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have row : ∀ D : Finset (Fin n), 2 * D.card ≤ n → ∀ (φ : Perm (Fin n) → ℝ) (L : ℝ), 0 ≤ L →
      (∀ σ τ : Perm (Fin n), |φ σ - φ τ| ≤ L * (D.filter fun c => σ c ≠ τ c).card) → SG (hostG h) φ (Cm * (L ^ 2 * n)) := by
    intro D hD φ L L0 H lam
    refine (M n ((le_max_left _ _).trans hn) (hostG h) h.length (isHost_of_rect hh) ht D hD φ L L0 H lam).trans (Real.exp_le_exp.2 ?_)
    calc C₂ * (lam ^ 2 * (L ^ 2 * n)) ≤ Cm * (lam ^ 2 * (L ^ 2 * n)) := mul_le_mul_of_nonneg_right (by rw [hCm]; exact le_max_left _ _) (by positivity)
      _ = _ := by ring
  have c2 : ∀ p q : ℕ, 2 * (part7 n p ∪ part7 n q).card ≤ n := fun p q => by
    have := card_union_le (part7 n p) (part7 n q)
    have := card_part7 (n := n) p
    have := card_part7 (n := n) q
    omega
  have c3 : ∀ p q r : ℕ, 2 * (part7 n p ∪ part7 n q ∪ part7 n r).card ≤ n := fun p q r => by
    have := card_union_le (part7 n p ∪ part7 n q) (part7 n r)
    have := card_union_le (part7 n p) (part7 n q)
    have := card_part7 (n := n) p
    have := card_part7 (n := n) q
    have := card_part7 (n := n) r
    omega
  refine ⟨?_, fun C C0 sp => ?_⟩
  · have s := sg_sum (G := hostG h) (univ : Finset (Fin 7 × Fin 7)) univ_nonempty
      (fun x σ => (NN h (part7 n x.1) σ * NN h (part7 n x.2) σ).trace) (v := Cm * ((4 * (n : ℝ)) ^ 2 * n))
      fun x _ => row _ (c2 x.1 x.2) _ (4 * n) (by positivity) (lip2 hh (by omega) ht _ _)
    refine sg_congr (fun σ _ => (Tr_two_parts h σ).symm) (sg_mono s ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    have : 0 ≤ Cm * (n : ℝ) ^ 3 := by positivity
    norm_num
    nlinarith
  · have s := sg_sum (G := hostG h) (univ : Finset ((Fin 7 × Fin 7) × Fin 7)) univ_nonempty
      (fun x σ => (NN h (part7 n x.1.1) σ * NN h (part7 n x.1.2) σ * NN h (part7 n x.2) σ).trace) (v := Cm * ((6 * C * (√n * n)) ^ 2 * n))
      fun x _ => row _ (c3 x.1.1 x.1.2 x.2) _ _ (by positivity) (lip3 hh (by omega) ht C0 sp _ _ _)
    refine sg_congr (fun σ _ => (Tr_three_parts h σ).symm) (sg_mono s (le_of_eq ?_))
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, mul_pow, mul_pow (√(n : ℝ)), Real.sq_sqrt n0.le]
    push_cast; ring

end HamRows.Trc
