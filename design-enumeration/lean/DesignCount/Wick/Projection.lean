module

public import DesignCount.Wick.Kernels
public import DesignCount.Gram

@[expose] public section

/-!
# The projection for triples

The entry of the projection at two triples depends only on the size of their intersection. The four
values are explicit (`projection_eq`), and the projection satisfies `Local` (`local_triples`).
-/

namespace DesignCount

open Finset Matrix

noncomputable section

variable {n : ℕ}

/-- The sum over the pairs in a triple. -/
theorem sum_pairs (B : Blocks 3 n) (f : Finset (Fin n) → ℝ) :
    ∑ a : Blocks 2 n, incidence 2 3 n B a * f a.1 = ∑ x ∈ B.1, f (B.1.erase x) := by
  have h₁ : ∑ a : Blocks 2 n, incidence 2 3 n B a * f a.1 = ∑ a ∈ B.1.powersetCard 2, f a := by
    simp only [incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [sum_blocks (q := 2) fun a => if a ⊆ B.1 then f a else 0, ← sum_filter]
    congr 1
    ext a; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
  rw [h₁]
  symm
  refine sum_bij (fun x _ => B.1.erase x) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun a ha => ?_)
    fun x _ => rfl
  · rw [mem_powersetCard]; exact ⟨erase_subset _ _, by rw [card_erase_of_mem hx, B.2]⟩
  · exact erase_injOn B.1 hx hy h
  · obtain ⟨h₂, h₃⟩ := mem_powersetCard.mp ha
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (B.1 \ a).card = 1 by
      rw [card_sdiff_of_subset h₂, B.2, h₃])
    have hx' : x ∈ B.1 \ a := by rw [hx]; exact mem_singleton_self x
    refine ⟨x, (mem_sdiff.mp hx').1, ?_⟩
    rw [← sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self h₂]

/-- The sum over the triples which contain a pair. -/
theorem sum_containing (a : Blocks 2 n) (g : Finset (Fin n) → ℝ) :
    ∑ C : Blocks 3 n, incidence 2 3 n C a * g C.1 = ∑ x ∈ a.1ᶜ, g (insert x a.1) := by
  have h₁ : ∑ C : Blocks 3 n, incidence 2 3 n C a * g C.1 =
      ∑ C ∈ (univ.powersetCard 3).filter (a.1 ⊆ ·), g C := by
    simp only [incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [sum_blocks (q := 3) fun C => if a.1 ⊆ C then g C else 0, ← sum_filter]
  rw [h₁]
  symm
  refine sum_bij (fun x _ => insert x a.1) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun C hC => ?_)
    fun x _ => rfl
  · rw [mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem (mem_compl.mp hx), a.2]⟩, subset_insert _ _⟩
  · have : x ∈ insert y a.1 := by rw [← h]; exact mem_insert_self _ _
    exact (mem_insert.mp this).resolve_right (mem_compl.mp hx)
  · obtain ⟨h₂, h₃⟩ := mem_filter.mp hC
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (C \ a.1).card = 1 by
      rw [card_sdiff_of_subset h₃, (mem_powersetCard.mp h₂).2, a.2])
    have hx' : x ∈ C \ a.1 := by rw [hx]; exact mem_singleton_self x
    refine ⟨x, mem_compl.mpr (mem_sdiff.mp hx').2, ?_⟩
    rw [insert_eq, ← hx, sdiff_union_of_subset h₃]

/-- The value of the projection at two triples with `i` common points. -/
def entryAt (n i : ℕ) : ℝ :=
  if i = 3 then 3 / (n - 2) else if i = 2 then (n - 5) / ((n - 2) * (n - 3)) else
    if i = 1 then -2 * (n - 5) / ((n - 2) * (n - 3) * (n - 4)) else
      6 / ((n - 2) * (n - 3) * (n - 4))

/-- The coefficients of a pairWeight of the projection on the columns of the incidence matrix. -/
def pairWeight (n j : ℕ) : ℝ :=
  if j = 2 then 1 / (n - 2) else if j = 1 then -1 / ((n - 2) * (n - 3)) else
    2 / ((n - 2) * (n - 3) * (n - 4))

theorem sum_level (hn : 12 ≤ n) (B : Blocks 3 n) (a : Blocks 2 n) :
    ∑ C : Blocks 3 n, entryAt n (B.1 ∩ C.1).card * incidence 2 3 n C a = incidence 2 3 n B a := by
  have e : ∑ C : Blocks 3 n, entryAt n (B.1 ∩ C.1).card * incidence 2 3 n C a =
      ∑ x ∈ a.1ᶜ, entryAt n (B.1 ∩ insert x a.1).card := by
    rw [← sum_containing a fun C => entryAt n (B.1 ∩ C).card]
    exact sum_congr rfl fun C _ => mul_comm _ _
  set j := (B.1 ∩ a.1).card with hj
  have hj2 : j ≤ 2 := by rw [← a.2]; exact card_le_card inter_subset_right
  have e₁ : ∀ x ∈ a.1ᶜ, entryAt n (B.1 ∩ insert x a.1).card =
      if x ∈ B.1 then entryAt n (j + 1) else entryAt n j := by
    intro x hx
    split_ifs with h
    · rw [inter_insert_of_mem h, card_insert_of_notMem fun h' =>
        mem_compl.mp hx (mem_inter.mp h').2]
    · rw [inter_insert_of_notMem h]
  have c₁ : (a.1ᶜ.filter (· ∈ B.1)).card = 3 - j := by
    have : a.1ᶜ.filter (· ∈ B.1) = B.1 \ a.1 := by
      ext x; simp only [mem_filter, mem_compl, mem_sdiff]; exact and_comm
    rw [this, card_sdiff, inter_comm, B.2]
  have c₂ : (a.1ᶜ.filter (· ∉ B.1)).card = n - 5 + j := by
    have h := card_filter_add_card_filter_not (s := a.1ᶜ) (· ∈ B.1)
    rw [c₁, card_compl, Fintype.card_fin, a.2] at h
    omega
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : incidence 2 3 n B a = if j = 2 then 1 else 0 := by
    simp only [incidence, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [← inter_eq_right, hj]
    exact ⟨fun h => by rw [h, a.2], fun h => eq_of_subset_of_card_le inter_subset_right (by
      rw [h, a.2])⟩
  have k₂ : (n : ℝ) - 2 ≠ 0 := by linarith
  have k₃ : (n : ℝ) - 3 ≠ 0 := by linarith
  have k₄ : (n : ℝ) - 4 ≠ 0 := by linarith
  have k : ((n - 5 : ℕ) : ℝ) = n - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [e, sum_congr rfl e₁, sum_ite, sum_const, sum_const, c₁, c₂, hi, nsmul_eq_mul, nsmul_eq_mul]
  interval_cases j
  · simp only [entryAt]; norm_num; rw [k]; field_simp; ring
  · simp only [entryAt]; norm_num; rw [k]; field_simp; ring
  · simp only [entryAt]; norm_num; rw [k]; field_simp; ring

theorem sum_column (hn : 12 ≤ n) (B C : Blocks 3 n) :
    ∑ a : Blocks 2 n, incidence 2 3 n B a * pairWeight n (a.1 ∩ C.1).card =
      entryAt n (B.1 ∩ C.1).card := by
  rw [sum_pairs B fun a => pairWeight n (a ∩ C.1).card]
  set i := (B.1 ∩ C.1).card with hi
  have hi3 : i ≤ 3 := by rw [← B.2]; exact card_le_card inter_subset_left
  have e₁ : ∀ x ∈ B.1, pairWeight n (B.1.erase x ∩ C.1).card =
      if x ∈ C.1 then pairWeight n (i - 1) else pairWeight n i := by
    intro x hx
    rw [erase_inter]
    split_ifs with h
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hx, h⟩)]
    · rw [erase_eq_of_notMem fun h' => h (mem_inter.mp h').2]
  have c₁ : (B.1.filter (· ∈ C.1)).card = i := by rw [filter_mem_eq_inter]
  have c₂ : (B.1.filter (· ∉ C.1)).card = 3 - i := by
    have h := card_filter_add_card_filter_not (s := B.1) (· ∈ C.1)
    rw [c₁, B.2] at h; omega
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have k₂ : (n : ℝ) - 2 ≠ 0 := by linarith
  have k₃ : (n : ℝ) - 3 ≠ 0 := by linarith
  have k₄ : (n : ℝ) - 4 ≠ 0 := by linarith
  rw [sum_congr rfl e₁, sum_ite, sum_const, sum_const, c₁, c₂, nsmul_eq_mul, nsmul_eq_mul]
  interval_cases i <;> simp only [entryAt, pairWeight] <;> norm_num <;> field_simp <;> ring

/-- General properties of the projection. -/
theorem projection_basic (hn : 12 ≤ n) :
    (projection 2 3 n)ᵀ = projection 2 3 n ∧
    projection 2 3 n * incidence 2 3 n = incidence 2 3 n ∧
    projection 2 3 n * projection 2 3 n = projection 2 3 n := by
  set A := incidence 2 3 n with hA
  have hu : IsUnit (Aᵀ * A).det := by
    rw [hA, det_gram (by norm_num) (by omega), isUnit_iff_ne_zero, prod_ne_zero_iff]
    intro i hi
    have hi' := mem_range.mp hi
    refine pow_ne_zero _ (mul_ne_zero ?_ ?_) <;>
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h₁ : projection 2 3 n * A = A := by
    rw [projection, ← hA, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  refine ⟨?_, h₁, ?_⟩
  · rw [projection, ← hA, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      transpose_mul, transpose_transpose, Matrix.mul_assoc]
  · conv_lhs => rw [show projection 2 3 n * projection 2 3 n =
      projection 2 3 n * A * ((Aᵀ * A)⁻¹ * Aᵀ) by
        conv_lhs => rw [show projection 2 3 n * projection 2 3 n =
          projection 2 3 n * (A * (Aᵀ * A)⁻¹ * Aᵀ) from rfl]
        simp only [Matrix.mul_assoc]]
    rw [h₁, projection, ← hA, Matrix.mul_assoc]

/-- **The entries of the projection for triples.** -/
theorem projection_eq (hn : 12 ≤ n) (B C : Blocks 3 n) :
    projection 2 3 n B C = entryAt n (B.1 ∩ C.1).card := by
  obtain ⟨s, f, -⟩ := projection_basic hn
  set A := incidence 2 3 n with hA
  let W : Matrix (Blocks 3 n) (Blocks 3 n) ℝ := Matrix.of fun B C => entryAt n (B.1 ∩ C.1).card
  let Y : Matrix (Blocks 2 n) (Blocks 3 n) ℝ := Matrix.of fun a C => pairWeight n (a.1 ∩ C.1).card
  have h₁ : W * A = A := by
    ext B a; rw [Matrix.mul_apply]; exact sum_level hn B a
  have h₂ : A * Y = W := by
    ext B C; rw [Matrix.mul_apply]; exact sum_column hn B C
  have h₃ : Wᵀ = W := by
    ext B C; simp only [W, Matrix.transpose_apply, Matrix.of_apply, inter_comm]
  have h₄ : projection 2 3 n * W = W := by rw [← h₂, ← Matrix.mul_assoc, f]
  have h₅ : W * projection 2 3 n = projection 2 3 n := by
    rw [projection, ← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁]
  have h₆ : projection 2 3 n = W := by
    have := congrArg Matrix.transpose h₅
    rw [transpose_mul, h₃, s, h₄] at this
    exact this.symm
  rw [h₆]; rfl

/-- The common pairs of two triples. -/
theorem common_pairs (B C : Blocks 3 n) :
    ∑ a : Blocks 2 n, incidence 2 3 n B a * incidence 2 3 n C a =
      ((B.1 ∩ C.1).card.choose 2 : ℝ) := by
  simp only [incidence, Matrix.of_apply, ← ite_and, ite_mul, one_mul, zero_mul]
  rw [sum_blocks (q := 2) fun a => if a ⊆ B.1 ∧ a ⊆ C.1 then (1 : ℝ) else 0, sum_boole,
    ← card_powersetCard]
  congr 2
  ext a
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_inter_iff]
  exact and_comm

theorem card_inter_le (B C : Blocks 3 n) : (B.1 ∩ C.1).card ≤ 3 := by
  exact (card_le_card inter_subset_left).trans_eq B.2

theorem inter_eq_three {B C : Blocks 3 n} (h : (B.1 ∩ C.1).card = 3) : B = C := by
  have h₁ : B.1 ∩ C.1 = B.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h, B.2])
  have h₂ : B.1 ∩ C.1 = C.1 := eq_of_subset_of_card_le inter_subset_right (by rw [h, C.2])
  exact Subtype.ext (h₁.symm.trans h₂)

/-- Bounds on the four values, with `δ = 1 / (n - 2)`. -/
theorem level_bounds (hn : 12 ≤ n) {i : ℕ} (hi : i ≤ 3) :
    |entryAt n i| ≤ 3 * (1 / ((n : ℝ) - 2)) ∧
    |entryAt n i - 1 / ((n : ℝ) - 2) * (i.choose 2 : ℝ)| ≤ 4 * (1 / ((n : ℝ) - 2)) ^ 2 ∧
    |entryAt n i| ≤ entryAt n i + 4 / (((n : ℝ) - 2) * (n - 3)) * i := by
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ (n : ℝ) = m + 12 := ⟨n - 12, by linarith, by ring⟩
  have p₂ : (n : ℝ) - 2 = m + 10 := by rw [hm]; ring
  have p₃ : (n : ℝ) - 3 = m + 9 := by rw [hm]; ring
  have p₄ : (n : ℝ) - 4 = m + 8 := by rw [hm]; ring
  have p₅ : (n : ℝ) - 5 = m + 7 := by rw [hm]; ring
  interval_cases i
  · have e : entryAt n 0 = 6 / ((m + 10) * (m + 9) * (m + 8)) := by simp [entryAt, p₂, p₃, p₄]
    have h0 : 0 ≤ entryAt n 0 := by rw [e]; positivity
    rw [p₂, p₃]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg h0, e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf; nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3]
    · simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sub_zero]
      rw [abs_of_nonneg h0, e, one_div, inv_pow, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf; nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3]
    · rw [abs_of_nonneg h0]; simp
  · have e : entryAt n 1 = -(2 * (m + 7) / ((m + 10) * (m + 9) * (m + 8))) := by
      simp only [entryAt, p₂, p₃, p₄, p₅]; norm_num; ring
    have h0 : 0 ≤ 2 * (m + 7) / ((m + 10) * (m + 9) * (m + 8)) := by positivity
    have h1 : 2 * (m + 7) / ((m + 10) * (m + 9) * (m + 8)) ≤ 4 / (m + 10) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf; nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3]
    rw [p₂, p₃]
    refine ⟨?_, ?_, ?_⟩
    · rw [e, abs_neg, abs_of_nonneg h0]
      refine h1.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hm0 2]
    · rw [e, show Nat.choose 1 2 = 0 from rfl, Nat.cast_zero, mul_zero, sub_zero, abs_neg,
        abs_of_nonneg h0, one_div, inv_pow, ← div_eq_mul_inv]
      exact h1
    · rw [e, abs_neg, abs_of_nonneg h0]
      have h2 : 2 * (m + 7) / ((m + 10) * (m + 9) * (m + 8)) ≤ 2 / ((m + 10) * (m + 9)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        ring_nf; nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3]
      have : 4 / ((m + 10) * (m + 9)) * ((1 : ℕ) : ℝ) = 2 * (2 / ((m + 10) * (m + 9))) := by
        push_cast; ring
      rw [this]; linarith
  · have e : entryAt n 2 = (m + 7) / ((m + 10) * (m + 9)) := by simp [entryAt, p₂, p₃, p₅]
    have h0 : 0 ≤ entryAt n 2 := by rw [e]; positivity
    have h1 : 0 ≤ 4 / ((m + 10) * (m + 9)) * ((2 : ℕ) : ℝ) := by positivity
    rw [p₂, p₃]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg h0, e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hm0 2]
    · have : entryAt n 2 - 1 / (m + 10) * ((Nat.choose 2 2 : ℕ) : ℝ) = -(2 / ((m + 10) * (m + 9))) := by
        rw [e]; norm_num; field_simp; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity), one_div, inv_pow, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hm0 2]
    · rw [abs_of_nonneg h0]; linarith
  · have e : entryAt n 3 = 3 / (m + 10) := by simp [entryAt, p₂]
    have h0 : 0 ≤ entryAt n 3 := by rw [e]; positivity
    have h1 : 0 ≤ 4 / ((m + 10) * (m + 9)) * ((3 : ℕ) : ℝ) := by positivity
    rw [p₂, p₃]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg h0, e]; exact le_of_eq (by ring)
    · have : entryAt n 3 - 1 / (m + 10) * ((Nat.choose 3 2 : ℕ) : ℝ) = 0 := by
        rw [e, show Nat.choose 3 2 = 3 from rfl]; push_cast; ring
      rw [this, abs_zero]; positivity
    · rw [abs_of_nonneg h0]; linarith

/-- The number of triples which contain a point, in the form of a sum of intersections. -/
theorem sum_inter (hn : 12 ≤ n) (B : Blocks 3 n) :
    ∑ C : Blocks 3 n, ((B.1 ∩ C.1).card : ℝ) = 3 * ((n - 1).choose 2 : ℝ) := by
  have e : ∀ C : Blocks 3 n, ((B.1 ∩ C.1).card : ℝ) = ∑ x ∈ B.1, if {x} ⊆ C.1 then 1 else 0 := by
    intro C
    simp only [singleton_subset_iff]
    rw [sum_boole, filter_mem_eq_inter]
  simp only [e]
  rw [sum_comm]
  have h : ∀ x ∈ B.1, ∑ C : Blocks 3 n, (if {x} ⊆ C.1 then (1 : ℝ) else 0) = (n - 1).choose 2 := by
    intro x _
    rw [sum_blocks (q := 3) fun C => if {x} ⊆ C then (1 : ℝ) else 0, sum_boole,
      card_above {x} (by omega), card_singleton, ← Nat.choose_symm (by omega)]
    congr 2; omega
  rw [sum_congr rfl h, sum_const, B.2]; norm_num

theorem projection_line (hn : 12 ≤ n) (B : Blocks 3 n) : ∑ C, projection 2 3 n B C = 1 := by
  have h := (projection_basic hn).2.1
  have t : ∀ C : Blocks 3 n, ∑ a : Blocks 2 n, incidence 2 3 n C a = 3 := by
    intro C
    have := sum_pairs C fun _ => 1
    simpa [C.2] using this
  have h₁ : ∑ a, ∑ C, projection 2 3 n B C * incidence 2 3 n C a = 3 := by
    rw [← t B]
    exact sum_congr rfl fun a _ => by rw [← Matrix.mul_apply, h]
  rw [sum_comm] at h₁
  simp only [← mul_sum, t, ← sum_mul] at h₁
  linarith

/-- **The projection for triples is close to a multiple of `A Aᵀ`.** -/
theorem local_triples (hn : 12 ≤ n) :
    Local (fun B a => incidence 2 3 n B a) (fun B C => projection 2 3 n B C) (1 / ((n : ℝ) - 2)) := by
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, f, i⟩ := projection_basic hn
  have hd : (0 : ℝ) < n - 2 := by linarith
  refine ⟨by positivity, fun B a => ?_, fun B C => ?_, fun B => ?_, fun B C => ?_, fun B a => ?_,
    fun B C => ?_, fun B C => ?_, fun B => ?_, fun B => ?_, fun a => ?_, fun B C h => ?_, fun a b h => ?_⟩
  · simp only [incidence, Matrix.of_apply]; split_ifs <;> simp
  · conv_lhs => rw [← s]
    rfl
  · rw [projection_eq hn, inter_self, B.2]; simp [entryAt]; ring
  · rw [← Matrix.mul_apply, i]
  · rw [← Matrix.mul_apply, f]
  · rw [projection_eq hn]; exact (level_bounds hn (card_inter_le B C)).1
  · rw [projection_eq hn, common_pairs]; exact (level_bounds hn (card_inter_le B C)).2.1
  · calc ∑ C, |projection 2 3 n B C| ≤ ∑ C : Blocks 3 n, (projection 2 3 n B C +
          4 / (((n : ℝ) - 2) * (n - 3)) * (B.1 ∩ C.1).card) := sum_le_sum fun C _ => by
            rw [projection_eq hn]; exact (level_bounds hn (card_inter_le B C)).2.2
      _ = 1 + 4 / (((n : ℝ) - 2) * (n - 3)) * (3 * ((n - 1).choose 2 : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, projection_line hn, sum_inter hn]
      _ ≤ 1 + 4 / (((n : ℝ) - 2) * (n - 3)) * (3 * (((n : ℝ) - 1) * (n - 2) / 2)) := by
          rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ n)]
          norm_num
          rw [show (n : ℝ) - 1 - 1 = n - 2 by ring]
      _ = 1 + 6 * (n - 1) / ((n : ℝ) - 3) := by
          have h₂ : (n : ℝ) - 2 ≠ 0 := by linarith
          have h₃ : (n : ℝ) - 3 ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 9 := by
          have h₃ : (0 : ℝ) < n - 3 := by linarith
          have : 6 * (n - 1) / ((n : ℝ) - 3) ≤ 8 := by rw [div_le_iff₀ h₃]; linarith
          linarith
  · have := sum_pairs B fun _ => 1
    simpa [B.2] using this
  · have := sum_containing a fun _ => 1
    simp only [mul_one] at this
    rw [this, sum_const, card_compl, Fintype.card_fin, a.2, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega)]
    simp
  · rw [common_pairs]
    have h₁ : (B.1 ∩ C.1).card ≤ 2 := by
      have := card_inter_le B C
      by_contra h'
      exact h (inter_eq_three (by omega))
    exact_mod_cast (Nat.choose_le_choose 2 h₁)
  · have : ∑ B : Blocks 3 n, incidence 2 3 n B a * incidence 2 3 n B b =
        ((univ.filter fun B : Blocks 3 n => a.1 ⊆ B.1 ∧ b.1 ⊆ B.1).card : ℝ) := by
      simp only [incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole]
    rw [this]
    have h₁ : (univ.filter fun B : Blocks 3 n => a.1 ⊆ B.1 ∧ b.1 ⊆ B.1).card ≤ 1 := by
      refine card_le_one.mpr fun B hB C hC => ?_
      have hB := (mem_filter.mp hB).2
      have hC := (mem_filter.mp hC).2
      have h₂ : 2 < (a.1 ∪ b.1).card := by
        by_contra h'
        have e₁ := eq_of_subset_of_card_le (subset_union_left (s₁ := a.1) (s₂ := b.1)) (by
          rw [a.2]; omega)
        have e₂ := eq_of_subset_of_card_le (subset_union_right (s₁ := a.1) (s₂ := b.1)) (by
          rw [b.2]; omega)
        exact h (Subtype.ext (e₁.trans e₂.symm))
      have u : ∀ D : Blocks 3 n, a.1 ⊆ D.1 ∧ b.1 ⊆ D.1 → a.1 ∪ b.1 = D.1 := fun D hD =>
        eq_of_subset_of_card_le (union_subset hD.1 hD.2) (by rw [D.2]; omega)
      exact Subtype.ext ((u B hB).symm.trans (u C hC))
    exact_mod_cast h₁

/-- The third powers of the entries on the triples which contain a given pair. -/
theorem above_cubes (hn : 12 ≤ n) (B : Blocks 3 n) (a : Blocks 2 n) (h : incidence 2 3 n B a = 1) :
    ∑ C, incidence 2 3 n C a * projection 2 3 n B C ^ 3 =
      entryAt n 3 ^ 3 + ((n : ℝ) - 3) * entryAt n 2 ^ 3 := by
  have hs : a.1 ⊆ B.1 := by
    by_contra h'
    simp [incidence, h'] at h
  simp only [projection_eq hn]
  rw [sum_containing a fun C => entryAt n (B.1 ∩ C).card ^ 3]
  have hj : (B.1 ∩ a.1).card = 2 := by rw [inter_eq_right.mpr hs, a.2]
  have e₁ : ∀ x ∈ a.1ᶜ, entryAt n (B.1 ∩ insert x a.1).card ^ 3 =
      if x ∈ B.1 then entryAt n 3 ^ 3 else entryAt n 2 ^ 3 := by
    intro x hx
    split_ifs with h
    · rw [inter_insert_of_mem h, card_insert_of_notMem fun h' =>
        mem_compl.mp hx (mem_inter.mp h').2, hj]
    · rw [inter_insert_of_notMem h, hj]
  have c₁ : (a.1ᶜ.filter (· ∈ B.1)).card = 1 := by
    have : a.1ᶜ.filter (· ∈ B.1) = B.1 \ a.1 := by
      ext x; simp only [mem_filter, mem_compl, mem_sdiff]; exact and_comm
    rw [this, card_sdiff_of_subset hs, B.2, a.2]
  have c₂ : (a.1ᶜ.filter (· ∉ B.1)).card = n - 3 := by
    have h := card_filter_add_card_filter_not (s := a.1ᶜ) (· ∈ B.1)
    rw [c₁, card_compl, Fintype.card_fin, a.2] at h
    omega
  rw [sum_congr rfl e₁, sum_ite, sum_const, sum_const, c₁, c₂, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  norm_num

end

end DesignCount
