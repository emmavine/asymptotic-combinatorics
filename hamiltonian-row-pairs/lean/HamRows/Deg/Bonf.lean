module

public import HamRows.Pois.Main

/-!
# Bonferroni's inequalities for a product

`bonf`: for numbers `V a` in `[0, 1]`, the partial sums of the expansion of `∏ (1 - V a)` are alternately larger and smaller than the
product, and the error is at most the first omitted term.
-/

@[expose] public section

namespace HamRows.Deg

open Finset
open scoped Classical

noncomputable section

variable {ι : Type*}

/-- The elementary symmetric sums. -/
def es (s : Finset ι) (V : ι → ℝ) (l : ℕ) : ℝ := ∑ A ∈ s.powersetCard l, ∏ a ∈ A, V a

theorem es_zero (s : Finset ι) (V : ι → ℝ) : es s V 0 = 1 := by simp [es]

theorem es_empty (V : ι → ℝ) (l : ℕ) : es ∅ V (l + 1) = 0 := by
  unfold es; rw [powersetCard_eq_empty.2 (by simp), sum_empty]

theorem es_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (V : ι → ℝ) (l : ℕ) :
    es (insert a s) V (l + 1) = es s V (l + 1) + V a * es s V l := by
  unfold es
  rw [powersetCard_succ_insert ha, sum_union, mul_sum]
  · congr 1
    rw [sum_image fun A hA B hB e => ?_]
    · refine sum_congr rfl fun A hA => ?_
      exact prod_insert fun q => ha ((mem_powersetCard.1 hA).1 q)
    · have h1 : a ∉ A := fun q => ha ((mem_powersetCard.1 hA).1 q)
      have h2 : a ∉ B := fun q => ha ((mem_powersetCard.1 hB).1 q)
      rw [← erase_insert h1, ← erase_insert h2, e]
  · refine disjoint_left.2 fun A hA hB => ?_
    obtain ⟨B, -, rfl⟩ := mem_image.1 hB
    exact ha ((mem_powersetCard.1 hA).1 (mem_insert_self a B))

theorem es_nonneg {s : Finset ι} {V : ι → ℝ} (h : ∀ a ∈ s, 0 ≤ V a) (l : ℕ) : 0 ≤ es s V l :=
  sum_nonneg fun A hA => prod_nonneg fun a ha => h a ((mem_powersetCard.1 hA).1 ha)

theorem es_le {s : Finset ι} {V : ι → ℝ} {v : ℝ} (h : ∀ a ∈ s, 0 ≤ V a) (hv : ∀ a ∈ s, V a ≤ v) (l : ℕ) :
    es s V l ≤ s.card.choose l * v ^ l := by
  unfold es
  refine (sum_le_sum fun A hA => (?_ : _ ≤ v ^ l)).trans (le_of_eq (by rw [sum_const, card_powersetCard, nsmul_eq_mul]))
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hA
  rw [← h2, ← prod_const]
  exact prod_le_prod₀ (fun a ha => h a (h1 ha)) fun a ha => hv a (h1 ha)

/-- The remainder. -/
def rem (s : Finset ι) (V : ι → ℝ) (L : ℕ) : ℝ := ∏ a ∈ s, (1 - V a) - ∑ l ∈ range L, (-1) ^ l * es s V l

theorem rem_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (V : ι → ℝ) (L : ℕ) :
    rem (insert a s) V (L + 1) = rem s V (L + 1) - V a * rem s V L := by
  unfold rem
  rw [prod_insert ha, sum_range_succ', sum_range_succ', es_zero, es_zero]
  simp only [es_insert ha]
  have : ∑ l ∈ range L, (-1 : ℝ) ^ (l + 1) * (es s V (l + 1) + V a * es s V l) =
      ∑ l ∈ range L, (-1 : ℝ) ^ (l + 1) * es s V (l + 1) - V a * ∑ l ∈ range L, (-1) ^ l * es s V l := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by rw [pow_succ]; ring
  rw [this]; ring

theorem bonf {s : Finset ι} {V : ι → ℝ} (h0 : ∀ a ∈ s, 0 ≤ V a) (h1 : ∀ a ∈ s, V a ≤ 1) (L : ℕ) :
    0 ≤ (-1) ^ L * rem s V L ∧ (-1) ^ L * rem s V L ≤ es s V L := by
  induction s using Finset.induction_on generalizing L with
  | empty =>
    rcases L with _ | L
    · simp [rem, es]
    · have : rem (∅ : Finset ι) V (L + 1) = 0 := by
        unfold rem
        rw [sum_range_succ', prod_empty, es_zero, sum_eq_zero fun l _ => by rw [es_empty, mul_zero]]; simp
      rw [this, es_empty]; simp
  | insert a s ha ih =>
    have h0' : ∀ b ∈ s, 0 ≤ V b := fun b hb => h0 b (mem_insert_of_mem hb)
    have h1' : ∀ b ∈ s, V b ≤ 1 := fun b hb => h1 b (mem_insert_of_mem hb)
    rcases L with _ | L
    · unfold rem
      rw [range_zero, sum_empty, es_zero, pow_zero, one_mul, sub_zero]
      exact ⟨prod_nonneg fun b hb => by linarith [h1 b hb], prod_le_one₀ (fun b hb => by linarith [h1 b hb]) fun b hb => by linarith [h0 b hb]⟩
    · rw [rem_insert ha, es_insert ha]
      have i1 := ih h0' h1' (L + 1)
      have i2 := ih h0' h1' L
      have v0 := h0 a (mem_insert_self a s)
      have e : (-1 : ℝ) ^ (L + 1) * (rem s V (L + 1) - V a * rem s V L) = (-1) ^ (L + 1) * rem s V (L + 1) + V a * ((-1) ^ L * rem s V L) := by
        rw [pow_succ]; ring
      rw [e]
      have a1 := mul_nonneg v0 i2.1
      have a2 := mul_le_mul_of_nonneg_left i2.2 v0
      constructor <;> linarith [i1.1, i1.2]

theorem abs_rem_le {s : Finset ι} {V : ι → ℝ} (h0 : ∀ a ∈ s, 0 ≤ V a) (h1 : ∀ a ∈ s, V a ≤ 1) (L : ℕ) : |rem s V L| ≤ es s V L := by
  have b := bonf h0 h1 L
  have e : |rem s V L| = |(-1) ^ L * rem s V L| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [e, abs_of_nonneg b.1]; exact b.2

end

end HamRows.Deg
