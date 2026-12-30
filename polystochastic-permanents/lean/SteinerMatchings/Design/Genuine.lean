module

public import SteinerMatchings.Design.Fiber

@[expose] public section

/-! Proper marginals of the law on genuine ordered blocks. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function

variable {d n k h : ℕ} {E : System n}

variable {r : ℕ}

theorem filter_extensions (e : Fin r ↪ Fin d) (y : Word r n) :
    (univ.filter (fun x : Word d n => x ∘ e = y)).filter Injective = extensions e y := by
  ext x
  simp [and_comm]

/-- Summing the completed density over the injective part of a proper fiber
gives its unweighted cardinality, since all repeated words have weight one. -/
theorem extension_mass (hn : d ≤ n) (hE : IsDesign d E) (hr : r < d)
    (e : Fin r ↪ Fin d) (y : Word r n) :
    ∑ x ∈ extensions e y, Laws.completion d E x = ((extensions e y).card : ℝ) := by
  have hc : (univ.image e).card < (univ : Finset (Fin d)).card := by
    rw [card_image_of_injective _ e.injective, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    exact hr
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hc
  have hu (x : Word d n) (t : Fin n) : update x i t ∘ e = x ∘ e := by
    funext j
    exact update_of_ne (show e j ≠ i from fun h => hi (mem_image.mpr ⟨j, mem_univ j, h⟩)) _ _
  let S := univ.filter (fun x : Word d n => x ∘ e = y)
  have he : ∑ x ∈ S, (Laws.completion d E x - 1) = 0 := by
    have hh := (completion_balanced hn hE).ignore i (fun x => if x ∘ e = y then 1 else 0)
      (fun x t => by rw [hu])
    simp only [mul_ite, mul_one, mul_zero] at hh
    unfold S
    rw [sum_sub_distrib, sub_eq_zero, sum_filter, sum_filter]
    exact hh
  have hzero (x : Word d n) (_ : x ∈ S) (hx : Laws.completion d E x - 1 ≠ 0) : Injective x := by
    by_contra hi'
    exact hx (by rw [Laws.completion, if_neg hi', sub_self])
  rw [← sum_filter_of_ne (p := Injective) hzero] at he
  unfold S at he
  rw [filter_extensions, sum_sub_distrib, sub_eq_zero, sum_const, nsmul_eq_mul, mul_one] at he
  exact he

theorem genuine_marginal (hn : d ≤ n) (hE : IsDesign d E) (hr : r < d)
    (e : Fin r ↪ Fin d) (y : Word r n) (hy : Injective y) :
    ∑ x ∈ univ.filter (fun x : Word d n => x ∘ e = y), Laws.genuine d E x =
      1 / (n.descFactorial r : ℝ) := by
  have hd' : (n.descFactorial d : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  have hr' : (n.descFactorial r : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.descFactorial_pos.mpr (hr.le.trans hn)).ne'
  unfold Laws.genuine
  rw [← sum_filter, filter_extensions, ← sum_div, extension_mass hn hE hr,
    div_eq_div_iff hd' hr', one_mul, mul_comm]
  exact_mod_cast extension_count e hy

theorem genuine_total (hd : 0 < d) (hn : d ≤ n) (hE : IsDesign d E) :
    ∑ x, Laws.genuine d E x = 1 := by
  let e : Fin 0 ↪ Fin d := Embedding.ofIsEmpty
  let y : Word 0 n := Fin.elim0
  have he (x : Word d n) : x ∘ e = y := Subsingleton.elim _ _
  simpa [he] using
    genuine_marginal hn hE hd e y (injective_of_subsingleton y)

theorem genuine_law (hd : 0 < d) (hn : d ≤ n) (hE : IsDesign d E) :
    DistinctLaw (Laws.genuine d E) := by
  constructor
  · intro x
    unfold Laws.genuine
    split
    · exact div_nonneg (completion_nonneg d E x) (Nat.cast_nonneg _)
    · exact le_rfl
  · exact genuine_total hd hn hE
  · intro x hx
    rw [Laws.genuine, if_neg hx]
  · intro r hr e y hy
    exact genuine_marginal hn hE hr e y hy

end

end SteinerMatchings.Design
