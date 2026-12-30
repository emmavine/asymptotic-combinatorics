module

public import SteinerMatchings.Design.Family
public import NearTransversals.PushLaw

@[expose] public section

/-! Summing over free letters, row orders and block orders. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function

variable {d n k h : ℕ} {E : System n}

variable {D : Finset (Fin n)}

/-- All orders of a genuine row have the same weight. -/
theorem row_mass (hE : IsDesign d E) {B : Finset (Fin n)} (hB : B ∈ E) :
    Reveal.push (Laws.completion d E) unordered B =
      (d.factorial : ℝ) * ((n + 1 - d : ℕ) : ℝ) := by
  let S := univ.filter (fun x : Word d n => unordered x = B)
  have hc : S.card = d.factorial := ordering_count B (hE.1 _ hB)
  have he (x : Word d n) (hx : x ∈ S) :
      Laws.completion d E x = ((n + 1 - d : ℕ) : ℝ) := by
    have hu : unordered x = B := (mem_filter.mp hx).2
    have hi := (unordered_card x).mp (by rw [hu, hE.1 _ hB])
    unfold unordered at hu
    have hm : univ.image x ∈ E := hu.symm ▸ hB
    rw [Laws.completion, if_pos hi, if_pos hm]
  rw [Reveal.push, ← sum_filter, sum_congr rfl he, sum_const, hc, nsmul_eq_mul]

theorem ordered_mass (hE : IsDesign d E) (D : Finset (Fin n)) (k : ℕ) :
    (∑ A : Fin k → Finset (Fin n) with unordered A ∈ matchings E D k,
      ∏ t, Reveal.push (Laws.completion d E) unordered (A t)) =
      (k.factorial : ℝ) * ((count E D k : ℝ) *
        ((d.factorial : ℝ) * ((n + 1 - d : ℕ) : ℝ))^k) := by
  let μ : Finset (Fin n) → ℝ := Reveal.push (Laws.completion d E) unordered
  have hc (M) (hM : M ∈ matchings E D k) : M.card = k :=
    (mem_matchings.mp hM).1.2
  have he (M) (hM : M ∈ matchings E D k) :
      ∏ B ∈ M, μ B = ((d.factorial : ℝ) * ((n + 1 - d : ℕ) : ℝ))^k := by
    have ht (B) (hB : B ∈ M) : μ B = (d.factorial : ℝ) * ((n + 1 - d : ℕ) : ℝ) :=
      row_mass hE ((mem_matchings.mp hM).1.1 hB)
    rw [prod_congr rfl ht, prod_const, hc M hM]
  rw [ordering_sum μ _ hc, sum_congr rfl he, sum_const, nsmul_eq_mul, count]

theorem block_mass (hE : IsDesign d E) (D : Finset (Fin n)) (k : ℕ) :
    (∑ v : Fin k → Word d n,
      if family v ∈ matchings E D k then ∏ i, Laws.completion d E (v i) else 0) =
      (k.factorial : ℝ) * ((count E D k : ℝ) *
        ((d.factorial : ℝ) * ((n + 1 - d : ℕ) : ℝ))^k) := by
  let pick (A : Fin k → Finset (Fin n)) :=
    if unordered A ∈ matchings E D k then (1 : ℝ) else 0
  have hh := Reveal.prod_push (Ω' := fun _ : Fin k => Word d n)
    (fun _ => Laws.completion d E) (fun _ => unordered) pick
  simp only [Reveal.mass, pick, mul_ite, mul_one, mul_zero] at hh
  rw [← ordered_mass hE D k, sum_filter, hh]
  rfl

theorem fill_mass (hd : 0 < d) (hE : IsDesign d E) (hk : d * k + h + D.card = n)
    (v : Fin k → Word d n) :
    (∑ u : Word h n, retained (Laws.completion d E) D v u) =
      (h.factorial : ℝ) *
        (if family v ∈ matchings E D k then ∏ i, Laws.completion d E (v i) else 0) := by
  by_cases hv : family v ∈ matchings E D k
  · have ha := available_of_family hE hv
    have hc := free_card hk ha
    rw [if_pos hv]
    simp only [retained, joint_iff hk ha]
    rw [← sum_filter, sum_const, ordering_count _ hc, nsmul_eq_mul]
  · rw [if_neg hv, mul_zero]
    apply sum_eq_zero
    intro u _
    unfold retained
    split_ifs with he
    · by_contra hp
      exact hv (family_of_available hd hp (available_of_joint hk he))
    · rfl

theorem counted (hd : 0 < d) (hE : IsDesign d E) (D : Finset (Fin n))
    (hk : d * k + h + D.card = n) : Counted d E D k h := by
  unfold Counted mass
  simp only [fill_mass hd hE hk, ← mul_sum, block_mass hE]

end

end SteinerMatchings.Design
