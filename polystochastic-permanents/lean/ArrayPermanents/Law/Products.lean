module

public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Uniform product averages over any proper subset of parts. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

variable {d n : ℕ} {w : Weights d n}

theorem uniform_product {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (hn : 0 < n)
    (s : Finset (Fin d)) (f : Fin d → Fin n → 𝕜) :
    (∑ x : Cell d n, ∏ i ∈ s, f i (x i)) / (n:𝕜)^d =
      ∏ i ∈ s, ((∑ t, f i t)/(n:𝕜)) := by
  let g (i : Fin d) (t : Fin n) := if i ∈ s then f i t else 1
  have he (x : Cell d n) : (∏ i ∈ s, f i (x i)) = ∏ i, g i (x i) := by
    simp [g,← prod_filter]
  have hr (i : Fin d) :
      (∑ t, g i t) / (n:𝕜) = if i ∈ s then (∑ t, f i t) / (n:𝕜) else 1 := by
    by_cases h : i ∈ s
    · simp [g,h]
    · simp [g,h,hn.ne']
  simp only [he,← Fintype.prod_sum]
  calc
    _ = ∏ i, (∑ t, g i t) / (n:𝕜) := by rw [prod_div_distrib]; simp
    _ = _ := by simp [hr,← prod_filter]

theorem Polystochastic.prod_real (h : Polystochastic w) (hn : 0 < n)
    {s : Finset (Fin d)} (hs : s ≠ univ) (f : Fin d → Fin n → ℝ) :
    (∑ x, prob w x * ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, ((∑ t, f i t)/(n:ℝ)) := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h'
    exact hs (eq_univ_of_forall h')
  rw [h.ignore hn i (fun x => ∏ j ∈ s, f j (x j)), uniform_product hn s f]
  intro x t
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i by
    rintro rfl; exact hi hj)]

theorem Polystochastic.one_real (h : Polystochastic w) (hd : 2 ≤ d) (hn : 0 < n)
    (i : Fin d) (f : Fin n → ℝ) :
    (∑ x, prob w x * f (x i)) = (∑ t, f t)/(n:ℝ) := by
  have hi : ({i} : Finset (Fin d)) ≠ univ := by
    intro he
    have := congrArg card he
    simp at this
    omega
  simpa only [prod_singleton] using h.prod_real hn hi (fun _ => f)

theorem Polystochastic.prod_complex (h : Polystochastic w) (hn : 0 < n)
    {s : Finset (Fin d)} (hs : s ≠ univ) (f : Fin d → Fin n → ℂ) :
    (∑ x, (prob w x:ℂ) * ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, ((∑ t, f i t)/(n:ℂ)) := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h'
    exact hs (eq_univ_of_forall h')
  rw [h.proper hn i (fun x => ∏ j ∈ s, f j (x j)), uniform_product hn s f]
  intro x t
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i by
    rintro rfl; exact hi hj)]

theorem Polystochastic.one_complex (h : Polystochastic w) (hd : 2 ≤ d) (hn : 0 < n)
    (i : Fin d) (f : Fin n → ℂ) :
    (∑ x, (prob w x:ℂ) * f (x i)) = (∑ t, f t)/(n:ℂ) := by
  have hi : ({i} : Finset (Fin d)) ≠ univ := by
    intro he
    have := congrArg card he
    simp at this
    omega
  simpa only [prod_singleton] using h.prod_complex hn hi (fun _ => f)

end

end ArrayPermanents
