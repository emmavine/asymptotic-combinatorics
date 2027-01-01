module

public import SpectralFactors.Graph.Boundary
public import SpectralFactors.Skeleton

@[expose] public section

/-! The centered indicator of a cut and its boundary. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Gap

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V]

lemma sum_sides {R : Type*} [AddCommMonoid R] (S : Finset V) (f : V → R) :
    (∑ x, f x) = (∑ x ∈ S, f x) + ∑ x ∈ univ \ S, f x :=
  by rw [add_comm, sum_sdiff (subset_univ _)]

def step (S : Finset V) (s t : ℝ) (x : V) : ℝ := if x ∈ S then t else -s

lemma step_sum (S : Finset V) {s t : ℝ} (hs : s = S.card)
    (ht : t = (univ \ S).card) : (∑ x, step S s t x) = 0 := by
  rw [sum_sides S]
  have h₁ : ∀ x ∈ S, step S s t x = t := fun _ hx => if_pos hx
  have h₂ : ∀ x ∈ univ \ S, step S s t x = -s :=
    fun _ hx => if_neg (mem_sdiff.mp hx).2
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← hs, ← ht]
  ring

lemma step_sq (S : Finset V) {s t : ℝ} (hs : s = S.card)
    (ht : t = (univ \ S).card) :
    (∑ x, step S s t x ^ 2) = s * t * (s + t) := by
  rw [sum_sides S]
  have h₁ : ∀ x ∈ S, step S s t x ^ 2 = t ^ 2 :=
    fun _ hx => by simp [step, hx]
  have h₂ : ∀ x ∈ univ \ S, step S s t x ^ 2 = s ^ 2 :=
    fun _ hx => by simp [step, (mem_sdiff.mp hx).2]
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← hs, ← ht]
  ring

lemma step_vertex (h : Simple G) (x : V) (S : Finset V) (s t : ℝ) :
    (∑ y ∈ nbr G x, (step S s t x ^ 2 - step S s t x * step S s t y)) =
      (if x ∈ S then t else s) * (s + t) * (deg (cut G S) x : ℝ) := by
  by_cases hx : x ∈ S
  · rw [if_pos hx, deg_cut_in h hx]
    have eq (y : V) : step S s t x ^ 2 - step S s t x * step S s t y =
        if y ∉ S then t * (s + t) else 0 := by
      by_cases hy : y ∈ S <;> simp [step,hx,hy] <;> ring
    simp_rw [eq]
    have hf : (nbr G x).filter (· ∉ S) = nbr G x \ S := by ext; simp
    rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_comm]
  · rw [if_neg hx, deg_cut_out h hx]
    have eq (y : V) : step S s t x ^ 2 - step S s t x * step S s t y =
        if y ∈ S then s * (s + t) else 0 := by
      by_cases hy : y ∈ S <;> simp [step,hx,hy] <;> ring
    simp_rw [eq]
    have hf : (nbr G x).filter (· ∈ S) = nbr G x ∩ S := by ext; simp
    rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_comm]

lemma step_energy (h : Simple G) (S : Finset V) (s t : ℝ) :
    (∑ x, ∑ y ∈ nbr G x, (step S s t x ^ 2 - step S s t x * step S s t y)) =
      (s + t)^2 * (cut G S).card := by
  simp_rw [step_vertex h]
  rw [sum_sides S]
  have ha (x) (hx : x ∈ S) : (if x ∈ S then t else s) * (s+t) * (deg (cut G S) x : ℝ) =
      t * (s+t) * (deg (cut G S) x : ℝ) := by rw [if_pos hx]
  have hb (x) (hx : x ∈ univ \ S) : (if x ∈ S then t else s) * (s+t) * (deg (cut G S) x : ℝ) =
      s * (s+t) * (deg (cut G S) x : ℝ) := by rw [if_neg (mem_sdiff.mp hx).2]
  have ht := sum_cut_deg G (univ \ S)
  rw [cut_sdiff h (carried_univ G)] at ht
  rw [sum_congr rfl ha, sum_congr rfl hb, ← mul_sum, ← mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_cut_deg, ht]
  ring

theorem spectral : SpectralStep := by
  intro W _ _ H d u h hr hu hg
  rw [expands_small h (carried_univ H)]
  intro A hA hsmall
  let s : ℝ := A.card
  let t : ℝ := (univ \ A).card
  have hn : 0 < s+t := by
    have hc := card_sdiff_add_card_eq_card hA
    rw [add_comm]
    unfold t s
    rw [← Nat.cast_add, hc, card_univ]
    positivity
  have hs : s ≤ t := Nat.cast_le.mpr hsmall
  have hq := hg (step A s t) (step_sum A rfl rfl)
  have he := step_energy h A s t
  have hdeg (x : W) : (∑ _y ∈ nbr H x, step A s t x ^ 2) =
      (d : ℝ) * step A s t x ^ 2 := by rw [sum_const, nsmul_eq_mul, card_nbr h, hr x]
  simp_rw [sum_sub_distrib, hdeg] at he
  rw [← mul_sum, step_sq A (s:=s) (t:=t) rfl rfl] at he
  rw [step_sq A (s:=s) (t:=t) rfl rfl] at hq
  have hb : u * d * s * t ≤ (s+t) * ((cut H A).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [he,hq]
  change u * (d : ℝ) / 2 * s ≤ _
  apply le_of_mul_le_mul_right _ hn
  have hw : 0 ≤ u * d * s := by unfold s; positivity
  linarith only [hb, mul_le_mul_of_nonneg_left hs hw]

end Gap

end

end SpectralFactors
