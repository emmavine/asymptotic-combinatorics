module

public import SpectralFactors.Flow.Crossing

@[expose] public section

/-! Boundary slack for the weighted incidence count. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {J : Edges V} {U A S e : Finset V} {z β : ℝ}

def weight (A : Finset V) (z : ℝ) (x : V) : ℝ :=
  if x ∈ A then z else 1 - z

def rate (J : Edges V) (A : Finset V) (z : ℝ) (x : V) : ℝ :=
  deg J x * weight A z x

lemma weight_ge (hz : β ≤ z) (hz' : z ≤ 1 - β) (A : Finset V) (x : V) :
    β ≤ weight A z x := by
  unfold weight
  split
  · exact hz
  linarith

lemma edge_total (hs : Simple J) (hA : cut J A = J) (he : e ∈ J) (z : ℝ) :
    (∑ x ∈ e, weight A z x) = 1 := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := crossing_pair hs hA he
  rw [link,sum_pair hxy]
  simp [weight,hx,hy]

lemma rate_sum (J : Edges V) (S A : Finset V) (z : ℝ) :
    (∑ x ∈ S, rate J A z x) = ∑ e ∈ J, ∑ x ∈ e ∩ S, weight A z x := by
  simpa only [sum_const,nsmul_eq_mul,rate,deg] using
    inc_sum J S (fun x _ => weight A z x)

lemma rate_total (hs : Simple J) (hu : Carried J U) (hA : cut J A = J) (z : ℝ) :
    (∑ x ∈ U, rate J A z x) = J.card := by
  rw [rate_sum]
  have h (e) (he : e ∈ J) : (∑ x ∈ e ∩ U, weight A z x) = 1 := by
    rw [inter_eq_left.mpr (hu _ he), edge_total hs hA he]
  rw [sum_congr rfl h]
  simp

lemma edge_slack (hs : Simple J) (hA : cut J A = J) (he : e ∈ J)
    (hβ : 0 ≤ β) (hz : β ≤ z) (hz' : z ≤ 1 - β) (S : Finset V) :
    (if e ⊆ S then (1 : ℝ) else 0) + (if (e ∩ S).card = 1 then β else 0) ≤
      ∑ x ∈ e ∩ S, weight A z x := by
  by_cases h : e ⊆ S
  · simp [h,inter_eq_left.mpr h,hs e he,edge_total hs hA he]
  rw [if_neg h,zero_add]
  split
  · rename_i hcard
    obtain ⟨x,hx⟩ := card_eq_one.mp hcard
    rw [hx,sum_singleton]
    exact weight_ge hz hz' _ _
  exact sum_nonneg fun x _ => hβ.trans (weight_ge hz hz' A x)

lemma rate_slack (hs : Simple J) (hA : cut J A = J)
    (hβ : 0 ≤ β) (hz : β ≤ z) (hz' : z ≤ 1 - β) (S : Finset V) :
    ((induced J S).card : ℝ) + β * (cut J S).card ≤ ∑ x ∈ S, rate J A z x := by
  rw [rate_sum]
  have h := sum_le_sum (s := J) fun e he => edge_slack hs hA he hβ hz hz' S
  rw [sum_add_distrib,← sum_filter,← sum_filter] at h
  simpa only [sum_const,nsmul_eq_mul,mul_one,mul_comm _ β,induced,cut] using h
end

end SpectralFactors.Flow
