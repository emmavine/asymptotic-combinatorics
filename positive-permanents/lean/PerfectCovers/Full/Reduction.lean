module

public import PerfectCovers.Statement
public import NearTransversals.ChoiceParameters

@[expose] public section

/-! Separating the local estimate from the selection of representatives. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry NearTransversals.Reveal Filter

namespace Full

variable {n j : ℕ} {u : Point n} {w : Array3 n} {p : Parameters}

def phase (w : Array3 n) (u : Point n) : ℂ :=
  (Real.exp (-(1:ℝ)/2) : ℂ) * ((‖form w u‖ : ℂ)^n * Z u)

def Selected (w : Array3 n) (ε : ℝ) (u : Point n) : Prop :=
  Peak w ε u ∧ (u = center n ∨ ZeroMeans u)

def LocalEstimate (p : Parameters) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ L : Square n, IsLatin L →
    ∀ u, Selected (graph L) p.ε u → ‖part (graph L) n p.α u - phase (graph L) u‖ ≤ δ

def GlobalEstimate (p : Parameters) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ L : Square n, IsLatin L →
    (∃ A, Representatives (graph L) p.ε AllBlocks A) ∧
    ∀ A, Representatives (graph L) p.ε AllBlocks A →
      ∃ B : Finset (Point n), B.card ≤ 3*n ∧ (∀ u ∈ B, Selected (graph L) p.ε u) ∧
        stationarySum (graph L) A = stationarySum (graph L) B ∧
        ‖((count L n : ℝ) / latinFactor n n : ℝ) - ∑ u ∈ B, part (graph L) n p.α u‖ ≤ δ

theorem assemble_estimates {ε₀ : ℝ} (h₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ p : Parameters, p.ε = ε ∧ LocalEstimate p ∧ GlobalEstimate p) :
    FullFormula := by
  refine ⟨ε₀,h₀,?_⟩
  intro ε he he' δ hd
  obtain ⟨q,rfl,hq,hr⟩ := h ε he he'
  have ht : 0 < δ/4 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((eventually_ge_atTop (1:ℕ)).and (hq (δ/4) ht)).and (hr (δ/4) ht))
  refine ⟨N,(hN N le_rfl).1.1,?_⟩
  intro n hn L hL
  obtain ⟨⟨hn',hs⟩,hg⟩ := hN n hn
  obtain ⟨hex,hb⟩ := hg L hL
  refine ⟨hex,?_⟩
  intro A hA
  obtain ⟨B,hc,hB,heq,he'⟩ := hb A hA
  rw [heq, stationarySum, mul_sum]
  have hu : (B.card:ℝ) ≤ 3*n := by exact_mod_cast hc
  have hn'' : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ u ∈ B, part (graph L) n q.α u) _).trans ?_
  rw [← sum_sub_distrib]
  have hb' := norm_sum_le_of_le B (fun u hu => hs L hL u (hB u hu))
  rw [sum_const, nsmul_eq_mul] at hb'
  refine (add_le_add he' hb').trans ?_
  nlinarith

end Full

end

end PerfectCovers
