module

public import SpectralFactors.Asymptotic.Statement
public import SpectralFactors.Far.Final
public import SpectralFactors.Upper.Final

@[expose] public section

/-! Choose the threshold before introducing the graph and its vertex set. -/

namespace SpectralFactors.Asymptotic

open Finset Real
open scoped Classical

noncomputable section

def Threshold : Prop :=
  ∀ {a b : ℝ}, 0 < a → a ≤ 1/100000 → 2*a ≤ b →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Window d a b

def Combine : Prop :=
  FiniteExistence → FiniteLower →
  ∀ {a b c K : ℝ} {d₀ : ℕ}, 0 < a → a ≤ 1/100000 → 0 < K →
    LowerStep False b b c K d₀ → UpperStep (1/2) 32 1 →
    ∀ d ≥ d₀, Window d a b →
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d →
      Expands G univ ((d:ℝ)^(-a)*d/2) → CountBound G d (min (a/2) c) (33+K)

lemma Window.expand {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {a b : ℝ}
    (w : Window d a b) (h : Expands G univ ((d:ℝ)^(-a)*d/2)) :
    Expands G univ (Scale.unit ⌈(d:ℝ)^a⌉₊*d/2) :=
  h.weaken (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right w.high (Nat.cast_nonneg d)) (by norm_num))

theorem existence_from (t : Threshold) (he : FiniteExistence) : BoundaryExistence := by
  obtain ⟨d₀,hd₀⟩ := t (a:=1/100000) (b:=1) (by norm_num) le_rfl (by norm_num)
  refine ⟨1/100000,by norm_num,d₀,?_⟩
  intro d hd V _ _ hv G hs hr hx
  have w := hd₀ d hd
  exact he w.large V hv G hs hr (w.expand hx)

theorem counting_from (t : Threshold) (h : Combine)
    (he : FiniteExistence) (hl : FiniteLower) : BoundaryCounting := by
  obtain ⟨b,hb,c,K,hc,hK,d₀,hf⟩ := Far.lowerBound (existence_from t he)
  let a := min (1/100000) (b/2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/100000 := min_le_left _ _
  have hab : 2*a ≤ b := by linarith only [show a ≤ b/2 from min_le_right _ _]
  obtain ⟨d₁,hd₁⟩ := t ha ha' hab
  refine ⟨a,min (a/2) c,33+K,ha,by positivity,by positivity,max d₀ d₁,?_⟩
  intro d hd
  exact h he hl ha ha' hK hf Upper.explicitBound d ((le_max_left _ _).trans hd)
    (hd₁ d ((le_max_right _ _).trans hd))
end

end SpectralFactors.Asymptotic
