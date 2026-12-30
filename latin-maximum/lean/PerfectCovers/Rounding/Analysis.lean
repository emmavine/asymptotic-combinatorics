module

public import PerfectCovers.Rounding.Spins
public import PerfectCovers.Rounding.Nearby

@[expose] public section

/-! The numerical margins put all the analytic input into the finite rounding assumptions. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

theorem cardinal_margin (hn : 0 < n) (hd : 0 < δ) (hed : ε ≤ δ/16)
    (hs : SeparationFacts (graph L) ε AllBlocks) (den : Dense L δ K ε A) :
    A.card < 2*(Stability.keep L A K).card := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := hs.2.1 A den.reps
  have h : (A.card:ℝ) < 2*(Stability.keep L A K).card := by
    linarith only [ht,den.size,mul_pos hd hn',mul_le_mul_of_nonneg_right hed hn'.le]
  exact_mod_cast h

theorem analysis_step : AnalysisStep := by
  intro n L A K δ ε hn hL hd hk hed hec hp hr hs den
  have hkn : K ≤ n/4 := by linarith
  refine ⟨by positivity,hp,cardinal_margin hn hd hed hs den,
    filter_subset _ _,?_,?_,?_,?_⟩
  · intro b hb
    exact spin_good hn hL hkn (Stability.keep_peak hn den.reps hb)
  · intro b hb
    exact (spin_near hn hL hkn (Stability.keep_peak hn den.reps hb)).mono (by linarith)
  · intro u hu v hv R hR h
    exact separate den.reps hs hec hu hv hR h
  intro R hR he w hw
  have he' : R/n ≤ ε := (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)).trans hr
  exact nearby hn hL den.reps hs hR he' hw

end

end PerfectCovers.Half.Round
