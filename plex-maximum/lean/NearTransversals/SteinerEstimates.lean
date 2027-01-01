module

public import NearTransversals.SingleMixed
public import NearTransversals.SingleConstant
public import NearTransversals.SingleLocalization
public import NearTransversals.MatchExtraction
public import NearTransversals.LatinRefined

@[expose] public section

/-! The triple-system estimate and a common uniform statement for both counting problems. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The additive estimate after removing the factorial factor. -/
theorem steiner_refined : OneBlock.Refined := by
  obtain ⟨s,p,hp⟩ := compatible_parameters
  obtain ⟨N,hN⟩ := OneBlock.localization p
  have hq : AdmissibleParameters s (p.later N) := ⟨hp.fits,hp.main,hp.mixed⟩
  exact OneBlock.of_sectors (p.later N) (OneBlock.separation _) (OneBlock.extraction _) hN
    (OneBlock.constant hq) (OneBlock.mixed hq)

/-- All matching sizes strictly below the integer maximum. -/
theorem steiner_estimate : SteinerEstimate := steiner_refined.relative

/-- The threshold and the error constant are shared by the two families. -/
theorem refined_estimate : RefinedEstimate := by
  obtain ⟨C,hC,N,hN,hL⟩ := latin_refined
  obtain ⟨D,_,M,_,hS⟩ := steiner_refined
  refine ⟨max C D,hC.trans_le (le_max_left _ _),max N M,hN.trans (le_max_left _ _),?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  constructor
  · intro L hl k hk
    exact (hL n hn₁ L hl k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (refined_nonneg _ _)) (latinFactor_pos hk).le)
  · intro E he k hk
    exact (hS n hn₂ E he k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (refined_nonneg _ _)) (OneBlock.factor_pos hk).le)

theorem simultaneous_errors {n h : ℕ} {C x main factor : ℝ} (hC : 0 < C) (hn : 1 ≤ n)
    (hf : 0 < factor) (hl : factor ≤ 2*main)
    (he : |x - main| ≤ C * refinedRate n h * factor) :
    RelativeEstimate (2*C) n x main ∧ |x - main| ≤ 2*C * refinedRate n h * factor := by
  constructor
  · have hb := mul_le_mul_of_nonneg_left (refined_le hn h) hC.le
    rw [mul_one_div] at hb
    exact he.trans ((mul_le_mul hb hl hf.le (by positivity)).trans_eq (by ring))
  · exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (refined_nonneg _ _)) hf.le)

/-- Both relative estimates, including the sharper normalized errors, with one constant. -/
theorem theorem_one :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (∀ L : Square n, IsLatin L → ∀ k < n,
        RelativeEstimate C n (count L k) (latinMain n k) ∧
        |(count L k:ℝ) - latinMain n k| ≤ C * refinedRate n (3*(n-k)) * latinFactor n k) ∧
      (∀ E : Finset (Finset (Fin n)), IsSteiner E → ∀ k < n/3,
        RelativeEstimate C n (matchingCount E k) (steinerMain n k) ∧
        |(matchingCount E k:ℝ) - steinerMain n k| ≤
          C * refinedRate n (n-3*k) * steinerFactor n k) := by
  obtain ⟨C,hC,N,hN,H⟩ := refined_estimate
  refine ⟨2*C,by positivity,N,hN,?_⟩
  intro n hn
  obtain ⟨hL,hS⟩ := H n hn
  constructor
  · intro L hl k hk
    refine simultaneous_errors hC (hN.trans hn) (latinFactor_pos hk) ?_ (hL L hl k hk)
    rw [← graph_main (hN.trans hn) L,weightedMain_eq,mul_left_comm]
    exact le_mul_of_one_le_right (latinFactor_pos hk).le
      (by linarith [(graph_polystochastic hl).leading_lower hk])
  · intro E he k hk
    refine simultaneous_errors hC (hN.trans hn) (OneBlock.factor_pos hk) ?_ (hS E he k hk)
    change steinerFactor n k ≤ 2 * (steinerFactor n k * OneBlock.main n k)
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (OneBlock.factor_pos hk).le (by linarith [OneBlock.main_one hk])

end

end NearTransversals
