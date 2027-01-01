module

public import BlockLaws.Residues.Quantitative
public import BlockLaws.Residues.Bounds
public import BlockLaws.Residues.Transfer

@[expose] public section

/-!
# Critical modulus and the transition profile for Latin blocks

The local theorem implies a quantitative estimate simultaneously for
all orders beyond a threshold and all moduli. The two public asymptotic
conclusions follow without any assumption on convergence of proportions.
-/

namespace BlockLaws.Residues

open Comparison Real

noncomputable section

theorem combine_errors {n l x M B E w T : ℝ} (hn : 0 < n) (hl : 0 ≤ l)
    (hx : 0 < x) (hM : 0 ≤ M) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (h₁ : E ≤ B/x) (h₂ : n*T ≤ B/x) (h₃ : w ≤ 1 + M * (l/n)^2) :
    E * w + l*T ≤ B * (2+M) * (1+(l/n)^2) / x := by
  have ha : l * T ≤ l/n * (B/x) :=
    calc
      _ = l/n * (n*T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hb : 1 + M * (l/n)^2 + l/n ≤ (2+M)*(1+(l/n)^2) := by
    nlinarith [sq_nonneg (l/n-1),sq_nonneg (l/n)]
  calc
    _ ≤ (B/x) * (1 + M * (l/n)^2) + l/n * (B/x) :=
      add_le_add (mul_le_mul h₁ h₃ hw (by positivity)) ha
    _ = (B/x) * (1 + M * (l/n)^2 + l/n) := by ring
    _ ≤ (B/x) * ((2+M)*(1+(l/n)^2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- All moduli are covered, including those larger than the order.
The lower bound at the integer part of the mean has no growing
modulus factor in the error. -/
theorem quantitative (h : LocalLaw) : Quantitative := by
  intro η hη
  obtain ⟨C,c,hC,hc,N,_,he⟩ := scalar_law h
  obtain ⟨N',hN'⟩ := exists_nat_gt ((1/η)^160)
  let B := budget η C c
  let M := oscillation η
  let K := B * (2 + M) + M
  have hB : 0 < B := budget_pos hη hC hc
  have hM : 0 ≤ M := oscillation_nn η
  have hK : 0 < K := by unfold K; positivity
  have hK₁ : B * (2+M) ≤ K := le_add_of_nonneg_right hM
  have hK₂ : M ≤ K := le_add_of_nonneg_left (by positivity)
  have hK₃ : 2*B ≤ K := by nlinarith
  refine ⟨K,hK,max 2 (max N N'),le_max_left _ _,?_⟩
  intro n hn Q s t u hQ hs ht hu l hl
  obtain ⟨hn₂,hn₃,hn₄⟩ := (show 2 ≤ n ∧ N ≤ n ∧ N' ≤ n by
    simpa only [max_le_iff] using hn)
  have hn' : 0 < n := by omega
  have hx := scale_pos hn'
  have hx' : 1/η ≤ scale n := scale_cut (by positivity)
    (hN'.le.trans (Nat.cast_le.mpr hn₄))
  have hs' := hs.valid hη hn' hx'
  have ht' := ht.valid hη hn' hx'
  have hu' := hu.valid hη hn' hx'
  have hp := likelihood_law hn' hs' ht' hu'
  have hloc := he n hn₃ Q s t u hQ hs' ht' hu'
  obtain ⟨hv,hv'⟩ := variance_bounds hs ht hu hη hn' hx'
  let W := width n (variance n s t u)
  let A := W / (l:ℝ)^2
  have hw : 0 < W := by
    have := lt_of_lt_of_le (by positivity : 0 < η^6) hv
    unfold W width
    positivity
  have ha : 0 < A := by unfold A; positivity
  have hr := (correction_bound hn₂).1
  have ha' : A/2 ≤ correction n * A := by
    exact (by linarith : A/2 ≤ A).trans (le_mul_of_one_le_left ha.le hr)
  have hy : 0 < correction n * A := lt_of_lt_of_le (by positivity) ha'
  have hθ : theta (A/2) 0 ≤ 1 + M * ((l:ℝ)/n)^2 :=
    (peak_upper (by positivity)).trans (add_le_add_right
      (fourier_bound hn' hl hη hv le_rfl) _)
  have he' : 0 ≤ C / scale n ^ 21 := by positivity
  obtain ⟨he₁,he₂,he₃⟩ := error_bounds hn₂ hη hv hC hc
  refine ⟨fun a => ?_,fun a => ?_,?_⟩
  · rw [residue_eq,profile_eq]
    refine (corrected_error hp hw he' (by positivity) hr hloc hl a).trans ?_
    have hb := combine_errors (by positivity : 0 < (n:ℝ)) (Nat.cast_nonneg l)
      (by positivity : 0 < scale n^21) hM hB.le (theta_zero_nn _) he₁ he₃ hθ
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK₁ (by positivity)) (by positivity))
  · rw [profile_eq]
    exact (theta_error hy _).trans ((fourier_bound hn' hl hη hv ha').trans
      (mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _)))
  · rw [residue_eq]
    refine le_trans ?_ (class_at_mean hp hw he' hloc hl)
    have hb : 2 * (π/W + C / scale n^21 + broader (scale n^7)) ≤ K / scale n^21 := by
      refine (mul_le_mul_of_nonneg_left he₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hK₃ (by positivity)
    exact sub_le_sub (add_le_add_right (peak_bound hn' hl hv') _) hb

/-- Uniform real Fourier series for every modulus at most B times the order. -/
theorem transition (h : LocalLaw) : Transition := transition_of_estimate (quantitative h)

/-- The uniform relative error tends to zero precisely when l/n tends to zero. -/
theorem threshold (h : LocalLaw) : CriticalModulus := critical_of_estimate (quantitative h)

end
end BlockLaws.Residues
