module

public import PerfectCovers.Full.PairedError

@[expose] public section

/-! Integration of the signed comparison using a distinguished triple. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

variable {β D : ℝ} {a u : Point n}

def twinWeight (w : Array3 n) (v : I → Box n) := if paired v then probWord w v else 0

def twinError (j : ℕ) (β D : ℝ) :=
  budgetFactor j * ((1+(j:ℝ))^j * (144*β^2 + 4*(j:ℝ)*D))

theorem twin_mass (hw : Polystochastic w) (hs : SmallScale n (Fintype.card I) β) :
    (n:ℝ)^Fintype.card I * ∑ v : I → Box n, twinWeight w v ≤ (1+(Fintype.card I:ℝ))^Fintype.card I := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hs.size
  have hh := paired_moment hw hs.order zero_lt_one (g := fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [mul_one] using (hw.prob_total hs.order).le) i
  simpa only [mul_one, twinWeight] using hh

theorem twin_penalty (hw : Polystochastic w) (hs : SmallScale n (Fintype.card I) β)
    (hD : 0 < D) (he : ∑ v, probability w v * penalty a v ≤ D) :
    (n:ℝ)^Fintype.card I * (∑ v : I → Box n, twinWeight w v * ∑ i, penalty a (v i)) ≤
      (Fintype.card I:ℝ) * ((1+(Fintype.card I:ℝ))^Fintype.card I * D) := by
  have hh (i : I) := paired_moment hw hs.order hD (penalty_nonneg a) he i
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [twinWeight,ite_mul,zero_mul]

theorem twin_sum (hw : Polystochastic w) (hs : SmallScale n (Fintype.card I) β)
    (hD : 0 < D) (he : ∑ v, probability w v * penalty a v ≤ D) :
    (n:ℝ)^Fintype.card I * (∑ v : I → Box n, twinWeight w v *
      (budgetFactor (Fintype.card I) * (144*β^2 + 4 * ∑ i, penalty a (v i)))) ≤
        twinError (Fintype.card I) β D := by
  let j := Fintype.card I
  have h1 := mul_le_mul_of_nonneg_left (twin_mass hw hs) (by positivity : 0 ≤ 144*β^2)
  have h2 := mul_le_mul_of_nonneg_left (twin_penalty hw hs hD he) (by norm_num : (0:ℝ) ≤ 4)
  have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (budgetFactor_pos j).le
  have hsplit (v : I → Box n) : twinWeight w v * (budgetFactor j *
      (144*β^2 + 4 * ∑ i, penalty a (v i))) =
      budgetFactor j * ((144*β^2) * twinWeight w v + 4 * (twinWeight w v * ∑ i, penalty a (v i))) := by
    ring
  change (n:ℝ)^j * (∑ v : I → Box n, twinWeight w v *
    (budgetFactor j * (144*β^2 + 4 * ∑ i, penalty a (v i)))) ≤ twinError j β D
  simp only [hsplit,← mul_sum,sum_add_distrib]
  unfold twinError
  unfold j at *
  convert hh using 1 <;> ring

end Full

end

end PerfectCovers
