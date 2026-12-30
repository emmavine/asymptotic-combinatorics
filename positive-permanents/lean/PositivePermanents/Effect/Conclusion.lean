module

public import PositivePermanents.Effect.Minimum

@[expose] public section

/-! The even-order minimum in odd dimension, with an error vanishing at zero noise. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Noise Filter Real
open scoped Topology

namespace Effect

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

def benchmark (d n : ℕ) (ρ : ℝ) : ℝ :=
  if d = 3 then exp (-(ρ^2 + (1-ρ^2)/n)/2) else 1

def FineMinimum (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Even n →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      |minimumValue d n δ - (1-(1-δ)^n)*benchmark d n (1-δ)| ≤
        C*(1-(1-δ)^n)/√((n:ℝ)^(d-2))

theorem fine (hd : 3 ≤ d) (ho : Odd d) : FineMinimum d := by
  obtain ⟨C,hC,N,hN,h⟩ := profiles hd
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn he δ hδ hδ'
  have hn' : 0 < n := by omega
  have hd' : 0 < d := by omega
  obtain ⟨hq,hq'⟩ := endpoint hδ hδ' n
  let ρ := 1-δ
  have hρ := sub_nonneg.mpr hδ'
  have hr := sub_le_self (1:ℝ) hδ
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    apply le_csInf (values_nonempty d hn' hδ')
    rintro _ ⟨W,hW,rfl⟩
    obtain ⟨w,hw,rfl⟩ := recover hd' hn' hδ' hW
    have hc : benchmark d n ρ ≤ multiplier (mix w ρ) := by
      unfold benchmark multiplier
      split
      · rw [density_mix hd' hn' hw]
        exact exp_le_exp.mpr (by linarith [mul_le_of_le_one_right (sq_nonneg ρ) (hw.density_le_one hd' hn')])
      exact le_rfl
    have hx := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq')
    have hh := (abs_le.mp (h n hn w hw ρ hρ hr).1).1
    unfold ρ at *
    linarith only [hh,hx,mul_nonneg hq (nonnegative hw)]
  · obtain ⟨w,hw,ha,hz⟩ := Cyclic.vanishing ho hn' he
    have hc : multiplier (mix w ρ) = benchmark d n ρ := by
      simp only [multiplier,benchmark,density_mix hd' hn' hw,ha,mul_one]
    have hx := (abs_le.mp (h n hn w hw ρ hρ hr).1).2
    rw [hz,mul_zero,sub_zero,hc] at hx
    have hv := mix_admissible hn' hw hδ hδ'
    have hu := csInf_le (values_bdd d n δ) ⟨_,hv,rfl⟩
    unfold minimumValue
    unfold ρ at hx
    linarith only [hu,hx]

end Effect

end

end PositivePermanents
