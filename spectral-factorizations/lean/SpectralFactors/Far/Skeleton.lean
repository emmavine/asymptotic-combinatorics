module

public import SpectralFactors.Far.Statement

@[expose] public section

/-! Reduction to a parameter choice, a threshold and a scalar estimate. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

def Arithmetic : Prop :=
  ∀ {d : ℕ} {x v : ℝ}, Scale d x v → ∃ D s : ℕ, Plan d D s x v

def Threshold : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∃ b : ℝ, 0 < b ∧
  ∀ s₀ : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀,
    let x := (d:ℝ)^b
    Scale d x ((d:ℝ)^(-c)) ∧ s₀ ≤ x ∧ x^8 ≤ (d:ℝ)^a

def Transfer : Prop :=
  ∀ {d D s n k : ℕ} {x v : ℝ}, Scale d x v → Plan d D s x v → 0 < n →
    exp ((n:ℝ)*D/2 * (log D - 2 - v)) ≤ k *
      exp ((n:ℝ)*d/2 * (1/((d:ℝ)+1) + 16*(1/x^500)*log ((d:ℝ)+1))) →
    log d - 2 - 5*(1/x) ≤ log k / ((n:ℝ)*d/2)

def Residual : Prop :=
  ∀ {d D s : ℕ} {x v a : ℝ}, Scale d x v → Plan d D s x v →
    0 < a → x^8 ≤ (d:ℝ)^a → (s:ℝ)^(-a)*s/2 ≤ s/x^4/2

theorem assemble (hp : Arithmetic) (ht : Threshold) (hc : Transfer) (hr : Residual) :
    Claim := by
  rintro ⟨a,ha,s₀,hfin⟩
  obtain ⟨c,hc₀,d₁,hn⟩ := Nibble.lowerBound
  obtain ⟨b,hb,hb'⟩ := ht a c ha hc₀
  obtain ⟨d₀,hd₀⟩ := hb' s₀
  refine ⟨b,hb,b,5,hb,by norm_num,max d₀ d₁,?_⟩
  intro d hd V _ _ hev G hs hg he hfar
  let x := (d:ℝ)^b
  let v := (d:ℝ)^(-c)
  obtain ⟨h,hsize,hscale⟩ := hd₀ d ((le_max_left _ _).trans hd)
  obtain ⟨D,s,q⟩ := hp h
  obtain ⟨θ,L,Q,a₁,ε,z,hbase,hweak⟩ := q.base
  have inv : (d:ℝ)^(-b) = 1/x := by rw [Real.rpow_neg (Nat.cast_nonneg d),one_div]
  have hnot : ¬Near G (1/x) := by simpa [Branch,inv] using hfar
  rw [inv] at he
  obtain ⟨R,hR,hsR,hx⟩ := Reserve.select hbase hs hg hev he hnot
  have hdeg : Regular (G \ R) D := by
    intro y
    have hh := deg_sdiff hR y
    rw [hg y,hsR y] at hh
    have := q.split
    omega
  have hpart := hn d ((le_max_right _ _).trans hd) D q.half
    (by have := q.split; omega) V G (G \ R) hs hg sdiff_subset hdeg
  have hs₀ : s₀ ≤ s := Nat.cast_le.mp (hsize.trans q.large)
  have he' : Repair.Finish V s (s/x^4/2) := by
    intro H hH hreg hE
    exact hfin s hs₀ V hev H hH hreg (hE.weaken (hr h q ha hscale))
  obtain ⟨ε',L',t,Q',h',δ,η,M,hrepair⟩ := q.supply
  have hcmp := Repair.comparison hrepair hs hg hR hsR (hx.weaken hweak) hev he'
  unfold lower rate
  rw [inv]
  exact hc h q Fintype.card_pos (hpart.trans hcmp)
end

end SpectralFactors.Far
