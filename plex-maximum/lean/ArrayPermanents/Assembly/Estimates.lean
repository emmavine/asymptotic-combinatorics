module

public import ArrayPermanents.Coefficients.Main
public import ArrayPermanents.Cubic.Local
public import ArrayPermanents.Radial.Conclusion
public import ArrayPermanents.Tails.Statement
public import ArrayPermanents.Consequences.Near

@[expose] public section

/-! Choice of a common width and transfer of the local bounds to a finite cover. -/

namespace ArrayPermanents.Assembly

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Bundles Caps Multi

variable {d n k q : ℕ} {w : Weights d n} {u : Bundle d n}
  {A : Finset (Bundle d n)} {α ε δ t C R : ℝ}


structure Bounds (w : Weights d n) (A : Finset (Bundle d n)) (α ε C R δ : ℝ) : Prop where
  dim : 4 ≤ d
  size : 0 < n
  valid : Polystochastic w
  width : Width α ε
  cover : Cover w ε A
  center : ∀ k ≤ n, ‖sector w k ⌊α*n⌋₊ (origin d n) - 1 - (correction w k:ℂ)‖ ≤
    C / (n:ℝ)^(d-2)
  outside : ∀ u ∈ A, u ≠ origin d n →
    ‖sector w n ⌊α*n⌋₊ u - weight w (lift u)‖ ≤ δ ∧
    (∀ k < n, ‖sector w k ⌊α*n⌋₊ u‖ ≤ R / Real.sqrt ((n:ℝ)^d)) ∧
    (∀ k, k+2 ≤ n → ‖sector w k ⌊α*n⌋₊ u‖ ≤ R / (n:ℝ)^d)
  total : ∀ k ≤ n, ‖(normalized w k:ℂ) - ∑ u ∈ A, sector w k ⌊α*n⌋₊ u‖ ≤ 1 / (n:ℝ)^d

def Uniform (d : ℕ) : Prop :=
  ∃ α ε C R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < R ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → ∃ A, Bounds w A α ε C R δ

theorem data (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (g : Width α ε) (ha : Cover w ε A) (hu : u ∈ A) (hx : u ≠ origin d n) :
    Layers.Data w u ∧ Charges.loss w u ≤ ε := by
  have hd' : 3 ≤ d := by omega
  have hv := ha.good _ hu
  have h := hv.peak (by omega) hn
  refine ⟨⟨hd,hw,⟨h.on,by linarith [h.high,g.small,g.thin],h.real,h.stationary⟩,
    hv.frame hw hn hd' g.tiny,?_⟩,?_⟩
  · intro i
    rw [lift_sum hn,centered h hw hn hd' g.tiny (ha.apart _ ha.center _ hu hx.symm),mul_zero]
  rw [Charges.loss,level_lift (by omega) hn]
  linarith [h.high]

theorem Bounds.count (h : Bounds w A α ε C R δ) : A.card ≤ 2*n :=
  h.cover.size h.valid h.size (by have := h.dim; omega) h.width.tiny

theorem uniform_at (hd : 4 ≤ d) (g : Width α ε) (he : ε ≤ t) (hx : Extraction d)
    (hc : Central d α) (ho : Tails.OffCenter d α t) : Uniform d := by
  have hd' : 3 ≤ d := by omega
  obtain ⟨M,hM,hl⟩ := Radial.localization hd' g d
  obtain ⟨C,hC,K,hK,hc⟩ := hc
  obtain ⟨R,hR,ho⟩ := ho
  refine ⟨α,ε,C,R,g.pos,hC,hR,?_⟩
  intro δ hδ
  obtain ⟨L,hL,ho'⟩ := ho δ hδ
  refine ⟨M+K+L,by omega,?_⟩
  intro n hn w hw
  have hn' : 0 < n := by omega
  obtain ⟨A,hA⟩ := Bundles.cover hw hn' hd' g.tiny
  refine ⟨A,hd,hn',hw,g,hA,hc n (by omega) w hw,?_,?_⟩
  · intro u hu hb
    obtain ⟨hu',hr⟩ := data hd hn' hw g hA hu hb
    exact ho' n (by omega) w u hu' (hr.trans he)
  intro k hk
  rw [← hx n hn' w k hk,decompose]
  exact hl n (by omega) w hw A hA k hk

theorem uniform (hd : 4 ≤ d) (h : Tails.LocalBound d) : Uniform d := by
  obtain ⟨hx,a,ha,hc⟩ := Coefficients.identities hd
  obtain ⟨b,t,hb,ht,ho⟩ := h
  let α := min a (min b (1/100))
  let ε := min t (α/1000000)
  have hp : 0 < α := by unfold α; positivity
  have hg : Width α ε := ⟨hp,(min_le_right _ _).trans (min_le_right _ _),
    by unfold ε; positivity,min_le_right _ _⟩
  exact uniform_at hd hg (min_le_left _ _) hx (hc α hp (min_le_left _ _))
    (ho α hp ((min_le_right _ _).trans (min_le_left _ _)))

end

end ArrayPermanents.Assembly
