module

public import SteinerMatchings.Local.Summation
public import SteinerMatchings.Scalar.Conclusion

@[expose] public section

/-! Uniform estimates with the cutoff chosen before the requested accuracy. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows Budget

namespace Local

theorem estimates (d : ℕ) (hd : 4 ≤ d) : Sectors.LocalEstimates d := by
  obtain ⟨r,rfl⟩ : ∃ r, d=r+2 := ⟨d-2,by omega⟩
  have hr : 2 ≤ r := by omega
  intro R
  obtain ⟨α,t,B,hα,hα',ht,ht',hb,hu,hf⟩ :=
    Scalar.parameters (r+2) R (price r R) hd (price_one r R)
  refine ⟨α,t,hα,hα',ht,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := summation hu hf hα hr hb he
  refine ⟨max (max (r+2) (4*R)) N,by omega,?_⟩
  intro n hn E hE w D hD k h hk hh
  have hn' : r+2 ≤ n := by omega
  have hp : 0 < n := by omega
  have hw : Laws.Balanced w := Design.balanced hd hn' hE
  have hs : Laws.Symmetric w := Design.symmetric hd hn' hE
  have hc : Exposure.Repetition w := by
    intro x hx
    simp [w,Laws.completion,hx]
  constructor
  · have hv : Peak w (1/4) (Laws.center n) :=
      center_peak hw hs hp (by omega) (by norm_num)
    have hg : Setting w (Laws.center n) D R k h 0 t :=
      ⟨⟨hr,hp,hw,hs,hc,hv⟩,hD,by omega,by omega,by
        rw [value,center_eval hw hp (by omega),Complex.one_re]; linarith,
        hk,Or.inl ⟨rfl,rfl⟩⟩
    exact Local.center hg (by omega) hN
  · intro v hv hz
    have hu' : Peak w (1/4) v := ⟨hv.unit,by linarith [hv.high],hv.real,hv.stationary⟩
    have hd' : Matrices.Data w v := ⟨hr,hp,hw,hs,hc,hu'⟩
    constructor
    · intro ha
      have hg : Setting w v D R k h h t :=
        ⟨hd',hD,by omega,by omega,by linarith [hv.high],hk,Or.inr ⟨rfl,hz,Or.inl ha⟩⟩
      exact Local.broad hg (by omega) hN ha
    · intro hD' hh'
      have hg : Setting w v D R k h 2 t :=
        ⟨hd',hD,by omega,by omega,by linarith [hv.high],hk,
          Or.inr ⟨hh'.symm,hz,Or.inr ⟨hh',hD'⟩⟩⟩
      exact Local.boundary hg (by omega) hN

end Local

end

end SteinerMatchings
