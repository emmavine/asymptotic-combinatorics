module

public import SteinerMaxima.Limit.Uniform
public import SteinerMaxima.SectorLaw
public import SteinerMaxima.Kernels.Input

@[expose] public section

/-! Both kinds of sector for every design, uniformly in the peak threshold. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

theorem sectors (kernel : KernelExpansion) : SectorLaw := by
  refine ⟨cap,cap,2*big,cap_pos,cap_small,cap_pos,mul_pos (by norm_num) big_pos,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := simultaneous cap_pos he
  obtain ⟨M,hM⟩ := exists_nat_ge ((10:ℝ)^510)
  refine ⟨max N (max 10 M),?_⟩
  intro n hn d hd hd' E hE ε hε hε' H hH k hk
  let w := Laws.completion d E
  let loss (v : Vec (Fin n)) := 1-Directions.value w v
  have hn' : 10 ≤ n := by omega
  have hl : (10:ℝ)^510 ≤ n := hM.trans (by exact_mod_cast (show M ≤ n by omega))
  have hε'' : ε ≤ 1/10^100 := hε'.trans (by norm_num [cap])
  have extract (v : Vec (Fin n)) (hv : Directions.Peak w ε v)
      (hm : Laws.linear v = 0 ∨ v = Laws.center n) :
      ∃ t : Table n, Decay.Range n d k H.card cap (loss v) ∧
        Regular (Directions.scaled v) t (loss v) ∧
        (Laws.linear v = 0 → Profile (Directions.scaled v) t (loss v)
          (d.choose 2) (Series.bonus d)) ∧
        Sectors.sector w H k 0 cap v =
          total (Directions.scaled v) t (loss v) H k ⌊cap*n⌋₊ := by
    obtain ⟨t,hr,hp,hz,hf⟩ := kernel n hn' d hd hd' E hE ε hε hε'' v hv hm
    have hu : loss v ≤ cap := by unfold loss; linarith only [hv.high,hε']
    refine ⟨t,⟨hl,hd,hd',hk,hH,cap_pos,le_rfl,hr.control.pos,hu⟩,hr,hp,?_⟩
    refine Spectrum.sector_eq (by omega) hv.unit hr.centered hd hz ?_ hk cap
    intro z
    rw [show 1-loss v = Directions.value w v by simp [loss]]
    exact hf z
  constructor
  · intro v hv hm
    obtain ⟨t,p,hr,_,h⟩ := extract v hv (.inr hm)
    rw [h]
    exact (p.total_bound hr).trans (mul_le_of_le_one_right
      (mul_nonneg (by norm_num) big_pos.le) p.damp)
  · intro v hv hm
    obtain ⟨t,p,_,hp,h⟩ := extract v hv (.inl hm)
    rw [h]
    have hx := hN d hd hd' n (by omega) p (hp hm)
    rw [scale,show 1-loss v = Directions.value w v by simp [loss]] at hx
    exact hx

end Limit

end

end SteinerMaxima
