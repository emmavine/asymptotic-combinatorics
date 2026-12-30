module

public import SteinerMatchings.Directions.Packing

@[expose] public section

/-! All high values lie close to the finite set of axes. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}
open NearTransversals.Geometry (gap gap_sq gap_nonneg triangle)

variable {ξ : ℝ} {w : Table d n} {S : Finset (Vec (Fin n))}

def axes (S : Finset (Vec (Fin n))) := insert (Laws.center n) S

theorem Net.size_nat (hS : Net w ε S) (h : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d)
    (g : Accuracy ε b ξ) : S.card ≤ 2*n := by
  have hh := hS.size h hn hd g
  have he := hh.trans (mul_le_mul_of_nonneg_right (show 1+ξ ≤ 2 by linarith [g.bound])
    (Nat.cast_nonneg _))
  exact_mod_cast he

theorem Net.add (hS : Net w ε S) (hv : Peak w ε v)
    (ha : ∀ u ∈ axes S, ‖herm u v‖ ≤ 1/2) : Net w ε (insert v S) where
  good x hx := by
    rcases mem_insert.mp hx with rfl | hx
    · exact hv
    · exact hS.good _ hx
  apart x hx y hy hne := by
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact False.elim (hne rfl)
    · rw [herm_swap,Complex.norm_conj]
      exact ha _ (mem_insert_of_mem hy')
    · exact ha _ (mem_insert_of_mem hx')
    · exact hS.apart _ hx' _ hy' hne
  away x hx := by
    rcases mem_insert.mp hx with rfl | hx
    · exact ha _ (mem_insert_self _ _)
    · exact hS.away _ hx

theorem Net.center_out (hS : Net w ε S) (hn : 0 < n) : Laws.center n ∉ S := by
  intro hc
  have h := hS.away _ hc
  rw [herm_self,Laws.center_energy hn,Complex.ofReal_one,norm_one] at h
  norm_num at h

theorem maximal_net (h : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d)
    (g : Accuracy ε b ξ) :
    ∃ S, Net w ε S ∧ ∀ v, Peak w ε v → ∃ u ∈ axes S, 1/2 < ‖herm u v‖ := by
  let R := (range (2*n+1)).filter (fun j => ∃ A, Net w ε A ∧ A.card = j)
  have he : Net w ε ∅ := by constructor <;> simp
  have hh : R.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),∅,he,rfl⟩⟩
  obtain ⟨S,hS,hc⟩ := (mem_filter.mp (max'_mem R hh)).2
  refine ⟨S,hS,?_⟩
  intro v hv
  by_contra! hno
  have ha := hS.add hv hno
  have hr : (insert v S).card ∈ R := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ.mpr (ha.size_nat h hn hd g)),_,ha,rfl⟩
  have hv' : v ∉ S := by
    intro hm
    have hu := hno v (mem_insert_of_mem hm)
    rw [herm_self,hv.unit,Complex.ofReal_one,norm_one] at hu
    norm_num at hu
  have hu : (insert v S).card ≤ R.max' hh := le_max' R _ hr
  rw [card_insert_of_notMem hv',hc] at hu
  omega

theorem overlap_triangle (hx : energy u = 1) (hy : energy v = 1) (hz : energy z = 1)
    (ha : 1-b ≤ ‖herm z v‖) (hc : 1-b ≤ ‖herm u v‖) :
    1-4*b ≤ ‖herm u z‖ := by
  rw [herm_swap,Complex.norm_conj] at ha
  have hu := triangle hx hy hz
  have he := pow_le_pow_left₀ (gap_nonneg _) hu 2
  have hv := sq_nonneg (gap ‖herm u v‖ - gap ‖herm v z‖)
  rw [gap_sq (unit_inner hx hz)] at he
  have h₁ := gap_sq (unit_inner hx hy)
  have h₂ := gap_sq (unit_inner hy hz)
  nlinarith only [h₁,h₂,he,hv,ha,hc]

structure Cover (w : Table d n) (ε b : ℝ) (S : Finset (Vec (Fin n))) : Prop
    extends Net w ε S where
  locate : ∀ z, energy z = 1 → 1-ε ≤ ‖Laws.form w z‖ → ∃ u ∈ axes S, 1-4*b ≤ ‖herm u z‖

theorem Net.axis (hS : Net w ε S) (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 3 ≤ d) (he : 0 ≤ ε) (hu : u ∈ axes S) : Peak w ε u := by
  rcases mem_insert.mp hu with rfl | hu
  · exact center_peak h hs hn (by omega) he
  · exact hS.good _ hu

theorem cover (h : Laws.Balanced w) (hs : Laws.Symmetric w) (hn : 0 < n) (hd : 3 ≤ d)
    (g : Accuracy ε b ξ) : ∃ S, Cover w ε b S := by
  obtain ⟨S,hS,hm⟩ := maximal_net h hn hd g
  refine ⟨S,hS,?_⟩
  intro z hz he
  obtain ⟨v,hv,hzv⟩ := capture h hs hn hd hz he (by linarith [g.small]) g.split g.thin
  obtain ⟨u,hu,huv⟩ := hm v hv
  have hp := hS.axis h hs hn hd g.positive.le hu
  have hc := (split_overlap h hn hd hp.unit hv.unit hp.high_abs hv.high_abs g.split).2 huv.le
  exact ⟨u,hu,overlap_triangle hp.unit hv.unit hz hzv hc⟩

end Directions

end

end SteinerMatchings
