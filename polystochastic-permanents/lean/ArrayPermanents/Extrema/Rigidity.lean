module

public import ArrayPermanents.Extrema.MarkLaw
public import ArrayPermanents.Extrema.Orders

@[expose] public section

/-! Consequences of a majority atom, including the obstruction at exceptional orders. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {ε δ D C : ℝ} {E : Finset (Coord d n)} {m B : ℕ}

structure Control (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n))
    (m : ℕ) (D ε : ℝ) : Prop where
  degree : 3 ≤ d
  size : 100 ≤ n
  valid : Polystochastic w
  fibres : NearlyRegular a m D
  ordinary : ∀ p ∉ E, rate w a p ≤ 1/200
  pos : 0 < ε
  small : ε ≤ 1/10000
  vertices : E.card / (n:ℝ) ≤ ε
  pairs : E.card*((E.card + 3 : ℝ)/n) ≤ ε
  marks : (1+(D+2*E.card))*(D+2*E.card)/n ≤ ε
  order : 4*(D+2*E.card) < (n:ℝ)

theorem Control.admissible (h : Control w a E 1 D ε) (hl : 1/2+2*ε ≤ law w a E) :
    ¬ exceptional d n := by
  have hd := h.degree
  have hn := h.size
  have he := h.pos
  have he' := h.small
  obtain ⟨μ,hs⟩ := shifts_exist hd (by omega) h.valid (by linarith) hl
  have ho (p : Coord d n) (hp : p ∉ E) : rate w (corrected a μ) p ≤ 1/100 := by
    have hh := hs.rate_le hd (by omega) h.valid p
    rw [hs.fixed_miss hp] at hh
    linarith [h.ordinary p hp,h.vertices]
  have hu (p : Coord d n) : rate w (corrected a μ) p ≤ 1/2-(2*ε)/2 := by
    by_cases hp : p ∈ E
    · linarith [hs.rate_le hd (by omega) h.valid p,hs.small _ hp,h.vertices]
    linarith [ho p hp]
  have hr := hs.histogram h.fibres
  have ha := injection hd (by omega) h.valid hr (by linarith [h.marks]) hu
  have hq : Fintype.card G ≤ n := by
    by_contra! hq
    obtain ⟨b,hb⟩ := missing_labels ha hq
    have hm : Missing (corrected a μ) b := hb
    have h' := hs.missing_bound hd hn h.valid (by linarith) ha hr hm
      (by linarith [h.pairs,h.marks]) ho (fun p => by linarith [hu p])
    linarith
  have hr' := regular_of_inj ha hq
  have hb := hs.balanced
  rw [balance_of_regular hr',one_smul] at hb
  exact admissible_order (by simpa using (hr'.order (by omega)).symm) hb

theorem Control.repair (h : Control w a E m D ε) (hm : m = 1 ∨ m = 2)
    (hl : 1 - 20*ε ≤ law w a E) :
    ∃ b : Labels d n G, Regular b m ∧ balance b = 0 ∧ cost w b ≤ 41*ε := by
  have hd := h.degree
  have hn := h.size
  have he := h.pos
  have he' := h.small
  obtain ⟨μ,hs⟩ := shifts_exist hd (by omega) h.valid (by linarith) hl
  have hc : cost w (corrected a μ) ≤ 41*ε := by
    have hh : (E.card:ℝ)^2/n ≤ E.card*((E.card+3:ℝ)/n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) E.card]) (by positivity)
    linarith [hs.concentrated hd (by omega) h.valid (by linarith),h.pairs]
  have hq : D+2*E.card < (Fintype.card G:ℝ) := by
    have hh := (abs_le.mp (h.fibres.order (by omega))).2
    rcases hm with rfl | rfl <;> norm_num at hh <;>
      linarith [h.order,Nat.cast_nonneg (α:=ℝ) E.card]
  exact ⟨corrected a μ,sharpen_histogram hd (by omega) h.valid (hs.histogram h.fibres)
    (by linarith [h.order]) hq (by linarith),hs.balanced,hc⟩

end

end ArrayPermanents.Extrema
