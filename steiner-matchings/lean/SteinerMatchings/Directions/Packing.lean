module

public import SteinerMatchings.Directions.Gram

@[expose] public section

/-! Packing with arbitrary relative excess and separation. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}
open NearTransversals.Geometry (gram gram_rank gap gap_sq gap_nonneg triangle)

variable {ξ : ℝ} {w : Table d n} {S : Finset (Vec (Fin n))}

/-- The net excludes the constant vector. -/
structure Net (w : Table d n) (ε : ℝ) (S : Finset (Vec (Fin n))) : Prop where
  good : ∀ v ∈ S, Peak w ε v
  apart : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ‖herm u v‖ ≤ 1/2
  away : ∀ v ∈ S, ‖herm (Laws.center n) v‖ ≤ 1/2

structure Accuracy (ε b ξ : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1/4
  split : 4*√(2*ε) ≤ b
  thin : b < 1/2
  loss : 0 < ξ
  bound : ξ ≤ 1
  rank : 1 ≤ (1+ξ)*((1-ε)^4 - b^2)

theorem Peak.high_abs (hv : Peak w ε v) : 1-ε ≤ ‖Laws.form w v‖ :=
  hv.high.trans (Complex.re_le_norm _)

theorem Peak.loosen (hv : Peak w ε v) {t : ℝ} (ht : ε ≤ t) : Peak w t v :=
  ⟨hv.unit, (sub_le_sub_left ht 1).trans hv.high, hv.real, hv.stationary⟩

theorem Net.separated (hS : Net w ε S) (h : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d)
    (g : Accuracy ε b ξ) {u v : Vec (Fin n)} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ‖herm u v‖ ≤ b :=
  (split_overlap h hn hd (hS.good _ hu).unit (hS.good _ hv).unit
    (hS.good _ hu).high_abs (hS.good _ hv).high_abs g.split).1 (hS.apart _ hu _ hv hne)

theorem Net.size (hS : Net w ε S) (h : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d)
    (g : Accuracy ε b ξ) : (S.card:ℝ) ≤ (1+ξ)*n := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+1 := ⟨d-1, by omega⟩
  let U := fun i : S => i.val
  have hp (i : S) : Peak w ε (U i) := hS.good _ i.property
  have he (i j : S) (hij : i ≠ j) : ‖herm (U i) (U j)‖ ≤ b :=
    hS.separated h hn hd g i.property j.property (fun e => hij (Subtype.ext e))
  have hl := mass_lower hp h hn (by omega) (by linarith [g.small])
  have hu := mass_upper hp h hn (by omega) he
  have hr := gram_rank U (fun i => (hp i).unit)
  rw [Fintype.card_fin,Fintype.card_coe] at hr
  rw [Fintype.card_coe] at hu
  have hg : 0 ≤ gram U := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hv : gram U ≤ (1+ξ)*S.card := by
    calc
      _ ≤ ((1+ξ)*((1-ε)^4 - b^2))*gram U := le_mul_of_one_le_left hg g.rank
      _ = (1+ξ)*((1-ε)^4*gram U - b^2*gram U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith [g.loss])
  have ht := hr.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  by_cases hs : S.card = 0
  · rw [hs,Nat.cast_zero]
    have := g.loss
    positivity
  apply (mul_le_mul_iff_left₀ (show 0 < (S.card:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hs)).mp
  linarith

theorem Accuracy.exists_small (hp : 0 < ξ) (hu : ξ ≤ 1) {b t : ℝ} (hb : 0 < b)
    (hs : b ≤ ξ/8) (ht : 0 < t) : ∃ ε : ℝ, ε ≤ t ∧ Accuracy ε b ξ := by
  let ε := min t (b^2 / 32)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ b^2/32 := min_le_right _ _
  have hb' : b ≤ 1/8 := by linarith
  have h₀ : b^2 ≤ b := by nlinarith
  have hx : ε ≤ 1/4 := by linarith
  refine ⟨ε,min_le_left _ _,he,hx,?_,by linarith,hp,hu,?_⟩
  · rw [← sq_le_sq₀ (by positivity) hb.le,mul_pow,sq_sqrt (by positivity)]
    linarith
  · have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -ε by linarith) 4
    norm_num at hh
    have hw : 1-ξ/2 ≤ (1-ε)^4 - b^2 := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
    nlinarith

end Directions

end

end SteinerMatchings
