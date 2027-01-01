module

public import ArrayPermanents.Law.Products
public import SteinerMatchings.Laws.Transport
public import NearTransversals.Chord

@[expose] public section

/-! Euclidean and mean-square normalizations in d disjoint parts. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

abbrev Bundle (d n : ℕ) := Fin d → Vec (Fin n)

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

def unit (z : Bundle d n) := ∀ i, energy (z i) = 1

def lift (z : Bundle d n) : ArrayPermanents.Point d n := fun p => (√(n:ℝ):ℂ) * z p.1 p.2

def form (w : Weights d n) (z : Bundle d n) := Laws.evaluate (relative w) z

def slot (w : Weights d n) (v : Bundle d n) (i : Fin d) (x : Vec (Fin n)) :=
  form w (Function.update v i x)

def High (w : Weights d n) (ε : ℝ) (u : Bundle d n) := unit u ∧ 1-ε ≤ ‖form w u‖

structure Peak (w : Weights d n) (ε : ℝ) (u : Bundle d n) : Prop where
  on : unit u
  high : 1-ε ≤ ‖form w u‖
  real : form w u = (‖form w u‖:ℂ)
  stationary : ∀ i x, slot w u i x = (‖form w u‖:ℂ) * herm (u i) x

theorem form_eq (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (u : Bundle d n) :
    form w u = ArrayPermanents.eval w (lift u) := by
  rw [form,Laws.evaluate,ArrayPermanents.eval]
  refine sum_congr rfl fun x _ => ?_
  simp only [lift,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Laws.coefficient,prob_eq hd hn,Laws.density,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rw [← Laws.root_sq n,← pow_mul,Nat.mul_comm 2 d,pow_mul]
  have h : (√(n:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp

theorem form_bound (h : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n) (u : Bundle d n) :
    ‖form w u‖ ≤ ∏ i, ‖writeVec (u i)‖ := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  exact h.balanced.bound hn (by omega) u

theorem unit.norm (hu : unit u) (i : Fin d) : ‖writeVec (u i)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_write_sq,hu i,one_pow]

theorem unit.le (hu : unit u) (h : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n) :
    ‖form w u‖ ≤ 1 := (form_bound h hd hn u).trans_eq (by simp [hu.norm])

theorem unit.inner (hu : unit u) (hv : unit v) (i : Fin d) :
    ‖herm (u i) (v i)‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  exact (herm_bound _ _).trans_eq (by rw [hu i,hv i,one_mul])

theorem same (w : Weights d n) (u : Bundle d n) (i : Fin d) :
    slot w u i (u i) = form w u := by simp [slot]

theorem slot_eq (hd : 0 < d) (hn : 0 < n) (w : Weights d n)
    (u : Bundle d n) (i : Fin d) (a : Vec (Fin n)) :
    slot w u i a = ∑ x, (prob w x:ℂ) * (((√(n:ℝ)):ℂ) * a (x i) *
      ∏ j ∈ univ.erase i, lift u (j,x j)) := by
  rw [slot,form_eq hd hn,ArrayPermanents.eval]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [lift,Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

end Bundles

end

end ArrayPermanents
