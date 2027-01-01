module

public import ArrayPermanents.Law.Products
public import SteinerMatchings.Exposure.Mixed

@[expose] public section

/-! Part labels make every cell injective in the joint alphabet. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal SteinerMatchings SteinerMatchings.Exposure Real

namespace Tagged

variable {d n N : ℕ} {β H : ℝ} {D : Fin (d*n) → ℝ} {w : Weights d n}

def tag (i : Fin d) (t : Fin n) : Fin (d*n) := finProdFinEquiv (i,t)

def letters (x : Cell d n) : Word d (d*n) := fun i => tag i (x i)

theorem letters_inj (x : Cell d n) : Function.Injective (letters x) := by
  intro i j h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem no_ties (s : Finset (Fin d)) (x : Cell d n) : ties s (letters x) = 0 :=
  (ties_zero _ _).mpr (letters_inj x).injOn

def properSet (s : Finset (Fin d)) :=
  if h : s.Nonempty ∧ s = univ then s.erase (s.min' h.1) else s

theorem properSet_ne (hd : 0 < d) (s : Finset (Fin d)) : properSet s ≠ univ := by
  unfold properSet
  split
  next h =>
    intro he
    apply notMem_erase (s.min' h.1) s
    rw [he]
    exact mem_univ _
  next h =>
    intro he
    exact h ⟨⟨⟨0,hd⟩,by rw [he]; exact mem_univ _⟩,he⟩

theorem trimmed (s : Finset (Fin d)) (x : Cell d n) :
    trim s (letters x) = properSet s := by
  simp [trim,properSet,letters_inj x]

theorem conditional_eq (E : Finset (Fin (d*n))) (a : ℝ) (s : Finset (Fin d)) (x : Cell d n) :
    conditional β H a D E s (letters x) =
    (∏ i ∈ properSet s, cost β (H^6) D E (tag i (x i))) +
      if s.card = 2 then H^6 else 0 := by
  simp only [conditional,no_ties,Exposure.keep,trimmed,prod_image (letters_inj x).injOn]
  simp [letters]

theorem part_sum (b : Funds d (d*n) N β H D) {E : Finset (Fin (d*n))}
    (he : E.card ≤ d*N) (i : Fin d) :
    (∑ t, cost β (H^6) D E (tag i t))/(n:ℝ) ≤ 3*d := by
  have hn := (Nat.mul_pos_iff_of_pos_left (show 0 < d by have := b.dim; omega)).mp b.order
  have hi : Function.Injective (tag i (n := n)) :=
    fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)
  rw [div_le_iff₀ (by positivity),← sum_image hi.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans
    ((b.total he).trans_eq ?_)
  · intro y _ _
    exact zero_le_one.trans (one_cost b.toCharge _ _)
  · push_cast
    ring

end Tagged

end

end ArrayPermanents
