module

public import ProperPlex.Choice.Balls
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι : Type} [Fintype ι] {M : ℕ} [NeZero M]

abbrev Grid (ι : Type) (M : ℕ) := ι → ZMod M

def pairing (a x : Grid ι M) : ZMod M := ∑ i, a i * x i

theorem pairing_comm (a x : Grid ι M) : pairing a x = pairing x a := by
  simp [pairing,mul_comm]

theorem pairing_add (a x y : Grid ι M) :
    pairing a (x+y) = pairing a x + pairing a y := by
  simp [pairing, mul_add, sum_add_distrib]

theorem pairing_neg (a x : Grid ι M) : pairing a (-x) = -pairing a x := by
  simp [pairing, sum_neg_distrib]

theorem pairing_single [DecidableEq ι] (a : Grid ι M) (i : ι) (x : ZMod M) :
    pairing a (Pi.single i x) = a i * x := by
  unfold pairing
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro b _ hb
  simp [Pi.single_eq_of_ne hb]

theorem orthogonal [DecidableEq ι] (x : Grid ι M) (hx : x ≠ 0) :
    ∑ a, ZMod.stdAddChar (pairing a x) = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let t : Grid ι M := Pi.single i 1
  have ht : pairing t x = x i := by
    rw [pairing_comm, pairing_single, mul_one]
  have hw : ZMod.stdAddChar (pairing t x) - 1 ≠ 0 := by
    rw [ht, sub_ne_zero, ← (ZMod.stdAddChar (N := M)).map_zero_eq_one]
    exact fun h => hi (ZMod.injective_stdAddChar h)
  apply (mul_eq_zero.mp (show (ZMod.stdAddChar (pairing t x) - 1) *
      ∑ a, ZMod.stdAddChar (pairing a x) = 0 from ?_)).resolve_left hw
  rw [sub_mul, one_mul, sub_eq_zero, mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) (fun a => ZMod.stdAddChar (pairing a x)))
  apply sum_congr rfl
  intro a _
  change _ = ZMod.stdAddChar (pairing (t+a) x)
  rw [pairing_comm (t+a), pairing_add, AddChar.map_add_eq_mul, pairing_comm x, pairing_comm x]

def gridChars (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M] : Characters (Grid ι M) where
  phase a x := ZMod.stdAddChar (pairing a x)
  norm _ _ := AddChar.norm_apply _ _
  trivial x := by simp [pairing, AddChar.map_zero_eq_one]
  add a x y := by rw [pairing_add, AddChar.map_add_eq_mul]
  neg a x := by rw [pairing_neg, AddChar.map_neg_eq_conj]
  cancel := orthogonal

def dot (a : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ i, (a i : ℝ) * x i

def lift (a : Grid ι M) (i : ι) : ℤ := (a i).valMinAbs
def gridPoint (M : ℕ) (u : ι → ℤ) : Grid ι M := fun i => u i

theorem pairing_cast (a : Grid ι M) (b : ι → ℤ) :
    pairing a (gridPoint M b) = ((∑ i, lift a i * b i : ℤ) : ZMod M) := by
  simp [pairing, gridPoint, Int.cast_sum, lift, ZMod.coe_valMinAbs]

def wave (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem grid_phase [DecidableEq ι] (a : Grid ι M) (b : ι → ℤ) :
    (gridChars ι M).phase a (gridPoint M b) =
      wave (dot (lift a) (fun i => (b i : ℝ)/M)) := by
  change ZMod.stdAddChar (pairing a (gridPoint M b)) = _
  rw [pairing_cast, ZMod.stdAddChar_coe, wave]
  congr 1
  simp only [dot, mul_div_assoc', ← sum_div, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    Int.cast_sum, Int.cast_mul]
  ring

end

end ProperPlex.Transfer
