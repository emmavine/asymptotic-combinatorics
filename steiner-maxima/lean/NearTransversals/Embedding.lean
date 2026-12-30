module

public import NearTransversals.Flattening

@[expose] public section

/-! Disjoint cyclic copies of an array on the direct sum of its three spaces. -/

namespace NearTransversals

open Finset Prox

noncomputable section

variable {n : ℕ}

def block (z : Point n) (i : Fin 3) : Fin n → ℂ := fun x => z (i,x)

def cyclicCopy (c : Prox.Tensor (Fin n)) : Prox.Tensor (Coord n) :=
  fun i j k =>
    if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then c i.2 j.2 k.2
    else if i.1 = 1 ∧ j.1 = 2 ∧ k.1 = 0 then c k.2 i.2 j.2
    else if i.1 = 2 ∧ j.1 = 0 ∧ k.1 = 1 then c j.2 k.2 i.2
    else 0

theorem cyclicCopy_rotate (c : Prox.Tensor (Fin n)) (i j k : Coord n) :
    cyclicCopy c i j k = cyclicCopy c j k i := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  obtain ⟨k,z⟩ := k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem sum_coord {M : Type*} [AddCommMonoid M] (f : Coord n → M) :
    ∑ i, f i = (∑ x, f (0,x)) + (∑ x, f (1,x)) + (∑ x, f (2,x)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]

theorem cyclicCopy_slice (c : Prox.Tensor (Fin n)) (z : Space (Coord n))
    (i j : Fin 3) (y t : Fin n) :
    slice (cyclicCopy c) z (i,y) (j,t) =
      if i = 0 ∧ j = 1 then ∑ x, c y t x * z (2,x)
      else if i = 1 ∧ j = 2 then ∑ x, c x y t * z (0,x)
      else if i = 2 ∧ j = 0 then ∑ x, c t x y * z (1,x)
      else 0 := by
  rw [slice_apply, sum_coord]
  fin_cases i <;> fin_cases j <;> norm_num [cyclicCopy]

theorem cyclicCopy_sum {M : Type*} [AddCommMonoid M] (c : Prox.Tensor (Fin n))
    (z : Space (Coord n)) (f : Coord n → Coord n → ℂ → M) (h0 : ∀ i j, f i j 0 = 0) :
    ∑ i, ∑ j, f i j (slice (cyclicCopy c) z i j) =
      (∑ y, ∑ t, f (0,y) (1,t) (∑ x, c y t x * z (2,x))) +
      (∑ y, ∑ t, f (1,y) (2,t) (∑ x, c x y t * z (0,x))) +
      (∑ y, ∑ t, f (2,y) (0,t) (∑ x, c t x y * z (1,x))) := by
  simp only [sum_coord, cyclicCopy_slice]
  norm_num [h0]

theorem cyclicCopy_contractive {w : Array3 n} (h : Polystochastic w) (hn : 0 < n) (ζ : ℂ) :
    Contractive (cyclicCopy (coeff w ζ)) where
  cyclic := cyclicCopy_rotate _
  small z := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), pack_sq, EuclideanSpace.norm_sq_eq z,
      sum_coord (fun i => ‖z i‖^2)]
    rw [cyclicCopy_sum (coeff w ζ) z (fun _ _ a => ‖a‖^2) (by simp)]
    have h0 := h.flatten hn ζ (fun x => z (0,x))
    have h1 := h.rotate.flatten hn ζ (fun x => z (1,x))
    have h2 := h.rotate.rotate.flatten hn ζ (fun x => z (2,x))
    rw [show ∀ x y t : ℝ, x + y + t = y + t + x by intros; ring]
    exact add_le_add (add_le_add h0 h1) h2

def triform (c : Prox.Tensor (Fin n)) (x y z : Fin n → ℂ) :=
  ∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k

theorem triform_rotate (c : Prox.Tensor (Fin n)) (x y z : Fin n → ℂ) :
    triform c x y z = triform (fun i j k => c k i j) y z x := by
  unfold triform
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext j
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem triform_slice (c : Prox.Tensor (Fin n)) (x y z : Fin n → ℂ) :
    ∑ i, ∑ j, x i * ((∑ k, c i j k * z k) * y j) = triform c x y z := by
  simp only [sum_mul, mul_sum, triform]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cyclicCopy_tri (c : Prox.Tensor (Fin n)) (z : Space (Coord n)) :
    tri (cyclicCopy c) z z z =
      3 * triform c (block (readVec z) 0) (block (readVec z) 1) (block (readVec z) 2) := by
  simp only [tri, dotProduct, Matrix.mulVec, readVec_apply, mul_sum]
  rw [cyclicCopy_sum c z (fun i j a => z i * (a * z j)) (by simp)]
  let x := block (readVec z) 0
  let y := block (readVec z) 1
  let t := block (readVec z) 2
  let b : Prox.Tensor (Fin n) := fun i j k => c k i j
  let a : Prox.Tensor (Fin n) := fun i j k => b k i j
  have h1 := triform_slice c x y t
  have h2 := (triform_slice b y t x).trans (triform_rotate c x y t).symm
  have h3 := (triform_slice a t x y).trans
    ((triform_rotate b y t x).symm.trans (triform_rotate c x y t).symm)
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans (by ring)

end

end NearTransversals
