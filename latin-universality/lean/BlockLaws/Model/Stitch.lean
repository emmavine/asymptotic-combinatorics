module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Colours
public import BlockLaws.Model.Uncentre
public import BlockLaws.High.Statement

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}

def strand (v : Coord D i j k → ℝ) (c : Fin k) (e : Pair D i j) :=
  v (.inl (e,c))

def offset (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (v : Coord D i j k → ℝ)
    (c : Fin k) : ℝ :=
  v (.inr c) - ∑ e, strand v c e * bias n l s t e

theorem obs_diff (U : Slices n D i j) (r : Colour k → ℝ) (v : Coord D i j k → ℝ)
    (z : Fin n) (c : Fin k) :
    v ⬝ᵥ observation U r z (some c) - v ⬝ᵥ observation U r z none =
      v (.inr c) + ∑ e, strand v c e * U z e := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, observation,
    Sum.elim_inl, Sum.elim_inr, add_sub_add_comm, ← sum_sub_distrib,
    ← mul_sub]
  simp [dev,hit,strand,add_comm]

theorem plain_dot (A : Array3 n D) (T : Pair D i j → ℝ)
    (X : Paint n i) (Y : Paint n j) (z : Fin n) :
    (∑ e, T e * plain A X Y z e) =
      ∑ x, ∑ y, ∑ d, (A x y z d : ℝ) * High.T0 T d (X x) (Y y) := by
  simp only [plain,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  cases X x <;> cases Y y <;> simp [High.T0,hit,mul_comm]

/-- On exact fibres the reference-colour contrast is the uncentred phase
with one deterministic offset. -/
theorem stitch (hn : 0 < n) (h : Lines A l) {X : Paint n i} {Y : Paint n j}
    (hx : Fits s X) (hy : Fits t Y) (r : Colour k → ℝ) (v : Coord D i j k → ℝ)
    (z : Fin n) (c : Fin k) :
    let F := observation (slice A (prob n s) (prob n t) X Y) r
    v ⬝ᵥ F z (some c) - v ⬝ᵥ F z none =
      High.angle A (strand v c) (offset n l s t v c) X Y z := by
  dsimp only
  rw [obs_diff, High.angle, ← plain_dot]
  simp_rw [slice_formula hn h hx hy, mul_sub, sum_sub_distrib]
  unfold offset
  ring

theorem margin_diff (r : Colour k → ℝ) (v : Fin k → ℝ) (z : Fin n) (c : Fin k) :
    v ⬝ᵥ marginObs n r z (some c) - v ⬝ᵥ marginObs n r z none = v c := by
  simp only [dotProduct,marginObs, ← sum_sub_distrib, ← mul_sub]
  simp [dev,hit]

end
end BlockLaws.Model
