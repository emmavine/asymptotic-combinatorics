module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Colours

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}

def plain (A : Array3 n D) (X : Paint n i) (Y : Paint n j) (z : Fin n) (e : Pair D i j) :=
  ∑ x, ∑ y, (A x y z e.1 : ℝ) * hit (X x) (some e.2.1) * hit (Y y) (some e.2.2)

def bias (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (e : Pair D i j) : ℝ :=
  (n : ℝ) * l e.1 * prob n s (some e.2.1) * prob n t (some e.2.2)

/-- The three line identities remove both lower-order projections. -/
theorem slice_formula (hn : 0 < n) (h : Lines A l) {X : Paint n i} {Y : Paint n j}
    (hx : Fits s X) (hy : Fits t Y) (z : Fin n) (e : Pair D i j) :
    slice A (prob n s) (prob n t) X Y z e = plain A X Y z e - bias n l s t e := by
  let a := some e.2.1
  let b := some e.2.2
  have hh := lines_real h
  have h1 : (∑ x, ∑ y, (A x y z e.1 : ℝ) * hit (X x) a) =
      l e.1 * ((n:ℝ) * prob n s a) := by
    simp_rw [← sum_mul,hh.2.1, ← mul_sum,hit_sum hn hx]
  have h2 : (∑ x, ∑ y, (A x y z e.1 : ℝ) * hit (Y y) b) =
      l e.1 * ((n:ℝ) * prob n t b) := by
    rw [sum_comm]
    simp_rw [← sum_mul,hh.1, ← mul_sum,hit_sum hn hy]
  have h3 : (∑ x, ∑ y, (A x y z e.1 : ℝ)) = n * (l e.1 : ℝ) := by
    simp [hh.2.1]
  have he (x y : Fin n) :
      (A x y z e.1 : ℝ) * dev (prob n s) (X x) e.2.1 * dev (prob n t) (Y y) e.2.2 =
        (A x y z e.1 : ℝ) * hit (X x) a * hit (Y y) b -
        (A x y z e.1 : ℝ) * hit (X x) a * prob n t b -
        (A x y z e.1 : ℝ) * hit (Y y) b * prob n s a +
        (A x y z e.1 : ℝ) * prob n s a * prob n t b := by
    unfold dev a b
    ring
  unfold slice
  simp_rw [he,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul_sum_const, ← sum_mul_sum_const, ← sum_mul_sum_const,
      ← sum_mul_sum_const, h1, h2, h3]
  unfold plain bias a b
  ring
where
  sum_mul_sum_const (c : ℝ) (f : Fin n → Fin n → ℝ) :
      (∑ x, ∑ y, f x y) * c = ∑ x, ∑ y, f x y * c := by simp_rw [sum_mul]

theorem plain_count (A : Array3 n D) (X : Paint n i) (Y : Paint n j)
    (Z : Paint n k) (b : Block D i j k) :
    (∑ z, plain A X Y z b.1 * hit (Z z) (some b.2)) = (free A X Y Z b : ℝ) := by
  unfold plain
  simp_rw [sum_mul]
  rw [sum_comm]
  unfold free table
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero,inject]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [hit]
  split_ifs <;> simp_all

theorem raw_blocks (hn : 0 < n) (h : Lines A l)
    {X : Paint n i} {Y : Paint n j} {Z : Paint n k} (hx : Fits s X)
    (hy : Fits t Y) (hz : Fits u Z) (b : Block D i j k) :
    (∑ z, observation (slice A (prob n s) (prob n t) X Y) (prob n u) z (Z z) (.inl b)) =
      (free A X Y Z b : ℝ) - mean n l s t u b := by
  simp only [observation,Sum.elim_inl,dev,mul_sub,sum_sub_distrib]
  rw [← sum_mul, sum_slice hn h hx, zero_mul, sub_zero]
  simp_rw [slice_formula hn h hx hy, sub_mul, sum_sub_distrib]
  rw [plain_count,← mul_sum,hit_sum hn hz]
  unfold mean bias
  ring


end
end BlockLaws.Model
