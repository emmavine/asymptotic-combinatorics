module

public import DesignCount.Wick.Quartic

@[expose] public section

/-!
# Sums of moments

For a covariance `K` with constant diagonal `h`, constant line sums `w` and `K² = w K`, the moments of
the sums of powers are polynomials in `h`, `w`, the number of coordinates and the five sums `cubeSum`,
`quartSum`, `tri3`, `ring4`, `full4`.

The theorems `fourth_expand` and `fourth` were written by a program. Lean checks both.
-/

namespace DesignCount

open Finset

variable {κ : Type} [Fintype κ]

/-- The sum of the cubes of the entries. -/
def cubeSum (K : κ → κ → ℝ) : ℝ := ∑ B, ∑ C, K B C ^ 3

/-- The sum of the fourth powers of the entries. -/
def quartSum (K : κ → κ → ℝ) : ℝ := ∑ B, ∑ C, K B C ^ 4

/-- The triangle with multiplicities one, two, two. -/
def tri3 (K : κ → κ → ℝ) : ℝ := ∑ B, ∑ C, ∑ D, K B C ^ 2 * K B D ^ 2 * K C D

/-- The cycle with multiplicities two, one, two, one. -/
def ring4 (K : κ → κ → ℝ) : ℝ := ∑ B, ∑ C, ∑ D, ∑ E, K B C ^ 2 * K C D * K D E ^ 2 * K B E

/-- The complete graph on four vertices. -/
def full4 (K : κ → κ → ℝ) : ℝ :=
  ∑ B, ∑ C, ∑ D, ∑ E, K B C * K B D * K B E * K C D * K C E * K D E

/-- Regularity of a covariance. -/
structure Regular (K : κ → κ → ℝ) (h w : ℝ) : Prop where
  symm : ∀ B C, K B C = K C B
  diag : ∀ B, K B B = h
  line : ∀ B, ∑ C, K B C = w
  square : ∀ B C, ∑ D, K B D * K D C = w * K B C

/-- A product of powers over the six pairs of four points. -/
def word (K : κ → κ → ℝ) (a b c d e f : ℕ) (B C D E : κ) : ℝ :=
  K B C ^ a * K B D ^ b * K B E ^ c * K C D ^ d * K C E ^ e * K D E ^ f

/-- The sum of `word`. -/
def four (K : κ → κ → ℝ) (a b c d e f : ℕ) : ℝ := ∑ B, ∑ C, ∑ D, ∑ E, word K a b c d e f B C D E

/-- Summation over four points, as a linear map. -/
def total : (κ → κ → κ → κ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ B, ∑ C, ∑ D, ∑ E, f B C D E
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]

/-- A product of powers over the three pairs of three points, summed. -/
def three (K : κ → κ → ℝ) (a b c : ℕ) : ℝ := ∑ B, ∑ C, ∑ D, K B C ^ a * K B D ^ b * K C D ^ c

section Values

variable {K : κ → κ → ℝ} {h w : ℝ} (G : Regular K h w)
include G

theorem Regular.line' (C : κ) : ∑ B, K B C = w := by
  rw [← G.line C]; exact sum_congr rfl fun B _ => G.symm B C

theorem Regular.squares (B : κ) : ∑ C, K B C ^ 2 = w * h := by
  rw [← G.diag B, ← G.square B B]
  exact sum_congr rfl fun C _ => by rw [G.symm C B, sq]

theorem four_s12 (a b c d e f : ℕ) : four K a b c d e f = four K a d e b c f := by
  unfold four
  rw [sum_comm]
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ =>
    sum_congr rfl fun E _ => ?_
  unfold word; rw [G.symm C B]; ring

theorem four_s23 (a b c d e f : ℕ) : four K a b c d e f = four K b a c d f e := by
  unfold four
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => sum_congr rfl fun E _ => ?_
  unfold word; rw [G.symm D C]; ring

theorem four_s34 (a b c d e f : ℕ) : four K a b c d e f = four K a c b e d f := by
  unfold four
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun E _ => ?_
  unfold word; rw [G.symm E D]; ring

theorem sum_line : ∑ B, ∑ C, K B C = Fintype.card κ * w := by
  simp [G.line]

theorem pair : four K 3 0 0 0 0 3 = cubeSum K ^ 2 := by
  unfold four word cubeSum
  simp only [pow_zero, mul_one, ← mul_sum, ← sum_mul, sq]

theorem mixed : four K 3 0 0 0 0 1 = cubeSum K * (Fintype.card κ * w) := by
  unfold four word cubeSum
  simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, sum_line G]

theorem loose : four K 1 0 0 0 0 1 = (Fintype.card κ * w) ^ 2 := by
  unfold four word
  simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, sum_line G, sq]

theorem star : four K 1 1 1 0 0 0 = Fintype.card κ * w ^ 3 := by
  unfold four word
  simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, G.line]
  simp; ring

theorem chain : four K 1 0 0 2 0 1 = Fintype.card κ * (w ^ 3 * h) := by
  unfold four word
  simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, G.line, mul_assoc, G.squares]
  simp; ring

theorem tail : four K 1 0 0 1 1 2 = w ^ 2 * cubeSum K := by
  have e : ∀ B C D E, word K 1 0 0 1 1 2 B C D E = K B C * (K C D * K C E * K D E ^ 2) := by
    intros; unfold word; ring
  unfold four
  simp only [e, ← mul_sum]
  rw [sum_comm]
  simp only [← sum_mul, G.line']
  rw [← mul_sum, sum_comm]
  have e₁ : ∀ D, ∑ C, ∑ E, K C D * K C E * K D E ^ 2 = w * ∑ E, K D E ^ 3 := by
    intro D
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [← sum_mul, show ∑ C, K C D * K C E = w * K D E from by
      rw [← G.square D E]; exact sum_congr rfl fun C _ => by rw [G.symm C D]]
    ring
  simp only [e₁, ← mul_sum]
  unfold cubeSum; ring

theorem ring : four K 2 0 1 1 0 2 = ring4 K := by
  unfold four word ring4
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ =>
    sum_congr rfl fun E _ => by ring

theorem full : four K 1 1 1 1 1 1 = full4 K := by
  unfold four word full4
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ =>
    sum_congr rfl fun E _ => by ring

/-- Three points, with an exchange of the last two. -/
theorem three_swap (a b c : ℕ) : three K a b c = three K b a c := by
  unfold three
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
  rw [G.symm D C]; ring

end Values

namespace Rule

variable {K : κ → κ → ℝ} {h w : ℝ} {m : κ → κ → κ → κ → ℕ → ℕ → ℕ → ℕ → ℝ} (R : Rule K h m)
  (G : Regular K h w)
include R

theorem sum_four : ∑ B, m B B B B 4 0 0 0 = 3 * h ^ 2 * Fintype.card κ := by
  simp only [R.m4000]; simp; ring

theorem sum_six : ∑ B, m B B B B 6 0 0 0 = 15 * (Fintype.card κ * h ^ 3) := by
  simp only [R.m6000]; simp; ring

include G

theorem sum_cubes : ∑ B, ∑ C, m B C C C 3 3 0 0 =
    9 * h ^ 2 * (Fintype.card κ * w) + 6 * cubeSum K := by
  have e : ∀ B C, m B C C C 3 3 0 0 = 9 * h ^ 2 * K B C + 6 * K B C ^ 3 := fun B C => by
    rw [R.m3300]; ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_line G]; rfl

theorem sum_fifth : ∑ B, ∑ C, m B C C C 5 3 0 0 =
    45 * (Fintype.card κ * (h ^ 3 * w)) + 60 * h * cubeSum K := by
  have e : ∀ B C, m B C C C 5 3 0 0 = 45 * h ^ 3 * K B C + 60 * h * K B C ^ 3 := fun B C => by
    rw [R.m5300]; ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_line G]; unfold cubeSum; ring

theorem sum_fourths : ∑ B, ∑ C, m B C C C 4 4 0 0 =
    (3 * h ^ 2 * Fintype.card κ) ^ 2 + (72 * (Fintype.card κ * (h ^ 3 * w)) + 24 * quartSum K) := by
  have e : ∀ B C, m B C C C 4 4 0 0 = 9 * h ^ 4 + 72 * h ^ 2 * K B C ^ 2 + 24 * K B C ^ 4 :=
    fun B C => by rw [R.m4400]; ring
  simp only [e, sum_add_distrib, ← mul_sum, G.squares]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  unfold quartSum; ring

theorem sum_third : ∑ B, ∑ C, ∑ D, m B C D D 4 3 3 0 =
    3 * h ^ 2 * Fintype.card κ * (9 * h ^ 2 * (Fintype.card κ * w) + 6 * cubeSum K) +
      (324 * (Fintype.card κ * (h ^ 3 * w ^ 2)) + 360 * h * w * cubeSum K + 216 * tri3 K) := by
  have e : ∀ B C D, m B C D D 4 3 3 0 = 
      72 * h * (K B C ^ 3 * K B D ^ 1 * K C D ^ 0) + 216 * (K B C ^ 2 * K B D ^ 2 * K C D ^ 1) +
      108 * h ^ 2 * (K B C ^ 2 * K B D ^ 0 * K C D ^ 1) +
      72 * h * (K B C ^ 1 * K B D ^ 3 * K C D ^ 0) +
      216 * h * (K B C ^ 1 * K B D ^ 1 * K C D ^ 2) +
      108 * h ^ 3 * (K B C ^ 1 * K B D ^ 1 * K C D ^ 0) +
      108 * h ^ 2 * (K B C ^ 0 * K B D ^ 2 * K C D ^ 1) +
      18 * h ^ 2 * (K B C ^ 0 * K B D ^ 0 * K C D ^ 3) +
      27 * h ^ 4 * (K B C ^ 0 * K B D ^ 0 * K C D ^ 1) := fun B C D => by
    rw [R.m4330]; ring
  have split : ∑ B, ∑ C, ∑ D, m B C D D 4 3 3 0 = 
      72 * h * three K 3 1 0 + 216 * three K 2 2 1 + 108 * h ^ 2 * three K 2 0 1 +
      72 * h * three K 1 3 0 + 216 * h * three K 1 1 2 + 108 * h ^ 3 * three K 1 1 0 +
      108 * h ^ 2 * three K 0 2 1 + 18 * h ^ 2 * three K 0 0 3 + 27 * h ^ 4 * three K 0 0 1 := by
    simp only [e, sum_add_distrib, ← mul_sum]; rfl
  have v₁ : three K 3 1 0 = w * cubeSum K := by
    unfold three cubeSum
    simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, G.line]; ring
  have v₂ : three K 2 2 1 = tri3 K := by unfold three tri3; simp only [pow_one]
  have v₃ : three K 2 0 1 = Fintype.card κ * (w ^ 2 * h) := by
    unfold three
    simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, G.line, G.squares]
    simp; ring
  have v₄ : three K 1 1 2 = w * cubeSum K := by
    unfold three
    have e₁ : ∀ C, ∑ B, ∑ D, K B C ^ 1 * K B D ^ 1 * K C D ^ 2 = w * ∑ D, K C D ^ 3 := by
      intro C
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun D _ => ?_
      rw [← sum_mul, show ∑ B, K B C ^ 1 * K B D ^ 1 = w * K C D from by
        rw [← G.square C D]; exact sum_congr rfl fun B _ => by rw [G.symm C B]; ring]
      ring
    rw [sum_comm]
    simp only [e₁, ← mul_sum]; rfl
  have v₅ : three K 1 1 0 = Fintype.card κ * w ^ 2 := by
    unfold three
    simp only [pow_zero, mul_one, pow_one, ← mul_sum, ← sum_mul, G.line]
    simp; ring
  have v₆ : three K 0 0 3 = Fintype.card κ * cubeSum K := by
    unfold three cubeSum
    simp only [pow_zero, one_mul]; simp
  have v₇ : three K 0 0 1 = Fintype.card κ * (Fintype.card κ * w) := by
    unfold three
    simp only [pow_zero, one_mul, pow_one, sum_line G]; simp
  rw [split, three_swap G 1 3 0, three_swap G 0 2 1, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  ring
omit G in
/-- The fourth moment of the sum of cubes, before the evaluation of the sums. -/
theorem fourth_expand : ∑ B, ∑ C, ∑ D, ∑ E, m B C D E 3 3 3 3 =
    36 * h ^ 0 * four K 3 0 0 0 0 3 + 54 * h ^ 2 * four K 3 0 0 0 0 1 +
    324 * h ^ 1 * four K 2 1 0 1 0 1 + 324 * h ^ 0 * four K 2 1 0 0 1 2 +
    162 * h ^ 2 * four K 2 1 0 0 1 0 + 324 * h ^ 0 * four K 2 0 1 1 0 2 +
    162 * h ^ 2 * four K 2 0 1 1 0 0 + 324 * h ^ 1 * four K 2 0 1 0 1 1 +
    324 * h ^ 1 * four K 1 2 0 1 1 0 + 324 * h ^ 0 * four K 1 2 0 0 2 1 +
    162 * h ^ 2 * four K 1 2 0 0 0 1 + 324 * h ^ 1 * four K 1 1 1 2 0 0 +
    1296 * h ^ 0 * four K 1 1 1 1 1 1 + 324 * h ^ 1 * four K 1 1 1 0 2 0 +
    324 * h ^ 1 * four K 1 1 1 0 0 2 + 162 * h ^ 3 * four K 1 1 1 0 0 0 +
    324 * h ^ 0 * four K 1 0 2 2 0 1 + 324 * h ^ 1 * four K 1 0 2 1 1 0 +
    162 * h ^ 2 * four K 1 0 2 0 0 1 + 162 * h ^ 2 * four K 1 0 0 2 0 1 +
    324 * h ^ 1 * four K 1 0 0 1 1 2 + 162 * h ^ 3 * four K 1 0 0 1 1 0 +
    162 * h ^ 2 * four K 1 0 0 0 2 1 + 54 * h ^ 2 * four K 1 0 0 0 0 3 +
    81 * h ^ 4 * four K 1 0 0 0 0 1 + 36 * h ^ 0 * four K 0 3 0 0 3 0 +
    54 * h ^ 2 * four K 0 3 0 0 1 0 + 324 * h ^ 0 * four K 0 2 1 1 2 0 +
    162 * h ^ 2 * four K 0 2 1 1 0 0 + 324 * h ^ 1 * four K 0 2 1 0 1 1 +
    324 * h ^ 0 * four K 0 1 2 2 1 0 + 324 * h ^ 1 * four K 0 1 2 1 0 1 +
    162 * h ^ 2 * four K 0 1 2 0 1 0 + 162 * h ^ 2 * four K 0 1 0 2 1 0 +
    324 * h ^ 1 * four K 0 1 0 1 2 1 + 162 * h ^ 3 * four K 0 1 0 1 0 1 +
    54 * h ^ 2 * four K 0 1 0 0 3 0 + 162 * h ^ 2 * four K 0 1 0 0 1 2 +
    81 * h ^ 4 * four K 0 1 0 0 1 0 + 36 * h ^ 0 * four K 0 0 3 3 0 0 +
    54 * h ^ 2 * four K 0 0 3 1 0 0 + 54 * h ^ 2 * four K 0 0 1 3 0 0 +
    324 * h ^ 1 * four K 0 0 1 2 1 1 + 162 * h ^ 2 * four K 0 0 1 1 2 0 +
    162 * h ^ 2 * four K 0 0 1 1 0 2 + 81 * h ^ 4 * four K 0 0 1 1 0 0 +
    162 * h ^ 3 * four K 0 0 1 0 1 1 := by
  have e : (fun B C D E => m B C D E 3 3 3 3) =
      (36 * h ^ 0) • word K 3 0 0 0 0 3 + (54 * h ^ 2) • word K 3 0 0 0 0 1 +
      (324 * h ^ 1) • word K 2 1 0 1 0 1 + (324 * h ^ 0) • word K 2 1 0 0 1 2 +
      (162 * h ^ 2) • word K 2 1 0 0 1 0 + (324 * h ^ 0) • word K 2 0 1 1 0 2 +
      (162 * h ^ 2) • word K 2 0 1 1 0 0 + (324 * h ^ 1) • word K 2 0 1 0 1 1 +
      (324 * h ^ 1) • word K 1 2 0 1 1 0 + (324 * h ^ 0) • word K 1 2 0 0 2 1 +
      (162 * h ^ 2) • word K 1 2 0 0 0 1 + (324 * h ^ 1) • word K 1 1 1 2 0 0 +
      (1296 * h ^ 0) • word K 1 1 1 1 1 1 + (324 * h ^ 1) • word K 1 1 1 0 2 0 +
      (324 * h ^ 1) • word K 1 1 1 0 0 2 + (162 * h ^ 3) • word K 1 1 1 0 0 0 +
      (324 * h ^ 0) • word K 1 0 2 2 0 1 + (324 * h ^ 1) • word K 1 0 2 1 1 0 +
      (162 * h ^ 2) • word K 1 0 2 0 0 1 + (162 * h ^ 2) • word K 1 0 0 2 0 1 +
      (324 * h ^ 1) • word K 1 0 0 1 1 2 + (162 * h ^ 3) • word K 1 0 0 1 1 0 +
      (162 * h ^ 2) • word K 1 0 0 0 2 1 + (54 * h ^ 2) • word K 1 0 0 0 0 3 +
      (81 * h ^ 4) • word K 1 0 0 0 0 1 + (36 * h ^ 0) • word K 0 3 0 0 3 0 +
      (54 * h ^ 2) • word K 0 3 0 0 1 0 + (324 * h ^ 0) • word K 0 2 1 1 2 0 +
      (162 * h ^ 2) • word K 0 2 1 1 0 0 + (324 * h ^ 1) • word K 0 2 1 0 1 1 +
      (324 * h ^ 0) • word K 0 1 2 2 1 0 + (324 * h ^ 1) • word K 0 1 2 1 0 1 +
      (162 * h ^ 2) • word K 0 1 2 0 1 0 + (162 * h ^ 2) • word K 0 1 0 2 1 0 +
      (324 * h ^ 1) • word K 0 1 0 1 2 1 + (162 * h ^ 3) • word K 0 1 0 1 0 1 +
      (54 * h ^ 2) • word K 0 1 0 0 3 0 + (162 * h ^ 2) • word K 0 1 0 0 1 2 +
      (81 * h ^ 4) • word K 0 1 0 0 1 0 + (36 * h ^ 0) • word K 0 0 3 3 0 0 +
      (54 * h ^ 2) • word K 0 0 3 1 0 0 + (54 * h ^ 2) • word K 0 0 1 3 0 0 +
      (324 * h ^ 1) • word K 0 0 1 2 1 1 + (162 * h ^ 2) • word K 0 0 1 1 2 0 +
      (162 * h ^ 2) • word K 0 0 1 1 0 2 + (81 * h ^ 4) • word K 0 0 1 1 0 0 +
      (162 * h ^ 3) • word K 0 0 1 0 1 1 := by
    funext B C D E
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [R.m3333]
    unfold word
    ring
  have l := congrArg total e
  simp only [map_add, map_smul, smul_eq_mul] at l
  exact l

/-- **The fourth moment of the sum of cubes.** -/
theorem fourth : ∑ B, ∑ C, ∑ D, ∑ E, m B C D E 3 3 3 3 =
    3 * (9 * h ^ 2 * (Fintype.card κ * w) + 6 * cubeSum K) ^ 2 +
      (2592 * (Fintype.card κ * (h ^ 3 * w ^ 3)) + 3888 * h * w ^ 2 * cubeSum K + 1944 * ring4 K +
        1296 * full4 K) := by
  have e0 : four K 3 0 0 0 0 3 = _ :=
    pair G
  have e1 : four K 3 0 0 0 0 1 = _ :=
    mixed G
  have e2 : four K 2 1 0 1 0 1 = _ :=
    (four_s23 G 2 1 0 1 0 1).trans <| (four_s12 G 1 2 0 1 1 0).trans <| (four_s34 G 1 1 1 2 0 0).trans <| (four_s23 G 1 1 1 0 2 0).trans <| (four_s12 G 1 1 1 0 0 2).trans <| tail G
  have e3 : four K 2 1 0 0 1 2 = _ :=
    (four_s12 G 2 1 0 0 1 2).trans <| ring G
  have e4 : four K 2 1 0 0 1 0 = _ :=
    (four_s23 G 2 1 0 0 1 0).trans <| (four_s12 G 1 2 0 0 0 1).trans <| chain G
  have e5 : four K 2 0 1 1 0 2 = _ :=
    ring G
  have e6 : four K 2 0 1 1 0 0 = _ :=
    (four_s12 G 2 0 1 1 0 0).trans <| (four_s23 G 2 1 0 0 1 0).trans <| (four_s12 G 1 2 0 0 0 1).trans <| chain G
  have e7 : four K 2 0 1 0 1 1 = _ :=
    (four_s23 G 2 0 1 0 1 1).trans <| (four_s12 G 0 2 1 0 1 1).trans <| (four_s34 G 0 0 1 2 1 1).trans <| (four_s23 G 0 1 0 1 2 1).trans <| tail G
  have e8 : four K 1 2 0 1 1 0 = _ :=
    (four_s12 G 1 2 0 1 1 0).trans <| (four_s34 G 1 1 1 2 0 0).trans <| (four_s23 G 1 1 1 0 2 0).trans <| (four_s12 G 1 1 1 0 0 2).trans <| tail G
  have e9 : four K 1 2 0 0 2 1 = _ :=
    (four_s23 G 1 2 0 0 2 1).trans <| (four_s12 G 2 1 0 0 1 2).trans <| ring G
  have e10 : four K 1 2 0 0 0 1 = _ :=
    (four_s12 G 1 2 0 0 0 1).trans <| chain G
  have e11 : four K 1 1 1 2 0 0 = _ :=
    (four_s34 G 1 1 1 2 0 0).trans <| (four_s23 G 1 1 1 0 2 0).trans <| (four_s12 G 1 1 1 0 0 2).trans <| tail G
  have e12 : four K 1 1 1 1 1 1 = _ :=
    full G
  have e13 : four K 1 1 1 0 2 0 = _ :=
    (four_s23 G 1 1 1 0 2 0).trans <| (four_s12 G 1 1 1 0 0 2).trans <| tail G
  have e14 : four K 1 1 1 0 0 2 = _ :=
    (four_s12 G 1 1 1 0 0 2).trans <| tail G
  have e15 : four K 1 1 1 0 0 0 = _ :=
    star G
  have e16 : four K 1 0 2 2 0 1 = _ :=
    (four_s12 G 1 0 2 2 0 1).trans <| (four_s23 G 1 2 0 0 2 1).trans <| (four_s12 G 2 1 0 0 1 2).trans <| ring G
  have e17 : four K 1 0 2 1 1 0 = _ :=
    (four_s12 G 1 0 2 1 1 0).trans <| (four_s23 G 1 1 1 0 2 0).trans <| (four_s12 G 1 1 1 0 0 2).trans <| tail G
  have e18 : four K 1 0 2 0 0 1 = _ :=
    (four_s12 G 1 0 2 0 0 1).trans <| (four_s34 G 1 0 0 0 2 1).trans <| chain G
  have e19 : four K 1 0 0 2 0 1 = _ :=
    chain G
  have e20 : four K 1 0 0 1 1 2 = _ :=
    tail G
  have e21 : four K 1 0 0 1 1 0 = _ :=
    (four_s12 G 1 0 0 1 1 0).trans <| star G
  have e22 : four K 1 0 0 0 2 1 = _ :=
    (four_s34 G 1 0 0 0 2 1).trans <| chain G
  have e23 : four K 1 0 0 0 0 3 = _ :=
    (four_s23 G 1 0 0 0 0 3).trans <| (four_s12 G 0 1 0 0 3 0).trans <| (four_s34 G 0 0 3 1 0 0).trans <| (four_s23 G 0 3 0 0 1 0).trans <| mixed G
  have e24 : four K 1 0 0 0 0 1 = _ :=
    loose G
  have e25 : four K 0 3 0 0 3 0 = _ :=
    (four_s23 G 0 3 0 0 3 0).trans <| pair G
  have e26 : four K 0 3 0 0 1 0 = _ :=
    (four_s23 G 0 3 0 0 1 0).trans <| mixed G
  have e27 : four K 0 2 1 1 2 0 = _ :=
    (four_s23 G 0 2 1 1 2 0).trans <| ring G
  have e28 : four K 0 2 1 1 0 0 = _ :=
    (four_s12 G 0 2 1 1 0 0).trans <| (four_s23 G 0 1 0 2 1 0).trans <| chain G
  have e29 : four K 0 2 1 0 1 1 = _ :=
    (four_s12 G 0 2 1 0 1 1).trans <| (four_s34 G 0 0 1 2 1 1).trans <| (four_s23 G 0 1 0 1 2 1).trans <| tail G
  have e30 : four K 0 1 2 2 1 0 = _ :=
    (four_s12 G 0 1 2 2 1 0).trans <| (four_s23 G 0 2 1 1 2 0).trans <| ring G
  have e31 : four K 0 1 2 1 0 1 = _ :=
    (four_s12 G 0 1 2 1 0 1).trans <| (four_s23 G 0 1 0 1 2 1).trans <| tail G
  have e32 : four K 0 1 2 0 1 0 = _ :=
    (four_s12 G 0 1 2 0 1 0).trans <| (four_s34 G 0 0 1 1 2 0).trans <| (four_s23 G 0 1 0 2 1 0).trans <| chain G
  have e33 : four K 0 1 0 2 1 0 = _ :=
    (four_s23 G 0 1 0 2 1 0).trans <| chain G
  have e34 : four K 0 1 0 1 2 1 = _ :=
    (four_s23 G 0 1 0 1 2 1).trans <| tail G
  have e35 : four K 0 1 0 1 0 1 = _ :=
    (four_s23 G 0 1 0 1 0 1).trans <| (four_s12 G 1 0 0 1 1 0).trans <| star G
  have e36 : four K 0 1 0 0 3 0 = _ :=
    (four_s12 G 0 1 0 0 3 0).trans <| (four_s34 G 0 0 3 1 0 0).trans <| (four_s23 G 0 3 0 0 1 0).trans <| mixed G
  have e37 : four K 0 1 0 0 1 2 = _ :=
    (four_s23 G 0 1 0 0 1 2).trans <| (four_s34 G 1 0 0 0 2 1).trans <| chain G
  have e38 : four K 0 1 0 0 1 0 = _ :=
    (four_s23 G 0 1 0 0 1 0).trans <| loose G
  have e39 : four K 0 0 3 3 0 0 = _ :=
    (four_s12 G 0 0 3 3 0 0).trans <| (four_s23 G 0 3 0 0 3 0).trans <| pair G
  have e40 : four K 0 0 3 1 0 0 = _ :=
    (four_s34 G 0 0 3 1 0 0).trans <| (four_s23 G 0 3 0 0 1 0).trans <| mixed G
  have e41 : four K 0 0 1 3 0 0 = _ :=
    (four_s12 G 0 0 1 3 0 0).trans <| (four_s23 G 0 3 0 0 1 0).trans <| mixed G
  have e42 : four K 0 0 1 2 1 1 = _ :=
    (four_s34 G 0 0 1 2 1 1).trans <| (four_s23 G 0 1 0 1 2 1).trans <| tail G
  have e43 : four K 0 0 1 1 2 0 = _ :=
    (four_s34 G 0 0 1 1 2 0).trans <| (four_s23 G 0 1 0 2 1 0).trans <| chain G
  have e44 : four K 0 0 1 1 0 2 = _ :=
    (four_s12 G 0 0 1 1 0 2).trans <| (four_s23 G 0 1 0 0 1 2).trans <| (four_s34 G 1 0 0 0 2 1).trans <| chain G
  have e45 : four K 0 0 1 1 0 0 = _ :=
    (four_s12 G 0 0 1 1 0 0).trans <| (four_s23 G 0 1 0 0 1 0).trans <| loose G
  have e46 : four K 0 0 1 0 1 1 = _ :=
    (four_s34 G 0 0 1 0 1 1).trans <| (four_s23 G 0 1 0 1 0 1).trans <| (four_s12 G 1 0 0 1 1 0).trans <| star G
  rw [fourth_expand R,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
    e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31,
    e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46]
  ring

end Rule

end DesignCount
