module

public import PermutationDecompositions.Data

@[expose] public section

/-! Signed walk estimates, used for group translates and for individual product fibers. -/

namespace PermutationDecompositions.Energy

open Finset SimpleGraph
open scoped Classical

variable {V U : Type} [Fintype U] {G : SimpleGraph V} {σ E m : ℝ}

private theorem triangle (a b : U → ℝ) :
    √(∑ i, (a i + b i)^2) ≤ √(∑ i, a i^2) + √(∑ i, b i^2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have ha : 0 ≤ ∑ i, a i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, b i^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have he : (∑ i, (a i + b i)^2) =
      (∑ i, a i^2) + 2 * (∑ i, a i * b i) + ∑ i, b i^2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  linarith [Real.sum_mul_le_sqrt_mul_sqrt univ a b]

/-- Short walks between arbitrary vertices, with a real length budget. -/
def ShortPaths (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ x y, ∃ p : G.Walk x y, (p.length : ℝ) ≤ m

private theorem walk_sqrt (F : V → U → ℝ) (hσ : σ^2 = 1)
    (hs : ∀ x y, G.Adj x y → ∑ i, (F x i - σ * F y i)^2 ≤ E)
    {x y : V} (p : G.Walk x y) :
    √(∑ i, (F x i - σ^p.length * F y i)^2) ≤ (p.length : ℝ) * √E := by
  induction p with
  | nil => simp
  | @cons x y z ha p ih =>
    let a := fun i => F x i - σ * F y i
    let b := fun i => σ * (F y i - σ^p.length * F z i)
    have h₁ : √(∑ i, a i^2) ≤ √E := Real.sqrt_le_sqrt (hs x y ha)
    have h₂ : √(∑ i, b i^2) ≤ (p.length : ℝ) * √E := by
      simpa only [b, mul_pow, hσ, one_mul] using ih
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have he : (∑ i, (F x i - σ^(p.length + 1) * F z i)^2) = ∑ i, (a i + b i)^2 := by
      exact sum_congr rfl fun i _ => by dsimp [a, b]; rw [pow_succ]; ring
    rw [he]
    exact (triangle a b).trans (by linarith)

theorem walk_bound (F : V → U → ℝ) (hσ : σ^2 = 1) (hE : 0 ≤ E)
    (hs : ∀ x y, G.Adj x y → ∑ i, (F x i - σ * F y i)^2 ≤ E)
    {x y : V} (p : G.Walk x y) (hp : (p.length : ℝ) ≤ m) :
    ∑ i, (F x i - σ^p.length * F y i)^2 ≤ m^2 * E := by
  have hw := (walk_sqrt F hσ hs p).trans
    (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _))
  have hl := (Real.sqrt_le_iff.mp hw).2
  rwa [mul_pow, Real.sq_sqrt hE] at hl

/-- A failure of parity coloring supplies a short odd closed walk at the chosen vertex. -/
theorem odd_closed [Fintype V] (hp : ShortPaths G m) (hn : ¬ TwoSides G) (x : V) :
    ∃ p : G.Walk x x, Odd p.length ∧ (p.length : ℝ) ≤ 2*m+1 := by
  choose p hlen using hp x
  have he : ∃ u v, G.Adj u v ∧ (p u).length % 2 = (p v).length % 2 := by
    by_contra! he
    apply hn
    refine ⟨univ.filter fun u => (p u).length % 2 = 0, fun u v huv => ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    have := he u v huv
    omega
  obtain ⟨u, v, huv, hpar⟩ := he
  refine ⟨(p u).append (.cons huv (p v).reverse), ?_, ?_⟩
  · rw [Nat.odd_iff, Walk.length_append, Walk.length_cons, Walk.length_reverse]
    omega
  · simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse, Nat.cast_add, Nat.cast_one]
    linarith [hlen u, hlen v]

theorem signless [Fintype V] (hp : ShortPaths G m) (hn : ¬ TwoSides G)
    (F : V → U → ℝ) (hE : 0 ≤ E)
    (hs : ∀ x y, G.Adj x y → ∑ i, (F x i - (-1) * F y i)^2 ≤ E) (x : V) :
    ∑ i, (F x i)^2 ≤ (2*m+1)^2 * E := by
  obtain ⟨p, ho, hl⟩ := odd_closed hp hn x
  refine le_trans ?_ (walk_bound F (by norm_num : (-1:ℝ)^2 = 1) hE hs p hl)
  refine sum_le_sum fun i _ => ?_
  rw [ho.neg_one_pow]
  nlinarith [sq_nonneg (F x i)]

variable [Fintype V]

theorem nonneg (G : SimpleGraph V) (σ : ℝ) (f : V → ℝ) : 0 ≤ energy G σ f := by
  unfold energy edges
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem center [Nonempty V] (f : V → ℝ) (B : ℝ)
    (h : (∑ x, ∑ y, (f x - f y)^2) ≤ (Fintype.card V : ℝ) * B) :
    ∃ c : ℝ, (∑ x, (f x - c)^2) ≤ B := by
  by_contra! hn
  have he : (∑ _y : V, B) < ∑ y, ∑ x, (f x - f y)^2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun y _ => hn (f y)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at he
  exact (not_lt.mpr h) he

end PermutationDecompositions.Energy
