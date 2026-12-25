module

public import Marginals.FactorCore

@[expose] public section

/-!
# Prescribed marginals for random one-factorizations of `K_N`, `4 ∣ N`

`factorization_marginals`: every admissible weight on (edge, colour) pairs within `1/(8(N-1))` of the
constant `1/(N-1)` is exactly the array of probabilities `P(C e = c)` of a random one-factorization.
-/

namespace Marginals
open Finset

/-! ## From edges to ordered pairs of vertices -/

section edges
variable {N : ℕ}

/-- Extension of a function on edges to all unordered pairs, by zero. -/
def ext0 (f : Edge N → ℝ) (z : Sym2 (Fin N)) : ℝ := if h : ¬ z.IsDiag then f ⟨z, h⟩ else 0

/-- A function on edges, as a function on ordered pairs of vertices. -/
def pairs (f : Edge N → ℝ) (x y : Fin N) : ℝ := ext0 f s(x, y)

theorem pairs_comm (f : Edge N → ℝ) (x y : Fin N) : pairs f x y = pairs f y x := by
  simp only [pairs, Sym2.eq_swap]

theorem pairs_self (f : Edge N → ℝ) (x : Fin N) : pairs f x x = 0 := by simp [pairs, ext0]

theorem pairs_of_ne (f : Edge N → ℝ) {x y : Fin N} (h : x ≠ y) :
    pairs f x y = f ⟨s(x, y), by simpa using h⟩ := by simp [pairs, ext0, h]

theorem ext0_edge (f : Edge N → ℝ) (e : Edge N) : ext0 f e.1 = f e := by simp [ext0, e.2]

theorem sum_edge (f : Edge N → ℝ) : ∑ e, f e = ∑ z, ext0 f z := by
  have h1 : ∑ z ∈ univ.filter (fun z : Sym2 (Fin N) => ¬ z.IsDiag), ext0 f z =
      ∑ e : Edge N, ext0 f e.1 := sum_subtype _ (by simp) _
  simp only [ext0_edge] at h1
  rw [← h1, sum_filter]
  exact sum_congr rfl fun z _ => by by_cases h : z.IsDiag <;> simp [ext0, h]

/-- Sum over the edges at a vertex. -/
theorem sum_star (f : Edge N → ℝ) (v : Fin N) :
    ∑ e with v ∈ e.1, f e = ∑ y, pairs f v y := by
  have h1 : ∑ e with v ∈ e.1, f e = ∑ z, if v ∈ z then ext0 f z else 0 := by
    rw [sum_filter, sum_edge]
    exact sum_congr rfl fun z _ => by
      by_cases h : z.IsDiag <;> by_cases h' : v ∈ z <;> simp [ext0, h, h']
  have h2 : univ.filter (fun z : Sym2 (Fin N) => v ∈ z) = univ.image fun y => s(v, y) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨_, Sym2.other_spec' h⟩, fun ⟨y, hy⟩ => hy ▸ Sym2.mem_mk_left v y⟩
  rw [h1, ← sum_filter, h2, sum_image]
  · rfl
  · intro y _ y' _ h
    exact Sym2.congr_right.1 h

/-- Every edge is counted twice among ordered pairs. -/
theorem sum_pairs (f : Edge N → ℝ) : ∑ x, ∑ y, pairs f x y = 2 * ∑ e, f e := by
  have h1 : ∑ x, ∑ y, pairs f x y = ∑ x, ∑ e : Edge N, if x ∈ e.1 then f e else 0 :=
    sum_congr rfl fun x _ => by rw [← sum_star, sum_filter]
  rw [h1, sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨z, hz⟩ := e
  induction z with
  | _ a b =>
    have hab : a ≠ b := by simpa using hz
    have : ∀ x, (if x ∈ s(a, b) then f ⟨s(a, b), hz⟩ else 0) =
        (if x = a then f ⟨s(a, b), hz⟩ else 0) + (if x = b then f ⟨s(a, b), hz⟩ else 0) := by
      intro x
      by_cases h1 : x = a
      · subst h1; simp [hab]
      · simp [h1]
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    ring

/-- The edge colouring defined by a symmetric function of two vertices. -/
def ofPair (K : Fin N → Fin N → Fin (N - 1)) (h : ∀ x y, K x y = K y x) (e : Edge N) : Fin (N - 1) :=
  Sym2.lift ⟨K, h⟩ e.1

theorem ofPair_proper {K : Fin N → Fin N → Fin (N - 1)} (h : IsProperPair K) :
    IsProper (ofPair K h.1) := by
  rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hv, hv'⟩ hc
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hv
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv'
  have h1 : x ≠ v := fun e => he (by simp [e])
  have h2 : y ≠ v := fun e => hf (by simp [e])
  have := h.2 v x y h1 h2 hc
  subst this
  exact hef rfl

end edges

/-! ## The theorem -/

/-- The same theorem with the radius actually given by the proof, `1 / (8 (N-3)) > 1/(8(N-1))`. -/
theorem factorization_marginals_radius {N : ℕ} (hN : 4 ∣ N) (w : Edge N → Fin (N - 1) → ℝ)
    (hedge : ∀ e, ∑ c, w e c = 1) (hvertex : ∀ v c, ∑ e with v ∈ e.1, w e c = 1)
    (hw : ∀ e c, |w e c - 1 / ((N : ℝ) - 1)| ≤ 1 / (8 * ((N : ℝ) - 3))) :
    ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧
      ∀ e c, ∑ C with C.1 e = c, p C = w e c := by
  classical
  obtain ⟨t, ht⟩ := hN
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · obtain rfl : N = 0 := ht
    have hE : IsEmpty (Edge 0) := ⟨fun e => by
      obtain ⟨z, hz⟩ := e
      induction z with
      | _ a b => exact a.elim0⟩
    have : Unique (OneFactorization 0) :=
      ⟨⟨⟨fun e => (hE.false e).elim, fun e => (hE.false e).elim⟩⟩,
        fun C => Subtype.ext (funext fun e => (hE.false e).elim)⟩
    exact ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun e => (hE.false e).elim⟩
  have hN4 : 4 ≤ N := by omega
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hc1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
  have p2 : (0 : ℝ) < N - 1 := by linarith
  have p4 : (0 : ℝ) < N - 3 := by linarith
  have : NeZero (2 * t - 1) := ⟨by omega⟩
  let g : Fin (N - 1) → Edge N → ℝ := fun c e => w e c - 1 / ((N : ℝ) - 1)
  have hge : ∀ e, ∑ c, g c e = 0 := by
    intro e
    simp only [g, sum_sub_distrib, hedge, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc1]
    field_simp; ring
  have hcard : ∀ v : Fin N, ∑ e : Edge N with v ∈ e.1, (1 : ℝ) = N - 1 := by
    intro v
    rw [sum_star fun _ => (1 : ℝ)]
    have : ∀ y, pairs (fun _ : Edge N => (1 : ℝ)) v y = 1 - if v = y then 1 else 0 := by
      intro y
      by_cases h : v = y
      · subst h; simp [pairs_self]
      · simp [pairs_of_ne _ h, h]
    simp [this]
  have key := exists_weights (ι := OneFactorization N) (E := Edge N × Fin (N - 1))
    (fun C e => if C.1 e.1 = e.2 then 1 else 0) (fun e => w e.1 e.2) (by
      intro l
      obtain ⟨K, hK, hle⟩ := exists_col_ge (r := 2 * t - 1) (N := N) ⟨t - 1, by omega⟩ (by omega)
        (l := fun x y c => pairs (fun e => l (e, c)) x y) (G := fun x y c => pairs (g c) x y)
        (fun x y c => pairs_comm _ x y) (fun x c => pairs_self _ x)
        (fun x y c => pairs_comm _ x y) (fun x c => pairs_self _ x)
        (fun x y => by
          by_cases h : x = y
          · subst h; simp [pairs_self]
          · simp only [pairs_of_ne _ h]; exact hge _)
        (fun x c => by
          rw [← sum_star]
          have := hcard x
          simp only [g, sum_sub_distrib, hvertex]
          rw [← sum_congr rfl fun e _ => mul_one (1 / ((N : ℝ) - 1)), ← mul_sum, this]
          field_simp; ring)
        (fun x y c => by
          by_cases h : x = y
          · subst h; rw [pairs_self]; simp only [abs_zero]; positivity
          · rw [pairs_of_ne _ h]; exact hw _ _)
      refine ⟨⟨_, ofPair_proper hK⟩, ?_⟩
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      -- back to edges
      have hR : ∑ x, ∑ y, pairs (fun e => l (e, K x y)) x y =
          2 * ∑ e, l (e, ofPair K hK.1 e) := by
        rw [← sum_pairs]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases h : x = y
        · subst h; simp [pairs_self]
        · rw [pairs_of_ne _ h, pairs_of_ne _ h]; rfl
      have hswap : ∀ F : Fin (N - 1) → Edge N → ℝ, ∑ x, ∑ y, ∑ c, pairs (F c) x y =
          2 * ∑ e, ∑ c, F c e := by
        intro F
        rw [(sum_congr rfl fun x _ => sum_comm).trans sum_comm, sum_congr rfl fun c _ => sum_pairs (F c),
          ← mul_sum, sum_comm]
      have hprod : ∀ x y c, pairs (g c) x y * pairs (fun e => l (e, c)) x y =
          pairs (fun e => g c e * l (e, c)) x y := by
        intro x y c
        by_cases h : x = y
        · subst h; simp [pairs_self]
        · simp only [pairs_of_ne _ h]
      simp only [hprod] at hle
      rw [hR, hswap, hswap] at hle
      have : ∑ e, ∑ c, l (e, c) * w e c =
          (∑ e, ∑ c, l (e, c)) / ((N : ℝ) - 1) + ∑ e, ∑ c, g c e * l (e, c) := by
        simp only [sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun e _ => sum_congr rfl fun c _ => ?_
        simp only [g]; ring
      rw [this]
      have h2 : 2 * (∑ e, ∑ c, l (e, c)) / ((N : ℝ) - 1) = 2 * ((∑ e, ∑ c, l (e, c)) / ((N : ℝ) - 1)) := by
        ring
      rw [h2] at hle
      linarith)
  obtain ⟨p, hp0, hp1, hp⟩ := key
  refine ⟨p, hp0, hp1, fun e c => ?_⟩
  rw [← hp (e, c), sum_filter]
  exact sum_congr rfl fun C _ => by simp

/-- **Theorem 1.8(b) of the article.** Let `w` be a real weight on the pairs (edge of `K_N`, colour), with
`N - 1` colours, of sum `1` over the colours at each edge and of sum `1` over the edges at `v` for
each vertex `v` and each colour, with `|w e c - 1/(N-1)| ≤ 1/(8(N-1))`.
Then there is a probability distribution `p` on the one-factorizations of `K_N` such that, for every
edge `e` and colour `c`, the probability that `e` has colour `c` is exactly `w e c`. -/
theorem factorization_marginals {N : ℕ} (hN : 4 ∣ N) (w : Edge N → Fin (N - 1) → ℝ)
    (hedge : ∀ e, ∑ c, w e c = 1) (hvertex : ∀ v c, ∑ e with v ∈ e.1, w e c = 1)
    (hw : ∀ e c, |w e c - 1 / ((N : ℝ) - 1)| ≤ 1 / (8 * ((N : ℝ) - 1))) :
    ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧
      ∀ e c, ∑ C with C.1 e = c, p C = w e c := by
  refine factorization_marginals_radius hN w hedge hvertex fun e c => (hw e c).trans ?_
  have h4 : 4 ≤ N := by have := c.pos; omega
  have h4' : (4 : ℝ) ≤ N := by exact_mod_cast h4
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

end Marginals
