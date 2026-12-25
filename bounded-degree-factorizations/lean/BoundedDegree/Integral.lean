module

public import BoundedDegree.Defs

@[expose] public section

/-!
# The exact contour representation of the number of `a`-factors

The integral over the circle of radius `r` is replaced by the average over the `M`-th roots of unity, `M ≥ N`, which
is exact. This is the starting identity of sections 6 to 9.
-/

namespace BoundedDegree

open Finset
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- Orthogonality of the roots of unity. -/
lemma sum_root_pow {M m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) :
    ∑ k : Fin M, (ζ ^ k.val) ^ m = if M ∣ m then (M : ℂ) else 0 := by
  have e : ∑ k : Fin M, (ζ ^ k.val) ^ m = ∑ k ∈ range M, (ζ ^ m) ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ k) ^ m)]
    exact sum_congr rfl fun k _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).2 h]; simp
  · have h1 : ζ ^ m ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd m).1 h1)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

/-- The weight of an edge at the point `z`. -/
def edgeW (z : Fin N → ℂ) (e : Sym2 (Fin N)) : ℂ := ∏ v, if v ∈ e then z v else 1

lemma prod_edgeW (z : Fin N → ℂ) (H : SimpleGraph (Fin N)) :
    ∏ e ∈ H.edgeFinset, edgeW z e = ∏ v, z v ^ H.degree v := by
  unfold edgeW
  rw [prod_comm]
  refine prod_congr rfl fun v _ => ?_
  rw [prod_ite, prod_const_one, mul_one, prod_const, ← H.incidenceFinset_eq_filter,
    H.card_incidenceFinset_eq_degree]

lemma prod_one_add_edges (G : SimpleGraph (Fin N)) (w : Sym2 (Fin N) → ℂ) :
    ∏ e ∈ G.edgeFinset, (1 + w e)
      = ∑ H ∈ univ.filter (fun H : SimpleGraph (Fin N) => H ≤ G), ∏ e ∈ H.edgeFinset, w e := by
  rw [prod_one_add]
  symm
  refine sum_bij (fun H _ => H.edgeFinset) (fun H hH => ?_) (fun H _ K _ h => ?_) (fun S hS => ?_)
    (fun H _ => rfl)
  · rw [mem_powerset, SimpleGraph.edgeFinset_subset_edgeFinset]
    exact (mem_filter.1 hH).2
  · exact SimpleGraph.edgeFinset_inj.1 h
  · rw [mem_powerset] at hS
    have hsub : (S : Set (Sym2 (Fin N))) ⊆ G.edgeSet := fun e he => SimpleGraph.mem_edgeFinset.1 (hS he)
    have he : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))).edgeSet = S := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.2 fun e h1 h2 => G.not_isDiag_of_mem_edgeSet (hsub h1) h2
    refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← SimpleGraph.edgeSet_subset_edgeSet, he]; exact hsub
    · rw [← coe_inj, SimpleGraph.coe_edgeFinset, he]

lemma isRegular_iff_degree {H : SimpleGraph (Fin N)} {a : ℕ} : IsRegular H a ↔ ∀ v, H.degree v = a := by
  refine forall_congr' fun v => ?_
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

/-- **Contour representation.** For every radius `r ≠ 0`,
`Z_a(G) = E_x ∏_{uv ∈ G} (1 + r² x_u x_v) / ∏_v (r x_v)^a`, `x` uniform in the `M`-th roots of unity. -/
theorem card_factors_eq_sum (G : SimpleGraph (Fin N)) {a M : ℕ} (hN : N ≤ M) (ha : a < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {r : ℂ} (hr : r ≠ 0) :
    (Zf G a : ℂ) * (M : ℂ) ^ N
      = ∑ x : Fin N → Fin M,
          (∏ e ∈ G.edgeFinset, (1 + r ^ 2 * edgeW (fun v => ζ ^ (x v).val) e))
            * ∏ v, (ζ ^ (x v).val) ^ (M - a) * (r ^ a)⁻¹ := by
  set z : (Fin N → Fin M) → Fin N → ℂ := fun x v => ζ ^ (x v).val with hz
  have hterm : ∀ H : SimpleGraph (Fin N),
      ∑ x : Fin N → Fin M, (∏ e ∈ H.edgeFinset, r ^ 2 * edgeW (z x) e) * ∏ v, z x v ^ (M - a) * (r ^ a)⁻¹
        = if IsRegular H a then (M : ℂ) ^ N else 0 := by
    intro H
    have e1 : ∀ x : Fin N → Fin M,
        (∏ e ∈ H.edgeFinset, r ^ 2 * edgeW (z x) e) * ∏ v, z x v ^ (M - a) * (r ^ a)⁻¹
          = ((r ^ 2) ^ H.edgeFinset.card * ((r ^ a)⁻¹) ^ N) * ∏ v, z x v ^ (H.degree v + (M - a)) := by
      intro x
      rw [prod_mul_distrib, prod_const, prod_edgeW, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      simp only [pow_add, prod_mul_distrib]
      ring
    rw [sum_congr rfl fun x _ => e1 x, ← mul_sum]
    have e2 : ∑ x : Fin N → Fin M, ∏ v, z x v ^ (H.degree v + (M - a))
        = ∏ v, ∑ k : Fin M, (ζ ^ k.val) ^ (H.degree v + (M - a)) :=
      (Fintype.prod_sum fun v (k : Fin M) => (ζ ^ k.val) ^ (H.degree v + (M - a))).symm
    have hiff : ∀ v, M ∣ H.degree v + (M - a) ↔ H.degree v = a := by
      intro v
      have hd : H.degree v < M := by
        have h := H.degree_lt_card_verts v
        rw [Fintype.card_fin] at h
        omega
      constructor
      · rintro ⟨q, hq⟩
        have h1 : q ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hq
          omega
        have h2 : q < 2 := by
          by_contra h
          have := Nat.mul_le_mul_left M (not_lt.1 h)
          omega
        have h3 : q = 1 := by omega
        rw [h3, mul_one] at hq
        omega
      · intro h
        exact ⟨1, by omega⟩
    rw [e2, prod_congr rfl fun v _ => sum_root_pow (m := H.degree v + (M - a)) hζ]
    split_ifs with h
    · rw [isRegular_iff_degree] at h
      rw [prod_congr rfl fun v _ => if_pos ((hiff v).2 (h v)), prod_const, card_univ, Fintype.card_fin]
      have hsum : 2 * H.edgeFinset.card = N * a := by
        rw [← H.sum_degrees_eq_twice_card_edges, sum_congr rfl fun v _ => h v, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul]
      have hc : (r ^ 2) ^ H.edgeFinset.card * ((r ^ a)⁻¹) ^ N = 1 := by
        rw [← pow_mul, hsum, inv_pow, ← pow_mul, mul_comm a, mul_inv_cancel₀ (pow_ne_zero _ hr)]
      rw [hc, one_mul]
    · rw [isRegular_iff_degree] at h
      obtain ⟨v, hv⟩ := not_forall.1 h
      rw [prod_eq_zero (mem_univ v) (if_neg fun hd => hv ((hiff v).1 hd)), mul_zero]
  have hexp : ∀ x : Fin N → Fin M,
      (∏ e ∈ G.edgeFinset, (1 + r ^ 2 * edgeW (z x) e)) * ∏ v, z x v ^ (M - a) * (r ^ a)⁻¹
        = ∑ H ∈ univ.filter (fun H : SimpleGraph (Fin N) => H ≤ G),
            (∏ e ∈ H.edgeFinset, r ^ 2 * edgeW (z x) e) * ∏ v, z x v ^ (M - a) * (r ^ a)⁻¹ := by
    intro x
    rw [prod_one_add_edges, sum_mul]
  rw [sum_congr rfl fun x _ => hexp x, sum_comm, sum_congr rfl fun H _ => hterm H, sum_ite, sum_const_zero,
    add_zero, sum_const, nsmul_eq_mul, filter_filter]
  rfl

end

end BoundedDegree
