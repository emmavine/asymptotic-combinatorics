module

public import LargeDegrees.Spectral.Defs

@[expose] public section

/-!
# The mean-field bound

For unit complex numbers `z_v` with `∑ z_v = M`: `∑_{uv ∈ E} (1 - Re (z_u z_v)) ≥ (s - r)/2 · (N - |M|²/N)`.
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local
open scoped Classical

noncomputable section

variable {N s d : ℕ}

/-- Copied from `BoundedDegree.Local.Polymers.sum_adj`. -/
lemma sum_adj (G : SimpleGraph (Fin N)) (z : Fin N → ℂ) :
    ∑ u, ∑ v, (G.adjMatrix ℝ u v : ℂ) * z u * z v = 2 * ∑ e ∈ G.edgeFinset, edgeW z e := by
  set F : Finset (Fin N × Fin N) := univ.filter fun p => G.Adj p.1 p.2 with hF
  have h1 : ∑ u, ∑ v, (G.adjMatrix ℝ u v : ℂ) * z u * z v = ∑ p ∈ F, edgeW z s(p.1, p.2) := by
    rw [← Fintype.sum_prod_type', hF, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hp : G.Adj p.1 p.2
    · rw [if_pos hp, if_pos hp, edgeW_mk z hp.ne, Complex.ofReal_one, one_mul]
    · rw [if_neg hp, if_neg hp, Complex.ofReal_zero, zero_mul, zero_mul]
  have maps : ∀ p ∈ F, s(p.1, p.2) ∈ G.edgeFinset := fun p hp => by
    rw [SimpleGraph.mem_edgeFinset]; exact (mem_filter.1 hp).2
  rw [h1, ← sum_fiberwise_of_maps_to' maps (edgeW z), mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 1
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have : F.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨p, q⟩
      simp only [hF, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [this, card_pair (by simp [he.ne])]
    norm_num

lemma adj_row {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (u : Fin N) : ∑ v, G.adjMatrix ℝ u v = s := by
  have h := isRegular_iff_degree.1 hG u
  simp only [SimpleGraph.adjMatrix_apply]
  rw [sum_boole, ← h, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

lemma two_card_edges {G : SimpleGraph (Fin N)} (hG : IsRegular G s) : 2 * G.edgeFinset.card = N * s := by
  rw [← G.sum_degrees_eq_twice_card_edges, sum_congr rfl fun v _ => isRegular_iff_degree.1 hG v, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]

/-- The quadratic form splits along the constant vector. -/
lemma quad_split {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (y : Fin N → ℝ) (m : ℝ) (hy : ∑ v, y v = 0) :
    quad G (fun v => m + y v) = s * N * m ^ 2 + quad G y := by
  have hcol : ∀ v, ∑ u, G.adjMatrix ℝ u v = s := fun v => by
    rw [← adj_row hG v]
    exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have e : ∀ u v, G.adjMatrix ℝ u v * ((m + y u) * (m + y v))
      = m ^ 2 * G.adjMatrix ℝ u v + m * (y u * G.adjMatrix ℝ u v) + m * (y v * G.adjMatrix ℝ u v)
        + G.adjMatrix ℝ u v * (y u * y v) := fun u v => by ring
  unfold quad
  simp only [e, sum_add_distrib]
  have h1 : ∑ u, ∑ v, m ^ 2 * G.adjMatrix ℝ u v = s * N * m ^ 2 := by
    simp only [← mul_sum, adj_row hG, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : ∑ u, ∑ v, m * (y u * G.adjMatrix ℝ u v) = 0 := by
    simp only [← mul_sum, adj_row hG]
    rw [← sum_mul, hy]; ring
  have h3 : ∑ u, ∑ v, m * (y v * G.adjMatrix ℝ u v) = 0 := by
    rw [sum_comm]
    simp only [← mul_sum, hcol]
    rw [← sum_mul, hy]; ring
  rw [h1, h2, h3]; ring

lemma sum_sq_split (hN : 0 < N) (x : Fin N → ℝ) :
    ∑ v, (x v - (∑ w, x w) / N) = 0 ∧
      ∑ v, (x v - (∑ w, x w) / N) ^ 2 = ∑ v, x v ^ 2 - (∑ w, x w) ^ 2 / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set M := ∑ w, x w with hM
  constructor
  · rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hM]
    field_simp; ring
  · have e : ∀ v, (x v - M / N) ^ 2 = x v ^ 2 - 2 * (M / N) * x v + (M / N) ^ 2 := fun v => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hM]
    field_simp; ring

/-- `|xᵀAx - s M²/N| ≤ r (|x|² - M²/N)`, `M = ∑ x`. -/
lemma quad_bound (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) {r : ℝ} (hr : SpecBound G r)
    (x : Fin N → ℝ) :
    |quad G x - s * (∑ w, x w) ^ 2 / N| ≤ r * (∑ v, x v ^ 2 - (∑ w, x w) ^ 2 / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨h1, h2⟩ := sum_sq_split hN x
  set M := ∑ w, x w with hM
  have h3 := quad_split hG (fun v => x v - M / N) (M / N) h1
  have h4 := hr _ h1
  rw [h2] at h4
  have e : (fun v => M / N + (x v - M / N)) = x := funext fun v => by ring
  rw [e] at h3
  have h5 : quad G x - s * M ^ 2 / N = quad G (fun v => x v - M / N) := by
    rw [h3]; field_simp; ring
  rw [h5]; exact h4

/-- **Mean-field bound.** -/
theorem mean_field (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) {r : ℝ}
    (hr : SpecBound G r) (z : Fin N → ℂ) (hz : ∀ v, ‖z v‖ = 1) :
    (s - r) / 2 * (N - ‖∑ v, z v‖ ^ 2 / N) ≤ ∑ e ∈ G.edgeFinset, (1 - (edgeW z e).re) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := congrArg Complex.re (sum_adj G z)
  have e1 : (2 * ∑ e ∈ G.edgeFinset, edgeW z e).re = 2 * ∑ e ∈ G.edgeFinset, (edgeW z e).re := by
    rw [Complex.mul_re, Complex.re_sum]; simp
  have e2 : (∑ u, ∑ v, (G.adjMatrix ℝ u v : ℂ) * z u * z v).re
      = quad G (fun v => (z v).re) - quad G (fun v => (z v).im) := by
    simp only [quad, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e1, e2] at h1
  have ha := (abs_le.1 (quad_bound hN hG hr fun v => (z v).re)).2
  have hb := (abs_le.1 (quad_bound hN hG hr fun v => (z v).im)).1
  have hab : ∑ v, (z v).re ^ 2 + ∑ v, (z v).im ^ 2 = N := by
    rw [← sum_add_distrib, sum_congr rfl fun v _ => show (z v).re ^ 2 + (z v).im ^ 2 = 1 by
      have := hz v
      rw [← Complex.sq_norm_sub_sq_re, this]; ring]
    simp
  have hM : ‖∑ v, z v‖ ^ 2 = (∑ v, (z v).re) ^ 2 + (∑ v, (z v).im) ^ 2 := by
    rw [← Complex.re_sum, ← Complex.im_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hE : (G.edgeFinset.card : ℝ) = N * s / 2 := by
    have : (2 : ℝ) * G.edgeFinset.card = N * s := by exact_mod_cast two_card_edges hG
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hE, hM]
  set A := ∑ v, (z v).re with hA
  set B := ∑ v, (z v).im with hB
  set a2 := ∑ v, (z v).re ^ 2
  set b2 := ∑ v, (z v).im ^ 2
  have hBn : 0 ≤ B ^ 2 / N := by positivity
  have hsB : 0 ≤ s * (B ^ 2 / N) := by positivity
  have k1 : s * A ^ 2 / N = s * (A ^ 2 / N) := by ring
  have k2 : s * B ^ 2 / N = s * (B ^ 2 / N) := by ring
  rw [k1] at ha
  rw [k2] at hb
  have k3 : (A ^ 2 + B ^ 2) / N = A ^ 2 / N + B ^ 2 / N := by ring
  rw [k3]
  have hb2 : b2 = N - a2 := by linarith
  rw [hb2] at hb
  nlinarith

end

end LargeDegrees.Spectral
