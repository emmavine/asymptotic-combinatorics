module

public import BoundedDegree.Local.Polymers.Step

@[expose] public section

/-!
# The identity `Ŵ = e^g · Z` (§ 7 of the article)
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local Filter Matrix
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {G : SimpleGraph (Fin N)} {j a Δ : ℕ} {x : ℝ}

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

/-- `∑ B_uv η_u η_v = ∑ B_uv ξ_u ξ_v` when the rows of `B` sum to zero. -/
lemma quad_shift (hG : IsRegular G j) (hj : 0 < j) (hN : 0 < N) (z : Fin N → ℂ) (m : ℂ) :
    ∑ u, ∑ v, (Bm G j u v : ℂ) * (z u - m) * (z v - m) = ∑ u, ∑ v, (Bm G j u v : ℂ) * z u * z v := by
  have row : ∀ u, ∑ v, (Bm G j u v : ℂ) = 0 := by
    intro u
    have : ∑ v, Bm G j u v = 0 := by
      have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
      have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp only [Bm, Matrix.of_apply]
      rw [sum_sub_distrib, ← sum_div, adj_row hG, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    exact_mod_cast this
  have col : ∀ v, ∑ u, (Bm G j u v : ℂ) = 0 := by
    intro v
    rw [← row v]
    refine sum_congr rfl fun u _ => ?_
    have := (Bm_herm G j).apply u v
    rw [star_trivial] at this
    rw [this]
  have e : ∀ u v, (Bm G j u v : ℂ) * (z u - m) * (z v - m)
      = (Bm G j u v : ℂ) * z u * z v - (m * z u) * (Bm G j u v : ℂ) - (Bm G j u v : ℂ) * (m * z v)
        + (Bm G j u v : ℂ) * m ^ 2 := fun u v => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have z1 : ∑ u, ∑ v, (m * z u) * (Bm G j u v : ℂ) = 0 :=
    sum_eq_zero fun u _ => by rw [← mul_sum, row, mul_zero]
  have z2 : ∑ u, ∑ v, (Bm G j u v : ℂ) * (m * z v) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun v _ => by rw [← sum_mul, col, zero_mul]
  have z3 : ∑ u, ∑ v, (Bm G j u v : ℂ) * m ^ 2 = 0 :=
    sum_eq_zero fun u _ => by rw [← sum_mul, row, zero_mul]
  rw [z1, z2, z3]
  ring

lemma quad_Bm (G : SimpleGraph (Fin N)) (j : ℕ) (z : Fin N → ℂ) :
    ∑ u, ∑ v, (Bm G j u v : ℂ) * z u * z v
      = 2 * (∑ e ∈ G.edgeFinset, edgeW z e) / j - (∑ v, z v) ^ 2 / N := by
  have e : ∀ u v, (Bm G j u v : ℂ) * z u * z v
      = (G.adjMatrix ℝ u v : ℂ) * z u * z v / j - z u * z v / N := by
    intro u v
    simp only [Bm, Matrix.of_apply]
    push_cast; ring
  simp only [e, sum_sub_distrib, ← sum_div]
  rw [sum_adj, sq, sum_mul_sum]

lemma muSum (G : SimpleGraph (Fin N)) (j : ℕ) (z : Fin N → ℂ) :
    ∑ k, (muu G j k : ℂ) * (∑ u, (bb G j k u : ℂ) * z u) ^ 2 = ∑ u, ∑ v, (Bm G j u v : ℂ) * z u * z v := by
  rw [← specMat_quad (bb G j) (fun k => (muu G j k : ℂ)) z]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have : specMat (bb G j) (fun k => (muu G j k : ℂ)) u v = (Bm G j u v : ℂ) := by
    rw [Bm_spec]
    unfold specMat
    push_cast
    rfl
  rw [this]

/-- The representation `Ŵ = e^g · Z`. -/
lemma What_eq (h : Loc0 Δ j a x) (hG : IsRegular G j) (hN : 0 < N) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T)
    (hT : T * R0 Δ ^ 2 ≤ j) {δ : ℝ} (δ0 : 0 ≤ δ) (δk : δ ≤ kap Δ) (hO : Op δ (Sm G j a x t))
    (hsmall : ∀ k, ‖t * VV j a x * muu G j k‖ ≤ 1 / 2) :
    What G j a x t = cexp (-(∑ k, Complex.log (1 - t * VV j a x * muu G j k)) / 2) * Zf G j a x t univ := by
  have hj := j_pos h
  set D := Dt G j a h t T ht hT with hD
  set L := ∑ k, Complex.log (1 - t * VV j a x * muu G j k) with hL
  have key : Zf G j a x t univ = cexp (L / 2) * (Wc G j a t x / psi j a x ^ N) := by
    rw [← Zf_eq G j a h t T ht hT]
    unfold Sys.Z Sys.T
    have integ := D.integrable_f δ0 δk univ 0 ∅ hO (θ := 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have mp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => arc) (fun _ => γ)).symm
    have i2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        D.f univ 0 (Sm G j a x t) 1 ∅ (fun v => (p.1 v, p.2 v)))
        ((Measure.pi fun _ => arc).prod (Measure.pi fun _ => γ)) :=
      (mp.integrable_comp_of_integrable integ)
    have e1 : ∫ s, D.f univ 0 (Sm G j a x t) 1 ∅ s ∂(Measure.pi fun _ => D.μ)
        = ∫ p : (Fin N → ℝ) × (Fin N → ℝ), D.f univ 0 (Sm G j a x t) 1 ∅ (fun v => (p.1 v, p.2 v))
          ∂((Measure.pi fun _ => arc).prod (Measure.pi fun _ => γ)) :=
      (mp.integral_comp' (D.f univ 0 (Sm G j a x t) 1 ∅)).symm
    rw [e1, integral_prod _ i2, Wc]
    have : cexp (L / 2) * ((∫ φ, Wf G j a t x φ ∂(Measure.pi fun _ => arc)) / psi j a x ^ N)
        = ∫ φ, cexp (L / 2) * (Wf G j a t x φ / psi j a x ^ N) ∂(Measure.pi fun _ => arc) := by
      rw [integral_const_mul, integral_div]
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    set z : Fin N → ℂ := fun v => Xi j a (φ v) with hz
    set c : ℂ := (∏ v, rho j a x (φ v)) * ∏ e ∈ G.edgeFinset, (1 + Rf G j a t e φ) with hc
    have eE : D.E univ = G.edgeFinset := by
      ext e
      rw [mem_E']
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => mem_univ _⟩⟩
    have ef : ∀ w : Fin N → ℝ, D.f univ 0 (Sm G j a x t) 1 ∅ (fun v => (φ v, w v))
        = c * cexp ((1 / 2) * ∑ u, ∑ v, specMat (bb G j)
              (fun k => t * muu G j k / (1 - t * VV j a x * muu G j k)) u v
            * (eta j a x (φ u) + I * sig j a x * w u) * (eta j a x (φ v) + I * sig j a x * w v)) := by
      intro w
      have : D.f univ 0 (Sm G j a x t) 1 ∅ (fun v => (φ v, w v))
          = (∏ v, rho j a x (φ v)) * (∏ v : Fin N, zet j a x (φ v) (w v) ^ (0:ℕ))
            * cexp ((1 / 2) * ∑ u, ∑ v, Sm G j a x t u v * zet j a x (φ u) (w u) * zet j a x (φ v) (w v))
            * (∏ e ∈ (∅ : Finset (Sym2 (Fin N))), Rf G j a t e φ)
            * ∏ e ∈ D.E univ, (1 + ((1:ℝ) : ℂ) * Rf G j a t e φ) := rfl
      rw [this, eE]
      simp only [pow_zero, prod_const_one, mul_one, prod_empty, Complex.ofReal_one, one_mul, hc]
      unfold Sm lamt zet
      ring
    simp only [ef]
    rw [integral_const_mul, complete_square (bb G j) (muu G j) t (VV j a x) (sig j a x) (sig_sq j a x)
      hsmall (fun v => eta j a x (φ v)), ← hL, muSum]
    have q : ∑ u, ∑ v, (Bm G j u v : ℂ) * eta j a x (φ u) * eta j a x (φ v)
        = 2 * (∑ e ∈ G.edgeFinset, edgeW z e) / j - (∑ v, z v) ^ 2 / N := by
      rw [← quad_Bm G j z, ← quad_shift hG hj hN z (mm j a x)]
      rfl
    rw [q]
    have pr : ∏ v, rho j a x (φ v)
        = (∏ v, dens (a / j) j a (φ v)) * cexp (x * ∑ v, z v) / psi j a x ^ N := by
      unfold rho
      rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_sum,
        Complex.exp_sum]
    have pR : ∏ e ∈ G.edgeFinset, (1 + Rf G j a t e φ)
        = (∏ e ∈ G.edgeFinset, (1 + t * edgeW z e / j))
          * cexp (-(t * (∑ e ∈ G.edgeFinset, edgeW z e) / j)) := by
      have : ∀ e ∈ G.edgeFinset, 1 + Rf G j a t e φ
          = (1 + t * edgeW z e / j) * cexp (-(t * edgeW z e / j)) := by
        intro e he
        unfold Rf yy
        rw [if_pos he]
        simp only [hz]
        ring
      rw [prod_congr rfl this, prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib, ← sum_div, ← mul_sum]
    have ex : cexp (x * (∑ v, z v) - t / (2 * N) * (∑ v, z v) ^ 2)
        = cexp (x * ∑ v, z v) * cexp (-(t * (∑ e ∈ G.edgeFinset, edgeW z e) / j))
          * cexp (t / 2 * (2 * (∑ e ∈ G.edgeFinset, edgeW z e) / j - (∑ v, z v) ^ 2 / N)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have wf : Wf G j a t x φ = (∏ v, dens (a / j) j a (φ v))
        * cexp (x * (∑ v, z v) - t / (2 * N) * (∑ v, z v) ^ 2)
        * ∏ e ∈ G.edgeFinset, (1 + t * edgeW z e / j) := rfl
    rw [wf, ex, hc, pr, pR]
    ring
  unfold What
  rw [key, ← mul_assoc, ← Complex.exp_add, show -L / 2 + L / 2 = 0 by ring, Complex.exp_zero, one_mul]

end

end BoundedDegree.Local.Polymers
