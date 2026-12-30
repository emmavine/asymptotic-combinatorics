module

public import SteinerMaxima.Mean.Phase
public import SteinerMaxima.FreeRows.Estimate

@[expose] public section

/-! Uniform approximation of the cubic term by the free product. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned FreeRows

namespace Mean

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {W : Weights n} {e c τ : ℝ} {H : Site n}

lemma addTri_card (p : Tri n) (H : Site n) :
    (addTri p H).card ≤ H.card+3 := by
  have := card_insert_le p.2.2 H
  have := card_insert_le p.2.1 (insert p.2.2 H)
  have := card_insert_le p.1 (insert p.2.1 (insert p.2.2 H))
  unfold addTri
  omega

lemma free_step (u : Phase n) {i : Fin n} (hi : i ∉ H) :
    free u H = conj (u i) * free u (insert i H) := by
  have he := fresh_initial u H ∅ i hi (notMem_empty _)
  simpa [initial] using he

lemma free_three (u : Phase n) (p : Tri n)
    (h : apart p ∧ p.1 ∉ H ∧ p.2.1 ∉ H ∧ p.2.2 ∉ H) :
    free u H = conj (phase3 u p) * free u (addTri p H) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨⟨hxy,hxz,hyz⟩,hx,hy,hz⟩ := h
  have hy' : y ∉ insert z H := by simp [hy,hyz]
  have hx' : x ∉ insert y (insert z H) := by simp [hx,hxy,hxz]
  rw [free_step u hz, free_step u hy', free_step u hx']
  simp only [phase3,addTri,map_mul]
  ring

variable {G : Field n} {C E B : ℝ} {b : ℂ}

lemma replace_free (hu : ∀ i, ‖u i‖ ≤ 2) (hb : ‖free u H‖ ≤ B)
    (he : 0 ≤ E) (p : Tri n) (hg : ‖G (addTri p H) ∅‖ ≤ C)
    (hi : ‖G (addTri p H) ∅ - free u (addTri p H) * b‖ ≤ E) :
    ‖conj (phase3 u p) * G (addTri p H) ∅ - free u H * b‖ ≤
      8 * E + hit H p * (8*C+B*‖b‖) := by
  unfold hit
  split
  next hp =>
    rw [zero_mul, add_zero, free_three u p hp, mul_assoc, ← mul_sub, norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_phase hu p) hi (norm_nonneg _) (by norm_num)
  rw [one_mul]
  refine (norm_sub_le _ _).trans ((le_trans ?_ (le_add_of_nonneg_left (by positivity))))
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact add_le_add (mul_le_mul (norm_phase hu p) hg (norm_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

lemma Match.compare (h : Match W e u t τ) (hm : Control u t τ) (hn : 0 < n)
    (hb : ‖free u H‖ ≤ B) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hg : ∀ I : Site n, I.card ≤ H.card+3 → ‖G I ∅‖ ≤ C)
    (hi : ∀ I : Site n, I.card ≤ H.card+3 → ‖G I ∅ - free u I * b‖ ≤ E) :
    ‖cubic u t G H - (e:ℂ) * (free u H * b)‖ ≤
      10^10/n * (8*C) + 50*Real.sqrt τ*C + (8*E + (3+3*(H.card:ℝ))/n*(8*C+B*‖b‖)) := by
  let L (p : Tri n) := G (addTri p H) ∅
  have hc' (p : Tri n) : ‖L p‖ ≤ C := hg _ (addTri_card p H)
  have he₁ : cubic u t G H = ∑ p, (ker t p)^2 * phase3 u p * L p := by
    simp only [Fintype.sum_prod_type, cubic, ker, phase3, L, addTri]
  have he₂ : (e:ℂ) * (free u H * b) = ∑ p, (val W p : ℂ) * (free u H * b) := by
    rw [← sum_mul, ← Complex.ofReal_sum, h.unit]
  rw [he₁,he₂]
  let S := ∑ p, (val W p : ℂ) * phase3 u p * L p
  let T := ∑ p, (val W p : ℂ) * conj (phase3 u p) * L p
  refine (norm_sub_le_norm_sub_add_norm_sub _ T _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ S _).trans (add_le_add ?_ ?_)) ?_)
  · unfold S
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.square hm.rows hn) (by positivity :
      0 ≤ 8*C))
    rw [← sum_sub_distrib, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_phase hm.bounded p) (hc' p)
      (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  · unfold T S
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.conjugate hm hn) hc)
    rw [← sum_sub_distrib, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h.pos p)]
    exact mul_le_mul_of_nonneg_left (hc' p) (mul_nonneg (h.pos p) (norm_nonneg _))
  · unfold T
    have hB := (norm_nonneg _).trans hb
    have hb' := h.hit_bound hn H
    have hx : (∑ p, val W p) * (8*E) ≤ 8*E := by
      rw [h.unit]
      exact mul_le_of_le_one_left (by positivity) h.small
    refine le_trans ?_ (add_le_add hx (mul_le_mul_of_nonneg_right hb'
      (by positivity : 0 ≤ 8*C+B*‖b‖)))
    rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    rw [mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h.pos p), mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (replace_free hm.bounded hb he p (hc' p) (hi _ (addTri_card p H))) (h.pos p)

end Mean

end

end SteinerMaxima
