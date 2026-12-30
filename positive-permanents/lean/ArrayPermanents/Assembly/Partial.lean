module

public import ArrayPermanents.Assembly.Scale

@[expose] public section

/-! Summation of the sectors at the two partial-length accuracies. -/

namespace ArrayPermanents.Assembly

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Bundles Caps Multi

variable {d n k q : ℕ} {w : Weights d n} {u : Bundle d n}
  {A : Finset (Bundle d n)} {α ε δ t C R : ℝ}


theorem Bounds.remainder (h : Bounds w A α ε C R δ) (hk : k ≤ n) {D : ℝ} (hD : 0 ≤ D)
    (hu : ∀ u ∈ A, u ≠ origin d n → ‖sector w k ⌊α*n⌋₊ u‖ ≤ D) :
    |normalized w k - 1 - correction w k| ≤
      1/(n:ℝ)^d + C/(n:ℝ)^(d-2) + 2*n*D := by
  let X := sector w k ⌊α*n⌋₊
  let v := origin d n
  have he : ‖∑ u ∈ A.erase v, X u‖ ≤ 2*n*D := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun u hm => hu u (mem_erase.mp hm).2 (mem_erase.mp hm).1)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card (erase_subset v A)).trans h.count) hD
  have ht := h.total k hk
  have hx : (normalized w k:ℂ) - 1 - (correction w k:ℂ) =
      ((normalized w k:ℂ) - ∑ u ∈ A, X u) + (X v - 1 - (correction w k:ℂ)) +
      ∑ u ∈ A.erase v, X u := by
    rw [← add_sum_erase _ X (show v ∈ A from h.cover.center)]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sub,
    Complex.ofReal_one,hx]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ht (h.center _ hk))) he)

theorem Bounds.refined (h : Bounds w A α ε C R δ) (hR : 0 < R) (hk : k+2 ≤ n) :
    |normalized w k - 1 - correction w k| ≤ (1+C+2*R)/(n:ℝ)^(d-2) := by
  have hd := h.dim
  have hn := h.size
  rw [add_div,add_div]
  refine (h.remainder (by omega) (by positivity : 0 ≤ R/(n:ℝ)^d)
    (fun u hu hx => (h.outside _ hu hx).2.2 _ hk)).trans ?_
  exact add_le_add (add_le_add (power_compare hn (by omega) zero_le_one) le_rfl)
    (power_count hd hn hR.le)

theorem Bounds.ordinary (h : Bounds w A α ε C R δ) (hC : 0 < C) (hR : 0 < R)
    (hk : k < n) :
    |normalized w k - 1| ≤ (1+C+2*R+1)/Real.sqrt ((n:ℝ)^(d-2)) := by
  have hd := h.dim
  have hn := h.size
  have hh := h.remainder hk.le (by positivity : 0 ≤ R/Real.sqrt ((n:ℝ)^d))
    (fun u hu hx => (h.outside _ hu hx).2.1 _ hk)
  rw [root_count hd hn] at hh
  rw [add_div,add_div,add_div]
  refine (le_trans ?_ (abs_add_le (normalized w k - 1 - correction w k) (correction w k))).trans ?_
  · rw [sub_add_cancel]
  exact add_le_add (hh.trans (add_le_add (add_le_add
    (power_root hd hn (by omega) zero_le_one) (power_root hd hn (by omega) hC.le)) le_rfl))
    ((correction_bound hd hn h.valid hk.le).trans (power_root hd hn le_rfl zero_le_one))

theorem partials (h : Uniform d) : PartialHigher d ∧ PartialCorrection d := by
  obtain ⟨α,ε,C,R,_,hC,hR,ht⟩ := h
  obtain ⟨N,hN,hs⟩ := ht 1 one_pos
  refine ⟨⟨1+C+2*R+1,by positivity,N,hN,?_⟩,⟨1+C+2*R,by positivity,N+1,by omega,?_⟩⟩
  · intro n hn w hw k hk
    obtain ⟨A,hA⟩ := hs n hn w hw
    exact hA.ordinary hC hR hk
  intro n hn w hw k hk
  obtain ⟨A,hA⟩ := hs n (by omega) w hw
  exact hA.refined hR hk

end

end ArrayPermanents.Assembly
