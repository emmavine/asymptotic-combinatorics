module

public import BlockLaws.Comparison.Lattice.Bounds

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {n D i j k M m r : ℕ} {A B : Array3 n D} {l : Mark D} {U W : Frame D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {a b e τ : ℝ}

theorem scalar_lower {z w x J : ℝ} (he : e ≤ 1/32) (hw : 0 ≤ w) (hJ : 0 ≤ J)
    (hx : x ≤ J) (h : |x*w-1| ≤ 17*e) (hl : (1-4*e)*w ≤ z) :
    1-21*e ≤ J*z := by
  have hp : 0 ≤ 1-4*e := by linarith
  calc
    _ ≤ (1-4*e)*(1-17*e) := by nlinarith [sq_nonneg e]
    _ ≤ (1-4*e)*(x*w) := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h).1]) hp
    _ = x*((1-4*e)*w) := by ring
    _ ≤ J*((1-4*e)*w) := mul_le_mul_of_nonneg_right hx (mul_nonneg hp hw)
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hJ

theorem scalar_upper {z w J : ℝ} (hJ : 0 ≤ J) (hτ : J*τ ≤ e)
    (h : |J*w-1| ≤ 17*e) (hu : z ≤ w+τ) : J*z ≤ 1+18*e := by
  linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_left hu hJ]

theorem scalar_relative {J z : ℝ} (hJ : 0 < J) (he : 0 ≤ e)
    (hl : 1-21*e ≤ J*z) (hu : J*z ≤ 1+18*e) :
    |z-1/J| ≤ 21*e*(1/J) := by
  rw [← mul_le_mul_iff_right₀ hJ,← abs_of_pos hJ,← abs_mul]
  rw [abs_of_pos hJ,mul_sub,mul_one_div,div_self hJ.ne',mul_left_comm J (21*e) (1/J),
    mul_one_div,div_self hJ.ne',mul_one]
  rw [abs_le]
  constructor <;> linarith

/-- Finite comparison. The index used for the upper bound is the larger
    of the two, regardless of the ordering of the Gaussian denominators. -/
theorem finite_overlap (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (da : Data A l U M s t u a e τ) (db : Data B l W M s t u b e τ)
    (hg : gram A = gram B) (ha : Representatives U W M m) (hb : Representatives W U M r)
    (hscale : 3 ≤ scale n) (he : 1/scale n^21 ≤ e) (heu : e ≤ 1/32) (htau : τ ≤ e)
    (htau' : (max m r : ℝ)^(i*j*k)*τ ≤ e) :
    |overlap A B s t u - factor m r i j k| ≤ 21*e*factor m r i j k := by
  have hp := scale_pos hn
  have he0 := (by positivity : 0 ≤ 1/scale n^21).trans he
  let J := (max m r : ℝ)^(i*j*k)
  have hj : 0 < J := by
    have hm := ha.pos
    unfold J
    positivity
  obtain ⟨S,h⟩ := da.core W
  have h' := h.swap hg
  have h₁ := ha.estimate hn hs ht hu h da hscale he heu htau
  have h₂ := hb.estimate hn hs ht hu h' db hscale he heu htau
  apply scalar_relative hj he0
  · rcases le_total b a with hba | hab
    · exact scalar_lower heu (weight_nonneg hn hs ht hu A S) hj.le
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left m r) _)
        h₁ (h.lower hn hs ht hu da db hg he0 heu hba)
    · rw [overlap_comm]
      exact scalar_lower heu (weight_nonneg hn hs ht hu B S) hj.le
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_right m r) _)
        h₂ (h'.lower hn hs ht hu db da hg.symm he0 heu hab)
  · rcases le_total r m with hrm | hmr
    · have hJ : J = (m:ℝ)^(i*j*k) := by
        unfold J
        exact_mod_cast congrArg (fun z : ℕ => z^(i*j*k)) (max_eq_left hrm)
      exact scalar_upper hj.le htau' (by rw [hJ]; exact h₁) (h.upper hn hs ht hu da db)
    · have hJ : J = (r:ℝ)^(i*j*k) := by
        unfold J
        exact_mod_cast congrArg (fun z : ℕ => z^(i*j*k)) (max_eq_right hmr)
      rw [overlap_comm]
      exact scalar_upper hj.le htau' (by rw [hJ]; exact h₂) (h'.upper hn hs ht hu db da)

end
end BlockLaws.Comparison.Lattice
