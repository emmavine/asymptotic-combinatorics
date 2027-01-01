module

public import BlockLaws.Comparison.Lattice.Core

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {n D i j k M m : ℕ} {A : Array3 n D} {l : Mark D} {U W : Frame D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {r e τ : ℝ} {S : Finset (Output D i j k)}

theorem profile_sum (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (S : Finset (Output D i j k)) (m : ℕ) :
    (∑ p ∈ S ×ˢ (univ : Finset (Profile m i j k)), point A s t u p.1) =
      (m:ℝ)^(i*j*k) * weight A s t u S := by
  simp only [sum_product,sum_const,card_univ,profile_count,nsmul_eq_mul,
    Nat.cast_pow,← mul_sum,weight]

theorem Representatives.tile_error (H : Representatives U W M m)
    (h : IsCore A l U W s t u S) (d : Data A l U M s t u r e τ)
    (hscale : 3 ≤ scale n) (he : 1/scale n^21 ≤ e) (heu : e ≤ 1/32) :
    |weight A s t u (H.tiles S) - (m:ℝ)^(i*j*k) * weight A s t u S| ≤
      8*e*((m:ℝ)^(i*j*k) * weight A s t u S) := by
  rw [← profile_sum,weight,tiles,sum_image (H.injective h),← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  rintro ⟨x,f⟩ hx
  have hh := (h x).mp (mem_product.mp hx).1
  exact d.translate hscale he heu x hh.1 hh.2.2 _ (H.short f)

/-- The normalized mass of the common core is close to one, with a bound
    independent of the number of cells. -/
theorem Representatives.estimate (H : Representatives U W M m)
    (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (h : IsCore A l U W s t u S) (d : Data A l U M s t u r e τ)
    (hscale : 3 ≤ scale n) (he : 1/scale n^21 ≤ e) (heu : e ≤ 1/32) (htau : τ ≤ e) :
    |(m:ℝ)^(i*j*k) * weight A s t u S - 1| ≤ 17*e := by
  have hp := scale_pos hn
  have hc := weight_cover hn hs ht hu d.tail (H.cover h d hscale)
  exact normalize_common ((by positivity : 0 ≤ 1/scale n^21).trans he) heu
    (mul_nonneg (by positivity) (weight_nonneg hn hs ht hu A S))
    (weight_le_one hn hs ht hu A _) ((sub_le_sub_left htau _).trans hc)
    (H.tile_error h d hscale he heu)

end
end BlockLaws.Comparison.Lattice
