module

public import ArrayPermanents.Extrema.Trials

@[expose] public section

/-! Marginals of the rescaled input, including a prescribed letter. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {i j : Fin d}

theorem toss_complex (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (i : Fin d)
    (f : Fin n → ℂ) : ∑ x, (toss w x:ℂ) * f (x i) = ∑ t, f t := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [toss,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,← mul_sum,
    hw.one_complex hd hn i f,mul_div_cancel₀ _ hn']

theorem toss_pair (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (h : i ≠ j)
    (f g : Fin n → ℝ) : ∑ x, toss w x * (f (x i) * g (x j)) =
      (∑ t, f t) * (∑ t, g t) / n := by
  have ht : ({i,j} : Finset (Fin d)) ≠ univ := by
    intro he
    have hh := congrArg card he
    rw [card_pair h,card_univ,Fintype.card_fin] at hh
    omega
  have he := hw.prod_real hn ht (fun k => if k = i then f else g)
  simp only [prod_insert (notMem_singleton.mpr h),if_true,prod_singleton,if_neg h.symm] at he
  simp only [toss,mul_assoc,← mul_sum]
  rw [he]
  field_simp

theorem toss_pair_complex (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (h : i ≠ j)
    (f g : Fin n → ℂ) : ∑ x, (toss w x:ℂ) * (f (x i) * g (x j)) =
      (∑ t, f t) * (∑ t, g t) / n := by
  have ht : ({i,j} : Finset (Fin d)) ≠ univ := by
    intro he
    have hh := congrArg card he
    rw [card_pair h,card_univ,Fintype.card_fin] at hh
    omega
  have he := hw.prod_complex hn ht (fun k => if k = i then f else g)
  simp only [prod_insert (notMem_singleton.mpr h),if_true,prod_singleton,if_neg h.symm] at he
  simp only [toss,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,← mul_sum]
  rw [he]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem toss_star (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (p : Coord d n) (h : p.1 ≠ i) (f : Fin n → ℝ) :
    ∑ x ∈ star p, toss w x * f (x i) = (∑ t, f t)/n := by
  simpa [star,sum_filter] using toss_pair hd hn hw h (fun t => if t = p.2 then 1 else 0) f

theorem toss_star_complex (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (p : Coord d n) (h : p.1 ≠ i) (f : Fin n → ℂ) :
    ∑ x ∈ star p, (toss w x:ℂ) * f (x i) = (∑ t, f t)/n := by
  simpa [star,sum_filter] using toss_pair_complex hd hn hw h (fun t => if t = p.2 then 1 else 0) f

theorem stars_pair (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    {p q : Coord d n} (hp : p ≠ q) :
    ∑ x ∈ star p ∩ star q, toss w x ≤ 1 / (n:ℝ) := by
  by_cases hh : p.1 = q.1
  · have he : star p ∩ star q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hp',hq'⟩ := mem_inter.mp hx
      exact hp (Prod.ext hh (by
        rw [← (mem_star p x).mp hp',hh,← (mem_star q x).mp hq']))
    rw [he,sum_empty]
    positivity
  have he : star p ∩ star q = (star p).filter (fun x => x q.1 = q.2) := by
    ext x; simp [mem_star]
  rw [he,sum_filter]
  apply le_of_eq
  simpa using toss_star hd hn hw p hh (fun t => if t = q.2 then 1 else 0)

end

end ArrayPermanents.Extrema
