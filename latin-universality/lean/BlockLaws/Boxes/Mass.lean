module

public import BlockLaws.Boxes.Aggregate
public import BlockLaws.Comparison.Lattice.Mass

@[expose] public section

namespace BlockLaws.Boxes
open Finset BlockLaws.Comparison BlockLaws.Comparison.Lattice

noncomputable section

variable {n i j k : ℕ} {ℓ : Period i j k} {η : ℝ} {Q : Square n}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n 1} {l : Mark 1} {e τ : ℝ}

theorem corner_probability (Q : Square n) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (ℓ : Period i j k) (a : Target i j k) :
    ∑ x ∈ corners ℓ a (support (incidence Q) i j k), point (incidence Q) s t u x =
      residue Q s t u ℓ a := by
  rw [← Lattice.weight,weight_eq,residue,draw_eq]
  congr 1
  funext w
  exact propext (mem_corner (ℓ := ℓ) (a := a)
    (show observe (incidence Q) w ∈ support (incidence Q) i j k from
      mem_image_of_mem _ (mem_univ w)))

/-- The portion of the unit-lattice local law used at the chosen sizes. -/
def Local (A : Array3 n 1) (l : Mark 1) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (e τ : ℝ) : Prop :=
  0 < (V A s t u).det ∧
  (∀ x, radiusSq A l s t u x ≤ (scale n ^ 7)^2 →
    |point A s t u x - reference A l s t u x| ≤ e * reference A l s t u x) ∧
  draw n s t u (fun X Y Z =>
    (1/3*scale n ^ 7)^2 < radiusSq A l s t u (free A X Y Z)) ≤ τ

theorem Local.estimates (h : Local A l s t u e τ) (hn : 0 < n)
    (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    ∃ r : ℝ, Estimates (point A s t u) (radiusSq A l s t u) r (scale n^7) e τ := by
  let r := ((n:ℝ) * Real.sqrt (2 * Real.pi)) ^ Fintype.card (Block 1 i j k) *
    Real.sqrt (V A s t u).det
  have hv := h.1
  refine ⟨r,by unfold r; positivity,point_nonneg hn hs ht hu A,
    weight_le_one hn hs ht hu A,h.2.1,?_⟩
  intro S
  unfold outside
  rw [← sum_filter]
  exact weight_tail hn hs ht hu h.2.2 (fun _ hx => (mem_filter.mp hx).2)

theorem finite_estimate (hn : 0 < n) (hη : 0 < η) (hscale : 3 ≤ scale n)
    (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (hs' : Interior n η s) (ht' : Interior n η t) (hu' : Interior n η u)
    (h : Local (incidence Q) (fun _ => 1) s t u e τ)
    (he : 0 ≤ e) (heu : e ≤ 1/2) (hℓ : GoodPeriod ℓ)
    (hb : coefficient i j k η * ((peak ℓ:ℝ)/n) ≤ 1/4) (a : Target i j k) :
    |(volume ℓ:ℝ) * residue Q s t u ℓ a - 1| ≤
      32 * Real.exp 2 * (coefficient i j k η * ((peak ℓ:ℝ)/n) + e) * 2^(i*j*k) +
        τ + (volume ℓ:ℝ)*τ := by
  have hc := latin_coercive hn hη Q hs ht hu hs' ht' hu'
  have hg := geometry hn hη hℓ (hℓ.peak_pos hs.1 ht.1 hu.1) hc h.1 (by linarith) a
  obtain ⟨r,hr⟩ := h.estimates hn hs ht hu
  have hH : 3 ≤ scale n^7 := hscale.trans (le_self_pow₀ (scale_ge hn) (by decide))
  have hb₀ := mul_nonneg (coefficient_pos i j k hη).le (by positivity : 0 ≤ (peak ℓ:ℝ)/n)
  have hh := hr.aggregate hg hH hb₀ hb he heu (support (incidence Q) i j k)
  rw [corner_probability,← Lattice.weight,weight_total hn hs ht hu (covered hℓ a _)] at hh
  exact hh

end
end BlockLaws.Boxes
