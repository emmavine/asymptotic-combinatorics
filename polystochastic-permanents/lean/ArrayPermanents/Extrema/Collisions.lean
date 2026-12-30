module

public import ArrayPermanents.Extrema.ThreeLetters

@[expose] public section

/-! A double mark in a prescribed star has mass at most the reciprocal of the order. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

theorem many_double (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (hij : i ≠ j) (hip : i ≠ p.1) (hjp : j ≠ p.1) (b : Fin d → G) :
    ∑ x ∈ doubleMark a b p i j, toss w x ≤ 1 / (n:ℝ) := by
  let S := fun t => doubleMark a b p i j ∩ star (i,t)
  have he (t : Fin n) : ∑ x ∈ S t, toss w x ≤ 1 / (n:ℝ)^2 := by
    rcases (S t).eq_empty_or_nonempty with h0 | ⟨z,hz⟩
    · rw [h0,sum_empty]; positivity
    have hs : S t ⊆ star (i,t) ∩ star (j,z j) ∩ star (p.1,p.2) := by
      intro x hx
      obtain ⟨hm,hx'⟩ := mem_inter.mp hx
      obtain ⟨hm',hz'⟩ := mem_inter.mp hz
      obtain ⟨hp,hu,hv⟩ := (mem_doubleMark _).mp hm
      obtain ⟨_,hu',hv'⟩ := (mem_doubleMark _).mp hm'
      have hi : x i = z i := ((mem_star _ _).mp hx').trans ((mem_star _ _).mp hz').symm
      have hh := (marked_determines ha b hu hu').mpr hi
      have hj := (marked_determines ha b hv hv').mp hh
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hx',(mem_star _ _).mpr hj⟩,hp⟩
    exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => toss_nonneg hw x)).trans_eq
      (stars_triple hd hn hw hij hip hjp _ _ _)
  have hh (x : Cell d n) (hx : x ∈ doubleMark a b p i j) : ∃ t ∈ univ, x ∈ S t :=
    ⟨x i,mem_univ _,mem_inter.mpr ⟨hx,(mem_star _ _).mpr rfl⟩⟩
  refine (union_bound _ (toss_nonneg hw) _ _ _ hh).trans
    ((sum_le_sum fun t _ => he t).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  exact le_rfl

theorem double_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (hij : i ≠ j) (b : Fin d → G) (p : Coord d n) :
    ∑ x ∈ doubleMark a b p i j, toss w x ≤ 1 / (n:ℝ) := by
  by_cases hip : i = p.1
  · apply pair_double hd hn hw ha hij
    intro x hx z hz
    obtain ⟨hx',hu,_⟩ := (mem_doubleMark _).mp hx
    obtain ⟨hz',hu',_⟩ := (mem_doubleMark _).mp hz
    exact (marked_determines ha b hu hu').mpr (by
      rw [hip,(mem_star _ _).mp hx',(mem_star _ _).mp hz'])
  by_cases hjp : j = p.1
  · apply pair_double hd hn hw ha hij
    intro x hx z hz
    obtain ⟨hx',_,hu⟩ := (mem_doubleMark _).mp hx
    obtain ⟨hz',_,hu'⟩ := (mem_doubleMark _).mp hz
    exact (marked_determines ha b hu hu').mpr (by
      rw [hjp,(mem_star _ _).mp hx',(mem_star _ _).mp hz'])
  rcases hd.eq_or_lt with h|h
  · exact pair_double hd hn hw ha hij fun x hx z hz =>
      (cubic_double h.symm hij hip hjp hx).trans (cubic_double h.symm hij hip hjp hz).symm
  exact many_double h hn hw ha hij hip hjp b

end

end ArrayPermanents.Extrema
