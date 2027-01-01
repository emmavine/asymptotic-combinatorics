module

public import SpectralFactors.Draw.Precision

@[expose] public section

/-! Consequences of symmetric-difference bounds on every restriction. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels

namespace Draw

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V}

lemma diff_le (A B D : Edges V) (hs : gap A B ⊆ D) :
    |(B.card:ℝ) - A.card| ≤ D.card := by
  have ha : A ⊆ B ∪ D := by
    intro e he
    by_cases h : e ∈ B
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (hs (mem_union.mpr (.inl (mem_sdiff.mpr ⟨he,h⟩)))))
  have hb : B ⊆ A ∪ D := by
    intro e he
    by_cases h : e ∈ A
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (hs (mem_union.mpr (.inr (mem_sdiff.mpr ⟨he,h⟩)))))
  have hl := (Nat.cast_le (α:=ℝ)).mpr (card_le_card ha) |>.trans (union_bound _ _)
  have hu := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hb) |>.trans (union_bound _ _)
  rw [abs_le]
  constructor <;> linarith

lemma star_gap (G H : Edges V) (x : V) :
    gap (starAt G x) (starAt H x) ⊆ starAt (gap G H) x := by
  intro e he
  simp only [gap,mem_union,mem_sdiff,mem_star] at he ⊢
  tauto

lemma restrict_gap (G H S : Edges V) : gap (S ∩ G) (S ∩ H) ⊆ gap G H := by
  intro e he
  simp only [gap,mem_union,mem_sdiff,mem_inter] at he ⊢
  tauto

lemma card_diff (hc : Close C Q m K) (i : I) (S : Edges V) :
    |((S ∩ Q i).card:ℝ) - (S ∩ C i).card| ≤ m :=
  (diff_le _ _ _ (restrict_gap _ _ _)).trans (hc i).1

lemma degree_diff (hc : Close C Q m K) (i : I) (x : V) :
    |(deg (Q i) x:ℝ) - deg (C i) x| ≤ K :=
  (diff_le _ _ _ (star_gap _ _ x)).trans ((hc i).2 x)

lemma within (hc : Close C Q m K) (i : I) (S : Edges V) (x : V) :
    |(deg (S ∩ Q i) x:ℝ) - deg (S ∩ C i) x| ≤ K :=
  (diff_le _ _ _ (star_gap _ _ x)).trans
    ((Nat.cast_le.mpr (deg_mono (restrict_gap _ _ _) x)).trans ((hc i).2 x))

lemma deg_le_card (G : Edges V) (x : V) : deg G x ≤ G.card :=
  card_le_card (star_sub _ _)

lemma merge {a b c u v : ℝ} (h : |a - b| ≤ u) (h' : |b - c| ≤ v) :
    |a - c| ≤ u + v := (abs_sub_le a b c).trans (add_le_add h h')

lemma real_card {x y : ℕ} (h : x ≤ y) : (x:ℝ) ≤ y := Nat.cast_le.mpr h

lemma scale_fit (z : Large R d) {i : ℕ} (hi : i < 40000) :
    2 ≤ tiny R i*d := by
  rw [tiny,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos z.pos _)]
  exact z.fit (by norm_num) hi

lemma row_fit (z : Large R d) {i : ℕ} (hi : i ≤ 39000) :
    2 ≤ tiny R i*per R d := by
  rw [tiny,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos z.pos _)]
  exact z.per_fit (by norm_num) hi

lemma price (z : Large R d) {i j k : ℕ} {D : ℝ} (hi : i < j) (hk : i < k)
    (hp : 0 < N) (hh : (tiny R j*N/K)*D ≤ tiny R k*N) :
    tiny R j*N + 8*(tiny R j*N)/K*D < tiny R i*N/2 := by
  have h₁ := mul_le_mul_of_nonneg_right (z.absorb (c:=8) (by norm_num) hi) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (z.absorb (c:=64) (by norm_num) hk) hp.le
  have h₃ := mul_pos (z.tiny_pos i) hp
  rw [mul_div_assoc,mul_assoc (8:ℝ)]
  linarith only [h₁,h₂,h₃,hh]

end Draw

end

end SpectralFactors
