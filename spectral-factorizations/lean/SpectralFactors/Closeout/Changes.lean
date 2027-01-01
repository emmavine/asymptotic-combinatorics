module

public import SpectralFactors.Closeout.Reassign

@[expose] public section

/-! Two positions per row suffice to bound both sizes and local changes. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}
    {W : I × Bool → Edges V} {s t : I × Bool}

open Transfer

lemma paired {A C D : Edges V} {m : ℝ} (h : A ⊆ C ∪ D)
    (hc : (C.card:ℝ) ≤ m) (hd : (D.card:ℝ) ≤ m) : (A.card:ℝ) ≤ 2*m := by
  rw [two_mul]
  exact (Draw.real_card (card_le_card h)).trans
    ((union_bound _ _).trans (add_le_add hc hd))

lemma paired_degree {A C D : Edges V} {m : ℝ} (h : A ⊆ C ∪ D)
    (hc : (deg C x:ℝ) ≤ m) (hd : (deg D x:ℝ) ≤ m) : (deg A x:ℝ) ≤ 2*m := by
  apply paired (A:=starAt A x) (C:=starAt C x) (D:=starAt D x) _ hc hd
  unfold starAt
  rw [← filter_union]
  exact filter_subset_filter _ h

lemma gap_sub_pair (h : Input f B U P) (W : I × Bool → Edges V) (i : I) :
    gap (original f P i) (moved f P W i) ⊆
      gap (start f B P (i,true)) (W (i,true)) ∪ gap (start f B P (i,false)) (W (i,false)) := by
  rw [← moved_start h]
  intro e he
  simp only [gap,moved,fused,mem_union,mem_sdiff] at he ⊢
  tauto

lemma moved_close (h : Input f B U P) {m k : ℝ} (hw : Close (start f B P) W m k) :
    Close (original f P) (moved f P W) (2*m) (2*k) := by
  intro i
  exact ⟨paired (gap_sub_pair h W i) (hw _).1 (hw _).1,
    fun x => paired_degree (gap_sub_pair h W i) ((hw _).2 x) ((hw _).2 x)⟩

lemma precision_margin (z : Large R d) :
    4*tiny R 60*per R d + 2*(tiny R 32*per R d) ≤ Scale.unit R*(tiny R 30*per R d) := by
  have he : Scale.unit R * tiny R 30 = tiny R 31 := by
    unfold Scale.unit tiny
    rw [show (31:ℕ) = 30+1 by rfl,pow_succ]
    ring
  rw [← mul_assoc (Scale.unit R),he]
  have h₁ := z.absorb (by norm_num : (8:ℝ) ≤ 1000000) (by decide : 31 < 60)
  have h₂ := z.absorb (by norm_num : (4:ℝ) ≤ 1000000) (by decide : 31 < 32)
  linarith only [mul_le_mul_of_nonneg_right h₁ z.per_pos.le,mul_le_mul_of_nonneg_right h₂ z.per_pos.le]

lemma adjusted_precision (h : Input f B U P) {m : ℝ}
    (hc : Close (original f P) D m (2*(tiny R 32*per R d))) (i : I) (x : V) :
    |(need f U D i x:ℝ) - (1-2*f.c)*deg (tail f P i) x| ≤
      Scale.unit R * (tiny R 30 * per R d) := by
  have h₁ := abs_le.mp (h.approx i x)
  have h₂ := abs_le.mp (Draw.degree_diff hc i x)
  apply le_trans _ (precision_margin f.scale)
  simp only [need,valence,Int.cast_sub,Int.cast_natCast,tail]
  unfold original at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
end

end SpectralFactors.Closeout
