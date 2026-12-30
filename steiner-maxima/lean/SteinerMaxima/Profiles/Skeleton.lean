module

public import SteinerMaxima.Profiles.Input
public import SteinerMaxima.Geometry.Ratio

@[expose] public section

/-! Normalized counts and the four consequences to be supplied by the expansion. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {d n p r : ℕ} {o : Bool}

def weight (d : ℕ) : ℝ := if d = 3 then Real.exp (-1/3) else 1

def quantity (d : ℕ) (E : System n) (H : Finset (Fin n)) (k : ℕ) : ℝ :=
  (count E H k : ℝ) / (weight d * mainTerm d n H.card k)

def Lower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
  ∀ G : System n, Model d p r o G → ∀ H : Finset (Fin n), H = ∅ ∨ H ∈ G →
  ∀ k : ℕ, d*k + H.card = n → (1-ε)*n ≤ quantity d G H k

def Upper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
  ∀ E : System n, IsDesign d E → quantity d E ∅ (n/d) ≤ (1+ε)*n

def Removed : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
  ∀ E : System n, IsDesign d E → ∀ H : Finset (Fin n), H.card = 2*d →
   quantity d E H (n/d-2) ≤ 1500*n

def Capture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    ∀ E : System n, IsDesign d E → (1-ε)*n ≤ quantity d E ∅ (n/d) →
    ∃ S : Finset (Fin n → ℂ), Phases d E δ S

theorem sizes (hf : Family d p r n o) (hn : 16 ≤ n) : Geometry.Sizes d n :=
  ⟨hf.bounds.1,hf.bounds.2,hn,hf.dvd (by omega)⟩

theorem weight_bounds (d : ℕ) : 1/3 ≤ weight d ∧ weight d ≤ 1 := by
  unfold weight
  split
  · exact ⟨by linarith [Real.add_one_le_exp (-1/3)], Real.exp_le_one_iff.mpr (by norm_num)⟩
  · norm_num

theorem weight_pos (d : ℕ) : 0 < weight d := by linarith [(weight_bounds d).1]

theorem denominator (h : Geometry.Sizes d n) :
    0 < weight d * mainTerm d n 0 (n/d) :=
  mul_pos (weight_pos d) (mainTerm_pos h.range (by rw [add_zero,h.full]))

theorem quantity_empty (d : ℕ) (E : System n) :
    quantity d E ∅ (n/d) = (classes d E : ℝ) / (weight d * mainTerm d n 0 (n/d)) := by
  rw [quantity,card_empty,classes]

theorem deletions_of (hm : Geometry.Designs) (hl : Lower) (hr : Removed) : Deletions := by
  obtain ⟨A,hA⟩ := hl (1/2) (by norm_num)
  obtain ⟨B,hB⟩ := hr
  refine ⟨A+B+16,?_⟩
  intro m h b q l e hf
  have hs := sizes hf (by omega)
  constructor
  · intro F hF D hD
    have hc := (hm hf hF).1 D hD
    have ht := mainTerm_pos hs.range hs.first.le
    have hu := hA m (by omega) b q l e hf F hF D (.inr hD) (m/b-1) (by rw [hc,hs.first])
    rw [quantity,hc,le_div_iff₀ (mul_pos (weight_pos _) ht)] at hu
    apply le_trans _ hu
    nlinarith only [mul_le_mul_of_nonneg_right (weight_bounds b).1
      (mul_nonneg (Nat.cast_nonneg m) ht.le), mul_nonneg (Nat.cast_nonneg m) ht.le]
  · intro F hF D hc
    have ht := mainTerm_pos hs.range hs.second.le
    have hu := hB m (by omega) b q l e hf F hF D hc
    rw [quantity,hc,div_le_iff₀ (mul_pos (weight_pos _) ht)] at hu
    apply hu.trans
    nlinarith only [mul_le_mul_of_nonneg_right (weight_bounds b).2
      (mul_nonneg (Nat.cast_nonneg m) ht.le), mul_nonneg (Nat.cast_nonneg m) ht.le]

theorem estimates_of (hm : Geometry.Designs) (hl : Lower) (hu : Upper) : Estimates := by
  intro t ht
  obtain ⟨A,hA⟩ := hl t ht
  obtain ⟨B,hB⟩ := hu t ht
  refine ⟨A+B+16,?_⟩
  intro m h b q l e hf F hF
  have hs := sizes hf (by omega)
  have hlo := hA m (by omega) b q l e hf F hF ∅ (.inl rfl) (m/b) (by rw [card_empty,add_zero,hs.full])
  have hhi := hB m (by omega) b q l e hf F (hm hf hF)
  rw [quantity_empty,le_div_iff₀ (denominator hs)] at hlo
  rw [quantity_empty,div_le_iff₀ (denominator hs)] at hhi
  change |(classes b F : ℝ) - weight b * m * mainTerm b m 0 (m/b)| ≤
    t * (weight b * m * mainTerm b m 0 (m/b))
  rw [abs_le]
  constructor <;> linarith

theorem saturation_of (hl : Lower) (hc : Capture) : SteinerMaxima.Saturation := by
  intro t ht
  obtain ⟨z,hz,A,hA⟩ := hc t ht
  obtain ⟨B,hB⟩ := hl z hz
  refine ⟨A+B+16,?_⟩
  intro m h b q l e hf F hF D hD hle
  have hs := sizes hf (by omega)
  apply hA m (by omega) b q l e hf D hD
  apply (hB m (by omega) b q l e hf F hF ∅ (.inl rfl) (m/b)
    (by rw [card_empty,add_zero,hs.full])).trans
  rw [quantity_empty,quantity_empty]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (denominator hs).le

theorem sufficient (hm : Geometry.Designs) (hl : Lower) (hu : Upper) (hr : Removed)
    (hc : Capture) : Deletions ∧ Estimates ∧ SteinerMaxima.Saturation :=
  ⟨deletions_of hm hl hr,estimates_of hm hl hu,saturation_of hl hc⟩

end

end SteinerMaxima.Profiles
