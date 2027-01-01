module

public import SpectralFactors.Crossing.Bridge

@[expose] public section

/-! Expansion inside the four cells after the independent labeling. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}
variable [Nonempty V]
variable (hB : f.MatrixOK B) (qH : Deck f.H (f.eligibleH B) (f.weightsH B) R d)

lemma block_eq (a : V → Bool) (v w : Bool) (H : Edges V) :
    induced f.H (f.block a v w) ∩ H = induced (f.J ∩ H) (f.block a v w) := by
  have hh : induced f.H (f.block a v w) ⊆ f.J :=
    same_inside f.simpleH inter_subset_left
  ext e
  constructor
  · intro he
    obtain ⟨hl,hr⟩ := mem_inter.mp he
    exact mem_induced.mpr ⟨mem_inter.mpr ⟨hh hl,hr⟩,(mem_induced.mp hl).2⟩
  · intro he
    obtain ⟨h,hs⟩ := mem_induced.mp he
    obtain ⟨hl,hr⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_induced.mpr ⟨f.subJ hl,hs⟩,hr⟩

def minRate (R : ℕ) := Scale.unit R/(4*Scale.rows R)

lemma price_expansion (z : Large R d) :
    minRate R*Reach.gap R d 10 = tiny R 11*per R d / 4 := by
  have hh : Scale.unit R * tiny R 10 = tiny R 11 := by
    unfold Scale.unit tiny
    have := z.pos
    field_simp
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast z.rows_pos
  rw [minRate,Reach.gap,← hh,per]
  field_simp

lemma enough_expansion (z : Large R d) : 96*time d ≤ minRate R*Reach.gap R d 10 := by
  have hh := z.per_fit (c:=384) (i:=12) (by norm_num) (by decide)
  rw [price_expansion z,tiny,one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num),
    le_div_iff₀ (pow_pos z.pos _)]
  have he := mul_le_mul_of_nonneg_right z.clock (pow_nonneg (Nat.cast_nonneg R) 11)
  linarith only [he,hh]

lemma robust_bound (z : Large R d) :
    tiny R 30 * per R d ≤ minRate R*Reach.gap R d 10/2 := by
  rw [price_expansion z]
  have hh := mul_le_mul_of_nonneg_right
    (z.absorb (c:=8) (i:=11) (j:=30) (by norm_num) (by decide)) z.per_pos.le
  linarith only [hh]

include hB

lemma grow (i : I) (v w : Bool) :
    Guard qH.table.law d 1 (fun ω =>
      Expands (induced (f.J ∩ qH.table.part ω i) (f.block (B i) v w))
        (f.block (B i) v w) (tiny R 30*per R d)) := by
  have z := f.scale
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast z.rows_pos
  have hp : 0 < minRate R := div_pos z.unit_pos (mul_pos (by norm_num) hl)
  let S := f.block (B i) v w
  have hh : induced f.H S ⊆ f.eligibleH B i :=
    same_inside f.simpleH inter_subset_right
  have he (e) (he : e ∈ induced f.H S) : minRate R ≤ qH.table.p e i :=
    qH.probability_low (induced_sub _ _ he) (hh he)
  have hc : Expands (induced f.H S) S (Reach.gap R d 10) := (hB.good i).both v w
  apply (qH.table.expansion z.large f.simpleH (f.base.upper f.subH) (induced_sub _ S) i
    (induced_carried _ S) hp he hc (enough_expansion z)).imp
  intro ω h
  rw [← f.block_eq]
  exact h.weaken (robust_bound z)

lemma robust : Guard qH.table.law d (d*4:ℝ) (fun ω => f.Robust B (qH.table.part ω)) := by
  let g (i : I) (v w : Bool) (ω : qH.table.law.Outcome) :=
    Expands (induced (f.J ∩ qH.table.part ω i) (f.block (B i) v w))
      (f.block (B i) v w) (tiny R 30*per R d)
  have hh := indexed (fun i ω => ∀ v w, g i v w ω)
    (fun i => signs (g i) (f.grow hB qH i))
  exact hh.mono (mul_le_mul_of_nonneg_right (real_card (hB.le f)) (by norm_num))

end Zero.Frame

end

end SpectralFactors
