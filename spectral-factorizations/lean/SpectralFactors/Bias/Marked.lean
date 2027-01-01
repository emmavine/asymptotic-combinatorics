module

public import SpectralFactors.Bias.Graph

@[expose] public section

/-! Marking high-degree vertices separately in the two residual graphs. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)

def centers (H : Edges V) (R : ℕ) :=
  if small R ≤ H.card then Heavy.high H (peak R) else ∅

def marked := centers f.X R ∪ centers f.Y R

lemma centers_in {S : Finset V} (z : Large R d) (hu : Carried H S) :
    centers H R ⊆ S := by
  unfold centers
  split
  next h => exact Heavy.high_in hu (by exact_mod_cast z.small_pos.trans_le h) z.peak_pos
  next => exact empty_subset _

lemma centers_size (z : Large R d) (hh : Simple H) :
    ((centers H R).card:ℝ) ≤ 2*peak R := by
  unfold centers
  split
  next h => exact Heavy.high_size hh (by exact_mod_cast z.small_pos.trans_le h) z.peak_pos
  next => simp only [card_empty,Nat.cast_zero]; exact mul_nonneg (by norm_num) z.peak_pos.le

lemma marked_size : (f.marked.card:ℝ) ≤ 4*peak R := by
  apply (union_bound _ _).trans
  linarith only [centers_size f.scale f.simpleX,centers_size f.scale f.simpleY]

lemma marked_small : (f.marked.card:ℝ) ≤ tiny R 102*d := by
  apply f.marked_size.trans
  rw [tiny,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos f.scale.pos _),mul_assoc]
  unfold peak
  rw [← pow_add]
  exact f.scale.fit (by norm_num) (by decide)

lemma marked_left (hx : x ∈ f.A) (hg : small R ≤ f.X.card) :
    x ∈ f.marked ↔ x ∈ Heavy.high f.X (peak R) := by
  have hn : x ∉ centers f.Y R := fun h =>
    (f.mem_B.mp (centers_in f.scale f.carriesY h)) hx
  rw [marked,mem_union,or_iff_left hn,centers,if_pos hg]

lemma marked_right (hx : x ∈ f.B) (hg : small R ≤ f.Y.card) :
    x ∈ f.marked ↔ x ∈ Heavy.high f.Y (peak R) := by
  have hn : x ∉ centers f.X R := fun h =>
    (f.mem_B.mp hx) (centers_in f.scale f.carriesX h)
  rw [marked,mem_union,or_iff_right hn,centers,if_pos hg]

def strength (R : ℕ) := 1 - Scale.unit R

lemma strength_pos (z : Large R d) : 0 < strength R := by
  unfold strength; linarith only [z.unit_le]

lemma strength_le (z : Large R d) : strength R ≤ 1 :=
  sub_le_self _ z.unit_pos.le

def charge (x : V) := if x ∈ f.marked then strength R else 0
def tilt (x y : V) := f.charge x - f.charge y
def torque (x : V) := ∑ y ∈ nbr f.F x, f.tilt x y

lemma charge_le (x : V) : 0 ≤ f.charge x ∧ f.charge x ≤ strength R := by
  unfold charge
  split
  · exact ⟨(strength_pos f.scale).le,le_rfl⟩
  · exact ⟨le_rfl,(strength_pos f.scale).le⟩

lemma tilt_abs (x y : V) : |f.tilt x y| ≤ strength R := by
  unfold tilt
  rw [abs_le]
  constructor <;> linarith only [(f.charge_le x).1,(f.charge_le x).2,
    (f.charge_le y).1,(f.charge_le y).2]

lemma tilt_neg (x y : V) : f.tilt x y = -f.tilt y x := by
  simp only [tilt,neg_sub]

lemma tilt_pos (hx : x ∈ f.marked) (hy : y ∉ f.marked) :
    f.tilt x y = strength R := by simp [tilt,charge,hx,hy]

end Zero.Frame

end

end SpectralFactors
