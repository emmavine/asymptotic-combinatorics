module

public import SpectralFactors.Weights.Positive

@[expose] public section

/-! Freezing the symbol at a high-degree vertex. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}

lemma num_high (hx : x ∈ f.marked) (v : Bool) :
    |num (strength R) v - side (f.p x) v| ≤ 3*tiny R 102 := by
  have hh := abs_le.mp (f.p_high hx)
  cases v <;> simp only [num,strength,sign,yes,no,↓reduceIte,Bool.false_eq_true]
    <;> rw [abs_le] <;> constructor <;> linarith only [hh.1,hh.2]

lemma high_mean (hx : x ∈ f.marked) (hy : y ∉ f.marked) (v : Bool) :
    |first (plain f.p) y (f.wF x y v) - 1| ≤ tiny R 100/2 := by
  have ht := f.side_pos x v
  rw [f.wF_first,f.tilt_pos hx hy,div_sub_one ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (f.num_high hx v).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (f.interior x v)
    (div_nonneg (f.scale.tiny_pos 100).le (by norm_num)))
  have he : tiny R 100/2 * (Scale.unit R/4) = tiny R 101 / 8 := by
    have := f.scale.pos
    unfold tiny Scale.unit
    field_simp
    ring
  rw [he]
  linarith only [f.scale.absorb (c:=24) (i:=101) (j:=102) (by norm_num) (by decide)]

def Side (H : Edges V) := H = f.X ∨ H = f.Y

lemma side_sub (hs : f.Side H) : H ⊆ f.F := by
  rcases hs with rfl|rfl
  · exact f.subXF
  · exact f.subYF

lemma on_side (hs : f.Side H) (hn : small R ≤ H.card) (he : link x y ∈ H) :
    x ∈ f.marked ↔ x ∈ Heavy.high H (peak R) := by
  rcases hs with rfl|rfl
  · exact f.marked_left (f.carriesX _ he (by simp [link])) hn
  · exact f.marked_right (f.carriesY _ he (by simp [link])) hn

lemma high_targets (hs : f.Side H) (hn : small R ≤ H.card) :
    Heavy.Targets H (Heavy.high H (peak R)) (plain f.p) f.wF
      (1-tiny R 100/2) (1+tiny R 100/2) := by
  have ht := f.scale.tiny_pos 100
  constructor
  · intro x y he
    rw [f.wF_second]
    constructor <;> linarith
  · intro x hx y he hy v
    have hl := (f.on_side hs hn (show link y x ∈ H by rwa [link_comm])).not.mpr hy
    have hh := abs_le.mp (f.high_mean ((f.on_side hs hn he).mpr hx) hl v)
    constructor <;> linarith only [hh.1,hh.2]

end Zero.Frame

end

end SpectralFactors
