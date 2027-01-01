module

public import SpectralFactors.Pairs.Bridges

@[expose] public section

/-! Combining all two-row conditions. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}

lemma indexed {I : Type} [Fintype I] (g : I → P.Outcome → Prop)
    (h : ∀ i, Guard P d α (g i)) :
    Guard P d (Fintype.card I*α) (fun ω => ∀ i, g i ω) := by
  have hh := Guard.all univ g (fun i _ => h i)
  rw [card_univ] at hh
  exact hh.imp fun _ he i => he i (mem_univ _)

lemma signs (g : Bool → Bool → P.Outcome → Prop) (h : ∀ v w, Guard P d 1 (g v w)) :
    Guard P d 4 (fun ω => ∀ v w, g v w ω) := by
  have hh := indexed (fun v ω => ∀ w, g v w ω) (fun v => indexed (g v) (h v))
  rw [show (Fintype.card Bool:ℝ)*(Fintype.card Bool*1) = 4 by norm_num] at hh
  exact hh

lemma distinct (hi : Fintype.card I ≤ d) (g : I → I → P.Outcome → Prop)
    (ha : 0 ≤ α) (h : ∀ i j, i ≠ j → Guard P d α (g i j)) :
    Guard P d (d*(d*α)) (fun ω => ∀ i j, i ≠ j → g i j ω) := by
  have hh (i j : I) : Guard P d α (fun ω => i ≠ j → g i j ω) := by
    by_cases he : i = j
    · exact Spread.pure_guard d ha (fun _ hn => (hn he).elim)
    · exact (h i j he).imp fun _ h' _ => h'
  have hu : (Fintype.card I:ℝ) ≤ d := Nat.cast_le.mpr hi
  refine (indexed (fun i ω => ∀ j, i ≠ j → g i j ω) (fun i =>
    indexed (fun j ω => i ≠ j → g i j ω) (hh i))).mono ?_
  exact mul_le_mul hu (mul_le_mul_of_nonneg_right hu ha) (by positivity) (by positivity)

structure Linked (a b : V → Bool) : Prop where
  left : Overlap R f.X a b
  right : Overlap R f.Y a b
  bridges : ∀ v w, f.Bridges a b v w

lemma Linked.onSide {a b : V → Bool} (hl : f.Linked a b) (hs : f.Side H) :
    Overlap R H a b := by
  rcases hs with rfl|rfl
  · exact hl.left
  · exact hl.right

variable [Nonempty V] (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))

lemma linked (hij : i ≠ j) :
    Guard P d (d+(d:ℝ)+4) (fun ω => f.Linked (f.realized T ω i) (f.realized T ω j)) := by
  have ha := f.overlap T (H:=f.X) (.inl rfl) hij
  have hb := f.overlap T (H:=f.Y) (.inr rfl) hij
  have hc := signs (fun v w ω => f.Bridges (f.realized T ω i) (f.realized T ω j) v w)
    (f.bridges T hij)
  exact ((ha.both hb).both hc).imp fun _ h => ⟨h.1.1,h.1.2,h.2⟩

lemma all_pairs (hi : Fintype.card I = Scale.rows R) :
    Guard P d (d*(d*(d+(d:ℝ)+4))) (fun ω =>
      ∀ i j, i ≠ j → f.Linked (f.realized T ω i) (f.realized T ω j)) :=
  distinct (hi.le.trans f.scale.rows_le)
    (fun i j ω => f.Linked (f.realized T ω i) (f.realized T ω j))
    (by positivity) (fun _ _ h => f.linked T h)

end Zero.Frame

end

end SpectralFactors
