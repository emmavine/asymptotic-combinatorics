module

public import SpectralFactors.Closeout.Changes
public import SpectralFactors.Closeout.Detour

@[expose] public section

/-! The corrected integer demands balance on all four cells of each row. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}
    {W : I × Bool → Edges V} {s t : I × Bool}

lemma positive_balance (h : Input f B U P) (hw : Admissible f B W)
    (hq : ∀ s, ((W s).card:ℤ) = quota f B U P s) (i : I) (v : Bool) :
    imbalance f.A (cell f B i true v) (need f U (moved f P W) i) = 0 := by
  have hh := charge_moved (start_valid h) U P i v
  rw [moved_start h] at hh
  rw [charge_moved hw,hq,quota]
  change _ - (_ + imbalance f.A (cell f B i true v) (need f U (original f P) i)) = _
  rw [hh]
  ring

lemma all_balanced (h : Input f B U P) (hw : Admissible f B W)
    (hq : ∀ s, ((W s).card:ℤ) = quota f B U P s) (i : I) (a v : Bool) :
    imbalance f.A (cell f B i a v) (need f U (moved f P W) i) = 0 := by
  have hp := positive_balance h hw hq i v
  cases a
  · have hh := row_total h (moved_valid h hw) i v
    rw [imbalance_split _ _ _ f.b,inter_comm (level (B i) v),inter_comm (level (B i) v)] at hh
    unfold cell at hp ⊢
    rw [hp,zero_add] at hh
    exact hh
  exact hp

theorem adjustment : Adjustment := by
  intro V I _ _ _ G R d f B U P h
  obtain ⟨W,hw,hq,hc⟩ := transfer h
  have hh := moved_close h hc
  refine ⟨moved f P W,moved_valid h hw,all_balanced h hw hq,adjusted_precision h hh,?_⟩
  intro i
  exact (Draw.real_card (card_le_card subset_union_left)).trans (hh i).1
end

end SpectralFactors.Closeout
