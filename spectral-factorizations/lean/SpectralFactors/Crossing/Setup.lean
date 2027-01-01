module

public import SpectralFactors.Dealer.Stocks

@[expose] public section

/-! The independent distribution on all edges of the maximum cut. -/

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

def eligibleH (B : I → V → Bool) (i : I) := same f.H (B i)
def weightsH (B : I → V → Bool) (i : I) := f.valH (B i)

lemma nd_large (z : Large R d) (n : ℕ) (hn : d ≤ n) : small R ≤ (n:ℝ)*d :=
  z.small_degree.trans ((real_card hn).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast z.large)))

include f in
lemma nd : small R ≤ (Fintype.card V:ℝ)*d := nd_large f.scale _ f.base.order_ge

lemma manyH : small R ≤ f.H.card := by
  have hh : (25:ℝ)*small R ≤ d := f.scale.fit (by norm_num) (by decide)
  have he : (d:ℝ) ≤ (Fintype.card V:ℝ)*d :=
    le_mul_of_one_le_left f.scale.dpos.le (by exact_mod_cast Fintype.card_pos)
  have hu : f.bridge ⊆ f.H := f.subBridge.trans f.subD
  have ht := Core.bridge_lower f.base f.initial
  change (Fintype.card V:ℝ)*d/25 ≤ f.bridge.card at ht
  exact le_trans (by linarith only [hh,he,ht]) (real_card (card_le_card hu))

lemma hasH : f.H.Nonempty := card_pos.mp (by exact_mod_cast f.scale.small_pos.trans_le f.manyH)

lemma MatrixOK.crossDeck (h : f.MatrixOK B) :
    Deck f.H (f.eligibleH B) (f.weightsH B) R d :=
  ⟨f.scale,f.simpleH,f.base.upper f.subH,f.hasH,h.normal.cross,
    fun _ he i => f.valH_eligible he (B i)⟩

def Broad (B : I → V → Bool) (C : I → Edges V) :=
  ∀ i j, i ≠ j → ∀ v w, tiny R 8*(Fintype.card V*per R d:ℝ) ≤
    ((f.allowed (B i) v ∩ f.allowed (B j) w) ∩ C i).card

def block (a : V → Bool) (v w : Bool) := level f.b v ∩ level a w

def Robust (B : I → V → Bool) (C : I → Edges V) :=
  ∀ i v w, Expands (induced (f.J ∩ C i) (f.block (B i) v w)) (f.block (B i) v w)
    (tiny R 30 * per R d)

lemma same_inside (hh : Simple H) (ha : S ⊆ level a v) :
    induced H S ⊆ same H a := by
  intro e he
  obtain ⟨h,h'⟩ := mem_induced.mp he
  obtain ⟨x,y,hxy,rfl⟩ := hh.pair h
  obtain ⟨hx,hy⟩ := link_subset.mp (h'.trans ha)
  exact (same_link hxy).mpr ⟨h,(mem_level.mp hx).trans (mem_level.mp hy).symm⟩

lemma allowed_in (b : V → Bool) (v : Bool) : f.allowed b v ⊆ same f.H b := by
  intro e he
  obtain ⟨hh,ht⟩ := mem_induced.mp he
  have hx : f.bridge ⊆ f.H := f.subBridge.trans f.subD
  exact same_inside f.simpleH (Subset.refl _) (mem_induced.mpr ⟨hx hh,ht⟩)

end Zero.Frame

end

end SpectralFactors
