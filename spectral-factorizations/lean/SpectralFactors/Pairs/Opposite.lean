module

public import SpectralFactors.Pairs.Targets

@[expose] public section

/-! A large common eligible set for two rows inside either side. -/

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

lemma count_test {A C : Edges V} {g : Finset V → ℝ} (hc : C ⊆ A)
    (ht : ∀ e ∈ A, g e = if e ∈ C then 1 else 0) : ∑ e ∈ A, g e = (C.card:ℝ) := by
  have he : A.filter (· ∈ C) = C := by
    ext e
    exact mem_filter.trans ⟨And.right,fun hh => ⟨hc hh,hh⟩⟩
  rw [sum_congr rfl ht,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

lemma meet_count (hg : Simple H) (a b : V → Bool) :
    (∑ e ∈ H, value meet (fun x => (a x,b x)) e) = ((apart H a ∩ apart H b).card:ℝ) := by
  apply count_test (inter_subset_left.trans (apart_sub H a))
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := hg.pair he
  rw [(meet_symm H).link_value hg he]
  simp only [meet,opp_bits,mem_inter,apart_link hxy,he,true_and]

def Overlap (R : ℕ) (H : Edges V) (a b : V → Bool) :=
  small R ≤ H.card → tiny R 5*H.card ≤ (apart H a ∩ apart H b).card

lemma overlap (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))
    (hs : f.Side H) (hij : i ≠ j) :
    Guard P d d (fun ω => Overlap R H (f.realized T ω i) (f.realized T ω j)) := by
  have z := f.scale
  by_cases hn : small R ≤ H.card
  · have hh : H ⊆ G := (f.side_sub hs).trans f.inF
    have hg := f.simple.sub hh
    let L := Letters.rows T f.margin i j hij
    have hu : 2*tiny R 5 ≤ weight R :=
      (z.absorb (c:=2) (by norm_num) (by decide : 0 < 5)).trans
        ((z.tiny_one 0).trans z.weight_one)
    apply (Prepared.interval z L hg hn (f.base.upper hh) (meet_bound z H)
      (meet_symm H) (f.meet_targets H _) (mul_nonneg (by norm_num) (z.tiny_pos _).le)
      hu (by norm_num)).imp
    intro ω h _
    have he := h.1
    change 2*tiny R 5*H.card - Scale.error R*H.card ≤
      ∑ e ∈ H, value meet (fun x => (T.bit i x ω,T.bit j x ω)) e at he
    rw [meet_count hg (fun x => T.bit i x ω) (fun x => T.bit j x ω)] at he
    have h₁ : Scale.error R ≤ tiny R 5 := z.decrease (by decide)
    apply le_trans _ he
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg H.card : (0:ℝ) ≤ _)]
  · exact Spread.pure_guard d (Nat.cast_nonneg _) (fun _ h => (hn h).elim)

end Zero.Frame

end

end SpectralFactors
