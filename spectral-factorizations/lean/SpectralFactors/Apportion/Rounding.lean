module

public import SpectralFactors.Inventory.Degree

@[expose] public section

/-! Integer quotas with additive error at most one. -/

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

lemma room_quota (z : Large R d) {n : ℕ} (hn : small R ≤ n) :
    1 ≤ tiny R 100 * (n/(Scale.rows R:ℝ)) := by
  rw [tiny,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos z.pos _),one_mul,
    rows_cast,le_div_iff₀ (pow_pos z.pos _),← pow_add]
  exact (z.monotone (by decide : 100+320 ≤ 4000)).trans hn

lemma rounded (z : Large R d) (hi : Fintype.card I = Scale.rows R)
    {n : ℕ} (hn : small R ≤ n) : ∃ q : I → ℕ, Quotas R n q := by
  let L := Scale.rows R
  have hl : 0 < L := z.rows_pos
  have hL : (0:ℝ) < L := by exact_mod_cast hl
  have hr := Nat.mod_lt n hl
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show n%L ≤ (univ:Finset I).card by rw [card_univ,hi]; exact hr.le)
  let q (i : I) := n/L + if i ∈ S then 1 else 0
  have he := Nat.mod_add_div n L
  refine ⟨q,?_,?_⟩
  · have hf : univ.filter (· ∈ S) = S := by ext i; simp
    simp only [q,sum_add_distrib,← sum_filter,hf,sum_const,card_univ,hi,hs,smul_eq_mul,
      mul_one]
    change L*(n/L) + n%L = n
    omega
  · intro i
    have hh : (n%L:ℕ) + (L:ℝ)*(n/L:ℕ) = n := by exact_mod_cast he
    have hm : ((n%L:ℕ):ℝ) < L := by exact_mod_cast hr
    have hp := (Nat.cast_nonneg (n%L) : (0:ℝ) ≤ _)
    have h₁ : ((n/L:ℕ):ℝ) ≤ n/(L:ℝ) := (le_div_iff₀ hL).mpr (by linarith)
    have h₂ : (n:ℝ)/L ≤ ((n/L:ℕ):ℝ)+1 := (div_le_iff₀ hL).mpr (by linarith)
    apply le_trans _ (room_quota z hn)
    change |(q i:ℝ)-n/(L:ℝ)| ≤ 1
    unfold q
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith only [h₁,h₂]

end Zero.Frame

end

end SpectralFactors
