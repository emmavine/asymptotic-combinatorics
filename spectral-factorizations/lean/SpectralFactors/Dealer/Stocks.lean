module

public import SpectralFactors.Dealer.Degrees

@[expose] public section

/-! Retaining an adequate supply after sampling a common eligible set. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw SpectralFactors.Zero SpectralFactors.Zero.Frame Bits

namespace Dealer

variable {V I : Type} [Fintype V] [Fintype I] {G H S : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V} {W : I → Finset V → ℝ} {i j : I}

lemma stock_at_scale (z : Large R d) (hn : 0 ≤ N) (hm : tiny R 6*N ≤ m) :
    tiny R 8*(N/rows R) + noise R*N ≤ m*(Scale.unit R/(4*rows R)) := by
  have hh : tiny R 6 * Scale.unit R = tiny R 7 := by
    unfold tiny Scale.unit
    have := z.pos
    field_simp
  have he : tiny R 8 + tiny R 100 ≤ tiny R 7/4 := by
    linarith only [z.absorb (c:=8) (i:=7) (j:=8) (by norm_num) (by decide),
      z.decrease (by decide : 8 ≤ 100)]
  have hp : (0:ℝ) < rows R := by exact_mod_cast z.rows_pos
  rw [noise_split z,← add_mul]
  have hu := z.unit_pos
  apply (mul_le_mul_of_nonneg_right he (div_nonneg hn hp.le)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [← hh]
  exact le_of_eq (by ring)

namespace Deck

variable (q : Deck G E W R d)
include q

lemma stock (hs : S ⊆ G) (he : S ⊆ E i) (hn : small R ≤ N)
    (hu : (S.card:ℝ) ≤ N) (hl : tiny R 6*N ≤ S.card) :
    Guard q.table.law d 1 (fun ω =>
      tiny R 8*(N/rows R) ≤ (S ∩ q.table.part ω i).card) := by
  apply (Draw.count q.table q.scale hs hn hu i).imp
  intro ω h
  have ht := sum_le_sum (s:=S) (fun _ hx => q.probability_low (hs hx) (he hx))
  rw [sum_const,nsmul_eq_mul] at ht
  have hN := q.scale.small_pos.le.trans hn
  linarith only [ht,(abs_le.mp h).1,stock_at_scale q.scale hN hl]

lemma inherited_stock (hs : S ⊆ G) (he : S ⊆ E i) (ht : S ⊆ H) (hn : small R ≤ N)
    (hu : (S.card:ℝ) ≤ N) (hl : tiny R 6*N ≤ S.card) :
    Guard q.table.law d 1 (fun ω =>
      tiny R 8*(N/rows R) ≤ (q.table.part ω i ∩ H).card) := by
  apply (q.stock hs he hn hu hl).imp
  intro ω h
  apply h.trans
  apply real_card
  apply card_le_card
  intro e he
  exact mem_inter.mpr ⟨(mem_inter.mp he).2,ht (mem_inter.mp he).1⟩

end Deck

end Dealer

end

end SpectralFactors
