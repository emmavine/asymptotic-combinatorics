module

public import SpectralFactors.Half.Stars

@[expose] public section

/-! The number of eligible edges in a large internal part. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse Scale Bits

namespace Half

variable {V I : Type} [Fintype V] [Fintype I] {A S : Finset V} {R d k : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {e : Finset V} {b : V → Bool}

theorem graphs (z : Large R d) (T : Code P (tile R) (plain fair (V:=V)) (slack R))
    (hg : Simple G) (hd : ∀ x, deg G x ≤ d) :
    Guard P d d (fun ω => EvenSize G (fun x => T.word x ω) R) := by
  by_cases hn : small R ≤ G.card
  · have hh : 1/2 ≤ weight R := by linarith [z.weight_one]
    apply (Prepared.interval z T hg hn hd (diff_bound z G) (diff_symm G) (targets _ _)
      (by norm_num) hh (by norm_num)).imp
    intro ω h _
    have he := h.absolute
    rw [sum_apart hg,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv] at he
    exact he
  · exact Spread.pure_guard d (Nat.cast_nonneg _) (fun _ h => (hn h).elim)

lemma Split.same (h : Split G b R d) (x : V) :
    |(deg (Bits.same G b) x : ℝ) - (deg G x : ℝ)/2| ≤ Scale.error R*d := by
  have he : (deg (Bits.same G b) x : ℝ) + deg (apart G b) x = deg G x :=
    by exact_mod_cast Bits.degree G b x
  have hh := abs_le.mp (h x)
  rw [abs_le]
  constructor <;> linarith [hh.1,hh.2]

lemma Split.lower (z : Large R d) (h : Split G b R d)
    (hh : ∀ x, d ≤ 2*deg G x) (x : V) : (d:ℝ)/5 ≤ deg (apart G b) x := by
  have hc : (d:ℝ) ≤ 2*deg G x := by exact_mod_cast hh x
  have ht : Scale.error R ≤ 1/1000000 := by
    refine le_trans ?_ z.unit_le
    simpa [Scale.unit,tiny,Scale.error] using z.decrease (by decide : 1 ≤ 122)
  have he := mul_le_mul_of_nonneg_right ht z.dpos.le
  linarith only [he,hc,(abs_le.mp (h x)).1,z.dpos]

lemma Many.lower (z : Large R d) (h : Many S b R)
    (hn : Fintype.card V ≤ 2*S.card) :
    (Fintype.card V:ℝ)/5 ≤ (S ∩ level b true).card := by
  have hc : (Fintype.card V:ℝ) ≤ 2*S.card := by exact_mod_cast hn
  have ht : Scale.error R ≤ 1/1000000 := by
    refine le_trans ?_ z.unit_le
    simpa [Scale.unit,tiny,Scale.error] using z.decrease (by decide : 1 ≤ 122)
  have he := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (Fintype.card V) :
    (0:ℝ) ≤ Fintype.card V)
  linarith only [he,hc,(abs_le.mp h).1,(Nat.cast_nonneg (Fintype.card V) :
    (0:ℝ) ≤ Fintype.card V)]

end Half

end

end SpectralFactors
