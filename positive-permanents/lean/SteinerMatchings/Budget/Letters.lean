module

public import SteinerMatchings.Budget.Damping

@[expose] public section

/-! The projected reading estimate after paying for all uncompressed defects. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

open SteinerMatchings.Localization (bracket)

def multiplier (d R : ℕ) : ℝ := 256^(d+R) * 2^d * exp R

theorem mult_pos (d R : ℕ) : 0 < multiplier d R := by
  unfold multiplier
  positivity

theorem Valid.letters (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card = n) (hR : 4*R ≤ n)
    {ι : Type} (s : Finset ι) (f : ι → Fin n) (hs : s.card ≤ (r+2)*(j+p)) :
    value w v ^ (k-j) *
      ‖bracket (n-D.card) (Sectors.word (n-D.card) v s f) (Laws.test D)‖ ≤
    multiplier (r+2) R ^ (j+p) * damp (r+2) n (1-value w v) *
      ∏ x ∈ Words.singles (Words.hist s f), (β + light R H β (1-value w v) D v x) := by
  have hp := g.positive
  have hm : s.card + D.card ≤ (r+2+R)*(j+p) := by
    rw [add_mul]
    exact Nat.add_le_add hs (g.deleted.trans (Nat.le_mul_of_pos_right _ hp))
  have hh := Reading.word_bound n _ β g.moment D v g.data.unit g.data.amp s f
    (hm.trans (by omega))
  have hT : (Words.singles (Words.hist s f)).card ≤ (r+2)*(j+p) := by
    have hu := Reveal.singles_le (Words.hist s f)
    rw [Words.hist_length] at hu
    exact hu.trans hs
  have he := g.stretch hT
  have hl := g.discount hf hk hR
  have hc : exp R ≤ exp R ^ (j+p) := by
    simpa only [pow_one] using pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (Nat.cast_nonneg R)) (show 1 ≤ j+p from hp)
  have hs₁ := mul_le_mul_of_nonneg_right hc (damp_pos (r+2) n (1-value w v)).le
  have hz : 0 ≤ value w v ^ (k-j) := pow_nonneg g.data.pos.le _
  have ht := mul_le_mul (pow_le_pow_right₀ (show (1:ℝ) ≤ 256 by norm_num) hm) he
    (prod_nonneg fun i _ => add_nonneg g.moment.pos.le (dev_nonneg _ _ _)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans ht) hz).trans ?_
  have hL := prod_nonneg (s := Words.singles (Words.hist s f))
    (fun x _ => g.funds.toCharge.weight x)
  have he' := mul_le_mul_of_nonneg_right (hl.trans hs₁) hL
  let c := (256:ℝ)^((r+2+R)*(j+p)) * 2^((r+2)*(j+p))
  have hu := mul_le_mul_of_nonneg_left he' (by unfold c; positivity : 0 ≤ c)
  unfold c at hu
  rw [multiplier,mul_pow,mul_pow,← pow_mul,← pow_mul]
  convert hu using 1 <;> ring

end Budget

end

end SteinerMatchings
