module

public import SteinerMaxima.Profiles.Stationary

@[expose] public section

/-! The without-replacement estimate from Saturation.Samples, also for triples. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open SteinerMatchings.Signs (av av_mono av_mul av_add av_const av_sub)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

structure Range (d n : ℕ) : Prop where
  dim : 3 ≤ d
  upper : d ≤ 4
  length : 16 ≤ n

theorem Range.large (h : Range d n) : 2*d ≤ n := by have := h.upper; have := h.length; omega

theorem Range.dn (h : Range d n) : d ≤ n := by have := h.large; omega

theorem Range.order (h : Range d n) : 0 < n := by have := h.length; omega

theorem Range.npos (h : Range d n) : (0:ℝ) < n := Nat.cast_pos.mpr h.order

variable {q : Table d n} {b : Fin n → ℝ}

/- The proofs of sample_bound, weighted_amplitude and gap_genuine only need
   the order conditions in Range. Their original statements require four slots. -/

theorem short_sample_bound (h : Range d n) (hq : DistinctLaw q) (hb : ∀ z, 0 ≤ b z)
    (hs : ∑ z, b z = n) (s : Finset (Fin d)) (hr : s.card < d) :
    av q (sample b s) ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hp
    · subst s
      have he : sample b (∅ : Finset (Fin d)) = fun _ => 1 := by funext; simp [sample]
      rw [he, av_const hq]
    obtain ⟨i, hi⟩ := hp
    let t := s.erase i
    have hc : t.card + 1 = s.card := card_erase_add_one hi
    have ht : t ⊂ s := erase_ssubset hi
    have he := sample_step hq h.dn hb hs t i (notMem_erase i s) (by omega)
    rw [show insert i t = s from insert_erase hi] at he
    have hpos : (0 : ℝ) < (n : ℝ) - t.card :=
      sub_pos.mpr (by exact_mod_cast (show t.card < n by have := h.dn; omega))
    have hnn : (0 : ℝ) ≤ (n : ℝ) - 2 * t.card :=
      sub_nonneg.mpr (by exact_mod_cast (show 2 * t.card ≤ n by have := h.large; omega))
    have ht' := ih t ht (by omega)
    have hsum : ∑ j ∈ t, av q (sample b (t.erase j)) ≤ (t.card : ℝ) := by
      calc
        _ ≤ ∑ _ ∈ t, (1 : ℝ) := by
          apply sum_le_sum
          intro j hj
          have hp' : t.erase j ⊂ s := (erase_ssubset hj).trans ht
          exact ih _ hp' ((card_lt_card hp').trans hr)
        _ = _ := by simp
    apply le_of_mul_le_mul_left _ hpos
    linarith [mul_le_mul_of_nonneg_left ht' hnn]

theorem short_weighted_amplitude (h : Range d n) (hq : DistinctLaw q) (hv : energy v = 1) :
    av q (rowAmplitude v) ≤ 1 := by
  let i : Fin d := ⟨0, by have := h.dim; omega⟩
  let s := univ.erase i
  let b := fun z => amplitude v z ^ 2
  have hb (z) : 0 ≤ b z := sq_nonneg _
  have hs : s.card + 1 = d := by
    simpa only [card_univ, Fintype.card_fin] using card_erase_add_one (mem_univ i)
  have he (x : Word d n) : 2 * rowAmplitude v x ≤ sample b {i} x + sample b s x := by
    have h1 : rowAmplitude v x = amplitude v (x i) * ∏ j ∈ s, amplitude v (x j) :=
      (mul_prod_erase univ (fun j => amplitude v (x j)) (mem_univ i)).symm
    rw [h1]
    simp only [sample, b, prod_singleton, prod_pow]
    nlinarith [sq_nonneg (amplitude v (x i) - ∏ j ∈ s, amplitude v (x j))]
  have hh := av_mono hq he
  rw [av_mul, av_add] at hh
  have hx := short_sample_bound h hq hb (sum_amplitude_sq hv) s (by omega)
  have hy := short_sample_bound h hq hb (sum_amplitude_sq hv) {i} (by rw [card_singleton]; have := h.dim; omega)
  linarith

theorem short_gap_genuine (h : Range d n) {q : Table d n} (hq : DistinctLaw q)
    (hv : energy v = 1) :
    weighted q v / 2 ≤ av q (gap v) := by
  have he : gap v = (fun x : Word d n =>
      1 - rowAmplitude v x + (1/2) * (rowAmplitude v x * rowError v x)) :=
    funext (row_gap v)
  rw [he, av_add, av_sub, av_const hq, av_mul]
  change weighted q v / 2 ≤ 1 - av q (rowAmplitude v) + 1/2 * weighted q v
  linarith [short_weighted_amplitude h hq hv]

end

end SteinerMaxima.Profiles
