module

public import SteinerMatchings.Saturation.Reduction

@[expose] public section

/-! A finite induction bounds the product of amplitudes under the law of genuine blocks. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

open Signs

variable {q : Table d n} {b : Fin n → ℝ}

/-- Product of identical nonnegative observables on the chosen slots. -/
def sample (b : Fin n → ℝ) (s : Finset (Fin d)) (x : Word d n) : ℝ :=
  ∏ i ∈ s, b (x i)

theorem sample_repeated (hb : ∀ z, 0 ≤ b z) (s : Finset (Fin d)) {i : Fin d}
    (hi : i ∈ s) (x : Word d n) :
    2 * sample b s x - sample b (s.erase i) x ≤ sample b s x * b (x i) := by
  have he : sample b s x = sample b (s.erase i) x * b (x i) :=
    (prod_erase_mul s (fun j => b (x j)) hi).symm
  have hp : 0 ≤ sample b (s.erase i) x := prod_nonneg fun j _ => hb _
  rw [he]
  linarith [mul_nonneg hp (sq_nonneg (b (x i) - 1))]

theorem sample_next (hb : ∀ z, 0 ≤ b z) (hs : ∑ z, b z = n)
    (s : Finset (Fin d)) (x : Word d n) :
    sample b s x * ((∑ z, b z) - ∑ i ∈ s, b (x i)) ≤
      ((n : ℝ) - 2 * s.card) * sample b s x + ∑ i ∈ s, sample b (s.erase i) x := by
  have he := sum_le_sum (s := s) (fun i hi => sample_repeated hb s hi x)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at he
  rw [hs]
  linarith

theorem sample_step (hq : DistinctLaw q) (hn : d ≤ n) (hb : ∀ z, 0 ≤ b z)
    (hs : ∑ z, b z = n) (s : Finset (Fin d)) (a : Fin d) (ha : a ∉ s) (hr : s.card + 1 < d) :
    ((n : ℝ) - s.card) * av q (sample b (insert a s)) ≤
      ((n : ℝ) - 2 * s.card) * av q (sample b s) + ∑ i ∈ s, av q (sample b (s.erase i)) := by
  have he := draw (RingHom.id ℝ) hq hn s a ha hr (sample b s)
    (fun x y h => prod_congr rfl fun j hj => congrArg b (h j hj)) b
  have hf : sample b (insert a s) = fun x => sample b s x * b (x a) := by
    funext x
    rw [sample, prod_insert ha, mul_comm, sample]
  change ((n : ℝ) - s.card) * av q (fun x => sample b s x * b (x a)) =
    av q (fun x => sample b s x * ((∑ z, b z) - ∑ i ∈ s, b (x i))) at he
  rw [hf, he]
  apply (av_mono hq (sample_next hb hs s)).trans_eq
  rw [av_add, av_mul, av_sum]

theorem sample_bound (h : Size d n δ) (hq : DistinctLaw q) (hb : ∀ z, 0 ≤ b z)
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

theorem weighted_amplitude (h : Size d n δ) (hq : DistinctLaw q) (hv : energy v = 1) :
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
  have hx := sample_bound h hq hb (sum_amplitude_sq hv) s (by omega)
  have hy := sample_bound h hq hb (sum_amplitude_sq hv) {i} (by rw [card_singleton]; have := h.dim; omega)
  linarith

end

end SteinerMatchings.Saturation
