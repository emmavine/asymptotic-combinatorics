module

public import SteinerMaxima.Profiles.Products
public import SteinerMaxima.Profiles.Bilinear

@[expose] public section

/-! The collision and saturation estimates from Saturation.Cost with three or four slots. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open SteinerMatchings.Signs (av av_mono av_mul av_add av_const av_sub)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

open Function

/- Adapted from Saturation.Collision, Saturation.Repeats and Saturation.Cost.
   One position outside a fixed pair is enough for cancellation. -/
theorem short_zero_on_pair (hd : 3 ≤ d) (hn : 0 < n) (hv : Laws.linear v = 0)
    {P : Finset (Fin d)} (hP : P ∈ pairs d) :
    ∑ x : Word d n, hit P x * (rowValue v x).re = 0 := by
  have hc : P.card < (univ : Finset (Fin d)).card := by
    rw [mem_pairs.mp hP, card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hc
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)
  rw [mul_zero, ← update_sum i]
  apply sum_eq_zero
  intro x _
  simp only [hit_unchanged hi, ← mul_sum, ← Complex.re_sum, row_update_sum hv,
    Complex.zero_re, mul_zero]

theorem short_iid_ties_gap (hd : 3 ≤ d) (hn : 0 < n) (hv : Laws.linear v = 0) :
    (n : ℝ) * iid (fun x : Word d n => ties x * gap v x) = pairCount d := by
  have hz : iid (fun x : Word d n => ties x * (rowValue v x).re) = 0 := by
    unfold iid ties
    simp only [sum_mul]
    rw [sum_comm, sum_eq_zero (fun P hP => short_zero_on_pair hd hn hv hP), zero_div]
  simp only [gap, mul_sub, mul_one, iid_sub, hz, sub_zero, iid_ties hn]

theorem short_repeated_lower (hd : 3 ≤ d) (hn : 0 < n) (hv : Laws.linear v = 0)
    (ha : ∀ z, amplitude v z ≤ 2) :
    (n : ℝ) * pairCount d ≤ (n : ℝ)^2 * iid (fun x : Word d n => repeated x * gap v x) +
      SteinerMatchings.Saturation.remainder d := by
  have hh := iid_mono (d := d) (repeated_gap ha)
  rw [iid_add, iid_mul (1 + (2 : ℝ)^d)] at hh
  have he := mul_le_mul_of_nonneg_left (iid_doubles hn d) (by positivity : 0 ≤ 1 + (2 : ℝ)^d)
  unfold SteinerMatchings.Saturation.remainder
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (n : ℝ)),
    congrArg (fun t => (n : ℝ) * t) (short_iid_ties_gap hd hn hv)]

theorem short_mass (h : Range d n) (hE : IsDesign d E) :
    1 / 2 ≤ distinctPart d n := by
  have hw := Design.completion_balanced h.dn hE
  have hq := Design.genuine_law (by have := h.dim; omega) h.dn hE
  have he := decomposition h.dn E (fun _ => 1)
  have he' : (1 : ℝ) = distinctPart d n + iid (repeated (d := d) (n := n)) := by
    simpa only [av, mul_one, hw.total (by have := h.dim; omega) h.order, hq.total] using he
  have hc := mul_le_mul_of_nonneg_left (iid_mono (d := d) (n := n) repeated_le) h.npos.le
  rw [iid_ties h.order] at hc
  apply le_of_mul_le_mul_left _ h.npos
  have twice : 2 * pairCount d ≤ n := by
    have hl := h.dim
    have hu := h.upper
    have hn := h.length
    interval_cases d <;> norm_num [pairCount,Nat.choose] <;> omega
  linarith [twice, congrArg (fun t => (n : ℝ) * t) he']

theorem first_cost (h : Range d n) (hE : IsDesign d E)
    (hv : Peak (completion d E) (1/4) v) (hl : Laws.linear v = 0) :
    loss (Laws.genuine d E) v + pairCount d ≤
      (n : ℝ) * (1 - value (completion d E) v) + 1000 / n := by
  have hw := Design.completion_balanced h.dn hE
  have hq := Design.genuine_law (by have := h.dim; omega) h.dn hE
  have he := decomposition h.dn E (gap v)
  rw [gap_average (by have := h.dim; omega) h.order hw] at he
  have hr := short_repeated_lower h.dim h.order hl (amplitude_two h.dim h.order hw hv)
  have hg := mul_le_mul_of_nonneg_left (short_gap_genuine h hq hv.unit) (distinctPart_nonneg d n)
  have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg (n : ℝ))
  have hs := congrArg (fun t => (n : ℝ)^2 * t) he
  apply le_of_mul_le_mul_left _ h.npos
  unfold loss
  have slack : SteinerMatchings.Saturation.remainder d ≤ 1000 := by
    have hl := h.dim
    have hu := h.upper
    interval_cases d <;> norm_num [SteinerMatchings.Saturation.remainder,pairCount,Nat.choose]
  rw [mul_add (n:ℝ) _ (1000/n),mul_div_cancel₀ _ h.npos.ne']
  linarith

end

end SteinerMaxima.Profiles
