module

public import SpectralFactors.Dealer.Rates

@[expose] public section

/-! Simultaneous degree and cardinality controls at the ordinary scale. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw SpectralFactors.Zero SpectralFactors.Zero.Frame Bits

namespace Dealer

variable {V I : Type} [Fintype V] [Fintype I] {G H S : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V} {W : I → Finset V → ℝ} {i j : I}

def Estimate (C : Edges V) (w : Finset V → ℝ) (S : Edges V) (R : ℕ) (N : ℝ) :=
  |((S ∩ C).card:ℝ) - (∑ e ∈ S, w e) / rows R| ≤ 2*tiny R 100 * (N/rows R)

def Degree (C : Edges V) (w : Finset V → ℝ) (H : Edges V) (R d : ℕ) :=
  ∀ x, |(deg (H ∩ C) x:ℝ) - (∑ e ∈ starAt H x, w e) / rows R| ≤
    2*tiny R 100 * per R d

namespace Deck

variable (q : Deck G E W R d)
include q

lemma translate (hs : S ⊆ G) (hN : (S.card:ℝ) ≤ N)
    (h : |u - ∑ e ∈ S, q.table.p e i| ≤ noise R*N) :
    |u - (∑ e ∈ S, W i e)/rows R| ≤ 2*tiny R 100 * (N/rows R) := by
  apply (merge h (q.probability_sum hs i)).trans
  rw [noise_split q.scale]
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN q.rows_pos.le)
    (q.scale.tiny_pos 100).le
  linarith only [hh]

theorem counts (hs : S ⊆ G) (hn : small R ≤ N) (hs' : (S.card:ℝ) ≤ N)
    (i : I) :
    Guard q.table.law d 1 (fun ω => Estimate (q.table.part ω i) (W i) S R N) :=
  (Draw.count q.table q.scale hs hn hs' i).imp fun _ h => q.translate hs hs' h

lemma star_sub' (hs : S ⊆ G) (x : V) : starAt S x ⊆ G :=
  (star_sub S x).trans hs

theorem degrees (hs : S ⊆ G) (i : I) :
    Guard q.table.law d 1 (fun ω => Degree (q.table.part ω i) (W i) S R d) := by
  apply (Draw.degrees q.table q.scale q.simple q.degree hs i).imp
  intro ω h x
  have hh : ((starAt S x).card:ℝ) ≤ d :=
    real_card ((deg_mono hs x).trans (q.degree x))
  exact q.translate (q.star_sub' hs x) hh (h x)

lemma deg_upper (hs : S ⊆ G) (h : Degree H (W i) S R d) (x : V) :
    (deg (S ∩ H) x:ℝ) ≤ weight R * per R d := by
  have hb : (∑ e ∈ starAt S x, W i e) ≤ 16*(R:ℝ)^2*d := by
    apply (sum_le_sum (s:=starAt S x) (fun _ he => (q.w_range (q.star_sub' hs x he) i).2)).trans
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (real_card ((deg_mono hs x).trans (q.degree x)))
      (by positivity)
  have he := div_le_div_of_nonneg_right hb q.rows_pos.le
  rw [mul_div_assoc] at he
  have hh : 16*(R:ℝ)^2+2*tiny R 100 ≤ weight R := by
    have hu := q.scale.scale (c:=18) (i:=2) (j:=4) (by norm_num) (by decide)
    unfold weight
    linarith only [hu,q.scale.tiny_one 100,one_le_pow₀ q.scale.one (n:=2)]
  have hc := mul_le_mul_of_nonneg_right hh q.scale.per_pos.le
  have hd := (abs_le.mp (h x)).2
  unfold per at hd hc ⊢
  linarith only [he,hd,hc]

end Deck

end Dealer

end

end SpectralFactors
