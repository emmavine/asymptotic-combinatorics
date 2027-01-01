module

public import SpectralFactors.Whole.Select

@[expose] public section

/-! Taking an independent eligible label on each edge. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw SpectralFactors.Zero SpectralFactors.Zero.Frame Bits

namespace Dealer

variable {V I : Type} [Fintype V] [Fintype I] {G H S : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V} {W : I → Finset V → ℝ} {i j : I}

/-- A list of nonnegative weights on eligible labels. -/
structure Deck (G : Edges V) (E : I → Edges V) (W : I → Finset V → ℝ)
    (R d : ℕ) : Prop where
  scale : Large R d
  simple : Simple G
  degree : ∀ x, deg G x ≤ d
  exists_edge : G.Nonempty
  normal : Normal G W R
  bounds : ∀ e ∈ G, ∀ i, (e ∈ E i → Scale.unit R/2 ≤ W i e ∧ W i e ≤ 16*(R:ℝ)^2) ∧
    (e ∉ E i → W i e = 0)

def total (W : I → Finset V → ℝ) (e : Finset V) := ∑ i, W i e

lemma prec_low (z : Large R d) : precision R ≤ Scale.unit R :=
  (Half.relax z).trans (Shares.error_unit z)

lemma prec_small (z : Large R d) : precision R ≤ 1/2 :=
  (prec_low z).trans (z.unit_le.trans (by norm_num))

lemma prec_tiny (z : Large R d) : 2*precision R ≤ Scale.unit R := by
  simpa only [Scale.unit,pow_one,tiny,precision] using
    z.absorb (c:=2) (i:=1) (j:=128) (by norm_num) (by decide)

namespace Deck

variable (q : Deck G E W R d)
include q

lemma rows_pos : (0:ℝ) < rows R := by exact_mod_cast q.scale.rows_pos

lemma w_range (he : e ∈ G) (i : I) : 0 ≤ W i e ∧ W i e ≤ 16*(R:ℝ)^2 := by
  by_cases h : e ∈ E i
  · have hh := (q.bounds e he i).1 h
    exact ⟨(div_nonneg q.scale.unit_pos.le (by norm_num)).trans hh.1,hh.2⟩
  · rw [(q.bounds e he i).2 h]
    exact ⟨le_rfl,by positivity⟩

lemma normal_range (he : e ∈ G) :
    (rows R:ℝ)/2 ≤ total W e ∧ total W e ≤ 2*rows R := by
  have hh := abs_le.mp (q.normal e he)
  have hc := mul_le_mul_of_nonneg_right (prec_small q.scale) q.rows_pos.le
  unfold total
  constructor <;> linarith only [hh.1,hh.2,hc,q.rows_pos]

lemma pos (he : e ∈ G) : 0 < total W e :=
  (half_pos q.rows_pos).trans_le (q.normal_range he).1

lemma eligible (he : e ∈ G) : ∃ i, e ∈ E i := by
  by_contra! h
  have hh : total W e = 0 := sum_eq_zero fun i _ => (q.bounds e he i).2 (h i)
  exact (q.pos he).ne' hh

def table : Table G I where
  nonempty := q.exists_edge
  p e i := W i e / total W e
  pos _ he i := div_nonneg (q.w_range he i).1 (q.pos he).le
  norm _ he := by
    rw [← sum_div]
    exact div_self (q.pos he).ne'

lemma prob (e : Finset V) (i : I) : q.table.p e i = W i e / total W e := rfl

lemma support (e : Finset V) (he : e ∈ G) (i : I) (h : 0 < q.table.p e i) : e ∈ E i := by
  by_contra hn
  rw [q.prob,(q.bounds e he i).2 hn,zero_div] at h
  exact lt_irrefl _ h

lemma valid {ω : q.table.law.Outcome} (h : 0 < q.table.law.weight ω) :
    Valid G E (q.table.part ω) := q.table.valid q.support h

end Deck

end Dealer

end

end SpectralFactors
