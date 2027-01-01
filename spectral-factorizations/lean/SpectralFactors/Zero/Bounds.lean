module

public import SpectralFactors.Zero.Sampling

@[expose] public section

/-! Both labels admit enough transfers to meet the exact size. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits

namespace Zero

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {b : V → Bool}
variable {d R r r₀ k a : ℕ} {c N X Y : ℝ} {C : Bool → Edges V}

lemma error_le (z : Large R d) : 100*Scale.error R ≤ Scale.unit R := by
  simpa only [Scale.unit,Scale.error,tiny,pow_one] using
    z.absorb (c:=100) (i:=1) (j:=122) (by norm_num) (by decide)

lemma half_pos (p : Plan R d r r₀ c)
    (hh : |X-N/2| ≤ Scale.error R*N) (hn : 0 < N) : 0 < X := by
  have hc : Scale.error R ≤ 1/100 := by linarith only [error_le p.scale,p.scale.unit_le]
  linarith only [hn,(abs_le.mp hh).1,mul_le_mul_of_nonneg_right hc hn.le]

lemma count_pair (h : Valid G (fun _ => G) C) :
    ((C true).card : ℝ) + (C false).card = G.card := by
  have hh := h.size
  rw [Fintype.sum_bool] at hh
  exact_mod_cast hh

lemma resources (p : Plan R d r r₀ c) (h : Chosen G C R d c N)
    (hh : |(G.card:ℝ)-N/2| ≤ Scale.error R*N) (hn : 0 < N) (i : Bool) :
    Scale.unit R*N/2 ≤ (C i).card := by
  have hc := abs_le.mp (doubled p h.count hh)
  have he := mul_le_mul_of_nonneg_right (error_le p.scale) hn.le
  have hu := mul_le_mul_of_nonneg_right p.low hn.le
  have hp := mul_le_mul_of_nonneg_right p.cap hn.le
  have hv := count_pair h.valid
  cases i
  · linarith only [hv,hc.2,(abs_le.mp hh).1,he,hu,hp,hn]
  · linarith only [he,hu,hc.1]

def demand (G : Edges V) (k : ℕ) (i : Bool) : ℤ :=
  if i then (k:ℤ) else (G.card:ℤ)-k

lemma demand_sum (G : Edges V) (k : ℕ) : ∑ i, demand G k i = (G.card:ℤ) := by
  simp [demand,Fintype.sum_bool]

lemma demand_close (p : Plan R d r r₀ c) (h : Chosen G C R d c N)
    (hh : |(G.card:ℝ)-N/2| ≤ Scale.error R*N)
    (hk : |(k:ℝ)-c*N| ≤ Scale.error R*N) (hn : 0 < N) (i : Bool) :
    3*|(demand G k i:ℝ) - (C i).card| ≤ tiny R 116*N := by
  have hc := abs_le.mp (doubled p h.count hh)
  have he := mul_le_mul_of_nonneg_right
    (p.scale.absorb (c:=9) (i:=116) (j:=122) (by norm_num) (by decide)) hn.le
  change 9*Scale.error R*N ≤ _ at he
  have hv := count_pair h.valid
  have h₁ := abs_le.mp hk
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 3),abs_le]
  cases i <;> simp only [demand,Bool.false_eq_true,↓reduceIte,Int.cast_sub,Int.cast_natCast]
    <;> constructor <;> linarith only [hc.1,hc.2,h₁.1,h₁.2,hv,he]

lemma price_zero (z : Large R d) (hn : 0 < N) :
    tiny R 116*N + 8*(tiny R 116*N)/(tiny R 102*d)*d < Scale.unit R*N/2 := by
  have hr := z.pos
  have hd := z.dpos
  have he : tiny R 116*N/(tiny R 102*d)*d = tiny R 14*N := by
    unfold tiny
    field_simp
  simpa only [Scale.unit,tiny,pow_one] using
    price z (by decide : 1 < 116) (by decide : 1 < 14) hn he.le

end Zero

end

end SpectralFactors
