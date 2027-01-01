module

public import SpectralFactors.Pairs.Simultaneous

@[expose] public section

/-! Two disjoint internal edges can be made eligible at once. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))

def request (x y : V) (i : I) (ω : P.Outcome) :=
  T.bit i x ω = true ∧ T.bit i y ω = false

def simultaneous (x y s t : V) (i : I) (ω : P.Outcome) :=
  f.request T x y i ω ∧ f.request T s t i ω

def success (x y s t : V) (i : I) (ω : P.Outcome) : ℝ :=
  if f.simultaneous T x y s t i ω then 1 else 0

lemma request_prob (hxy : x ≠ y) (i : I) :
    Scale.unit R^2/32 ≤ P.prob (f.request T x y i) := by
  have hh := (abs_le.mp (T.pair i x y true false hxy)).1
  have hu := f.scale.unit_pos
  have hb := mul_le_mul (f.interior x true) (f.interior y false) (by positivity)
    (f.side_pos x true).le
  have he : Scale.unit R^2 = tiny R 2 := by simp [Scale.unit,tiny,div_pow]
  have hc : 192*slack R ≤ Scale.unit R^2 := by
    rw [he]; exact f.scale.absorb (by norm_num) (by decide)
  unfold request
  linarith only [hh,hb,hc]

lemma joint_prob (hxy : x ≠ y) (hst : s ≠ t)
    (hx : x ∈ f.A) (hy : y ∈ f.A) (hs : s ∉ f.A) (ht : t ∉ f.A) (i : I) :
    2*tiny R 5 ≤ P.expect (f.success T x y s t i) := by
  have h₁ := T.separate i x s hx hs
  have h₂ := T.separate i x t hx ht
  have h₃ := T.separate i y s hy hs
  have h₄ := T.separate i y t hy ht
  have hh : P.prob (f.simultaneous T x y s t i) =
      P.prob (f.request T x y i)*P.prob (f.request T s t i) :=
    P.prob_independent (Letters.two_dep T i x y true false) (Letters.two_dep T i s t true false)
      (by simp [h₁,h₂,h₃,h₄,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄])
  have he : P.expect (f.success T x y s t i) = P.prob (f.simultaneous T x y s t i) := by
    rw [P.prob_eq_expect]
    rfl
  rw [he,hh]
  apply le_trans _ (mul_le_mul (f.request_prob T hxy i) (f.request_prob T hst i)
    (by positivity) (P.prob_nonneg _))
  have ha : Scale.unit R^2/32 * (Scale.unit R^2/32) = tiny R 4/1024 := by
    have := f.scale.pos
    unfold Scale.unit tiny
    field_simp
    ring
  rw [ha]
  linarith only [f.scale.absorb (c:=2048) (i:=4) (j:=5) (by norm_num) (by decide)]

lemma success_local (x y s t : V) (i : I) :
    P.DependsOn (f.success T x y s t i) (lane T {x,y,s,t} i) := by
  intro ω ω' he
  have ht (w : V) (hw : w ∈ ({x,y,s,t}:Finset V)) : T.bit i w ω = T.bit i w ω' := by
    apply T.dep i w
    intro j hj
    have heq : j = T.key i w := mem_singleton.mp hj
    exact he j (mem_image.mpr ⟨w,hw,heq.symm⟩)
  simp only [success,simultaneous,request,ht x (by simp),ht y (by simp),
    ht s (by simp),ht t (by simp)]
  split
  · exact (if_pos (by assumption)).symm
  · exact (if_neg (by assumption)).symm

end Zero.Frame

end

end SpectralFactors
