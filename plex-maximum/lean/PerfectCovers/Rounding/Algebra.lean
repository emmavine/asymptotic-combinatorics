module

public import PerfectCovers.Rounding.Faithful
public import PerfectCovers.Rounding.Operations

@[expose] public section

/-! Choosing operations and rounding triple products. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

theorem algebra_step : AlgebraStep := by
  intro n L P H s d
  have hp := d.pos
  obtain ⟨e,he⟩ := d.approx 1 (faithful.one _ (by positivity))
  have hi (g : H) := d.approx (conjugate (s g))
    ((d.good g).conj.mono (by linarith))
  have hm (g h : H) := d.approx (s g * s h)
    (((d.good g).mul (d.good h)).mono (by linarith))
  choose inv hinv using hi
  choose op hop using hm
  have ha : Operations s (20000*P) e inv op :=
    ⟨fun g => (d.good g).1,by positivity,d.unique,he,hinv,hop⟩
  exact ha.group

end

end PerfectCovers.Half.Round
