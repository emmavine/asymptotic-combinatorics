module

public import SpectralFactors.Crossing.Event
public import SpectralFactors.Bipartite.Final

@[expose] public section

/-! The finite family of bipartite partitions with prescribed degrees. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}
variable [Nonempty V]

def family (I : Type) [Fintype I] :=
  univ.filter (fun Q : Option I → Edges V =>
    Bipartite.Partition G (Shares.allot I f.r f.r₀) Q)

lemma mem_family {Q : Option I → Edges V} :
    Q ∈ f.family I ↔ Bipartite.Partition G (Shares.allot I f.r f.r₀) Q := by
  simp only [family,mem_filter,mem_univ,true_and]

lemma all_parts (Q : Option I → Edges V) (hq : Q ∈ f.family I) :
    Bipartite.Partition G (Shares.allot I f.r f.r₀) Q :=
  f.mem_family.mp hq

lemma count_parts (hi : Fintype.card I = Scale.rows R) :
    ((f.family I).card:ℝ) * exp ((G.card:ℝ) *
      (log d - log ((Scale.rows R:ℝ)+1) - 2)) ≤ (col G d:ℝ) := by
  have hh := Bipartite.count_partitions f.simple (f.plan.sum hi) (f.all_parts (I:=I))
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,hi,← f.base.half_edges] at hh
  exact hh

def radius := 2*tiny R 52 * ((Fintype.card V:ℝ)*d) + ((Fintype.card V:ℝ)*f.r₀)/2

lemma radius_bound : f.radius ≤ 6*Scale.unit R*G.card := by
  have he : tiny R 52 ≤ Scale.unit R := by
    simpa [Scale.unit,tiny] using f.scale.decrease (by decide : 1 ≤ 52)
  have hc := mul_le_mul_of_nonneg_right f.plan.high
    (by positivity : 0 ≤ (Fintype.card V:ℝ)*d)
  have hl := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (Fintype.card V:ℝ)*d)
  rw [radius,f.plan.fraction,f.base.half_edges]
  linarith only [hc,hl]

include f in
lemma positive_edges : (0:ℝ) < G.card := by
  rw [f.base.half_edges]
  exact div_pos (mul_pos (by exact_mod_cast Fintype.card_pos) f.scale.dpos) (by norm_num)

end Zero.Frame

end

end SpectralFactors
