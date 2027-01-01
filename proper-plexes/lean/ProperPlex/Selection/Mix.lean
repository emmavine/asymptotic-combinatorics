module

public import ProperPlex.Choice.Correction
public import ProperPlex.Arithmetic.Steiner

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

def mix (θ : ι → V → ℝ) (a : ι → ℤ) (v : V) : ℝ :=
  ∑ i, (a i : ℝ) * θ i v

theorem mix_total (θ : ι → V → ℝ) (a : ι → ℤ) :
    ∑ v, mix θ a v = dot a (fun i => ∑ v, θ i v) := by
  simp only [mix,dot,mul_sum]
  rw [sum_comm]

theorem mix_lifts (hd : ∀ i, Lifts A (θ i) (δ i)) (a : ι → ℤ) :
    Lifts A (mix θ a) (combination δ a) := by
  intro e
  have he : cellSum A (mix θ a) e = ∑ i, (a i : ℝ) * cellSum A (θ i) e := by
    simp only [cellSum, mix,mul_sum]
    rw [sum_comm]
  rw [he]
  exact Turns.sum fun i _ => (hd i e).mul_int (a i)

theorem psi_combination (A : E → Finset V) (q : ℕ) (δ : ι → E → ℝ)
    (a : ι → ℤ) (f : E) :
    psi A q (combination δ a) f = dot a (fun i => psi A q (δ i) f) := by
  simp only [psi, combination,dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Average of the integral weights over the retained cells. -/
def meanWeight (A : E → Finset V) (q w k : ℕ) (G : Finset E) (e : E) : ℝ :=
  ((k : ℝ) / w / G.card) * ∑ f ∈ G, (weight A q f e : ℝ)

theorem meanWeight_star (hw : WeightLaw A q w) (hG : 0 < G.card) (hw' : 0 < w)
    (k : ℕ) (v : V) : starSum A (meanWeight A q w k G) v = (k : ℝ) := by
  have hn : (G.card : ℝ) ≠ 0 := by positivity
  have hn' : (w : ℝ) ≠ 0 := by positivity
  unfold starSum meanWeight
  rw [← mul_sum,sum_comm]
  simp_rw [hw.real_sum, sum_const,nsmul_eq_mul]
  field_simp

theorem meanWeight_support (hs : Supported A q D G) (w k : ℕ) (e : E) (he : e ∉ D) :
    meanWeight A q w k G e = 0 := by
  rw [meanWeight,sum_eq_zero (fun f hf => by rw [hs f hf e he, Int.cast_zero]), mul_zero]

theorem meanWeight_eval (A : E → Finset V) (q w k : ℕ) (G : Finset E) (y : E → ℝ) :
    ∑ e, meanWeight A q w k G e * y e =
      ((k : ℝ) / w / G.card) * ∑ f ∈ G, psi A q y f := by
  simp only [meanWeight,mul_assoc,Finset.sum_mul,psi, ← Finset.mul_sum]
  congr 1
  rw [sum_comm]

def target (A : E → Finset V) (q w k : ℕ) (G : Finset E)
    (θ : ι → V → ℝ) (δ : ι → E → ℝ) (i : ι) : ℝ :=
  k * (∑ v, θ i v) - ∑ e, meanWeight A q w k G e * δ i e

theorem target_mix (A : E → Finset V) (q w k : ℕ) (G : Finset E)
    (θ : ι → V → ℝ) (δ : ι → E → ℝ) (a : ι → ℤ) :
    dot a (target A q w k G θ δ) =
      k * (∑ v, mix θ a v) - ∑ e, meanWeight A q w k G e * combination δ a e := by
  rw [mix_total,← combination_dual,dot]
  unfold target
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  rw [dot,mul_sum]
  apply sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

end

end ProperPlex.Selection
