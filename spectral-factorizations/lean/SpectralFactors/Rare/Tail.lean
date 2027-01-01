module

public import SpectralFactors.Rare.Moment
public import SpectralFactors.Vertex.Sample

@[expose] public section

/-! Concentration for rare events with at most two points per block. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Rare

variable {P : FinProd} {r : ℝ}

variable {V : Type} (R : Sample P V) (S : Finset V)

def part (i : P.ι) (ω : P.Outcome) : ℝ := (R.bag (R.sel S ω) i).card

lemma part_dep (i : P.ι) : P.DependsOn (part R S i) ↑({i} : Finset P.ι) := by
  intro ω η heq
  have ha : R.bag (R.sel S ω) i = R.bag (R.sel S η) i := by
    ext x
    simp only [Sample.mem_bag, Sample.mem_sel]
    by_cases h : R.key x = i
    · have he := R.dep x ω η (fun j hj => heq j (by rw [← h]; exact hj))
      rw [he]
    · simp [h]
  unfold part
  rw [ha]

lemma mgf (hsz : ∀ i, (R.bag S i).card ≤ 2) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    P.expect (fun ω => exp (s * (((R.sel S ω).card : ℝ) - R.mass S))) ≤
      exp (2*s^2*R.mass S) := by
  have hu (i : P.ι) (ω) : part R S i ω ≤ 2 := by
    have hh := (card_le_card (R.bag_mono (R.sel_sub S ω) i)).trans (hsz i)
    unfold part; exact_mod_cast hh
  have h := centered (part R S) (part_dep R S) (fun _ _ => Nat.cast_nonneg _) hu hs
    (fun ω => ((R.sel S ω).card : ℝ)) (fun ω => (R.spread _).symm)
  rw [R.mean] at h
  exact h

lemma tail (hsz : ∀ i, (R.bag S i).card ≤ 2) {η t u : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (ht : 1 ≤ t) (hu : η * R.mass S ≤ u) (ht' : 24*t ≤ η*u) :
    P.prob (fun ω => u ≤ |((R.sel S ω).card : ℝ) - R.mass S|) ≤ exp (-(2*t)) := by
  let s := η/4
  have hn : 0 ≤ s := by unfold s; positivity
  have hs : |s| ≤ 1/2 := by rw [abs_of_nonneg hn]; unfold s; linarith
  have hl := mgf R S hsz hs
  have hr := mgf R S hsz (s:=-s) (by rwa [abs_neg])
  rw [neg_sq] at hr
  have hm := P.two_tails (fun ω => ((R.sel S ω).card : ℝ)) u s hn
  rw [R.mean] at hm
  apply le_of_mul_le_mul_right _ (exp_pos (s*u))
  refine hm.trans ((add_le_add hl hr).trans ?_)
  rw [← two_mul, ← exp_add]
  refine (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ exp t by linarith [add_one_le_exp t]) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold s
  linarith only [ht',mul_le_mul_of_nonneg_left hu hη.le]

theorem certified (hsz : ∀ i, (R.bag S i).card ≤ 2) {η t u : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (ht : 1 ≤ t)
    (hu : η * R.mass S ≤ u) (ht' : 24*t ≤ η*u) (hr : 2*r*(R.uses S).card ≤ t) :
    Cert P r (fun i => if i ∈ R.uses S then exp (-t) else 0)
      (fun ω => |((R.sel S ω).card : ℝ) - R.mass S| ≤ u) := by
  refine Cert.event _ _ ?_ ht hr ?_
  · intro ω ω' he
    dsimp only
    rw [R.sel_dep S ω ω' he]
  · exact (P.prob_mono (fun ω h => (lt_of_not_ge h).le)).trans (tail R S hsz hη h1 ht hu ht')

end Rare

end

end SpectralFactors
