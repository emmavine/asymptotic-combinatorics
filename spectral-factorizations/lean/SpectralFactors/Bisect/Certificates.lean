module

public import SpectralFactors.Bisect.Skeleton
public import SpectralFactors.Bisect.Bounds

@[expose] public section

/-! Precise degree controls in the sampled graph, including unselected centres. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Budget

variable {V : Type} [Fintype V] {P : FinProd} {G : Edges V} {U : Finset V}
    {d : ℕ} {L Q a ε p : ℝ} {R : Sample P (V × Bool)}

lemma neighbor_mass (hs : Simple G) (hu : Carried G U)
    (hp : ∀ x ∈ tube U, R.density x = p) (x : V × Bool) :
    R.mass (nbr (copies G) x) = p * deg G x.1 := by
  have hh (y) (hy : y ∈ nbr (copies G) x) := hp y ((carried hs hu).nbr_sub _ hy)
  rw [Sample.mass,sum_congr rfl hh,sum_const,nsmul_eq_mul,card_nbr (simple hs),
    degree hs,mul_comm]

lemma precise (b : Rules d L Q a ε p)
    (z : Restrict.Input (copies G) (tube U) R (2*Q) a 4 p p) :
    Guard P d 1 (fun ω => ∀ x ∈ tube U,
      |((R.sel (nbr (copies G) x) ω).card : ℝ) - R.mass (nbr (copies G) x)| ≤ ε) := by
  have hd (x) : deg (copies G) x ≤ d := Nat.cast_le.mp ((z.upper x).trans b.cap)
  have hc (i) : (R.bag (tube U) i).card ≤ d := by
    exact (show (R.bag (tube U) i).card ≤ 4 by exact_mod_cast z.blocks i).trans b.size
  unfold Guard
  simp only [one_mul]
  let g (x : V × Bool) (ω : P.Outcome) :=
    |((R.sel (nbr (copies G) x) ω).card : ℝ) - R.mass (nbr (copies G) x)| ≤ ε
  apply Restrict.all_neighbors z.simple z.inside hd hc g (cost b.hd)
  intro x _
  have hn := R.uses_card (nbr (copies G) x)
  rw [card_nbr z.simple] at hn
  have hpay : 2*Budget.rate d*(R.uses (nbr (copies G) x)).card ≤ time d := by
    have hp : ((R.uses (nbr (copies G) x)).card : ℝ) ≤ base d ^ 2 := by
      apply (Nat.cast_le.mpr (hn.trans (hd x))).trans
      exact (le_base d).trans (le_self_pow₀ (base_one d) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) (rate_pos d).le)).trans
      ((pay b.hd).trans (time_ge b.hd))
  refine R.count_cert (by norm_num : (0:ℝ) ≤ 4) (fun i =>
    (Nat.cast_le.mpr (card_le_card (R.bag_mono (z.inside.nbr_sub x) i))).trans
      (z.blocks i)) b.error (time_ge b.hd) hpay ?_
  rw [card_nbr z.simple]
  have ht : 0 ≤ time d := by linarith only [time_ge b.hd]
  linarith only [mul_le_mul_of_nonneg_left (z.upper x) ht,b.variance]

theorem restriction : RestrictionStep := by
  intro V _ P G U d L Q a ε p R b hs hu hc he hb hp
  have z := b.input hs hu hc he hb hp
  have g := (b.expansion z).both (precise b z)
  rw [show (2:ℝ)+1=3 by norm_num] at g
  apply g.imp
  intro ω hω
  refine ⟨hω.1,?_⟩
  intro x hx
  simpa only [neighbor_mass hs hu hp] using hω.2 x hx
end

end SpectralFactors.Bisect
