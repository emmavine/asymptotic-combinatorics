module

public import Variance.Steps
public import LatinSeq.Entropy.Inequality
public import Intercalates.Assembly.Transfer

@[expose] public section

/-!
# `Donsker`, the Donsker-Varadhan inequality for the first `t` rows
-/

namespace Variance.Laws

open Finset Equiv Intercalates
open Intercalates.Assembly (EU rounds sum_uniformLaw_smul E_qKern_eq_seq)

theorem EU_eq {n t : ℕ} (ht : t ≤ n) (f : List (Perm (Fin n)) → ℝ) :
    EU n (fun F => f (rounds t F)) = ∑ σ : Fin t → Perm (Fin n), LatinSeq.pStar σ * f (List.ofFn σ) := by
  have h := sum_uniformLaw_smul ht fun σ => f (List.ofFn σ)
  refine Eq.trans h.symm (sum_congr rfl fun σ _ => ?_)
  rw [smul_eq_mul, LatinSeq.uniformLaw_eq ht]

theorem E_eq {n t : ℕ} (ht : t ≤ n) (f : List (Perm (Fin n)) → ℝ) :
    (qKern n).E t f [] = ∑ σ : Fin t → Perm (Fin n), LatinSeq.qW σ * f (List.ofFn σ) := by
  rw [E_qKern_eq_seq ht]
  exact sum_congr rfl fun σ _ => by rw [smul_eq_mul, LatinSeq.seqLaw_eq]

theorem donsker : Donsker := by
  intro n t ht f lam lam0
  have h := LatinSeq.Entropy.Epre_log_le ht (fun σ : Fin t → Perm (Fin n) => Real.exp (lam * f (List.ofFn σ)))
    (fun _ => (Real.exp_pos _).le) (fun _ _ => Real.exp_pos _) le_rfl
  have e : LatinSeq.Epre n t (fun σ => Real.log (Real.exp (lam * f (List.ofFn σ)))) =
      lam * ∑ σ : Fin t → Perm (Fin n), LatinSeq.pStar σ * f (List.ofFn σ) := by
    unfold LatinSeq.Epre
    rw [mul_sum]
    exact sum_congr rfl fun σ _ => by dsimp only; rw [Real.log_exp]; ring
  rw [e, ← E_eq ht (fun h => Real.exp (lam * f h)), ← LatinSeq.relEnt_eq ht] at h
  rw [EU_eq ht, le_div_iff₀ lam0, mul_comm]
  exact h

end Variance.Laws
