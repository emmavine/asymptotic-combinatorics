module

public import SteinerMatchings.Diagonal.Contraction

@[expose] public section

/-! Removing the square terms from every copy of the diagonal pair. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

variable {G : Vec (Fin n) → ℂ}

theorem contract_pow (hn : 0 < n) (v : Vec (Fin n)) (j : ℕ) (hg : Span k G)
    (hk : k+2*j = S.card) :
    readOn S (fun z => pair v z ^ j * G z) = readOn S (fun z => reduced v z ^ j * G z) := by
  induction j generalizing k G with
  | zero => simp
  | succ j ih =>
    have hp := ((pair_span hn v).pow j).mul hg
    have hr := (reduced_span hn v).mul hg
    have hh := contract (S := S) hn v hp (by omega)
    rw [show (fun z => pair v z ^ (j+1) * G z) = fun z =>
      pair v z * (pair v z ^ j * G z) by funext z; ring, hh]
    rw [show (fun z => reduced v z * (pair v z ^ j * G z)) = fun z =>
      pair v z ^ j * (reduced v z * G z) by funext z; ring, ih hr (by omega)]
    simp only [pow_succ, mul_assoc]

theorem transform : Transform := by
  intro n j hj v
  have hn : 0 < n := by omega
  have hg := (linear_span.powers 2).mul ((herm_span hn v).powers (n - (2*j+2)))
  have he : (univ : Finset (Fin n)).card = n := by simp
  have hc := contract_pow (S := univ) hn v j hg (by omega)
  have he' (G : Vec (Fin n) → ℂ) :
      readOn univ G = Localization.bracket n G (Laws.test ∅) := by
    rw [readOn, he, compl_univ]
  rw [moment, ← he', mixed, he, ← show (fun z => pair v z ^ j *
      (Laws.linear z ^ 2 * herm v z ^ (n-(2*j+2)))) = (fun z => pair v z ^ j *
      Laws.linear z ^ 2 * herm v z ^ (n-(2*j+2))) by funext z; ring, hc]
  congr 1
  funext z
  rw [reduced, mul_pow, show n-(j+2) = j+(n-(2*j+2)) by omega, pow_add]
  ring

end

end SteinerMatchings.Diagonal
