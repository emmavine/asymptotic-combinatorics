module

public import ProperPlex.Arithmetic.Remainder
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ProperPlex
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n : ℕ}
  {δ : E → ℝ} {θ : V → ℝ} {K : ℕ} {P : ℝ} {j : E → ℤ} {J : ℤ}

noncomputable def offset (A : E → Finset V) (q : ℕ) (δ : E → ℝ) (P : ℝ) (v : V) : ℝ :=
  (starSum A δ v - P/3)/q

theorem offset_cell (ht : triples A) (hq : 0 < q) (δ : E → ℝ) (P : ℝ) (e : E) :
    cellSum A (offset A q δ P) e = δ e - (P - psi A q δ e)/q := by
  have hn : (q : ℝ) ≠ 0 := by positivity
  rw [psi_expansion]
  simp only [cellSum, offset, ← sum_div, sum_sub_distrib,sum_const,ht e,nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem Remainder.adjusted (h : Remainder A ρ q w n K δ P j J)
    (ht : triples A) (hq : 0 < q) (hl : Lifts A θ δ) (e : E) :
    Turns (cellSum A (θ - offset A q δ P) e) ((j e : ℝ) / q) := by
  have he : cellSum A (θ - offset A q δ P) e =
      cellSum A θ e - cellSum A (offset A q δ P) e := by
    simp [cellSum,sum_sub_distrib]
  rw [he,offset_cell ht hq, h.value]
  obtain ⟨z,hz⟩ := (hl e).symm
  exact ⟨z,by rw [hz]; ring⟩

theorem starTotal_steiner {B : System n} (hB : IsSteiner B)
    (δ : ↥B → ℝ) (P : ℝ) :
    ∑ v, offset (steiner B) q δ P v =
      (3 * ∑ e, δ e - n * (P/3)) / q := by
  simp only [offset, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    (triples.steiner_card hB).sum_stars, nsmul_eq_mul]
  norm_num
  ring

theorem steiner_offset_total {B : System n} (hB : IsSteiner B)
    (δ : ↥B → ℝ) (P : ℝ) (J : ℤ) (hn : 9 ≤ n)
    (he : (((n-1)/2 : ℕ) : ℝ) * P - 3 * ∑ e, δ e = (J : ℝ)) :
    ∑ v, offset (steiner B) ((n-1)/2-1) δ P v =
      P/3 - (J : ℝ) / (((n-1)/2-1 : ℕ) : ℝ) := by
  have hd : 3 * ((n-1)/2) = n + ((n-1)/2-1) := by
    let a : Fin n := ⟨0,by omega⟩
    have hw := sum_on_star (steiner B) a (fun _ => (1 : ℕ))
    have hc (u) : codegree (steiner B) a u = (if a = u then (n-1)/2-1 else 0)+1 := by
      rw [hB.codegrees]
      split <;> omega
    simp only [starSum,cellSum,sum_const,triples.steiner_card hB _,smul_eq_mul,mul_one,
      hB.regular a,hc,sum_add_distrib,sum_ite_eq, mem_univ, ↓reduceIte, card_univ,
      Fintype.card_fin] at hw
    omega
  have hp : (0:ℝ) < (((n-1)/2-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<(n-1)/2-1 by omega)
  have heq : 3 * (((n-1)/2 : ℕ) : ℝ) = n + (((n-1)/2-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 3*((n-1)/2)=n+((n-1)/2-1) by omega)
  rw [starTotal_steiner hB, ← he]
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * P) heq]

end ProperPlex
