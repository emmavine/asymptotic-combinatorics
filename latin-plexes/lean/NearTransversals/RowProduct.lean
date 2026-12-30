module

public import NearTransversals.RowRead

@[expose] public section

/-! Separating the active row factors from the powers of the axes. -/

namespace NearTransversals

open Finset Prox
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {n j k h : ℕ}

def Kind.eval (w : Array3 n) (a : Point n) (lam : ℝ) (r : Point n) (t : Kind) :=
  ∑ v, t.weight w a lam v * ∏ i ∈ t.places, r (i,v i)

def missed (r : Choice3) (c : Fin 3 → ℂ) :=
  ∏ i : Fin 3, if i ∈ (chosen r).places then 1 else c i

def oriented (w : Array3 n) (a : Point n) (lam : ℝ) (r : Point n) (c : Fin 3 → ℂ)
    (t : Choice3) := (chosen t).eval w a lam r * missed t c

theorem rowForm_prod (w : Array3 n) (u : Point n) (lam : ℝ) (K : I → Kind) (z : Point n) :
    rowForm w u lam K z =
      (∏ j, (K j).eval w (scaled u) lam (remainder u z)) *
        ∏ i, overlap u z i ^ (n-rowDegree K i) := by
  simp only [rowForm,Kind.eval,Fintype.prod_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [wordForm,prod_mul_distrib,prod_mul_distrib,← mul_assoc]
  simp only [rowPlaces,occurrences,prod_filter]
  rw [prod_comm (s := (univ : Finset (Fin 3)))]
  simp only [prod_ite_mem_eq]

theorem profile_degree (r : Fin j → Choice3) (h : ℕ) (i : Fin 3) :
    rowDegree (profile h r) i = (univ.filter (fun t => i ∈ (chosen (r t)).places)).card + h := by
  rw [rowDegree,rowPlaces,occurrences,card_filter,card_filter,Fintype.sum_sum_type]
  have he (t : Fin 3) : (Kind.free t).places = {t} := rfl
  have hu : ∑ p : Fin 3 × Fin h, (if i = p.1 then (1:ℕ) else 0) = h := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp
  simp only [profile,Sum.elim_inl,Sum.elim_inr,he,mem_singleton,hu]
  rfl

theorem profile_missing (r : Fin j → Choice3) (hj : j ≤ k) (hk : k ≤ n) (i : Fin 3) :
    n - rowDegree (profile (n-k) r) i = k-j +
      (univ.filter (fun t => i ∉ (chosen (r t)).places)).card := by
  have he := card_filter_add_card_filter_not (s := univ) (fun t => i ∈ (chosen (r t)).places)
  rw [card_univ,Fintype.card_fin] at he
  rw [profile_degree]
  omega

theorem missing_prod (r : Fin j → Choice3) (c : Fin 3 → ℂ) (hj : j ≤ k) (hk : k ≤ n) :
    (∏ i, c i ^ (n-rowDegree (profile (n-k) r) i)) =
      (∏ t, missed (r t) c) * (∏ i, c i)^(k-j) := by
  rw [← prod_pow,missed_prod_aux,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [profile_missing _ hj hk,pow_add,mul_comm,← prod_const]
  simp only [prod_filter,ite_not]
where
  missed_prod_aux : (∏ t, missed (r t) c) =
      ∏ i, ∏ t, if i ∈ (chosen (r t)).places then 1 else c i := by
    unfold missed
    rw [prod_comm]

theorem profile_prod (w : Array3 n) (u : Point n) (lam : ℝ) (r : Fin j → Choice3)
    (hj : j ≤ k) (hk : k ≤ n) (z : Point n) :
    rowForm w u lam (profile (n-k) r) z =
      (∏ t, oriented w (scaled u) lam (remainder u z) (overlap u z) (r t)) *
        (∏ i, overlap u z i)^(k-j) *
        (∏ i : Fin 3, (Kind.free i).eval w (scaled u) lam (remainder u z))^(n-k) := by
  rw [rowForm_prod,missing_prod _ _ hj hk,Fintype.prod_sum_type]
  simp only [profile,Sum.elim_inl,Sum.elim_inr,Fintype.prod_prod_type,prod_const,
    card_univ,Fintype.card_fin,oriented,prod_mul_distrib,prod_pow]
  ring

end

end NearTransversals
