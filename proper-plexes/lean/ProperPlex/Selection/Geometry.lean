module

public import ProperPlex.Selection.Scale

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}
  {r : ℕ}

/-- The incidence and arithmetic data common to the two settings. -/
structure Geometry (A : E → Finset V) (n ρ q w : ℕ) : Prop where
  three : triples A
  linear : LinearTriples A
  reg : regular A ρ
  law : WeightLaw A q w
  degree_hi : ρ ≤ n
  degree_lo : n ≤ 3 * ρ
  q_hi : q ≤ ρ
  q_lo : ρ ≤ q + 1
  weight_pos : 0 < w
  weight_hi : w ≤ 3
  size_lo : n^2 ≤ 9 * Fintype.card E
  size_hi : Fintype.card E ≤ n^2
  balance : w * Fintype.card E + q * ρ = 3 * ρ^2

theorem latin_geometry {L : Square n} (h : IsLatin L) :
    Geometry (latin L) n n n 2 := by
  refine ⟨latin_triples L,h.linear,h.regular,h.weightLaw,le_rfl,by omega,le_rfl,by omega,
    by decide,by decide,?_,?_,?_⟩ <;> simp only [Fintype.card_prod,Fintype.card_fin] <;> nlinarith

theorem steiner_degree {B : System n} (hB : IsSteiner B) (hn : 3 ≤ n) :
    2 * ((n-1)/2) + 1 = n := by
  let a : Fin n := ⟨0,by omega⟩
  have hw := sum_on_star (steiner B) a (fun _ => (1 : ℕ))
  have hc (u) : codegree (steiner B) a u = (if a = u then (n-1)/2-1 else 0)+1 := by
    rw [hB.codegrees]
    split <;> omega
  simp only [starSum,cellSum,sum_const,triples.steiner_card hB _,smul_eq_mul,mul_one,
    hB.regular a,hc,sum_add_distrib,sum_ite_eq, mem_univ, ↓reduceIte, card_univ,
    Fintype.card_fin] at hw
  omega

theorem steiner_geometry {B : System n} (hB : IsSteiner B) (hn : 9 ≤ n) :
    Geometry (steiner B) n ((n-1)/2) ((n-1)/2-1) 3 := by
  have he := steiner_degree hB (by omega)
  have hc := hB.regular.size (triples.steiner_card hB)
  rw [Fintype.card_fin] at hc
  refine ⟨triples.steiner_card hB,hB.linear,hB.regular,hB.weightLaw (by omega),
    by omega,by omega,by omega,by omega,by decide,by decide,?_,?_,?_⟩
  · have hh : n ≤ 3 * ((n-1)/2) := by omega
    nlinarith [Nat.mul_le_mul_right n hh]
  · nlinarith [Nat.mul_le_mul_right n (show (n-1)/2 ≤ n by omega)]
  · have hh : n + ((n-1)/2-1) = 3 * ((n-1)/2) := by omega
    nlinarith [congrArg (fun x : ℕ => x * ((n-1)/2)) hh]

theorem Geometry.q_le (h : Geometry A n ρ q w) : q ≤ n := h.q_hi.trans h.degree_hi

theorem Geometry.degree_pos (h : Geometry A n ρ q w) (hn : 0 < n) : 0 < ρ := by
  have := h.degree_lo
  omega

theorem Geometry.retained_loss (h : Geometry A n ρ q w) (hs : Scale n r)
    {X : Finset V} {B : Finset E} (hx : X.card ≤ r^24) (hb : B.card ≤ r^3*(16*n*r^10)) :
    (univ \ retained A X B).card ≤ n*r^25 := by
  apply (retained_card h.reg X B).trans
  calc
    _ ≤ r^24*n + r^3*(16*n*r^10) := Nat.add_le_add (Nat.mul_le_mul hx h.degree_hi) hb
    _ = n * (r^24 + 16 * r^13) := by ring
    _ ≤ n * (r^24 + r^24) := Nat.mul_le_mul_left n (Nat.add_le_add_left
      (hs.pow_step (by have := hs.large; omega) (by decide)) _)
    _ ≤ _ := by
      rw [← two_mul]
      exact Nat.mul_le_mul_left n (hs.pow_step (by have := hs.large; omega) (by decide))

theorem Geometry.many_retained (h : Geometry A n ρ q w) (hs : Scale n r)
    (hg : (univ \ G).card ≤ n*r^25) : 16*n*r^50 < G.card := by
  have hcard := card_sdiff_add_card_eq_card (subset_univ G)
  rw [card_univ] at hcard
  have hx : 200 * n * r^50 ≤ n^2 := by
    rw [mul_right_comm, pow_two]
    exact Nat.mul_le_mul_right n (hs.pow_budget (by have := hs.large; omega) (by decide))
  have hy : n*r^25 ≤ n*r^50 := Nat.mul_le_mul_left _ (hs.le_pow (by decide))
  have hz : 0 < n^2 := Nat.pow_pos hs.n_pos
  have hw : 16*n*r^50 = 16*(n*r^50) := by ring
  rw [mul_assoc] at hx
  rw [hw]
  have := h.size_lo
  omega

end

end ProperPlex.Selection
