module

public import ProperPlex.Targets.Regular

@[expose] public section

namespace ProperPlex
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n : ℕ}

def codegree (A : E → Finset V) (v u : V) : ℕ :=
  ((star A v).filter fun e => u ∈ A e).card

theorem codegree_diag (hr : regular A ρ) (v : V) : codegree A v v = ρ := by
  unfold codegree
  have he : (star A v).filter (fun e => v ∈ A e) = star A v := by ext; simp
  rw [he,hr v]

theorem codegree_symm (A : E → Finset V) (v u : V) :
    codegree A v u = codegree A u v := by
  simp [codegree,star,filter_filter,and_comm]

theorem sum_on_star {R : Type} [AddCommMonoid R] (A : E → Finset V) (v : V) (f : V → R) :
    starSum A (cellSum A f) v = ∑ u, codegree A v u • f u := by
  unfold starSum cellSum
  rw [swap_incidence A (star A v) (fun _ u => f u)]
  exact sum_congr rfl fun u _ => sum_const _

def WeightLaw (A : E → Finset V) (q w : ℕ) : Prop :=
  ∀ v f, (∑ u ∈ A f, codegree A v u) = (if v ∈ A f then q else 0) + w

def LinearTriples (A : E → Finset V) : Prop :=
  ∀ v u, v ≠ u → codegree A v u ≤ 1

section Steiner

variable {B : System n}

theorem IsSteiner.codegrees (h : IsSteiner B) (v u : Fin n) :
    codegree (steiner B) v u = if v = u then (n-1)/2 else 1 := by
  split
  · subst u
    exact codegree_diag h.regular v
  · exact h.pair v u (by assumption)

theorem IsSteiner.linear (h : IsSteiner B) : LinearTriples (steiner B) := by
  intro v u hne
  rw [h.codegrees, if_neg hne]

theorem IsSteiner.weightLaw (h : IsSteiner B) (hn : 3 ≤ n) :
    WeightLaw (steiner B) ((n-1)/2-1) 3 := by
  intro v f
  have he (u) : codegree (steiner B) v u = (if v = u then (n-1)/2-1 else 0) + 1 := by
    rw [h.codegrees]
    split <;> omega
  simp_rw [he, sum_add_distrib, sum_ite_eq, sum_const, triples.steiner_card h f]
  simp

end Steiner

section Latin

variable {L : Square n}

theorem IsLatin.codegrees (h : IsLatin L) (i j : Fin 3) (x y : Fin n) :
    codegree (latin L) (i,x) (j,y) =
      if i = j then (if x = y then n else 0) else 1 := by
  by_cases hi : i = j
  · subst j
    rw [if_pos rfl]
    by_cases hx : x = y
    · subst y
      exact (codegree_diag h.regular (i,x)).trans (if_pos rfl).symm
    rw [if_neg hx,codegree,star,filter_filter]
    simp [mem_latin,show ∀ z, z = x ∧ z = y ↔ False from fun z => by grind]
  rw [if_neg hi,codegree,card_filter]
  simp_rw [mem_latin]
  have he := h.star_sum hi x (fun u => if u = y then (1 : ℕ) else 0)
  simpa using he

theorem IsLatin.linear (h : IsLatin L) : LinearTriples (latin L) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hne
  rw [h.codegrees]
  split_ifs <;> simp_all

theorem IsLatin.weightLaw (h : IsLatin L) :
    WeightLaw (latin L) n 2 := by
  rintro ⟨i,x⟩ e
  change cellSum (latin L) (codegree (latin L) (i,x)) e = _
  simp only [latin_sum,mem_latin]
  fin_cases i <;> simp [h.codegrees] <;> grind

end Latin

end ProperPlex
