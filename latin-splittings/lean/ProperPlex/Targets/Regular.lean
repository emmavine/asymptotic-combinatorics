module

public import ProperPlex.Targets.Incidence
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ProperPlex
open Finset

variable {n : ℕ}

theorem IsSteiner.pair {B : System n} (h : IsSteiner B) (a b : Fin n) (hab : a ≠ b) :
    ((star (steiner B) a).filter fun e => b ∈ steiner B e).card = 1 := by
  rw [star, filter_filter, card_filter]
  change ∑ e : B, (if a ∈ e.val ∧ b ∈ e.val then (1 : ℕ) else 0) = 1
  refine (sum_finset_coe (fun e : Finset (Fin n) => if a ∈ e ∧ b ∈ e then (1 : ℕ) else 0) B).trans ?_
  rw [← card_filter]
  exact h.2 a b hab

theorem IsSteiner.regular {B : System n} (h : IsSteiner B) :
    ProperPlex.regular (steiner B) ((n-1)/2) := by
  intro a
  let S := star (steiner B) a
  have he : S.card * 2 = n - 1 := by
    calc
      _ = ∑ e ∈ S, ∑ b ∈ (univ.erase a), if b ∈ steiner B e then 1 else 0 := by
        symm
        apply sum_const_nat
        intro e he
        rw [← card_filter]
        have heq : ((univ.erase a).filter fun b => b ∈ steiner B e) =
            (steiner B e).erase a := by ext b; simp [and_comm]
        rw [heq, card_erase_of_mem (mem_star.mp he), triples.steiner_card h e]
      _ = _ := by
        rw [sum_comm]
        have hb : ∀ b ∈ univ.erase a, (∑ e ∈ S, if b ∈ steiner B e then 1 else 0) = 1 := by
          intro b hb
          rw [← card_filter, h.pair a b (mem_erase.mp hb).1.symm]
        rw [sum_const_nat hb, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, mul_one]
  change S.card = _
  omega

def label (L : Square n) (i : Fin 3) (e : Fin n × Fin n) : Fin n :=
  if i = 0 then e.1 else if i = 1 then e.2 else L e.1 e.2

@[simp] theorem label_row (L : Square n) (e : Fin n × Fin n) : label L 0 e = e.1 := rfl
@[simp] theorem label_col (L : Square n) (e : Fin n × Fin n) : label L 1 e = e.2 := rfl
@[simp] theorem label_sym (L : Square n) (e : Fin n × Fin n) : label L 2 e = L e.1 e.2 := rfl

theorem mem_latin {L : Square n} {i : Fin 3} {v : Fin n} {e : Fin n × Fin n} :
    (i,v) ∈ latin L e ↔ label L i e = v := by
  fin_cases i <;> simp [latin, label, eq_comm]

theorem latin_triples (L : Square n) : triples (latin L) := by
  intro e
  simp [latin, card_insert_of_notMem]

theorem latin_sum {R : Type} [AddCommMonoid R] (L : Square n) (f : Fin 3 × Fin n → R)
    (e : Fin n × Fin n) : cellSum (latin L) f e =
    f (0, e.1) + f (1, e.2) + f (2, L e.1 e.2) := by
  simp [cellSum, latin, add_assoc]

theorem IsLatin.labels {L : Square n} (h : IsLatin L) :
    ∀ i j, i ≠ j → Function.Bijective (fun e => (label L i e, label L j e)) := by
  have hrs : Function.Bijective (fun e : Fin n × Fin n => (e.1, L e.1 e.2)) := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨rfl,he⟩ := he
      exact ⟨rfl,(h.1 x).1 he⟩
    · rintro ⟨x,z⟩
      obtain ⟨y,hy⟩ := (h.1 x).2 z
      exact ⟨(x,y), Prod.ext rfl hy⟩
  have hcs : Function.Bijective (fun e : Fin n × Fin n => (e.2, L e.1 e.2)) := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨rfl,he⟩ := he
      exact ⟨(h.2 y).1 he,rfl⟩
    · rintro ⟨y,z⟩
      obtain ⟨x,hx⟩ := (h.2 y).2 z
      exact ⟨(x,y), Prod.ext rfl hx⟩
  have sw := (Equiv.prodComm (Fin n) (Fin n)).bijective
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact Function.bijective_id
    | exact sw
    | exact hrs
    | exact hcs
    | exact sw.comp hrs
    | exact sw.comp hcs

theorem IsLatin.star_sum {L : Square n} (h : IsLatin L) {i j : Fin 3} (hij : i ≠ j)
    (x : Fin n) {R : Type} [AddCommMonoid R] (f : Fin n → R) :
    ∑ e ∈ star (latin L) (i,x), f (label L j e) = ∑ y, f y := by
  rw [star, sum_filter]
  simp_rw [mem_latin]
  have hu := (h.labels i j hij).sum_comp (fun e => if e.1 = x then f e.2 else 0)
  refine hu.trans ?_
  rw [Fintype.sum_prod_type, sum_comm]
  simp

theorem IsLatin.regular {L : Square n} (h : IsLatin L) :
    ProperPlex.regular (latin L) n := by
  rintro ⟨i,x⟩
  have he : ∃ j : Fin 3, i ≠ j := by
    fin_cases i <;> decide
  obtain ⟨j,hij⟩ := he
  simpa using h.star_sum hij x (fun _ => (1 : ℕ))

end ProperPlex
