module

public import ProperPlex.Arithmetic.Adjusted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ProperPlex
open Finset

noncomputable section

variable {n : ℕ} {L : Square n} {δ : Fin n × Fin n → ℝ}
  {θ φ : Fin 3 × Fin n → ℝ} {j : Fin n × Fin n → ℤ}

def otherTypes (θ : Fin 3 × Fin n → ℝ) (i : Fin 3) : ℝ :=
  ∑ t : Fin 3, if i = t then 0 else ∑ y, θ (t,y)

theorem IsLatin.star_cell (h : IsLatin L) (θ : Fin 3 × Fin n → ℝ) (i : Fin 3) (x : Fin n) :
    starSum (latin L) (cellSum (latin L) θ) (i,x) =
      (n : ℝ) * θ (i,x) + otherTypes θ i := by
  rw [sum_on_star,Fintype.sum_prod_type,otherTypes]
  have he (t : Fin 3) : (∑ y, codegree (latin L) (i,x) (t,y) • θ (t,y)) =
      (if i = t then (n : ℝ) * θ (i,x) else 0) +
      (if i = t then 0 else ∑ y, θ (t,y)) := by
    by_cases ht : i = t
    · subst t
      simp [h.codegrees,ite_smul,nsmul_eq_mul,ite_mul]
    · simp [h.codegrees,ht]
  simp_rw [he,sum_add_distrib]
  simp

theorem IsLatin.phase_const (h : IsLatin L) (hl : Lifts (latin L) θ δ)
    (P : ℝ) (hn : 0 < n) (i : Fin 3) (x : Fin n) :
    Turns ((n : ℝ) * (θ - offset (latin L) n δ P) (i,x)) (P / 3 - otherTypes θ i) := by
  have hh := hl.star_turns (i,x)
  rw [h.star_cell θ i x] at hh
  obtain ⟨z,hz⟩ := hh
  refine ⟨-z, ?_⟩
  rw [Pi.sub_apply, offset, hz, Int.cast_neg]
  have hc : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem latin_sum_labels (L : Square n) (f : Fin 3 × Fin n → ℝ) (e : Fin n × Fin n) :
    cellSum (latin L) f e = ∑ i, f (i,label L i e) := by
  rw [latin_sum, Fin.sum_univ_three]
  rfl

theorem latin_labels (hn : 0 < n) (β : Fin 3 → ℝ)
    (hc : ∀ i x, Turns ((n : ℝ) * φ (i,x)) (β i))
    (hφ : ∀ e, Turns (cellSum (latin L) φ e) ((j e : ℝ) / n)) :
    ∃ ψ : Fin 3 → Fin n → ZMod n, ∀ e,
      ∑ i, ψ i (label L i e) = (j e : ZMod n) := by
  choose t ht using hc
  have hd : (n : ℝ) ≠ 0 := by positivity
  have he (e) : ∃ z : ℤ,
      (∑ i, β i) + ((∑ i, t i (label L i e) : ℤ) : ℝ) =
        (j e : ℝ) + n * (z : ℝ) := by
    obtain ⟨z,hz⟩ := hφ e
    have hh := congrArg (fun y : ℝ => n * y) hz
    rw [latin_sum_labels, mul_add, mul_div_cancel₀ _ hd, mul_sum] at hh
    simp_rw [ht, sum_add_distrib, ← Int.cast_sum] at hh
    exact ⟨z,hh⟩
  let e₀ : Fin n × Fin n := (⟨0,hn⟩,⟨0,hn⟩)
  obtain ⟨z₀,h₀⟩ := he e₀
  let a := j e₀ - ∑ i, t i (label L i e₀)
  refine ⟨fun i x => (t i x : ZMod n) + if i = 0 then (a : ZMod n) else 0, fun e => ?_⟩
  obtain ⟨z,hz⟩ := he e
  have hu : (∑ i, t i (label L i e)) + a = j e + n * (z - z₀) := by
    apply Int.cast_injective (α := ℝ)
    unfold a
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linarith
  have hs := congrArg (fun b : ℤ => (b : ZMod n)) hu
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero,
    Int.cast_sum] using hs

end

end ProperPlex
