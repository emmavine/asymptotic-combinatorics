module

public import ArrayPermanents.Extrema.Edits

@[expose] public section

/-! A mark imposes a single sum constraint on all other letters. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d}

def marked (a : Labels d n G) (i : Fin d) (y : G) : Finset (Cell d n) :=
  univ.filter (fun x => defect a x = a i (x i) - y)

theorem mem_marked (a : Labels d n G) (i : Fin d) (y : G) (x : Cell d n) :
    x ∈ marked a i y ↔ defect a x = a i (x i) - y := by simp [marked]

theorem mark_erase (a : Labels d n G) (i : Fin d) (y : G) (x : Cell d n) :
    x ∈ marked a i y ↔ (∑ j ∈ univ.erase i, a j (x j)) = -y := by
  rw [mem_marked,defect,← add_sum_erase _ (fun j => a j (x j)) (mem_univ i),sub_eq_add_neg,
    add_right_inj]

theorem mark_ignore (a : Labels d n G) (i : Fin d) (y : G) (x : Cell d n) (t : Fin n) :
    Function.update x i t ∈ marked a i y ↔ x ∈ marked a i y := by
  rw [mark_erase,mark_erase]
  have he : ∑ j ∈ univ.erase i, a j (Function.update x i t j) = ∑ j ∈ univ.erase i, a j (x j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]

theorem update_total (f : Cell d n → ℝ) (i : Fin d) :
    ∑ x, ∑ t, f (Function.update x i t) = n * (∑ x, f x) := by
  let e := fun p : Cell d n × Fin n => (Function.update p.1 i p.2,p.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x,t⟩
    simp [e]
  have h := Equiv.sum_comp he.toPerm (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h.trans (by simp [← mul_sum])

def needed (a : Labels d n G) (i j : Fin d) (y : G) (x : Cell d n) : G :=
  -y - ∑ k ∈ (univ.erase i).erase j, a k (x k)

theorem mark_line (a : Labels d n G) (hij : i ≠ j) (y : G) (x : Cell d n) :
    ∑ t, (if Function.update x j t ∈ marked a i y then (1:ℝ) else 0) =
      (fibre a j (needed a i j y x):ℝ) := by
  have he (t : Fin n) : Function.update x j t ∈ marked a i y ↔
      a j t = needed a i j y x := by
    rw [mark_erase,← add_sum_erase _ (fun k => a k (Function.update x j t k))
      (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),Function.update_self,needed,eq_sub_iff_add_eq]
    have hh : ∑ k ∈ (univ.erase i).erase j, a k (Function.update x j t k) =
        ∑ k ∈ (univ.erase i).erase j, a k (x k) :=
      sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [hh]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,fibre]

theorem mark_mass (hn : 0 < n) (hw : Polystochastic w) (a : Labels d n G)
    (hij : i ≠ j) (y : G) :
    ∑ x ∈ marked a i y, toss w x =
      (∑ x, (fibre a j (needed a i j y x):ℝ))/(n:ℝ)^d := by
  let f := fun x => if x ∈ marked a i y then (1:ℝ) else 0
  have he : ∑ x ∈ marked a i y, toss w x = n*(∑ x, prob w x * f x) := by
    simp [f,toss,← mul_sum,← sum_filter]
  rw [he,hw.ignore hn i f (fun x t => if_congr (mark_ignore a i y x t) rfl rfl),← mul_div_assoc,
    ← update_total f j]
  exact congrArg (· / (n:ℝ)^d) (sum_congr rfl fun x _ => mark_line a hij y x)

end

end ArrayPermanents.Extrema
