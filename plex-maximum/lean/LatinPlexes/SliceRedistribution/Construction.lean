module

public import LatinPlexes.Holes
public import NearTransversals.Flattening

@[expose] public section

/-! Redistributing two prescribed slices and adding uniform mass. -/

namespace LatinPlexes.SliceRedistribution

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {N : ℕ} {a b : Fin N} {i : Fin 3} {T : Array3 N}

def retention (N : ℕ) : ℝ := (1 - 1/(N:ℝ)) * (1 - 2/(N:ℝ))

def share (N : ℕ) : ℝ := (1 - 1/(N:ℝ)) / N

def noise (N : ℕ) : ℝ := 1/(N:ℝ)^2

def mixture (a b : Fin N) (f : Fin N → ℝ) (x : Fin N) : ℝ :=
  if x = a then 1/(N:ℝ) else if x = b then 1/(N:ℝ) else
    retention N * f x + share N * (f a + f b) + noise N

def slices (i : Fin 3) (a b : Fin N) (T : Array3 N) : Array3 N :=
  ![fun x y z => mixture a b (fun t => T t y z) x,
    fun x y z => mixture a b (fun t => T x t z) y,
    fun x y z => mixture a b (fun t => T x y t) z] i

theorem retention_nonneg (hn : 4 ≤ N) : 0 ≤ retention N := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  apply mul_nonneg <;> rw [sub_nonneg,div_le_iff₀ hp] <;> linarith

theorem share_nonneg (hn : 4 ≤ N) : 0 ≤ share N := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))) hp.le

theorem noise_nonneg (N : ℕ) : 0 ≤ noise N := by
  unfold noise
  positivity

theorem mixture_nonneg (hn : 4 ≤ N) {f : Fin N → ℝ} (hf : ∀ t, 0 ≤ f t)
    (a b x : Fin N) : 0 ≤ mixture a b f x := by
  unfold mixture
  split
  · positivity
  split
  · positivity
  exact add_nonneg (add_nonneg (mul_nonneg (retention_nonneg hn) (hf x))
    (mul_nonneg (share_nonneg hn) (add_nonneg (hf a) (hf b)))) (noise_nonneg N)

theorem replace_two (hab : a ≠ b) (f : Fin N → ℝ) (c : ℝ) :
    (∑ x, if x = a then c else if x = b then c else f x) =
      (∑ x, f x) + (c - f a) + (c - f b) := by
  have h (x : Fin N) : (if x = a then c else if x = b then c else f x) =
      f x + (if x = a then c - f a else 0) + (if x = b then c - f b else 0) := by
    by_cases ha : x = a
    · simp [ha,hab]
    by_cases hb : x = b
    · simp [hb,hab.symm]
    simp [ha,hb]
  simp only [h,sum_add_distrib]
  simp

theorem mixture_sum (hn : 4 ≤ N) (hab : a ≠ b) {f : Fin N → ℝ}
    (hf : ∑ x, f x = 1) : ∑ x, mixture a b f x = 1 := by
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold mixture
  rw [replace_two hab]
  simp only [sum_add_distrib,← mul_sum,hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold retention share noise
  field_simp
  ring

theorem transverse_sum (hn : 4 ≤ N) (f : Fin N → Fin N → ℝ)
    (hf : ∀ j, ∑ y, f y j = 1) (a b x : Fin N) :
    ∑ y, mixture a b (f y) x = 1 := by
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  by_cases ha : x = a
  · simp [mixture,ha,hp]
  by_cases hb : x = b
  · simp only [mixture,if_neg ha,if_pos hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp only [mixture,if_neg ha,if_neg hb,sum_add_distrib,← mul_sum,hf,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold retention share noise
  field_simp
  ring

theorem first_poly (hn : 4 ≤ N) (hab : a ≠ b) (ht : Polystochastic T) :
    Polystochastic (slices 0 a b T) where
  nonneg x y z := mixture_nonneg hn (fun t => ht.nonneg t y z) a b x
  symbol x y := transverse_sum hn (fun z t => T t y z) (fun t => ht.symbol t y) a b x
  column x z := transverse_sum hn (fun y t => T t y z) (fun t => ht.column t z) a b x
  row y z := mixture_sum hn hab (ht.row y z)

theorem poly (hn : 4 ≤ N) (hab : a ≠ b) (ht : Polystochastic T) (i : Fin 3) :
    Polystochastic (slices i a b T) := by
  fin_cases i
  · exact first_poly hn hab ht
  · exact (first_poly hn hab ht.rotate).rotate.rotate
  · exact (first_poly hn hab ht.rotate.rotate).rotate

theorem uniform (i : Fin 3) (a b : Fin N) (T : Array3 N) : FlatSlice (slices i a b T) := by
  fin_cases i
  · exact .inl ⟨a,fun y z => if_pos rfl⟩
  · exact .inr (.inl ⟨a,fun x z => if_pos rfl⟩)
  · exact .inr (.inr ⟨a,fun x y => if_pos rfl⟩)

end

end LatinPlexes.SliceRedistribution
