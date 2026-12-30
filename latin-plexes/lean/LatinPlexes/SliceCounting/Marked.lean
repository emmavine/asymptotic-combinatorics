module

public import LatinPlexes.SliceCounting.Extension

@[expose] public section

/-! A positive expansion over marked diagonals, without choosing a unique completion. -/

namespace LatinPlexes.SliceCounting

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {N : ℕ} {a b : Fin N} {i : Fin 3} {T : Array3 N}

open LatinPlexes.SliceRedistribution

variable {k h : ℕ} {D E : Finset (Entry N)}

def term (i : Fin 3) (a b : Fin N) (T : Array3 N) (E D : Finset (Entry N)) : ℝ :=
  (∏ e ∈ D, active i a b T e) * ∏ _e ∈ E \ D, noise N

def marked (i : Fin 3) (a b : Fin N) (T : Array3 N) (E D : Finset (Entry N)) : ℝ :=
  if D ⊆ E then term i a b T E D else 0

def mass (k : ℕ) (i : Fin 3) (a b : Fin N) (T : Array3 N) : ℝ :=
  ∑ D ∈ avoiding N k i a b, ∏ e ∈ D, weight T e

theorem mass_nonneg (ht : Polystochastic T) (k : ℕ) (i : Fin 3) (a b : Fin N) :
    0 ≤ mass k i a b T :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => ht.nonneg _ _ _

theorem term_nonneg (hn : 4 ≤ N) (ht : Polystochastic T)
    (i : Fin 3) (a b : Fin N) (E D : Finset (Entry N)) : 0 ≤ term i a b T E D :=
  mul_nonneg (prod_nonneg fun e _ => active_nonneg hn ht i a b e)
    (prod_nonneg fun _ _ => noise_nonneg N)

theorem marked_nonneg (hn : 4 ≤ N) (ht : Polystochastic T)
    (i : Fin 3) (a b : Fin N) (E D : Finset (Entry N)) : 0 ≤ marked i a b T E D := by
  unfold marked
  split
  · exact term_nonneg hn ht i a b E D
  · exact le_rfl

theorem marked_eq (he : E ∈ diagonals N N) (hd : D ∈ avoiding N k i a b)
    (hde : D ⊆ E) (T : Array3 N) :
    marked i a b T E D =
      retention N ^ k * noise N ^ (N-k) * ∏ e ∈ D, weight T e := by
  obtain ⟨hd,hx⟩ := mem_filter.mp hd
  have hc := (diagonal_mem.mp hd).1
  have hp : (∏ e ∈ D, active i a b T e) = ∏ e ∈ D, retention N * weight T e :=
    prod_congr rfl fun e he => active_eq (hx e he) T
  rw [marked,if_pos hde,term,hp,prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset hde,
    (diagonal_mem.mp he).1,hc]
  ring

theorem sum_completions (hn : 4 ≤ N) (ht : Polystochastic T)
    (hd : D ∈ avoiding N k i a b) :
    retention N ^ k * noise N ^ (N-k) * (∏ e ∈ D, weight T e) ≤
      ∑ E ∈ diagonals N N, marked i a b T E D := by
  obtain ⟨E,he,hde⟩ := completion (diagonal_mem.mp (mem_filter.mp hd).1).2
  rw [← marked_eq he hd hde]
  exact single_le_sum (f := fun E => marked i a b T E D)
    (fun E _ => marked_nonneg hn ht i a b E D) he

theorem sum_marks (hn : 4 ≤ N) (ht : Polystochastic T)
    (i : Fin 3) (a b : Fin N) (E : Finset (Entry N)) (k : ℕ) :
    (∑ D ∈ avoiding N k i a b, marked i a b T E D) ≤
      ∏ e ∈ E, (active i a b T e + noise N) := by
  unfold marked
  rw [← sum_filter,Finset.prod_add (active i a b T) (fun _ => noise N)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => term_nonneg hn ht i a b E D)
  exact fun D hd => mem_powerset.mpr (mem_filter.mp hd).2

theorem full_product (hn : 4 ≤ N) (ht : Polystochastic T) (hab : a ≠ b)
    (he : E ∈ diagonals N N) (i : Fin 3) :
    (N:ℝ)^2 * (∏ e ∈ E, (active i a b T e + noise N)) ≤
      ∏ e ∈ E, weight (slices i a b T) e := by
  rw [← full_gain he i a b,← prod_mul_distrib]
  exact prod_le_prod₀ (fun e _ => mul_nonneg (gain_nonneg a b _)
    (add_nonneg (active_nonneg hn ht i a b e) (noise_nonneg N))) (fun e _ => lower hn hab ht i e)

theorem weighted (hn : 4 ≤ N) (ht : Polystochastic T) (hab : a ≠ b)
    (i : Fin 3) (k : ℕ) :
    (N:ℝ)^2 * (retention N ^ k * noise N ^ (N-k) * mass k i a b T) ≤
      permanent (slices i a b T) N := by
  have h : retention N ^ k * noise N ^ (N-k) * mass k i a b T ≤
      ∑ E ∈ diagonals N N, ∏ e ∈ E, (active i a b T e + noise N) := by
    unfold mass
    rw [mul_sum]
    refine (sum_le_sum (fun D hd => sum_completions hn ht hd)).trans ?_
    rw [sum_comm]
    exact sum_le_sum fun E _ => sum_marks hn ht i a b E k
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun E he => full_product hn ht hab he i

theorem comparison (hn : 4 ≤ N) (hh : h ≤ N) (ht : Polystochastic T)
    (hab : a ≠ b) (i : Fin 3) :
    (N:ℝ)^2 * retention N ^ (N-h) * mass (N-h) i a b T ≤
      ((N:ℝ)^2)^h * permanent (slices i a b T) N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he := weighted hn ht hab i (N-h)
  rw [Nat.sub_sub_self hh,noise,div_pow,one_pow] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((N:ℝ)^2)^h))
  field_simp

end

end LatinPlexes.SliceCounting
