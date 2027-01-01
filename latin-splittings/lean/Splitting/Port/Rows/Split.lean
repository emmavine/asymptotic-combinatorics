module

/- Adapted from ProperPlex/Rows/Split.lean of the library ProperPlex. -/

public import Splitting.Port.Rows.Cross
public import Splitting.Port.Rows.Point

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {U : Directions b A q w D p}

def crossC (m : ℕ) : ℝ := 256 + 2 * m

theorem crossC_pos (m : ℕ) : 0 < crossC m := by unfold crossC; positivity

theorem full_cross (hg : Geometry A n ρ q w)
    (hl : Law A n r ρ α k b D G p) (hx : Apart x y) :
    |full A q w D p x y| ≤ crossC m * (sizeOne x * sizeOne y) := by
  apply (abs_add_le _ _).trans
  rw [crossC,add_mul]
  apply add_le_add (gram_cross hg.linear hl hx)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i (_ : i ∈ univ) => penalty_cross hg.linear hg.weight_hi q hx i).trans
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc,mul_comm (2:ℝ) (m:ℝ)]
  have he := size_pos x
  have hf := size_pos y
  have ht : (Fintype.card (Free b) : ℝ) ≤ m := by exact_mod_cast free_card b
  gcongr

def inside (T : Finset V) (x : Angles b V) : Angles b V :=
  fun i v => if v ∈ T then x i v else 0

def outside (T : Finset V) (x : Angles b V) : Angles b V :=
  fun i v => if v ∈ T then 0 else x i v

theorem split (T : Finset V) (x : Angles b V) : inside T x + outside T x = x := by
  funext i v
  by_cases hv : v ∈ T <;> simp [inside,outside,hv]

theorem split_apart (T : Finset V) (x : Angles b V) : Apart (inside T x) (outside T x) := by
  intro v
  by_cases hv : v ∈ T
  · right; simp [site,outside,hv]
  left; simp [site,inside,hv]

theorem outside_form (A : E → Finset V) (p : E → Fin m → ℝ)
    (e : E) (i : Fin m) (x : Angles b V) : form A p e i (outside (A e) x) = 0 := by
  have he (j) : radians A (outside (A e) x) e j = 0 := by
    by_cases hj : j = b
    · subst j; simp
    rw [radians,cell,extend_ne _ hj,cellSum,sum_eq_zero,mul_zero]
    intro v hv
    simp [outside,hv]
  simp [form,centered,mean,he]

theorem split_size (T : Finset V) (x : Angles b V) :
    sizeOne x = sizeOne (inside T x) + sizeOne (outside T x) := by
  rw [sizeOne,sizeOne,sizeOne,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ T <;> simp [inside,outside,hv]

theorem inside_size (ht : triples A) {z : ℝ} (hz : 0 ≤ z)
    (hx : ∀ i v, |x i v| ≤ z) (e : E) :
    sizeOne (inside (A e) x) ≤ 3*m*z := by
  have he (i) : ∑ v, |inside (A e) x i v| ≤ 3*z := by
    rw [← sum_subset (subset_univ (A e)) (by
      intro v _ hv
      simp only [inside,if_neg hv,abs_zero])]
    apply (sum_le_sum (g := fun _ => z) fun v hv => ?_).trans
    · simp [ht e]
    · simpa only [inside,if_pos hv] using hx i v
  apply (sum_le_sum fun i (_ : i ∈ univ) => he i).trans
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc,mul_comm (3:ℝ) (m:ℝ)]
  have hc : (Fintype.card (Free b) : ℝ) ≤ m := by exact_mod_cast free_card b
  gcongr

end

end ProperPlex.Covariance
