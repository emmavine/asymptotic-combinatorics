module

/- Adapted from ProperPlex/Diagonal/Vertex.lean of the library ProperPlex. -/

public import Splitting.Port.Diagonal.Test

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Z : ℝ} {e f : E} {i j : Fin m} {v : V}

def siteAngle (x : Angles b V) (v : V) (i : Fin m) :=
  2 * Real.pi * extend x i v

def part (p : E → Fin m → ℝ) (e : E) (i : Fin m) (x : Angles b V) (v : V) :=
  centered (p e) (siteAngle x v) i

theorem form_parts (A : E → Finset V) (p : E → Fin m → ℝ) (e : E) (i : Fin m)
    (x : Angles b V) :
    form A p e i x = ∑ v ∈ A e, part p e i x v := by
  simp only [form,part,centered,mean,radians,cell,cellSum,siteAngle,mul_sum,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset (Fin m)))]

theorem site_norm (x : Angles b V) (v : V) (i : Fin m) :
    |siteAngle x v i| ≤ 8 * |extend x i v| := by
  rw [siteAngle,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

theorem site_norm_sum (x : Angles b V) (v : V) :
    ∑ i, |siteAngle x v i| ≤ 8 * site x v := by
  apply (sum_le_sum fun i _ => site_norm x v i).trans
  rw [← mul_sum,Fintype.sum_eq_add_sum_subtype_ne (fun i => |extend x i v|) b]
  simp [site,Free]

theorem part_norm (hl : Law A n r ρ α k b D G p) (e : E) (i : Fin m) (x : Angles b V)
    (v : V) : |part p e i x v| ≤ 16 * site x v := by
  have he (j) := (site_norm x v j).trans (mul_le_mul_of_nonneg_left (site_extend x j v)
    (by norm_num : (0 : ℝ) ≤ 8))
  apply (abs_sub _ _).trans
  exact (add_le_add (he i) (mean_bound (hl.nonneg e) (hl.total e) he)).trans_eq (by ring)

theorem part_diff (p : E → Fin m → ℝ) {e f : E} (i : Fin m) (x : Angles b V)
    (v : V) {z : ℝ} (hz : 0 ≤ z) (hp : ∀ j, |p e j - p f j| ≤ z) :
    |part p f i x v - part p e i x v| ≤ z * (8 * site x v) := by
  rw [part,part,centered,centered,sub_sub_sub_cancel_left,mean,mean,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (site_norm_sum x v) hz)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)

theorem form_except (hl : Law A n r ρ α k b D G p) (i : Fin m) (x : Angles b V)
    {v : V} {f : E} (hv : v ∈ A f) :
    |form A p f i x - part p f i x v| ≤ 16 * ∑ u ∈ (A f).erase v, site x u := by
  rw [form_parts,← sum_erase_eq_sub hv,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => part_norm hl _ _ _ _)

end

end ProperPlex.Covariance
