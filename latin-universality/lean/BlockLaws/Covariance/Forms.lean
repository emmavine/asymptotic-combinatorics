module

public import BlockLaws.Covariance.Skeleton

/-!
# Finite forms, moments and coercivity

These reductions work directly with the supplied coordinates, including
an empty set of coordinates.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset Matrix
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

theorem energy_nonneg (x : α → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq_le_energy (x : α → ℝ) (a : α) : x a ^ 2 ≤ energy x :=
  single_le_sum (f := fun b => x b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

theorem energy_pos {x : α → ℝ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := Function.ne_iff.mp hx
  exact (sq_pos_of_ne_zero ha).trans_le (coord_sq_le_energy x a)

theorem Coercive.nonneg {B : α → α → ℝ} {J : ℝ} (hb : Coercive B J)
    (hj : 0 < J) (x : α → ℝ) : 0 ≤ form B x :=
  nonneg_of_mul_nonneg_right ((energy_nonneg _).trans (hb x)) hj

theorem Coercive.pos {B : α → α → ℝ} {J : ℝ} (hb : Coercive B J)
    (hj : 0 < J) {x : α → ℝ} (hx : x ≠ 0) : 0 < form B x :=
  pos_of_mul_pos_right ((energy_pos hx).trans_le (hb x)) hj.le

theorem q_eq_form (B : Matrix α α ℝ) (x : α → ℝ) :
    Gaussian.q B x = form B x := by
  simp only [Gaussian.q, Matrix.mulVec, dotProduct, form, Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem Coercive.posDef {B : Matrix α α ℝ} {J : ℝ} (hb : Coercive B J)
    (hj : 0 < J) (hs : ∀ a b, B b a = B a b) : B.PosDef := by
  have hh : B.IsHermitian := by
    ext a b
    simpa [conjTranspose_apply] using hs a b
  refine PosDef.of_dotProduct_mulVec_pos hh fun x hx => ?_
  simpa only [← q_eq_form, Gaussian.q, star_trivial] using hb.pos hj hx

theorem form_smul (t : ℝ) (B : α → α → ℝ) (x : α → ℝ) :
    form (fun a b => t * B a b) x = t * form B x := by
  simp only [form, Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem form_sum (F : β → α → α → ℝ) (x : α → ℝ) :
    form (fun a b => ∑ c, F c a b) x = ∑ c, form (F c) x := by
  simp only [form, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem form_avg (p : β → ℝ) (F : β → α → α → ℝ) (x : α → ℝ) :
    form (fun a b => avg p (fun c => F c a b)) x = avg p (fun c => form (F c) x) := by
  unfold avg
  rw [form_sum (fun c a b => p c * F c a b)]
  exact sum_congr rfl fun c _ => form_smul (p c) (F c) x

theorem form_rank_one (u x : α → ℝ) :
    form (fun a b => u a * u b) x = (∑ a, x a * u a) ^ 2 := by
  rw [form, sq, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

/-- Weighted Cauchy-Schwarz, with signed coefficients. -/
theorem signed_sum_sq (u x : α → ℝ) :
    (∑ a, u a * x a) ^ 2 ≤ (∑ a, |u a|) * ∑ a, |u a| * x a ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
  intro a _
  rw [mul_pow, ← mul_assoc, ← sq, sq_abs]

theorem avg_mono {p f g : α → ℝ} (hp : IsLaw p) (h : ∀ a, f a ≤ g a) :
    avg p f ≤ avg p g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp.1 a)

theorem avg_smul (p f : α → ℝ) (t : ℝ) :
    avg p (fun a => t * f a) = t * avg p f := by
  rw [avg, avg, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum (p : α → ℝ) (f : β → α → ℝ) :
    avg p (fun a => ∑ b, f b a) = ∑ b, avg p (f b) := by
  simp only [avg, Finset.mul_sum]
  exact sum_comm

end
end BlockLaws.Covariance
