module

public import ProperPlex.Stein.Moments

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

namespace Box

variable (B : Box Ω J)

def correction (a b : J) : ℝ := 3 * B.σ a a * B.σ b b + 2 * B.σ a b ^ 2

def drift (a : J) : ℝ := ∑ b, (3 * B.A b * B.σ a b) * B.correction a b

def rate : ℝ := ∑ a, B.A a * B.drift a

theorem T_poly (t : ℝ) (c : J → ℝ) (g : J → Ω → ℝ) :
    B.T t (fun ω => ∑ i, c i * g i ω) = ∑ i, (c i : ℂ) * B.T t (g i) := by
  rw [show (fun ω => ∑ i, c i * g i ω) = (∑ i, c i • g i) by
    ext; simp [Finset.sum_apply]]
  rw [B.T_sum]
  simp_rw [B.T_scale]

theorem T_F (t : ℝ) :
    B.T t B.F = ∑ i, (B.A i : ℂ) * B.T t (B.X i ^ 3) :=
  by
    rw [← B.T_poly t B.A (fun i => B.X i ^ 3)]
    congr 1

theorem T_D (t : ℝ) (a : J) :
    B.T t (B.D a) = ∑ b, ((3 * B.A b * B.σ a b : ℝ) : ℂ) * B.T t (B.X b ^ 2) :=
  by
    rw [← B.T_poly t (fun b => 3 * B.A b * B.σ a b) (fun b => B.X b ^ 2)]
    congr 1

theorem T_D_sq (t : ℝ) (a : J) :
    B.T t (B.X a ^ 2 * B.D a) =
      ∑ b, ((3 * B.A b * B.σ a b : ℝ) : ℂ) * B.T t (B.X a ^ 2 * B.X b ^ 2) := by
  rw [← B.T_poly t (fun b => 3 * B.A b * B.σ a b) (fun b => B.X a ^ 2 * B.X b ^ 2)]
  congr 1
  funext ω
  simp only [Pi.mul_apply,Pi.pow_apply,D,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Box

theorem err_weighted {ι : Type} (s : Finset ι) (c : ι → ℝ)
    {f g : ι → ℂ} {e : ℝ} (h : ∀ i ∈ s, ‖f i - g i‖ ≤ e) :
    ‖(∑ i ∈ s, (c i : ℂ) * f i) - ∑ i ∈ s, (c i : ℂ) * g i‖ ≤
      (∑ i ∈ s, |c i|) * e := by
  rw [← sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i hi => err_scale _ le_rfl (h i hi)

namespace Bounds

variable (h : Bounds B L u v)
include h

theorem coeff_sum : ∑ a, |B.A a| ≤ Fintype.card J := by
  simpa using sum_le_sum (s := univ) (fun a _ => h.coeff a)

theorem weighted_row (a : J) : ∑ b, |3 * B.A b * B.σ a b| ≤ 3 * L := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.row a) (by norm_num : (0 : ℝ) ≤ 3))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.coeff b]) (abs_nonneg _)

theorem correction_bound (a b : J) : |B.correction a b| ≤ 5*v^2 := by
  have hv := h.low
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show 5*v^2 = 3*v*v+2*v^2 by ring]
  gcongr <;> exact h.entry _ _

theorem drift_bound (a : J) : |B.drift a| ≤ 15*L*v^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show 15*L*v^2 = 3*L*(5*v^2) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.weighted_row a) (by positivity : 0 ≤ 5*v^2))
  rw [Finset.sum_mul]
  exact sum_le_sum fun b _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.correction_bound a b) (abs_nonneg _)

theorem rate_bound : |B.rate| ≤ Fintype.card J * (15*L*v^2) := by
  have hL := h.nonneg
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h.coeff_sum (by positivity : 0 ≤ 15*L*v^2))
  rw [Finset.sum_mul]
  exact sum_le_sum fun a _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.drift_bound a) (abs_nonneg _)

end Bounds

end

end ProperPlex.Stein
