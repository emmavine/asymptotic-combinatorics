module

public import BlockLaws.Damping.Tilt
public import BlockLaws.High.Separation
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Ordered pairs and centred second moments

Keeping both orders of one pair gives the distinguished-colour bound.
Keeping all pairs and using centring gives the variance bound.
-/

namespace BlockLaws.Damping

open Finset Exposure Real

noncomputable section

variable {α : Type} [Fintype α] {p q u f : α → ℝ} {a b : α} {h : ℝ}

theorem two_atoms (hp : IsLaw p) (hab : a ≠ b) {g : α → ℝ} (hg : ∀ c, 0 ≤ g c) :
    p a * g a + p b * g b ≤ avg p g := by
  classical
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun c => p c * g c) (subset_univ ({a,b} : Finset α))
    (fun c _ _ => mul_nonneg (hp.1 _) (hg c))
  rw [sum_insert (by simpa using hab : a ∉ ({b} : Finset α)),sum_singleton] at he
  exact he

theorem two_pairs (hp : IsLaw p) (hab : a ≠ b) (f : α → ℝ) :
    2 * (p a * p b * (1 - cos (f a - f b))) ≤ 1 - ‖High.wave p f‖^2 := by
  let g (c d : α) := 1 - cos (f c - f d)
  have hn (c d : α) : 0 ≤ g c d := sub_nonneg.mpr (cos_le_one _)
  have he : g b a = g a b := by
    unfold g
    rw [← cos_neg (f b - f a),neg_sub]
  rw [High.wave_loss hp]
  refine le_trans ?_ (two_atoms hp hab (g := fun c => avg p (g c))
    (fun c => High.avg_nn hp (hn c)))
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (High.atom_lower hp (hn a) b) (hp.1 a))
    (mul_le_mul_of_nonneg_left (High.atom_lower hp (hn b) a) (hp.1 b)))
  rw [he]
  unfold g
  exact le_of_eq (by ring)

theorem tilted_pairs (hp : IsLaw p) (hu : ∀ c, |u c| ≤ 1/8) (a b : α) :
    p a / 2 * (p b / 2) ≤ tilted p u a * tilted p u b :=
  mul_le_mul (tilted_lower hp hu a) (tilted_lower hp hu b)
    (div_nonneg (hp.1 b) (by norm_num)) ((tilted_law hp hu).1 a)

theorem one_factor (hp : IsLaw p) (hh : 1 ≤ h) (hm : ∀ c, 1 ≤ h * p c)
    (hu : ∀ c, |u c| ≤ 1/8) (f : α → ℝ) (a b : α) (hab : a ≠ b) :
    ‖factor p u f‖ ≤ ‖factor p u 0‖ * exp (-(1 - cos (f a - f b)) / (4*h^2)) := by
  rw [neg_div]
  apply factor_damping hp hu
  refine le_trans ?_ (two_pairs (tilted_law hp hu) hab f)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hl : 1 / (4*h^2) ≤ p a / 2 * (p b / 2) := by
    rw [div_le_iff₀ (by positivity : 0 < 4*h^2)]
    linarith [mul_le_mul (hm a) (hm b) zero_le_one (zero_le_one.trans (hm a))]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (hl.trans (tilted_pairs hp hu a b))
      (sub_nonneg.mpr (cos_le_one _)))

theorem short_cosine {x : ℝ} (hx : |x| ≤ 3) : x^2 / 8 ≤ 1 - cos x := by
  have hl : |x| / 4 ≤ |sin (x/2)| :=
    (div_le_div_of_nonneg_left (abs_nonneg _) pi_pos pi_le_four).trans
      (High.half_sin_lower rfl (hx.trans pi_gt_three.le))
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow,sq_abs] at hs
  rw [High.half_loss]
  linarith

theorem pair_variance (hp : IsLaw p) (hf : avg p f = 0) :
    avg p (fun a => avg p (fun b => (f a - f b)^2)) = 2 * avg p (fun a => (f a)^2) := by
  simp only [sub_sq,avg_sub,avg_add,avg_const hp,mul_avg,hf,mul_zero,sub_zero,two_mul]

theorem all_pairs (hp : IsLaw p) (hu : ∀ c, |u c| ≤ 1/8)
    (ht : ∀ c d, |f c - f d| ≤ 3) :
    avg p (fun a => avg p (fun b => (f a - f b)^2)) * (1/32) ≤
      1 - ‖High.wave (tilted p u) f‖^2 := by
  rw [High.wave_loss (tilted_law hp hu)]
  simp only [avg,mul_sum,sum_mul,← mul_assoc]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have h := mul_le_mul (tilted_pairs hp hu a b) (short_cosine (ht a b)) (by positivity)
    (mul_nonneg ((tilted_law hp hu).1 a) ((tilted_law hp hu).1 b))
  exact le_trans (le_of_eq (by ring)) h

theorem all_factor (hp : IsLaw p) (hf : avg p f = 0)
    (hu : ∀ c, |u c| ≤ 1/8) (ht : ∀ c d, |f c - f d| ≤ 3) :
    ‖factor p u f‖ ≤ ‖factor p u 0‖ * exp (-avg p (fun c => (f c)^2) / 64) := by
  rw [neg_div]
  apply factor_damping hp hu
  have he := all_pairs hp hu ht
  rw [pair_variance hp hf] at he
  have hn : 0 ≤ avg p (fun a => (f a)^2) := High.avg_nn hp fun _ => sq_nonneg _
  linarith

theorem scalarDamping : ScalarDamping := ⟨@one_factor, @all_factor⟩

end
end BlockLaws.Damping
