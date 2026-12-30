module

public import NearTransversals.Orthogonal

@[expose] public section

/-! Projective chord distance on the unit sphere, in the coordinates of the test. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] {x y z : Vec ι}

def gap (r : ℝ) := √(2-2*r)

theorem gap_nonneg (r : ℝ) : 0 ≤ gap r := sqrt_nonneg _

theorem gap_sq {r : ℝ} (h : r ≤ 1) : gap r ^ 2 = 2-2*r :=
  sq_sqrt (by linarith)

theorem gap_anti {a b : ℝ} (h : a ≤ b) : gap b ≤ gap a :=
  sqrt_le_sqrt (by linarith)

theorem align (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn := norm_pos_iff.mpr hz
  have hh : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨conj z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']
  · rw [div_mul_eq_mul_div,Complex.conj_mul']
    field_simp

theorem chord_sq (hx : energy x = 1) (hy : energy y = 1) :
    ‖writeVec x - writeVec y‖^2 = 2-2*(herm x y).re := by
  rw [norm_sub_sq_real,inner_coord,norm_write_sq,norm_write_sq,hx,hy]
  have he : (∑ i, writeVec y i * conj (writeVec x i)) = herm x y := by
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

theorem chord_le (hx : energy x = 1) (hy : energy y = 1) {c : ℂ} (hc : ‖c‖ = 1) :
    gap ‖herm x y‖ ≤ ‖writeVec x - writeVec (c • y)‖ := by
  rw [gap,sqrt_le_iff, chord_sq hx (by rw [energy_smul,hc,hy]; norm_num),herm_right]
  have hh := Complex.re_le_norm (c*herm x y)
  rw [norm_mul,hc,one_mul] at hh
  exact ⟨norm_nonneg _,by linarith⟩

theorem chord_eq (hx : energy x = 1) (hy : energy y = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖writeVec x - writeVec (c • y)‖ = gap ‖herm x y‖ := by
  obtain ⟨c,hc,he⟩ := align (herm x y)
  refine ⟨c,hc,?_⟩
  have hh := chord_sq hx (show energy (c • y) = 1 by rw [energy_smul,hc,hy]; norm_num)
  rw [herm_right,he,Complex.ofReal_re] at hh
  rw [gap,← hh,sqrt_sq (norm_nonneg _)]

theorem chord_rotate (x y : Vec ι) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖writeVec (c • x) - writeVec (c • y)‖ = ‖writeVec x - writeVec y‖ := by
  rw [← map_sub,← map_sub,← smul_sub,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_write_sq,norm_write_sq,energy_smul,hc,one_pow,one_mul]

theorem triangle (hx : energy x = 1) (hy : energy y = 1) (hz : energy z = 1) :
    gap ‖herm x z‖ ≤ gap ‖herm x y‖ + gap ‖herm y z‖ := by
  obtain ⟨c,hc,he⟩ := chord_eq hx hy
  obtain ⟨d,hd,hf⟩ := chord_eq hy hz
  have hu : ‖c*d‖ = 1 := by rw [norm_mul,hc,hd,one_mul]
  refine (chord_le hx hz hu).trans ((norm_sub_le_norm_sub_add_norm_sub _
    (writeVec (c • y)) _).trans_eq ?_)
  rw [he,mul_smul,chord_rotate y _ hc,hf]

end

end NearTransversals.Geometry
