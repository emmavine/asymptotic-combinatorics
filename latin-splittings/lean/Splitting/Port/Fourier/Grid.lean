module

/- Adapted from ProperPlex/Fourier/Grid.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Base

/-! # Balanced lifts, congruences, and approximation by the Fourier grid -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Transfer

variable {V : Type} {m M : ℕ} [NeZero M] {b : Fin m}

/-- The real lift of one grid coordinate, in turns. -/
def coord (x : ZMod M) : ℝ := (x.valMinAbs : ℝ) / M

theorem angles_apply (a : Domain b V M) (i : Free b) (v : V) :
    angles a i v = coord (a (i, v)) := rfl

@[simp] theorem coord_zero : coord (0 : ZMod M) = 0 := by simp [coord]

@[simp] theorem angles_zero : angles (0 : Domain b V M) = 0 := by
  funext i v
  simp [angles_apply]

theorem coord_abs (x : ZMod M) : |coord x| ≤ 1 / 2 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have h₁ : -(M : ℝ) < (x.valMinAbs : ℝ) * 2 := by exact_mod_cast x.valMinAbs_mem_Ioc.1
  have h₂ : (x.valMinAbs : ℝ) * 2 ≤ M := by exact_mod_cast x.valMinAbs_mem_Ioc.2
  rw [coord, abs_le, le_div_iff₀ hm, div_le_iff₀ hm]
  constructor <;> linarith

@[simp] theorem coord_dist (x : ZMod M) : turnDist (coord x) = |coord x| :=
  turnDist_eq_abs (coord_abs x)

theorem coord_cast {x : ZMod M} {z : ℤ} (h : (z : ZMod M) = x) :
    Turns (coord x) ((z : ℝ) / M) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z x.valMinAbs M).mp
    (h.trans x.coe_valMinAbs.symm)
  have he : (x.valMinAbs : ℝ) - z = (M : ℝ) * k := by exact_mod_cast hk
  refine ⟨k, ?_⟩
  rw [coord, div_eq_iff hm.ne', add_mul, div_mul_cancel₀ _ hm.ne']
  linarith

theorem coord_add (x y : ZMod M) : Turns (coord (x + y)) (coord x + coord y) := by
  simpa only [Int.cast_add, add_div, coord] using
    (coord_cast (z := x.valMinAbs + y.valMinAbs) (x := x + y) (by simp))

theorem coord_neg (x : ZMod M) : Turns (coord (-x)) (-coord x) := by
  simpa only [Int.cast_neg, neg_div, coord] using
    (coord_cast (z := -x.valMinAbs) (x := -x) (by simp))

theorem coord_sub (x y : ZMod M) : Turns (coord (x - y)) (coord x - coord y) := by
  simpa only [Int.cast_sub, sub_div, coord] using
    (coord_cast (z := x.valMinAbs - y.valMinAbs) (x := x - y) (by simp))

theorem coord_inj {x y : ZMod M} (h : Turns (coord x) (coord y)) : x = y := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  obtain ⟨k, hk⟩ := h
  rw [coord, coord, div_eq_iff hm.ne', add_mul, div_mul_cancel₀ _ hm.ne'] at hk
  have he : x.valMinAbs - y.valMinAbs = (M : ℤ) * k := by
    exact_mod_cast (show (x.valMinAbs : ℝ) - y.valMinAbs = (M : ℝ) * k by linarith)
  have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub y.valMinAbs x.valMinAbs M).mpr ⟨k, he⟩
  simpa using hcast.symm

theorem angles_add (a d : Domain b V M) : Congruent (angles (a + d)) (angles a + angles d) :=
  fun i v => coord_add (a (i, v)) (d (i, v))

theorem angles_neg (a : Domain b V M) : Congruent (angles (-a)) (-angles a) :=
  fun i v => coord_neg (a (i, v))

theorem angles_sub (a d : Domain b V M) : Congruent (angles (a - d)) (angles a - angles d) :=
  fun i v => coord_sub (a (i, v)) (d (i, v))

theorem angles_inj {a d : Domain b V M} (h : Congruent (angles a) (angles d)) : a = d := by
  funext x
  exact coord_inj (h x.1 x.2)

/-- Round M times the target, then take its residue class. -/
def nearest (M : ℕ) (x : ℝ) : ZMod M := (round (x * M) : ℤ)

theorem nearest_error (M : ℕ) [NeZero M] (x : ℝ) :
    turnDist (coord (nearest M x) - x) ≤ 1 / (2 * M : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have h := coord_cast (x := nearest M x) (z := round (x * M)) rfl
  rw [((h.sub (Turns.refl x)).turnDist_eq)]
  refine (turnDist_le_abs _).trans ?_
  rw [abs_sub_comm, sub_div' hm.ne', abs_div, abs_of_pos hm]
  calc
    _ ≤ (1 / 2) / (M : ℝ) :=
      div_le_div_of_nonneg_right (abs_sub_round (x * (M : ℝ))) hm.le
    _ = _ := by ring

theorem approx_angles (M : ℕ) [NeZero M] (θ : Angles b V) :
    ∃ a : Domain b V M, ∀ i v, turnDist (angles a i v - θ i v) ≤ 1 / (2 * M : ℝ) :=
  ⟨fun x => nearest M (θ x.1 x.2), fun i v => nearest_error M (θ i v)⟩

end ProperPlex.Fourier

end
