module

public import ProperPlex.Choice.Reach

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι E : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {S : Submodule ℝ (E → ℝ)} {F : (E → ℝ) →ₗ[ℝ] (ι → ℝ)}
    {d ε U : ℝ}

theorem point_difference {b v : ι → ℤ} (h : gridPoint M b = gridPoint M v) (i : ι) :
    ∃ z : ℤ, point M b i - point M v i = z := by
  have he : (b i : ZMod M) = (v i : ZMod M) := congrFun h i
  have hz : ((b i - v i : ℤ) : ZMod M) = 0 := by rw [Int.cast_sub, he, sub_self]
  obtain ⟨z,hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  refine ⟨z,?_⟩
  rw [point,point,← sub_div,← Int.cast_sub,hz',Int.cast_mul,Int.cast_natCast]
  field_simp

/-- A simultaneous finite correction, with the cumulative real error explicit. -/
theorem simultaneous {l : ℕ} {u : ι → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ ε) (hu : 0 < U) (heU : 1/U ≤ ε)
    (heM : 1 / (2 * M : ℝ) ≤ ε) (hM : (Fintype.card ι : ℝ) * U * (1/(2*M : ℝ)) ≤ 1/4)
    (hsize : M ^ Fintype.card ι < 2 ^ l) (hv : ∀ i, ∃ z : ℤ, (M : ℝ) * u i = z)
    (hdet : Detected S F d U u) :
    ∃ w ∈ S, (∀ e, |w e| ≤ ((8*l*l : ℕ) : ℝ) * d) ∧
      ∀ i, ∃ z : ℤ, |F w i - u i - z| ≤ ((8*l*l : ℕ) : ℝ) * ε := by
  choose v hv using hv
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hu' : u = point M v := by
    funext i
    rw [point, ← hv i]
    field_simp
  obtain ⟨w, hw, hw', b, hb, he'⟩ := grid_reach hd he hu heU heM hM hsize v hu' hdet
  refine ⟨w,hw,hw',fun i => ?_⟩
  obtain ⟨z,hz⟩ := point_difference hb i
  refine ⟨z, ?_⟩
  rw [hu', ← hz, sub_sub_sub_cancel_right, abs_sub_comm]
  exact he' i

end

end ProperPlex.Transfer
