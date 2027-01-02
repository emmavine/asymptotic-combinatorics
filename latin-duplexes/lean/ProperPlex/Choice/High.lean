module

public import ProperPlex.Choice.Shifts

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι E : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {S : Submodule ℝ (E → ℝ)} {F : (E → ℝ) →ₗ[ℝ] (ι → ℝ)}
    {d ε U : ℝ}

theorem lift_bound (a : Grid ι M) (i : ι) :
    |(lift a i : ℝ)| ≤ (M : ℝ) / 2 := by
  have h : 2 * (a i).valMinAbs.natAbs ≤ M := by
    have := (a i).natAbs_valMinAbs_le
    omega
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),mul_comm]
  unfold lift
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast h

theorem scalar_round (M : ℕ) [NeZero M] {x : ℝ} (hu : 0 < U)
    (hx : U ≤ |x|) (hxm : |x| ≤ (M : ℝ) / 2) :
    ∃ b : ℤ, |(b : ℝ)/M| ≤ 1/U ∧ |x * (b / (M : ℝ)) - 1/2| ≤ 1/4 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hp := hu.trans_le hx
  have hn := abs_pos.mp hp
  obtain ⟨b,hb⟩ := approx_point M (fun _ : Unit => 1 / (2 * x))
  have her : |(b () : ℝ)/M - 1/(2*x)| ≤ 1/(2*M : ℝ) := hb ()
  refine ⟨b (),?_,?_⟩
  · have hh : |1/(2*x)| ≤ 1/(2*U) := by
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_one]
      gcongr
    have hm' : 1/(2*M : ℝ) ≤ 1/(2*U) := by
      have hh : U ≤ (M : ℝ) := by linarith
      gcongr
    have ht := abs_add_le ((b () : ℝ)/M - 1/(2*x)) (1/(2*x))
    rw [sub_add_cancel] at ht
    calc
      _ ≤ _ := ht
      _ ≤ 1/(2*U) + 1/(2*U) := add_le_add (her.trans hm') hh
      _ = _ := by ring
  · rw [show x * ((b () : ℝ)/M) - 1/2 =
        x * ((b () : ℝ)/M - 1/(2*x)) by field_simp, abs_mul]
    exact (mul_le_mul hxm her (abs_nonneg _) (by positivity)).trans
      (by field_simp; norm_num)

theorem high_step (hd : 0 ≤ d) (he : 0 ≤ ε) (hu : 0 < U) (heU : 1/U ≤ ε)
    (a : Grid ι M) (i : ι) (hi : U ≤ |(lift a i : ℝ)|) :
    ∃ t, (shifts M S F d ε hd he).mem 1 t ∧ ((gridChars ι M).phase a t).re ≤ 0 := by
  obtain ⟨b,hb,hb'⟩ := scalar_round M hu hi (lift_bound a i)
  let w : ι → ℤ := Pi.single i b
  refine ⟨gridPoint M w, ⟨0,S.zero_mem, ?_, w,rfl,?_⟩, ?_⟩
  · intro e
    simpa using hd
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [point,w] using hb.trans heU
    · simp [point,w,Pi.single_eq_of_ne hj,he]
  · rw [grid_phase]
    apply wave_half
    unfold dot
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simpa [w] using hb'
    intro j _ hj
    simp [w,Pi.single_eq_of_ne hj]

end

end ProperPlex.Transfer
