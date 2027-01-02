module

public import Duplex.Transfer.Main

@[expose] public section

/-!
# The choice of the centre

In each case of the core, almost all centres have a density for every small moment. Hence a centre can be chosen with bounded weights, with
such densities, and with a patch.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Duplex.Signature Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {P : Pop n} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {t ω : ℝ} {ψ : Phase n}

/-- Almost all centres have densities with all small moments. -/
def Tunable (K : Core L) (P : Pop n) (E : Exps) (h : Cell n → ℝ) : Prop :=
  ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧ ∀ f ∈ P.F, f ∉ Bad → Tuning K P E h f

/-- **First case.** The excluded centres are those at which the projection of the direction is not close to the direction. -/
theorem tunable_of_moment (hP : Sizes K E P) (H : Setting K E η Q J h) (hM : K.Moment ω t h ψ) (hω : 3 * ω ≤ E.l) :
    Tunable K P E h := by
  have hη := H.margin
  have hn := H.large
  have hn0 := hn.n_pos
  refine ⟨{f ∈ main K P | n ^ᵣ (-0.05) < n ^ 2 * |direction K P h f - h f|}, ?_, fun f hf hb => ?_⟩
  · set W := {f ∈ main K P | n ^ᵣ (-0.05) < n ^ 2 * |direction K P h f - h f|}
    have h1 : ∑ e ∈ main K P, |direction K P h e - h e| + ∑ e ∈ K.H \ main K P, |h e| ≤ n ^ᵣ (-0.18) := hM.near _ _ (hP.admits H)
    have h2 : 0 ≤ ∑ e ∈ K.H \ main K P, |h e| := sum_nonneg fun _ _ => abs_nonneg _
    have h3 : (#W : ℝ) * n ^ᵣ (-0.05) ≤ n ^ 2 * n ^ᵣ (-0.18) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun f hf => (mem_filter.mp hf).2.le).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans (by linarith)
    rw [hn.npow 2, hn.mul] at h3
    rw [← le_div_iff₀ (hn.pos _), hn.div] at h3
    refine h3.trans (hn.mono ?_)
    push_cast
    expo E
  · refine tuning_of_moment hP H hM hω hf ?_
    by_contra! h1
    exact hb (mem_filter.mpr ⟨hP.centre_main H hf, h1⟩)

/-- **Second case.** -/
theorem tunable_of_exact (H : Setting K E η Q J 0) (hE : K.Exact ω) (hQ : 8 * 10 ^ 30 ≤ Q) : Tunable K P E 0 :=
  ⟨∅, by simpa using (H.large.pos _).le, fun f _ _ => tuning_of_exact H hE hQ f⟩

/-- The condition on the exponents in the first case. -/
theorem omega_le (N₀ : ℕ) : 3 * Exps.ω N₀ ≤ (Exps.first N₀).l := by
  have h1 := (Exps.sets N₀).2.1
  have h2 := Exps.ω_pos N₀
  expo (Exps.first N₀)

variable {O : Selection.Output K hL E η Q J h F₀ I} (b : Basis O.layers.last) (hQ : E.top + 1000 ≤ Q)

/-- **The weights, when almost all centres have a patch.** -/
theorem exists_of_patches (H : Setting K E η Q J h) (ht : Tunable K O.last E h) {Bad : Finset (Cell n)}
    (hB : (#Bad : ℝ) ≤ n ^ᵣ (2 - 4 / 5 * E.u)) (hT : ∀ f ∈ O.last.F, f ∉ Bad → ∃ T, Patched O b hQ f T) :
    ∃ f T ρ q, Patched O b hQ f T ∧ Output O f T ρ q := by
  have hη := H.margin
  obtain ⟨Bad', h1, h2⟩ := ht
  have h3 : (#(Bad ∪ Bad') : ℝ) ≤ n ^ᵣ (2 - 3 / 4 * E.u) := by
    have h4 : (#(Bad ∪ Bad') : ℝ) ≤ #Bad + #Bad' := by exact_mod_cast card_union_le _ _
    exact h4.trans (H.large.le_add hB h1 (by expo E) (by expo E))
  obtain ⟨f, hf, hb, hF⟩ := O.exists_centre H h3
  rw [mem_union, not_or] at hb
  obtain ⟨T, hT⟩ := hT f hf hb.1
  obtain ⟨ρ, q, hW⟩ := exists_output H hf hF (h2 f hf hb.2) hT
  exact ⟨f, T, ρ, q, hT, hW⟩

end

end Duplex.Transfer
