module

public import PlexMaximum.Inputs
public import LatinPlexes.Main

@[expose] public section

/-! The normalization at a full plex, including a one-sided estimate at zero deformation. -/

namespace PlexMaximum

open Finset LatinPlexes
open NearTransversals (Array3 Polystochastic latinFactor permanent kappa)
open scoped Classical

noncomputable section

variable {n r : ℕ}

theorem scale_pos (hn : 1 ≤ n) (hr : 1 ≤ r) : 0 < fullScale n r := by
  rw [← Upper.scale_full hn hr]
  exact Upper.scale_pos hn hr le_rfl

theorem top_pos (hn : 1 ≤ n) (hr : 1 ≤ r) : 0 < top n r :=
  mul_pos (by positivity) (scale_pos hn hr)

theorem Admissible.isotope {A : Square n} (h : Admissible r A) : PerfectCovers.Isotope A := by
  obtain ⟨G,hd,a,b,c,hc,_⟩ := h
  exact ⟨G,hd,a,b,c,hc⟩

namespace Recovery

open LatinPlexes.Tensor

/-- At full size the factorial cost of the missing copies is identically one. -/
theorem multiplicity (L : Square n) (r : ℕ) :
    full L r * r.factorial^(3*n) = (simple L r (r*n)).card := by
  obtain ⟨hp,hq⟩ := Lifts.exact_lifts n r (r*n) L
  have hh : ∀ D ∈ simple L r (r*n), cost L r (D.image cell) = 1 := by
    intro D hD
    exact Deficits.small_cost (h:=0) (Nat.zero_le _) (by simpa using hp D hD) (by decide)
  unfold full
  rw [← hq,sum_congr rfl hh]
  simp

theorem simple_ratio (L : Square n) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    full L r / fullScale n r * correction r =
      ((simple L r (r*n)).card : ℝ) / volume n r (r*n) := by
  rw [← Upper.scale_full hn hr, Assembly.scale_eq, ← multiplicity,Nat.cast_mul,Nat.cast_pow]
  have hv := Assembly.volume_pos hn hr (le_refl (r*n))
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hc := Upper.correction_pos r
  field_simp

def AdditiveTest (L : Square n) (r : ℕ) (b d : ℝ) : Prop :=
  ∀ T : Array3 (r*n), Polystochastic T → Supported L r T →
    |permanent T (r*n) / latinFactor (r*n) (r*n) -
      Real.exp (-(kappa T)/2)*b| ≤ d

theorem at_zero {L : Square n} {b d : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hL : IsLatin L) (ht : AdditiveTest L r b d) :
    (full L r : ℝ) / fullScale n r * correction r ≤ Real.exp (beta r)*b + d := by
  have h0 : |(0:ℝ)| < Pivot.radius r := by simpa using Pivot.radius_pos hr
  have hx : |Mean.normal L r (r*n) 1 0 - Real.exp (beta r) * b| ≤ d := by
    refine Mean.average_error (Mean.choices_pos n hr) (Mean.identity hr L (r*n) 1 0)
      (fun A => ?_)
    have h := ht _ (stochastic hL h0 A) (supported L h0 A)
    rw [exponent hn hr,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    simpa only [one_mul] using h
  rw [Mean.normal_zero,one_mul] at hx
  rw [simple_ratio L hn hr]
  have hi : ((simple L r (r*n)).card:ℝ) ≤ (lifted L r (r*n)).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  exact (div_le_div_of_nonneg_right hi (Assembly.volume_pos hn hr le_rfl).le).trans
    (by linarith [(abs_le.mp hx).2])

end Recovery

end

end PlexMaximum
