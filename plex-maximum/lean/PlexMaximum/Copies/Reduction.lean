module

public import PlexMaximum.Inputs
public import LatinPlexes.Stationary.Deformation

@[expose] public section

/-! Reduction to an exact equality of stationary sums. -/

namespace PlexMaximum.Copies

open NearTransversals PerfectCovers Finset
open NearTransversals.Geometry NearTransversals.Reveal Filter
open scoped Classical ComplexConjugate

noncomputable section

/-- All representatives above the same threshold give the same total on both sides. -/
def SameMass (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ L : Square n, IsLatin L →
  ∀ T : Array3 (r*n), Polystochastic T → LatinPlexes.Supported L r T →
  ∀ ε : ℝ, 0 ≤ ε → 2 * ε ≤ 1/10000 →
  ∀ A, Representatives (graph L) ε AllBlocks A →
  ∀ B, Representatives T ε AllBlocks B →
    stationarySum T B = mass r L A

theorem error_scale {δ t : ℝ} {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hd : 0 < δ) (hk : k ≤ 2*(r*n)+1) (h : t ≤ δ / (3*r) * k) :
    t ≤ δ * n := by
  have hp : 1 ≤ r*n := Nat.mul_pos hr hn
  have hb : (k : ℝ) ≤ 3*r*n := by
    exact_mod_cast (show k ≤ 3*r*n by rw [mul_assoc]; omega)
  refine h.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  have hr' : (r:ℝ) ≠ 0 := by positivity
  field_simp

theorem copy_formula_of_mass {r : ℕ} (hr : 1 ≤ r) (hm : SameMass r) :
    CopyFormula r := by
  obtain ⟨s,p,hp⟩ := compatible_parameters
  refine ⟨p.ε,p.epsilon_pos,?_⟩
  intro ε he he' δ hd
  let q : Parameters := { p with ε := ε, epsilon_pos := he, epsilon_small := he'.trans p.epsilon_small }
  have hf : s.Fits q.α q.ε := by
    refine ⟨hp.fits.length,?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) hp.fits.loss
  have hd' : 0 < δ / (3*r) := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (LatinPlexes.Endpoint.estimate (p := q) hf hd')
  refine ⟨max M 1,le_max_right _ _,?_⟩
  intro n hn L hL
  have hn' : 1 ≤ n := (le_max_right _ _).trans hn
  have hn'' : M ≤ r*n := ((le_max_left _ _).trans hn).trans (Nat.le_mul_of_pos_left n hr)
  have hw := graph_polystochastic hL
  obtain ⟨A,_,hA,_⟩ := Full.full_cover hw hn' he.le q.tiny (Directions.unique hw hn' he.le q.tiny)
  refine ⟨⟨_,hA⟩,?_⟩
  intro A hA T ht hs
  obtain ⟨B,hB,hrep,hz⟩ := hM _ hn'' T ht
  rw [hm n hn' L hL T ht hs ε he.le (LatinPlexes.Endpoint.small q) A hA _ hrep] at hz
  have hc := error_scale hr hn' hd (hB.card_axes (Nat.mul_pos hr hn')) hz
  have hb := (Complex.abs_re_le_norm _).trans hc
  simpa only [normalized,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero] using hb

end

end PlexMaximum.Copies
