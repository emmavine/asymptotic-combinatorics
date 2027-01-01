module

public import PlexMaximum.Half.Gather
public import PerfectCovers.Stability.Conclusion

@[expose] public section

/-! A near-extremal square has almost a full system of nearly exact directions. -/

namespace PlexMaximum.Stability

open NearTransversals Finset
open scoped Classical
open PerfectCovers NearTransversals.Geometry

noncomputable section

open PerfectCovers.Stability
open LatinPlexes (full fullScale)

variable {j n : ℕ}

theorem near_mass (hj : 1 ≤ j) (hn : 0 < n) {A : Finset (Point n)} {κ ε : ℝ} {L : Square n}
    (hA : Representatives (graph L) ε AllBlocks A)
    (hb : (1-κ/100)*top n j ≤ (full L j:ℝ))
    (hf : |(full L j:ℝ) / fullScale n j - (PlexMaximum.mass j L A).re| ≤ κ/100*n) :
    (1-κ/100-κ/100)*n ≤ ∑ u ∈ A, ‖form (graph L) u‖^n := by
  have ha : (1-κ/100)*n ≤ (full L j:ℝ) / fullScale n j := by
    rw [le_div_iff₀ (scale_pos hn hj), mul_assoc]
    exact hb
  refine le_trans (b := (PlexMaximum.mass j L A).re)
    (by linarith only [ha,(abs_le.mp hf).2]) ?_
  unfold PlexMaximum.mass
  rw [Complex.re_sum]
  exact sum_le_sum fun u hu => (Complex.re_le_norm _).trans
    (PlexMaximum.Half.power_le hj (hA.good _ hu).1)

/-- The finite reconstruction is the one for transversals. Only the mass estimate changes. -/
theorem inverse_close (hj : 1 ≤ j) (hfull : PowerFormula j) (hsep : FineSeparation) :
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ ∧ κ ≤ 1/1000000 ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (1-κ/100)*top n j ≤ (full L j:ℝ) → Close L κ := by
  intro δ hd
  obtain ⟨e,he,hf⟩ := hfull
  obtain ⟨r,hr,hg⟩ := hsep
  let k := min (min δ (1/1000000)) (min e r)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨⟨hkd,hks⟩,hke,hkr⟩ :
      (k ≤ δ ∧ k ≤ 1/1000000) ∧ k ≤ e ∧ k ≤ r := by
    simpa only [le_min_iff] using (show k ≤ min (min δ (1/1000000)) (min e r) from le_rfl)
  obtain ⟨N,hN,h⟩ := hf (k/10000) (by positivity) (by linarith)
    (k/100) (by positivity)
  refine ⟨k,hk,hkd,hks,N,hN,?_⟩
  intro m hm M hM hb
  have hn : 0 < m := hN.trans hm
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hn
  obtain ⟨⟨S,hS⟩,hF⟩ := h m hm M hM
  have hs := (hg (k/10000) (by positivity) (by linarith) m hn).1 _ (graph_polystochastic hM)
  have ht := (hg (k/m) (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (hkr.trans (le_mul_of_one_le_right hr.le hp))) m hn).1 _ (graph_polystochastic hM)
  have hm' := near_mass hj hn hS hb (hF S hS)
  apply close_of_rows hn hks
  apply rows_of_phases hn hM
  apply phases_of_peaks hn hM hk hks
  exact ⟨keep M S k,keep_size hS hk hks (hs.2.1 S hS) hm',
    fun _ hu => keep_peak hn hS hu,fun _ hu _ hv => keep_apart hn hS ht hu hv⟩

theorem forward (hj : 1 ≤ j) (hp : PowerFormula j) (he : PlexMaximum.EditBound j)
    (hpos : ∀ {m : ℕ} {A : Square m}, Isotope A → 0 < full A j → PlexMaximum.Admissible j A) :
    Forward j := by
  intro δ hd
  obtain ⟨C,hC,M,hM,hA⟩ := he
  let r : ℝ := 1/(4*C)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,hk,hb,hs,N,hN,hc⟩ := inverse_close hj hp fine_separation
    (min δ r / 30720) (by positivity)
  have h₀ : 30720*k ≤ min δ r := by linarith
  refine ⟨k/100,by positivity,by linarith,max M N,hM.trans (le_max_left _ _),?_⟩
  intro m hm L hL hv
  obtain ⟨A,ha,hk'⟩ := hc m ((le_max_right _ _).trans hm) L hL hv
  have hh : (editDistance L A:ℝ) ≤ min δ r * m :=
    hk'.trans (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg _))
  refine ⟨A,hpos ha ?_,hh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Nat.cast_nonneg _))⟩
  have hm' := hM.trans ((le_max_left _ _).trans hm)
  have ht := top_pos hm' hj
  have hu : C * editDistance L A / m ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ C*(r*m) := mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))) hC.le
      _ = 1/4*m := by unfold r; field_simp
  have ha' := (le_abs_self _).trans ((hA m ((le_max_left _ _).trans hm) L A hL ha.latin).trans
    (mul_le_mul_of_nonneg_right hu ht.le))
  have hl : (0:ℝ) < full A j := by
    linarith only [hv,ha',ht,mul_le_mul_of_nonneg_right hs ht.le]
  exact_mod_cast hl

end

end PlexMaximum.Stability
