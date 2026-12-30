module

public import ArrayPermanents.Angles.Views

@[expose] public section

/-! Projective comparison at all near-maximal points. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

open NearTransversals.Geometry (gap gap_nonneg gap_sq gap_anti triangle)

def corr (u v : Bundle d n) (i : Fin d) : ℝ := ‖herm (u i) (v i)‖

def others (u v : Bundle d n) (i : Fin d) : ℝ :=
  ∏ j ∈ univ.erase i, corr u v j

theorem flip (u v : Bundle d n) (i : Fin d) : corr v u i = corr u v i := by
  rw [corr,corr,herm_swap,Complex.norm_conj]

theorem others_le (hu : unit u) (hv : unit v) {i j : Fin d} (hj : j ≠ i) :
    others u v i ≤ corr u v j := by
  rw [others,← mul_prod_erase _ _ (mem_erase.mpr ⟨hj,mem_univ j⟩)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hu.inner hv _))

theorem others_sq (hd : 3 ≤ d) {i : Fin d} (hu : unit u) (hv : unit v)
    (hi : ∀ j, corr u v j ≤ corr u v i) :
    others u v i ≤ corr u v i ^ 2 := by
  calc
    _ ≤ ∏ _j ∈ univ.erase i, corr u v i :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hi _)
    _ ≤ _ := by
      rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      exact pow_le_pow_of_le_one (norm_nonneg _) (hu.inner hv _) (by omega)

theorem High.gap_bound (hu : High w ε u) (he : 0 ≤ ε) :
    gap ‖form w u‖ ≤ 3/2 * √ε := by
  refine (gap_anti hu.2).trans ?_
  rw [← sq_le_sq₀ (gap_nonneg _) (by positivity),gap_sq (by linarith),mul_pow,sq_sqrt he]
  linarith

theorem High.transfer (hu : High w ε u) (hv : High w ε v) (hw : Polystochastic w)
    (hn : 0 < n) (hd : 2 ≤ d) (he : 0 ≤ ε) (i : Fin d) :
    gap (others u v i) ≤ gap (corr u v i) + 3*√ε := by
  have ha := view_unit hw hn hd i (hu.1 i)
  have hb := partner_unit hw hn i hu.1
  have hc := view_unit hw hn hd i (hv.1 i)
  have hq := partner_unit hw hn i hv.1
  have hh := triangle hb ha hq
  rw [partner_herm hw hn,Complex.norm_conj,norm_prod,pair_eval hw hn,same] at hh
  have hk := triangle ha hc hq
  rw [view_herm hw hn hd,herm_swap (view w i (v i)),Complex.norm_conj,pair_eval hw hn,same] at hk
  unfold others corr
  linarith only [hh,hk,hu.gap_bound he,hv.gap_bound he]

theorem gain {a : ℝ} (hl : 1/4 ≤ a) (hu : a ≤ 1) :
    11/10 * gap a ≤ gap (a^2) := by
  have hh := gap_nonneg a
  rw [← sq_le_sq₀ (by positivity) (gap_nonneg _),mul_pow,gap_sq hu,
    gap_sq (by rw [sq]; exact mul_le_one₀ hu (by linarith) hu)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hu]

theorem High.close (hu : High w ε u) (hv : High w ε v) (hw : Polystochastic w)
    (hn : 0 < n) (hd : 3 ≤ d) (he : 0 ≤ ε) (hf : ∃ i, 1/4 ≤ corr u v i) (j : Fin d) :
    gap (corr u v j) ≤ 33*√ε := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨i,_,hi⟩ := exists_max_image univ (corr u v) ⟨t,mem_univ t⟩
  have hg := gain (ht.trans (hi t (mem_univ t))) (hu.1.inner hv.1 i)
  have hc := gap_anti (others_sq hd hu.1 hv.1 (i:=i) fun j => hi j (mem_univ _))
  have hb := hu.transfer hv hw hn (by omega) he i
  have hx : gap (corr u v i) ≤ 30*√ε := by linarith only [hg,hc,hb]
  by_cases hj : j = i
  · subst j
    linarith only [hx,sqrt_nonneg ε]
  exact (gap_anti (others_le hu.1 hv.1 hj)).trans (by linarith only [hx,hb])

def small (ε : ℝ) : Prop := 0 ≤ ε ∧ ε ≤ 1/1000000

theorem High.inner (hu : High w ε u) (hv : High w ε v) (hw : Polystochastic w)
    (hn : 0 < n) (hd : 3 ≤ d) (he : small ε) (hf : ∃ i, 1/4 ≤ corr u v i) (j : Fin d) :
    3/4 < corr u v j := by
  have hh := pow_le_pow_left₀ (gap_nonneg _) (hu.close hv hw hn hd he.1 hf j) 2
  unfold corr at hh ⊢
  rw [gap_sq (hu.1.inner hv.1 j),mul_pow,sq_sqrt he.1] at hh
  linarith [he.2]

end Bundles

end

end ArrayPermanents
