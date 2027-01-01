module

public import PerfectCovers.Stability.Mass

@[expose] public section

/-! At least nine tenths of a full basis at loss at most a small constant divided by the order. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {ε K : ℝ} {A : Finset (Point n)}

theorem keep_peak (hn : 0 < n) (ha : Representatives (graph L) ε AllBlocks A)
    {u : Point n} (hu : u ∈ keep L A K) : Peak (graph L) (K/n) u := by
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  have hp := (ha.good _ hu).1
  refine ⟨⟨hp.1.1,?_⟩,hp.2⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith [(le_div_iff₀ hn').mpr he]

theorem keep_apart (hn : 0 < n) (ha : Representatives (graph L) ε AllBlocks A)
    (hf : SeparationFacts (graph L) (K/n) AllBlocks)
    {u v : Point n} (hu : u ∈ keep L A K) (hv : v ∈ keep L A K) (hne : u ≠ v) :
    Apart (K/n) u v := by
  refine hf.2.2.1 u (keep_peak hn ha hu) trivial v (keep_peak hn ha hv) trivial ?_
  exact fun he => hne (ha.distinct _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1 he)

theorem keep_size (ha : Representatives (graph L) (κ/10000) AllBlocks A)
    (hk : 0 < κ) (hs : κ ≤ 1/1000000)
    (hc : (A.card:ℝ) ≤ (1+16*(κ/10000))*n)
    (hm : (1-κ/100-κ/100)*n ≤ ∑ u ∈ A, ‖form (graph L) u‖^n) :
    9*n ≤ 10*(keep L A κ).card := by
  have ht := hm.trans (mass_upper ha (penalty hk (by linarith)))
  have hb : (9:ℝ)*n ≤ 10*(keep L A κ).card := by
    apply le_of_mul_le_mul_left _ hk
    have hu := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1-κ/2)
    linarith only [ht,hu,show 0 ≤ κ^2*(n:ℝ) by positivity,show 0 ≤ κ*(n:ℝ) by positivity]
  exact_mod_cast hb

theorem many (hfull : FullFormula) (hsep : FineSeparation) : Inverse ManyPeaks := by
  intro δ hd
  obtain ⟨e,he,hf⟩ := hfull
  obtain ⟨r,hr,hg⟩ := hsep
  let k := min (min δ (1/1000000)) (min e r)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨⟨hkd,hks⟩,hke,hkr⟩ :
      (k ≤ δ ∧ k ≤ 1/1000000) ∧ k ≤ e ∧ k ≤ r := by
    simpa only [le_min_iff] using (show k ≤ min (min δ (1/1000000)) (min e r) from le_rfl)
  obtain ⟨N,hN,h⟩ := hf (k/10000) (by positivity) (by linarith)
    (Real.exp (-(1:ℝ)/2)*(k/100)) (by positivity)
  refine ⟨k,hk,hkd,hks,N,hN,?_⟩
  intro m hm M hM hb
  have hn : 0 < m := hN.trans hm
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hn
  obtain ⟨⟨S,hS⟩,hF⟩ := h m hm M hM
  have hs := (hg (k/10000) (by positivity) (by linarith) m hn).1 _ (graph_polystochastic hM)
  have ht := (hg (k/m) (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (hkr.trans (le_mul_of_one_le_right hr.le hp))) m hn).1 _ (graph_polystochastic hM)
  have hm' := mass_lower hn hS hb (hF S hS)
  exact ⟨keep M S k,keep_size hS hk hks (hs.2.1 S hS) hm',
    fun _ hu => keep_peak hn hS hu,fun _ hu _ hv => keep_apart hn hS ht hu hv⟩

end Stability

end

end PerfectCovers
