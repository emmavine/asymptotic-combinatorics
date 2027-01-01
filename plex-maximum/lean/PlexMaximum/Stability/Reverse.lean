module

public import PlexMaximum.Stability.Forward

@[expose] public section

/-! Uniform stability and its version along any filter, following PerfectCovers.Maximum.Sequences. -/

namespace PlexMaximum.Stability

open NearTransversals Finset
open scoped Classical
open Filter Topology
open LatinPlexes (full)
open PerfectCovers (editDistance)

noncomputable section

variable {r : ℕ}

def Reverse (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible r A →
      (editDistance L A : ℝ) ≤ η * n → |(full L r : ℝ) - top n r| ≤ δ * top n r

theorem reverse_of_sharp (hr : 1 ≤ r) (hs : Sharp r) (he : EditBound r) : Reverse r := by
  intro δ hδ
  obtain ⟨C,hC,N,hN,h⟩ := he
  obtain ⟨M,hM,hu⟩ := hs (δ/2) (by positivity)
  refine ⟨δ/(2*C),by positivity,max N M,by omega,?_⟩
  intro n hn L A hL hA hx
  have hn' : 0 < n := by omega
  have hb := (h n (by omega) L A hL hA.isotope.latin).trans
    (mul_le_mul_of_nonneg_right (PerfectCovers.Groups.small_edit hC (by positivity) hx) (top_pos hn' hr).le)
  exact (abs_sub_le _ (full A r:ℝ) _).trans
    ((add_le_add hb (hu n (by omega) A hA)).trans_eq (by ring))

/-- The uniform statement also applies to an arbitrary diverging sequence of orders. -/
theorem tendsto_of_close (hr : 1 ≤ r) (h : Reverse r) {ι : Type*} {f : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m f atTop) (L A : ∀ i, Square (m i))
    (hL : ∀ᶠ i in f, IsLatin (L i)) (hA : ∀ᶠ i in f, Admissible r (A i))
    (he : Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0)) :
    Tendsto (fun i => (full (L i) r:ℝ) / top (m i) r) f (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η,hη,N,hN,hb⟩ := h (δ/2) (by positivity)
  have hh : ∀ᶠ i in f, (editDistance (L i) (A i):ℝ) / m i < η :=
    he.eventually (gt_mem_nhds hη)
  filter_upwards [hm.eventually (eventually_ge_atTop N),hL,hA,hh] with i hi hl ha hs
  have hp : 0 < m i := hN.trans hi
  have ht := top_pos hp hr
  have hd := hb _ hi _ _ hl ha ((div_le_iff₀ (by positivity)).mp hs.le)
  rw [Real.dist_eq,div_sub_one ht.ne',abs_div,abs_of_pos ht]
  exact ((div_le_iff₀ ht).mpr hd).trans_lt (by linarith)


/-- Total choice even at orders with no admissible square. -/
theorem closest_exists (r : ℕ) {n : ℕ} (L : Square n) :
    ∃ B : Square n, ∀ A : Square n, Admissible r A →
      Admissible r B ∧ editDistance L B ≤ editDistance L A := by
  let S := (univ : Finset (Square n)).filter (Admissible r)
  by_cases h : S.Nonempty
  · obtain ⟨B,hB,hb⟩ := S.exists_min_image (editDistance L) h
    exact ⟨B,fun A hA => ⟨(mem_filter.mp hB).2,hb A (mem_filter.mpr ⟨mem_univ _,hA⟩)⟩⟩
  · exact ⟨L,fun A hA => False.elim (h ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩)⟩


/-- The order map can have repetitions and arbitrary initial values. -/
theorem iff_close (hr : 1 ≤ r) (hf : Forward r) (hg : Reverse r) {ι : Type*} {f : Filter ι} {m : ι → ℕ} (hm : Tendsto m f atTop)
    (L : ∀ i, Square (m i)) (hL : ∀ᶠ i in f, IsLatin (L i)) :
    Tendsto (fun i => (full (L i) r:ℝ) / top (m i) r) f (𝓝 1) ↔
      ∃ A : ∀ i, Square (m i), (∀ᶠ i in f, Admissible r (A i)) ∧
        Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0) := by
  constructor
  · intro h
    choose A hA using fun i => closest_exists r (L i)
    have he (δ : ℝ) (hd : 0 < δ) :
        ∀ᶠ i in f, Admissible r (A i) ∧ (editDistance (L i) (A i):ℝ) / m i < δ := by
      obtain ⟨η,hη,_,N,hN,hc⟩ := hf (δ/2) (by positivity)
      have hh := h.eventually (lt_mem_nhds (show 1-η < 1 by linarith))
      filter_upwards [hh,hm.eventually (eventually_ge_atTop N),hL] with i hi hn hT
      have hp : 0 < m i := hN.trans hn
      obtain ⟨B,hB,hD⟩ := hc (m i) hn (L i) hT
        ((lt_div_iff₀ (top_pos hp hr)).mp hi).le
      obtain ⟨ha,hb⟩ := hA i B hB
      exact ⟨ha,lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr
        (le_trans (by exact_mod_cast hb) hD)) (by linarith)⟩
    refine ⟨A,(he 1 one_pos).mono fun _ hi => hi.1,Metric.tendsto_nhds.mpr ?_⟩
    intro δ hd
    filter_upwards [he δ hd] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact hi.2
  · rintro ⟨A,hA,h⟩
    exact tendsto_of_close hr hg hm L A hL hA h

end

end PlexMaximum.Stability
