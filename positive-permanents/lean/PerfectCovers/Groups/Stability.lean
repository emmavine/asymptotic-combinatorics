module

public import PerfectCovers.Groups.Comparison

@[expose] public section

/-! Converse stability and a criterion for admissibility of a nearby isotope. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

open Filter Topology

variable {n : ℕ}

theorem editDistance_zero_iff (L A : Square n) : editDistance L A = 0 ↔ L = A := by
  constructor
  · intro h
    funext i j
    by_contra he
    have hm : (i,j) ∈ editSet L A := mem_editSet.mpr he
    rw [card_eq_zero.mp h] at hm
    exact notMem_empty _ hm
  · rintro rfl
    exact edit_self _

namespace Groups

theorem small_edit {C δ x y : ℝ} (hC : 0 < C) (hy : 0 < y)
    (hx : x ≤ δ/(2*C) * y) : C*x/y ≤ δ/2 := by
  refine (div_le_iff₀ hy).mpr ((mul_le_mul_of_nonneg_left hx hC.le).trans_eq ?_)
  field_simp

theorem reverse_of_sharp (hs : AdmissibleSharp) (he : EditBound) : ReverseStability := by
  intro δ hδ
  obtain ⟨C,hC,N,hN,h⟩ := he
  obtain ⟨M,hM,hu⟩ := hs (δ/2) (by positivity)
  refine ⟨δ/(2*C),by positivity,max N M,by omega,?_⟩
  intro n hn L A hL hA hx
  have hn' : 0 < n := by omega
  have hb := (h n (by omega) L A hL hA.latin).trans
    (mul_le_mul_of_nonneg_right (small_edit hC (by positivity) hx) (top_pos hn').le)
  exact (abs_sub_le _ (count A n:ℝ) _).trans
    ((add_le_add hb (hu n (by omega) A hA)).trans_eq (by ring))

/-- The uniform statement also applies to an arbitrary diverging sequence of orders. -/
theorem tendsto_of_close (h : ReverseStability) {ι : Type*} {f : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m f atTop) (L A : ∀ i, Square (m i))
    (hL : ∀ᶠ i in f, IsLatin (L i)) (hA : ∀ᶠ i in f, Admissible (A i))
    (he : Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0)) :
    Tendsto (fun i => (count (L i) (m i):ℝ) / latinTop (m i)) f (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η,hη,N,hN,hb⟩ := h (δ/2) (by positivity)
  have hh : ∀ᶠ i in f, (editDistance (L i) (A i):ℝ) / m i < η :=
    he.eventually (gt_mem_nhds hη)
  filter_upwards [hm.eventually (eventually_ge_atTop N),hL,hA,hh] with i hi hl ha hs
  have hp : 0 < m i := hN.trans hi
  have ht := top_pos hp
  have hd := hb _ hi _ _ hl ha ((div_le_iff₀ (by positivity)).mp hs.le)
  rw [Real.dist_eq,div_sub_one ht.ne',abs_div,abs_of_pos ht]
  exact ((div_le_iff₀ ht).mpr hd).trans_lt (by linarith)

end Groups

/-- This bound uses only the estimates for one prescribed cell. -/
theorem edit_bound : EditBound := Groups.edit_bound

theorem nearby_isotope_admissible :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L →
      Isotope A → latinTop n / 2 ≤ (count L n:ℝ) →
      (editDistance L A:ℝ) ≤ η * n → Admissible A := by
  obtain ⟨C,hC,N,hN,h⟩ := edit_bound
  refine ⟨(1/2)/(2*C),by positivity,N,hN,?_⟩
  intro n hn L A hL hA hv hs
  have hp : 0 < n := hN.trans hn
  have ht := Groups.top_pos hp
  have he := (le_abs_self _).trans ((h n hn L A hL hA.latin).trans
    (mul_le_mul_of_nonneg_right (Groups.small_edit hC (by positivity) hs) ht.le))
  exact hA.admissible_of_count_pos
    (Nat.cast_pos.mp (show 0 < (count A n:ℝ) by linarith))

end

end PerfectCovers
