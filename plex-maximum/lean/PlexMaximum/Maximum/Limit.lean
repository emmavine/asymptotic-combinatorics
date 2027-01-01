module

public import PlexMaximum.Maximum.Reduction
public import PlexMaximum.Binary.Estimate

@[expose] public section

/-! Both branches of the maximum, adapting the finite supremum argument of PerfectCovers.Main. -/

namespace PlexMaximum.Maximum

open NearTransversals Finset
open scoped Classical
open Filter Topology

noncomputable section

open LatinPlexes (full)

variable {j : ℕ}

def AllOrders (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    let c : ℝ := if Odd j ∧ n % 4 = 2 then 1/2 else 1
    (∀ L : Square n, IsLatin L → (full L j:ℝ) ≤ (c+ε)*top n j) ∧
    ∃ L : Square n, IsLatin L ∧ (c-ε)*top n j ≤ (full L j:ℝ)

theorem all_orders (hj : 1 ≤ j) (hf : PowerFormula j) (hs : Sharp j)
    (ht : HalfStability j) : AllOrders j := by
  intro ε he
  obtain ⟨N,hN,hu⟩ := LatinPlexes.universal_upper j hj ε he
  obtain ⟨M,hM,hl⟩ := example_of_sharp hs ε he
  obtain ⟨C,_,D,hD,hc⟩ := ht ε he
  have hh : ∃ J : ℕ, 1 ≤ J ∧ ∀ n ≥ J, Odd j → n % 4 = 2 →
      ∃ L : Square n, IsLatin L ∧ (1/2-ε)*top n j ≤ (full L j:ℝ) := by
    by_cases h : Odd j
    · obtain ⟨J,hJ,hb⟩ := Binary.lower hj h (Binary.approximate hj hf
        PerfectCovers.fine_separation) ε he
      exact ⟨J,hJ,fun n hn _ => hb n hn⟩
    · exact ⟨1,le_rfl,fun _ _ ho => (h ho).elim⟩
  obtain ⟨J,hJ,hb⟩ := hh
  refine ⟨max N (max M (max D J)),by omega,?_⟩
  intro n hn
  dsimp only
  split
  · rename_i h
    refine ⟨fun L hL => ?_,hb n (by omega) h.1 h.2⟩
    by_contra! h'
    obtain ⟨A,hA,_⟩ := hc n (by omega) L hL h'.le
    exact unavailable h.1 h.2 hA
  · rename_i h
    have ho : Even j ∨ Odd n ∨ 4 ∣ n := by
      simp only [Nat.even_iff,Nat.odd_iff] at *
      omega
    refine ⟨fun L hL => ?_,hl n (by omega) ho⟩
    rw [top,← mul_assoc]
    exact hu n (by omega) L hL

theorem limit_of_bounds (hj : 1 ≤ j) (hb : AllOrders j) :
    Tendsto (fun n : ℕ => (maximumCount n j:ℝ) / top n j -
      (if Odd j ∧ n % 4 = 2 then 1/2 else 1)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨N,hN,h⟩ := hb (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  let c : ℝ := if Odd j ∧ n % 4 = 2 then 1/2 else 1
  obtain ⟨hu,L,hL,hl⟩ := h n hn
  let T := univ.filter (fun R : Square n => IsLatin R)
  have ht : L ∈ T := mem_filter.mpr ⟨mem_univ _,hL⟩
  have hm : full L j ≤ maximumCount n j := le_sup (f := fun R : Square n => full R j) ht
  have ha : c-ε/2 ≤ (maximumCount n j:ℝ)/top n j :=
    (le_div_iff₀ (top_pos (hN.trans hn) hj)).mpr (hl.trans (Nat.cast_le.mpr hm))
  have hb : (maximumCount n j:ℝ)/top n j ≤ c+ε/2 := by
    obtain ⟨R,hR,hr⟩ := T.exists_max_image (fun R => full R j) ⟨L,ht⟩
    have hh : maximumCount n j ≤ full R j := Finset.sup_le hr
    exact (div_le_iff₀ (top_pos (hN.trans hn) hj)).mpr
      ((Nat.cast_le.mpr hh).trans (hu R (mem_filter.mp hR).2))
  rw [Real.dist_eq,sub_zero]
  change |(maximumCount n j:ℝ)/top n j - c| < ε
  rw [abs_lt]
  constructor <;> linarith

end

end PlexMaximum.Maximum
