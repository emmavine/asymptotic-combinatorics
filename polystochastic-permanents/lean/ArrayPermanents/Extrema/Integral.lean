module

public import ArrayPermanents.Triples.Transfer
public import PerfectCovers.Main

@[expose] public section

/-! Identification of integral polystochastic arrays with Latin squares. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open NearTransversals (Square IsLatin raw graph graph_permanent graph_polystochastic count)
open PerfectCovers (maximumCount latinTop)

theorem one_choice (f : Fin n → ℝ) (hf : ∀ t, f t = 0 ∨ f t = 1)
    (hs : ∑ t, f t = 1) : ∃ t, ∀ u, f u = if t = u then 1 else 0 := by
  have he (t : Fin n) : f t = if f t = 1 then 1 else 0 := by
    rcases hf t with h | h <;> simp [h]
  have hc : ((univ.filter fun t => f t = 1).card : ℝ) = 1 := by
    calc
      _ = ∑ t, if f t = 1 then (1:ℝ) else 0 := by rw [← sum_filter]; simp
      _ = _ := (sum_congr rfl fun t _ => (he t).symm).trans hs
  obtain ⟨t,ht⟩ := card_eq_one.mp (show (univ.filter fun t => f t = 1).card = 1 by
    exact_mod_cast hc)
  refine ⟨t,fun u => ?_⟩
  have h : f u = 1 ↔ t = u := by
    simpa [eq_comm] using (show u ∈ univ.filter (fun t => f t = 1) ↔ u ∈ ({t} : Finset _)
      by rw [ht])
  rw [he u,if_congr h rfl rfl]

theorem latin_of_graph {L : Square n} (h : NearTransversals.Polystochastic (graph L)) :
    IsLatin L := by
  have hs (g : Fin n → Fin n) (hg : ∀ z, ∑ t, (if g t = z then (1:ℝ) else 0) = 1) :
      Function.Bijective g := by
    suffices h : Function.Surjective g from ⟨Finite.injective_iff_surjective.mpr h,h⟩
    intro z
    by_contra hb
    push Not at hb
    have hh := hg z
    simp [hb] at hh
  exact ⟨fun i => hs _ (h.column i),fun j => hs _ (h.row j)⟩

theorem integral_iff (w : Weights 3 n) :
    Polystochastic w ∧ Integral w ↔ ∃ L : Square n, IsLatin L ∧ w = raw (graph L) := by
  constructor
  · rintro ⟨hw,hi⟩
    have hu := raw_valid.mp (show Polystochastic (raw (uncurry3 w)) by simpa using hw)
    have hc (i j : Fin n) := one_choice (uncurry3 w i j)
      (fun t => hi _) (hu.symbol i j)
    choose L hL using hc
    have he : uncurry3 w = graph L := by funext i j t; exact hL i j t
    rw [he] at hu
    exact ⟨L,latin_of_graph hu,by rw [← he,raw_uncurry3]⟩
  · rintro ⟨L,hL,rfl⟩
    refine ⟨raw_valid.mpr (graph_polystochastic hL),fun x => ?_⟩
    unfold raw graph
    split <;> simp

theorem scale_pos (d : ℕ) (hn : 0 < n) : 0 < scale d n := by
  have hp := Nat.factorial_pos n
  unfold scale
  positivity

theorem scale_latin (hn : 0 < n) :
    latinTop n = scale 3 n * Real.exp (-(1:ℝ)/2) := by
  simp only [latinTop,scale,NearTransversals.latinFactor,NearTransversals.falling,
    Nat.descFactorial_self]
  have hp : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  norm_num
  field_simp

theorem graph_value (L : Square n) : value (raw (graph L)) = (count L n:ℝ) / scale 3 n := by
  rw [value,raw_permanent,graph_permanent]

def IntegralBest (v : Weights 3 n) : Prop :=
  Polystochastic v ∧ Integral v ∧
    ∀ u : Weights 3 n, Polystochastic u → Integral u → value u ≤ value v

theorem integral_best (hn : 0 < n) (hex : ∃ L : Square n, IsLatin L) :
    ∃ v : Weights 3 n, IntegralBest v ∧
      value v = (maximumCount n:ℝ) / latinTop n * Real.exp (-(1:ℝ)/2) := by
  let T := univ.filter (fun L : Square n => IsLatin L)
  obtain ⟨R,hR⟩ := hex
  obtain ⟨L,hL,hm⟩ := T.exists_max_image (fun M => count M n)
    ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩⟩
  have hc : maximumCount n = count L n :=
    le_antisymm (Finset.sup_le hm) (le_sup (f := fun M => count M n) hL)
  obtain ⟨hw,hi⟩ := (integral_iff (raw (graph L))).mpr ⟨L,(mem_filter.mp hL).2,rfl⟩
  refine ⟨raw (graph L),⟨hw,hi,?_⟩,?_⟩
  · intro u hu hi'
    obtain ⟨M,hM,rfl⟩ := (integral_iff u).mp ⟨hu,hi'⟩
    rw [graph_value,graph_value]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hm M (mem_filter.mpr ⟨mem_univ _,hM⟩))) (scale_pos 3 hn).le
  · rw [graph_value,hc,scale_latin hn]
    have hp := scale_pos 3 hn
    field_simp

end

end ArrayPermanents.Extrema
