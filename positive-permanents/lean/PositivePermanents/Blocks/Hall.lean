module

public import PositivePermanents.Blocks.Progress
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-! Rounding small errors via Hall's theorem on all letters and all labelled places. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n m : ℕ} {T : Coord d n → Finset G} {f : Coord d n → G → ℝ}

/-- The allowable labels and a fractional assignment with small errors in all classes. -/
structure Fractional (T : Coord d n → Finset G) (f : Coord d n → G → ℝ) : Prop where
  sample : ∀ v, Sampling univ (f v)
  supported : ∀ v y, y ∉ T v → f v y = 0
  flat : ∀ i y, |(∑ t, f (i,t) y) - (n:ℝ)/Fintype.card G| < 1 / (Fintype.card G:ℝ)

theorem integer_round {x q : ℕ} (hq : 0 < q)
    (h : |(x:ℝ) - (n:ℝ)/q| < 1 / (q:ℝ)) : n = q*x := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_cancel_right₀ (x:ℝ) hp.ne',← sub_div,abs_div,abs_of_pos hp,
    div_lt_div_iff_of_pos_right hp] at h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have ha : x*q < n+1 := by exact_mod_cast (show (x:ℝ)*q < n+1 by linarith)
  have hb : n < x*q+1 := by exact_mod_cast (show (n:ℝ) < x*q+1 by linarith)
  rw [Nat.mul_comm q]
  omega

namespace Fractional

variable (h : Fractional T f)
include h

theorem rigid_value (v : Coord d n) (y : G)
    (hy : y ∈ T v → (T v).card ≤ 1) :
    f v y = if y ∈ T v then 1 else 0 := by
  split
  · rename_i he
    have hu := hy he
    refine (sum_eq_single_of_mem y (mem_univ _) ?_).symm.trans (h.sample v).total
    intro z _ hz
    exact h.supported v z (fun hh => hz (card_le_one.mp hu z hh y he))
  exact h.supported _ _ (by assumption)

theorem covers (hn : ¬ Fintype.card G ∣ n) (i : Fin d) (y : G) :
    ∃ t, y ∈ T (i,t) ∧ 1 < (T (i,t)).card := by
  by_contra! hb
  have he (t : Fin n) : f (i,t) y = if y ∈ T (i,t) then 1 else 0 :=
    h.rigid_value _ _ (hb t)
  have hl := h.flat i y
  simp only [he,sum_boole] at hl
  exact hn ⟨_,integer_round Fintype.card_pos hl⟩

theorem divisible (hd : 3 ≤ d) (hc : 2 + (∑ v, flex (T v)) ≤ 2*Fintype.card G) :
    Fintype.card G ∣ n := by
  by_contra hn
  have hl (i : Fin d) : Fintype.card G ≤ ∑ t, flex (T (i,t)) := by
    let U (t : Fin n) := if 1 < (T (i,t)).card then T (i,t) else ∅
    have hs : (univ : Finset G) ⊆ univ.biUnion U := by
      intro y _
      obtain ⟨t,ht,ht'⟩ := h.covers hn i y
      exact mem_biUnion.mpr ⟨t,mem_univ _,by simpa [U,ht'] using ht⟩
    rw [← card_univ]
    refine (card_le_card hs).trans ((card_biUnion_le).trans ?_)
    exact sum_le_sum fun t _ => by unfold U flex; split <;> simp
  rw [Fintype.sum_prod_type] at hc
  have hs := sum_le_sum (s:=univ) (fun i _ => hl i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have hm := Nat.mul_le_mul_right (Fintype.card G) hd
  omega

theorem subset_sum_le (i : Fin d) (W : Finset (Fin n)) :
    (W.card:ℝ) ≤ ∑ y ∈ W.biUnion (fun t => T (i,t)), ∑ t, f (i,t) y := by
  let U := W.biUnion (fun t => T (i,t))
  have he (t : Fin n) (ht : t ∈ W) : ∑ y ∈ U, f (i,t) y = 1 := by
    refine (sum_subset (subset_univ U) ?_).trans (h.sample (i,t)).total
    intro y _ hy
    exact h.supported _ _ (fun h' => hy (mem_biUnion.mpr ⟨t,ht,h'⟩))
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun t _ _ => sum_nonneg fun y _ => prob_nonneg (h.sample (i,t)) y))
  exact le_of_eq ((sum_congr rfl he).trans (by simp)).symm

theorem subset_sum_lt (hm : n = Fintype.card G * m) (i : Fin d) (U : Finset G) :
    (∑ y ∈ U, ∑ t, f (i,t) y) < (U.card:ℝ)*m + 1 := by
  have hp : (n:ℝ)/Fintype.card G = m := by
    rw [hm,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  have he (y : G) (_ : y ∈ (univ : Finset G)) :
      (if y ∈ U then (∑ t, f (i,t) y) - (m:ℝ) else 0) < 1 / (Fintype.card G:ℝ) := by
    split
    · rw [← hp]; exact (abs_lt.mp (h.flat i y)).2
    positivity
  have hu := sum_lt_sum_of_nonempty univ_nonempty he
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)] at hu
  linarith

theorem hall (hm : n = Fintype.card G * m) (i : Fin d) :
    ∃ e : Fin n ≃ (G × Fin m), ∀ t, (e t).1 ∈ T (i,t) := by
  let N (t : Fin n) := T (i,t) ×ˢ (univ : Finset (Fin m))
  have he (W : Finset (Fin n)) : W.card ≤ (W.biUnion N).card := by
    let U := W.biUnion (fun t => T (i,t))
    have hu : W.biUnion N = U ×ˢ (univ : Finset (Fin m)) := by
      ext z
      simp [N,U]
    rw [hu,card_product,card_univ,Fintype.card_fin]
    have hl := (h.subset_sum_le i W).trans_lt (h.subset_sum_lt hm i U)
    exact Nat.le_of_lt_succ (by exact_mod_cast hl)
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp he
  have hb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg,by simp [Fintype.card_prod,hm]⟩
  exact ⟨Equiv.ofBijective g hb,fun t => (mem_product.mp (hg' t)).1⟩

theorem zero_sum (hd : 3 ≤ d) (hc : 2 + (∑ v, flex (T v)) ≤ 2*Fintype.card G)
    (hp : ∀ m : ℕ, n = Fintype.card G * m → Even d ∨ Odd (Fintype.card G) ∨ Even m) :
    ∃ b : Labels d n G, (∀ i t, b i t ∈ T (i,t)) ∧ balance b = 0 := by
  obtain ⟨m,hm⟩ := h.divisible hd hc
  choose e he using h.hall hm
  let b : Labels d n G := fun i t => (e i t).1
  refine ⟨b,he,?_⟩
  have hs (i : Fin d) : ∑ t, b i t = m • ∑ y : G, y := by
    refine (Equiv.sum_comp (e i) Prod.fst).trans ?_
    rw [Fintype.sum_prod_type,sum_comm]
    change (∑ _y : Fin m, ∑ x : G, x) = _
    rw [sum_const,card_univ,Fintype.card_fin]
  unfold balance
  simp only [hs,sum_const,card_univ,Fintype.card_fin]
  rcases hp m hm with hd' | hq | hm'
  · rw [smul_comm,PerfectCovers.Groups.even_multiple hd',smul_zero]
  · rw [PerfectCovers.Groups.odd_total hq,smul_zero,smul_zero]
  rw [PerfectCovers.Groups.even_multiple hm',smul_zero]

end Fractional

end

end PositivePermanents.Blocks
