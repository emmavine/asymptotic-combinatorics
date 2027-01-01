module

public import ArrayPermanents.Extrema.MarkMass

@[expose] public section

/-! Total mass of a prescribed mark with nearly simple label histograms. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d}

theorem two_more (hd : 3 ≤ d) (i : Fin d) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hh : 1 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hh
  exact ⟨j,k,(mem_erase.mp hj).1.symm,(mem_erase.mp hk).1.symm,hjk⟩

theorem needed_variation (ha : NearlyRegular a 1 D) (hik : i ≠ k) (hjk : j ≠ k)
    (y : G) (x : Cell d n) :
    ∑ t, |(fibre a j (needed a i j y (Function.update x k t)):ℝ)-1| ≤
      (1+D)*D := by
  let c := ∑ b ∈ ((univ.erase i).erase j).erase k, a b (x b)
  let e := (Equiv.addRight c).trans ((Equiv.neg G).trans (Equiv.addLeft (-y)))
  have he (t : Fin n) : needed a i j y (Function.update x k t) = e (a k t) := by
    have hk : k ∈ (univ.erase i).erase j :=
      mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,mem_univ _⟩⟩
    rw [needed,← add_sum_erase _ (fun b => a b (Function.update x k t b)) hk,
      Function.update_self]
    have hh : ∑ b ∈ ((univ.erase i).erase j).erase k, a b (Function.update x k t b) = c :=
      sum_congr rfl fun b hb => by rw [Function.update_of_ne (mem_erase.mp hb).1]
    rw [hh,sub_eq_add_neg]
    rfl
  let f := fun z => |(fibre a j z:ℝ)-1|
  simp only [he]
  rw [fibre_sum a k (fun z => f (e z))]
  refine le_trans (sum_le_sum (s:=univ) (g:=fun z => (1+D)*f (e z)) ?_) ?_
  · intro z _
    rw [nsmul_eq_mul]
    have hh := (abs_le.mp (ha.multiplicity k z)).2
    rw [Nat.cast_one] at hh
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [← mul_sum,e.sum_comp f]
    have hp : 0 ≤ D := (abs_nonneg _).trans (ha.multiplicity k y)
    exact mul_le_mul_of_nonneg_left (by simpa only [discrepancy,Nat.cast_one,f] using ha j)
      (by positivity)

theorem cells_card (d n : ℕ) : ((univ : Finset (Cell d n)).card : ℝ) = (n:ℝ)^d := by
  simp [Cell,Fintype.card_fun]

theorem mark_estimate (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : NearlyRegular a 1 D) (i : Fin d) (y : G) :
    |(∑ x ∈ marked a i y, toss w x) - 1| ≤ (1+D)*D/n := by
  obtain ⟨j,k,hij,hik,hjk⟩ := two_more hd i
  let f := fun x => (fibre a j (needed a i j y x):ℝ)-1
  have he : (∑ x ∈ marked a i y, toss w x) - 1 = (∑ x, f x)/(n:ℝ)^d := by
    rw [mark_mass hn hw a hij y,div_sub_one (by positivity)]
    simp [f,sum_sub_distrib,cells_card]
  have hh := sum_le_sum (s:=univ) fun x _ => needed_variation ha hik hjk y x
  rw [sum_const,nsmul_eq_mul,cells_card] at hh
  change (∑ x, ∑ t, |f (Function.update x k t)|) ≤ _ at hh
  rw [update_total (fun x => |f x|) k] at hh
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^d)]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  field_simp
  linarith

def InjectiveLabels (a : Labels d n G) : Prop := ∀ i, Function.Injective (a i)

theorem mark_le_one (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (i : Fin d) (y : G) :
    ∑ x ∈ marked a i y, toss w x ≤ 1 := by
  obtain ⟨j,_,hij,_⟩ := two_more hd i
  have he (z : G) : (fibre a j z:ℝ) ≤ 1 := by
    exact_mod_cast (show fibre a j z ≤ 1 from card_le_one.mpr (fun x hx y hy =>
      ha j ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)))
  rw [mark_mass hn hw a hij y,div_le_iff₀ (by positivity),one_mul]
  exact (sum_le_sum fun x _ => he _).trans_eq (by simp [cells_card])

end

end ArrayPermanents.Extrema
