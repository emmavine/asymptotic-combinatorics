module

public import NearTransversals.SingleTags

@[expose] public section

/-! One and two prescribed letters, and repetitions within a row of the common alphabet. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n : ℕ} {p : Box n → ℝ} {S : Places}

theorem one_hit (h : LineLaw p) (S : Places) (x : Fin n) :
    ∑ v, p v * flag (((),x) ∈ letters S v) ≤ 18/n := by
  have hh := sum_le_sum (s := univ) (fun i _ => h.one i x)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine le_trans (sum_le_sum fun v _ => ?_) (hh.trans_eq (by push_cast; ring))
  by_cases hv : ((),x) ∈ letters S v
  · obtain ⟨i,_,hi⟩ := mem_letters.mp hv
    have hu := single_le_sum (s := univ) (f := fun i => p v * flag (v i = x))
      (fun _ _ => mul_nonneg (h.nonneg v) (flag_nonneg _)) (mem_univ i)
    rw [flag_pos hv]
    rwa [flag_pos hi] at hu
  · rw [flag_neg hv,mul_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (h.nonneg v) (flag_nonneg _)

theorem two_hit (h : LineLaw p) (S : Places) {x y : Fin n} (hne : x ≠ y) :
    ∑ v, p v * flag (((),x) ∈ letters S v ∧ ((),y) ∈ letters S v) ≤ 36/(n:ℝ)^2 := by
  let f (i j : Fin 3) (v : Box n) := p v * flag (v i = x ∧ v j = y)
  have he (v : Box n) : p v * flag (((),x) ∈ letters S v ∧ ((),y) ∈ letters S v) ≤
      ∑ i, ∑ j ∈ univ.erase i, f i j v := by
    have hp (i j : Fin 3) : 0 ≤ f i j v := mul_nonneg (h.nonneg _) (flag_nonneg _)
    by_cases hv : ((),x) ∈ letters S v ∧ ((),y) ∈ letters S v
    · obtain ⟨i,_,hi⟩ := mem_letters.mp hv.1
      obtain ⟨j,_,hj⟩ := mem_letters.mp hv.2
      have hh : j ≠ i := by rintro rfl; exact hne (hi.symm.trans hj)
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ j ∈ univ.erase i, f i j v)
        (fun i _ => sum_nonneg fun j _ => hp i j) (mem_univ i))
      refine le_trans ?_ (single_le_sum (fun j _ => hp i j)
        (mem_erase.mpr ⟨hh,mem_univ j⟩))
      unfold f
      rw [flag_pos hv,flag_pos (And.intro hi hj)]
    · rw [flag_neg hv,mul_zero]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j
  refine (sum_le_sum (fun v _ => he v)).trans ?_
  rw [sum_comm]
  have hb (i : Fin 3) : (∑ v, ∑ j ∈ univ.erase i, f i j v) ≤ 2*(6/(n:ℝ)^2) := by
    rw [sum_comm]
    refine (sum_le_sum (fun j hj => h.two (mem_erase.mp hj).1.symm x y)).trans_eq ?_
    simp
  refine (sum_le_sum (fun i _ => hb i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem repeated_hit (h : LineLaw p) (S : Places) (x : Fin n) :
    ∑ v, p v * flag (Repeated S.card (letters S v)) * flag (((),x) ∈ letters S v) ≤
      6/(n:ℝ)^2 := by
  by_cases hs : 1 < S.card
  · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
    refine le_trans (sum_le_sum fun v _ => ?_) (h.two hij x x)
    have hp := mul_nonneg (h.nonneg v) (flag_nonneg (v i = x ∧ v j = x))
    by_cases hr : Repeated S.card (letters S v)
    · by_cases hx : ((),x) ∈ letters S v
      · have ht (t : Fin 3) (hv : t ∈ S) : v t = x :=
          congrArg Prod.snd ((card_le_one.mp hr.2.le) _ (mem_letters.mpr ⟨t,hv,rfl⟩) _ hx)
        rw [flag_pos hr,flag_pos hx,flag_pos (And.intro (ht i hi) (ht j hj)),mul_one]
      · rwa [flag_neg hx,mul_zero]
    · rwa [flag_neg hr,mul_zero,zero_mul]
  · have hh (v : Box n) : ¬Repeated S.card (letters S v) := fun hv => hs hv.1
    simp only [flag_neg (hh _),mul_zero,zero_mul,sum_const_zero]
    positivity

theorem repeated_total (h : LineLaw p) (hs : S.Nonempty) :
    ∑ v, p v * flag (Repeated S.card (letters S v)) ≤ 6/n := by
  have hh := sum_le_sum (s := univ) (fun x _ => repeated_hit h S x)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  refine le_trans (sum_le_sum fun v _ => ?_) (hh.trans_eq (by field_simp))
  obtain ⟨i,hi⟩ := hs
  have he : ((),v i) ∈ letters S v := mem_letters.mpr ⟨i,hi,rfl⟩
  have hp := mul_nonneg (h.nonneg v) (flag_nonneg (Repeated S.card (letters S v)))
  exact le_trans (le_of_eq (by rw [flag_pos he,mul_one]))
    (single_le_sum (s := univ) (f := fun x => p v * flag (Repeated S.card (letters S v)) *
      flag (((),x) ∈ letters S v)) (fun _ _ => mul_nonneg hp (flag_nonneg _)) (mem_univ (v i)))

end

end NearTransversals.OneBlock
