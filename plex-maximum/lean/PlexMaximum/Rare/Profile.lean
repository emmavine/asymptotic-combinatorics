module

public import PlexMaximum.Rare.Statement
public import PlexMaximum.Edits.Groups
public import PerfectCovers.Groups.Orders

@[expose] public section

/-! The diagonal block count is three times the shifted block count. -/

namespace PlexMaximum.Rare

open NearTransversals Finset
open scoped Classical
open LatinPlexes (plexes degree label)

noncomputable section

variable {q : ℕ} [NeZero q] {a : Fin (3*q) ≃ Letter q}
  {T : Finset (LatinPlexes.Cell (3*q))}

theorem twist_label (a : Fin (3*q) ≃ Letter q) (i j : Fin (3*q)) :
    a (twist a i j) =
      ((a i).1 + (a j).1 + if (a i).2 = 0 ∧ (a j).2 = 0 then 1 else 0,
        (a i).2 + (a j).2) := a.apply_symm_apply _

theorem twist_latin (a : Fin (3*q) ≃ Letter q) : IsLatin (twist a) := by
  constructor
  · intro i
    apply Finite.injective_iff_bijective.mp
    intro x y he
    have hz := congrArg a he
    rw [twist_label,twist_label,Prod.mk.injEq] at hz
    have hl := add_left_cancel hz.2
    rw [hl] at hz
    exact a.injective (Prod.ext (add_left_cancel (add_right_cancel hz.1)) hl)
  · intro i
    apply Finite.injective_iff_bijective.mp
    intro x y he
    have hz := congrArg a he
    change a (twist a x i) = a (twist a y i) at hz
    rw [twist_label,twist_label,Prod.mk.injEq] at hz
    have hl := add_right_cancel hz.2
    rw [hl] at hz
    exact a.injective (Prod.ext (add_right_cancel (add_right_cancel hz.1)) hl)

def shifted (a : Fin (3*q) ≃ Letter q) (T : Finset (LatinPlexes.Cell (3*q))) : ℕ :=
  (T.filter fun e => (a e.1).2 = 0 ∧ (a e.2).2 = 0).card

theorem shifted_divisible (h : T ∈ plexes (twist a) 2 (2*(3*q))) :
    q ∣ shifted a T := by
  have hh := Edits.sum_defect a a a h
  have ht : (∑ i, a i) = ∑ x : Letter q, x := a.sum_comp id
  rw [ht,PerfectCovers.Groups.total_twice] at hh
  have hx : (shifted a T : ZMod q) =
      ∑ e ∈ T, (if (a e.1).2 = 0 ∧ (a e.2).2 = 0 then (1:ZMod q) else 0) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have he : (∑ e ∈ T, PerfectCovers.Groups.defect a a a (twist a) e).1 =
      -(shifted a T : ZMod q) := by
    rw [hx,Prod.fst_sum,← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    unfold PerfectCovers.Groups.defect
    rw [twist_label]
    simp
  rw [hh,Prod.fst_zero,eq_comm,neg_eq_zero] at he
  exact (ZMod.natCast_eq_zero_iff _ _).mp he

theorem count_zero (h : T ∈ plexes (twist a) 2 (2*(3*q))) (i : Fin 3) :
    (∑ e ∈ T, if (a (label (twist a) i e)).2 = 0 then 1 else 0) = 2*q := by
  let f : Letter q → ℕ := fun x => if x.2 = 0 then 1 else 0
  have ht : ∑ x, f (a x) = q := by
    rw [a.sum_comp f,Fintype.sum_prod_type]
    simp [f,ZMod.card]
  change ∑ e ∈ T, (f ∘ a) (label (twist a) i e) = _
  rw [← sum_fiberwise' T (label (twist a) i) (f ∘ a),show 2*q = 2 * ∑ x, f (a x) by rw [ht],mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const,nsmul_eq_mul]
  change degree (twist a) T i x * f (a x) = _
  rw [LatinPlexes.Upper.tight.mp h]

/-- The four lines through the origin partition the eight nonzero points. -/
theorem four_lines : ∀ x y : ZMod 3,
    (if x = y then 1 else 0) + (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) +
      (if x+y = 0 then 1 else 0) = 1 + 3 * (if x = 0 ∧ y = 0 then 1 else 0) := by
  decide

theorem three_times (h : T ∈ plexes (twist a) 2 (2*(3*q))) :
    hit a T = 3 * shifted a T := by
  have hr := count_zero h 0
  have hc := count_zero h 1
  have hs := count_zero h 2
  change (∑ e ∈ T, if (a e.1).2 = 0 then 1 else 0) = 2*q at hr
  change (∑ e ∈ T, if (a e.2).2 = 0 then 1 else 0) = 2*q at hc
  change (∑ e ∈ T, if (a (twist a e.1 e.2)).2 = 0 then 1 else 0) = 2*q at hs
  simp only [twist_label] at hs
  have hh := sum_congr (show T = T from rfl) (fun e _ => four_lines (a e.1).2 (a e.2).2)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hr,hc,hs,sum_add_distrib,
    ← mul_sum,← sum_filter,← sum_filter] at hh
  have ht := (mem_powersetCard.mp (mem_filter.mp h).1).2
  simp only [sum_const,smul_eq_mul,mul_one,ht] at hh
  unfold hit shifted
  omega

theorem profile : Profile := by
  intro q hq a
  refine ⟨twist_latin a,fun T h => ?_⟩
  rw [three_times h]
  rcases Nat.eq_zero_or_pos (shifted a T) with hz|hz
  · simp [hz]
  exact Or.inr (Nat.mul_le_mul_left _ (Nat.le_of_dvd hz (shifted_divisible h)))

end

end PlexMaximum.Rare
