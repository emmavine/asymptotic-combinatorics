module

public import ArrayPermanents.Extrema.Pool
public import ArrayPermanents.Extrema.Trials
public import ArrayPermanents.Extrema.Characters
public import PerfectCovers.Labels.Decode
public import PerfectCovers.Labels.Shift

@[expose] public section

/-! Decoding each part and correcting a common shift. Uses the finite Fourier decoding of PerfectCovers.Labels. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {u : Point d n} {A B : Finset (Point d n)} {C M : ℝ}
  {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {a : Labels d n G}

def shift (a : Labels d n G) (j : Fin d) (t : G) : Labels d n G :=
  fun i x => if i = j then a i x - t else a i x

theorem shift_defect (a : Labels d n G) (j : Fin d) (t : G) (x : Cell d n) :
    defect (shift a j t) x = defect a x - t := by
  have he (i : Fin d) : shift a j t i (x i) = a i (x i) - (if i = j then t else 0) := by
    by_cases h : i = j <;> simp [shift,h]
  simp [defect,he,sum_sub_distrib]

theorem shift_rays (j : Fin d) (t : G) (χ : AddChar G ℂ) (h : Rays M u (phase a χ)) :
    Rays M u (phase (shift a j t) χ) := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  by_cases hi : i = j
  · refine ⟨c*χ t,by rw [norm_mul,hc,χ.norm_apply,one_mul],?_⟩
    have hz (x : Fin n) : t + shift a j t i x = a i x := by simp [shift,hi,add_comm t]
    simpa only [phase,mul_assoc,← χ.map_add_eq_mul,hz] using he
  exact ⟨c,hc,by simpa [phase,shift,hi] using he⟩

theorem product_error {v : Point d n} (hu : flat u) (hv : flat v)
    (x : Cell d n) : ‖monomial u x - monomial v x‖^2 ≤
      d * ∑ i, ‖u (i,x i) - v (i,x i)‖^2 := by
  let f := fun i => ‖u (i,x i) - v (i,x i)‖
  have he := telescope univ (fun i => u (i,x i)) (fun i => v (i,x i))
    (show (1:ℝ) ≤ 1 from le_rfl) (fun _ => (hu _).le) (fun _ => (hv _).le)
  rw [one_pow,one_mul] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (by simpa only [f,one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f)

theorem scalar_error (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (hc : 1 ≤ C)
    (χ : AddChar G ℂ) (hu : faithful (tilt w C) M u) (hr : Rays (34*M) u (phase a χ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ x, toss w x * ‖c * χ (defect a x) - 1‖^2 ≤
      2*((d:ℝ)^2*(34*M)+M) := by
  choose b hb he using hr
  let v : Point d n := fun p => b p.1 * phase a χ p
  have hv : flat v := by
    intro p
    unfold v
    rw [norm_mul,hb,phase_flat,one_mul]
  have hE (i : Fin d) : ∑ x, toss w x * ‖u (i,x i)-v (i,x i)‖^2 ≤ 34*M :=
    (toss_coordinate hd hn hw i (fun t => ‖u (i,t)-v (i,t)‖^2)).trans_le (he i)
  have he' : ∑ x, toss w x * ‖monomial u x - monomial v x‖^2 ≤ (d:ℝ)^2*(34*M) := by
    refine le_trans (sum_le_sum (s:=univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (product_error hu.1 hv x) (toss_nonneg hw x))) ?_
    have heq (x : Cell d n) : toss w x * ((d:ℝ) * ∑ i, ‖u (i,x i) - v (i,x i)‖^2) =
        d * ∑ i, toss w x * ‖u (i,x i) - v (i,x i)‖^2 := by rw [← mul_sum,mul_left_comm]
    rw [sum_congr rfl fun x _ => heq x,← mul_sum]
    rw [sum_comm,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => hE i).trans_eq (by simp))
      (Nat.cast_nonneg _)
  have hs : ∑ x, toss w x * ‖monomial u x - 1‖^2 ≤ M := by
    refine le_trans (sum_le_sum fun x _ => ?_) hu.2
    have ht : toss w x ≤ |tilt w C x| := by
      exact (le_mul_of_one_le_left (toss_nonneg hw x) hc).trans
        ((by rw [toss,tilt,mul_assoc] : C*toss w x = tilt w C x).le.trans (le_abs_self _))
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  refine ⟨∏ i, b i,by simp [norm_prod,hb],?_⟩
  have heq (x : Cell d n) : (∏ i, b i)*χ (defect a x) = monomial v x := by
    simp only [monomial,v,prod_mul_distrib,phase_defect]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add he' hs) (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [heq,← mul_add,mul_left_comm,norm_sub_rev (monomial u x) (monomial v x)]
  exact mul_le_mul_of_nonneg_left (square_split _ _ _) (toss_nonneg hw x)

end

end ArrayPermanents.Extrema
