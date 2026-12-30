module

public import ArrayPermanents.Extrema.Histogram

@[expose] public section

/-! Second moments and support size of simple and double label models in dimension three. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights 3 n} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Labels 3 n G} {m : ℕ} {D : ℝ}

def supportSize (a : Labels 3 n G) : ℝ := ∑ x, if defect a x = 0 then (1:ℝ) else 0

def halfError (w : Weights 3 n) (a : Labels 3 n G) : ℝ :=
  ∑ x, if defect a x = 0 then (w x-1/2)^2 else 0

theorem support_eq (a : Labels 3 n G) :
    supportSize a = ∑ t, ∑ u, (fibre a 2 (-(a 0 t + a 1 u)):ℝ) := by
  rw [supportSize,NearTransversals.box_sum 0]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  have he (v : Fin n) : defect a (NearTransversals.put 0 t u v) = 0 ↔
      a 2 v = -(a 0 t + a 1 u) := by
    rw [defect,Fin.sum_univ_three,eq_neg_iff_add_eq_zero,add_comm]
    rfl
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,fibre]

theorem support_upper (ha : NearlyRegular a m D) :
    supportSize a ≤ (m:ℝ)*n^2 + n*((m+D)*D) := by
  have he (t : Fin n) : ∑ u, (fibre a 2 (-(a 0 t + a 1 u)):ℝ) ≤
      (m:ℝ)*n + (m+D)*D := by
    let f := fun y => |(fibre a 2 y:ℝ) - m|
    let e := (Equiv.addLeft (a 0 t)).trans (Equiv.neg G)
    have hh : ∑ u, f (e (a 1 u)) ≤ (m+D)*D := by
      rw [fibre_sum a 1 (fun y => f (e y))]
      calc
        _ ≤ ∑ y, (m+D)*f (e y) := by
          refine sum_le_sum fun y _ => ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by linarith [(abs_le.mp (ha.multiplicity 1 y)).2]) (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_sum,e.sum_comp f]
          have hp : 0 ≤ D := (abs_nonneg _).trans (ha.multiplicity 1 0)
          exact mul_le_mul_of_nonneg_left (ha 2) (by positivity)
    have ht (u : Fin n) : (fibre a 2 (-(a 0 t + a 1 u)):ℝ) ≤ (m:ℝ)+ f (e (a 1 u)) := by
      exact sub_le_iff_le_add'.mp (le_abs_self _)
    refine (sum_le_sum (s:=univ) (fun u _ => ht u)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)]
    exact add_le_add le_rfl hh
  rw [support_eq]
  refine (sum_le_sum (s:=univ) (fun t _ => he t)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem density_lower_raw (hn : 0 < n) (hw : Polystochastic w) (ha : NearlyRegular a m D)
    (hb : cost w a ≤ D) :
    2*(m:ℝ)*((n:ℝ)^2-D*n) ≤
      (m:ℝ)^2 * (∑ x, w x ^ 2) + ((m:ℝ)*n^2 + n*((m+D)*D)) := by
  have hh (x : Cell 3 n) :
      2*(m:ℝ)*(w x - outside a x * w x) ≤
        (m:ℝ)^2 * w x ^ 2 + (if defect a x = 0 then (1:ℝ) else 0) := by
    by_cases h : defect a x = 0
    · simp [outside,h]
      nlinarith [sq_nonneg ((m:ℝ)*w x-1)]
    simp [outside,h]
    positivity
  have h := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [← mul_sum,sum_sub_distrib,hw.mass (by decide) hn,sum_add_distrib,← mul_sum] at h
  have he : leakage w a ≤ D*n := by
    simpa [cost] using (div_le_iff₀ (by positivity : 0 < (n:ℝ)^(3-2))).mp hb
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (by positivity)).trans
    (h.trans (add_le_add le_rfl (support_upper ha)))

theorem density_lower (hn : 0 < n) (hw : Polystochastic w) (ha : NearlyRegular a m D)
    (hb : cost w a ≤ D) (hm : m = 1 ∨ m = 2) (hD : 0 ≤ D) :
    1/(m:ℝ) - (6*D+D^2)/n ≤ density w := by
  have h := density_lower_raw hn hw ha hb
  have hp := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) hD
  have hq := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) (sq_nonneg D)
  rcases hm with rfl | rfl <;> norm_num [density] at h ⊢ <;> field_simp <;> linarith

theorem support_double (ha : Regular a 2) : supportSize a = 2*(n:ℝ)^2 := by
  rw [support_eq]
  simp [ha 2]
  ring

theorem half_bounds (hn : 0 < n) (hw : Polystochastic w) (ha : Regular a 2) :
    1/2 + halfError w a/(n:ℝ)^2 - cost w a / n ≤ density w ∧
    density w ≤ 1/2 + halfError w a/(n:ℝ)^2 := by
  have he (x : Cell 3 n) :
      w x ^ 2 = (if defect a x = 0 then (w x-1/2)^2 else 0) +
        outside a x * w x ^ 2 + (w x-outside a x*w x) -
          (if defect a x = 0 then (1:ℝ) else 0) / 4 := by
    by_cases hx : defect a x = 0 <;> simp [hx,outside]
    ring
  have hh := sum_congr (s₁:=univ) rfl (fun x _ => he x)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,hw.mass (by decide) hn] at hh
  have hp : 0 ≤ ∑ x, outside a x * w x ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (outside_nonneg _ _) (sq_nonneg _)
  have hu : ∑ x, outside a x * w x ^ 2 ≤ leakage w a :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (hw.nonneg x) (hw.le_one (by decide) x) (by decide)) (outside_nonneg _ _)
  change ∑ x, w x ^ 2 = halfError w a + (∑ x, outside a x * w x ^ 2) +
    ((n:ℝ)^2 - leakage w a) - supportSize a / 4 at hh
  rw [support_double ha] at hh
  norm_num [density,cost]
  constructor <;> field_simp <;> linarith

end

end ArrayPermanents.Extrema
