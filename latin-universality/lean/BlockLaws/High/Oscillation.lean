module

public import BlockLaws.High.Active

@[expose] public section

/-!
# Changing one column colour

The quadratic estimate near zero and the global bound by two are both
needed. We sum the two estimates with the same local weight, so the
capped scale appears in the oscillation as well as in the mean.
-/

namespace BlockLaws.High

open Finset Real

noncomputable section

variable {n D i j l : ℕ} {u L : ℝ} {A : Array3 n D} {T : Pair D i j → ℝ}
    {S : Finset (Fin n)} {Y U : Paint n j}

def spread (A : Array3 n D) (S : Finset (Fin n)) (y z : Fin n) : ℝ :=
  ∑ x ∈ S, weight (A x y z)

theorem spread_nn (A : Array3 n D) (S : Finset (Fin n)) (y z : Fin n) :
    0 ≤ spread A S y z := sum_nonneg fun _ _ => weight_nn _

theorem spread_columns (hA : Bounded A L) (S : Finset (Fin n)) (z : Fin n) :
    ∑ y, spread A S y z ≤ (S.card:ℝ) * L := by
  unfold spread
  rw [sum_comm]
  exact (sum_le_sum (fun x _ => hA.2.1 x z)).trans_eq (by simp)

theorem spread_symbols (hA : Bounded A L) (S : Finset (Fin n)) (y : Fin n) :
    ∑ z, spread A S y z ≤ (S.card:ℝ) * L := by
  unfold spread
  rw [sum_comm]
  exact (sum_le_sum (fun x _ => hA.2.2 x y)).trans_eq (by simp)

theorem phase_abs (hu : 0 < u) (hT : ∀ e, |T e| ≤ u) (v : Mark D)
    (a : Colour i) (b : Colour j) :
    |markPhase v (fun d => T0 T d a b)| ≤ u * weight v := by
  have he (d : Fin D) : |T0 T d a b| ≤ u := by
    cases a <;> cases b <;> first | exact hT _ | simpa [T0] using hu.le
  unfold markPhase weight
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro d _
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (he d) (abs_nonneg _)

theorem entry_abs (hu : 0 < u) (hT : ∀ e, |T e| ≤ u) (v : Mark D)
    (r : Colour i × Colour i) (c : Colour j) :
    |entry v T r c| ≤ 2*u * weight v := by
  unfold entry
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (phase_abs hu hT v r.1 c) (phase_abs hu hT v r.2 c)).trans_eq
    (by ring)

theorem column_abs (hu : 0 < u) (hT : ∀ e, |T e| ≤ u)
    (A : Array3 n D) (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n) (c : Colour j) :
    |column A T S R z y c| ≤ 2*u * spread A S y z := by
  unfold column spread
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => entry_abs hu hT _ _ _)

theorem drift_abs (hu : 0 < u) (hT : ∀ e, |T e| ≤ u) (hA : Bounded A L)
    (S : Finset (Fin n)) (R : Pairing n i) (z : Fin n) (Y : Paint n j) :
    |drift A T S R z Y| ≤ 2*u * (S.card * L) := by
  unfold drift
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun y _ => column_abs hu hT A S R z y (Y y)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (spread_columns hA S z) (by positivity)

theorem drift_diff (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n)
    (he : ∀ w, w ≠ y → Y w = U w) :
    drift A T S R z Y - drift A T S R z U =
      column A T S R z y (Y y) - column A T S R z y (U y) := by
  unfold drift
  rw [← sum_sub_distrib,sum_eq_single_of_mem y (mem_univ _)]
  intro w _ hw
  rw [he w hw,sub_self]

theorem cosine_local {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) (hd : |x-y| ≤ b) :
    |cos x - cos y| ≤ a * b := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hx
  have hs : |sin ((x+y)/2)| ≤ a := by
    apply abs_sin_le_abs.trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le x y]
  have hs' : |sin ((x-y)/2)| ≤ b / 2 := by
    apply abs_sin_le_abs.trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2 * a * (b / 2) := by gcongr
    _ = _ := by ring

theorem cosine_fine (hu : 0 < u) (hT : ∀ e, |T e| ≤ u) (hA : Bounded A L)
    (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n)
    (he : ∀ w, w ≠ y → Y w = U w) :
    |cos (drift A T S R z Y) - cos (drift A T S R z U)| ≤
      8 * L * ((S.card:ℝ) * u^2) * spread A S y z := by
  have hd : |drift A T S R z Y - drift A T S R z U| ≤ 4*u * spread A S y z := by
    rw [drift_diff A T S R z y he]
    exact (abs_sub _ _).trans ((add_le_add (column_abs hu hT A S R z y _)
      (column_abs hu hT A S R z y _)).trans_eq (by ring))
  exact (cosine_local (drift_abs hu hT hA S R z Y) (drift_abs hu hT hA S R z U)
    hd).trans_eq (by ring)

theorem cosine_coarse (A : Array3 n D) (T : Pair D i j → ℝ)
    (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n)
    (he : ∀ w, w ≠ y → Y w = U w) :
    |cos (drift A T S R z Y) - cos (drift A T S R z U)| ≤ 2 * spread A S y z := by
  by_cases hn : ∀ x ∈ S, A x y z = 0
  · have hc (c : Colour j) : column A T S R z y c = 0 := by
      exact sum_eq_zero fun x hx => by rw [hn x hx,entry_zero]
    have hd := drift_diff A T S R z y he
    rw [hc,hc,sub_self,sub_eq_zero] at hd
    rw [hd,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (spread_nn _ _ _ _)
  · push Not at hn
    obtain ⟨x,hx,hx'⟩ := hn
    have hg : 1 ≤ spread A S y z := (unit_weight hx').trans
      (single_le_sum (f := fun x => weight (A x y z)) (fun _ _ => weight_nn _) hx)
    exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans
      (by linarith))

theorem cosine_change (hL : 1 ≤ L) (hu : 0 < u) (hT : ∀ e, |T e| ≤ u)
    (hA : Bounded A L) (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n)
    (he : ∀ w, w ≠ y → Y w = U w) :
    |cos (drift A T S R z Y) - cos (drift A T S R z U)| ≤
      8 * L * scaleLoss S.card u * spread A S y z := by
  unfold scaleLoss
  rcases le_total 1 ((S.card:ℝ)*u^2) with h | h
  · rw [min_eq_left h,mul_one]
    exact (cosine_coarse A T S R z y he).trans
      (mul_le_mul_of_nonneg_right (by linarith) (spread_nn _ _ _ _))
  · rw [min_eq_right h]
    exact cosine_fine hu hT hA S R z y he

theorem coupled_change (hL : 1 ≤ L) (hu : 0 < u) (hT : ∀ e, |T e| ≤ u)
    (hA : Bounded A L) (hs : S.card = l) (R : Pairing n i) (y : Fin n)
    (he : ∀ w, w ≠ y → Y w = U w) :
    |coupledLoss A T S R Y - coupledLoss A T S R U| ≤ change L * l * scaleLoss l u := by
  unfold coupledLoss
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, 8 * L * scaleLoss S.card u * spread A S y z := by
      apply sum_le_sum
      intro z _
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact cosine_change hL hu hT hA S R z y he
    _ ≤ 8 * L * scaleLoss S.card u * (S.card * L) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left (spread_symbols hA S y)
      unfold scaleLoss
      positivity
    _ = _ := by rw [hs,change]; ring

end
end BlockLaws.High
