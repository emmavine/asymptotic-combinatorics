module

public import SteinerMaxima.Kernels.Flags

@[expose] public section

/-! The cost of forbidden letters and ties in each of the three row lengths. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem flagged (H : Site n) {f : Fin n → ℝ} {M : ℝ} (hf : ∀ i, f i ≤ M) :
    ∑ i, f i * flag H i ≤ M * H.card := by
  rw [← flag_sum,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf i) (flag_pos _ _)

theorem cost2 (ht : Envelope t) (H : Site n) (x : Fin n) :
    ∑ y, ‖two t x y‖ * bad H y none ≤ (1001/(n:ℝ))*H.card := by
  simp only [bad_one]
  exact flagged H (ht.two x)

theorem cost3 (hn : 0 < n) (ht : Envelope t) (hc : Centered u t) (H : Site n) (x : Fin n) :
    ∑ y, ∑ z, ‖three t x y z‖ * bad H y (some (z,none)) ≤
      2 * ((1001/(n:ℝ))*H.card) + 1001/(n:ℝ) := by
  let f (y z : Fin n) := ‖three t x y z‖
  have ha : ∑ y, ∑ z, f y z * flag H y ≤ (1001/(n:ℝ))*H.card := by
    simp only [← sum_mul]
    exact flagged H (ht.three x)
  have hb : ∑ y, ∑ z, f y z * flag H z ≤ (1001/(n:ℝ))*H.card := by
    rw [sum_comm]
    apply le_trans _ ha
    exact le_of_eq (sum_congr rfl fun z _ => sum_congr rfl fun y _ => by
      unfold f
      rw [hc.sym3.tail x y z])
  have hd : ∑ y, ∑ z, f y z * tie y z ≤ 1001/(n:ℝ) := by
    simp only [tie_sum]
    simpa only [pow_one] using flat_bound hn 1 (ht.repeated3 x)
  have he := sum_le_sum (s := univ) (fun y _ => sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (bad_two H y z) (norm_nonneg (three t x y z)))
  apply he.trans
  simp only [mul_add,sum_add_distrib]
  unfold f at ha hb hd
  linarith

theorem cost4 (hn : 0 < n) (ht : Envelope t) (hc : Centered u t) (H : Site n) (x : Fin n) :
    ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * bad H y (some (z,some w)) ≤
      3 * ((1001/(n:ℝ))*H.card) + 3 * (1001/(n:ℝ)) := by
  let f (y z w : Fin n) := ‖four t x y z w‖
  have hs (y z w) : f y z w = f z y w := by unfold f; rw [(hc.sym4.tail x).swap y z]
  have hs' (y z w) : f y z w = f y w z := by unfold f; rw [(hc.sym4.tail x).tail y z w]
  have ha : ∑ y, ∑ z, ∑ w, f y z w * flag H y ≤ (1001/(n:ℝ))*H.card := by
    simp only [← sum_mul]
    exact flagged H (ht.double_four hn x)
  have hb : ∑ y, ∑ z, ∑ w, f y z w * flag H z ≤ (1001/(n:ℝ))*H.card := by
    rw [sum_comm]
    apply le_trans _ ha
    exact le_of_eq (sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun w _ => by rw [hs y z])
  have hd : ∑ y, ∑ z, ∑ w, f y z w * flag H w ≤ (1001/(n:ℝ))*H.card := by
    apply le_trans _ hb
    apply le_of_eq
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [hs' y z w]
  have he : ∑ y, ∑ z, ∑ w, f y z w * tie z w ≤ 1001/(n:ℝ) := by
    simp only [tie_sum]
    have hh := sum_le_sum (s := univ) fun y _ => flat_bound hn 2 (ht.repeated4 x y)
    apply hh.trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hf : ∑ y, ∑ z, ∑ w, f y z w * tie y w ≤ 1001/(n:ℝ) := by
    rw [sum_comm]
    apply le_trans _ he
    exact le_of_eq (sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun w _ => by rw [hs y z])
  have hg : ∑ y, ∑ z, ∑ w, f y z w * tie y z ≤ 1001/(n:ℝ) := by
    apply le_trans _ hf
    apply le_of_eq
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [hs' y z w]
  have hh := sum_le_sum (s := univ) (fun y _ => sum_le_sum (s := univ) fun z _ =>
    sum_le_sum (s := univ) fun w _ =>
      mul_le_mul_of_nonneg_left (bad_three H y z w) (norm_nonneg (four t x y z w)))
  apply hh.trans
  simp only [mul_add,sum_add_distrib]
  unfold f at ha hb hd he hf hg
  linarith

end

end SteinerMaxima.Kernels
