module

public import BlockLaws.Model.Scale
public import BlockLaws.Raw
public import BlockLaws.Model.Condition

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}

theorem prob_scale (hn : 0 < n) (s : Sizes i) (a : Colour i) :
    (n : ℝ) * prob n s a = (s a : ℝ) := by
  unfold prob
  field_simp

theorem hit_count (X : Paint n i) (a : Colour i) :
    ∑ x, hit (X x) a = (countColour X a : ℝ) := by
  simp [hit,countColour, ← sum_filter]

theorem hit_sum (hn : 0 < n) {X : Paint n i} (hx : Fits s X) (a : Colour i) :
    ∑ x, hit (X x) a = (n : ℝ) * prob n s a := by
  rw [hit_count,show countColour X = s from hx,prob_scale hn]

theorem dev_sum (hn : 0 < n) {X : Paint n i} (hx : Fits s X) (b : Fin i) :
    ∑ x, dev (prob n s) (X x) b = 0 := by
  simp only [dev,sum_sub_distrib,hit_sum hn hx,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_self]

theorem dev_avg {p : Colour i → ℝ} (hp : IsLaw p) (b : Fin i) :
    avg p (fun c => dev p c b) = 0 := by
  simp [avg,dev,hit,mul_sub,sum_sub_distrib,← sum_mul,hp.2]

theorem dev_abs {p : Colour i → ℝ} (hp : IsLaw p) (c : Colour i) :
    ∑ b, |dev p c b| ≤ 2 := by
  have hh : ∑ b : Fin i, hit c (some b) ≤ 1 := by
    cases c <;> simp [hit]
  have hs : ∑ b : Fin i, p (some b) ≤ 1 := by
    have hu := hp.2
    rw [Fintype.sum_option] at hu
    linarith [hp.1 none]
  calc
    _ ≤ ∑ b : Fin i, (hit c (some b) + p (some b)) := by
      apply sum_le_sum
      intro b _
      have h : 0 ≤ hit c (some b) := by unfold hit; split <;> norm_num
      simpa only [dev,abs_of_nonneg h,abs_of_nonneg (hp.1 (some b))] using
        abs_sub (hit c (some b)) (p (some b))
    _ ≤ _ := by rw [sum_add_distrib]; linarith

theorem margin_centred {r : Colour k → ℝ} (n : ℕ) (hr : IsLaw r) :
    centred r (marginObs n r) := by
  intro z x
  simp only [marginObs,dotProduct]
  rw [Exposure.avg_sum]
  exact sum_eq_zero fun b _ => by rw [Exposure.mul_avg,dev_avg hr,mul_zero]

theorem obs_centred {r : Colour k → ℝ} (U : Slices n D i j) (hr : IsLaw r) :
    centred r (observation U r) := by
  intro z x
  simp only [dotProduct]
  rw [Exposure.avg_sum]
  apply sum_eq_zero
  intro a _
  rw [Exposure.mul_avg]
  cases a with
  | inl b =>
    simp only [observation,Sum.elim_inl]
    rw [Exposure.mul_avg,dev_avg hr,mul_zero,mul_zero]
  | inr b =>
    simp only [observation,Sum.elim_inr]
    rw [dev_avg hr,mul_zero]

theorem lines_real (h : Lines A l) :
    (∀ y z d, ∑ x, (A x y z d : ℝ) = l d) ∧
    (∀ x z d, ∑ y, (A x y z d : ℝ) = l d) ∧
    (∀ x y d, ∑ z, (A x y z d : ℝ) = l d) :=
  ⟨fun y z d => by exact_mod_cast h.1 y z d,
   fun x z d => by exact_mod_cast h.2.1 x z d,
   fun x y d => by exact_mod_cast h.2.2 x y d⟩

theorem sum_slice (hn : 0 < n) (h : Lines A l) {X : Paint n i}
    (hx : Fits s X) (q : Colour j → ℝ) (Y : Paint n j) (e : Pair D i j) :
    ∑ z, slice A (prob n s) q X Y z e = 0 := by
  have hi (x : Fin n) : (∑ z, ∑ y, (A x y z e.1 : ℝ) *
      dev (prob n s) (X x) e.2.1 * dev q (Y y) e.2.2) =
      (l e.1 : ℝ) * dev (prob n s) (X x) e.2.1 * (∑ y, dev q (Y y) e.2.2) := by
    rw [sum_comm]
    simp_rw [← sum_mul, (lines_real h).2.2]
    rw [mul_sum]
  unfold slice
  rw [sum_comm]
  simp_rw [hi]
  rw [← sum_mul, ← mul_sum, dev_sum hn hx, mul_zero, zero_mul]

end
end BlockLaws.Model
