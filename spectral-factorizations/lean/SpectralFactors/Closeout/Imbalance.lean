module

public import SpectralFactors.Closeout.Skeleton

@[expose] public section

/-! Algebra of the two signed sums on a cell. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V : Type} [Fintype V] {G H : Edges V} {A S T : Finset V}
    {x y : V} {b : V → Bool} {v : Bool}

lemma imbalance_twice (A S : Finset V) (g : V → ℤ) :
    imbalance A S g = 2*(∑ x ∈ S ∩ A, g x) - ∑ x ∈ S, g x := by
  have hh : (∑ x ∈ S \ (S ∩ A), g x) + (∑ x ∈ S ∩ A, g x) = ∑ x ∈ S, g x :=
    sum_sdiff inter_subset_left
  rw [show S \ (S ∩ A) = S \ A by ext; simp] at hh
  unfold imbalance
  omega

lemma imbalance_add (A S : Finset V) (g h : V → ℤ) :
    imbalance A S (fun x => g x + h x) = imbalance A S g + imbalance A S h := by
  simp only [imbalance,sum_add_distrib]
  ring

lemma imbalance_sub (A S : Finset V) (g h : V → ℤ) :
    imbalance A S (fun x => g x - h x) = imbalance A S g - imbalance A S h := by
  simp only [imbalance,sum_sub_distrib]
  ring

lemma imbalance_sum {I : Type} [Fintype I] (A S : Finset V) (g : I → V → ℤ) :
    (∑ i, imbalance A S (g i)) = imbalance A S (fun x => ∑ i, g i x) := by
  simp only [imbalance,sum_sub_distrib]
  rw [sum_comm (s:=univ) (t:=S ∩ A),sum_comm (s:=univ) (t:=S \ A)]

lemma imbalance_split (A S : Finset V) (g : V → ℤ) (b : V → Bool) :
    imbalance A S g =
    imbalance A (S ∩ level b true) g + imbalance A (S ∩ level b false) g := by
  rw [imbalance_twice,imbalance_twice,imbalance_twice,split_sum (S ∩ A) b,split_sum S b,
    inter_right_comm S A,inter_right_comm S A]
  ring

lemma imbalance_levels (A : Finset V) (b : V → Bool) (g : V → ℤ) :
    imbalance A univ g = imbalance A (level b true) g + imbalance A (level b false) g := by
  simpa only [univ_inter] using imbalance_split A univ g b

lemma imbalance_const {k a : ℕ} (h : Balanced A k b) (ha : A.card = k+a)
    (hc : (univ \ A).card+a = k) (v : Bool) (r : ℕ) :
    imbalance A (level b v) (fun _ => (r:ℤ)) = (a:ℤ)*r := by
  have hh : level b v \ A = (univ \ A) ∩ level b v := by ext; simp [and_comm]
  rw [imbalance,hh,inter_comm,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    offset h ha hc v,Nat.cast_add]
  ring

lemma imbalance_bound {g h : V → ℤ} {z η : ℝ} (hh : imbalance A S h = 0)
    (he : 0 ≤ η) (hb : ∀ x, |(g x:ℝ)-z*(h x:ℝ)| ≤ η) :
    |(imbalance A S g:ℝ)| ≤ η*Fintype.card V := by
  let e (x : V) := (g x:ℝ)-z*(h x:ℝ)
  have hc (T : Finset V) : |∑ x ∈ T, e x| ≤ T.card*η := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=T) (fun x _ => hb x)).trans_eq
    rw [sum_const,nsmul_eq_mul]
  have hid : (imbalance A S g:ℝ) = (∑ x ∈ S ∩ A, e x) - ∑ x ∈ S \ A, e x := by
    have hz : (imbalance A S h:ℝ) = 0 := by rw [hh,Int.cast_zero]
    simp only [imbalance,Int.cast_sub,Int.cast_sum] at hz ⊢
    simp only [e,sum_sub_distrib,← mul_sum]
    rw [sub_eq_zero.mp hz]
    ring
  rw [hid]
  apply (abs_sub _ _).trans
  apply (add_le_add (hc _) (hc _)).trans
  rw [← add_mul,← Nat.cast_add,add_comm,card_sdiff_add_card_inter,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) he
end

end SpectralFactors.Closeout
