module

public import RainbowMatchings.Local.Overlap

@[expose] public section

/-! A vertex recurrence with an internal main term, and two marked letters. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {j : ℕ}

lemma vertex_inside_sum (S : VSet n) (f g : Fin n → Fin n → ℝ) :
    (∑ y, ∑ c, f y c * (if y ∈ S then g y c else 0)) =
      ∑ y ∈ S, ∑ c, f y c * g y c := by
  simp only [mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_mem,univ_inter]

lemma vertex_internal (w : Work s χ j) (S : VSet n) (x : Fin n) (hx : x ∉ S)
    (f g : Fin n → Fin n → ℝ) (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hout : ∀ y c, x ≠ y → y ∉ S →
      |Y s χ j c (insert y S) - Y s χ j c (insert y (insert x S)) - f y c| ≤
        a * R n j (r+1))
    (hin : ∀ y c, x ≠ y → y ∈ S →
      |Y s χ j c ((insert x S).erase y) - 2*Y s χ j c (insert x S) -
        (Y s χ j c (S.erase y) - 2*Y s χ j c S) - f y c - g y c| ≤ b * R n j r) :
    |X s χ (j+1) (insert x S) - (∑ y, ∑ c, t s χ x y c * f y c) -
      (∑ y ∈ S, ∑ c, t s χ x y c * g y c)| ≤
        (2*a+4*S.card*(a+b)) * R n j (r+1) := by
  let err (y c : Fin n) := L y (Y s χ j c) (insert x S) - L y (Y s χ j c) S -
    f y c - if y ∈ S then g y c else 0
  have he (y c : Fin n) (ht : t s χ x y c ≠ 0) (hy : y ∉ S) :
      |err y c| ≤ a * R n j (r+1) := by
    have hxy := (t_ne ht).1
    have hy' : y ∉ insert x S := by simp [hxy.symm,hy]
    unfold err
    rw [if_neg hy,sub_zero,L_out hy',L_out hy,neg_sub_neg]
    exact hout y c hxy hy
  have hs := bound_hits (t s χ x) err S (mass_c w.four w.fac x) (mass_y w.four w.fac x)
    (j := j) (r := r) ha (add_nonneg ha hb)
    (fun y c ht hy _ => he y c ht hy)
    (by
      intro y c ht _
      by_cases hy : y ∈ S
      · unfold err
        rw [if_pos hy,L_in (mem_insert_of_mem hy : y ∈ insert x S), L_in hy]
        exact (hin y c (t_ne ht).1 hy).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (R_nonneg _ _ _))
      · exact (R_reduce w.four ha (he y c ht hy)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (R_nonneg _ _ _)))
  unfold err at hs
  simp only [mul_sub, sum_sub_distrib] at hs
  rw [X_rec w.four w.fac _ _ _ hx, ← vertex_inside_sum S (t s χ x) g]
  simpa only [mul_sub, sum_sub_distrib] using hs

lemma Y_single (w : Work s χ j) (a c : Fin n) :
    |Y s χ j c {a}| ≤ 300 * R n j 2 := by
  cases j with
  | zero =>
    rw [Y_zero,abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have hZ (T : VSet n) (hl : ({a} : VSet n).card ≤ T.card)
        (hr : T.card ≤ ({a} : VSet n).card + 1) :
        |Z s χ j c T| ≤ 2 * R n j 1 := by
      rw [card_singleton] at hl hr
      apply w.prev.Z
      · omega
      · unfold gx; split <;> omega
      · unfold gy; split <;> omega
    have he := bound_hits (fun u v => t s χ u v c) (fun u v => L u (L v (Z s χ j c)) {a})
      {a} (fun u => mass_y w.four w.fac u c) (fun v => mass_x w.four w.fac v c)
      (j := j) (r := 1) (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 6 by norm_num)
      (by
        intro u v ht hu hv
        rw [LL_out hu hv (t_ne ht).1]
        have hc := card_out hu hv (t_ne ht).1
        rw [card_singleton] at hc
        apply w.prev.Z
        all_goals rw [hc]; decide)
      (by
        intro u v ht hit
        have huv := (t_ne ht).1
        rcases hit with hu|hv
        · have hv : v ∉ ({a} : VSet n) := fun hv =>
            huv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
          rw [LL_one hu hv]
          exact (LL_one_bound hu hv hZ).trans_eq (by ring)
        · have hu : u ∉ ({a} : VSet n) := fun hu =>
            huv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
          rw [LL_other hu hv]
          exact (LL_one_bound hv hu hZ).trans_eq (by ring))
    rw [← Y_rec w.four w.fac, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      card_singleton,Nat.cast_one,R_step n j 2] at he
    linarith [R_nonneg n (j+1) 2]

lemma X_pair (w : Work s χ j) {a d : Fin n} (had : a ≠ d) :
    |X s χ j {a,d}| ≤ 200000 * R n j 2 := by
  cases j with
  | zero =>
    simp only [X_zero,insert_ne_empty,if_false,abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    let m := back (b s χ) 1 j
    have hm : |m| ≤ 16 * R n j 0 := by simpa using w.prev.back 1
    have he := vertex_internal w.prev {d} a (by simp [had])
      (fun y c => t s χ d y c * m) (fun _ _ => 0) 1
      (show (0:ℝ) ≤ 2001 by norm_num) (show (0:ℝ) ≤ 22 by norm_num)
      (by
        intro y c hay hy
        have hdy : d ≠ y := fun h => hy (by simp [h])
        have h₁ := Y_pair w.prev hdy c
        have h₂ := w.prev.Y c {y,a,d} 2
          (by simp [hay.symm, hdy.symm, had])
          (by simp [hay.symm, hdy.symm, had, gy])
        rw [show ({y,d} : VSet n) = {d,y} by ext; simp [or_comm]]
        unfold m
        rw [abs_le] at h₁ h₂ ⊢
        constructor <;> linarith)
      (by
        intro y c hay hy
        have hh (S : VSet n) (hS : S.card ≤ 2) : |Y s χ j c S| ≤ R n j 1 :=
          w.prev.Y _ _ _ (by omega) (by unfold gy; split <;> omega)
        have h₁ := hh (({a,d} : VSet n).erase y)
          (by rw [card_erase_of_mem (mem_insert_of_mem hy)]; simp [had])
        have h₂ := hh {a,d} (by simp [had])
        have h₃ := hh (({d} : VSet n).erase y) (by rw [card_erase_of_mem hy]; simp)
        have h₄ := hh {d} (by simp)
        have h₅ := t_R w.prev d y c hm
        rw [abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
        constructor <;> linarith)
    have ho := mul_R (overlap_total_bound w.four w.fac had) hm
    simp only [mul_zero,sum_const_zero,sub_zero,card_singleton,Nat.cast_one,
      ← mul_assoc,← sum_mul] at he
    rw [abs_le] at he ho ⊢
    rw [R_step n j 2] at he
    rw [show 0+2=2 by rfl, R_step n j 2] at ho
    have hr := R_nonneg n (j+1) 2
    constructor <;> linarith

end

end RainbowMatchings.Local
