module

public import BlockLaws.Exposure.Moments
public import BlockLaws.Exposure.Tails
public import BlockLaws.Exposure.Events

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n D i j : ℕ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    {A : Array3 n D} {L H : ℝ}

def polarity (b : Bool) : ℝ := if b then 1 else -1

theorem abs_polarity (b : Bool) : |polarity b| = 1 := by cases b <;> simp [polarity]

theorem weight_nonneg (v : Mark D) : 0 ≤ weight v := sum_nonneg fun _ _ => abs_nonneg _

theorem coord_le_weight (v : Mark D) (d : Fin D) : |(v d : ℝ)| ≤ weight v :=
  single_le_sum (f := fun d => |(v d : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ d)

/-- The price of a change does not depend on the numbers of colours. -/
theorem entry_total (hp : IsLaw p) (hq : IsLaw q) (x : Colour i) (y t : Colour j)
    (v : Mark D) :
    (∑ u : Pair D i j, |(v u.1 : ℝ) * dev p x u.2.1 *
        (dev q y u.2.2 - dev q t u.2.2)|) ≤ weight v * 8 := by
  simp only [Pair,Fintype.sum_prod_type,abs_mul,mul_assoc]
  simp only [← mul_sum, ← sum_mul]
  have h := mul_le_mul (dev_total hp x) (dev_total_change hq y t)
    (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg v)
  exact h.trans_eq (by norm_num)

def signedSlice (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (X : Paint n i) (z : Fin n) (σ : Pair D i j → Bool) (Y : Paint n j) : ℝ :=
  ∑ u, polarity (σ u) * slice A p q X Y z u

theorem slice_zero (hq : IsLaw q) (A : Array3 n D) (p : Colour i → ℝ)
    (X : Paint n i) (z : Fin n) (u : Pair D i j) :
    avg (iid q) (fun Y => slice A p q X Y z u) = 0 := by
  simp only [slice,avg_sum,mul_avg,avg_dev_coord hq,mul_zero,sum_const_zero]

theorem signed_zero (hq : IsLaw q) (A : Array3 n D) (p : Colour i → ℝ)
    (X : Paint n i) (z : Fin n) (σ : Pair D i j → Bool) :
    avg (iid q) (signedSlice A p q X z σ) = 0 := by
  unfold signedSlice
  simp only [avg_sum,mul_avg,slice_zero hq,mul_zero,sum_const_zero]

theorem slice_change (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (X : Paint n i) (z a : Fin n) (Y T : Paint n j) (h : ∀ b, b ≠ a → Y b = T b)
    (u : Pair D i j) :
    slice A p q X Y z u - slice A p q X T z u =
      ∑ x, (A x a z u.1 : ℝ) * dev p (X x) u.2.1 *
        (dev q (Y a) u.2.2 - dev q (T a) u.2.2) := by
  unfold slice
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib,sum_eq_single a]
  · ring
  · intro b _ hb
    rw [h b hb, sub_self]
  · simp

theorem signed_change (hp : IsLaw p) (hq : IsLaw q) (hA : Bounded A L)
    (X : Paint n i) (z : Fin n) (σ : Pair D i j → Bool) (a : Fin n)
    (Y T : Paint n j) (h : ∀ b, b ≠ a → Y b = T b) :
    |signedSlice A p q X z σ Y - signedSlice A p q X z σ T| ≤ 8*L := by
  unfold signedSlice
  rw [← sum_sub_distrib]
  simp only [← mul_sub,slice_change A p q X z a Y T h]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,abs_polarity,one_mul]
  refine (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun x _ => entry_total hp hq (X x) (Y a) (T a) (A x a z)).trans ?_
  rw [← sum_mul,mul_comm 8 L]
  exact mul_le_mul_of_nonneg_right (hA.1 a z) (by norm_num)

theorem signed_tail (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q)
    (hA : Bounded A L) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (X : Paint n i) (z : Fin n) (σ : Pair D i j → Bool) :
    mass (iid q) (fun Y => 64 * L * Real.sqrt n * H < |signedSlice A p q X z σ Y|) ≤
      2 * risk H := by
  have h := uniform_mcdiarmid hq hn (show 0 < 8 * L by linarith) hH
    (signedSlice A p q X z σ) (signed_change hp hq hA X z σ)
  rw [signed_zero hq,show (8:ℝ)*(8*L) = 64*L by ring] at h
  simp only [sub_zero] at h
  exact (mass_mono (iid_law (Fin n) hq) (fun _ he => le_of_lt he)).trans h

theorem signed_attained (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (X : Paint n i) (Y : Paint n j) (z : Fin n) :
    ∃ σ, signedSlice A p q X z σ Y = ∑ u, |slice A p q X Y z u| := by
  refine ⟨fun u => decide (0 ≤ slice A p q X Y z u), ?_⟩
  apply sum_congr rfl
  intro u _
  by_cases h : 0 ≤ slice A p q X Y z u
  · simp [polarity,h,abs_of_nonneg h]
  · simp [polarity,h,abs_of_neg (lt_of_not_ge h)]

theorem slice_tail (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q)
    (hA : Bounded A L) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (X : Paint n i) :
    mass (iid q) (fun Y => ¬ ∀ z, ∑ u, |slice A p q X Y z u| ≤ 64*L*Real.sqrt n*H) ≤
      (n:ℝ) * 2^(D*i*j) * (2 * risk H) := by
  classical
  let bad (w : Fin n × (Pair D i j → Bool)) (Y : Paint n j) :=
    64*L*Real.sqrt n*H < |signedSlice A p q X w.1 w.2 Y|
  have hc : (Fintype.card (Fin n × (Pair D i j → Bool)) : ℝ) =
      (n:ℝ) * 2^(D*i*j) := by
    simp [Pair,Fintype.card_fun,Fintype.card_prod,mul_assoc]
  rw [← hc]
  apply mass_cover_uniform (iid_law (Fin n) hq) bad _
    (fun w => signed_tail hn hp hq hA hL hH X w.1 w.2)
  intro Y hy
  obtain ⟨z,hz⟩ := not_forall.mp hy
  obtain ⟨σ,he⟩ := signed_attained A p q X Y z
  exact ⟨(z,σ), (lt_of_not_ge hz).trans_le (he.symm.le.trans (le_abs_self _))⟩

end
end BlockLaws.Exposure
