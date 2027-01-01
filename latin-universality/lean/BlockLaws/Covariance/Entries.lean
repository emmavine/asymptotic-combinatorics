module

public import BlockLaws.Covariance.Gram
public import BlockLaws.Covariance.Tensor

/-!
# Entrywise estimates and symmetry of the model matrices
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset Matrix
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {L K : ℝ}
  {p : Colour i → ℝ} {q : Colour j → ℝ} {r : Colour k → ℝ}

theorem gram_symm (A : Array3 n D) (d e : Fin D) : gram A d e = gram A e d := by
  simp only [gram, mul_comm]

theorem block_symm (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (r : Colour k → ℝ) (a b : Block D i j k) :
    covariance A p q r b a = covariance A p q r a b := by
  simp only [covariance, of_apply, pairCov]
  rw [gram_symm A b.1.1, cov_symm p b.1.2.1, cov_symm q b.1.2.2, cov_symm r b.2]

private theorem coordinate_le_weight (v : Mark D) (d : Fin D) :
    |(v d : ℝ)| ≤ weight v :=
  single_le_sum (f := fun e => |(v e : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ d)

/-- Each line contributes at most the square of its total weight. -/
theorem gram_abs (hn : 0 < n) (hl : 1 ≤ L) (hb : Bounded A L) (d e : Fin D) :
    |gram A d e| ≤ L ^ 2 := by
  have hw (a b c : Fin n) : weight (A a b c) ≤ L := by
    refine le_trans ?_ (hb.2.2 a b)
    exact single_le_sum (f := fun z => weight (A a b z))
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ c)
  have he (a b : Fin n) :
      |∑ c, (A a b c d : ℝ) * (A a b c e : ℝ)| ≤ L ^ 2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ c, weight (A a b c) * L := by
        refine sum_le_sum fun c _ => ?_
        rw [abs_mul]
        exact mul_le_mul (coordinate_le_weight _ d)
          ((coordinate_le_weight _ e).trans (hw a b c)) (abs_nonneg _)
          (sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, sq]
        exact mul_le_mul_of_nonneg_right (hb.2.2 a b) (zero_le_one.trans hl)
  rw [gram, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, L ^ 2 := by
      exact sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun b _ => he a b)
    _ = _ := by simp; ring

theorem block_abs (hn : 0 < n) (hl : 1 ≤ L) (hb : Bounded A L)
    (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) (a b : Block D i j k) :
    |covariance A p q r a b| ≤ L ^ 2 := by
  simp only [covariance, of_apply, pairCov, abs_mul]
  have hs {u v : ℝ} (hu : |u| ≤ L ^ 2) (hv : |v| ≤ 1) : |u| * |v| ≤ L ^ 2 :=
    (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  rw [← abs_mul, ← abs_mul]
  apply hs _ (cov_abs hr _ _)
  rw [abs_mul]
  apply hs _ (cov_abs hq _ _)
  rw [abs_mul]
  exact hs (gram_abs hn hl hb _ _) (cov_abs hp _ _)

theorem scaled_margin_entry (hn : 0 < n) (hk : 1 ≤ K) (hr : IsLaw r) (a b : Fin k) :
    |((n : ℝ) • marginCov r) a b| ≤ K * (n : ℝ) ^ 2 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  change |(n : ℝ) * cov r a b| ≤ _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (cov_abs hr _ _)).trans
    ((by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2).trans (le_mul_of_one_le_left (sq_nonneg _) hk))

theorem joint_entry (hn : 0 < n) (hl : 1 ≤ L) (hk : 1 ≤ K) (hk' : L ^ 2 ≤ K)
    (hb : Bounded A L) (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r)
    (a b : Coord D i j k) :
    |joint n (covariance A p q r) r a b| ≤ K * (n : ℝ) ^ 2 := by
  have hK := zero_lt_one.trans_le hk
  rcases a with a | a <;> rcases b with b | b
  · change |(n : ℝ) ^ 2 * covariance A p q r a b| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm K]
    exact mul_le_mul_of_nonneg_left ((block_abs hn hl hb hp hq hr a b).trans hk') (sq_nonneg _)
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · exact scaled_margin_entry hn hk hr a b

end
end BlockLaws.Covariance
