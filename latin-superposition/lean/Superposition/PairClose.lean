module

public import Superposition.PairExact

/-!
# The expansion to the second order
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- Partial sums of the series of `exp (-2)`. -/
noncomputable def pe (k : ℕ) : ℝ := ∑ i ∈ range (k + 1), (-2 : ℝ) ^ i / i.factorial

theorem am_eq {m : ℕ} (h : m ≤ n) : am n m = pe (n - m) / n.descFactorial m := by
  unfold am pe
  rw [sum_div]
  refine sum_congr rfl fun k hk => ?_
  have kn : k ≤ n - m := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have a := Nat.descFactorial_mul_descFactorial (n := n) (show m ≤ m + k by omega)
  rw [Nat.add_sub_cancel_left] at a
  have b := Nat.descFactorial_eq_factorial_mul_choose (n - m) k
  have a' : ((n - m).descFactorial k : ℝ) * n.descFactorial m = n.descFactorial (m + k) := by exact_mod_cast a
  have b' : ((n - m).descFactorial k : ℝ) = k.factorial * (n - m).choose k := by exact_mod_cast b
  have f := fact_pos k
  have c0 : (0 : ℝ) < (n - m).choose k := by exact_mod_cast Nat.choose_pos kn
  have d0 : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.2 h
  rw [← a', b']
  field_simp

theorem pe_le (k : ℕ) : |pe k| ≤ Real.exp 2 := by
  unfold pe
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ range (k + 1), |(-2 : ℝ) ^ i / i.factorial| = (2 : ℝ) ^ i / i.factorial := fun i _ => by
    rw [abs_div, abs_pow, abs_neg, abs_two, abs_of_pos (fact_pos i)]
  rw [sum_congr rfl this]
  exact Real.sum_le_exp_of_nonneg (by norm_num) _

theorem pe_close (k : ℕ) : |pe k - Real.exp (-2)| ≤ (2 : ℝ) ^ (k + 1) / (k + 1).factorial * Real.exp 2 := by
  have h : ∀ x : ℝ, HasSum (fun i : ℕ => x ^ i / i.factorial) (Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have s := (h (-2)).summable.sum_add_tsum_nat_add (k + 1)
  rw [(h (-2)).tsum_eq] at s
  have e : pe k - Real.exp (-2) = -∑' i : ℕ, (-2 : ℝ) ^ (i + (k + 1)) / (i + (k + 1)).factorial := by
    unfold pe; rw [← s]; ring
  have maj : HasSum (fun i : ℕ => (2 : ℝ) ^ (k + 1) / (k + 1).factorial * (2 ^ i / i.factorial))
      ((2 : ℝ) ^ (k + 1) / (k + 1).factorial * Real.exp 2) := (h 2).mul_left _
  rw [e, abs_neg, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded maj fun i => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_two, abs_of_pos (fact_pos _), pow_add, div_mul_div_comm,
    mul_comm ((2 : ℝ) ^ i)]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have := Nat.factorial_mul_factorial_dvd_factorial_add (k + 1) i
  have := Nat.le_of_dvd (Nat.factorial_pos _) this
  rw [add_comm i]; exact_mod_cast this

theorem pe_rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 6, ∀ m ≤ 4, |pe (n - m) - Real.exp (-2)| ≤ C / (n : ℝ) ^ 3 := by
  refine ⟨8 * (6 * Real.exp (2 * Real.exp 1)) * Real.exp 2, by positivity, fun n hn m hm => ?_⟩
  refine (pe_close _).trans ?_
  obtain ⟨N, hN⟩ : ∃ N, N = n - m + 1 := ⟨_, rfl⟩
  rw [← hN]
  have nN : n ≤ 2 * N := by omega
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a := Real.pow_div_factorial_le_exp (N : ℝ) N0.le 3
  have b := Real.pow_div_factorial_le_exp (2 * Real.exp 1) (by positivity) N
  have F := fact_pos N
  have a' : (N : ℝ) ^ 3 ≤ 6 * Real.exp 1 ^ N := by
    rw [← Real.exp_nat_mul, mul_one]
    rw [div_le_iff₀ (by positivity)] at a
    have : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this] at a; linarith
  have c : (n : ℝ) ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
    have : (n : ℝ) ≤ 2 * N := by exact_mod_cast nN
    calc (n : ℝ) ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ n0.le this 3
      _ = _ := by ring
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [le_div_iff₀ (by positivity)]
  calc (2 : ℝ) ^ N / N.factorial * (n : ℝ) ^ 3 ≤ 2 ^ N / N.factorial * (8 * (6 * Real.exp 1 ^ N)) := by
        refine mul_le_mul_of_nonneg_left (c.trans ?_) (by positivity)
        linarith
    _ = 8 * (6 * ((2 * Real.exp 1) ^ N / N.factorial)) := by rw [mul_pow]; ring
    _ ≤ _ := by linarith

/-- A falling factorial is at least `(n / 8)^m`. -/
theorem desc_ge' {m : ℕ} (h : m ≤ n) : (n : ℝ) ^ m ≤ 8 ^ m * n.descFactorial m := by
  rcases le_or_gt (2 * m) n with h2 | h2
  · have a := desc_ge h2
    rw [div_pow, div_le_iff₀ (by positivity)] at a
    refine a.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (Nat.cast_nonneg _)
  · have a : m.factorial ≤ n.descFactorial m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.le_mul_of_pos_right _ (Nat.choose_pos h)
    have a' : (m.factorial : ℝ) ≤ n.descFactorial m := by exact_mod_cast a
    have b := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg _) m
    rw [div_le_iff₀ (fact_pos m)] at b
    have e : Real.exp (m : ℝ) ≤ 4 ^ m := by
      rw [show (m : ℝ) = m * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) m
    have c : (n : ℝ) ≤ 2 * m := by exact_mod_cast h2.le
    calc (n : ℝ) ^ m ≤ (2 * m) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) c m
      _ = 2 ^ m * (m : ℝ) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (4 ^ m * n.descFactorial m) := by
          refine mul_le_mul_of_nonneg_left (b.trans ?_) (by positivity)
          exact mul_le_mul e a' (Nat.cast_nonneg _) (by positivity)
      _ = 8 ^ m * n.descFactorial m := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem am_le {m : ℕ} (h : m ≤ n) (n0 : 0 < n) : |am n m| ≤ Real.exp 2 * (8 / (n : ℝ)) ^ m := by
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have d0 : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.2 h
  rw [am_eq h, abs_div, abs_of_pos d0, div_eq_mul_inv]
  refine mul_le_mul (pe_le _) ?_ (by positivity) (Real.exp_pos _).le
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ d0 (by positivity), one_mul]
  exact desc_ge' h

variable (P Q : Perm (Fin n))

theorem card_com : (com P Q).card = co P Q := rfl

/-- Sizes in `sep`. -/
theorem sep_card {A Z : Finset (Fin n)} (hA : A ⊆ com P Q) (hZ : Z ∈ sep P Q) : A.card + 2 * Z.card ≤ n := by
  have dis := (mem_filter.1 hZ).2
  set K := Z.map (Q⁻¹ * P).toEmbedding with hK
  have cK : K.card = Z.card := card_map _
  have fixK : ∀ y ∈ A, (Q⁻¹ * P) y = y := fun y yA => by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact (mem_filter.1 (hA yA)).2
  have d : Disjoint A (Z ∪ K) := by
    refine disjoint_left.2 fun y yA hy => ?_
    rcases mem_union.1 hy with yZ | yK
    · exact disjoint_left.1 dis yZ (mem_map.2 ⟨y, yZ, fixK y yA⟩)
    · obtain ⟨z, zZ, e⟩ := mem_map.1 yK
      have : z = y := (Q⁻¹ * P).injective (e.trans (fixK y yA).symm)
      exact disjoint_left.1 dis zZ (this ▸ yK)
  have c := card_le_univ (A ∪ (Z ∪ K))
  rw [card_union_of_disjoint d, card_union_of_disjoint dis, cK, Fintype.card_fin] at c
  omega

/-- The terms with `|A| + |Z| ≥ 3` are negligible. -/
theorem rest_le (n0 : 0 < n) : |∑ x ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => ¬x.1.card + x.2.card ≤ 2),
    (-1 : ℝ) ^ x.2.card * am n (x.1.card + 2 * x.2.card)| ≤
      Real.exp 2 * Real.exp 128 * ((1 + (co P Q : ℝ)) ^ 3 / (n : ℝ) ^ 3) := by
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  set w : ℝ := (co P Q : ℝ) with hw
  have w0 : 0 ≤ w := Nat.cast_nonneg _
  have wn : w ≤ n := by
    rw [hw]; exact_mod_cast (card_le_univ (com P Q)).trans_eq (Fintype.card_fin n)
  set lam : ℝ := (n + 1) / (1 + w) with hlam
  have lam1 : 1 ≤ lam := by rw [hlam, one_le_div (by positivity)]; linarith
  have lam0 : 0 < lam := by positivity
  set x : ℝ := 8 / n with hx
  have x0 : 0 < x := by positivity
  have term : ∀ y ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => ¬x.1.card + x.2.card ≤ 2),
      |(-1 : ℝ) ^ y.2.card * am n (y.1.card + 2 * y.2.card)| ≤
        Real.exp 2 * (1 / lam ^ 3) * ((lam * x) ^ y.1.card * (lam * x ^ 2) ^ y.2.card) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨hA, hZ⟩ := mem_product.1 h1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (am_le (sep_card P Q (mem_powerset.1 hA) hZ) n0).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have l3 : lam ^ 3 ≤ lam ^ (y.1.card + y.2.card) := pow_le_pow_right₀ lam1 (by omega)
    have e : (lam * x) ^ y.1.card * (lam * x ^ 2) ^ y.2.card =
        lam ^ (y.1.card + y.2.card) * x ^ (y.1.card + 2 * y.2.card) := by
      rw [mul_pow, mul_pow, pow_add, pow_add, pow_mul]; ring
    rw [e, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact l3
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum term).trans ?_)
  rw [← mul_sum]
  have gen : ∀ (s : Finset (Fin n)) (y : ℝ), 0 ≤ y → ∑ t ∈ s.powerset, y ^ t.card ≤ Real.exp (s.card * y) := by
    intro s y y0
    have := sum_pow_mul_eq_add_pow y 1 s
    simp only [one_pow, mul_one] at this
    rw [this, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp y) _
  have s : ∑ y ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => ¬x.1.card + x.2.card ≤ 2),
      (lam * x) ^ y.1.card * (lam * x ^ 2) ^ y.2.card ≤ Real.exp 128 := by
    have sub : ((com P Q).powerset ×ˢ sep P Q).filter (fun x => ¬x.1.card + x.2.card ≤ 2) ⊆
        (com P Q).powerset ×ˢ (univ : Finset (Fin n)).powerset := by
      intro y hy
      obtain ⟨hA, _⟩ := mem_product.1 (mem_filter.1 hy).1
      exact mem_product.2 ⟨hA, mem_powerset.2 (subset_univ _)⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun y _ _ => by positivity).trans ?_
    rw [sum_product]
    simp only [← mul_sum]
    rw [← sum_mul]
    have g1 := gen (com P Q) (lam * x) (by positivity)
    have g2 := gen univ (lam * x ^ 2) (by positivity)
    refine (mul_le_mul g1 g2 (sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [card_univ, Fintype.card_fin, card_com, ← hw]
    have e : w * (lam * x) + n * (lam * x ^ 2) = 8 * ((w + 8) / (1 + w)) * ((n + 1) / n) := by
      rw [hlam, hx]; field_simp
    rw [e]
    have r1 : (w + 8) / (1 + w) ≤ 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    have r2 : ((n : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ np]; linarith
    calc 8 * ((w + 8) / (1 + w)) * (((n : ℝ) + 1) / n) ≤ 8 * 8 * 2 := by gcongr
      _ = 128 := by norm_num
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
  have l : 1 / lam ^ 3 ≤ (1 + w) ^ 3 / (n : ℝ) ^ 3 := by
    rw [hlam, div_pow, one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ np.le (by linarith) 3)
  calc Real.exp 2 * (1 / lam ^ 3) * Real.exp 128 = Real.exp 2 * Real.exp 128 * (1 / lam ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)

end Superposition
