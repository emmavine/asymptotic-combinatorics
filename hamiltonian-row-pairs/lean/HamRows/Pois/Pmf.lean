module

public import HamRows.All.Law
public import HamRows.MomentTools

/-!
# From the generating functions to the Poisson law

`pmf_of_gen`: if `E x^X → exp (-(1 - x) λ)` for every `x ∈ (0, 1)`, uniformly in a family of statistics, then `P (X = k)` tends to the
Poisson probabilities, uniformly. By induction on `k`: the terms after `k` are at most `x^(k + 1)`, on both sides.
-/

@[expose] public section

namespace HamRows.Pois

open Finset Equiv Intercalates Filter
open Intercalates.Assembly (EU EU_const)
open Variance.BlockUI (EU_mono EU_add EU_mul)
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

/-- The Poisson probabilities. -/
def po (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * lam ^ k / k.factorial

/-- The first terms of the generating function of the Poisson law. -/
theorem po_gen {lam x : ℝ} (hl : 0 ≤ lam) (x0 : 0 ≤ x) (x1 : x ≤ 1) (k : ℕ) :
    0 ≤ Real.exp (-((1 - x) * lam)) - ∑ j ∈ range k, po lam j * x ^ j ∧
      Real.exp (-((1 - x) * lam)) - ∑ j ∈ range k, po lam j * x ^ j ≤ x ^ k := by
  have hs : ∀ y : ℝ, HasSum (fun j : ℕ => y ^ j / j.factorial) (Real.exp y) := fun y => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have tail : ∀ y : ℝ, HasSum (fun j : ℕ => y ^ (j + k) / (j + k).factorial) (Real.exp y - ∑ j ∈ range k, y ^ j / j.factorial) := fun y =>
    (hasSum_nat_add_iff' k).2 (hs y)
  have e1 : Real.exp (-((1 - x) * lam)) = Real.exp (-lam) * Real.exp (lam * x) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : ∑ j ∈ range k, po lam j * x ^ j = Real.exp (-lam) * ∑ j ∈ range k, (lam * x) ^ j / j.factorial := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold po; rw [mul_pow]; ring
  rw [e1, e2, ← mul_sub]
  have E0 := Real.exp_pos (-lam)
  have t1 := tail (lam * x)
  have t0 : 0 ≤ Real.exp (lam * x) - ∑ j ∈ range k, (lam * x) ^ j / j.factorial := t1.nonneg fun j => by positivity
  refine ⟨mul_nonneg E0.le t0, ?_⟩
  have t2 : Real.exp (lam * x) - ∑ j ∈ range k, (lam * x) ^ j / j.factorial ≤ x ^ k * (Real.exp lam - ∑ j ∈ range k, lam ^ j / j.factorial) := by
    refine hasSum_le (fun j => ?_) t1 ((tail lam).mul_left (x ^ k))
    rw [mul_pow, mul_comm (lam ^ (j + k)), mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [pow_add, mul_comm]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ x0 x1)
  have t3 : Real.exp lam - ∑ j ∈ range k, lam ^ j / j.factorial ≤ Real.exp lam := by
    have : 0 ≤ ∑ j ∈ range k, lam ^ j / (j.factorial : ℝ) := sum_nonneg fun j _ => by positivity
    linarith
  calc Real.exp (-lam) * (Real.exp (lam * x) - ∑ j ∈ range k, (lam * x) ^ j / j.factorial) ≤ Real.exp (-lam) * (x ^ k * Real.exp lam) := by
        refine mul_le_mul_of_nonneg_left (t2.trans ?_) E0.le
        exact mul_le_mul_of_nonneg_left t3 (by positivity)
    _ = x ^ k * (Real.exp (-lam) * Real.exp lam) := by ring
    _ = x ^ k := by rw [← Real.exp_add]; simp

theorem EU_ind (P : (Fin n → Perm (Fin n)) → Prop) [DecidablePred P] : EU n (fun F => if P F then (1 : ℝ) else 0) = prob n P := by
  unfold EU prob
  rw [sum_boole, smul_eq_mul, inv_mul_eq_div]
  exact congrArg (fun k : ℕ => (k : ℝ) / _) (All.card_filter_inst _ _ _ _)

/-- The first terms of the generating function of a statistic. -/
theorem gen_split (X : (Fin n → Perm (Fin n)) → ℕ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (k : ℕ) :
    0 ≤ EU n (fun F => x ^ X F) - ∑ j ∈ range k, prob n (fun F => X F = j) * x ^ j ∧
      EU n (fun F => x ^ X F) - ∑ j ∈ range k, prob n (fun F => X F = j) * x ^ j ≤ x ^ k := by
  have pt : ∀ F : Fin n → Perm (Fin n), x ^ X F = ∑ j ∈ range k, x ^ j * (if X F = j then 1 else 0) + if X F < k then 0 else x ^ X F := by
    intro F
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs <;> simp
  have e : EU n (fun F => x ^ X F) = ∑ j ∈ range k, prob n (fun F => X F = j) * x ^ j + EU n fun F => if X F < k then 0 else x ^ X F := by
    have : (fun F : Fin n → Perm (Fin n) => x ^ X F) = fun F => ∑ j ∈ range k, x ^ j * (if X F = j then 1 else 0) +
      if X F < k then 0 else x ^ X F := funext pt
    rw [this, EU_add, HamRows.MomentTools.EU_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [EU_mul, EU_ind, mul_comm]
  rw [e, add_sub_cancel_left]
  constructor
  · refine (EU_const (n := n) (0 : ℝ)).symm.le.trans (EU_mono fun F => ?_)
    split_ifs
    · exact le_rfl
    · positivity
  · refine (EU_mono fun F => ?_).trans (EU_const (n := n) (x ^ k)).le
    split_ifs with h
    · positivity
    · exact pow_le_pow_of_le_one x0 x1 (not_lt.1 h)

/-- **From generating functions to probabilities**, uniformly in the index `i`. -/
theorem pmf_of_gen {I : ℕ → Type} (X : ∀ n, I n → (Fin n → Perm (Fin n)) → ℕ) {lam : ℝ} (hl : 0 ≤ lam)
    (H : ∀ x : ℝ, 0 < x → x < 1 → ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i, |EU n (fun F => x ^ X n i F) - Real.exp (-((1 - x) * lam))| ≤ ε)
    (k : ℕ) : ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i, |prob n (fun F => X n i F = k) - po lam k| ≤ ε := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ε hε
    set x : ℝ := min (1 / 2) (ε / 4) with hx
    have x0 : 0 < x := lt_min (by norm_num) (by positivity)
    have x1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have xε : x ≤ ε / 4 := min_le_right _ _
    set e₁ := ε * x ^ k / 4 with he₁
    have e₁0 : 0 < e₁ := by positivity
    set e₂ := e₁ / (k + 1) with he₂
    have e₂0 : 0 < e₂ := by positivity
    obtain ⟨n₁, H1⟩ := H x x0 x1 e₁ e₁0
    choose N HN using fun j : Fin k => ih j j.2 e₂ e₂0
    refine ⟨max n₁ (univ.sup N), fun n hn i => ?_⟩
    have a := H1 n ((le_max_left _ _).trans hn) i
    have b : ∀ j ∈ range k, |prob n (fun F => X n i F = j) - po lam j| ≤ e₂ := fun j hj =>
      HN ⟨j, mem_range.1 hj⟩ n ((le_sup (f := N) (mem_univ _)).trans ((le_max_right _ _).trans hn)) i
    have g := gen_split (X n i) x0.le x1.le (k + 1)
    have p := po_gen hl x0.le x1.le (k + 1)
    rw [sum_range_succ] at g p
    have s : |∑ j ∈ range k, prob n (fun F => X n i F = j) * x ^ j - ∑ j ∈ range k, po lam j * x ^ j| ≤ e₁ := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans (b := ∑ _j ∈ range k, e₂) ?_)
      · rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg x0.le j)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ x0.le x1.le)).trans (b j hj)
      · rw [sum_const, card_range, nsmul_eq_mul, he₂, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
    have xk : 0 < x ^ k := pow_pos x0 k
    have key : |(prob n (fun F => X n i F = k) - po lam k) * x ^ k| ≤ 2 * e₁ + x ^ k * x := by
      have a := abs_le.1 a
      have s := abs_le.1 s
      rw [pow_succ] at g p
      exact abs_le.2 ⟨by linarith [g.1, g.2, p.1, p.2, a.1, a.2, s.1, s.2], by linarith [g.1, g.2, p.1, p.2, a.1, a.2, s.1, s.2]⟩
    rw [abs_mul, abs_of_pos xk] at key
    have : |prob n (fun F => X n i F = k) - po lam k| * x ^ k ≤ ε * x ^ k := by
      have := mul_le_mul_of_nonneg_left xε xk.le
      rw [he₁] at key
      have : 0 < ε * x ^ k := by positivity
      linarith
    exact le_of_mul_le_mul_right this xk

end

end HamRows.Pois
