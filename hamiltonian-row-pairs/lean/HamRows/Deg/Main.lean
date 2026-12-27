module

public import HamRows.Deg.One

/-!
# Theorem C

The other rows are cut into `K + 1` classes `T a`. With `V a = 1 - x^(D a)`, `D a` the number of the rows of the class which form a
Hamiltonian pair with the row `r`, `x^D = ∏ (1 - V a)`. The expansion up to `L` factors only involves few rows (`few_rows`), and the error is
at most the term of order `L`, which is at most `6^L / L!` in the limit (`Bonf`). The same expansion for `u a = 1 - exp (-β |T a|)` gives
`exp (-β (n - 1))` exactly.
-/

@[expose] public section

namespace HamRows.Deg

open Finset Equiv Intercalates HamRows.All Filter
open Intercalates.Assembly (EU EU_const)
open Variance.BlockUI (EU_mono EU_add EU_mul)
open HamRows.MomentTools (EU_sum)
open scoped Classical Topology

noncomputable section

variable {n K : ℕ}

theorem abs_EU_le {f : (Fin n → Perm (Fin n)) → ℝ} {g : (Fin n → Perm (Fin n)) → ℝ} (h : ∀ F, |f F| ≤ g F) : |EU n f| ≤ EU n g := by
  have a : EU n f ≤ EU n g := EU_mono fun F => (abs_le.1 (h F)).2
  have b : EU n (fun F => -1 * g F) ≤ EU n f := EU_mono fun F => by linarith [(abs_le.1 (h F)).1]
  rw [EU_mul] at b
  exact abs_le.2 ⟨by linarith, a⟩

/-- The rows of the class `a`, without `r`. -/
def Ta (K : ℕ) (r : Fin n) (a : Fin (K + 1)) : Finset (Fin n) := univ.filter fun j => j ≠ r ∧ cls K j = a

theorem Ta_disj (r : Fin n) {a b : Fin (K + 1)} (h : a ≠ b) : Disjoint (Ta K r a) (Ta K r b) :=
  disjoint_left.2 fun j h1 h2 => h ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2)

/-- The rows of a set of classes. -/
def TB (K : ℕ) (r : Fin n) (B : Finset (Fin (K + 1))) : Finset (Fin n) := B.biUnion (Ta K r)

theorem card_TB (r : Fin n) (B : Finset (Fin (K + 1))) : (TB K r B).card = ∑ a ∈ B, (Ta K r a).card :=
  card_biUnion fun _ _ _ _ h => Ta_disj r h

theorem r_notMem (r : Fin n) (B : Finset (Fin (K + 1))) : r ∉ TB K r B := fun h => by
  obtain ⟨a, -, h⟩ := mem_biUnion.1 h
  exact (mem_filter.1 h).2.1 rfl

theorem dT_TB (r : Fin n) (B : Finset (Fin (K + 1))) (F : Fin n → Perm (Fin n)) : dT (TB K r B) r F = ∑ a ∈ B, dT (Ta K r a) r F := by
  unfold dT TB
  rw [filter_biUnion]
  exact card_biUnion fun a _ b _ h => disjoint_filter_filter (Ta_disj r h)

theorem TB_univ (r : Fin n) : TB K r univ = univ.erase r := by
  ext j
  simp only [TB, Ta, mem_biUnion, mem_univ, true_and, mem_filter, mem_erase, and_true]
  exact ⟨fun ⟨a, h, _⟩ => h, fun h => ⟨cls K j, h, rfl⟩⟩

theorem dT_univ (r : Fin n) (F : Fin n → Perm (Fin n)) : dT (TB K r univ) r F = degHam F r := by
  unfold dT degHam
  rw [TB_univ]
  refine congrArg card ?_
  ext j
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]

theorem card_Ta (r : Fin n) (a : Fin (K + 1)) : ((Ta K r a).card : ℝ) ≤ n / (K + 1) + 1 := by
  have h : (Ta K r a).card ≤ nc n n a := card_le_card fun j hj => by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hj).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, j.2⟩, h2⟩
  have := (abs_le.1 (nc_close (K := K) (le_refl n) a)).2
  have h : ((Ta K r a).card : ℝ) ≤ nc n n a := Nat.cast_le.2 h
  linarith

/-! ## Products over few classes -/

theorem prod_one_sub {ι : Type*} (A : Finset ι) (g : ι → ℝ) : ∏ a ∈ A, (1 - g a) = ∑ B ∈ A.powerset, (-1) ^ B.card * ∏ a ∈ B, g a := by
  rw [prod_sub]
  exact sum_congr rfl fun B _ => by simp

theorem prod_close {x β ε : ℝ} (r : Fin n) (A : Finset (Fin (K + 1)))
    (H : ∀ B ⊆ A, |EU n (fun F => x ^ dT (TB K r B) r F) - Real.exp (-(β * (TB K r B).card))| ≤ ε) :
    |EU n (fun F => ∏ a ∈ A, (1 - x ^ dT (Ta K r a) r F)) - ∏ a ∈ A, (1 - Real.exp (-(β * (Ta K r a).card)))| ≤ 2 ^ A.card * ε := by
  have e1 : EU n (fun F => ∏ a ∈ A, (1 - x ^ dT (Ta K r a) r F)) = ∑ B ∈ A.powerset, (-1) ^ B.card * EU n (fun F => x ^ dT (TB K r B) r F) := by
    simp only [prod_one_sub]
    rw [EU_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [EU_mul]
    refine congrArg _ (congrArg (EU n) (funext fun F => ?_))
    rw [dT_TB, prod_pow_eq_pow_sum]
  have e2 : ∏ a ∈ A, (1 - Real.exp (-(β * (Ta K r a).card))) = ∑ B ∈ A.powerset, (-1) ^ B.card * Real.exp (-(β * (TB K r B).card)) := by
    rw [prod_one_sub]
    refine sum_congr rfl fun B _ => congrArg _ ?_
    rw [← Real.exp_sum, card_TB, Nat.cast_sum, mul_sum, sum_neg_distrib]
  rw [e1, e2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun B hB => (?_ : _ ≤ ε)).trans (le_of_eq ?_))
  · rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact H B (mem_powerset.1 hB)
  · rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

theorem es_close {x β ε : ℝ} (hε : 0 ≤ ε) (r : Fin n) {l : ℕ}
    (H : ∀ B : Finset (Fin (K + 1)), B.card ≤ l → |EU n (fun F => x ^ dT (TB K r B) r F) - Real.exp (-(β * (TB K r B).card))| ≤ ε) :
    |EU n (fun F => es univ (fun a => 1 - x ^ dT (Ta K r a) r F) l) - es univ (fun a => 1 - Real.exp (-(β * (Ta K r a).card))) l| ≤
      4 ^ (K + 1) * ε := by
  unfold es
  rw [EU_sum, ← sum_sub_distrib]
  have one : ∀ A ∈ (univ : Finset (Fin (K + 1))).powersetCard l, |EU n (fun F => ∏ a ∈ A, (1 - x ^ dT (Ta K r a) r F)) -
      ∏ a ∈ A, (1 - Real.exp (-(β * (Ta K r a).card)))| ≤ 2 ^ (K + 1) * ε := by
    intro A hA
    obtain ⟨-, h2⟩ := mem_powersetCard.1 hA
    refine (prod_close r A fun B hB => H B ((card_le_card hB).trans h2.le)).trans (mul_le_mul_of_nonneg_right ?_ hε)
    refine pow_le_pow_right₀ (by norm_num) ?_
    have := card_le_univ A
    rwa [Fintype.card_fin] at this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c : ((K + 1).choose l : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast Nat.choose_le_two_pow _ _
  calc ((K + 1).choose l : ℝ) * (2 ^ (K + 1) * ε) ≤ 2 ^ (K + 1) * (2 ^ (K + 1) * ε) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = 4 ^ (K + 1) * ε := by rw [← mul_assoc, ← mul_pow]; norm_num

/-! ## All the rows -/

theorem all_rows {x β ε : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (r : Fin n) (L : ℕ)
    (H : ∀ B : Finset (Fin (K + 1)), B.card ≤ L → |EU n (fun F => x ^ dT (TB K r B) r F) - Real.exp (-(β * (TB K r B).card))| ≤ ε)
    (hn : β * (n / (K + 1) + 1) ≤ 6 / (K + 1)) :
    |EU n (fun F => x ^ degHam F r) - Real.exp (-(β * (n - 1)))| ≤ (L + 1) * (4 ^ (K + 1) * ε) + 2 * (6 ^ L / L.factorial) := by
  set V : (Fin n → Perm (Fin n)) → Fin (K + 1) → ℝ := fun F a => 1 - x ^ dT (Ta K r a) r F with hV
  set u : Fin (K + 1) → ℝ := fun a => 1 - Real.exp (-(β * (Ta K r a).card)) with hu
  have V0 : ∀ F, ∀ a ∈ (univ : Finset (Fin (K + 1))), 0 ≤ V F a := fun F a _ => sub_nonneg.2 (pow_le_one₀ x0 x1)
  have V1 : ∀ F, ∀ a ∈ (univ : Finset (Fin (K + 1))), V F a ≤ 1 := fun F a _ => sub_le_self _ (pow_nonneg x0 _)
  have u0 : ∀ a ∈ (univ : Finset (Fin (K + 1))), 0 ≤ u a := fun a _ =>
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Nat.cast_nonneg _))))
  have u1 : ∀ a ∈ (univ : Finset (Fin (K + 1))), u a ≤ 1 := fun a _ => sub_le_self _ (Real.exp_pos _).le
  have p1 : ∀ F : Fin n → Perm (Fin n), x ^ degHam F r = ∏ a, (1 - V F a) := fun F => by
    rw [← dT_univ (K := K), dT_TB, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun a _ => by rw [hV]; ring
  have n1 : 1 ≤ n := by have := r.2; omega
  have p2 : Real.exp (-(β * (n - 1))) = ∏ a, (1 - u a) := by
    have c : ((TB K r univ).card : ℝ) = n - 1 := by
      rw [TB_univ, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin, Nat.cast_sub n1, Nat.cast_one]
    have e : ∏ a, (1 - u a) = ∏ a : Fin (K + 1), Real.exp (-(β * (Ta K r a).card)) := prod_congr rfl fun a _ => by rw [hu]; ring
    rw [e, ← Real.exp_sum, ← c, card_TB, Nat.cast_sum, mul_sum, sum_neg_distrib]
  -- the first terms
  have s1 : EU n (fun F => x ^ degHam F r) = ∑ l ∈ range L, (-1) ^ l * EU n (fun F => es univ (V F) l) + EU n fun F => rem univ (V F) L := by
    have : (fun F : Fin n → Perm (Fin n) => x ^ degHam F r) = fun F => ∑ l ∈ range L, (-1) ^ l * es univ (V F) l + rem univ (V F) L :=
      funext fun F => by unfold rem; rw [p1]; ring
    rw [this, EU_add, EU_sum]
    simp only [EU_mul]
  have s2 : Real.exp (-(β * (n - 1))) = ∑ l ∈ range L, (-1) ^ l * es univ u l + rem univ u L := by unfold rem; rw [p2]; ring
  have cl : ∀ l ≤ L, |EU n (fun F => es univ (V F) l) - es univ u l| ≤ 4 ^ (K + 1) * ε := fun l hl =>
    es_close hε r fun B hB => H B (hB.trans hl)
  have d1 : |∑ l ∈ range L, (-1) ^ l * EU n (fun F => es univ (V F) l) - ∑ l ∈ range L, (-1) ^ l * es univ u l| ≤ L * (4 ^ (K + 1) * ε) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l hl => (?_ : _ ≤ 4 ^ (K + 1) * ε)).trans (le_of_eq ?_))
    · rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact cl l (mem_range.1 hl).le
    · rw [sum_const, card_range, nsmul_eq_mul]
  -- the last terms
  have top : es univ u L ≤ 6 ^ L / L.factorial := by
    have k0 : (0 : ℝ) < K + 1 := by positivity
    have b : ∀ a ∈ (univ : Finset (Fin (K + 1))), u a ≤ 6 / (K + 1) := fun a _ => by
      have h1 : u a ≤ β * (Ta K r a).card := by
        rw [hu]; dsimp only
        linarith [Real.add_one_le_exp (-(β * (Ta K r a).card))]
      exact h1.trans ((mul_le_mul_of_nonneg_left (card_Ta r a) hβ).trans hn)
    refine (es_le u0 b L).trans ?_
    rw [card_univ, Fintype.card_fin]
    have c := Nat.choose_le_pow_div (α := ℝ) L (K + 1)
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
    push_cast
    rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ k0.ne']
  have r1 : |EU n fun F => rem univ (V F) L| ≤ 6 ^ L / L.factorial + 4 ^ (K + 1) * ε := by
    refine (abs_EU_le fun F => abs_rem_le (V0 F) (V1 F) L).trans ?_
    have := (abs_le.1 (cl L le_rfl)).2
    linarith
  have r2 : |rem univ u L| ≤ 6 ^ L / L.factorial := (abs_rem_le u0 u1 L).trans top
  rw [s1, s2]
  have e : ∑ l ∈ range L, (-1) ^ l * EU n (fun F => es univ (V F) l) + EU n (fun F => rem univ (V F) L) -
      (∑ l ∈ range L, (-1) ^ l * es univ u l + rem univ u L) =
      (∑ l ∈ range L, (-1) ^ l * EU n (fun F => es univ (V F) l) - ∑ l ∈ range L, (-1) ^ l * es univ u l) +
        ((EU n fun F => rem univ (V F) L) - rem univ u L) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_sub (EU n fun F => rem univ (V F) L) (rem univ u L)
  linarith

theorem stepDegree : StepDegree := by
  intro PN MS k ε hε
  have e0 := Real.exp_pos 1
  have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  refine Pois.pmf_of_gen (I := fun n => Fin n) (fun n r F => degHam F r) e0.le (fun x x0 x1 η hη => ?_) k ε hε
  -- the order of the expansion and the number of classes
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (6 : ℝ) ^ L / L.factorial < η / 8 :=
    ((tendsto_order.1 (FloorSemiring.tendsto_pow_div_factorial_atTop (6 : ℝ))).2 (η / 8) (by positivity)).exists
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4000 * (L + 1) := ⟨_, rfl⟩
  set ε' := η / (4 * ((L + 1) * 4 ^ (K + 1))) with hε'
  have ε'0 : 0 < ε' := by positivity
  obtain ⟨n₁, H⟩ := few_rows PN MS ε'0
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n₂, E⟩ := eventually_atTop.1 (cast.eventually_ge_atTop (max (12 / η) (4000 * (K + 1))))
  refine ⟨max n₁ n₂, fun n hn r => ?_⟩
  have En := E n ((le_max_right _ _).trans hn)
  have En1 := (le_max_left _ _).trans En
  have En2 := (le_max_right _ _).trans En
  have k0 : (0 : ℝ) < K + 1 := by positivity
  have n0 : (0 : ℝ) < n := by linarith
  have nK : (K : ℝ) + 1 ≤ n := by linarith
  have KL : (K : ℝ) = 4000 * (L + 1) := by rw [hK]; push_cast; ring
  set β := (1 - x) * (Real.exp 1 / n) with hβ
  have β0 : 0 ≤ β := mul_nonneg (by linarith) (by positivity)
  have β1 : β ≤ 3 / n := (mul_le_of_le_one_left (by positivity) (by linarith)).trans (div_le_div_of_nonneg_right e3 n0.le)
  have x1' : 1 ≤ (n : ℝ) / (K + 1) := by rw [le_div_iff₀ k0]; linarith
  have main := all_rows (K := K) (ε := ε') x0.le x1.le β0 ε'0.le r L (fun B hB => ?_) ?_
  · have t1 : ((L : ℝ) + 1) * (4 ^ (K + 1) * ε') = η / 4 := by rw [hε']; field_simp
    rw [t1] at main
    -- `n - 1` and `n`
    have t2 : |Real.exp (-(β * (n - 1))) - Real.exp (-((1 - x) * Real.exp 1))| ≤ η / 2 := by
      have bn : β * n = (1 - x) * Real.exp 1 := by rw [hβ]; field_simp
      have e : Real.exp (-(β * (n - 1))) = Real.exp (-((1 - x) * Real.exp 1)) * Real.exp β := by rw [← Real.exp_add, ← bn]; congr 1; ring
      have b1 : β ≤ 1 := β1.trans (by rw [div_le_one n0]; nlinarith)
      have q := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := β) (by rw [abs_of_nonneg β0]; exact b1))).2
      have g : 1 ≤ Real.exp β := Real.one_le_exp β0
      have c0 := Real.exp_pos (-((1 - x) * Real.exp 1))
      have c1 : Real.exp (-((1 - x) * Real.exp 1)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg (by linarith : 0 ≤ 1 - x) e0.le; linarith)
      rw [e, ← mul_sub_one, abs_mul, abs_of_pos c0, abs_of_nonneg (by linarith)]
      have b2 : Real.exp β - 1 ≤ 2 * β := by nlinarith
      have b3 : 2 * β ≤ η / 2 := by
        have : 3 / (n : ℝ) ≤ η / 4 := by
          rw [div_le_iff₀ hη] at En1
          rw [div_le_iff₀ n0]; linarith
        linarith
      exact (mul_le_of_le_one_left (by linarith) c1).trans (b2.trans b3)
    have tri := abs_sub_le (EU n fun F => x ^ degHam F r) (Real.exp (-(β * (n - 1)))) (Real.exp (-((1 - x) * Real.exp 1)))
    linarith
  · refine H n ((le_max_left _ _).trans hn) r (TB K r B) (r_notMem r B) ?_ x x0.le x1.le
    have c : ((TB K r B).card : ℝ) ≤ L * (n / (K + 1) + 1) := by
      rw [card_TB, Nat.cast_sum]
      refine (sum_le_sum fun a _ => card_Ta r a).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hB) (by positivity)
    have c2 : (L : ℝ) * (n / (K + 1) + 1) + 1 ≤ n / 1000 := by
      have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have a1 : (L : ℝ) * (n / (K + 1)) ≤ n / 4000 := by
        rw [← mul_div_assoc, div_le_div_iff₀ k0 (by norm_num)]
        have : (L : ℝ) * 4000 ≤ K + 1 := by rw [KL]; linarith
        have := mul_le_mul_of_nonneg_left this n0.le
        linarith
      have a2 : (L : ℝ) + 1 ≤ n / 4000 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have : (1000 * ((TB K r B).card + 1) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · calc β * (n / (K + 1) + 1) ≤ 3 / n * (2 * (n / (K + 1))) := mul_le_mul β1 (by linarith) (by positivity) (by positivity)
      _ = 6 / (K + 1) := by field_simp; norm_num

end

end HamRows.Deg
