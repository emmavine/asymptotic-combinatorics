module

public import SteinerMatchings.Signs.Balance

@[expose] public section

/-! Contrasting second moments on two complementary sets of slots. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n J : ℕ} {τ η : ℝ} {q : Word d n → ℝ}

theorem square_expansion (q : Word d n → ℝ) (F : Fin J → Word d n → ℝ) :
    av q (fun x => (∑ i, F i x)^2) = ∑ i, ∑ j, av q (fun x => F i x * F j x) := by
  simp only [sq, sum_mul_sum, av_sum]

theorem square_upper (q : Word d n → ℝ) (hq : DistinctLaw q) (F : Fin J → Word d n → ℝ) :
    av q (fun x => (∑ i, F i x)^2) ≤ (J : ℝ) * ∑ i, av q (fun x => (F i x)^2) := by
  rw [← av_sum, ← av_mul]
  exact av_mono hq fun x => by
    simpa only [card_univ, Fintype.card_fin] using sum_sq_bound univ (fun i => F i x)

theorem diagonal_sum (J : ℕ) (u v : ℝ) :
    ∑ i : Fin J, ∑ j : Fin J, ((if i = j then u else 0) - v) =
      (J : ℝ) * (u - J * v) := by
  simp [sum_sub_distrib, mul_sub]

namespace SignFamily

variable (A : SignFamily q J)

/-- The signed sum over the larger set of slots. -/
def first (s : Finset (Fin d)) (x : Word d n) : ℝ :=
  ∑ i, A.target i * entry (A.col i) s x

/-- The sum over the remaining two slots. -/
def second (s : Finset (Fin d)) (x : Word d n) : ℝ :=
  ∑ i, entry (A.col i) s x

theorem pair_unit (i j : Fin J) (z : Fin n) : |A.col i z * A.col j z| = 1 := by
  rw [abs_mul, A.unit, A.unit, one_mul]

theorem first_unit (i : Fin J) (s : Finset (Fin d)) (x : Word d n) :
    |A.target i * entry (A.col i) s x| = 1 := by
  rw [abs_mul, A.unit_target, entry_unit (A.unit i), one_mul]

theorem crossing (i j : Fin J) (s : Finset (Fin d)) :
    av q (fun x => (A.target i * entry (A.col i) s x) * (A.target j * entry (A.col j) s x)) =
      (A.target i * A.target j) * moment q (fun z => A.col i z * A.col j z) s := by
  rw [moment, ← av_mul]
  apply av_congr
  intro x
  rw [entry_pair]
  ring

theorem first_lower (h : Scale d n τ η) (hq : DistinctLaw q) (hA : Balanced A)
    (s : Finset (Fin d)) (hs : 3 ≤ s.card) (hp : s.card < d) :
    (J : ℝ) * (n - J * (1 / 50 : ℝ)) ≤
      (n : ℝ) * av q (fun x => (A.first s x)^2) := by
  let F := fun (i : Fin J) (x : Word d n) => A.target i * entry (A.col i) s x
  change _ ≤ (n : ℝ) * av q (fun x => (∑ i, F i x)^2)
  rw [square_expansion, ← diagonal_sum, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    have hu (x : Word d n) : F i x * F i x = 1 := sign_mul (A.first_unit i s x)
    simp only [if_true, hu, av_const hq, mul_one]
    linarith
  · rw [if_neg hij, zero_sub]
    have hu := moment_balanced h hq (A.pair_unit i j) (hA.pair i j hij) s hs hp
    apply neg_le_of_abs_le
    unfold F
    rw [A.crossing, abs_mul, abs_of_pos h.npos, abs_mul, abs_mul, A.unit_target,
      A.unit_target, one_mul, one_mul]
    exact hu

theorem second_exact (h : Scale d n τ η) (hq : DistinctLaw q) (hA : Balanced A)
    (a b : Fin d) (hab : a ≠ b) :
    ((n : ℝ) - 1) * av q (fun x => (A.second {a, b} x)^2) = (J : ℝ) * (n - J) := by
  let F := fun (i : Fin J) (x : Word d n) => entry (A.col i) {a, b} x
  change ((n : ℝ) - 1) * av q (fun x => (∑ i, F i x)^2) = _
  rw [square_expansion, mul_sum]
  have he := diagonal_sum J (n : ℝ) 1
  rw [mul_one] at he
  rw [← he]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    have hu (x : Word d n) : F i x * F i x = 1 := sign_mul (entry_unit (A.unit i) _ x)
    simp only [if_true, hu, av_const hq, mul_one]
  · rw [if_neg hij, zero_sub]
    have hu := moment_two hq h.dn h.dim (A.pair_unit i j) (hA.pair i j hij) a b hab
    have hp : entry (fun z => A.col i z * A.col j z) {a, b} =
        fun x => F i x * F j x := funext (entry_pair _ _ _)
    rw [moment, hp] at hu
    exact hu

theorem term_difference (i : Fin J) (s : Finset (Fin d)) (x : Word d n) :
    (A.target i * entry (A.col i) s x - entry (A.col i) sᶜ x)^2 =
      2 * |entry (A.col i) univ x - A.target i| := by
  have ha := entry_unit (A.unit i) s x
  have hb := entry_unit (A.unit i) sᶜ x
  have he : entry (A.col i) s x * entry (A.col i) sᶜ x = entry (A.col i) univ x :=
    prod_mul_prod_compl s (fun b => A.col i (x b))
  rw [sign_dist_sq (A.first_unit i s x) hb]
  have hc : (A.target i * entry (A.col i) s x - entry (A.col i) sᶜ x) *
      entry (A.col i) s x = A.target i - entry (A.col i) univ x := by
    rw [sub_mul, mul_assoc, sign_mul ha, mul_one, mul_comm (entry (A.col i) sᶜ x), he]
  rw [abs_sub_comm (entry (A.col i) univ x), ← hc, abs_mul, ha, mul_one]

theorem difference_upper (hq : DistinctLaw q) (s : Finset (Fin d)) :
    (n : ℝ) * av q (fun x => (A.first s x - A.second sᶜ x)^2) ≤ (J : ℝ)^2 / 64 := by
  let F := fun (i : Fin J) (x : Word d n) =>
    A.target i * entry (A.col i) s x - entry (A.col i) sᶜ x
  have he (x : Word d n) : A.first s x - A.second sᶜ x = ∑ i, F i x := by
    rw [first, second, ← sum_sub_distrib]
  simp only [he]
  apply (mul_le_mul_of_nonneg_left (square_upper q hq F) (Nat.cast_nonneg n)).trans
  rw [mul_left_comm, mul_sum]
  calc
    _ ≤ (J : ℝ) * ∑ _ : Fin J, (1 / 64 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg J)
      apply sum_le_sum
      intro i _
      have hh := A.budget i
      unfold defect at hh
      simp only [F, A.term_difference, av_mul]
      linarith
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end SignFamily

end

end SteinerMatchings.Signs
