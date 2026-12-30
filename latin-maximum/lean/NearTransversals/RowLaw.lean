module

public import NearTransversals.RowCost
public import NearTransversals.MomentBounds

@[expose] public section

/-!
# Positive row measures

The laws need not be normalized. All bounds below concern prescribed
letters in the support, with a separate bound for coinciding entries
inside one row.
-/

namespace NearTransversals.Reveal

open Finset
open scoped Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]

structure Law (n : ℕ) (R : ℝ) (k : ℕ) (μ : Finset L → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ μ S
  shape : ∀ S, μ S ≠ 0 → Shape k S
  total : ∑ S, μ S ≤ 6
  marginal : ∀ x, ∑ S, μ S * flag (x ∈ S) ≤ 18/n
  two : ∀ x y, x ≠ y → ∑ S, μ S * flag (x ∈ S ∧ y ∈ S) ≤ 36/(n:ℝ)^2
  pairMass : ∑ S, μ S * flag (S.card = 2) ≤ 1/R
  repeated : ∑ S, μ S * flag (Repeated k S) ≤ 6/n
  repeatedAt : ∀ x, ∑ S, μ S * flag (Repeated k S) * flag (x ∈ S) ≤ 6/(n:ℝ)^2

structure Budget (n N : ℕ) (β R : ℝ) (D : L → ℝ) : Prop extends Charge β R D where
  scale : SmallScale n N β
  rle : R ≤ N
  alphabet : Fintype.card L ≤ 3*n
  mean : R * ∑ x, D x ≤ 24*n*β

variable {n N k : ℕ} {β R : ℝ} {D : L → ℝ} {μ : Finset L → ℝ}

theorem sum_flags {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i = ∑ i, flag (i ∈ s) * f i := by
  classical
  simp only [flag, ite_mul, one_mul, zero_mul, ← sum_filter]
  simp

theorem single_sum (μ : Finset L → ℝ) (P : L → ℝ) :
    ∑ S, μ S * (∑ x ∈ S, P x) = ∑ x, (∑ S, μ S * flag (x ∈ S)) * P x := by
  have he (S : Finset L) := sum_flags S P
  simp only [show ∀ S : Finset L, ∑ x ∈ S, P x = ∑ x, flag (x ∈ S) * P x from he, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem two_sum (μ : Finset L → ℝ) (P : L → ℝ) :
    ∑ S, μ S * (∑ x ∈ S, ∑ y ∈ S.erase x, P x * P y) =
      ∑ x, ∑ y, (∑ S, μ S * flag (x ∈ S ∧ y ∈ S ∧ y ≠ x)) * (P x * P y) := by
  have he (S : Finset L) : ∑ x ∈ S, ∑ y ∈ S.erase x, P x * P y =
      ∑ x, ∑ y, flag (x ∈ S ∧ y ∈ S ∧ y ≠ x) * (P x * P y) := by
    rw [sum_flags]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_flags, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ S
    · simp [hx, flag, and_comm]
    · simp [hx, flag]
  simp only [he, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cost_sum (β R : ℝ) (D : L → ℝ) (E : Finset L) (hp : 0 < β) :
    ∑ x, cost β R D E x = Fintype.card L + β⁻¹*(R*∑ x,D x) + E.card * (β⁻¹)^2 := by
  have hf : ∑ x, flag (x ∈ E) = (E.card:ℝ) := by
    simpa using (sum_flags E (fun _ => 1)).symm
  simp only [cost, mul_add, inv_mul_cancel₀ hp.ne', sum_add_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, hf]

theorem Budget.cost_le (h : Budget n N β R D) {E : Finset L} (he : E.card ≤ 3*N) :
    ∑ x, cost β R D E x ≤ 30*n := by
  have hp := h.pos
  have hu : (Fintype.card L:ℝ) ≤ 3*n := by exact_mod_cast h.alphabet
  have hv : (E.card:ℝ) ≤ 3*N := by exact_mod_cast he
  rw [cost_sum β R D E h.pos]
  calc
    _ ≤ 3*n + β⁻¹*(24*n*β) + (3*N:ℝ)*(β⁻¹)^2 := by
      have := h.mean
      gcongr
    _ = _ := by rw [← h.scale.square]; field_simp; ring

theorem Law.one_bound (h : Law n R k μ) {P : L → ℝ} (hp : ∀ x, 0 ≤ P x) :
    ∑ S, μ S * (∑ x ∈ S, P x) ≤ 18/n * ∑ x, P x := by
  rw [single_sum, mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h.marginal x) (hp _)

theorem Law.two_bound (h : Law n R k μ) {P : L → ℝ} (hp : ∀ x, 0 ≤ P x) :
    ∑ S, μ S * (∑ x ∈ S, ∑ y ∈ S.erase x, P x * P y) ≤
      36/(n:ℝ)^2 * (∑ x, P x)^2 := by
  rw [two_sum, pow_two (∑ x, P x), sum_mul, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hp x) (hp y))
  by_cases e : y = x
  · subst y
    simp [flag]
    positivity
  simp only [e, ne_eq, not_false_eq_true, and_true]
  exact h.two x y (Ne.symm e)

theorem Law.packet_bound (h : Law n R k μ) (b : Budget n N β R D) {E : Finset L}
    (he : E.card ≤ 3*N) :
    ∑ S, μ S * packet (cost β R D E) S ≤ 32946 := by
  have hn : (0:ℝ) < n := by exact_mod_cast b.scale.order
  have hp := b.toCharge.pos_cost E
  have ht := b.cost_le he
  have h1 := (h.one_bound hp).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have h2 := (h.two_bound hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => hp _) ht 2) (by positivity))
  simp only [packet, mul_add, mul_one, sum_add_distrib]
  exact (add_le_add (add_le_add h.total h1) h2).trans_eq (by field_simp; ring)

end

end NearTransversals.Reveal
