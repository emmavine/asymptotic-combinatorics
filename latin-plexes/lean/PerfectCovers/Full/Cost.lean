module

public import NearTransversals.MixedAverage
public import NearTransversals.RowKinds

@[expose] public section

/-! At a fixed degree the cost has no reward for duplicated triples. Adapted from RowLaw and RowProcess. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

structure SmallBudget (n N : ℕ) (β R : ℝ) (D : L → ℝ) : Prop extends Charge β R D where
  scale : SmallScale n N β
  alphabet : Fintype.card L ≤ 3*n
  mean : R * ∑ x, D x ≤ 24*n*β

variable {n N k : ℕ} {β R : ℝ} {D : L → ℝ} {μ : Finset L → ℝ}

theorem SmallBudget.cost_le (h : SmallBudget n N β R D) {E : Finset L} (he : E.card ≤ 3*N) :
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

theorem SmallBudget.packet_bound (h : Law n R k μ) (b : SmallBudget n N β R D) {E : Finset L}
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

def unitCost (β R : ℝ) (D : L → ℝ) (H : Finset (Finset L)) (S : Finset L) : ℝ :=
  packet (cost β R D (visited H)) S + flag (S.card = 2) * R

theorem unitCost_nonneg (h : Charge β R D) (H : Finset (Finset L)) (S : Finset L) :
    0 ≤ unitCost β R D H S :=
  add_nonneg (packet_nonneg (h.pos_cost _) _) (mul_nonneg (flag_nonneg _) h.rpos.le)

theorem unitCost_mean (h : Law n R k μ) (b : SmallBudget n N β R D)
    {H : Finset (Finset L)} (he : (visited H).card ≤ 3*N) :
    ∑ S, μ S * unitCost β R D H S ≤ 65536 := by
  have hp : (∑ S, μ S * flag (S.card=2)) * R ≤ 1 := (le_div_iff₀ b.rpos).mp h.pairMass
  simp only [unitCost, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  linarith only [b.packet_bound h he, hp]

section Process

def scanCost (β R : ℝ) (D : L → ℝ) (σ : Ranking I)
    (A : I → Finset L) (i : I) := unitCost β R D (history A σ i) (A i)

def scan (β R : ℝ) (D : L → ℝ) (μ : I → Finset L → ℝ) (σ : Ranking I)
    (i : I) (A : I → Finset L) :=
  if (visited (history A σ i)).card ≤ 3 * Fintype.card I then
    μ i (A i) * scanCost β R D σ A i
  else 0

variable {ν : I → Finset L → ℝ} {ks : I → ℕ}

theorem scan_sequential (h : ∀ i, Law n R (ks i) (ν i))
    (b : SmallBudget n (Fintype.card I) β R D) (σ : Ranking I) :
    NearTransversals.Reveal.Sequential σ 65536 (scan β R D ν σ) where
  nonneg i A := by
    unfold scan
    split
    · exact mul_nonneg ((h i).nonneg _) (unitCost_nonneg b.toCharge _ _)
    · exact le_rfl
  past i j hij A S := by
    have hn : j ≠ i := fun e => hij.ne (congrArg σ e)
    simp only [scan, scanCost, history_update A σ hij.le, update_of_ne hn]
  bound i A := by
    have he (S : Finset L) := history_update A σ (i := i) le_rfl S
    simp only [scan, scanCost, he, update_self]
    by_cases hc : (visited (history A σ i)).card ≤ 3*Fintype.card I
    · simp only [if_pos hc]
      exact unitCost_mean (h i) b hc
    · simp [hc]

theorem scan_bound (h : ∀ i, Law n R (ks i) (ν i))
    (b : SmallBudget n (Fintype.card I) β R D) (σ : Ranking I) :
    ∑ A, mass ν A * (∏ i, scanCost β R D σ A i) ≤ 65536^Fintype.card I := by
  refine le_trans (le_of_eq ?_) ((scan_sequential h b σ).sum (by norm_num))
  apply sum_congr rfl
  intro A _
  by_cases hp : mass ν A = 0
  · obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hp
    rw [hp, zero_mul, prod_eq_zero hi (show scan β R D ν σ i A = 0 by simp [scan, he])]
  have hs := (ordinary_of_mass h hp).short
  rw [mass, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (if_pos (visited_card hs σ i)).symm

theorem average_scan_bound (h : ∀ i, Law n R (ks i) (ν i))
    (b : SmallBudget n (Fintype.card I) β R D) :
    ∑ A, mass ν A * (𝔼 σ : Ranking I, ∏ i, scanCost β R D σ A i) ≤
      65536^Fintype.card I := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty fun σ _ => scan_bound h b σ

end Process

end Full

end

end PerfectCovers
