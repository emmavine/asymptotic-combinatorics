module

public import Decomp.Thin.Assembly
public import Decomp.Round.Regular

@[expose] public section

/-!
# Private sectors

`private_sectors`: `p` disjoint sparse sectors in the support of one sector, and the energy of the union of their supports. This is the
form in which the sparsification is used for the first phase.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector

noncomputable section

/-- **Private sectors.** -/
theorem private_sectors (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ K : ℝ, 0 < K ∧ ∀ γ c : ℝ, 0 < γ → 0 ≤ c →
    ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ) (p : ℕ) (g : ℝ),
      IsSector a B D F nn n Y → (p : ℝ) ≤ (n : ℝ) ^ c → (n : ℝ) ^ γ ≤ g → g ≤ (n : ℝ) ^ F → (∀ x y, p * g * Y x y ≤ 1) →
      ∃ A : Fin p → α → β → Prop, (∀ k k' x y, A k x y → A k' x y → k = k') ∧
        (∀ k, Sparse K (min (a / 2) (γ / 16)) (B + 1) D (F + 1) nn n g Y (A k)) ∧
        ∀ f, En (ones fun x y => ∃ k, A k x y) f ≤ 2 * p * g * En Y f := by
  obtain ⟨K, K0, hK⟩ := sparsification a B D F ha hB hD hF
  refine ⟨K, K0, fun γ c hγ hc nn => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hK γ c hγ hc nn
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (ev_ge 40 (show 0 < γ / 8 by linarith)))
  refine ⟨max n₀ n₁, fun n hn α β _ _ _ _ Y p g hY hp hg hgF hpg => ?_⟩
  obtain ⟨n1, h40⟩ := hn₁ n ((le_max_right _ _).trans hn)
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r0 : (0 : ℝ) < n := by linarith
  have g0 : 0 < g := (rpow_pos n1 _).trans_le hg
  obtain ⟨A, hdis, hS⟩ := hn₀ n ((le_max_left _ _).trans hn) (Fin p) (fun _ => α) (fun _ => β) (fun _ => Y) (fun _ => g) (α × β) (fun _ x y => (x, y))
    (by rw [Fintype.card_fin]; exact hp) (fun _ => hY) (fun _ => hg) (fun _ => hgF) (fun _ q => by
      refine le_trans ?_ (Real.one_le_rpow r1 hc)
      have : (univ.filter fun e : α × β => Y e.1 e.2 ≠ 0 ∧ (e.1, e.2) = q) ⊆ {q} := fun e he => mem_singleton.2 (mem_filter.1 he).2.2
      exact_mod_cast (card_le_card this).trans_eq (card_singleton q)) (fun q => by
      have e : ∀ _k : Fin p, ∑ x, ∑ y, (if (x, y) = q then g * Y x y else 0) = g * Y q.1 q.2 := fun _ => by
        rw [← Fintype.sum_prod_type' (f := fun x y => if (x, y) = q then g * Y x y else 0)]
        exact (sum_eq_single q (fun e _ he => if_neg he) (by simp)).trans (if_pos rfl)
      rw [sum_congr rfl fun k _ => e k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact hpg _ _)
  refine ⟨A, fun k k' x y h h' => (Sigma.mk.inj (hdis k x y k' x y h h' rfl)).1, hS, fun f => ?_⟩
  have σ : 40 * g ^ (-(1 / 8) : ℝ) ≤ 1 := by
    have h1 : g ^ (-(1 / 8) : ℝ) ≤ (n : ℝ) ^ (-(γ / 8)) := by
      refine (Real.rpow_le_rpow_of_nonpos (rpow_pos n1 _) hg (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul r0.le]; congr 1; ring
    have h2 : 40 * (n : ℝ) ^ (-(γ / 8)) ≤ 1 := by
      rw [Real.rpow_neg r0.le, ← div_eq_mul_inv, div_le_one (rpow_pos n1 _)]; exact h40
    linarith
  have each : ∀ k, En (ones (A k)) f ≤ 2 * g * En Y f := fun k => by
    have E0 := En_nonneg hY.bisto.nonneg f
    have h1 := (abs_le.1 ((hS k).energy f)).2
    have h2 := mul_le_mul_of_nonneg_right σ E0
    rw [En_ones (A k) g0.ne', mul_comm 2 g, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) g0.le
  calc En (ones fun x y => ∃ k, A k x y) f ≤ En (fun x y => ∑ k, ones (A k) x y) f := En_mono (fun x y => by
        have nn : ∀ k ∈ (univ : Finset (Fin p)), 0 ≤ ones (A k) x y := fun k _ => ones_nonneg _ _ _
        unfold ones
        split_ifs with h
        · obtain ⟨k, hk⟩ := h
          exact (show (1 : ℝ) = ones (A k) x y from (if_pos hk).symm).le.trans (single_le_sum nn (mem_univ k))
        · exact sum_nonneg nn) f
    _ = ∑ k, En (ones (A k)) f := by
        simp only [En, sum_mul]
        rw [sum_comm]
        rw [sum_congr rfl fun x _ => sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
    _ ≤ ∑ _k : Fin p, 2 * g * En Y f := sum_le_sum fun k _ => each k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end

end Decomp.Thin
