module

public import DenseHost.OpNorm
public import DenseHost.Encoding
public import OneFactorizations.Inclusion.Basic

@[expose] public section

/-!
# The class of hosts is not empty, and what it excludes

* `complement_norm`: the complement of an `s`-regular graph satisfies `‖R‖ ≤ (s+1)/g`, `g = N - 1 - s`;
* `host_complement`: hence it is a host for `N` large if `s + 1 ≤ N^(1-δ)/2`; `host_complete`: the complete graph;
* `one_le_opNorm_of_bipartite`: a bipartite regular graph has `‖R‖ ≥ 1` and is never a host (`N ≥ 2`);
* `IsHost.mono`: the class grows when `c₀` or `δ` decreases, so that `δ < 1/10` is no restriction.
-/

namespace DenseHost

open Finset Matrix
open scoped Classical

noncomputable section

variable {N : ℕ}

theorem IsHost.mono {c₀ c₀' δ δ' : ℝ} {G : SimpleGraph (Fin N)} {g : ℕ} (hN : 1 ≤ N) (hc : c₀' ≤ c₀)
    (hδ : δ' ≤ δ) (h : IsHost c₀ δ G g) : IsHost c₀' δ' G g where
  regular := h.regular
  dense := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans h.dense
  norm_le := h.norm_le.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith))

theorem sum_adj {G : SimpleGraph (Fin N)} {g : ℕ} (h : IsRegular G g) (u : Fin N) : ∑ v, adj G u v = g := by
  simp only [adj, of_apply, sum_boole]
  exact_mod_cast h u

theorem adj_symm (G : SimpleGraph (Fin N)) (u v : Fin N) : adj G u v = adj G v u := by
  simp only [adj, of_apply, G.adj_comm]

theorem adj_nonneg (G : SimpleGraph (Fin N)) (u v : Fin N) : 0 ≤ adj G u v := by
  simp only [adj, of_apply]; split_ifs <;> norm_num

/-- `‖A_F‖ ≤ s` for an `s`-regular graph. -/
theorem opNorm_adj_le {F : SimpleGraph (Fin N)} {s : ℕ} (h : IsRegular F s) : opNorm (adj F) ≤ s := by
  refine (opNorm_le_iff _ (Nat.cast_nonneg s)).2 fun x => ?_
  have h1 : ∀ u, (∑ v, adj F u v * x v) ^ 2 ≤ s * ∑ v, adj F u v * x v ^ 2 := by
    intro u
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun v => Real.sqrt (adj F u v)) (fun v => Real.sqrt (adj F u v) * x v)
    have e1 : ∀ v, Real.sqrt (adj F u v) * (Real.sqrt (adj F u v) * x v) = adj F u v * x v := by
      intro v; rw [← mul_assoc, Real.mul_self_sqrt (adj_nonneg _ _ _)]
    have e2 : ∀ v, (Real.sqrt (adj F u v) * x v) ^ 2 = adj F u v * x v ^ 2 := by
      intro v; rw [mul_pow, Real.sq_sqrt (adj_nonneg _ _ _)]
    simp only [e1, e2, Real.sq_sqrt (adj_nonneg _ _ _)] at hc
    rwa [sum_adj h] at hc
  refine (sum_le_sum fun u _ => h1 u).trans_eq ?_
  rw [← mul_sum, sum_comm]
  have e : ∀ v, ∑ u, adj F u v * x v ^ 2 = s * x v ^ 2 := by
    intro v
    rw [← sum_mul]
    simp only [fun u => adj_symm F u v]
    rw [sum_adj h]
  simp only [e, ← mul_sum]
  ring

/-- The complement of an `s`-regular graph has `R = -(1/g) (1 + A_F) (I - J/N)`. -/
theorem centred_compl {F : SimpleGraph (Fin N)} {s g : ℕ} (h : IsRegular F s) (hg : s + g + 1 = N) (hg0 : 0 < g) :
    centred Fᶜ g = (-(g : ℝ)⁻¹) •
      (proj N + adj F * proj N) := by
  have hN : (N : ℝ) = s + g + 1 := by exact_mod_cast hg.symm
  have hN0 : (N : ℝ) ≠ 0 := by rw [hN]; positivity
  have hg' : (g : ℝ) ≠ 0 := by positivity
  ext u v
  have e : (adj F * proj N) u v = adj F u v - s / N := by
    rw [Matrix.mul_apply]
    have e1 : ∀ w, adj F u w * proj N w v = (if w = v then adj F u w else 0) - adj F u w * (1 / N) := by
      intro w; simp only [proj, of_apply]; split_ifs <;> ring
    rw [sum_congr rfl fun w _ => e1 w, sum_sub_distrib, ← sum_mul, sum_adj h, sum_ite_eq' univ v]
    simp only [mem_univ, if_true]
    ring
  rw [Matrix.smul_apply, Matrix.add_apply, e]
  simp only [centred, adj, proj, of_apply, smul_eq_mul, SimpleGraph.compl_adj]
  by_cases h1 : u = v
  · subst h1
    simp only [ne_eq, not_true_eq_false, false_and, if_false, if_true, SimpleGraph.irrefl]
    field_simp
    rw [hN]; ring
  · by_cases h2 : F.Adj u v
    · simp only [h1, h2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, if_false, if_true]
      field_simp
      rw [hN]; ring
    · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, if_false, if_true]
      field_simp
      rw [hN]; ring

/-- `‖R‖ ≤ (s+1)/g` for the complement of an `s`-regular graph. -/
theorem complement_norm {F : SimpleGraph (Fin N)} {s g : ℕ} (h : IsRegular F s) (hg : s + g + 1 = N) (hg0 : 0 < g) :
    opNorm (centred Fᶜ g) ≤ ((s : ℝ) + 1) / g := by
  rw [centred_compl h hg hg0, opNorm_smul, abs_neg, abs_of_pos (by positivity)]
  have h1 := opNorm_proj_le (N := N)
  have h2 : opNorm (adj F * proj N) ≤ s := by
    refine (opNorm_mul_le _ _).trans ?_
    calc _ ≤ (s : ℝ) * 1 := mul_le_mul (opNorm_adj_le h) h1 (opNorm_nonneg _) (Nat.cast_nonneg _)
      _ = s := mul_one _
  have h3 := (opNorm_add_le (proj N) (adj F * proj N)).trans (add_le_add h1 h2)
  rw [div_eq_inv_mul, add_comm (s : ℝ)]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The complement of a sparse regular graph is a host: `s + 1 ≤ N^(1-δ)/2` and `2 (s + 1) ≤ N` suffice. No other
property of the sparse graph is used. -/
theorem host_complement {δ : ℝ} {F : SimpleGraph (Fin N)} {s g : ℕ} (h : IsRegular F s)
    (hg : s + g + 1 = N) (hs : 2 * (s + 1) ≤ N) (hs' : (s : ℝ) + 1 ≤ (N : ℝ) ^ (1 - δ) / 2) :
    IsHost (1 / 2) δ Fᶜ g := by
  have hg0 : 0 < g := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh : (N : ℝ) / 2 ≤ g := by
    have : N ≤ 2 * g := by omega
    have : (N : ℝ) ≤ 2 * g := by exact_mod_cast this
    linarith
  refine ⟨?_, by linarith, (complement_norm h hg hg0).trans ?_⟩
  · rw [isRegular_iff] at h ⊢
    have := OneFactorizations.Inclusion.compl_mem_regs (by omega) h
    rwa [show N - 1 - s = g by omega] at this
  · have hg1 : (0 : ℝ) < g := by exact_mod_cast hg0
    rw [div_le_iff₀ hg1]
    calc (s : ℝ) + 1 ≤ (N : ℝ) ^ (1 - δ) / 2 := hs'
      _ = (N : ℝ) ^ (-δ) * (N / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]; ring
      _ ≤ (N : ℝ) ^ (-δ) * g := mul_le_mul_of_nonneg_left hh (by positivity)

theorem isRegular_bot : IsRegular (⊥ : SimpleGraph (Fin N)) 0 := by
  intro v; simp

/-- The complete graph is a host as soon as `2 ≤ N^(1-δ)`. -/
theorem host_complete {δ : ℝ} (hN : 2 ≤ N) (h : 2 ≤ (N : ℝ) ^ (1 - δ)) :
    IsHost (1 / 2) δ (⊤ : SimpleGraph (Fin N)) (N - 1) := by
  have := host_complement (δ := δ) (g := N - 1) (isRegular_bot (N := N)) (by omega) (by omega)
    (by push_cast; linarith)
  rwa [compl_bot] at this

/-! ## Bipartite graphs are excluded -/

/-- A bipartite regular graph has `‖R‖ ≥ 1`: the vector `±1` is an eigenvector for `-1`. -/
theorem one_le_opNorm_of_bipartite {G : SimpleGraph (Fin N)} {g : ℕ} (hN : 0 < N) (hg : 0 < g) (h : IsRegular G g)
    (S : Fin N → Prop) (hS : ∀ u v, G.Adj u v → (S u ↔ ¬S v)) : 1 ≤ opNorm (centred G g) := by
  set x : Fin N → ℝ := fun u => if S u then 1 else -1 with hx
  have hx2 : ∀ u, x u ^ 2 = 1 := fun u => by simp only [hx]; split_ifs <;> norm_num
  have hA : ∀ u, ∑ v, adj G u v * x v = -g * x u := by
    intro u
    have : ∀ v, adj G u v * x v = adj G u v * -x u := by
      intro v
      by_cases huv : G.Adj u v
      · have := hS u v huv
        by_cases h1 : S u <;> by_cases h2 : S v <;> simp_all
      · simp [adj, huv]
    rw [sum_congr rfl fun v _ => this v, ← sum_mul, sum_adj h]; ring
  have hsum : ∑ v, x v = 0 := by
    have h1 : ∑ u, ∑ v, adj G u v * x v = -g * ∑ u, x u := by simp only [hA, ← mul_sum]
    rw [sum_comm] at h1
    have h2 : ∀ v, ∑ u, adj G u v * x v = g * x v := by
      intro v; rw [← sum_mul]; simp only [fun u => adj_symm G u v]; rw [sum_adj h]
    simp only [h2, ← mul_sum] at h1
    have : (0 : ℝ) < g := by exact_mod_cast hg
    nlinarith
  have h0 := (opNorm_le_iff (centred G g) (opNorm_nonneg _)).1 le_rfl x
  have e : ∀ u, ∑ v, centred G g u v * x v = -x u := by
    intro u
    have hg' : (g : ℝ) ≠ 0 := by positivity
    have : ∀ v, centred G g u v * x v = (adj G u v * x v) / g - x v / N := by
      intro v; simp only [centred, of_apply]; ring
    rw [sum_congr rfl fun v _ => this v, sum_sub_distrib, ← sum_div, ← sum_div, hA, hsum]
    field_simp; ring
  simp only [e, neg_sq, hx2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : 1 ≤ opNorm (centred G g) ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith [opNorm_nonneg (centred G g)]

theorem not_host_of_bipartite {c₀ δ : ℝ} (hc : 0 < c₀) (hδ : 0 < δ) {G : SimpleGraph (Fin N)} {g : ℕ} (hN : 2 ≤ N)
    (S : Fin N → Prop) (hS : ∀ u v, G.Adj u v → (S u ↔ ¬S v)) : ¬IsHost c₀ δ G g := by
  intro h
  have hN' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hg : 0 < g := by
    have h1 := h.dense
    have : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  have h1 := (one_le_opNorm_of_bipartite (by omega) hg h.regular S hS).trans h.norm_le
  have h2 := Real.rpow_lt_one_of_one_lt_of_neg hN' (neg_lt_zero.2 hδ)
  linarith

end

end DenseHost
