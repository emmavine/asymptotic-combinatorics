module

public import DenseHost.Blocks.Plan

@[expose] public section

/-!
# The step `StepLam`: the labellings of `C_k` and `N_k` are typical, with exact values of `Lam`
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {κ : Type}

lemma sum_pl4 (f : Pl N k → Pl N k → Pl N k → Pl N k → ℝ) :
    (∑ a, ∑ b, ∑ a', ∑ b', f a b a' b') =
      ∑ v, ∑ w, ∑ u, ∑ u', ∑ i, ∑ j, ∑ i', ∑ j', f (v, i) (w, j) (u, i') (u', j') := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  calc ∑ i, ∑ j, ∑ u, ∑ i', ∑ u', ∑ j', f (v, i) (w, j) (u, i') (u', j')
      = ∑ i, ∑ j, ∑ u, ∑ u', ∑ i', ∑ j', f (v, i) (w, j) (u, i') (u', j') :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_comm
    _ = ∑ u, ∑ u', ∑ i, ∑ j, ∑ i', ∑ j', f (v, i) (w, j) (u, i') (u', j') := by
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]

variable {G : SimpleGraph (Fin N)} {g c : ℕ} {f : Fin k → κ}

lemma card_fibre (hG : IsRegular G g) (hf : ∀ i, (univ.filter fun i' => f i' = f i).card = c) (a : Pl N k) :
    Ms (fun b : Pl N k => f b.2) a = N * c ∧ dg' G (fun b : Pl N k => f b.2) a = g * c := by
  constructor
  · unfold Ms
    have : (univ.filter fun b : Pl N k => f b.2 = f a.2) =
        (univ : Finset (Fin N)) ×ˢ (univ.filter fun i => f i = f a.2) := by
      ext b; simp
    rw [this, card_product, card_univ, Fintype.card_fin, hf]
  · unfold dg'
    have : (univ.filter fun b : Pl N k => LK G (fun b : Pl N k => f b.2) a b) =
        (univ.filter (G.Adj a.1)) ×ˢ (univ.filter fun i => f i = f a.2) := by
      ext b
      rw [mem_filter, mem_product, mem_filter, mem_filter]
      simp only [mem_univ, true_and, LK]
      exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
    rw [this, card_product, hG, hf]

/-- The number of pairs of potential double links, for a labelling by the half-edge. -/
lemma Lam_fibre (hG : IsRegular G g) (hf : ∀ i, (univ.filter fun i' => f i' = f i).card = c) (p : ℝ) (Q : ℕ)
    (hQ : (∑ i, ∑ j, ∑ i', ∑ j', if i ≠ j ∧ i' ≠ j' ∧ f i = f i' ∧ f j = f j' then 1 else 0) = Q) :
    Lam G p (fun b : Pl N k => f b.2) = (N * g * Q : ℝ) / (p ^ 2 * (N * c : ℕ) ^ 2) / 4 := by
  set x : ℝ := 1 / (p ^ 2 * ((N * c : ℕ) * (N * c : ℕ))) with hx
  unfold Lam
  congr 1
  rw [sum_pl4]
  have key : ∀ v w u u' : Fin N, ∀ i j i' j' : Fin k,
      (if ((v, i) : Pl N k) ≠ (w, j) ∧ v = w ∧ ((u, i') : Pl N k) ≠ (u', j') ∧ u = u' ∧
          LK G (fun b : Pl N k => f b.2) (v, i) (u, i') ∧ LK G (fun b : Pl N k => f b.2) (w, j) (u', j') then
        1 / (p ^ 2 * (Ms (fun b : Pl N k => f b.2) (v, i) * Ms (fun b : Pl N k => f b.2) (w, j) : ℝ)) else 0) =
      if v = w then (if u = u' then (if G.Adj v u then
        x * (if i ≠ j ∧ i' ≠ j' ∧ f i = f i' ∧ f j = f j' then 1 else 0) else 0) else 0) else 0 := by
    intro v w u u' i j i' j'
    by_cases h1 : v = w
    · subst h1
      by_cases h2 : u = u'
      · subst h2
        by_cases h3 : G.Adj v u
        · simp only [if_pos h3, LK, ne_eq, Prod.mk.injEq, true_and, h3, and_true,
            (card_fibre hG hf _).1, if_true]
          rw [mul_ite, mul_one, mul_zero]
        · simp [LK, h3]
      · simp [h2]
    · simp [h1]
  simp only [key]
  have pull : ∀ (P : Prop) [Decidable P] (F : Fin k → ℝ), (∑ i, if P then F i else 0) = if P then ∑ i, F i else 0 := by
    intro P _ F; split <;> simp
  simp only [pull, sum_ite_eq, mem_univ, if_true]
  simp only [sum_ite_irrel, sum_const_zero, ← mul_sum]
  have hQR : (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
      (if i ≠ j ∧ i' ≠ j' ∧ f i = f i' ∧ f j = f j' then 1 else 0 : ℝ)) = Q := by
    rw [← hQ]; push_cast; rfl
  simp only [hQR, sum_ite_eq, mem_univ, if_true]
  have hdeg : ∀ v, (∑ u, if G.Adj v u then x * (Q : ℝ) else 0) = g * (x * Q) := fun v => by
    rw [← sum_filter, sum_const, hG, nsmul_eq_mul]
  simp only [hdeg]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hx]
  push_cast
  ring

theorem stepLam : StepLam := by
  intro c₀ hc δ hδ hδ' ε hε
  refine ⟨1, fun n hn g G hG k hk hkT => ?_⟩
  have hn0 : 0 < n := by omega
  have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hg : (0 : ℝ) < g := by exact_mod_cast (host_degree hc hn0 hG).1
  have hp : pp n g * ((2 * n : ℕ) : ℝ) = g := by unfold pp; field_simp
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : 0 ≤ (Tn δ n ^ 90)⁻¹ := by
    have : 0 ≤ Tn δ n := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have typ : ∀ (κ : Type) (f : Fin k → κ) (c : ℕ), 1 ≤ c →
      (∀ i, (univ.filter fun i' => f i' = f i).card = c) →
      TypLab G (pp n g) ((Tn δ n ^ 90)⁻¹) (fun b : Pl (2 * n) k => f b.2) := by
    intro κ f c hc1 hf a
    obtain ⟨e1, e2⟩ := card_fibre (G := G) hG.regular hf a
    rw [e1, e2]
    have e3 : pp n g * (((2 * n) * c : ℕ) : ℝ) = ((g * c : ℕ) : ℝ) := by
      push_cast at hp ⊢; rw [← hp]; ring
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have : (2 * n : ℕ) ≤ (2 * n) * c * (2 * k) :=
        (Nat.le_mul_of_pos_right _ hc1).trans (Nat.le_mul_of_pos_right _ (by omega))
      exact_mod_cast this
    · rw [e3, sub_self, abs_zero]
      exact mul_nonneg hβ (Nat.cast_nonneg _)
  have f1 : ∀ i : Fin k, (univ.filter fun i' : Fin k => i' = i).card = 1 := fun i => by
    rw [filter_eq' univ i, if_pos (mem_univ _), card_singleton]
  have fk : ∀ i : Fin k, (univ.filter fun _ : Fin k => () = ()).card = k := fun i => by simp
  refine ⟨⟨typ (Fin k) id 1 le_rfl (fun i => by simpa using f1 i), ?_⟩, ⟨typ Unit (fun _ => ()) k hk (fun i => by simpa using fk i), ?_⟩⟩
  · have hQ : (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
        if i ≠ j ∧ i' ≠ j' ∧ i = i' ∧ j = j' then 1 else 0) = k * (k - 1) := by
      have h1 : ∀ i j : Fin k, (∑ i' : Fin k, ∑ j' : Fin k,
          if i ≠ j ∧ i' ≠ j' ∧ i = i' ∧ j = j' then 1 else 0) = if i ≠ j then 1 else 0 := by
        intro i j
        have : ∀ i' j' : Fin k, (i ≠ j ∧ i' ≠ j' ∧ i = i' ∧ j = j') ↔
            i = i' ∧ (j = j' ∧ i ≠ j) := by
          intro i' j'
          constructor
          · rintro ⟨a, -, b, c⟩; exact ⟨b, c, a⟩
          · rintro ⟨rfl, rfl, a⟩; exact ⟨a, a, rfl, rfl⟩
        simp only [this, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, if_true, sum_const_zero]
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h1 i j]
      simp only [← sum_filter]
      have h2 : ∀ i : Fin k, (∑ j ∈ univ.filter (fun j => i ≠ j), 1) = k - 1 := fun i => by
        rw [sum_const, smul_eq_mul, mul_one, filter_ne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have key : Lam G (pp n g) (fun a : Pl (2 * n) k => a.2) =
        (((2 * n : ℕ) : ℝ) * g * ((k * (k - 1) : ℕ) : ℝ)) / (pp n g ^ 2 * (((2 * n) * 1 : ℕ) : ℝ) ^ 2) / 4 :=
      Lam_fibre (G := G) hG.regular (f := fun i : Fin k => i) (c := 1) (fun i => by convert f1 i) (pp n g) _ (by convert hQ)
    rw [key]
    have e : (((2 * n : ℕ) : ℝ) * g * ((k * (k - 1) : ℕ) : ℝ)) / (pp n g ^ 2 * (((2 * n) * 1 : ℕ) : ℝ) ^ 2) / 4 =
        k * (k - 1) / (4 * pp n g) := by
      rw [mul_one, ← hp, Nat.cast_mul k, Nat.cast_sub hk, Nat.cast_one]
      have : pp n g ≠ 0 := by unfold pp; positivity
      field_simp
    rw [e, sub_self, abs_zero]
    exact hε.le
  · have hQ : (∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
        if i ≠ j ∧ i' ≠ j' ∧ () = () ∧ () = () then 1 else 0) = (k * (k - 1)) * (k * (k - 1)) := by
      have h0 : (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then 1 else 0) = k * (k - 1) := by
        simp only [← sum_filter]
        have h2 : ∀ i : Fin k, (∑ j ∈ univ.filter (fun j => i ≠ j), 1) = k - 1 := fun i => by
          rw [sum_const, smul_eq_mul, mul_one, filter_ne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : ∀ i j : Fin k, (∑ i' : Fin k, ∑ j' : Fin k,
          if i ≠ j ∧ i' ≠ j' ∧ () = () ∧ () = () then 1 else 0) = if i ≠ j then k * (k - 1) else 0 := by
        intro i j
        simp only [and_true, ite_and, sum_ite_irrel, sum_const_zero]
        rw [h0]
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h1 i j]
      have h3 : ∀ i j : Fin k, (if i ≠ j then k * (k - 1) else 0) = (if i ≠ j then 1 else 0) * (k * (k - 1)) := by
        intro i j; split <;> simp
      simp only [h3, ← sum_mul]
      rw [h0]
    have := Lam_fibre (G := G) hG.regular (f := fun _ : Fin k => ()) (c := k) (fun i => by convert fk i) (pp n g) ((k * (k - 1)) * (k * (k - 1))) (by convert hQ)
    rw [this]
    have e : (((2 * n : ℕ) : ℝ) * g * (((k * (k - 1)) * (k * (k - 1)) : ℕ) : ℝ)) /
        (pp n g ^ 2 * (((2 * n) * k : ℕ) : ℝ) ^ 2) / 4 = ((k : ℝ) - 1) ^ 2 / (4 * pp n g) := by
      rw [← hp, Nat.cast_mul (2 * n) k, Nat.cast_mul (k * (k - 1)), Nat.cast_mul k, Nat.cast_sub hk, Nat.cast_one]
      have : pp n g ≠ 0 := by unfold pp; positivity
      have : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, sub_self, abs_zero]
    exact hε.le

end

end DenseHost.Blocks
