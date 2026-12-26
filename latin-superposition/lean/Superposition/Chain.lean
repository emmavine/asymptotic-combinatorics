module

public import Superposition.Static

/-!
# The revelation of `V` as a finite process

The values of the process are triples `(U, σ, τ)`. The first one is uniform. At the time `t ≥ 1` the position `t` of `σ`
and the position `t` of `τ` receive uniform free positions. The first component of the first value is the `U` which is
used; the other first components are ignored.
-/

@[expose] public section

namespace Superposition

open Finset Equiv Filter Schedules
open scoped Topology

variable {n : ℕ}

/-- The values of the process. -/
abbrev Tri (n : ℕ) : Type := Perm (Fin n) × Perm (Fin n) × Perm (Fin n)

/-- One step for one permutation. -/
noncomputable def q (n t : ℕ) (σ σ' : Perm (Fin n)) : ℝ :=
  if ht : t < n then (∑ j ∈ pos n t, if σ' = sw σ ⟨t, ht⟩ j then (1 : ℝ) else 0) / ((n - t : ℕ) : ℝ)
  else if σ' = σ then 1 else 0

theorem q_nonneg (t : ℕ) (σ σ' : Perm (Fin n)) : 0 ≤ q n t σ σ' := by
  unfold q
  split_ifs
  · exact div_nonneg (sum_nonneg fun j _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  · norm_num
  · norm_num

theorem sum_q (t : ℕ) (ht : t < n) (σ : Perm (Fin n)) (f : Perm (Fin n) → ℝ) :
    ∑ σ', q n t σ σ' * f σ' = (∑ j ∈ pos n t, f (sw σ ⟨t, ht⟩ j)) / ((n - t : ℕ) : ℝ) := by
  unfold q
  simp only [dif_pos ht, div_mul_eq_mul_div, sum_mul, ite_mul, one_mul, zero_mul]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq' univ (sw σ ⟨t, ht⟩ j) f, if_pos (mem_univ _)]

theorem sum_q_one (t : ℕ) (σ : Perm (Fin n)) : ∑ σ', q n t σ σ' = 1 := by
  by_cases ht : t < n
  · have := sum_q t ht σ fun _ => 1
    simp only [mul_one, sum_const, card_pos, nsmul_eq_mul] at this
    rw [this]
    have np : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
    field_simp
  · unfold q; simp [dif_neg ht]

/-- The used `U`, and the current `σ`, `τ`. -/
def hU (h : List (Tri n)) : Perm (Fin n) := (h.headD 1).1
def hs (h : List (Tri n)) : Perm (Fin n) := (h.getLastD 1).2.1
def ht (h : List (Tri n)) : Perm (Fin n) := (h.getLastD 1).2.2

theorem hs_append (h : List (Tri n)) (a : Tri n) : hs (h ++ [a]) = a.2.1 := by simp [hs, List.getLastD_eq_getLast?]
theorem ht_append (h : List (Tri n)) (a : Tri n) : ht (h ++ [a]) = a.2.2 := by simp [ht, List.getLastD_eq_getLast?]
theorem hU_append {h : List (Tri n)} (hh : h ≠ []) (a : Tri n) : hU (h ++ [a]) = hU h := by
  cases h with
  | nil => exact absurd rfl hh
  | cons b l => rfl
theorem hU_single (a : Tri n) : hU [a] = a.1 := rfl

/-- The process. -/
noncomputable def chain (n : ℕ) : Kern (Tri n) where
  p h a := if h = [] then 1 / (n.factorial : ℝ) ^ 3 else
    1 / (n.factorial : ℝ) * (q n h.length (hs h) a.2.1 * q n h.length (ht h) a.2.2)
  nonneg h a := by
    split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (mul_nonneg (q_nonneg _ _ _) (q_nonneg _ _ _))
  sum_one h := by
    have f := fact_pos n
    split_ifs
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; field_simp
    · simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sum_q_one, mul_one, sum_const, card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- Mean over the three permutations. -/
noncomputable def av3 (F : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → ℝ) : ℝ := av fun U => av2 fun σ τ => F U σ τ

theorem mean_first (f : Tri n → ℝ) : (chain n).mean f [] = av3 fun U σ τ => f (U, σ, τ) := by
  unfold Kern.mean chain av3 av2 av
  simp only [if_true, Fintype.sum_prod_type, ← mul_sum, ← sum_div]
  field_simp

theorem mean_step {h : List (Tri n)} (hh : h ≠ []) (hl : h.length < n) (f : Perm (Fin n) → Perm (Fin n) → ℝ) :
    (chain n).mean (fun a => f a.2.1 a.2.2) h = stepMean ⟨h.length, hl⟩ f (hs h) (ht h) := by
  have F := fact_pos n
  unfold Kern.mean chain stepMean
  simp only [if_neg hh, Fintype.sum_prod_type]
  have e : ∀ σ' : Perm (Fin n), ∑ τ', 1 / (n.factorial : ℝ) * (q n h.length (hs h) σ' * q n h.length (ht h) τ') *
      f σ' τ' = 1 / (n.factorial : ℝ) * (q n h.length (hs h) σ' *
        ((∑ k ∈ pos n h.length, f σ' (sw (ht h) ⟨h.length, hl⟩ k)) / ((n - h.length : ℕ) : ℝ))) := by
    intro σ'
    rw [← sum_q h.length hl (ht h) (f σ'), mul_sum, mul_sum]
    exact sum_congr rfl fun τ' _ => by ring
  simp only [e]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_q h.length hl (hs h) fun σ' => (∑ k ∈ pos n h.length, f σ' (sw (ht h) ⟨h.length, hl⟩ k)) /
      ((n - h.length : ℕ) : ℝ), ← sum_div]
  field_simp

/-- The current triple is uniform at every time. -/
theorem E_state (F : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → ℝ) : ∀ t : ℕ, t + 1 ≤ n →
    (chain n).E (t + 1) (fun h => F (hU h) (hs h) (ht h)) [] = av3 F := by
  intro t
  induction t generalizing F with
  | zero =>
    intro _
    rw [Kern.E_succ', Kern.E_zero]
    exact mean_first fun a => F a.1 a.2.1 a.2.2
  | succ t ih =>
    intro h1
    have h2 : t + 1 < n := h1
    rw [Kern.E_succ']
    have e : (chain n).E (t + 1) (fun h' => ∑ a, (chain n).p h' a • F (hU (h' ++ [a])) (hs (h' ++ [a])) (ht (h' ++ [a]))) []
        = (chain n).E (t + 1) (fun h' => (fun U σ τ => stepMean ⟨t + 1, h2⟩ (F U) σ τ) (hU h') (hs h') (ht h')) [] := by
      refine Kern.E_congr (K := chain n) fun h' hl => ?_
      have hl' : h'.length = t + 1 := by simpa using hl
      have hh : h' ≠ [] := by intro e; rw [e] at hl'; exact absurd hl' (by simp)
      simp only [hU_append hh, hs_append, ht_append]
      have := mean_step hh (by omega) (F (hU h'))
      change (chain n).mean (fun a => F (hU h') a.2.1 a.2.2) h' = _
      rw [this]
      congr 1
      exact Fin.ext hl'
    rw [e]
    refine (ih (fun U σ τ => stepMean ⟨t + 1, h2⟩ (F U) σ τ) (by omega)).trans ?_
    unfold av3
    congr 1; funext U
    exact av2_step ⟨t + 1, h2⟩ (F U)

/-! ## The martingale along the process -/

/-- The increments along the process, normalised by `s`. -/
noncomputable def xiP (a b : Fin n → Perm (Fin n)) (s : ℝ) (h : List (Tri n)) (x : Tri n) : ℝ :=
  if h = [] then (mart a b x.1 x.2.1 x.2.2 1 - (n : ℝ) ^ 2 * gg n n) / s
  else (mart a b (hU h) x.2.1 x.2.2 (h.length + 1) - mart a b (hU h) (hs h) (ht h) h.length) / s

theorem pathSum_xi (a b : Fin n → Perm (Fin n)) (s : ℝ) : ∀ h : List (Tri n), h ≠ [] →
    pathSum (xiP a b s) h = (mart a b (hU h) (hs h) (ht h) h.length - (n : ℝ) ^ 2 * gg n n) / s := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton h x ih =>
    intro _
    rw [pathSum_append]
    by_cases hh : h = []
    · subst hh
      have z : pathSum (xiP a b s) [] = 0 := by unfold pathSum; simp
      rw [z, zero_add]
      unfold xiP
      rw [if_pos rfl]
      rfl
    · rw [ih hh, hU_append hh, hs_append, ht_append, List.length_append, List.length_singleton]
      unfold xiP
      rw [if_neg hh]
      ring

theorem mean_pow_first (a b : Fin n → Perm (Fin n)) (hn : 0 < n) (s : ℝ) (m : ℕ) :
    (chain n).mean (fun x => xiP a b s [] x ^ m) [] =
      (av fun U => av2 fun σ τ => freeMean σ τ 0 fun y v => incr a b U σ τ 0 y v ^ m) / s ^ m := by
  rw [mean_first]
  unfold av3
  have e : ∀ U : Perm (Fin n), av2 (fun σ τ => xiP a b s [] (U, σ, τ) ^ m) =
      1 / s ^ m * av2 fun σ τ => freeMean σ τ 0 fun y v => incr a b U σ τ 0 y v ^ m := by
    intro U
    rw [← av2_mul, ← av2_step (⟨0, hn⟩ : Fin n) fun σ τ => xiP a b s [] (U, σ, τ) ^ m]
    congr 1; funext σ τ
    have := stepMean_eq (⟨0, hn⟩ : Fin n) a b U σ τ fun x => ((x - (n : ℝ) ^ 2 * gg n n) / s) ^ m
    have t : (fun σ τ => xiP a b s [] (U, σ, τ) ^ m) =
        fun σ' τ' => ((mart a b U σ' τ' ((⟨0, hn⟩ : Fin n).val + 1) - (n : ℝ) ^ 2 * gg n n) / s) ^ m := by
      funext σ' τ'; unfold xiP; rw [if_pos rfl]
    rw [t, this, ← freeMean_mul]
    congr 1; funext y v
    unfold incr
    rw [mart_zero, div_pow]; ring
  simp only [e, av_mul]
  ring

theorem mean_pow_step (a b : Fin n → Perm (Fin n)) (s : ℝ) (m : ℕ) {h : List (Tri n)} (hh : h ≠ [])
    (hl : h.length < n) : (chain n).mean (fun x => xiP a b s h x ^ m) h =
      freeMean (hs h) (ht h) h.length (fun y v => incr a b (hU h) (hs h) (ht h) h.length y v ^ m) / s ^ m := by
  have t : (fun x : Tri n => xiP a b s h x ^ m) = fun x => (fun σ' τ' =>
      ((mart a b (hU h) σ' τ' ((⟨h.length, hl⟩ : Fin n).val + 1) - mart a b (hU h) (hs h) (ht h) h.length) / s) ^ m)
        x.2.1 x.2.2 := by funext x; unfold xiP; rw [if_neg hh]
  rw [t]
  refine (mean_step hh hl fun σ' τ' =>
    ((mart a b (hU h) σ' τ' ((⟨h.length, hl⟩ : Fin n).val + 1) - mart a b (hU h) (hs h) (ht h) h.length) / s) ^ m).trans ?_
  rw [stepMean_eq (⟨h.length, hl⟩ : Fin n) a b (hU h) (hs h) (ht h) fun x =>
    ((x - mart a b (hU h) (hs h) (ht h) h.length) / s) ^ m]
  have : (fun y v => ((martNext a b (hU h) (hs h) (ht h) h.length y v - mart a b (hU h) (hs h) (ht h) h.length) / s) ^ m)
      = fun y v => 1 / s ^ m * incr a b (hU h) (hs h) (ht h) h.length y v ^ m := by
    funext y v; unfold incr; rw [div_pow]; ring
  change freeMean (hs h) (ht h) h.length (fun y v => ((martNext a b (hU h) (hs h) (ht h) h.length y v -
    mart a b (hU h) (hs h) (ht h) h.length) / s) ^ m) = _
  rw [this, freeMean_mul]; ring

end Superposition
