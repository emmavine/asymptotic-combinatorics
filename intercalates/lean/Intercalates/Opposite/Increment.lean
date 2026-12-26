module

public import Intercalates.Opposite.Any

@[expose] public section

/-!
# The increment of `V^A` when a row is added

`VA_snoc`: `V^A_{t+1} = V^A_t + ∑_{e ∈ M} c_A(e) + Y^A_{t+1} + 1[t ∈ A] V*`.
`sum_edges_cA`: `∑_{e ∈ G} c_A(e) = a_t (t - 1) n - 2 V^A`.
-/

namespace Intercalates.Opposite

open Finset Equiv
open Intercalates

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))} {a : Perm (Fin n)}

/-- One used row. -/
theorem coll_snoc_old (ha : a ∈ nextSet h) {M : Perm (Fin n)} (hM : M ∈ h) :
    (coll (hostG (h ++ [a])) M : ℝ) = coll (hostG h) M +
      (∑ x, if ¬hostG h (M.symm (a x)) (M x) then (1 : ℝ) else 0) + rowX M a := by
  have free := mem_matchings.1 ha
  set u : Fin n → Fin n → ℝ := fun c d => if ¬hostG h c (M d) then 1 else 0 with hu
  set w : Fin n → Fin n → ℝ := fun c d => if a c = M d then 1 else 0 with hw
  have uw : ∀ c d, (if ¬hostG (h ++ [a]) c (M d) then (1 : ℝ) else 0) = u c d + w c d := by
    intro c d
    simp only [hu, hw, hostG_snoc]
    by_cases q : a c = M d
    · have g : hostG h c (M d) := q ▸ free c
      simp [q, g]
    · by_cases g : hostG h c (M d) <;> simp [q, g]
  have w0 : ∀ c, w c c = 0 := fun c => if_neg fun q => free c M hM q.symm
  have mul : ∀ (p q : Prop) [Decidable p] [Decidable q], (if p ∧ q then (1 : ℝ) else 0) =
      (if p then 1 else 0) * (if q then 1 else 0) := fun p q _ _ => by split_ifs <;> simp_all
  have lhs : (coll (hostG (h ++ [a])) M : ℝ) = ∑ c : Fin n, ∑ d : Fin n,
      if c < d then (u c d + w c d) * (u d c + w d c) else 0 := by
    unfold coll
    rw [← sum_boole]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
    rw [← uw, ← uw, ← mul]
    exact ite_and _ _ _ _
  have col : (coll (hostG h) M : ℝ) = ∑ c : Fin n, ∑ d : Fin n, if c < d then u c d * u d c else 0 := by
    unfold coll
    rw [← sum_boole]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
    rw [← mul]
    exact ite_and _ _ _ _
  have rx : (rowX M a : ℝ) = ∑ c : Fin n, ∑ d : Fin n, if c < d then w c d * w d c else 0 := by
    unfold rowX
    rw [← sum_boole]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
    rw [← mul, ← ite_and]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    exact ⟨fun q => ⟨q.2.symm, q.1.symm⟩, fun q => ⟨q.2.symm, q.1.symm⟩⟩
  have mid : (∑ x, if ¬hostG h (M.symm (a x)) (M x) then (1 : ℝ) else 0) = ∑ c : Fin n, ∑ d : Fin n, w c d * u d c := by
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (M.symm (a c))]
    · simp [hw, hu]
    · intro d _ hd
      have : ¬a c = M d := fun q => hd (by rw [q, symm_apply_apply])
      simp [hw, this]
    · exact fun q => absurd (mem_univ _) q
  have swap : ∑ c : Fin n, ∑ d : Fin n, (if c < d then w d c * u c d else 0) =
      ∑ c : Fin n, ∑ d : Fin n, if d < c then w c d * u d c else 0 := sum_comm
  have cross : ∑ c : Fin n, ∑ d : Fin n, w c d * u d c =
      ∑ c : Fin n, ∑ d : Fin n, if c < d then w c d * u d c + w d c * u c d else 0 := by
    have e : ∀ c d : Fin n, (if c < d then w c d * u d c + w d c * u c d else 0) =
        (if c < d then w c d * u d c else 0) + (if c < d then w d c * u c d else 0) := by
      intro c d; split_ifs <;> simp
    simp only [e, sum_add_distrib]
    rw [swap, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rcases lt_trichotomy c d with q | q | q
    · simp [q, not_lt.2 q.le]
    · subst q; simp [w0]
    · simp [q, not_lt.2 q.le]
  rw [lhs, col, rx, mid, cross, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  split_ifs
  · ring
  · simp

/-- The new row. -/
theorem coll_snoc_new (h : List (Perm (Fin n))) (a : Perm (Fin n)) : coll (hostG (h ++ [a])) a = coll (hostG h) a := by
  unfold coll
  congr 1
  refine filter_congr fun p _ => and_congr_right fun q => ?_
  have n1 : a p.1 ≠ a p.2 := fun k => q.ne (a.injective k)
  rw [hostG_snoc, hostG_snoc, and_iff_left n1, and_iff_left n1.symm]

theorem At_succ (A : Finset ℕ) (t : ℕ) : At A (t + 1) = if t ∈ A then insert t (At A t) else At A t := by
  unfold At
  rw [range_add_one, filter_insert]

theorem VA_snoc (ha : a ∈ nextSet h) : VA A (h ++ [a]) = VA A h + (∑ x, (cA A h (x, a x) : ℝ)) + YA A h a +
    if h.length ∈ A then (coll (hostG h) a : ℝ) else 0 := by
  have old : ∑ i ∈ At A h.length, (coll (hostG (h ++ [a])) (row (h ++ [a]) i) : ℝ) =
      VA A h + (∑ x, (cA A h (x, a x) : ℝ)) + YA A h a := by
    have e : ∀ i ∈ At A h.length, (coll (hostG (h ++ [a])) (row (h ++ [a]) i) : ℝ) = coll (hostG h) (row h i) +
        (∑ x, if ¬hostG h ((row h i).symm (a x)) (row h i x) then (1 : ℝ) else 0) + rowX (row h i) a := by
      intro i hi
      have il := (mem_At.1 hi).1
      rw [row_append [a] il, coll_snoc_old ha (row_mem il)]
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_comm]
    have c : ∀ x, (∑ i ∈ At A h.length, if ¬hostG h ((row h i).symm (a x)) (row h i x) then (1 : ℝ) else 0) =
        cA A h (x, a x) := fun x => by unfold cA; rw [sum_boole]
    rw [sum_congr rfl fun x _ => c x]
    rfl
  unfold VA
  rw [List.length_append, List.length_singleton, At_succ]
  split_ifs with q
  · have nm : h.length ∉ At A h.length := fun k => lt_irrefl _ (mem_At.1 k).1
    rw [sum_insert nm, old, row_last, coll_snoc_new]
    unfold VA; ring
  · rw [old, add_zero]; rfl

theorem card_edges {G : Fin n → Fin n → Prop} [DecidableRel G] {t : ℕ} (h : IsHost G n t) :
    ((edges G).card : ℝ) = n * ((n : ℝ) - t) := by
  have one : ∀ c : Fin n, ((univ.filter fun s => G c s).card : ℝ) = (n : ℝ) - t := by
    intro c
    have k := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun s => G c s)
    have e : (univ.filter fun s => ¬G c s).card = t := h.col c
    rw [e, card_univ, Fintype.card_fin] at k
    have : ((univ.filter fun s => G c s).card : ℝ) + t = n := by exact_mod_cast k
    linarith
  unfold edges
  rw [← sum_boole, Fintype.sum_prod_type]
  have e : ∀ c : Fin n, (∑ s : Fin n, if G (c, s).1 (c, s).2 then (1 : ℝ) else 0) = (n : ℝ) - t := fun c => by
    rw [← one c, ← sum_boole]
  rw [sum_congr rfl fun c _ => e c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_edges_cA (hh : Rect h) : ∑ e ∈ edges (hostG h), (cA A h e : ℝ) =
    aA A h.length * ((h.length : ℝ) - 1) * n - 2 * VA A h := by
  have s := Cov.sum_cfg_edges (A := A) (h := h) fun _ => 1
  simp only [mul_one, sum_sub_distrib, sum_const, nsmul_eq_mul] at s
  rw [Cov.card_cfg hh, card_edges (isHost_of_rect hh)] at s
  linarith

theorem VA_nonneg (A : Finset ℕ) (h : List (Perm (Fin n))) : 0 ≤ VA A h := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem VA_le (A : Finset ℕ) (h : List (Perm (Fin n))) : VA A h ≤ h.length * (n : ℝ) ^ 2 := by
  have c : ∀ i, (coll (hostG h) (row h i) : ℝ) ≤ (n : ℝ) ^ 2 := by
    intro i
    have : coll (hostG h) (row h i) ≤ n * n := (card_le_univ _).trans (by simp)
    rw [sq]; exact_mod_cast this
  unfold VA
  refine (sum_le_card_nsmul _ _ _ fun i _ => c i).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (aA_le A h.length) (sq_nonneg _)

end Intercalates.Opposite
