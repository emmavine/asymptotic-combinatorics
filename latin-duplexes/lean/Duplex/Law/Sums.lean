module

public import Duplex.Law.Copies

@[expose] public section

/-!
# Sums over the triples of copies

`sum_weight` : the mean of a function of the letters is a weighted sum over the cells. `line_law` and `pair_law` give the marginal laws of
one and of two copies. They hold for any weight which vanishes at the cells with a letter without copy.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Transfer Duplex.Selection

noncomputable section

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

/-- All the letters of the cells of positive weight have copies. -/
def Supported (L : Square n) (T : Finset (Cell n)) (q : Cell n → ℝ) : Prop :=
  ∀ e, q e ≠ 0 → ∀ v ∈ latin L e, cap L T v ≠ 0

/-- The labels of a cell. -/
def labels (L : Square n) (e : Cell n) : Fin 3 → Fin n := fun i => label L i e

theorem labels_injective (L : Square n) : Injective (labels L) := fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

theorem toLabels_off {x : Fin 3 → Fin n} (h : ∀ e, labels L e ≠ x) : toLabels L q x = 0 := by
  unfold toLabels
  split_ifs with h1
  · exact absurd (funext fun i => label_of_eq h1 i) (h (x 0, x 1))
  · rfl

theorem sum_toLabels (F : (Fin 3 → Fin n) → ℂ) : ∑ x, (toLabels L q x : ℂ) * F x = ∑ e, (q e : ℂ) * F (labels L e) := by
  classical
  rw [← sum_subset (subset_univ (univ.image (labels L)))]
  · rw [sum_image fun a _ b _ h => labels_injective L h]
    exact sum_congr rfl fun e _ => by rw [← toLabels_cell (L := L) (q := q) e]; rfl
  · intro x _ hx
    rw [toLabels_off fun e he => hx (mem_image.mpr ⟨e, mem_univ _, he⟩)]
    simp

/-- Sum over the cells which contain two letters of different types. -/
theorem sum_meet (hL : Duplex.IsLatin L) {i j : Fin 3} (hij : i ≠ j) (c : Cell n) (G : Cell n → ℝ) :
    ∑ e, G e * (if label L i e = label L i c ∧ label L j e = label L j c then 1 else 0) = G c := by
  rw [sum_eq_single_of_mem c (mem_univ _)]
  · simp
  · intro e _ hne
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hne (((proper hL).labels i j hij).1 (Prod.ext h1 h2))

theorem sum_pair_ite {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β) (x : α) (y : β) :
    ∑ a ∈ A, ∑ b ∈ B, (if x = a ∧ y = b then (1 : ℝ) else 0) = if x ∈ A ∧ y ∈ B then 1 else 0 := by
  have h (a : α) (b : β) : (if x = a ∧ y = b then (1 : ℝ) else 0) = (if x = a then 1 else 0) * if y = b then 1 else 0 := by
    by_cases h1 : x = a <;> by_cases h2 : y = b <;> simp [h1, h2]
  simp only [h]
  rw [← sum_mul_sum, sum_ite_eq, sum_ite_eq]
  by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ B <;> simp [h1, h2]

namespace Lettering

variable (ℓ : Lettering L T m)

/-- The letters of a triple of copies. -/
def vals (e : Triple m) : Fin 3 → Fin n := fun i => ℓ.letter i (e i)

theorem vals_eq (e : Triple m) (i : Fin 3) : ℓ.vals e i = ℓ.letter i (e i) := rfl

theorem cap_ne (i : Fin 3) (a : Fin m) : cap L T (i, ℓ.letter i a) ≠ 0 := by
  rw [← ℓ.card]
  exact (card_pos.mpr ⟨a, by simp⟩).ne'

theorem sum_copies {A : Type} [AddCommMonoid A] (i : Fin 3) (G : Fin n → A) :
    ∑ a, G (ℓ.letter i a) = ∑ b, cap L T (i, b) • G b := by
  rw [← sum_fiberwise univ (ℓ.letter i)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const, ℓ.card]

include ℓ in
theorem order (hT : ∀ v, deg L T v ≤ 2) : (m : ℝ) = 2 * n - #T := by
  have h := ℓ.sum_copies 0 fun _ => (1 : ℝ)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [h, sum_cap hT]

theorem sum_vals {A : Type} [AddCommMonoid A] (G : (Fin 3 → Fin n) → A) :
    ∑ e, G (ℓ.vals e) = ∑ x, (∏ i, cap L T (i, x i)) • G x := by
  rw [← sum_fiberwise univ ℓ.vals]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const]
  congr 1
  have h : ({e | ℓ.vals e = x} : Finset (Triple m)) = Fintype.piFinset fun i => {a | ℓ.letter i a = x i} := by
    ext e
    simp [vals, funext_iff, Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => ℓ.card i _

theorem weight_eq (e : Triple m) : (ℓ.law q).weight e =
    toLabels L q (ℓ.vals e) / (m * ∏ i, (cap L T (i, ℓ.vals e i) : ℝ)) := ℓ.law_weight e

theorem weight_nonneg (hq : ∀ e, 0 ≤ q e) (e : Triple m) : 0 ≤ (ℓ.law q).weight e := by
  rw [weight_eq]
  have h1 : 0 ≤ toLabels L q (ℓ.vals e) := by
    unfold toLabels
    split_ifs
    · exact hq _
    · exact le_rfl
  positivity

/-- **The mean of a function of the letters.** -/
theorem sum_weight (hm : 0 < m) (hq : Supported L T q) (F : (Fin 3 → Fin n) → ℂ) :
    ∑ e, ((ℓ.law q).weight e : ℂ) * F (ℓ.vals e) = (∑ e, (q e : ℂ) * F (labels L e)) / m := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [weight_eq]
  rw [ℓ.sum_vals fun x => ((toLabels L q x / (m * ∏ i, (cap L T (i, x i) : ℝ)) : ℝ) : ℂ) * F x, ← sum_toLabels, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases h0 : ∏ i, cap L T (i, x i) = 0
  · have h1 : toLabels L q x = 0 := by
      by_cases h2 : ∃ e, labels L e = x
      · obtain ⟨e, rfl⟩ := h2
        obtain ⟨i, -, h3⟩ := prod_eq_zero_iff.mp h0
        by_contra h4
        unfold labels at h4
        rw [toLabels_cell] at h4
        exact hq e h4 _ (label_mem i e) h3
      · push Not at h2
        exact toLabels_off h2
    simp [h0, h1]
  · have h1 : ((∏ i, cap L T (i, x i) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h0
    rw [nsmul_eq_mul]
    push_cast at h1 ⊢
    field_simp

theorem sum_weight_real (hm : 0 < m) (hq : Supported L T q) (F : (Fin 3 → Fin n) → ℝ) :
    ∑ e, (ℓ.law q).weight e * F (ℓ.vals e) = (∑ e, q e * F (labels L e)) / m := by
  have h := ℓ.sum_weight hm hq fun x => (F x : ℂ)
  exact_mod_cast h

/-! ## Exchange of two copies -/

/-- The weight does not change when a copy is replaced by a copy of the same letter. -/
theorem weight_update (e : Triple m) {i : Fin 3} {a : Fin m} (h : ℓ.letter i a = ℓ.letter i (e i)) :
    (ℓ.law q).weight (update e i a) = (ℓ.law q).weight e := by
  refine (ℓ.law q).flat _ _ fun j => ?_
  by_cases hj : j = i
  · subst hj
    rw [update_self]
    exact h
  · rw [update_of_ne hj]

theorem sum_move {A : Type} [AddCommMonoid A] (i : Fin 3) (a a' : Fin m) (F : Triple m → A) :
    ∑ e with e i = a', F (update e i a) = ∑ e with e i = a, F e := by
  refine sum_nbij' (fun e => update e i a) (fun e => update e i a') ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro e he
    simp only [update_idem]
    rw [← (mem_filter.mp he).2, update_eq_self]
  · intro e he
    simp only [update_idem]
    rw [← (mem_filter.mp he).2, update_eq_self]
  · intro e _
    rfl

theorem line_copy (i : Fin 3) {a a' : Fin m} (h : ℓ.letter i a' = ℓ.letter i a) (F : Triple m → ℝ) :
    ∑ e with e i = a, (ℓ.law q).weight e * F e = ∑ e with e i = a', (ℓ.law q).weight e * F (update e i a) := by
  rw [← sum_move i a a']
  refine sum_congr rfl fun e he => ?_
  rw [ℓ.weight_update e]
  rw [(mem_filter.mp he).2, h]

/-- **The law of one copy.** -/
theorem line_law (hm : 0 < m) (hq : Supported L T q) (i : Fin 3) (a : Fin m) :
    ∑ e with e i = a, (ℓ.law q).weight e =
      (∑ e with (i, ℓ.letter i a) ∈ latin L e, q e) / (m * cap L T (i, ℓ.letter i a)) := by
  have h0 := ℓ.cap_ne i a
  set v := ℓ.letter i a with hv
  have h1 : ∀ a' ∈ ({x | ℓ.letter i x = v} : Finset (Fin m)), ∑ e with e i = a', (ℓ.law q).weight e =
      ∑ e with e i = a, (ℓ.law q).weight e := fun a' ha' => by
    have h := ℓ.line_copy (q := q) i (a := a) (a' := a') (mem_filter.mp ha').2 fun _ => 1
    simp only [mul_one] at h
    exact h.symm
  have h2 := sum_congr rfl h1
  rw [sum_const, ℓ.card, nsmul_eq_mul] at h2
  have h3 := ℓ.sum_weight_real hm hq fun x => if x i = v then 1 else 0
  have h4 : ∑ e, (ℓ.law q).weight e * (if ℓ.vals e i = v then 1 else 0) =
      ∑ a' with ℓ.letter i a' = v, ∑ e with e i = a', (ℓ.law q).weight e := by
    rw [sum_filter, ← sum_fiberwise univ fun e : Triple m => e i]
    refine sum_congr rfl fun a' _ => ?_
    split_ifs with h
    · exact sum_congr rfl fun e he => by rw [vals, (mem_filter.mp he).2, if_pos h, mul_one]
    · exact sum_eq_zero fun e he => by rw [vals, (mem_filter.mp he).2, if_neg h, mul_zero]
  rw [h4, h2] at h3
  have h5 : ∑ e, q e * (if labels L e i = v then 1 else 0) = ∑ e with (i, v) ∈ latin L e, q e := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : (i, v) ∈ latin L e
    · rw [if_pos h, if_pos (show labels L e i = v from mem_label.mp h), mul_one]
    · rw [if_neg h, if_neg (show ¬ labels L e i = v from fun h' => h (mem_label.mpr h')), mul_zero]
  rw [h5] at h3
  have h6 : (cap L T (i, v) : ℝ) ≠ 0 := by exact_mod_cast h0
  have h7 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [eq_div_iff (mul_ne_zero h7 h6)]
  rw [eq_div_iff h7] at h3
  linarith

/-- **The law of two copies.** -/
theorem pair_law (hL : Duplex.IsLatin L) (hm : 0 < m) (hq : Supported L T q) {i j : Fin 3} (hij : i ≠ j) {a b : Fin m} {c : Cell n}
    (h1 : ℓ.letter i a = label L i c) (h2 : ℓ.letter j b = label L j c) :
    pair (ℓ.law q).weight i j a b = m * q c / (cap L T (i, label L i c) * cap L T (j, label L j c)) := by
  have hr0 := ℓ.cap_ne i a
  have hs0 := ℓ.cap_ne j b
  rw [h1] at hr0
  rw [h2] at hs0
  set r := cap L T (i, label L i c) with hr
  set s := cap L T (j, label L j c) with hs
  let M (a' b' : Fin m) : ℝ := ∑ e : Triple m, (ℓ.law q).weight e * if e i = a' ∧ e j = b' then 1 else 0
  have e0 (a' b' : Fin m) : ∑ e : Triple m with e i = a' ∧ e j = b', (ℓ.law q).weight e = M a' b' := by
    simp only [M, mul_ite, mul_one, mul_zero, sum_filter]
  have e1 (a' b' : Fin m) : M a' b' = ∑ e with e i = a', (ℓ.law q).weight e * if e j = b' then 1 else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
  have e2 (a' b' : Fin m) : M a' b' = ∑ e with e j = b', (ℓ.law q).weight e * if e i = a' then 1 else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
  have h3 : ∀ a' ∈ ({x | ℓ.letter i x = label L i c} : Finset (Fin m)), ∀ b' ∈ ({x | ℓ.letter j x = label L j c} : Finset (Fin m)),
      M a' b' = M a b := fun a' ha' b' hb' => by
    have h4 : M a' b' = M a b' := by
      rw [e1, e1, ℓ.line_copy i (a := a) (a' := a') ((mem_filter.mp ha').2.trans h1.symm)]
      exact sum_congr rfl fun e _ => by rw [update_of_ne hij.symm]
    have h5 : M a b' = M a b := by
      rw [e2, e2, ℓ.line_copy j (a := b) (a' := b') ((mem_filter.mp hb').2.trans h2.symm)]
      exact sum_congr rfl fun e _ => by rw [update_of_ne hij]
    exact h4.trans h5
  have h4 := ℓ.sum_weight_real hm hq fun x => if x i = label L i c ∧ x j = label L j c then 1 else 0
  have h5 : ∑ e, (ℓ.law q).weight e * (if ℓ.vals e i = label L i c ∧ ℓ.vals e j = label L j c then 1 else 0) =
      ∑ a' with ℓ.letter i a' = label L i c, ∑ b' with ℓ.letter j b' = label L j c, M a' b' := by
    simp only [M]
    rw [sum_congr rfl fun a' _ => sum_comm, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [← mul_sum]
    rw [sum_pair_ite]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [h5, sum_congr rfl fun a' ha' => sum_congr rfl fun b' hb' => h3 a' ha' b' hb'] at h4
  simp only [sum_const, ℓ.card, nsmul_eq_mul] at h4
  have h6 : ∑ e, q e * (if labels L e i = label L i c ∧ labels L e j = label L j c then 1 else 0) = q c := sum_meet hL hij c q
  rw [h6] at h4
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
  have h7 : pair (ℓ.law q).weight i j a b = m ^ 2 * M a b := by
    rw [← e0, pair]
  rw [h7, eq_div_iff (mul_ne_zero hr' hs')]
  rw [eq_div_iff hm'] at h4
  change (r : ℝ) * (s * M a b) * m = q c at h4
  rw [← h4]
  ring

end Lettering

end

end Duplex.Law
