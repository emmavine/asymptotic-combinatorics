module

public import Intercalates.Process

@[expose] public section

/-!
# The configurations

A configuration `(i, (c, d))`, `c < d`, of the rows `i ∈ A_t`: the two free edges `(c, M_i d)` and `(d, M_i c)`. The new
row contains both exactly when it forms an intercalate with `M_i` in the columns `c, d`.

* `YA_decomp`: `Y^A = |cfg| / j^2 + La + Qa`;
* `card_cfg`: identity (3); `sum_cfg_edges`: the multiplicity of the edge `e` is `a_t - c_A(e)`;
* `card_vertex`, `card_two`, `card_edge`: the configurations through given vertices or edges;
* `abs_ex_list`: `MomentBound` for a product given by the list of its factors.
-/

namespace Intercalates.Cov

open Finset Equiv
open Intercalates

variable {n : ℕ}

/-- The configurations. -/
def cfg (A : Finset ℕ) (h : List (Perm (Fin n))) : Finset (ℕ × (Fin n × Fin n)) :=
  (At A h.length ×ˢ univ).filter fun α => α.2.1 < α.2.2 ∧ hostG h α.2.1 (row h α.1 α.2.2) ∧
    hostG h α.2.2 (row h α.1 α.2.1)

/-- The two edges of a configuration. -/
def e1 (h : List (Perm (Fin n))) (α : ℕ × (Fin n × Fin n)) : Fin n × Fin n := (α.2.1, row h α.1 α.2.2)

def e2 (h : List (Perm (Fin n))) (α : ℕ × (Fin n × Fin n)) : Fin n × Fin n := (α.2.2, row h α.1 α.2.1)

noncomputable def Qa (A : Finset ℕ) (h : List (Perm (Fin n))) (j : ℝ) (σ : Perm (Fin n)) : ℝ :=
  ∑ α ∈ cfg A h, me j (e1 h α) σ * me j (e2 h α) σ

noncomputable def La (A : Finset ℕ) (h : List (Perm (Fin n))) (j : ℝ) (σ : Perm (Fin n)) : ℝ :=
  1 / j * ∑ α ∈ cfg A h, (me j (e1 h α) σ + me j (e2 h α) σ)

variable {A : Finset ℕ} {h : List (Perm (Fin n))}

theorem mem_cfg {α : ℕ × (Fin n × Fin n)} : α ∈ cfg A h ↔ α.1 ∈ At A h.length ∧ α.2.1 < α.2.2 ∧
    hostG h α.2.1 (row h α.1 α.2.2) ∧ hostG h α.2.2 (row h α.1 α.2.1) := by
  simp [cfg]

theorem cfg_lt {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) : α.1 < h.length := (mem_At.1 (mem_cfg.1 hα).1).1

theorem e1_mem {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) : e1 h α ∈ edges (hostG h) := mem_edges.2 (mem_cfg.1 hα).2.2.1

theorem e2_mem {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) : e2 h α ∈ edges (hostG h) := mem_edges.2 (mem_cfg.1 hα).2.2.2

theorem apart_e12 {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) : Apart (e1 h α) (e2 h α) := by
  have lt := (mem_cfg.1 hα).2.1
  exact ⟨lt.ne, fun q => lt.ne' ((row h α.1).injective q)⟩

theorem rowX_free (i : ℕ) {σ : Perm (Fin n)} (hσ : σ ∈ matchings (hostG h)) :
    (rowX (row h i) σ : ℝ) = ∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ hostG h p.1 (row h i p.2) ∧ hostG h p.2 (row h i p.1) then
        (if σ p.1 = row h i p.2 then (1 : ℝ) else 0) * (if σ p.2 = row h i p.1 then 1 else 0) else 0 := by
  unfold rowX
  rw [← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  have m := mem_matchings.1 hσ
  by_cases a : σ p.1 = row h i p.2
  · by_cases b : σ p.2 = row h i p.1
    · have g1 : hostG h p.1 (row h i p.2) := a ▸ m p.1
      have g2 : hostG h p.2 (row h i p.1) := b ▸ m p.2
      simp [a, b, g1, g2]
    · have b' : ¬row h i p.1 = σ p.2 := fun q => b q.symm
      simp [a, b, b']
  · have a' : ¬row h i p.2 = σ p.1 := fun q => a q.symm
    simp [a, a']

theorem sum_cfg (f : ℕ × (Fin n × Fin n) → ℝ) : ∑ α ∈ cfg A h, f α = ∑ i ∈ At A h.length, ∑ p : Fin n × Fin n,
    if p.1 < p.2 ∧ hostG h p.1 (row h i p.2) ∧ hostG h p.2 (row h i p.1) then f (i, p) else 0 := by
  unfold cfg
  rw [sum_filter, sum_product]

/-- The decomposition of `Y^A`. -/
theorem YA_decomp {j : ℝ} {σ : Perm (Fin n)} (hσ : σ ∈ matchings (hostG h)) :
    YA A h σ = (cfg A h).card / j ^ 2 + La A h j σ + Qa A h j σ := by
  have e : YA A h σ = ∑ α ∈ cfg A h, (me j (e1 h α) σ + 1 / j) * (me j (e2 h α) σ + 1 / j) := by
    rw [sum_cfg]
    unfold YA
    refine sum_congr rfl fun i _ => ?_
    rw [rowX_free i hσ]
    refine sum_congr rfl fun p _ => ?_
    simp only [me, e1, e2, sub_add_cancel]
    split_ifs <;> simp [*]
  have t : ∀ α, (me j (e1 h α) σ + 1 / j) * (me j (e2 h α) σ + 1 / j) =
      1 / j ^ 2 + 1 / j * (me j (e1 h α) σ + me j (e2 h α) σ) + me j (e1 h α) σ * me j (e2 h α) σ := by
    intro α; ring
  rw [e, sum_congr rfl fun α _ => t α, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  unfold La Qa
  ring

/-! ## Counting -/

theorem aA_le_n (hl : h.length ≤ n) : aA A h.length ≤ n := (aA_le A _).trans (by exact_mod_cast hl)

/-- The pairs `c < d` of columns: identity (3). -/
theorem card_one_row (hh : Rect h) {i : ℕ} (hi : i < h.length) :
    ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ hostG h p.1 (row h i p.2) ∧
      hostG h p.2 (row h i p.1)).card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2 + coll (hostG h) (row h i) := by
  set M := row h i with hM
  have pairs : ((univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have c : (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = ∑ j : Fin n, j.1 := by
      rw [card_filter, ← univ_product_univ, sum_product_right]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter, show (univ.filter fun i : Fin n => i < j) = Iio j by ext; simp, Fin.card_Iio]
    have s : ∀ a : ℕ, ∑ t ∈ range a, (t : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
      intro a
      induction a with
      | zero => simp
      | succ a ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [c, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)), s]
  have used : ∑ p : Fin n × Fin n, (if p.1 < p.2 then
      (if ¬hostG h p.1 (M p.2) then (1 : ℝ) else 0) + (if ¬hostG h p.2 (M p.1) then 1 else 0) else 0) =
      (n : ℝ) * ((h.length : ℝ) - 1) := by
    set u : Fin n → Fin n → ℝ := fun c d => if ¬hostG h c (M d) then 1 else 0 with hu
    have split : ∀ c d : Fin n, (if c < d then u c d + u d c else 0) =
        (if c < d then u c d else 0) + (if c < d then u d c else 0) := by
      intro c d; split_ifs <;> simp
    have swap : ∑ c : Fin n, ∑ d : Fin n, (if c < d then u d c else 0) =
        ∑ c : Fin n, ∑ d : Fin n, if d < c then u c d else 0 := sum_comm
    have one : ∀ c : Fin n, ∑ d : Fin n, ((if c < d then u c d else 0) + (if d < c then u c d else 0)) =
        (h.length : ℝ) - 1 := by
      intro c
      have e : ∀ d : Fin n, (if c < d then u c d else 0) + (if d < c then u c d else 0) =
          u c d - if d = c then u c c else 0 := by
        intro d
        rcases lt_trichotomy c d with q | q | q
        · simp [q, q.ne', not_lt.2 q.le]
        · subst q; simp
        · simp [q, q.ne, not_lt.2 q.le]
      have own : u c c = 1 := if_pos (row_used hi c)
      have all : ∑ d : Fin n, u c d = h.length := by
        rw [Equiv.sum_comp M fun s => if ¬hostG h c s then (1 : ℝ) else 0, sum_boole]
        have q : (univ.filter fun s => ¬hostG h c s) = fC (hostG h) c := rfl
        rw [q, (isHost_of_rect hh).col c]
      rw [sum_congr rfl fun d _ => e d, sum_sub_distrib, all, sum_ite_eq' univ c (fun _ => u c c),
        if_pos (mem_univ _), own]
    have e : ∑ p : Fin n × Fin n, (if p.1 < p.2 then u p.1 p.2 + u p.2 p.1 else 0) =
        ∑ c : Fin n, ∑ d : Fin n, (if c < d then u c d + u d c else 0) := Fintype.sum_prod_type _
    refine e.trans ?_
    simp only [split, sum_add_distrib]
    rw [swap, ← sum_add_distrib]
    simp only [← sum_add_distrib]
    rw [sum_congr rfl fun c _ => one c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have incl : ∀ p : Fin n × Fin n,
      (if p.1 < p.2 ∧ hostG h p.1 (M p.2) ∧ hostG h p.2 (M p.1) then (1 : ℝ) else 0) =
      (if p.1 < p.2 then 1 else 0) - (if p.1 < p.2 then
        (if ¬hostG h p.1 (M p.2) then (1 : ℝ) else 0) + (if ¬hostG h p.2 (M p.1) then 1 else 0) else 0) +
      (if p.1 < p.2 ∧ ¬hostG h p.1 (M p.2) ∧ ¬hostG h p.2 (M p.1) then 1 else 0) := by
    intro p
    by_cases a : p.1 < p.2 <;> by_cases b : hostG h p.1 (M p.2) <;> by_cases c : hostG h p.2 (M p.1) <;> simp [a, b, c]
  unfold coll
  rw [← sum_boole, sum_congr rfl fun p _ => incl p, sum_add_distrib, sum_sub_distrib, sum_boole, sum_boole, pairs, used]
  ring

/-- `R^A = a_t n (n - 2t + 1) / 2 + V^A`. -/
theorem card_cfg (hh : Rect h) : ((cfg A h).card : ℝ) =
    aA A h.length * ((n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2) + VA A h := by
  have e : ((cfg A h).card : ℝ) = ∑ α ∈ cfg A h, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have each : ∀ i ∈ At A h.length, (∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ hostG h p.1 (row h i p.2) ∧ hostG h p.2 (row h i p.1) then (1 : ℝ) else 0) =
      (n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2 + coll (hostG h) (row h i) := by
    intro i hi
    rw [sum_boole]
    exact card_one_row hh (mem_At.1 hi).1
  rw [e, sum_cfg, sum_congr rfl each, sum_add_distrib, sum_const, nsmul_eq_mul]
  rfl

theorem card_cfg_le : ((cfg A h).card : ℝ) ≤ aA A h.length * (n : ℝ) ^ 2 := by
  have : (cfg A h).card ≤ (At A h.length).card * (n * n) := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
  unfold aA
  rw [sq]; exact_mod_cast this

theorem cA_le (e : Fin n × Fin n) : (cA A h e : ℝ) ≤ aA A h.length := by
  unfold cA aA; exact_mod_cast card_filter_le _ _

/-- The multiplicity of an edge. -/
theorem sum_cfg_edges (f : Fin n × Fin n → ℝ) : ∑ α ∈ cfg A h, (f (e1 h α) + f (e2 h α)) =
    ∑ e ∈ edges (hostG h), (aA A h.length - cA A h e) * f e := by
  have row1 : ∀ i ∈ At A h.length, (∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ hostG h p.1 (row h i p.2) ∧ hostG h p.2 (row h i p.1) then
        f (p.1, row h i p.2) + f (p.2, row h i p.1) else 0) =
      ∑ e ∈ edges (hostG h), if hostG h ((row h i).symm e.2) (row h i e.1) then f e else 0 := by
    intro i hi
    have il := (mem_At.1 hi).1
    set M := row h i with hM
    set w : Fin n → Fin n → ℝ := fun c d => if hostG h c (M d) ∧ hostG h d (M c) then f (c, M d) else 0 with hw
    have diag : ∀ c, w c c = 0 := fun c => if_neg fun q => row_used il c q.1
    have split : ∀ c d : Fin n, (if c < d ∧ hostG h c (M d) ∧ hostG h d (M c) then f (c, M d) + f (d, M c) else 0) =
        (if c < d then w c d else 0) + (if c < d then w d c else 0) := by
      intro c d
      by_cases q : c < d <;> by_cases a : hostG h c (M d) <;> by_cases b : hostG h d (M c) <;> simp [q, a, b, hw]
    have lhs : (∑ p : Fin n × Fin n, if p.1 < p.2 ∧ hostG h p.1 (M p.2) ∧ hostG h p.2 (M p.1) then
        f (p.1, M p.2) + f (p.2, M p.1) else 0) = ∑ c : Fin n, ∑ d : Fin n, w c d := by
      rw [Fintype.sum_prod_type]
      simp only [split, sum_add_distrib]
      have swap : ∑ c : Fin n, ∑ d : Fin n, (if c < d then w d c else 0) =
          ∑ c : Fin n, ∑ d : Fin n, if d < c then w c d else 0 := sum_comm
      rw [swap, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rcases lt_trichotomy c d with q | q | q
      · simp [q, not_lt.2 q.le]
      · subst q; simp [diag]
      · simp [q, not_lt.2 q.le]
    have rhs : (∑ e ∈ edges (hostG h), if hostG h (M.symm e.2) (M e.1) then f e else 0) =
        ∑ c : Fin n, ∑ d : Fin n, w c d := by
      unfold edges
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => ?_
      rw [← Equiv.sum_comp M]
      refine sum_congr rfl fun d _ => ?_
      simp only [Equiv.symm_apply_apply, hw, ite_and]
    rw [lhs, rhs]
  have l : ∑ α ∈ cfg A h, (f (e1 h α) + f (e2 h α)) = ∑ i ∈ At A h.length, ∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ hostG h p.1 (row h i p.2) ∧ hostG h p.2 (row h i p.1) then
        f (p.1, row h i p.2) + f (p.2, row h i p.1) else 0 := sum_cfg _
  rw [l, sum_congr rfl row1, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have c : aA A h.length - (cA A h e : ℝ) =
      ((At A h.length).filter fun i => hostG h ((row h i).symm e.2) (row h i e.1)).card := by
    have q := card_filter_add_card_filter_not (s := At A h.length)
      (fun i => hostG h ((row h i).symm e.2) (row h i e.1))
    have q' : (((At A h.length).filter fun i => hostG h ((row h i).symm e.2) (row h i e.1)).card : ℝ) + cA A h e =
        aA A h.length := by
      unfold cA aA; exact_mod_cast q
    linarith
  rw [c, ← sum_filter, sum_const, nsmul_eq_mul]

/-! ## Vertices and edges of the configurations -/

/-- The four vertices: two columns, two symbols. -/
def vset (h : List (Perm (Fin n))) (α : ℕ × (Fin n × Fin n)) : Finset (Fin n ⊕ Fin n) :=
  {Sum.inl α.2.1, Sum.inl α.2.2, Sum.inr (row h α.1 α.2.1), Sum.inr (row h α.1 α.2.2)}

theorem card_vset_le (α : ℕ × (Fin n × Fin n)) : (vset h α).card ≤ 4 := card_le_four

theorem mem_vset_inl {α : ℕ × (Fin n × Fin n)} {c : Fin n} : Sum.inl c ∈ vset h α ↔ c = α.2.1 ∨ c = α.2.2 := by
  simp [vset]

theorem mem_vset_inr {α : ℕ × (Fin n × Fin n)} {s : Fin n} :
    Sum.inr s ∈ vset h α ↔ s = row h α.1 α.2.1 ∨ s = row h α.1 α.2.2 := by
  simp [vset]

/-- The other column of a configuration. -/
def other (c : Fin n) (p : Fin n × Fin n) : Fin n := if c = p.1 then p.2 else p.1

theorem pair_eq {p q : Fin n × Fin n} (hp : p.1 < p.2) (hq : q.1 < q.2) {c : Fin n} (a : c = p.1 ∨ c = p.2)
    (b : c = q.1 ∨ c = q.2) (o : other c p = other c q) : p = q := by
  unfold other at o
  rcases a with a | a <;> rcases b with b | b
  · rw [if_pos a, if_pos b] at o
    exact Prod.ext (a.symm.trans b) o
  · have nb : c ≠ q.1 := by rw [b]; exact hq.ne'
    rw [if_pos a, if_neg nb] at o
    rw [← a, o, b] at hp
    exact absurd (hp.trans hq) (lt_irrefl _)
  · have na : c ≠ p.1 := by rw [a]; exact hp.ne'
    rw [if_neg na, if_pos b] at o
    rw [← b, ← o, a] at hq
    exact absurd (hp.trans hq) (lt_irrefl _)
  · have na : c ≠ p.1 := by rw [a]; exact hp.ne'
    have nb : c ≠ q.1 := by rw [b]; exact hq.ne'
    rw [if_neg na, if_neg nb] at o
    exact Prod.ext o (a.symm.trans b)

theorem card_col (c : Fin n) : (((cfg A h).filter fun α => Sum.inl c ∈ vset h α).card : ℝ) ≤ aA A h.length * n := by
  have le : ((cfg A h).filter fun α => Sum.inl c ∈ vset h α).card ≤
      (At A h.length ×ˢ (univ : Finset (Fin n))).card := by
    refine card_le_card_of_injOn (fun α => (α.1, other c α.2)) (fun α hα => ?_) fun α hα β hβ q => ?_
    · exact mem_product.2 ⟨(mem_cfg.1 (mem_filter.1 hα).1).1, mem_univ _⟩
    · obtain ⟨a1, a2⟩ := mem_filter.1 hα
      obtain ⟨b1, b2⟩ := mem_filter.1 hβ
      have i : α.1 = β.1 := by have := congrArg Prod.fst q; exact this
      exact Prod.ext i (pair_eq (mem_cfg.1 a1).2.1 (mem_cfg.1 b1).2.1 (mem_vset_inl.1 a2) (mem_vset_inl.1 b2)
        (by have := congrArg Prod.snd q; exact this))
  rw [card_product, card_univ, Fintype.card_fin] at le
  unfold aA; exact_mod_cast le

theorem symm_col {α : ℕ × (Fin n × Fin n)} {s : Fin n} (hs : Sum.inr s ∈ vset h α) :
    (row h α.1).symm s = α.2.1 ∨ (row h α.1).symm s = α.2.2 := by
  rcases mem_vset_inr.1 hs with q | q <;> rw [q]
  · exact Or.inl (symm_apply_apply _ _)
  · exact Or.inr (symm_apply_apply _ _)

theorem card_sym (s : Fin n) : (((cfg A h).filter fun α => Sum.inr s ∈ vset h α).card : ℝ) ≤ aA A h.length * n := by
  have le : ((cfg A h).filter fun α => Sum.inr s ∈ vset h α).card ≤
      (At A h.length ×ˢ (univ : Finset (Fin n))).card := by
    refine card_le_card_of_injOn (fun α => (α.1, other ((row h α.1).symm s) α.2)) (fun α hα => ?_) fun α hα β hβ q => ?_
    · exact mem_product.2 ⟨(mem_cfg.1 (mem_filter.1 hα).1).1, mem_univ _⟩
    · obtain ⟨a1, a2⟩ := mem_filter.1 hα
      obtain ⟨b1, b2⟩ := mem_filter.1 hβ
      have i : α.1 = β.1 := by have := congrArg Prod.fst q; exact this
      have o : other ((row h α.1).symm s) α.2 = other ((row h β.1).symm s) β.2 := by have := congrArg Prod.snd q; exact this
      have bc := symm_col b2
      rw [← i] at o bc
      exact Prod.ext i (pair_eq (mem_cfg.1 a1).2.1 (mem_cfg.1 b1).2.1 (symm_col a2) bc o)
  rw [card_product, card_univ, Fintype.card_fin] at le
  unfold aA; exact_mod_cast le

theorem card_vertex (u : Fin n ⊕ Fin n) : (((cfg A h).filter fun α => u ∈ vset h α).card : ℝ) ≤ aA A h.length * n := by
  rcases u with c | s
  · exact card_col c
  · exact card_sym s

/-- A set of configurations determined by its rows. -/
theorem card_by_row {S : Finset (ℕ × (Fin n × Fin n))} (hS : S ⊆ cfg A h)
    (inj : ∀ α ∈ S, ∀ β ∈ S, α.1 = β.1 → α.2 = β.2) : (S.card : ℝ) ≤ aA A h.length := by
  have le : S.card ≤ (At A h.length).card := by
    refine card_le_card_of_injOn (fun α => α.1) (fun α hα => (mem_cfg.1 (hS hα)).1) fun α hα β hβ q => ?_
    exact Prod.ext q (inj α hα β hβ q)
  unfold aA; exact_mod_cast le

theorem two_of_pair {p : Fin n × Fin n} (hp : p.1 < p.2) {c d : Fin n} (cd : c ≠ d) (a : c = p.1 ∨ c = p.2)
    (b : d = p.1 ∨ d = p.2) : p = if c < d then (c, d) else (d, c) := by
  rcases a with a | a <;> rcases b with b | b
  · exact absurd (a.trans b.symm) cd
  · have q : c < d := by rw [a, b]; exact hp
    rw [if_pos q]; exact Prod.ext a.symm b.symm
  · have q : ¬c < d := by rw [a, b]; exact not_lt.2 hp.le
    rw [if_neg q]; exact Prod.ext b.symm a.symm
  · exact absurd (a.trans b.symm) cd

theorem card_two (hh : Rect h) (hl : h.length ≤ n) {u v : Fin n ⊕ Fin n} (uv : u ≠ v) :
    (((cfg A h).filter fun α => u ∈ vset h α ∧ v ∈ vset h α).card : ℝ) ≤ 2 * n := by
  have an := aA_le_n (A := A) hl
  have mixed : ∀ c s : Fin n, (((cfg A h).filter fun α => Sum.inl c ∈ vset h α ∧ Sum.inr s ∈ vset h α).card : ℝ) ≤
      2 * n := by
    intro c s
    set S := (cfg A h).filter fun α => Sum.inl c ∈ vset h α ∧ Sum.inr s ∈ vset h α with hS
    have split := card_filter_add_card_filter_not (s := S) (fun α => row h α.1 c = s)
    have own : (S.filter fun α => row h α.1 c = s).card ≤ (univ : Finset (Fin n)).card := by
      refine card_le_card_of_injOn (fun α => other c α.2) (fun _ _ => mem_univ _) fun α hα β hβ q => ?_
      obtain ⟨a1, a2⟩ := mem_filter.1 hα
      obtain ⟨b1, b2⟩ := mem_filter.1 hβ
      obtain ⟨a3, a4, -⟩ := mem_filter.1 a1
      obtain ⟨b3, b4, -⟩ := mem_filter.1 b1
      have i : α.1 = β.1 := by
        by_contra ne
        exact row_ne hh (cfg_lt a3) (cfg_lt b3) ne c (a2.trans b2.symm)
      exact Prod.ext i (pair_eq (mem_cfg.1 a3).2.1 (mem_cfg.1 b3).2.1 (mem_vset_inl.1 a4) (mem_vset_inl.1 b4) q)
    have rest : ((S.filter fun α => ¬row h α.1 c = s).card : ℝ) ≤ aA A h.length := by
      refine card_by_row ((filter_subset _ _).trans (filter_subset _ _)) fun α hα β hβ i => ?_
      have key : ∀ γ ∈ S.filter (fun α => ¬row h α.1 c = s),
          γ.2 = if c < (row h γ.1).symm s then (c, (row h γ.1).symm s) else ((row h γ.1).symm s, c) := by
        intro γ hγ
        obtain ⟨g1, g2⟩ := mem_filter.1 hγ
        obtain ⟨g3, g4, g5⟩ := mem_filter.1 g1
        have ne : c ≠ (row h γ.1).symm s := fun q => g2 (by rw [q, apply_symm_apply])
        exact two_of_pair (mem_cfg.1 g3).2.1 ne (mem_vset_inl.1 g4) (symm_col g5)
      rw [key α hα, key β hβ, i]
    have own' : ((S.filter fun α => row h α.1 c = s).card : ℝ) ≤ n := by
      rw [card_univ, Fintype.card_fin] at own
      exact_mod_cast own
    have : (S.card : ℝ) = (S.filter fun α => row h α.1 c = s).card + (S.filter fun α => ¬row h α.1 c = s).card := by
      exact_mod_cast split.symm
    linarith
  have same : ∀ S ⊆ cfg A h, (∀ α ∈ S, ∀ β ∈ S, α.1 = β.1 → α.2 = β.2) → (S.card : ℝ) ≤ 2 * n := by
    intro S s1 s2
    have := card_by_row s1 s2
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  rcases u with c | s <;> rcases v with d | t
  · have cd : c ≠ d := fun q => uv (by rw [q])
    refine same _ (filter_subset _ _) fun α hα β hβ _ => ?_
    have key : ∀ γ ∈ (cfg A h).filter (fun α => Sum.inl c ∈ vset h α ∧ Sum.inl d ∈ vset h α),
        γ.2 = if c < d then (c, d) else (d, c) := by
      intro γ hγ
      obtain ⟨g1, g2, g3⟩ := mem_filter.1 hγ
      exact two_of_pair (mem_cfg.1 g1).2.1 cd (mem_vset_inl.1 g2) (mem_vset_inl.1 g3)
    rw [key α hα, key β hβ]
  · exact mixed c t
  · have e : ((cfg A h).filter fun α => Sum.inr s ∈ vset h α ∧ Sum.inl d ∈ vset h α) =
        (cfg A h).filter fun α => Sum.inl d ∈ vset h α ∧ Sum.inr s ∈ vset h α :=
      filter_congr fun _ _ => and_comm
    rw [e]; exact mixed d s
  · have st : s ≠ t := fun q => uv (by rw [q])
    refine same _ (filter_subset _ _) fun α hα β hβ i => ?_
    have key : ∀ γ ∈ (cfg A h).filter (fun α => Sum.inr s ∈ vset h α ∧ Sum.inr t ∈ vset h α),
        γ.2 = if (row h γ.1).symm s < (row h γ.1).symm t then ((row h γ.1).symm s, (row h γ.1).symm t)
          else ((row h γ.1).symm t, (row h γ.1).symm s) := by
      intro γ hγ
      obtain ⟨g1, g2, g3⟩ := mem_filter.1 hγ
      exact two_of_pair (mem_cfg.1 g1).2.1 (fun q => st ((row h γ.1).symm.injective q)) (symm_col g2) (symm_col g3)
    rw [key α hα, key β hβ, i]

/-- In a given row, an edge belongs to one configuration only. -/
theorem same_row {α β : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) (hβ : β ∈ cfg A h) (i : α.1 = β.1)
    {g : Fin n × Fin n} (a : g = e1 h α ∨ g = e2 h α) (b : g = e1 h β ∨ g = e2 h β) : α = β := by
  have key : ∀ γ ∈ cfg A h, (g = e1 h γ ∨ g = e2 h γ) →
      (g.1 = γ.2.1 ∨ g.1 = γ.2.2) ∧ other g.1 γ.2 = (row h γ.1).symm g.2 := by
    intro γ hγ q
    have lt := (mem_cfg.1 hγ).2.1
    rcases q with q | q <;> rw [q]
    · refine ⟨Or.inl rfl, ?_⟩
      show other γ.2.1 γ.2 = (row h γ.1).symm (row h γ.1 γ.2.2)
      rw [symm_apply_apply]; exact if_pos rfl
    · refine ⟨Or.inr rfl, ?_⟩
      show other γ.2.2 γ.2 = (row h γ.1).symm (row h γ.1 γ.2.1)
      rw [symm_apply_apply]; exact if_neg lt.ne'
  obtain ⟨a1, a2⟩ := key α hα a
  obtain ⟨b1, b2⟩ := key β hβ b
  rw [← i] at b2
  exact Prod.ext i (pair_eq (mem_cfg.1 hα).2.1 (mem_cfg.1 hβ).2.1 a1 b1 (a2.trans b2.symm))

theorem card_edge (g : Fin n × Fin n) :
    (((cfg A h).filter fun α => g = e1 h α ∨ g = e2 h α).card : ℝ) ≤ aA A h.length := by
  refine card_by_row (filter_subset _ _) fun α hα β hβ i => ?_
  obtain ⟨a1, a2⟩ := mem_filter.1 hα
  obtain ⟨b1, b2⟩ := mem_filter.1 hβ
  rw [same_row a1 b1 i a2 b2]

/-- The other edge of two configurations which share one. -/
theorem partner (hh : Rect h) {α β : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) (hβ : β ∈ cfg A h) (ne : α ≠ β)
    {g f f' : Fin n × Fin n} (a : (g = e1 h α ∧ f = e2 h α) ∨ (g = e2 h α ∧ f = e1 h α))
    (b : (g = e1 h β ∧ f' = e2 h β) ∨ (g = e2 h β ∧ f' = e1 h β)) : Apart f f' := by
  have i : α.1 ≠ β.1 := fun i => ne (same_row hα hβ i (a.imp And.left And.left) (b.imp And.left And.left))
  have key : ∀ γ ∈ cfg A h, ∀ f : Fin n × Fin n, ((g = e1 h γ ∧ f = e2 h γ) ∨ (g = e2 h γ ∧ f = e1 h γ)) →
      f = ((row h γ.1).symm g.2, row h γ.1 g.1) := by
    intro γ _ f q
    rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
    · show e2 h γ = ((row h γ.1).symm (row h γ.1 γ.2.2), row h γ.1 γ.2.1)
      rw [symm_apply_apply]; rfl
    · show e1 h γ = ((row h γ.1).symm (row h γ.1 γ.2.1), row h γ.1 γ.2.2)
      rw [symm_apply_apply]; rfl
  rw [key α hα f a, key β hβ f' b]
  have al := cfg_lt hα
  have bl := cfg_lt hβ
  refine ⟨fun q => ?_, fun q => row_ne hh al bl i g.1 q⟩
  have q' : (row h α.1).symm g.2 = (row h β.1).symm g.2 := q
  have r1 : row h α.1 ((row h α.1).symm g.2) = g.2 := apply_symm_apply _ _
  have r2 : row h β.1 ((row h α.1).symm g.2) = g.2 := by rw [q']; exact apply_symm_apply _ _
  exact row_ne hh al bl i _ (r1.trans r2.symm)

/-! ## `MomentBound` for lists -/

theorem abs_ex_list {C : ℝ} {t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (mom : ∀ H ⊆ edges G, H.card ≤ 8 → ∀ I, Isolated H I → ∀ k : Fin n × Fin n → ℕ, (∀ e ∈ H, 1 ≤ k e) →
      (∀ e ∈ I, k e = 1) →
      |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C / (n : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C / (n : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C * R / (n : ℝ) ^ (H.card + 2)))
    (L : List (Fin n × Fin n)) (hL : ∀ e ∈ L, e ∈ edges G) (len : L.length ≤ 8) (I : Finset (Fin n × Fin n))
    (hI : Isolated L.toFinset I) (one : ∀ e ∈ I, L.count e = 1) :
    |ex G (fun σ => (L.map fun e => me ((n : ℝ) - t) e σ).prod)| ≤ C / (n : ℝ) ^ L.toFinset.card ∧
      (I.Nonempty → |ex G (fun σ => (L.map fun e => me ((n : ℝ) - t) e σ).prod)| ≤ C / (n : ℝ) ^ (L.toFinset.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |ex G (fun σ => (L.map fun e => me ((n : ℝ) - t) e σ).prod)| ≤ C * R / (n : ℝ) ^ (L.toFinset.card + 2)) := by
  have e : (fun σ : Perm (Fin n) => (L.map fun e => me ((n : ℝ) - t) e σ).prod) =
      fun σ => ∏ e ∈ L.toFinset, me ((n : ℝ) - t) e σ ^ L.count e := by
    funext σ; exact prod_list_map_count L _
  rw [e]
  exact mom L.toFinset (fun x hx => hL x (List.mem_toFinset.1 hx)) ((List.toFinset_card_le L).trans len) I hI _
    (fun x hx => List.count_pos_iff.2 (List.mem_toFinset.1 hx)) one

end Intercalates.Cov
