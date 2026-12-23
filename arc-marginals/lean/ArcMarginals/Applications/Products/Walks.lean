module

public import Mathlib

@[expose] public section

/-!
# Walks, periods and Eulerian weights in a small strongly connected digraph
-/

namespace Applications.Products

open Finset

variable {α : Type*}

/-- `Walk R k a b`: there is a walk of length `k` from `a` to `b` in the digraph `R`. -/
def Walk (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, R a c ∧ Walk R k c b

/-- Strong connectivity. -/
def StronglyConnected (R : α → α → Prop) : Prop := ∀ a b, ∃ k, Walk R k a b

/-- `p` is the period of `R`: the gcd of the lengths of its closed walks. -/
structure IsPeriod (R : α → α → Prop) (p : ℕ) : Prop where
  dvd : ∀ a k, Walk R k a a → p ∣ k
  greatest : ∀ d, (∀ a k, Walk R k a a → d ∣ k) → d ∣ p

/-- A period class map: every arc increases the class by one. -/
def IsClassMap (R : α → α → Prop) {p : ℕ} (h : α → ZMod p) : Prop := ∀ a b, R a b → h b = h a + 1

variable {R : α → α → Prop}

lemma walk_append {k l : ℕ} {a b c : α} (h1 : Walk R k a b) (h2 : Walk R l b c) : Walk R (k + l) a c := by
  induction k generalizing a with
  | zero => cases h1; rwa [zero_add]
  | succ k ih =>
    obtain ⟨d, hd, h⟩ := h1
    rw [Nat.succ_add]
    exact ⟨d, hd, ih h⟩

lemma walk_succ_right {k : ℕ} {a b : α} (h : Walk R (k + 1) a b) : ∃ c, Walk R k a c ∧ R c b := by
  induction k generalizing a with
  | zero =>
    obtain ⟨c, hc, h⟩ := h
    cases h
    exact ⟨a, rfl, hc⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨d, hd, he⟩ := ih h
    exact ⟨d, ⟨c, hc, hd⟩, he⟩

lemma walk_class {p : ℕ} {h : α → ZMod p} (hh : IsClassMap R h) {k : ℕ} {a b : α} (w : Walk R k a b) :
    h b = h a + k := by
  induction k generalizing a with
  | zero => cases w; simp
  | succ k ih =>
    obtain ⟨c, hc, w⟩ := w
    rw [ih w, hh a c hc]
    push_cast
    ring

lemma exists_out [Nontrivial α] (hs : StronglyConnected R) (a : α) : ∃ c, R a c := by
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨k, hk⟩ := hs a b
  cases k with
  | zero => exact absurd (show a = b from hk) hb.symm
  | succ k => exact ⟨_, hk.choose_spec.1⟩

lemma exists_in [Nontrivial α] (hs : StronglyConnected R) (a : α) : ∃ c, R c a := by
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨k, hk⟩ := hs b a
  cases k with
  | zero => exact absurd (show b = a from hk) hb
  | succ k =>
    obtain ⟨c, -, hc⟩ := walk_succ_right hk
    exact ⟨c, hc⟩

lemma exists_walk_length [Nontrivial α] (hs : StronglyConnected R) (a : α) (k : ℕ) : ∃ b, Walk R k a b := by
  induction k generalizing a with
  | zero => exact ⟨a, rfl⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := exists_out hs a
    obtain ⟨b, hb⟩ := ih c
    exact ⟨b, c, hc, hb⟩

lemma classMap_surjective [Nontrivial α] (hs : StronglyConnected R) {p : ℕ} [NeZero p] {h : α → ZMod p}
    (hh : IsClassMap R h) : Function.Surjective h := by
  intro c
  obtain ⟨a⟩ : Nonempty α := inferInstance
  obtain ⟨b, hb⟩ := exists_walk_length hs a (c - h a).val
  exact ⟨b, by rw [walk_class hh hb, ZMod.natCast_zmod_val]; ring⟩

lemma period_pos [Nontrivial α] (hs : StronglyConnected R) {p : ℕ} (hp : IsPeriod R p) : 0 < p := by
  obtain ⟨a⟩ : Nonempty α := inferInstance
  obtain ⟨c, hc⟩ := exists_out hs a
  obtain ⟨k, hk⟩ := hs c a
  have h := hp.dvd a (k + 1) ⟨c, hc, hk⟩
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at h; omega

lemma period_le_card [Nontrivial α] [Fintype α] (hs : StronglyConnected R) {p : ℕ} (hp : IsPeriod R p)
    {h : α → ZMod p} (hh : IsClassMap R h) : p ≤ Fintype.card α := by
  have : NeZero p := ⟨(period_pos hs hp).ne'⟩
  simpa using Fintype.card_le_of_surjective h (classMap_surjective hs hh)

/-- Walks of every large length in the right class. -/
lemma exists_walk_of_large [Nontrivial α] (hs : StronglyConnected R) {p : ℕ} (hp : IsPeriod R p)
    {h : α → ZMod p} (hh : IsClassMap R h) (a b : α) :
    ∃ N : ℕ, ∀ L ≥ N, (L : ZMod p) = h b - h a → Walk R L a b := by
  set S : Set ℕ := {k | Walk R k a a} with hS
  have hdvd : Nat.setGcd S ∣ p := by
    refine hp.greatest _ fun c m hm => ?_
    obtain ⟨l1, h1⟩ := hs a c
    obtain ⟨l2, h2⟩ := hs c a
    have e1 : Nat.setGcd S ∣ l1 + l2 := Nat.setGcd_dvd_of_mem (walk_append h1 h2)
    have e2 : Nat.setGcd S ∣ l1 + l2 + m := by
      refine Nat.setGcd_dvd_of_mem ?_
      have := walk_append h1 (walk_append hm h2)
      rwa [show l1 + (m + l2) = l1 + l2 + m by ring] at this
    exact (Nat.dvd_add_right e1).1 e2
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
  have hcl : ∀ m ∈ AddSubmonoid.closure S, Walk R m a a := by
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact hx
    | zero => rfl
    | add x y _ _ hx hy => exact walk_append hx hy
  obtain ⟨l, hl⟩ := hs a b
  refine ⟨N + l, fun L hL hmod => ?_⟩
  have h1 := walk_class hh hl
  have h2 : ((L - l : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (by omega), hmod, h1]; ring
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := walk_append (hcl _ (hN _ (by omega) (hdvd.trans h2))) hl
  rwa [Nat.sub_add_cancel (by omega)] at this

/-! ## Eulerian weights -/

/-- A list from `a` to `b` without repetition along arcs. -/
lemma exists_simple_path [DecidableEq α] {a b : α} {k : ℕ} (w : Walk R k a b) :
    ∃ l : List α, l.IsChain R ∧ l.Nodup ∧ l.head? = some a ∧ l.getLast? = some b := by
  induction k generalizing a with
  | zero =>
    exact ⟨[a], by simp, by simp, rfl, congrArg some (show a = b from w)⟩
  | succ k ih =>
    obtain ⟨c, hc, w⟩ := w
    obtain ⟨l, h1, h2, h3, h4⟩ := ih w
    by_cases ha : a ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: t, h1.suffix (List.suffix_append _ _), h2.sublist (List.sublist_append_right _ _), rfl, ?_⟩
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h4
    · refine ⟨a :: l, ?_, List.nodup_cons.2 ⟨ha, h2⟩, rfl, ?_⟩
      · refine List.isChain_cons.2 ⟨fun y hy => ?_, h1⟩
        rw [h3, Option.mem_some_iff] at hy
        exact hy ▸ hc
      · cases l with
        | nil => simp at h3
        | cons x l => rwa [List.getLast?_cons_cons]

/-- Every arc lies on a simple cycle. -/
lemma exists_cycle_perm [DecidableEq α] (hs : StronglyConnected R) {u v : α} (huv : R u v) (hne : u ≠ v) :
    ∃ (σ : Equiv.Perm α) (s : Finset α), u ∈ s ∧ σ u = v ∧ (∀ x ∈ s, R x (σ x)) ∧ ∀ x, σ x ∈ s ↔ x ∈ s := by
  obtain ⟨k, hk⟩ := hs v u
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_simple_path hk
  have hlen : 0 < l.length := by
    cases l with
    | nil => simp at h3
    | cons => simp
  have h0 : l[0]'hlen = v := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at h3
    exact Option.some_injective _ h3
  have hl : l[l.length - 1]'(by omega) = u := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h4
    exact Option.some_injective _ h4
  have hstep : ∀ (i : ℕ) (hi : i < l.length),
      l.formPerm (l[i]) = l[(i + 1) % l.length]'(Nat.mod_lt _ hlen) := fun i hi =>
    List.formPerm_apply_getElem l h2 i hi
  have hu : l.formPerm u = v := by
    have := hstep (l.length - 1) (by omega)
    rw [hl] at this
    rw [this]
    simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    exact h0
  refine ⟨l.formPerm, l.toFinset, ?_, hu, fun x hx => ?_, fun x => ?_⟩
  · rw [List.mem_toFinset, ← hl]; exact List.getElem_mem _
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hx)
    by_cases hlast : i = l.length - 1
    · subst hlast
      rw [hl, hu]
      exact huv
    · rw [hstep i hi]
      have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      exact h1.getElem i (by omega)
  · rw [List.mem_toFinset, List.mem_toFinset]
    exact List.formPerm_mem_iff_mem

/-- A positive Eulerian weight on the arcs, uniform in the digraph: entries at least `b⁻³`, degrees at most `1`. -/
structure EulerWeight (R : α → α → Prop) [Fintype α] (b : ℕ) where
  Q : α → α → ℝ
  nonneg : ∀ u v, 0 ≤ Q u v
  zero : ∀ u v, ¬ R u v → Q u v = 0
  low : ∀ u v, R u v → ((b : ℝ) ^ 3)⁻¹ ≤ Q u v
  euler : ∀ u, ∑ v, Q u v = ∑ v, Q v u
  deg_le : ∀ u, ∑ v, Q u v ≤ 1

theorem exists_eulerWeight [Fintype α] [DecidableEq α] (hs : StronglyConnected R) (hl : ∀ a, ¬ R a a)
    {b : ℕ} (hb : 1 ≤ b) (hcard : Fintype.card α ≤ b) : Nonempty (EulerWeight R b) := by
  classical
  set A : Finset (α × α) := univ.filter fun e => R e.1 e.2 with hA
  have hne : ∀ u v, R u v → u ≠ v := fun u v h e => hl u (e ▸ h)
  have hex : ∀ e ∈ A, ∃ (σ : Equiv.Perm α) (s : Finset α), e.1 ∈ s ∧ σ e.1 = e.2 ∧
      (∀ x ∈ s, R x (σ x)) ∧ ∀ x, σ x ∈ s ↔ x ∈ s := fun e he => by
    have h := (mem_filter.1 he).2
    exact exists_cycle_perm hs h (hne _ _ h)
  choose! σ s h1 h2 h3 h4 using hex
  set M : α → α → ℝ := fun u v => ∑ e ∈ A, if u ∈ s e ∧ σ e u = v then 1 else 0 with hM
  have hrow : ∀ u, ∑ v, M u v = ∑ e ∈ A, if u ∈ s e then (1 : ℝ) else 0 := fun u => by
    rw [hM, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [ite_and]
    rw [sum_ite_irrel]
    simp
  have hcol : ∀ u, ∑ v, M v u = ∑ e ∈ A, if u ∈ s e then (1 : ℝ) else 0 := fun u => by
    rw [hM, sum_comm]
    refine sum_congr rfl fun e he => ?_
    have : ∀ v, (v ∈ s e ∧ σ e v = u) ↔ (v = (σ e).symm u ∧ u ∈ s e) := fun v => by
      constructor
      · rintro ⟨hv, rfl⟩
        exact ⟨by simp, (h4 e he v).2 hv⟩
      · rintro ⟨rfl, hu⟩
        refine ⟨(h4 e he _).1 (by simpa using hu), by simp⟩
    simp only [this, ite_and]
    rw [sum_ite_eq' univ ((σ e).symm u) fun _ => if u ∈ s e then (1 : ℝ) else 0]
    simp
  have hAcard : (A.card : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : A.card ≤ b ^ 2 := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_prod, sq]
      exact Nat.mul_le_mul hcard hcard
    exact_mod_cast this
  have hb0 : (0 : ℝ) < (b : ℝ) ^ 3 := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have hM0 : ∀ u v, 0 ≤ M u v := fun u v => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hdeg : ∀ u, ∑ v, M u v ≤ (b : ℝ) ^ 3 := fun u => by
    rw [hrow]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    refine le_trans ?_ (hAcard.trans (pow_le_pow_right₀ hb1 (by norm_num)))
    refine (sum_le_sum fun e _ => show (if u ∈ s e then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num).trans ?_
    simp
  refine ⟨{ Q := fun u v => M u v / (b : ℝ) ^ 3, nonneg := fun u v => div_nonneg (hM0 u v) hb0.le,
            zero := fun u v h => ?_, low := fun u v h => ?_, euler := fun u => ?_, deg_le := fun u => ?_ }⟩
  · have : M u v = 0 := sum_eq_zero fun e he => if_neg fun ⟨hu, hv⟩ => h (hv ▸ h3 e he u hu)
    rw [this, zero_div]
  · have he : (u, v) ∈ A := mem_filter.2 ⟨mem_univ _, h⟩
    have : (1 : ℝ) ≤ M u v := by
      have := single_le_sum (f := fun e => if u ∈ s e ∧ σ e u = v then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) he
      rwa [if_pos ⟨h1 _ he, h2 _ he⟩] at this
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right this hb0.le
  · rw [← sum_div, ← sum_div, hrow, hcol]
  · rw [← sum_div, div_le_one hb0]
    exact hdeg u

end Applications.Products

namespace Applications.Products

/-- Every digraph has a period (the gcd of its closed walk lengths). -/
lemma exists_isPeriod {α : Type*} (R : α → α → Prop) : ∃ p, IsPeriod R p := by
  refine ⟨Nat.setGcd {k | ∃ a, Walk R k a a}, fun a k w => Nat.setGcd_dvd_of_mem ⟨a, w⟩, fun d hd => ?_⟩
  exact Nat.dvd_setGcd_iff.2 fun k ⟨a, w⟩ => hd a k w

/-- A strongly connected digraph has a period class map. -/
lemma exists_classMap {α : Type*} [Nonempty α] {R : α → α → Prop} (hs : StronglyConnected R) {p : ℕ}
    (hp : IsPeriod R p) : ∃ h : α → ZMod p, IsClassMap R h := by
  obtain ⟨o⟩ : Nonempty α := inferInstance
  choose len hlen using fun a => hs o a
  refine ⟨fun a => (len a : ZMod p), fun a c hac => ?_⟩
  obtain ⟨l, hl⟩ := hs c o
  have h1 : p ∣ len c + l := (ZMod.natCast_eq_zero_iff _ _).1 ((ZMod.natCast_eq_zero_iff _ _).2
    (hp.dvd o _ (walk_append (hlen c) hl)))
  have h2 : p ∣ (len a + 1) + l := hp.dvd o _ (walk_append (walk_append (hlen a)
    (show Walk R 1 a c from ⟨c, hac, rfl⟩)) hl)
  rw [← ZMod.natCast_eq_zero_iff] at h1 h2
  push_cast at h1 h2
  linear_combination h1 - h2

end Applications.Products
