module

public import Jackson.Law
public import Jackson.Splice

/-! # A random reply for a given orientation of the request -/

@[expose] public section

namespace Jackson
open Finset Real Function Realization

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Entries of the pairs of the request `F`, for the orientation `o`. -/
abbrev Ent (F : V → V) (o : V → Bool) := {x : V // F x ≠ x ∧ o x = true}

section
variable {F : V → V} {o : V → Bool} (hF : Involutive F) (ho : ∀ x, F x ≠ x → o (F x) ≠ o x)

include hF ho in
lemma exit_free {x : V} (h : F x ≠ x) (h' : o x = false) : F (F x) ≠ F x ∧ o (F x) = true :=
  ⟨by rw [hF x]; exact h.symm, by have := ho x h; rw [h'] at this; simpa using this⟩

/-- The reply given by a cyclic order of the pairs. -/
def replyOf (σ : Equiv.Perm (Ent F o)) (x : V) : V :=
  if h : F x ≠ x ∧ o x = true then F (σ.symm ⟨x, h⟩)
  else if h' : F x ≠ x ∧ o x = false then σ ⟨F x, exit_free hF ho h'.1 h'.2⟩ else x

lemma replyOf_ent (σ : Equiv.Perm (Ent F o)) (q : Ent F o) : replyOf hF ho σ q = F (σ.symm q) := by
  simp only [replyOf, dif_pos q.2]

lemma replyOf_exit (σ : Equiv.Perm (Ent F o)) (q : Ent F o) : replyOf hF ho σ (F q) = σ q := by
  have h1 : o (F q) = false := by have := ho q q.2.1; rw [q.2.2] at this; simpa using this
  have h2 : F (F q) ≠ F q := by rw [hF]; exact q.2.1.symm
  have e : (⟨F (F q), exit_free hF ho h2 h1⟩ : Ent F o) = q := Subtype.ext (hF q)
  simp only [replyOf, h1, h2, ne_eq, not_false_eq_true, true_and, and_true, dif_pos, Bool.false_eq_true, dif_neg]
  rw [e]

include hF ho in
lemma ent_cases (x : V) : F x = x ∨ (∃ q : Ent F o, (q : V) = x) ∨ ∃ q : Ent F o, F q = x := by
  by_cases h : F x = x
  · exact Or.inl h
  cases h' : o x
  · exact Or.inr (Or.inr ⟨⟨F x, exit_free hF ho h h'⟩, hF x⟩)
  · exact Or.inr (Or.inl ⟨⟨x, h, h'⟩, rfl⟩)

lemma replyOf_fix (σ : Equiv.Perm (Ent F o)) {x : V} (h : F x = x) : replyOf hF ho σ x = x := by
  simp [replyOf, h]

theorem replyOf_solves (σ : Equiv.Perm (Ent F o)) (hσ : IsCircuit σ) : Solves F (replyOf hF ho σ) := by
  have oF : ∀ q : Ent F o, o (F q) = false := fun q => by have := ho q q.2.1; rw [q.2.2] at this; simpa using this
  refine ⟨fun x => ?_, fun x => ?_, fun x y hx hy K c1 c2 hxK => ?_⟩
  · rcases ent_cases hF ho x with h | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [replyOf_fix hF ho σ h, replyOf_fix hF ho σ h]
    · rw [replyOf_ent, replyOf_exit]; simp
    · rw [replyOf_exit, replyOf_ent]; simp
  · rcases ent_cases hF ho x with h | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simp [replyOf_fix hF ho σ h, h]
    · refine iff_of_false (fun e => ?_) q.2.1
      rw [replyOf_ent] at e
      have := oF (σ.symm q); rw [e, q.2.2] at this; exact absurd this (by simp)
    · refine iff_of_false (fun e => ?_) (by rw [hF]; exact q.2.1.symm)
      rw [replyOf_exit] at e
      have := oF q; rw [← e, (σ q).2.2] at this; exact absurd this (by simp)
  · have cF := mem_iff_of_closed hF c1
    have step : ∀ q : Ent F o, (q : V) ∈ K → (σ q : V) ∈ K := fun q hq => by
      rw [← replyOf_exit hF ho σ q]; exact c2 _ (c1 _ hq)
    have all : ∀ q q' : Ent F o, (q : V) ∈ K → (q' : V) ∈ K := fun q q' hq => by
      obtain ⟨n, hn⟩ := (hσ q q').exists_nat_pow_eq
      rw [← hn]
      clear hn
      induction n with
      | zero => simpa using hq
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact step _ ih
    have rep : ∀ z, F z ≠ z → ∃ q : Ent F o, ((q : V) ∈ K ↔ z ∈ K) := fun z hz => by
      rcases ent_cases hF ho z with h | ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact absurd h hz
      · exact ⟨q, Iff.rfl⟩
      · exact ⟨q, (cF _).symm⟩
    obtain ⟨q, hq⟩ := rep x hx
    obtain ⟨q', hq'⟩ := rep y hy
    exact hq'.1 (all q q' (hq.2 hxK))

end

open Classical in
/-- Probability that `x` is matched with `y`. -/
noncomputable def pr (ν : (V → V) → ℝ) (x y : V) : ℝ := ∑ P, if P x = y then ν P else 0

open Classical in
/-- Number of edges between two sets. -/
noncomputable def eb (H : SimpleGraph V) (A B : Finset V) : ℕ := ((A ×ˢ B).filter fun z => H.Adj z.1 z.2).card

/-- A finite law on legal replies. -/
structure ReplyLaw (F : V → V) (H Z : SimpleGraph V) (ν : (V → V) → ℝ) : Prop where
  nonneg : ∀ P, 0 ≤ ν P
  sum_one : ∑ P, ν P = 1
  supp : ∀ P, ν P ≠ 0 → Solves F P ∧ ∀ x, P x ≠ x → H.Adj x (P x) ∧ ¬ Z.Adj x (P x) ∧ P x ≠ F x

open Classical in
/-- Pairs that the random reply uses with the expected probability. -/
def Usable (F : V → V) (H Z : SimpleGraph V) (x y : V) : Prop :=
  F x ≠ x ∧ F y ≠ y ∧ H.Adj x y ∧ y ≠ F x ∧ ¬ Z.Adj x y

lemma Usable.symm {F : V → V} (hF : Involutive F) {H Z : SimpleGraph V} {x y : V} (h : Usable F H Z x y) :
    Usable F H Z y x := ⟨h.2.1, h.1, h.2.2.1.symm, fun e => h.2.2.2.1 (by rw [e, hF]), fun e => h.2.2.2.2 e.symm⟩

open Classical in
theorem pairLaw {ε₀ : ℝ} (hε : 0 < ε₀) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (F : V → V) (o : V → Bool) (H Z : SimpleGraph V) (Δ M : ℝ), Involutive F → (∀ x, F x ≠ x → o (F x) ≠ o x) →
    log (Fintype.card (Ent F o)) ≤ 4 * log n ^ 2 → 0 < Δ → ε₀ * log n ^ 2 ≤ log Δ → Δ ≤ 2 * Fintype.card (Ent F o) →
    Fintype.card (Ent F o) ≤ M →
    (∀ x, F x ≠ x → |((univ.filter fun y => o y ≠ o x ∧ Usable F H Z x y).card : ℝ) - Δ| ≤ Δ / n) →
    (∀ A B : Finset V, Disjoint A B → (eb H A B : ℝ) ≤ Δ * (A.card * B.card / M + (A.card + B.card) / 100)) →
    ∃ ν, ReplyLaw F H Z ν ∧ ∀ x y, Usable F H Z x y →
      (o x = o y → pr ν x y = 0) ∧ (o x ≠ o y → |pr ν x y - 1 / Δ| ≤ 1 / (√n * Δ)) := by
  obtain ⟨n₁, h1⟩ := digraphLaw hε
  refine ⟨max n₁ 10, fun n hn V _ _ F o H Z Δ M hF ho hu hΔ hΔ1 hΔ2 hM hdeg hexp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have N1 : (10:ℝ) ≤ n := by exact_mod_cast hn.2
  let B : Ent F o → Ent F o → Prop := fun q q' => Usable F H Z (F q) q'
  have oF : ∀ q : Ent F o, o (F q) = false := fun q => by have := ho q q.2.1; rw [q.2.2] at this; simpa using this
  have fF : ∀ q : Ent F o, F (F q) ≠ F q := fun q => by rw [hF]; exact q.2.1.symm
  have row : ∀ q, |((univ.filter fun q' => B q q').card : ℝ) - Δ| ≤ Δ / n := fun q => by
    have := hdeg (F q) (fF q)
    convert this using 4
    refine card_bij (fun q' _ => (q' : V)) (fun q' h => ?_) (fun a _ b _ h => Subtype.ext h) (fun y h => ?_)
    · simp only [mem_filter, mem_univ, true_and, B] at h ⊢
      exact ⟨by rw [oF, q'.2.2]; simp, h⟩
    · simp only [mem_filter, mem_univ, true_and] at h
      exact ⟨⟨y, h.2.2.1, by have := h.1; rw [oF] at this; simpa using this⟩, by simpa [B] using h.2, rfl⟩
  have col : ∀ q', |((univ.filter fun q => B q q').card : ℝ) - Δ| ≤ Δ / n := fun q' => by
    have := hdeg q' q'.2.1
    convert this using 4
    refine card_bij (fun q _ => F (q : V)) (fun q h => ?_) (fun a _ b _ h => Subtype.ext (hF.injective h)) (fun y h => ?_)
    · simp only [mem_filter, mem_univ, true_and, B] at h ⊢
      exact ⟨by rw [oF, q'.2.2]; simp, h.symm hF⟩
    · simp only [mem_filter, mem_univ, true_and] at h
      have hy : o y = false := by have := h.1; rw [q'.2.2] at this; simpa using this
      exact ⟨⟨F y, exit_free hF ho h.2.2.1 hy⟩, by simpa [B, hF y] using h.2.symm hF, hF y⟩
  set u := Fintype.card (Ent F o)
  have u0 : (0:ℝ) < u := by linarith
  have M0 : 0 < M := u0.trans_le hM
  obtain ⟨μ, m0, m1, m2, m3⟩ := h1 n hn.1 (Ent F o) B Δ (fun q h => h.2.2.2.1 (hF q).symm) hu hΔ hΔ1 hΔ2
    (fun q => by simpa using row q) (fun q => by simpa using col q) (fun S T hST => by
      -- expansion
      let A : Finset V := S.image fun q : Ent F o => F q
      let C : Finset V := T.image fun q : Ent F o => (q : V)
      have cA : A.card = S.card := card_image_of_injective _ fun a b h => Subtype.ext (hF.injective h)
      have cC : C.card = T.card := card_image_of_injective _ Subtype.val_injective
      have dis : Disjoint A C := by
        rw [disjoint_left]; intro x hx hx'
        obtain ⟨q, -, rfl⟩ := mem_image.1 hx
        obtain ⟨q', -, h⟩ := mem_image.1 hx'
        have := oF q; rw [← h, q'.2.2] at this; exact absurd this (by simp)
      have e1 : ∑ q ∈ S, ∑ q' ∈ T, ind B q q' ≤ eb H A C := by
        have : ∑ q ∈ S, ∑ q' ∈ T, ind B q q' = ((S ×ˢ T).filter fun z => B z.1 z.2).card := by
          rw [card_filter, Nat.cast_sum, sum_product]
          exact sum_congr rfl fun q _ => sum_congr rfl fun q' _ => by simp [ind]
        rw [this, Nat.cast_le]
        refine card_le_card_of_injOn (fun z => (F z.1, (z.2 : V))) (fun z hz => ?_) (fun a _ b _ h => ?_)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hz
          obtain ⟨h3, h4⟩ := mem_product.1 h1
          exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ h3, mem_image_of_mem _ h4⟩, h2.2.2.1⟩
        · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          exact Prod.ext (Subtype.ext (hF.injective h1)) (Subtype.ext h2)
      have e2 := hexp A C dis
      rw [cA, cC] at e2
      have e3 : bdry (ind B) S T = ∑ q ∈ S, ∑ q', ind B q q' + ∑ q' ∈ T, ∑ q, ind B q q' - 2 * ∑ q ∈ S, ∑ q' ∈ T, ind B q q' := by
        have a1 : ∑ q ∈ S, ∑ q', ind B q q' = ∑ q, ∑ q', if q ∈ S then ind B q q' else 0 := by
          rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
          rw [show (univ.filter (· ∈ S)) = S by ext; simp]
          rw [sum_eq_zero (s := univ.filter fun q => q ∉ S) fun q hq => by simp [(mem_filter.1 hq).2], add_zero]
          exact sum_congr rfl fun q hq => by simp [hq]
        have a2 : ∑ q' ∈ T, ∑ q, ind B q q' = ∑ q, ∑ q', if q' ∈ T then ind B q q' else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
          rw [sum_ite_mem, univ_inter]
        have a3 : ∑ q ∈ S, ∑ q' ∈ T, ind B q q' = ∑ q, ∑ q', if q ∈ S ∧ q' ∈ T then ind B q q' else 0 := by
          have : ∀ q, (∑ q', if q ∈ S ∧ q' ∈ T then ind B q q' else 0) = if q ∈ S then ∑ q' ∈ T, ind B q q' else 0 := fun q => by
            by_cases h : q ∈ S
            · simp only [h, true_and, if_true]; rw [sum_ite_mem, univ_inter]
            · simp [h]
          simp only [this]; rw [sum_ite_mem, univ_inter]
        rw [a1, a2, a3, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, bdry]
        refine sum_congr rfl fun q _ => ?_
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun q' _ => ?_
        by_cases h1 : q ∈ S <;> by_cases h2 : q' ∈ T <;> simp [h1, h2] <;> ring
      have r1 : (Δ - Δ / n) * S.card ≤ ∑ q ∈ S, ∑ q', ind B q q' := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun q _ => by rw [ind_row]; linarith [(abs_le.1 (row q)).1]
      have r2 : (Δ - Δ / n) * T.card ≤ ∑ q' ∈ T, ∑ q, ind B q q' := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun q _ => by rw [ind_col]; linarith [(abs_le.1 (col q)).1]
      have hn' : Δ / n ≤ Δ / 10 := div_le_div_of_nonneg_left hΔ.le (by norm_num) N1
      set x : ℝ := (S.card : ℝ)
      set y : ℝ := (T.card : ℝ)
      have x0 : 0 ≤ x := Nat.cast_nonneg _
      have y0 : 0 ≤ y := Nat.cast_nonneg _
      have hxy : x + y ≤ M := le_trans (by have := (Nat.cast_le (α := ℝ)).2 hST; push_cast at this; exact this) hM
      have q1 : x * y / M ≤ (x + y) / 4 := by
        rw [div_le_iff₀ M0]
        nlinarith [sq_nonneg (x - y), mul_le_mul_of_nonneg_left hxy (add_nonneg x0 y0)]
      have q2 : Δ * (x * y / M + (x + y) / 100) ≤ Δ * ((x + y) / 4 + (x + y) / 100) :=
        mul_le_mul_of_nonneg_left (by linarith) hΔ.le
      have q3 : (Δ - Δ / 10) * (x + y) ≤ (Δ - Δ / n) * (x + y) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [e3]
      have : 0 ≤ Δ * (x + y) := by positivity
      linarith)
  let R : Equiv.Perm (Ent F o) → V → V := replyOf hF ho
  refine ⟨fun P => ∑ σ, if R σ = P then μ σ else 0, ⟨fun P => sum_nonneg fun σ _ => ?_, ?_, fun P hP => ?_⟩, fun x y hxy => ?_⟩
  · split_ifs; exacts [m0 σ, le_rfl]
  · rw [sum_comm, ← m1]; exact sum_congr rfl fun σ _ => by simp
  · obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hP
    split_ifs at hσ with h
    swap
    · exact absurd rfl hσ
    subst h
    obtain ⟨c1, c2⟩ := m2 σ hσ
    refine ⟨replyOf_solves hF ho σ c1, fun x hx => ?_⟩
    rcases ent_cases hF ho x with h | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact absurd (replyOf_fix hF ho σ h) hx
    · have := c2 (σ.symm q)
      rw [Equiv.apply_symm_apply] at this
      have := this.symm hF
      simp only [R, replyOf_ent]
      exact ⟨this.2.2.1, this.2.2.2.2, this.2.2.2.1⟩
    · have := c2 q
      simp only [R, replyOf_exit]
      exact ⟨this.2.2.1, this.2.2.2.2, this.2.2.2.1⟩
  · have e : pr (fun P => ∑ σ, if R σ = P then μ σ else 0) x y = ∑ σ, if R σ x = y then μ σ else 0 := by
      simp only [pr, ← sum_filter]
      rw [sum_comm' (t' := univ.filter fun σ => R σ x = y) (s' := fun σ => {R σ})]
      · exact sum_congr rfl fun σ _ => by simp
      · intro P σ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2.symm, by rw [h2]; exact h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; exact h2, h1.symm⟩
    rw [e]
    rcases ent_cases hF ho x with h | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact absurd h hxy.1
    · rcases ent_cases hF ho y with h | ⟨q', rfl⟩ | ⟨q', rfl⟩
      · exact absurd h hxy.2.1
      · refine ⟨fun _ => sum_eq_zero fun σ _ => if_neg fun h => ?_, fun h => absurd (q.2.2.trans q'.2.2.symm) h⟩
        simp only [R, replyOf_ent] at h
        have := oF (σ.symm q); rw [h, q'.2.2] at this; exact absurd this (by simp)
      · refine ⟨fun h => absurd h (by rw [q.2.2, oF]; simp), fun _ => ?_⟩
        have := m3 q' q (hxy.symm hF)
        convert this using 3
        simp only [marg, Realization.prob]
        refine sum_congr rfl fun σ _ => ?_
        have key : R σ q = F q' ↔ σ q' = q := by
          simp only [R, replyOf_ent]
          rw [hF.injective.eq_iff, ← Subtype.ext_iff, Equiv.symm_apply_eq, eq_comm]
        by_cases h : σ q' = q
        · rw [if_pos (key.2 h), if_pos h]
        · rw [if_neg fun h' => h (key.1 h'), if_neg h]
    · rcases ent_cases hF ho y with h | ⟨q', rfl⟩ | ⟨q', rfl⟩
      · exact absurd h hxy.2.1
      · refine ⟨fun h => absurd h (by rw [q'.2.2, oF]; simp), fun _ => ?_⟩
        have := m3 q q' hxy
        convert this using 3
        simp only [marg, Realization.prob]
        refine sum_congr rfl fun σ _ => ?_
        have key : R σ (F q) = q' ↔ σ q = q' := by
          simp only [R, replyOf_exit]
          rw [← Subtype.ext_iff]
        by_cases h : σ q = q'
        · rw [if_pos (key.2 h), if_pos h]
        · rw [if_neg fun h' => h (key.1 h'), if_neg h]
      · refine ⟨fun _ => sum_eq_zero fun σ _ => if_neg fun h => ?_, fun h => absurd ((oF q).trans (oF q').symm) h⟩
        simp only [R, replyOf_exit] at h
        have := oF q'; rw [← h, (σ q).2.2] at this; exact absurd this (by simp)

end Jackson
