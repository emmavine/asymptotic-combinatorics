module

public import LatinSeq.Comparison.Colour

@[expose] public section

/-!
# Copies with repeated rows are controlled by the cyclic words

Transposition of `OneFactorizations/Sequential/Cycle.lean`; a cyclic word has the letters `up t` (edge `x_t y_t`) and `down t`
(edge `x_{t+1} y_t`).

Origin. The comparison of `log Z` for some rows of a Latin square and for a random regular graph, through cyclic words
in which every row is repeated, is that of Mira, preprint hexagon:2612.02237v1, Section 2.2 and Lemma 2.1.
-/

namespace LatinSeq.Compare

open Finset Filter Equiv
open OneFactorizations.Sequential (rot_val rot_iter_val)
open scoped Classical

noncomputable section

variable {n v w m ν : ℕ}

lemma Xw_nonneg (T : Fin n → Perm (Fin n)) (W : Word) : 0 ≤ Xw W T := by unfold Xw; positivity

lemma sum_cyc_le (T : Fin n → Perm (Fin n)) (W : Word) :
    ∑ a, (cyc T W a : ℝ) ≤ Xw W T * (n : ℝ) ^ W.letters := by
  have hc : (Fintype.card (Fin W.letters ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ W.letters := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (Xw_nonneg T W))
  unfold Xw
  rcases eq_or_ne (Fintype.card (Fin W.letters ↪ Fin n) : ℝ) 0 with h | h
  · have : IsEmpty (Fin W.letters ↪ Fin n) := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h)
    simp
  · rw [div_mul_cancel₀ _ h]

/-! ## A letter which occurs only once -/

/-- `a` and one vertex determine the cycle, when the letter `c` occurs only once. -/
lemma cyc_determined {T : Fin n → Perm (Fin n)} (hT : IsPartial T) (W : Word) {c : Fin W.letters}
    (hc : (univ.filter fun t => W.up t = c).card + (univ.filter fun t => W.down t = c).card = 1) :
    ∃ g : (Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n) → Fin n,
      ∀ (a a' : Fin W.letters ↪ Fin n) (q q' : (Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n)),
        (∀ c', c' ≠ c → a c' = a' c') → g q = g q' →
        (∀ t, T (a (W.up t)) (q.1 t) = q.2 t ∧ T (a (W.down t)) (q.1 (finRotate W.len t)) = q.2 t) →
        (∀ t, T (a' (W.up t)) (q'.1 t) = q'.2 t ∧ T (a' (W.down t)) (q'.1 (finRotate W.len t)) = q'.2 t) →
        a = a' ∧ q = q' := by
  -- every index is an iterate of the rotation
  have reach : ∀ s t : Fin W.len, ∃ k < W.len, (finRotate W.len)^[k] s = t := by
    intro s t
    have hlen : 0 < W.len := by have := s.isLt; omega
    refine ⟨(t.val + W.len - s.val) % W.len, Nat.mod_lt _ hlen, Fin.ext ?_⟩
    have := s.isLt
    rw [rot_iter_val, Nat.add_mod_mod, show s.val + (t.val + W.len - s.val) = t.val + W.len by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  -- an iterate which comes back
  have back : ∀ (s : Fin W.len) (k : ℕ), 0 < k → k < W.len → (finRotate W.len)^[k] s ≠ s := by
    intro s k h0 hk h
    have h1 := congrArg Fin.val h
    rw [rot_iter_val] at h1
    have h4 : (s.val + k) % W.len = (s.val + 0) % W.len := by
      rw [h1, Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
    have h5 := Nat.ModEq.add_left_cancel' s.val h4
    unfold Nat.ModEq at h5
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hk] at h5
    omega
  -- the row of an edge is determined by its ends
  have row : ∀ {i i' x : Fin n}, T i x = T i' x → i = i' := by
    intro i i' x h
    by_contra hne
    exact hT hne x h
  have fin_a : ∀ (a a' : Fin W.letters ↪ Fin n), (∀ c', c' ≠ c → a c' = a' c') → a c = a' c → a = a' := by
    intro a a' h h'
    ext c'
    by_cases e : c' = c
    · rw [e, h']
    · rw [h c' e]
  rcases (by omega : (univ.filter fun t => W.up t = c).card = 1 ∧ (univ.filter fun t => W.down t = c).card = 0 ∨
    (univ.filter fun t => W.up t = c).card = 0 ∧ (univ.filter fun t => W.down t = c).card = 1) with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · -- the letter is `up t0`
    obtain ⟨t0, ht0⟩ := card_eq_one.1 h1
    have ut : W.up t0 = c := (mem_filter.1 (ht0 ▸ mem_singleton_self t0 : t0 ∈ _)).2
    have uo : ∀ t, t ≠ t0 → W.up t ≠ c := by
      intro t ht h
      have : t ∈ univ.filter fun t => W.up t = c := mem_filter.2 ⟨mem_univ _, h⟩
      rw [ht0] at this
      exact ht (mem_singleton.1 this)
    have dn : ∀ t, W.down t ≠ c := fun t h => by
      have := card_eq_zero.1 h0
      exact absurd (mem_filter.2 ⟨mem_univ t, h⟩ : t ∈ univ.filter fun t => W.down t = c) (by rw [this]; exact notMem_empty _)
    refine ⟨fun q => q.2 t0, fun a a' q q' ha hg h h' => ?_⟩
    have step : ∀ t, q.2 t = q'.2 t → q.1 (finRotate W.len t) = q'.1 (finRotate W.len t) := by
      intro t e
      have e1 := (h t).2
      have e2 := (h' t).2
      rw [← ha _ (dn t), ← e, ← e1] at e2
      exact ((T _).injective e2).symm
    have key : ∀ k < W.len, q.2 ((finRotate W.len)^[k] t0) = q'.2 ((finRotate W.len)^[k] t0) := by
      intro k
      induction k with
      | zero => intro _; exact hg
      | succ k ih =>
        intro hk
        have e := step _ (ih (by omega))
        rw [← Function.iterate_succ_apply' (finRotate W.len) k t0] at e
        rw [← (h _).1, ← (h' _).1, e, ha _ (uo _ (back t0 _ (Nat.succ_pos k) hk))]
    have h2 : q.2 = q'.2 := by
      ext t
      obtain ⟨k, hk, rfl⟩ := reach t0 t
      rw [key k hk]
    have h3 : q.1 = q'.1 := by
      ext t
      obtain ⟨s, rfl⟩ := (finRotate W.len).surjective t
      rw [step s (by rw [h2])]
    refine ⟨fin_a a a' ha (row (x := q.1 t0) ?_), Prod.ext h3 h2⟩
    have e1 := (h t0).1
    have e2 := (h' t0).1
    rw [ut] at e1 e2
    rw [e1, h3, e2, h2]
  · -- the letter is `down t0`
    obtain ⟨t0, ht0⟩ := card_eq_one.1 h1
    have dt : W.down t0 = c := (mem_filter.1 (ht0 ▸ mem_singleton_self t0 : t0 ∈ _)).2
    have don : ∀ t, t ≠ t0 → W.down t ≠ c := by
      intro t ht h
      have : t ∈ univ.filter fun t => W.down t = c := mem_filter.2 ⟨mem_univ _, h⟩
      rw [ht0] at this
      exact ht (mem_singleton.1 this)
    have un : ∀ t, W.up t ≠ c := fun t h => by
      have := card_eq_zero.1 h0
      exact absurd (mem_filter.2 ⟨mem_univ t, h⟩ : t ∈ univ.filter fun t => W.up t = c) (by rw [this]; exact notMem_empty _)
    refine ⟨fun q => q.1 (finRotate W.len t0), fun a a' q q' ha hg h h' => ?_⟩
    have step : ∀ t, q.1 t = q'.1 t → q.2 t = q'.2 t := by
      intro t e
      rw [← (h t).1, ← (h' t).1, e, ha _ (un t)]
    have key : ∀ k < W.len, q.1 ((finRotate W.len)^[k] (finRotate W.len t0)) =
        q'.1 ((finRotate W.len)^[k] (finRotate W.len t0)) := by
      intro k
      induction k with
      | zero => intro _; exact hg
      | succ k ih =>
        intro hk
        have e := step _ (ih (by omega))
        have hne : (finRotate W.len)^[k] (finRotate W.len t0) ≠ t0 := by
          rw [← Function.iterate_succ_apply]
          exact back t0 _ (Nat.succ_pos k) hk
        have e1 := (h ((finRotate W.len)^[k] (finRotate W.len t0))).2
        have e2 := (h' ((finRotate W.len)^[k] (finRotate W.len t0))).2
        rw [← ha _ (don _ hne), ← e, ← e1] at e2
        rw [Function.iterate_succ_apply']
        exact ((T _).injective e2).symm
    have h2 : q.1 = q'.1 := by
      ext t
      obtain ⟨k, hk, rfl⟩ := reach (finRotate W.len t0) t
      rw [key k hk]
    have h3 : q.2 = q'.2 := by
      ext t
      rw [step t (by rw [h2])]
    refine ⟨fin_a a a' ha (row (x := q.1 (finRotate W.len t0)) ?_), Prod.ext h2 h3⟩
    have e1 := (h t0).2
    have e2 := (h' t0).2
    rw [dt] at e1 e2
    rw [e1, h2, e2, h3]

/-- If a letter occurs only once, `X_w` is bounded. -/
lemma Xw_le_two {T : Fin n → Perm (Fin n)} (hT : IsPartial T) (W : Word) (h2 : 2 ≤ W.len)
    (hud : ∀ t, W.up t ≠ W.down t) (hdu : ∀ t, W.down t ≠ W.up (finRotate W.len t))
    (hsurj : ∀ c, (∃ t, W.up t = c) ∨ ∃ t, W.down t = c) (hna : ¬ W.Admissible) (hn : 2 * W.letters ≤ n) :
    Xw W T ≤ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, (univ.filter fun t => W.up t = c).card + (univ.filter fun t => W.down t = c).card < 2 := by
    by_contra h
    push Not at h
    exact hna ⟨h2, hud, hdu, h⟩
  have hc1 : (univ.filter fun t => W.up t = c).card + (univ.filter fun t => W.down t = c).card = 1 := by
    have : 0 < (univ.filter fun t => W.up t = c).card + (univ.filter fun t => W.down t = c).card := by
      rcases hsurj c with ⟨t, ht⟩ | ⟨t, ht⟩
      · have : 0 < (univ.filter fun t => W.up t = c).card := card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
        omega
      · have : 0 < (univ.filter fun t => W.down t = c).card := card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
        omega
    omega
  obtain ⟨g, hg⟩ := cyc_determined hT W hc1
  set A := univ.filter fun q : (Fin W.letters ↪ Fin n) × ((Fin W.len ↪ Fin n) × (Fin W.len ↪ Fin n)) =>
    ∀ t, T (q.1 (W.up t)) (q.2.1 t) = q.2.2 t ∧ T (q.1 (W.down t)) (q.2.1 (finRotate W.len t)) = q.2.2 t with hA
  have hsum : ∑ a, cyc T W a = A.card := by
    rw [hA, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    unfold cyc
    rw [card_filter]
  set ρ : (Fin W.letters ↪ Fin n) → ({c' : Fin W.letters // c' ≠ c} ↪ Fin n) :=
    fun a => (Function.Embedding.subtype _).trans a with hρ
  have hinj : A.card ≤ Fintype.card (({c' : Fin W.letters // c' ≠ c} ↪ Fin n) × Fin n) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun q => (ρ q.1, g q.2)) (fun _ _ => mem_univ _) ?_
    rintro ⟨a, q⟩ h1 ⟨a', q'⟩ h2 h
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    obtain ⟨hr, hxs⟩ := Prod.mk.inj h
    obtain ⟨e1, e2⟩ := hg a a' q q' (fun c' h' => DFunLike.congr_fun hr ⟨c', h'⟩) hxs h1 h2
    rw [e1, e2]
  have hL : 0 < W.letters := Fin.pos c
  have hcard1 : Fintype.card ({c' : Fin W.letters // c' ≠ c} ↪ Fin n) = n.descFactorial (W.letters - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]
  have hcard2 : Fintype.card (Fin W.letters ↪ Fin n) =
      (n - (W.letters - 1)) * n.descFactorial (W.letters - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, ← Nat.descFactorial_succ,
      Nat.sub_add_cancel hL]
  have hpos : (0 : ℝ) < Fintype.card (Fin W.letters ↪ Fin n) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  unfold Xw
  rw [div_le_iff₀ hpos, ← Nat.cast_sum, hsum]
  have h6 : n ≤ 2 * (n - (W.letters - 1)) := by omega
  have h7 : A.card ≤ 2 * Fintype.card (Fin W.letters ↪ Fin n) := by
    refine hinj.trans ?_
    rw [Fintype.card_prod, hcard1, hcard2, Fintype.card_fin]
    calc n.descFactorial (W.letters - 1) * n
        ≤ n.descFactorial (W.letters - 1) * (2 * (n - (W.letters - 1))) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  exact_mod_cast h7

/-! ## The word of a cycle of `H` under a pattern of rows -/

variable (H : Pat v w)

/-- A cycle of length at least four in `H`. -/
structure Cyc where
  m : ℕ
  hm : 2 ≤ m
  x : Fin m ↪ Fin v
  y : Fin m ↪ Fin w
  up : ∀ t, (x t, y t) ∈ H
  dn : ∀ t, (x (finRotate m t), y t) ∈ H

variable {H} (γ : Cyc H) (π : H → Fin ν)

def upe (t : Fin γ.m) : H := ⟨_, γ.up t⟩
def dne (t : Fin γ.m) : H := ⟨_, γ.dn t⟩

def letters : Finset (Fin ν) := (univ.image fun t => π (upe γ t)) ∪ univ.image fun t => π (dne γ t)

lemma up_mem (t : Fin γ.m) : π (upe γ t) ∈ letters γ π := mem_union_left _ (mem_image_of_mem _ (mem_univ t))
lemma dn_mem (t : Fin γ.m) : π (dne γ t) ∈ letters γ π :=
  mem_union_right _ (mem_image_of_mem (fun t => π (dne γ t)) (mem_univ t))

def word : Word where
  len := γ.m
  letters := (letters γ π).card
  up t := (letters γ π).equivFin ⟨π (upe γ t), up_mem γ π t⟩
  down t := (letters γ π).equivFin ⟨π (dne γ t), dn_mem γ π t⟩

/-- Consecutive edges of the cycle are in different classes. -/
def Proper : Prop := (∀ t, π (upe γ t) ≠ π (dne γ t)) ∧ ∀ t, π (dne γ t) ≠ π (upe γ (finRotate γ.m t))

def incl : Fin (word γ π).letters ↪ Fin ν :=
  (letters γ π).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma incl_up (t : Fin γ.m) : incl γ π ((word γ π).up t) = π (upe γ t) := by
  change (((letters γ π).equivFin.symm ((letters γ π).equivFin ⟨π (upe γ t), up_mem γ π t⟩)) : Fin ν) = _
  rw [Equiv.symm_apply_apply]

lemma incl_dn (t : Fin γ.m) : incl γ π ((word γ π).down t) = π (dne γ t) := by
  change (((letters γ π).equivFin.symm ((letters γ π).equivFin ⟨π (dne γ t), dn_mem γ π t⟩)) : Fin ν) = _
  rw [Equiv.symm_apply_apply]

lemma word_surj (c : Fin (word γ π).letters) : (∃ t, (word γ π).up t = c) ∨ ∃ t, (word γ π).down t = c := by
  have h := ((letters γ π).equivFin.symm c).2
  rcases mem_union.1 h with h | h
  · obtain ⟨t, -, ht⟩ := mem_image.1 h
    exact Or.inl ⟨t, (incl γ π).injective ((incl_up γ π t).trans ht)⟩
  · obtain ⟨t, -, ht⟩ := mem_image.1 h
    exact Or.inr ⟨t, (incl γ π).injective ((incl_dn γ π t).trans ht)⟩

lemma word_ud (hp : Proper γ π) (t : Fin γ.m) : (word γ π).up t ≠ (word γ π).down t := by
  intro h
  have h' := congrArg (incl γ π) h
  exact hp.1 t ((incl_up γ π t).symm.trans (h'.trans (incl_dn γ π t)))

lemma word_du (hp : Proper γ π) (t : Fin γ.m) : (word γ π).down t ≠ (word γ π).up (finRotate γ.m t) := by
  intro h
  have h' := congrArg (incl γ π) h
  exact hp.2 t ((incl_dn γ π t).symm.trans (h'.trans (incl_up γ π _)))

lemma word_letters_le : (word γ π).letters ≤ ν := by
  simpa using Fintype.card_le_of_embedding (incl γ π)

/-! ## Counting the copies with a given pattern -/

variable (Φ : Fac n)

/-- Copies whose edge `e` is in the row `a (π e)`. -/
def copies (a : Fin ν ↪ Fin n) : Finset (Em v w n) := univ.filter fun f => ∀ e : H, ecol Φ f e = a (π e)

lemma card_copies_le (a : Fin ν ↪ Fin n) :
    (copies π Φ a).card ≤ cyc Φ.T (word γ π) ((incl γ π).trans a) * n ^ (comps H - 1) := by
  have hm0 : 0 < γ.m := by have := γ.hm; omega
  set c0 := H.graph.connectedComponentMk (Sum.inl (γ.x ⟨0, hm0⟩)) with hc0
  set X := univ.filter fun q : (Fin (word γ π).len ↪ Fin n) × (Fin (word γ π).len ↪ Fin n) =>
    ∀ t, Φ.T (((incl γ π).trans a) ((word γ π).up t)) (q.1 t) = q.2 t ∧
      Φ.T (((incl γ π).trans a) ((word γ π).down t)) (q.1 (finRotate (word γ π).len t)) = q.2 t with hX
  have hcard : (X ×ˢ (univ : Finset ({c : H.graph.ConnectedComponent // c ≠ c0} → Fin n))).card =
      cyc Φ.T (word γ π) ((incl γ π).trans a) * n ^ (comps H - 1) := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, comps, Nat.card_eq_fintype_card]
    rfl
  let ex : Em v w n → Fin v ⊕ Fin w → Fin n := fun f => Sum.elim f.1 f.2
  rw [← hcard]
  refine card_le_card_of_injOn (fun f => (((γ.x.trans f.1, γ.y.trans f.2) :
    (Fin (word γ π).len ↪ Fin n) × (Fin (word γ π).len ↪ Fin n)), fun c => ex f c.1.out)) (fun f hf => ?_) ?_
  · have hf := (mem_filter.1 hf).2
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun t => ⟨?_, ?_⟩⟩, mem_univ _⟩
    · exact (congrArg (fun i => Φ.T (a i) (f.1 (γ.x t))) (incl_up γ π t)).trans (Φ.col_iff.1 (hf (upe γ t)))
    · exact (congrArg (fun i => Φ.T (a i) (f.1 (γ.x (finRotate γ.m t)))) (incl_dn γ π t)).trans
        (Φ.col_iff.1 (hf (dne γ t)))
  · intro f hf f' hf' h
    have hf := (mem_filter.1 hf).2
    have hf' := (mem_filter.1 hf').2
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have edge : ∀ e ∈ H, (ex f (Sum.inl e.1) = ex f' (Sum.inl e.1) ↔ ex f (Sum.inr e.2) = ex f' (Sum.inr e.2)) := by
      intro e he
      have f1 := Φ.col_iff.1 (hf ⟨e, he⟩)
      have f2 := Φ.col_iff.1 (hf' ⟨e, he⟩)
      change f.1 e.1 = f'.1 e.1 ↔ f.2 e.2 = f'.2 e.2
      constructor
      · intro hx
        rw [← f1, ← f2]
        exact congrArg _ hx
      · intro hy
        have : Φ.T (a (π ⟨e, he⟩)) (f.1 e.1) = Φ.T (a (π ⟨e, he⟩)) (f'.1 e.1) := f1.trans (hy.trans f2.symm)
        exact (Φ.T _).injective this
    have step : ∀ x y, H.graph.Adj x y → ex f x = ex f' x → ex f y = ex f' y := by
      intro x y hxy hx
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
      · obtain ⟨e, he, rfl, rfl⟩ := h
        exact (edge e he).1 hx
      · obtain ⟨e, he, rfl, rfl⟩ := h
        exact (edge e he).2 hx
    have closed : ∀ x y, H.graph.Reachable x y → ex f x = ex f' x → ex f y = ex f' y := by
      intro x y hr hx
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact hx
      | tail _ hadj ih => exact step _ _ hadj ih
    have all : ∀ u, ex f u = ex f' u := by
      intro u
      by_cases hu : H.graph.connectedComponentMk u = c0
      · refine closed _ u (SimpleGraph.ConnectedComponent.exact (hu.trans hc0).symm) ?_
        exact DFunLike.congr_fun (congrArg Prod.fst h1) ⟨0, hm0⟩
      · have hr : H.graph.Reachable (H.graph.connectedComponentMk u).out u :=
          SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
        exact closed _ u hr (congrFun h2 ⟨_, hu⟩)
    refine Prod.ext ?_ ?_
    · ext u; exact congrArg Fin.val (all (Sum.inl u))
    · ext u; exact congrArg Fin.val (all (Sum.inr u))

lemma card_fiber_le {σ : ℕ} (ι : Fin σ ↪ Fin ν) (a' : Fin σ ↪ Fin n) :
    (univ.filter fun a : Fin ν ↪ Fin n => ι.trans a = a').card ≤ n ^ (ν - σ) := by
  set R : Finset (Fin ν) := (univ.map ι)ᶜ with hR
  have hRc : R.card = ν - σ := by
    rw [hR, card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
  have h : (univ.filter fun a : Fin ν ↪ Fin n => ι.trans a = a').card ≤ (univ : Finset (R → Fin n)).card := by
    refine card_le_card_of_injOn (fun a r => a r.1) (fun _ _ => mem_univ _) ?_
    intro a ha b hb h
    rw [mem_coe, mem_filter] at ha hb
    refine DFunLike.ext _ _ fun x => ?_
    by_cases hx : x ∈ R
    · exact congrFun h ⟨x, hx⟩
    · rw [hR, mem_compl, not_not, Finset.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact DFunLike.congr_fun (ha.2.trans hb.2.symm) y
  refine h.trans_eq ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hRc]

lemma sum_copies_le : ∑ a : Fin ν ↪ Fin n, ((copies π Φ a).card : ℝ) ≤
    (n : ℝ) ^ ν * (n : ℝ) ^ (comps H - 1) * Xw (word γ π) Φ.T := by
  set W := word γ π with hW
  have hσ : W.letters ≤ ν := word_letters_le γ π
  have h1 : ∑ a : Fin ν ↪ Fin n, (cyc Φ.T W ((incl γ π).trans a) : ℝ) ≤
      (n : ℝ) ^ (ν - W.letters) * ∑ a', (cyc Φ.T W a' : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := fun a : Fin ν ↪ Fin n => (incl γ π).trans a) (fun _ _ => mem_univ _), mul_sum]
    refine sum_le_sum fun a' _ => ?_
    have : ∀ a ∈ univ.filter (fun a : Fin ν ↪ Fin n => (incl γ π).trans a = a'),
        (cyc Φ.T W ((incl γ π).trans a) : ℝ) = cyc Φ.T W a' := by
      intro a ha
      rw [(mem_filter.1 ha).2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_fiber_le (incl γ π) a'
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_cyc_le Φ.T W) (by positivity))
  have h3 : (n : ℝ) ^ (ν - W.letters) * (Xw W Φ.T * (n : ℝ) ^ W.letters) = (n : ℝ) ^ ν * Xw W Φ.T := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hσ, mul_comm]
  rw [h3] at h2
  refine le_trans (sum_le_sum fun a _ => (?_ : ((copies π Φ a).card : ℝ) ≤
    (cyc Φ.T W ((incl γ π).trans a) : ℝ) * (n : ℝ) ^ (comps H - 1))) ?_
  · exact_mod_cast card_copies_le γ π Φ a
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  ring

lemma rot_ne (t : Fin γ.m) : finRotate γ.m t ≠ t := by
  intro h
  have h1 := congrArg Fin.val h
  rw [rot_val] at h1
  have := γ.hm
  have := t.isLt
  rcases Nat.lt_or_ge (t.val + 1) γ.m with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · have e : t.val + 1 = γ.m := by omega
    rw [e, Nat.mod_self] at h1; omega

lemma copies_empty (hp : ¬ Proper γ π) (a : Fin ν ↪ Fin n) : copies π Φ a = ∅ := by
  refine filter_eq_empty_iff.2 fun f _ h => hp ⟨fun t e => ?_, fun t e => ?_⟩
  · have h1 := h (upe γ t)
    have h2 := h (dne γ t)
    rw [← e, ← h1] at h2
    refine (ecol_ne Φ f (fun e' => rot_ne γ t ?_) h2).2 rfl
    exact γ.x.injective (congrArg Prod.fst e')
  · have h1 := h (dne γ t)
    have h2 := h (upe γ (finRotate γ.m t))
    rw [← e, ← h1] at h2
    refine (ecol_ne Φ f (fun e' => rot_ne γ t ?_) h2).1 rfl
    exact γ.y.injective (congrArg Prod.snd e')

/-- Copies with exactly `ν` rows. -/
lemma card_used_le : ((univ.filter fun f : Em v w n => (used Φ H f).card = ν).card : ℝ) ≤
      (n : ℝ) ^ ν * (n : ℝ) ^ (comps H - 1) *
        ∑ π ∈ univ.filter (fun π : H → Fin ν => Proper γ π), Xw (word γ π) Φ.T := by
  have h1 : (univ.filter fun f : Em v w n => (used Φ H f).card = ν) ⊆
      (univ.filter fun π : H → Fin ν => Proper γ π).biUnion fun π => univ.biUnion fun a => copies π Φ a := by
    intro f hf
    have hν := (mem_filter.1 hf).2
    set q := (used Φ H f).equivFin.trans (finCongr hν) with hq
    set π : H → Fin ν := fun e => q ⟨ecol Φ f e.1, mem_image_of_mem _ e.2⟩ with hπ
    set a : Fin ν ↪ Fin n := q.symm.toEmbedding.trans (Function.Embedding.subtype _) with ha
    have hcop : f ∈ copies π Φ a := by
      refine mem_filter.2 ⟨mem_univ _, fun e => ?_⟩
      change _ = ((q.symm (q ⟨ecol Φ f e.1, mem_image_of_mem _ e.2⟩)) : Fin n)
      rw [Equiv.symm_apply_apply]
    refine mem_biUnion.2 ⟨π, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_biUnion.2 ⟨a, mem_univ _, hcop⟩⟩
    by_contra h
    rw [copies_empty γ π Φ h] at hcop
    exact absurd hcop (notMem_empty _)
  rw [mul_sum]
  refine (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun π _ => ?_
  refine le_trans ?_ (sum_copies_le γ π Φ)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.2 card_biUnion_le

end

end LatinSeq.Compare
