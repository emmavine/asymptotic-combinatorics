module

public import RibbonTilings.Histories

/-!
# Legal steps on lists of colours

The same rule as `LegalStep`, written on lists so that words can be concatenated and reversed.
-/

@[expose] public section

open List

namespace RibbonTilings

variable {n : ℕ}

/-- The surviving letters of a word, with their positions. -/
def survL (a : ℕ) (w : List (Fin n)) : List (Fin n × ℕ) :=
  w.zipIdx.filter fun p => decide (p.1.val ≠ a)

/-- A surviving letter keeps its colour and moves by `0` or `+1` (`-1` if `d`). -/
def Moves (d : Bool) (p q : Fin n × ℕ) : Prop :=
  p.1 = q.1 ∧ if d then q.2 = p.2 ∨ q.2 + 1 = p.2 else q.2 = p.2 ∨ q.2 = p.2 + 1

def LS (d : Bool) (a : ℕ) (w w' : List (Fin n)) : Prop :=
  w'.length = w.length ∧ Forall₂ (Moves d) (survL a w) (survL a w')

lemma survL_nil (a : ℕ) : survL (n := n) a [] = [] := rfl

lemma survL_append (a : ℕ) (u v : List (Fin n)) :
    survL a (u ++ v) = survL a u ++ (survL a v).map (fun p => (p.1, p.2 + u.length)) := by
  unfold survL
  rw [zipIdx_append, filter_append, Nat.zero_add]
  congr 1
  rw [zipIdx_eq_map_add, filter_map]
  congr 1
  funext p
  simp [Nat.add_comm]

lemma LS.refl (d : Bool) (a : ℕ) (w : List (Fin n)) : LS d a w w := by
  refine ⟨rfl, forall₂_same.2 fun p _ => ⟨rfl, ?_⟩⟩
  cases d <;> simp

lemma LS.append {d : Bool} {a : ℕ} {u u' v v' : List (Fin n)} (h1 : LS d a u u')
    (h2 : LS d a v v') : LS d a (u ++ v) (u' ++ v') := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [survL_append, survL_append, h1.1]
  refine rel_append h1.2 (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (h2.2.imp ?_)))
  rintro p q ⟨hc, hm⟩
  refine ⟨hc, ?_⟩
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢ <;> omega

lemma LS.cons {d : Bool} {a : ℕ} {u u' : List (Fin n)} (c : Fin n) (h : LS d a u u') :
    LS d a (c :: u) (c :: u') := (LS.refl d a [c]).append h

/-- With `d = false`, a letter of the active colour can jump over its left neighbour. -/
lemma LS.swap {a : ℕ} (b c : Fin n) (hc : c.val = a) (hb : b.val ≠ a) (v : List (Fin n)) :
    LS false a (b :: c :: v) (c :: b :: v) := by
  have : LS false a [b, c] [c, b] := by
    refine ⟨rfl, ?_⟩
    have e1 : survL a [b, c] = [(b, 0)] := by
      simp [survL, zipIdx_cons, hb, hc]
    have e2 : survL a [c, b] = [(b, 1)] := by
      simp [survL, zipIdx_cons, hb, hc]
    rw [e1, e2]
    exact Forall₂.cons ⟨rfl, by simp⟩ Forall₂.nil
  exact this.append (LS.refl false a v)

lemma survL_reverse (a : ℕ) (w : List (Fin n)) :
    survL a w.reverse = ((survL a w).map fun p => (p.1, w.length - 1 - p.2)).reverse := by
  have h : w.reverse.zipIdx = (w.zipIdx.map fun p => (p.1, w.length - 1 - p.2)).reverse := by
    refine ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < w.length := by simpa using h1
    simp only [getElem_zipIdx, getElem_reverse, getElem_map, length_map, length_zipIdx,
      Nat.zero_add]
    refine Prod.ext rfl ?_
    simp only
    omega
  unfold survL
  rw [h, filter_reverse, filter_map]
  rfl

lemma forall₂_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : Forall₂ R l₁ l₂) : Forall₂ (fun a b => a ∈ l₁ ∧ b ∈ l₂ ∧ R a b) l₁ l₂ := by
  rw [forall₂_iff_get] at h ⊢
  exact ⟨h.1, fun i h1 h2 => ⟨get_mem _ _, get_mem _ _, h.2 i h1 h2⟩⟩

/-- Reversing the words exchanges the two directions. -/
lemma LS.reverse {a : ℕ} {w w' : List (Fin n)} (h : LS false a w w') :
    LS true a w.reverse w'.reverse := by
  refine ⟨by simp [h.1], ?_⟩
  rw [survL_reverse, survL_reverse, h.1]
  refine rel_reverse (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 ?_))
  have mem : ∀ (u : List (Fin n)), ∀ p ∈ survL a u, p.2 < u.length := by
    intro u p hp
    have := (mem_filter.1 hp).1
    exact (mem_zipIdx' this).1
  refine (forall₂_mem h.2).imp ?_
  rintro p q ⟨hp, hq, hc, hm⟩
  refine ⟨hc, ?_⟩
  replace hp := mem w p hp
  replace hq := mem w' q hq
  rw [h.1] at hq
  simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢
  omega

lemma LS.reverse' {a : ℕ} {w w' : List (Fin n)} (h : LS true a w w') :
    LS false a w.reverse w'.reverse := by
  refine ⟨by simp [h.1], ?_⟩
  rw [survL_reverse, survL_reverse, h.1]
  refine rel_reverse (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 ?_))
  have mem : ∀ (u : List (Fin n)), ∀ p ∈ survL a u, p.2 < u.length := by
    intro u p hp
    have := (mem_filter.1 hp).1
    exact (mem_zipIdx' this).1
  refine (forall₂_mem h.2).imp ?_
  rintro p q ⟨hp, hq, hc, hm⟩
  refine ⟨hc, ?_⟩
  replace hp := mem w p hp
  replace hq := mem w' q hq
  rw [h.1] at hq
  simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢
  omega

/-! ## Conversion to `LegalStep` -/

lemma pairwise_survL (a : ℕ) (w : List (Fin n)) : ((survL a w).map Prod.snd).Pairwise (· < ·) := by
  have h : (w.zipIdx.map Prod.snd).Pairwise (· < ·) := by
    rw [zipIdx_map_snd]; exact pairwise_lt_range' 1
  exact h.sublist (filter_sublist.map _)

lemma mem_survL {a : ℕ} {w : List (Fin n)} {c : Fin n} {i : ℕ} :
    (c, i) ∈ survL a w ↔ c.val ≠ a ∧ ∃ h : i < w.length, w[i] = c := by
  unfold survL
  rw [mem_filter, mk_mem_zipIdx_iff_getElem?, decide_eq_true_eq, and_comm, getElem?_eq_some_iff]

lemma legalStep_of_LS {m : ℕ} {d : Bool} {a : ℕ} {w w' : BWord n m}
    (h : LS d a (ofFn w) (ofFn w')) : LegalStep d a w w' := by
  obtain ⟨-, h⟩ := h
  have hlen := h.length_eq
  have hget := forall₂_iff_get.1 h
  -- the index of a surviving position among the survivors
  have idx : ∀ j : Fin (n * m), (w j).val ≠ a →
      ∃ k, ∃ hk : k < (survL a (ofFn w)).length, (survL a (ofFn w))[k] = (w j, j.val) := by
    intro j hj
    exact getElem_of_mem (mem_survL.2 ⟨hj, by simp⟩)
  choose k hk hkj using idx
  have image : ∀ j (hj : (w j).val ≠ a), ∃ j' : Fin (n * m), w' j' = w j ∧
      (survL a (ofFn w'))[k j hj]'(hlen ▸ hk j hj) = (w j, j'.val) ∧
      (if d then j'.val = j.val ∨ j'.val + 1 = j.val else j'.val = j.val ∨ j'.val = j.val + 1) := by
    intro j hj
    have hr := hget.2 (k j hj) (hk j hj) (hlen ▸ hk j hj)
    simp only [get_eq_getElem] at hr
    rw [hkj j hj] at hr
    set q := (survL a (ofFn w'))[k j hj]'(hlen ▸ hk j hj) with hq
    have hqm : (q.1, q.2) ∈ survL a (ofFn w') := getElem_mem _
    obtain ⟨-, hlt, hc⟩ := mem_survL.1 hqm
    have hlt' : q.2 < n * m := by simpa using hlt
    obtain ⟨h1, h2⟩ := hr
    simp only at h1 h2
    refine ⟨⟨q.2, hlt'⟩, ?_, Prod.ext h1.symm rfl, h2⟩
    rw [List.getElem_ofFn] at hc
    exact hc.trans h1.symm
  choose f hfc hfq hfm using image
  refine ⟨fun j => if hj : (w j).val ≠ a then f j hj else j, fun j hj => ?_, fun j hj => ?_,
    fun i hi j hj hij => ?_⟩
  · simp only [dif_pos hj]; rw [hfc]
  · simp only [dif_pos hj]; exact hfm j hj
  · have hi' : (w i).val ≠ a := hi
    have hj' : (w j).val ≠ a := hj
    simp only [dif_pos hi', dif_pos hj']
    have p1 := pairwise_iff_getElem.1 (pairwise_survL a (ofFn w))
    have p2 := pairwise_iff_getElem.1 (pairwise_survL a (ofFn w'))
    have hkk : k i hi' < k j hj' := by
      rcases lt_trichotomy (k i hi') (k j hj') with h1 | h1 | h1
      · exact h1
      · exfalso
        have e := (hkj i hi').symm.trans ((getElem_of_eq rfl _).trans
          (show (survL a (ofFn w))[k i hi']'(hk i hi') = (w j, j.val) by
            simp only [h1]; exact hkj j hj'))
        exact absurd (Fin.ext (congrArg Prod.snd e) : i = j) hij.ne
      · have := p1 (k j hj') (k i hi') (by simpa using hk j hj') (by simpa using hk i hi') h1
        rw [getElem_map, getElem_map, hkj, hkj] at this
        exact absurd this (not_lt.2 (le_of_lt hij))
    have := p2 (k i hi') (k j hj') (by simpa [← hlen] using hk i hi')
      (by simpa [← hlen] using hk j hj') hkk
    rw [getElem_map, getElem_map, hfq i hi', hfq j hj'] at this
    exact this

end RibbonTilings
