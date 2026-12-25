module

public import HyperTours.Prob.Cycles

/-!
# The cycles of the cube as words, and inequality (4.1) of the article
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace HyperTours

namespace Cyc

variable {d : ℕ}

/-! ## Words of walks -/

/-- The directions of a walk of the cube. -/
noncomputable def dirs : {u v : Cube d} → (Q d).Walk u v → List (Fin d)
  | _, _, .nil => []
  | _, _, .cons h p => Classical.choose ((adj_iff_update _ _).1 h) :: dirs p

lemma wEdges_dirs {u v : Cube d} (w : (Q d).Walk u v) : wEdges u (dirs w) = w.edges := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    have hs := Classical.choose_spec ((adj_iff_update _ _).1 h)
    rw [SimpleGraph.Walk.edges_cons, ← ih]
    set c := Classical.choose ((adj_iff_update _ _).1 h) with hc
    have e : flipAt c _ = _ := hs.symm
    change s(_, flipAt c _) :: wEdges (flipAt c _) (dirs p) = _
    rw [e]

lemma length_wEdges (a : Cube d) (l : List (Fin d)) : (wEdges a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [wEdges, ih]

lemma end_dirs {u v : Cube d} (w : (Q d).Walk u v) (j : Fin d) :
    v j = if Even ((dirs w).count j) then u j else !u j := by
  induction w with
  | nil => simp [dirs]
  | @cons u v x h p ih =>
    have hs := Classical.choose_spec ((adj_iff_update _ _).1 h)
    set c := Classical.choose ((adj_iff_update _ _).1 h) with hc
    have e : dirs (.cons h p) = c :: dirs p := rfl
    have hv : v j = if j = c then !u j else u j := by
      rw [hs]; exact flipAt_apply c j u
    rw [e, ih, hv]
    by_cases hj : j = c
    · rw [if_pos hj, hj, List.count_cons_self]
      simp only [Nat.even_add_one]
      split_ifs <;> simp
    · rw [if_neg hj, List.count_cons_of_ne (Ne.symm hj)]

variable (R : Finset (Sym2 (Cube d)))

lemma adm_of_nodup (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1) (l : List (Fin d)) :
    ∀ (a : Cube d) (f : Bool), (wEdges a l).Nodup →
      (f = true → ∃ e ∈ R, a ∈ e ∧ e ∉ wEdges a l) → Adm R f a l := by
  induction l with
  | nil => intro a f _ _; trivial
  | cons c l ih =>
    intro a f hn hf
    rw [wEdges, List.nodup_cons] at hn
    refine ⟨fun hr => ?_, ih _ _ hn.2 fun h => ?_⟩
    · cases f with
      | false => rfl
      | true =>
        obtain ⟨e, he, ha, hnot⟩ := hf rfl
        have := card_le_one.1 (hm a) e (mem_filter.2 ⟨he, ha⟩) s(a, flipAt c a)
          (mem_filter.2 ⟨hr, Sym2.mem_mk_left _ _⟩)
        exact absurd (this ▸ List.mem_cons_self) hnot
    · exact ⟨_, of_decide_eq_true h, Sym2.mem_mk_right _ _, hn.1⟩

/-- The number of reserved steps. -/
def nres (a : Cube d) (l : List (Fin d)) : ℕ := (wEdges a l).countP fun e => decide (e ∈ R)

lemma nres_le (a : Cube d) (l : List (Fin d)) : nres R a l ≤ l.length :=
  (List.countP_le_length).trans_eq (length_wEdges a l)

lemma wWt_eq (p x : ℝ) (a : Cube d) (l : List (Fin d)) :
    wWt R p x a l = x ^ nres R a l * p ^ (l.length - nres R a l) := by
  induction l generalizing a with
  | nil => simp [wWt, nres, wEdges]
  | cons c l ih =>
    have hle := nres_le R (flipAt c a) l
    have h : nres R a (c :: l) = nres R (flipAt c a) l
        + if s(a, flipAt c a) ∈ R then 1 else 0 := by
      unfold nres
      rw [wEdges, List.countP_cons]
      simp
    rw [wWt, ih, h, List.length_cons]
    split_ifs with hr
    · rw [pow_succ, show l.length + 1 - (nres R (flipAt c a) l + 1)
        = l.length - nres R (flipAt c a) l by omega]
      ring
    · rw [add_zero, Nat.succ_sub hle, pow_succ]
      ring

/-! ## The cycles through an edge -/

/-- The edge sets of the cycles of length at most `l`. -/
noncomputable def cycSets (d l : ℕ) : Finset (Finset (Sym2 (Cube d))) := by
  classical
  exact univ.filter fun γ => ∃ (v : Cube d) (w : (Q d).Walk v v),
    w.IsCycle ∧ w.length ≤ l ∧ γ = w.edges.toFinset

/-- A cycle through `s(a, b)` can be read from `a` with first step to `b`. -/
lemma exists_cycle_from {v a b : Cube d} (w : (Q d).Walk v v) (hw : w.IsCycle)
    (he : s(a, b) ∈ w.edges) : ∃ w' : (Q d).Walk a a, w'.IsCycle ∧ w'.length = w.length ∧
      w'.edges.toFinset = w.edges.toFinset ∧ w'.snd = b := by
  have ha : a ∈ w.support := w.fst_mem_support_of_mem_edges he
  set c := w.rotate a ha with hc
  have hcc : c.IsCycle := hw.rotate ha
  have hrot := w.rotate_edges (h := ha)
  have hlen : c.length = w.length := by
    rw [← SimpleGraph.Walk.length_edges, ← SimpleGraph.Walk.length_edges]
    exact hrot.perm.length_eq
  have hfin : c.edges.toFinset = w.edges.toFinset := List.toFinset_eq_of_perm _ _ hrot.perm
  have hec : s(a, b) ∈ c.edges := hrot.perm.mem_iff.2 he
  have h3 := hcc.three_le_length
  have hsnd : b = c.snd ∨ b = c.penultimate := by
    clear hfin hlen hrot
    clear_value c
    cases c with
    | nil => simp at h3
    | @cons _ u _ h q =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hec
      rcases hec with h' | h'
      · left
        rw [SimpleGraph.Walk.snd_cons]
        exact Sym2.congr_right.1 h'
      · right
        have hq : q.IsPath := ((SimpleGraph.Walk.cons_isCycle_iff _ _).1 hcc).1
        have hqn : ¬ q.Nil := by
          intro hn
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.nil_iff_length_eq.1 hn] at h3
          omega
        rw [SimpleGraph.Walk.penultimate_cons_of_not_nil _ _ hqn]
        exact hq.eq_penultimate_of_mem_edges h'
  rcases hsnd with h | h
  · exact ⟨c, hcc, hlen, hfin, h.symm⟩
  · refine ⟨c.reverse, hcc.reverse, by rw [SimpleGraph.Walk.length_reverse, hlen], ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_reverse, List.toFinset_reverse, hfin]
    · rw [SimpleGraph.Walk.snd_reverse, ← h]

/-- What the word of a cycle through `s(a, flipAt c₁ a)` satisfies. -/
structure IsWord (a : Cube d) (c₁ : Fin d) (γ : Finset (Sym2 (Cube d))) (t : List (Fin d)) :
    Prop where
  edges : (wEdges a (c₁ :: t)).toFinset = γ
  nodup : (wEdges a (c₁ :: t)).Nodup
  even : ∀ j, Even ((c₁ :: t).count j)

lemma exists_word {l : ℕ} {γ : Finset (Sym2 (Cube d))} (hγ : γ ∈ cycSets d l) {a : Cube d}
    {c₁ : Fin d} (he : s(a, flipAt c₁ a) ∈ γ) :
    ∃ t : List (Fin d), IsWord a c₁ γ t ∧ t.length + 1 ≤ l ∧ 2 ≤ t.length := by
  classical
  unfold cycSets at hγ
  obtain ⟨v, w, hw, hl, rfl⟩ := (mem_filter.1 hγ).2
  obtain ⟨w', hw', hlen, hfin, hsnd⟩ := exists_cycle_from w hw (List.mem_toFinset.1 he)
  have h3 := hw'.three_le_length
  cases w' with
  | nil => simp at h3
  | @cons _ u _ h q =>
    rw [SimpleGraph.Walk.snd_cons] at hsnd
    have hc : Classical.choose ((adj_iff_update _ _).1 h) = c₁ := by
      have hs := Classical.choose_spec ((adj_iff_update _ _).1 h)
      set c := Classical.choose ((adj_iff_update _ _).1 h)
      have e : flipAt c a = flipAt c₁ a := hs.symm.trans hsnd
      by_contra hne
      have := congrFun e c
      rw [flipAt_apply, flipAt_apply, if_pos rfl, if_neg hne] at this
      revert this; cases a c <;> simp
    have hd : dirs (.cons h q) = c₁ :: dirs q := by rw [← hc]; rfl
    have hE : wEdges a (c₁ :: dirs q) = (SimpleGraph.Walk.cons h q).edges := by
      rw [← hd]; exact wEdges_dirs _
    have hlq : (dirs q).length = q.length := by
      have := congrArg List.length hE
      rw [length_wEdges, SimpleGraph.Walk.length_edges] at this
      simpa using this
    refine ⟨dirs q, ⟨by rw [hE, hfin], by rw [hE]; exact hw'.isTrail.edges_nodup, fun j => ?_⟩,
      ?_, ?_⟩
    · have h1 := end_dirs (.cons h q) j
      rw [hd] at h1
      by_contra hodd
      rw [if_neg hodd] at h1
      revert h1; cases a j <;> simp
    · rw [hlq]
      rw [SimpleGraph.Walk.length_cons] at hlen
      omega
    · rw [hlq]
      rw [SimpleGraph.Walk.length_cons] at h3
      omega

/-! ## The bound for one length -/

variable {R} in
/-- The number of letters of an even word. -/
lemma card_letters_le {l : List (Fin d)} (h : ∀ j, Even (l.count j)) :
    2 * #l.toFinset ≤ l.length := by
  have h1 : ∑ j ∈ l.toFinset, l.count j = l.length := List.sum_toFinset_count_eq_length l
  have h2 : ∀ j ∈ l.toFinset, 2 ≤ l.count j := by
    intro j hj
    have hpos : 0 < l.count j := List.count_pos_iff.2 (List.mem_toFinset.1 hj)
    obtain ⟨k, hk⟩ := h j
    omega
  rw [← h1, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ h2

/-- The two counts of the article, for the words of one length. -/
lemma one_length (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1) {D q p x : ℝ}
    (hD : ∀ a : Cube d, (#{c | flipAt c a ∈ vertsOf R} : ℝ) ≤ D)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : 1 ≤ x) (hq : 1 ≤ q) (h1 : p * d ≤ q) (h2 : p * x * D ≤ q)
    (a : Cube d) (c₁ : Fin d) (hc : s(a, flipAt c₁ a) ∉ R) (m H : ℕ) (hm1 : 1 ≤ m)
    (hmd : m ≤ d) (S : Finset (List (Fin d)))
    (hS : ∀ t ∈ S, t.length + 1 = 2 * m ∧ (wEdges a (c₁ :: t)).Nodup ∧
      ∀ j, Even ((c₁ :: t).count j)) :
    ∑ t ∈ S, p ^ (t.length + 1 - nres R a (c₁ :: t))
      ≤ (2 ^ (2*m-1) * ((d:ℝ) ^ (m-1) * (m:ℝ) ^ m)) * p ^ (2 * m - H)
        + p * (1 + x) * (2 * q) ^ (2*m-1) / x ^ (H+1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hsplit : ∀ t ∈ S, p ^ (t.length + 1 - nres R a (c₁ :: t))
      ≤ p ^ (2 * m - H) + wWt R p x a (c₁ :: t) / x ^ (H+1) := by
    intro t ht
    have hl := (hS t ht).1
    by_cases h : nres R a (c₁ :: t) ≤ H
    · refine le_add_of_le_of_nonneg (pow_le_pow_of_le_one hp hp1 (by omega)) ?_
      exact div_nonneg (wWt_nonneg hp hx0 _ _) (pow_nonneg hx0 _)
    · refine le_add_of_nonneg_of_le (pow_nonneg hp _) ?_
      rw [le_div_iff₀ (pow_pos (one_pos.trans_le hx) _), wWt_eq, List.length_cons, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by omega)) (pow_nonneg hp _)
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _))
    (div_le_div_of_nonneg_right ?_ (pow_nonneg hx0 _))
  · -- the number of words
    set n := 2 * m - 1 with hn
    have hne : ∀ t ∈ S, t.length = n := fun t ht => by have := (hS t ht).1; omega
    set f : List (Fin d) → (Fin n → Fin d) := fun t i => t.getD i c₁ with hf
    have hfl : ∀ t ∈ S, List.ofFn (f t) = t := by
      intro t ht
      refine List.ext_getElem (by rw [List.length_ofFn, hne t ht]) fun i h1 h2 => ?_
      simp [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    have hinj : Set.InjOn f S := fun t ht u hu h => by
      rw [← hfl t ht, ← hfl u hu, h]
    have hcard := card_even_words (n := n) c₁ hm1 hmd (by omega) (S.image f) fun w hw => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      have h1 := card_letters_le (hS t ht).2.2
      have h2 : insert c₁ (univ.image (f t)) ⊆ (c₁ :: t).toFinset := by
        intro c hc
        rcases mem_insert.1 hc with rfl | hc
        · simp
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hc
          rw [List.toFinset_cons]
          refine mem_insert_of_mem (List.mem_toFinset.2 ?_)
          have : f t i ∈ List.ofFn (f t) := List.mem_ofFn.2 ⟨i, rfl⟩
          rwa [hfl t ht] at this
      have h3 := card_le_card h2
      have h4 : c₁ ∈ insert c₁ (univ.image (f t)) := mem_insert_self _ _
      have h5 := (hS t ht).1
      rw [card_erase_of_mem h4]
      rw [List.length_cons] at h1
      omega
    rw [card_image_of_injOn hinj] at hcard
    have e : n - (m - 1) = m := by omega
    rw [e] at hcard
    exact_mod_cast hcard
  · -- the weighted count
    have hrw : ∀ t ∈ S, wWt R p x a (c₁ :: t) = p * wWt R p x (flipAt c₁ a) t := by
      intro t _
      rw [wWt, if_neg hc]
    rw [sum_congr rfl hrw, ← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have hadm : ∀ t ∈ S, t.length = 2*m-1 ∧ Adm R false (flipAt c₁ a) t := by
      intro t ht
      have h := hS t ht
      have ha := adm_of_nodup R hm (c₁ :: t) a false h.2.1 (fun h => Bool.noConfusion h)
      have h2 := ha.2
      rw [decide_eq_false hc] at h2
      exact ⟨by omega, h2⟩
    exact (sum_wWt_le hp hx0 _ _ false S hadm).trans (G_bound' hp hx0 hq hm hD h1 h2 _ _)

end Cyc

end HyperTours
