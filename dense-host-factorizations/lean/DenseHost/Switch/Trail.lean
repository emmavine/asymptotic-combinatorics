module

public import DenseHost.Switch.Cycle

@[expose] public section

/-!
# Exchanges along alternating closed trails

The closed sequence `c 0, …, c (n+1)` may now visit a vertex several times; only its `n + 2` edges have to be distinct. The
exchange still keeps all degrees (`toggle_mem_trail`): every visit uses one edge inside `A` and one outside. This replaces
the paths of the article (Section 7.2), and removes the terms due to repeated vertices.

`Valid b G A E x y z`: the closed sequence `x, z, y` is a trail of `G` whose steps are inside `A` at the odd places if `b`
(removal of `xy`), at the even places otherwise (addition of `xy`), and no step but the closing one is in `E`. The exchange
is a bijection between the two kinds (`valid_toggle`), whence the identity `switch_identity`.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n : ℕ}

/-- The edges of a cyclic sequence. -/
def es (c : Fin (n + 2) → Fin N) (i : Fin (n + 2)) : Sym2 (Fin N) := s(c i, c (i + 1))

lemma cycG_adj_iff (c : Fin (n + 2) → Fin N) (u v : Fin N) :
    (cycG c).Adj u v ↔ u ≠ v ∧ ∃ i, es c i = s(u, v) := by
  simp only [cycG, SimpleGraph.fromRel_adj, es, Sym2.eq_iff]
  constructor
  · rintro ⟨h, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩⟩
    · exact ⟨h, i, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨h, i, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨h, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨h, Or.inl ⟨i, h1, h2⟩⟩
    · exact ⟨h, Or.inr ⟨i, h1, h2⟩⟩

/-- Neighbours of `v` along the steps with property `p`, counted by the visits. -/
lemma card_step_nbrs {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c)) (hne : ∀ i, c i ≠ c (i + 1))
    (p : Fin (n + 2) → Prop) (v : Fin N) :
    (univ.filter fun w => ∃ i, p i ∧ es c i = s(v, w)).card =
      (univ.filter fun i => p i ∧ c i = v).card + (univ.filter fun i => p i ∧ c (i + 1) = v).card := by
  have e : (univ.filter fun w => ∃ i, p i ∧ es c i = s(v, w)) =
      (univ.filter fun i => p i ∧ c i = v).image (fun i => c (i + 1)) ∪
        (univ.filter fun i => p i ∧ c (i + 1) = v).image c := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, es, Sym2.eq_iff]
    constructor
    · rintro ⟨i, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨i, ⟨hp, h1⟩, h2⟩
      · exact Or.inr ⟨i, ⟨hp, h2⟩, h1⟩
    · rintro (⟨i, ⟨hp, h1⟩, h2⟩ | ⟨i, ⟨hp, h1⟩, h2⟩)
      · exact ⟨i, hp, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨i, hp, Or.inr ⟨h2, h1⟩⟩
  rw [e, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
  · intro i hi j hj h
    have hi' := (mem_filter.1 (mem_coe.1 hi)).2.2
    have hj' := (mem_filter.1 (mem_coe.1 hj)).2.2
    apply hinj; unfold es; rw [hi', hj']; first | rw [h] | (dsimp only at h; rw [h])
  · intro i hi j hj h
    have hi' := (mem_filter.1 (mem_coe.1 hi)).2.2
    have hj' := (mem_filter.1 (mem_coe.1 hj)).2.2
    apply hinj; unfold es; rw [hi', hj']; first | rw [h] | (dsimp only at h; rw [h])
  · rw [disjoint_left]
    intro w h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    obtain ⟨j, hj, h⟩ := mem_image.1 h2
    have hi' := (mem_filter.1 hi).2.2
    have hj' := (mem_filter.1 hj).2.2
    have hij : i = j := by
      apply hinj; unfold es; rw [hi', hj', h, Sym2.eq_swap]
    subst hij
    exact hne i (hi'.trans hj'.symm)

/-- The numbers of steps at `v` at the odd and at the even places are equal. -/
lemma card_odd_even (hn : Even n) {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c))
    (hne : ∀ i, c i ≠ c (i + 1)) (v : Fin N) :
    (univ.filter fun w => ∃ i, Odd i.val ∧ es c i = s(v, w)).card =
      (univ.filter fun w => ∃ i, ¬Odd i.val ∧ es c i = s(v, w)).card := by
  have e1 : (univ.filter fun w => ∃ i : Fin (n + 2), Odd i.val ∧ es c i = s(v, w)).card =
      (univ.filter fun i : Fin (n + 2) => Odd i.val ∧ c i = v).card +
        (univ.filter fun i : Fin (n + 2) => Odd i.val ∧ c (i + 1) = v).card := by
    convert card_step_nbrs hinj hne (fun i => Odd i.val) v
  have e2 : (univ.filter fun w => ∃ i : Fin (n + 2), ¬Odd i.val ∧ es c i = s(v, w)).card =
      (univ.filter fun i : Fin (n + 2) => ¬Odd i.val ∧ c i = v).card +
        (univ.filter fun i : Fin (n + 2) => ¬Odd i.val ∧ c (i + 1) = v).card := by
    convert card_step_nbrs hinj hne (fun i => ¬Odd i.val) v
  have h1 : (univ.filter fun i : Fin (n + 2) => Odd i.val ∧ c (i + 1) = v).card =
      (univ.filter fun i : Fin (n + 2) => ¬Odd i.val ∧ c i = v).card := by
    refine card_bij (fun i _ => i + 1) (fun i hi => ?_) (fun i _ j _ h => add_right_cancel h) (fun i hi => ?_)
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, by rw [odd_add_one hn]; exact not_not.2 h1, h2⟩
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      refine ⟨i - 1, mem_filter.2 ⟨mem_univ _, ?_, by rwa [sub_add_cancel]⟩, sub_add_cancel _ _⟩
      by_contra h
      exact h1 (by rw [← sub_add_cancel i 1, odd_add_one hn]; exact h)
  have h2 : (univ.filter fun i : Fin (n + 2) => ¬Odd i.val ∧ c (i + 1) = v).card =
      (univ.filter fun i : Fin (n + 2) => Odd i.val ∧ c i = v).card := by
    refine card_bij (fun i _ => i + 1) (fun i hi => ?_) (fun i _ j _ h => add_right_cancel h) (fun i hi => ?_)
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, by rw [odd_add_one hn]; exact h1, h2⟩
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      refine ⟨i - 1, mem_filter.2 ⟨mem_univ _, ?_, by rwa [sub_add_cancel]⟩, sub_add_cancel _ _⟩
      rw [← odd_add_one hn, sub_add_cancel]; exact h1
  rw [e1, e2, h1, h2, add_comm]

/-- The steps are inside `A` at the odd places if `b`, at the even places otherwise. -/
def AltB (b : Bool) (A : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) : Prop :=
  ∀ i, A.Adj (c i) (c (i + 1)) ↔ (Odd i.val ↔ b = true)

lemma toggle_step' {A : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N} (hne : ∀ i, c i ≠ c (i + 1))
    (i : Fin (n + 2)) : (toggle A c).Adj (c i) (c (i + 1)) ↔ ¬A.Adj (c i) (c (i + 1)) := by
  have h : (cycG c).Adj (c i) (c (i + 1)) := (cycG_adj_iff c _ _).2 ⟨hne i, i, rfl⟩
  rw [toggle_adj]; tauto

lemma altB_toggle {b : Bool} {A : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N} (hne : ∀ i, c i ≠ c (i + 1))
    (h : AltB b A c) : AltB (!b) (toggle A c) c := by
  intro i
  rw [toggle_step' hne, h i]
  cases b <;> simp

/-- **The exchange along an alternating closed trail keeps the degrees.** -/
theorem toggle_mem_trail (hn : Even n) {b : Bool} {A : SimpleGraph (Fin N)} {k : ℕ} (hA : A ∈ regs N k)
    {c : Fin (n + 2) → Fin N} (hinj : Function.Injective (es c)) (hne : ∀ i, c i ≠ c (i + 1)) (h : AltB b A c) :
    toggle A c ∈ regs N k := by
  simp only [regs, mem_filter, mem_univ, true_and] at hA ⊢
  intro v
  rw [← hA v]
  set In := univ.filter fun w => ∃ i : Fin (n + 2), (Odd i.val ↔ b = true) ∧ es c i = s(v, w) with hIn
  set Out := univ.filter fun w => ∃ i : Fin (n + 2), ¬(Odd i.val ↔ b = true) ∧ es c i = s(v, w) with hOut
  have hcard : In.card = Out.card := by
    have := card_odd_even hn hinj hne v
    cases b
    · simp only [hIn, hOut, Bool.false_eq_true, iff_false, not_not]; exact this.symm
    · simp only [hIn, hOut, iff_true]; exact this
  have hInA : ∀ w ∈ In, A.Adj v w := by
    intro w hw
    obtain ⟨i, hi, he⟩ := (mem_filter.1 hw).2
    have h1 := (h i).2 hi
    rw [← SimpleGraph.mem_edgeSet] at h1
    rw [← SimpleGraph.mem_edgeSet, ← he]; exact h1
  have hOutA : ∀ w ∈ Out, ¬A.Adj v w := by
    intro w hw h1
    obtain ⟨i, hi, he⟩ := (mem_filter.1 hw).2
    apply hi
    rw [← h i, ← SimpleGraph.mem_edgeSet]
    change es c i ∈ A.edgeSet
    rw [he]; exact h1
  have e : univ.filter ((toggle A c).Adj v) = (univ.filter (A.Adj v) \ In) ∪ Out := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, toggle_adj, cycG_adj_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨-, i, hi⟩, h2⟩)
      · refine Or.inl ⟨h1, fun hw => h2 ⟨h1.ne, ?_⟩⟩
        obtain ⟨i, -, he⟩ := (mem_filter.1 hw).2
        exact ⟨i, he⟩
      · refine Or.inr (mem_filter.2 ⟨mem_univ _, i, fun hp => h2 ?_, hi⟩)
        exact hInA w (mem_filter.2 ⟨mem_univ _, i, hp, hi⟩)
    · rintro (⟨h1, h2⟩ | hw)
      · refine Or.inl ⟨h1, ?_⟩
        rintro ⟨-, i, hi⟩
        by_cases hp : Odd i.val ↔ b = true
        · exact h2 (mem_filter.2 ⟨mem_univ _, i, hp, hi⟩)
        · exact hOutA w (mem_filter.2 ⟨mem_univ _, i, hp, hi⟩) h1
      · obtain ⟨i, -, he⟩ := (mem_filter.1 hw).2
        refine Or.inr ⟨⟨?_, i, he⟩, hOutA w hw⟩
        rintro rfl
        have h3 := hne i
        unfold es at he
        rcases Sym2.eq_iff.1 he with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> exact h3 (h4.trans h5.symm)
  have hd : Disjoint (univ.filter (A.Adj v) \ In) Out := by
    rw [disjoint_left]
    intro w h1 h2
    exact hOutA w h2 (mem_filter.1 (mem_sdiff.1 h1).1).2
  have hsub : In ⊆ univ.filter (A.Adj v) := fun w hw => mem_filter.2 ⟨mem_univ _, hInA w hw⟩
  have hle := card_le_card hsub
  calc (univ.filter ((toggle A c).Adj v)).card = ((univ.filter (A.Adj v) \ In) ∪ Out).card := by rw [← e]
    _ = _ := by rw [card_union_of_disjoint hd, card_sdiff_of_subset hsub]; omega

/-! ## Valid sequences -/

/-- `x, z, y` is a closed alternating trail of `G`; no step but the closing one is in `E`. -/
def Valid (b : Bool) (G A : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) (x y : Fin N) (z : Fin n → Fin N) : Prop :=
  (∀ i, G.Adj (cyc x z y i) (cyc x z y (i + 1))) ∧ AltB b A (cyc x z y) ∧ Function.Injective (es (cyc x z y)) ∧
    ∀ r : Fin (n + 1), es (cyc x z y) r.castSucc ∉ E

lemma es_last (hn : Even n) (x y : Fin N) (z : Fin n → Fin N) : es (cyc x z y) (Fin.last (n + 1)) = s(x, y) := by
  unfold es; rw [(closing_step hn x y z).1, cyc_last, Sym2.eq_swap]

/-- The exchange along a valid sequence. -/
theorem valid_toggle (hn : Even n) {b : Bool} {G A : SimpleGraph (Fin N)} {k : ℕ} (hA : A ∈ factors G k)
    {E : Finset (Sym2 (Fin N))} (hE : ∀ e ∈ E, e ∈ A.edgeSet) {x y : Fin N} (hxyE : s(x, y) ∉ E)
    {z : Fin n → Fin N} (hz : Valid b G A E x y z) :
    toggle A (cyc x z y) ∈ factors G k ∧ (∀ e ∈ E, e ∈ (toggle A (cyc x z y)).edgeSet) ∧
      Valid (!b) G (toggle A (cyc x z y)) E x y z := by
  obtain ⟨hG, halt, hinj, hnE⟩ := hz
  have hne : ∀ i, cyc x z y i ≠ cyc x z y (i + 1) := fun i => (hG i).ne
  obtain ⟨hA1, hA2⟩ := mem_factors.1 hA
  refine ⟨mem_factors.2 ⟨toggle_mem_trail hn hA1 hinj hne halt, toggle_le hA2 hG⟩, ?_, hG, altB_toggle hne halt, hinj, hnE⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, toggle_adj]
    refine Or.inl ⟨hE _ he, ?_⟩
    rw [cycG_adj_iff]
    rintro ⟨-, i, hi⟩
    induction i using Fin.lastCases with
    | last => rw [es_last hn] at hi; exact hxyE (hi ▸ he)
    | cast r => exact hnE r (hi ▸ he)

/-- The factors which contain `E`. -/
def fIn (G : SimpleGraph (Fin N)) (k : ℕ) (E : Finset (Sym2 (Fin N))) : Finset (SimpleGraph (Fin N)) :=
  (factors G k).filter fun A => ∀ e ∈ E, e ∈ A.edgeSet

/-- **The switching identity**, in the form of a change of variables: for a weight `ρ` and a function `φ` of the pairs. -/
theorem switch_identity (hn : Even n) (G : SimpleGraph (Fin N)) (k : ℕ) (ρ : SimpleGraph (Fin N) → ℝ)
    (E : Finset (Sym2 (Fin N))) {x y : Fin N} (hxyE : s(x, y) ∉ E) :
    ∑ A ∈ fIn G k E, ρ A * (univ.filter fun z : Fin n → Fin N => Valid false G A E x y z).card =
      ∑ A ∈ fIn G k E, ∑ z ∈ univ.filter (fun z : Fin n → Fin N => Valid true G A E x y z), ρ (toggle A (cyc x z y)) := by
  have e1 : ∀ A, ρ A * ((univ.filter fun z : Fin n → Fin N => Valid false G A E x y z).card : ℝ) =
      ∑ z : Fin n → Fin N, if Valid false G A E x y z then ρ A else 0 := by
    intro A; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [e1, sum_filter]
  rw [sum_comm, sum_comm (s := fIn G k E)]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, ← sum_filter]
  have hmap : ∀ b : Bool, ∀ A ∈ (fIn G k E).filter (fun A => Valid b G A E x y z),
      toggle A (cyc x z y) ∈ (fIn G k E).filter (fun A => Valid (!b) G A E x y z) := by
    intro b A hA
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    obtain ⟨h5, h6, h7⟩ := valid_toggle hn h3 h4 hxyE h2
    exact mem_filter.2 ⟨mem_filter.2 ⟨h5, h6⟩, h7⟩
  refine sum_nbij' (fun A => toggle A (cyc x z y)) (fun A => toggle A (cyc x z y)) (hmap false) (hmap true)
    (fun A _ => toggle_toggle _ _) (fun A _ => toggle_toggle _ _) (fun A _ => by rw [toggle_toggle])

end

end DenseHost.Switch
