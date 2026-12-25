module

public import IndepPos.Basic

/-!
# Hamiltonian paths in cubes, and coverings of the omitted copies

Lists of finite sets in which two consecutive terms differ by one element (`Step`).
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [DecidableEq V]

/-- The two sets differ by one element. -/
def Step (S T : Finset V) : Prop := ∃ x, T = tog x S

lemma Step.symm {S T : Finset V} (h : Step S T) : Step T S := by
  obtain ⟨x, rfl⟩ := h; exact ⟨x, (tog_tog x S).symm⟩

lemma tog_symmDiff (x : V) (Y C : Finset V) : tog x (symmDiff Y C) = symmDiff (tog x Y) C := by
  unfold tog; exact symmDiff_right_comm _ _ _

lemma Step.shift {S T : Finset V} (h : Step S T) (C : Finset V) : Step (symmDiff S C) (symmDiff T C) := by
  obtain ⟨x, rfl⟩ := h; exact ⟨x, (tog_symmDiff x S C).symm⟩

lemma step_symmDiff_singleton (S : Finset V) (o : V) : Step S (symmDiff S {o}) := ⟨o, rfl⟩

lemma shift_injective (C : Finset V) : Function.Injective fun Y : Finset V => symmDiff Y C :=
  symmDiff_left_injective C

lemma chain_shift {l : List (Finset V)} (h : l.IsChain Step) (C : Finset V) :
    (l.map fun Y => symmDiff Y C).IsChain Step :=
  List.isChain_map_of_isChain _ (fun _ _ h => h.shift C) h

lemma symmDiff_subset_iff {Y z U : Finset V} (hz : z ⊆ U) : symmDiff Y z ⊆ U ↔ Y ⊆ U := by
  constructor
  · intro h a ha
    by_cases haz : a ∈ z
    · exact hz haz
    · exact h (mem_symmDiff.2 (Or.inl ⟨ha, haz⟩))
  · intro h a ha
    rcases mem_symmDiff.1 ha with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h h1
    · exact hz h1

lemma mem_symmDiff_singleton {Y : Finset V} {o : V} (h : o ∉ Y) : symmDiff Y {o} = insert o Y := tog_of_notMem h

/-- Hamiltonian path of the cube of the subsets of `U`, from `∅` to `{r}`. -/
lemma cube_path_empty (k : ℕ) : ∀ U : Finset V, U.card = k → ∀ r ∈ U, ∃ t : List (Finset V),
    ((∅ : Finset V) :: t).Nodup ∧ (∀ Y, Y ∈ (∅ : Finset V) :: t ↔ Y ⊆ U) ∧ ((∅ : Finset V) :: t).IsChain Step ∧
      ((∅ : Finset V) :: t).getLast? = some {r} := by
  induction k with
  | zero =>
    intro U hU r hr
    rw [card_eq_zero.1 hU] at hr; simp at hr
  | succ k ih =>
    intro U hU r hr
    by_cases h1 : U = {r}
    · subst h1
      refine ⟨[{r}], by simp, fun Y => ?_, ?_, by simp⟩
      · rw [List.mem_cons, List.mem_singleton, subset_singleton_iff]
      · refine List.isChain_cons_cons.2 ⟨⟨r, ?_⟩, List.isChain_singleton _⟩
        rw [tog_of_notMem (notMem_empty r)]
        simp
    obtain ⟨o, ho, hor⟩ : ∃ o ∈ U, o ≠ r := by
      by_contra hc
      push Not at hc
      exact h1 (eq_singleton_iff_unique_mem.2 ⟨hr, hc⟩)
    set U₀ := U.erase o with hU₀
    have hc₀ : U₀.card = k := by rw [hU₀, card_erase_of_mem ho, hU]; rfl
    have ho₀ : o ∉ U₀ := notMem_erase o U
    have hins : insert o U₀ = U := insert_erase ho
    obtain ⟨t₀, hn₀, hm₀, hch₀, hl₀⟩ := ih U₀ hc₀ r (mem_erase.2 ⟨hor.symm, hr⟩)
    obtain ⟨z₁, t₁, rfl⟩ : ∃ z₁ t₁, t₀ = z₁ :: t₁ := by
      cases t₀ with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl₀
        exact absurd hl₀ (singleton_ne_empty r).symm
      | cons a b => exact ⟨a, b, rfl⟩
    rw [List.isChain_cons_cons] at hch₀
    obtain ⟨⟨q, hq⟩, hch₁⟩ := hch₀
    rw [tog_of_notMem (notMem_empty q)] at hq
    have hq' : z₁ = {q} := by rw [hq]; simp
    have hz₁U : z₁ ⊆ U₀ := (hm₀ z₁).1 (by simp)
    have hqU : q ∈ U₀ := hz₁U (by rw [hq']; exact mem_singleton_self q)
    obtain ⟨t', hn', hm', hch', hl'⟩ := ih U₀ hc₀ q hqU
    have hn1 := List.nodup_cons.1 hn₀
    have hnotmem : ∀ Y, Y ⊆ U₀ → o ∉ Y := fun Y hY h => ho₀ (hY h)
    refine ⟨((∅ : Finset V) :: t').map (fun Y => symmDiff Y {o}) ++ z₁ :: t₁, ?_, fun Y => ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      constructor
      · rw [List.mem_append]
        rintro (h | h)
        · obtain ⟨Y, hYm, hY⟩ := List.mem_map.1 h
          have : Y = {o} := symmDiff_eq_bot.1 hY
          have h2 := (hm' Y).1 hYm
          exact hnotmem Y h2 (by rw [this]; exact mem_singleton_self o)
        · exact hn1.1 h
      · refine List.nodup_append.2 ⟨hn'.map (shift_injective {o}), hn1.2, ?_⟩
        rintro a ha b hb rfl
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 ha
        have h2 := (hm' Y).1 hY
        have h3 := (hm₀ _).1 (List.mem_cons_of_mem _ hb)
        rw [mem_symmDiff_singleton (hnotmem Y h2)] at h3
        exact ho₀ (h3 (mem_insert_self _ _))
    · rw [List.mem_cons, List.mem_append]
      constructor
      · rintro (rfl | h | h)
        · exact empty_subset _
        · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 h
          rw [symmDiff_subset_iff (singleton_subset_iff.2 ho)]
          exact ((hm' Z).1 hZ).trans (erase_subset _ _)
        · exact ((hm₀ Y).1 (List.mem_cons_of_mem _ h)).trans (erase_subset _ _)
      · intro hY
        by_cases hoY : o ∈ Y
        · refine Or.inr (Or.inl (List.mem_map.2 ⟨Y.erase o, (hm' _).2 (erase_subset_erase _ hY), ?_⟩))
          rw [mem_symmDiff_singleton (notMem_erase o Y), insert_erase hoY]
        · have := (hm₀ Y).2 (subset_erase.2 ⟨hY, hoY⟩)
          rcases List.mem_cons.1 this with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
    · rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, List.isChain_append.2 ⟨chain_shift hch' {o}, hch₁, fun x hx y hy => ?_⟩⟩
      · simp only [List.map_cons, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]; exact step_symmDiff_singleton _ _
      · rw [List.getLast?_map, hl', Option.map_some, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy, hq']
        exact (step_symmDiff_singleton _ _).symm
    · rw [← List.cons_append, List.getLast?_append]
      rw [List.getLast?_cons_cons] at hl₀
      rw [hl₀]; rfl

/-- Hamiltonian path of a cube between two neighbours. -/
lemma cube_path {U z : Finset V} (hz : z ⊆ U) {r : V} (hr : r ∈ U) : ∃ t : List (Finset V),
    (z :: t).Nodup ∧ (∀ Y, Y ∈ z :: t ↔ Y ⊆ U) ∧ (z :: t).IsChain Step ∧ (z :: t).getLast? = some (tog r z) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := cube_path_empty _ U rfl r hr
  have e : z :: t.map (fun Y => symmDiff Y z) = ((∅ : Finset V) :: t).map fun Y => symmDiff Y z := by
    rw [List.map_cons]; congr 1; exact (bot_symmDiff z).symm
  refine ⟨t.map fun Y => symmDiff Y z, ?_, fun Y => ?_, ?_, ?_⟩
  · rw [e]; exact h1.map (shift_injective z)
  · rw [e, List.mem_map]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact (symmDiff_subset_iff hz).2 ((h2 Z).1 hZ)
    · intro hY
      exact ⟨symmDiff Y z, (h2 _).2 ((symmDiff_subset_iff hz).2 hY), symmDiff_symmDiff_cancel_right _ _⟩
  · rw [e]; exact chain_shift h3 z
  · rw [e, List.getLast?_map, h4, Option.map_some]
    congr 1
    unfold tog; exact symmDiff_comm _ _

/-- **Detour.** Let `y` and `tog r y` be neighbours in the cube of the subsets of `K`. There is a path which starts at `y`,
visits all subsets of `K ∪ O` which are not contained in `K`, and ends at a neighbour of `tog r y`. -/
lemma detour {K y : Finset V} (hy : y ⊆ K) {r : V} (hr : r ∈ K) (O : Finset V) (hO : Disjoint K O) :
    ∃ t : List (Finset V), (y :: t).Nodup ∧ (∀ Y, Y ∈ t ↔ Y ⊆ K ∪ O ∧ ¬ Y ⊆ K) ∧ (y :: t).IsChain Step ∧
      ∀ z ∈ (y :: t).getLast?, Step z (tog r y) := by
  induction O using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, fun Y => ?_, List.isChain_singleton _, fun z hz => ?_⟩
    · simp only [List.not_mem_nil, union_empty, false_iff]; tauto
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
      rw [← hz]; exact ⟨r, rfl⟩
  | insert o O ho ih =>
    rw [disjoint_insert_right] at hO
    obtain ⟨t, h1, h2, h3, h4⟩ := ih hO.2
    have hoU : o ∉ K ∪ O := by rw [mem_union]; tauto
    obtain ⟨z, hz⟩ : ∃ z, (y :: t).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil y t)⟩
    obtain ⟨q, hq⟩ := h4 z hz
    have hyU : y ⊆ K ∪ O := hy.trans subset_union_left
    have hzU : z ⊆ K ∪ O := by
      rcases List.mem_cons.1 (List.mem_of_getLast? hz) with h | h
      · rw [h]; exact hyU
      · exact ((h2 z).1 h).1
    have hyU' : tog r y ⊆ K ∪ O := by
      intro a ha
      rcases mem_tog.1 ha with ⟨rfl, -⟩ | ⟨-, h⟩
      · exact mem_union_left _ hr
      · exact hyU h
    have hqU : q ∈ K ∪ O := by
      by_cases hqz : q ∈ z
      · exact hzU hqz
      · exact hyU' (by rw [hq, tog_of_notMem hqz]; exact mem_insert_self _ _)
    obtain ⟨p, p1, p2, p3, p4⟩ := cube_path hzU hqU
    have hnotmem : ∀ Y, Y ⊆ K ∪ O → o ∉ Y := fun Y hY h => hoU (hY h)
    have hmem : ∀ Y, Y ∈ (z :: p).map (fun Y => symmDiff Y {o}) → o ∈ Y := by
      intro Y hY
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hY
      rw [mem_symmDiff_singleton (hnotmem Z ((p2 Z).1 hZ))]; exact mem_insert_self _ _
    refine ⟨t ++ (z :: p).map (fun Y => symmDiff Y {o}), ?_, fun Y => ?_, ?_, fun u hu => ?_⟩
    · rw [← List.cons_append]
      refine List.nodup_append.2 ⟨h1, p1.map (shift_injective {o}), ?_⟩
      rintro a ha b hb rfl
      refine hnotmem a ?_ (hmem a hb)
      rcases List.mem_cons.1 ha with h | h
      · rw [h]; exact hyU
      · exact ((h2 a).1 h).1
    · rw [List.mem_append, h2]
      constructor
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨h.trans (union_subset_union_right (subset_insert _ _)), h'⟩
        · refine ⟨?_, fun hc => hO.1 (hc (hmem Y h))⟩
          obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 h
          rw [symmDiff_subset_iff (singleton_subset_iff.2 (mem_union_right _ (mem_insert_self _ _)))]
          exact ((p2 Z).1 hZ).trans (union_subset_union_right (subset_insert _ _))
      · rintro ⟨h, h'⟩
        by_cases hoY : o ∈ Y
        · refine Or.inr (List.mem_map.2 ⟨Y.erase o, (p2 _).2 ?_, ?_⟩)
          · intro a ha
            obtain ⟨ha1, ha2⟩ := mem_erase.1 ha
            have := h ha2
            simp only [mem_union, mem_insert] at this ⊢
            tauto
          · rw [mem_symmDiff_singleton (notMem_erase o Y), insert_erase hoY]
        · refine Or.inl ⟨fun a ha => ?_, h'⟩
          have := h ha
          simp only [mem_union, mem_insert] at this ⊢
          rcases this with h | rfl | h
          · exact Or.inl h
          · exact absurd ha hoY
          · exact Or.inr h
    · rw [← List.cons_append]
      refine List.isChain_append.2 ⟨h3, chain_shift p3 {o}, fun x hx w hw => ?_⟩
      rw [hz, Option.mem_def, Option.some.injEq] at hx
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      rw [← hx, ← hw]; exact step_symmDiff_singleton _ _
    · rw [← List.cons_append, List.getLast?_append, List.getLast?_map, p4] at hu
      simp only [Option.map_some, Option.some_or, Option.mem_def, Option.some.injEq] at hu
      rw [← hu, ← hq]
      exact (step_symmDiff_singleton _ _).symm

end IndepPos
