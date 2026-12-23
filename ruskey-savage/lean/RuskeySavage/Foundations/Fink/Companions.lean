module

public import RuskeySavage.Foundations.Components
public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets
public import RuskeySavage.Foundations.Pairings

@[expose] public section

/-!
# Companions of a pairing

A pairing `P` of a set `R` of vertices is completed by a perfect matching `M` of the induced graph so that `P ∪ M` is
connected. If `R` has at least three elements, `P ∪ M` is then a Hamiltonian cycle.
-/

open SimpleGraph Finset

namespace RuskeySavage.Pairing

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {R X Y : Finset α} {P M N : Finset (Sym2 α)}

/-- A perfect matching `M` of the graph induced on `R` whose union with the pairing `P` is connected. -/
def Companion (G : SimpleGraph α) (R : Finset α) (P M : Finset (Sym2 α)) : Prop :=
  IsPerfectMatchingOn G R M ∧ ∀ u ∈ R, ∀ v ∈ R, Reach (P ∪ M) u v

/-- Every pairing of `R` has a companion. -/
def Patch (G : SimpleGraph α) (R : Finset α) : Prop :=
  Even R.card ∧ ∀ P, IsPerfectMatchingOn ⊤ R P → ∃ M, Companion G R P M

lemma matching_mono (h : IsMatchingOn G R M) (hs : N ⊆ M) : IsMatchingOn G R N :=
  ⟨fun _ he => h.1 _ (hs he), fun v => (deg_le_of_subset hs v).trans (h.2 v)⟩

lemma outside (h : IsMatchingOn G R M) {v : α} (hv : v ∉ R) : deg M v = 0 :=
  deg_eq_zero_iff.mpr fun _ he hve => hv ((h.1 _ he).2 v hve)

lemma exists_mate (h : IsPerfectMatchingOn G R M) {v : α} (hv : v ∈ R) :
    ∃ w, s(v,w) ∈ M ∧ v ≠ w ∧ w ∈ R := by
  obtain ⟨e, he, hv'⟩ := deg_pos_iff.mp (show 0 < deg M v by rw [h.2 _ hv]; decide)
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv'
  have ha : G.Adj v w := (h.1.1 _ he).1
  exact ⟨w, he, ha.ne, (h.1.1 _ he).2 w (Sym2.mem_mk_right _ _)⟩

lemma matching_union (hM : IsMatchingOn G R M) (hN : IsMatchingOn G R N)
    (hd : ∀ v, 0 < deg N v → deg M v = 0) : IsMatchingOn G R (M ∪ N) := by
  refine ⟨fun e he => (mem_union.mp he).elim (hM.1 e) (hN.1 e), fun v => ?_⟩
  have := Components.deg_union_le M N v
  rcases Nat.eq_zero_or_pos (deg N v) with h | h
  · have := hM.2 v
    omega
  · have := hd v h
    have := hN.2 v
    omega

lemma perfect_union (hM : IsPerfectMatchingOn G X M) (hN : IsPerfectMatchingOn G Y N)
    (hd : Disjoint X Y) : IsPerfectMatchingOn G (X ∪ Y) (M ∪ N) := by
  have hM' : IsMatchingOn G (X ∪ Y) M := ⟨fun e h => ⟨(hM.1.1 _ h).1,
    fun v hv => mem_union_left _ ((hM.1.1 _ h).2 v hv)⟩, hM.1.2⟩
  have hN' : IsMatchingOn G (X ∪ Y) N := ⟨fun e h => ⟨(hN.1.1 _ h).1,
    fun v hv => mem_union_right _ ((hN.1.1 _ h).2 v hv)⟩, hN.1.2⟩
  have hm := matching_union hM' hN' fun v h => outside hM.1 fun hv =>
    h.ne' (outside hN.1 (disjoint_left.mp hd hv))
  refine ⟨hm, fun v hv => le_antisymm (hm.2 v) ?_⟩
  rcases mem_union.mp hv with h | h
  · exact (hM.2 v h).ge.trans (deg_le_of_subset subset_union_left _)
  · exact (hN.2 v h).ge.trans (deg_le_of_subset subset_union_right _)

lemma covered_even (hM : IsMatchingOn G R M) :
    Even (R.filter fun v => 0 < deg M v).card := by
  have he : (R.filter fun v => 0 < deg M v) =
      univ.filter (fun v => 0 < deg M v) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => by_contra fun hn => h.ne' (outside hM hn)
  have hl : IsLoopless M := fun _ h => not_isDiag_of_edge (hM.1 _ h).1
  have hsum : (univ.filter fun v => 0 < deg M v).card = ∑ v, deg M v := by
    rw [card_filter]
    refine sum_congr rfl fun v _ => ?_
    have := hM.2 v
    split <;> omega
  rw [he, hsum, Components.sum_deg hl]
  exact even_two_mul _

lemma closed_even (hM : IsPerfectMatchingOn G R M) (W : α → Prop) [DecidablePred W]
    (hw : ∀ e ∈ M, ∀ u ∈ e, W u → ∀ v ∈ e, W v) :
    Even (R.filter W).card := by
  classical
  let A := M.filter (fun e => ∀ v ∈ e, W v)
  have he : R.filter W = R.filter fun v => 0 < deg A v := by
    ext v
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hv => ?_
    rw [deg_pos_iff]
    constructor
    · intro hv'
      obtain ⟨w, he, _⟩ := exists_mate hM hv
      exact ⟨_, mem_filter.mpr ⟨he, hw _ he _ (Sym2.mem_mk_left _ _) hv'⟩, Sym2.mem_mk_left _ _⟩
    · rintro ⟨e, he, h⟩
      exact (mem_filter.mp he).2 _ h
  rw [he]
  exact covered_even (matching_mono hM.1 (filter_subset _ _))

lemma complete (he : Even R.card) (hM : IsMatchingOn ⊤ R M) :
    ∃ N, IsPerfectMatchingOn ⊤ R N ∧ M ⊆ N := by
  let U := R.filter fun v => ¬0 < deg M v
  have hu : Even U.card := by
    have h := card_filter_add_card_filter_not (s := R) (p := fun v => 0 < deg M v)
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := covered_even hM
    unfold U
    exact ⟨a-b, by omega⟩
  obtain ⟨Q, hQ⟩ := Pairings.exists_pairing_even U hu
  have hm : IsMatchingOn ⊤ R Q := ⟨fun e he' => ⟨(hQ.1.1 _ he').1,
    fun v hv => (mem_filter.mp ((hQ.1.1 _ he').2 _ hv)).1⟩, hQ.1.2⟩
  have hu' := matching_union hM hm (fun v h => by
    have hv : v ∈ U := by_contra fun hn => h.ne' (outside hQ.1 hn)
    exact Nat.eq_zero_of_not_pos (mem_filter.mp hv).2)
  refine ⟨M ∪ Q, ⟨hu', fun v hv => le_antisymm (hu'.2 v) ?_⟩, subset_union_left⟩
  by_cases h : 0 < deg M v
  · exact h.trans_le (deg_le_of_subset subset_union_left v)
  · exact (hQ.2 v (mem_filter.mpr ⟨hv, h⟩)).ge.trans (deg_le_of_subset subset_union_right v)

lemma disjoint_companion (hP : IsPerfectMatchingOn ⊤ R P) (hM : Companion G R P M)
    (hc : 3 ≤ R.card) : Disjoint P M := by
  refine disjoint_left.mpr fun e hp hm => ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hu := (hP.1.1 _ hp).2 u (Sym2.mem_mk_left _ _)
    have hsub : R ⊆ {u,v} := by
      intro w hw
      have hh : w ∈ s(u,v) := by
        refine Components.reach_closed (fun x => x ∈ s(u,v)) ?_ (hM.2 _ hu _ hw) (Sym2.mem_mk_left _ _)
        intro x y hx he
        have hxy : s(x,y) = s(u,v) := (mem_union.mp he).elim
          (fun h => eq_of_deg_le_one (hP.1.2 x) h hp (Sym2.mem_mk_left _ _) hx)
          (fun h => eq_of_deg_le_one (hM.1.1.2 x) h hm (Sym2.mem_mk_left _ _) hx)
        exact hxy ▸ Sym2.mem_mk_right _ _
      simpa using hh
    have := card_le_card hsub
    have hcard : #({u,v} : Finset α) ≤ 2 := by
      by_cases h : u = v <;> simp [h]
    omega

lemma extend (hP : IsPerfectMatchingOn ⊤ R P) (hM : Companion G R P M)
    (hc : 3 ≤ R.card) : ExtendsInK G R P := by
  refine ⟨P ∪ M, ⟨?_, ?_, hM.2⟩, subset_union_left, ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact hP.1.1 _ h
    · have h' := hM.1.1.1 _ h
      exact ⟨edgeSet_mono (le_top : G ≤ ⊤) h'.1, h'.2⟩
  · intro v hv
    rw [deg_union_of_disjoint (disjoint_companion hP hM hc), hP.2 _ hv, hM.1.2 _ hv]
  · intro e h hn
    exact (hM.1.1.1 _ ((mem_union.mp h).resolve_left hn)).1

theorem to_ph (h : Patch G R) (hc : 3 ≤ R.card) : IsPH G R := by
  refine ⟨h.1, fun P hP => ?_⟩
  obtain ⟨_, hM⟩ := h.2 _ hP
  exact extend hP hM hc

end RuskeySavage.Pairing
