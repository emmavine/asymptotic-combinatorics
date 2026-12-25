module

public import IndepPos.Narrow

/-!
# Matchings, and graphs of maximum degree three

* `matchingStatement` : for every `Δ`, the graph of the matchings of a graph with many edges and maximum degree at most `Δ`
  satisfies both parity criteria. Matchings are the independent sets of the line graph.
* `cubicStatement` : the same for all large graphs of maximum degree at most three.

No hypothesis is assumed: the polynomial gap comes from `gap_of_narrow`.
-/

@[expose] public section

namespace IndepPos

open Finset IndepGray

lemma filter_card_le {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {Δ : ℕ}
    (h : H.maxDegree ≤ Δ) (v : V) : (univ.filter fun w => H.Adj v w).card ≤ Δ := by
  rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
  exact (H.degree_le_maxDegree v).trans h

/-- A dominating independent set with a positive proportion of the vertices. -/
lemma exists_max_indep {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {Δ : ℕ}
    (h : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ Δ) : ∃ R : Finset V, (∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b) ∧
      (∀ a ∉ R, ∃ b ∈ R, H.Adj a b) ∧ Fintype.card V ≤ (Δ + 1) * R.card := by
  obtain ⟨R, hR, hmax⟩ := exists_max_image (univ.filter fun R : Finset V => ∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b) card
    ⟨∅, by simp⟩
  have hR := (mem_filter.1 hR).2
  have hdom : ∀ a ∉ R, ∃ b ∈ R, H.Adj a b := by
    intro a ha
    by_contra hc
    push Not at hc
    have h1 := hmax (insert a R) (mem_filter.2 ⟨mem_univ _, fun x hx y hy => ?_⟩)
    · rw [card_insert_of_notMem ha] at h1; omega
    · rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
      · rw [hx', hy']; exact H.irrefl
      · rw [hx']; exact hc y hy'
      · rw [hy']; exact fun h => hc x hx' h.symm
      · exact hR x hx' y hy'
  refine ⟨R, hR, hdom, ?_⟩
  have h1 : (univ : Finset V) ⊆ R ∪ R.biUnion fun v => univ.filter fun w => H.Adj v w := by
    intro v _
    by_cases hv : v ∈ R
    · exact mem_union_left _ hv
    · obtain ⟨b, hb, hadj⟩ := hdom v hv
      exact mem_union_right _ (mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨mem_univ _, hadj.symm⟩⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_biUnion_le_card_mul R (fun v => univ.filter fun w => H.Adj v w) Δ fun v _ => h v
  rw [card_univ] at h2
  calc _ ≤ R.card + R.card * Δ := h2.trans (by omega)
    _ = _ := by ring

lemma PartGap.mono {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V}
    {K K' : ℝ} (h : PartGap H R K) (hK : K ≤ K') : PartGap H R K' := fun f => by
  obtain ⟨c, hc⟩ := h f
  exact ⟨c, hc.trans (mul_le_mul_of_nonneg_right hK (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- Criterion for graphs in which symmetric differences of independent sets avoiding `R` have degree at most two. -/
theorem narrow_criterion (Δ : ℕ) {α : ℝ} (hα : 0 < α) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V), n₀ ≤ Fintype.card V → H.maxDegree ≤ Δ →
    (∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b) → α * Fintype.card V ≤ R.card →
    (∀ I F : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) → (∀ a ∈ F, ∀ b ∈ F, ¬ H.Adj a b) → Disjoint I R →
      Disjoint F R → ∀ y ∈ symmDiff I F, ((symmDiff I F).filter fun x => H.Adj y x).card ≤ 2) →
    CycleCriterion H ∧ PathCriterion H := by
  obtain ⟨n₀, h⟩ := partStatement Δ 9 α hα
  refine ⟨max n₀ (128 * 4 ^ Δ), fun V _ _ H _ R hn hdeg hR hαR hN => ?_⟩
  refine h V H R ((le_max_left _ _).trans hn) hdeg hR hαR
    ((gap_of_narrow H R (filter_card_le hdeg) hN).mono ?_)
  have h1 : (128 * 4 ^ Δ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hP : (1 : ℝ) ≤ 4 ^ Δ := one_le_pow₀ (by norm_num)
  have hn1 : 1 ≤ n := by linarith
  have h2 : (n + 1) ^ 5 ≤ (2 * n) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h3 : 4 ^ Δ * n + 1 ≤ 2 * 4 ^ Δ * n := by nlinarith
  calc 2 * n * (n + 1) ^ 5 * (4 ^ Δ * n + 1) ≤ 2 * n * (2 * n) ^ 5 * (2 * 4 ^ Δ * n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h3 (by positivity) (by positivity)
    _ = 128 * 4 ^ Δ * n ^ 7 := by ring
    _ ≤ n * n ^ 7 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = n ^ 8 * 1 := by ring
    _ ≤ n ^ 8 * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
    _ = n ^ 9 := by ring

/-- **Large graphs of maximum degree at most three.** -/
theorem cubicStatement : DegreeStatement 3 := by
  obtain ⟨n₀, h⟩ := narrow_criterion 3 (α := 1 / 4) (by norm_num)
  refine ⟨n₀, fun V _ _ H _ hn hdeg => ?_⟩
  obtain ⟨R, hR, hdom, hcard⟩ := exists_max_indep H (filter_card_le hdeg)
  refine h V H R hn hdeg hR ?_ fun I F _ _ hI hF y hy => ?_
  · have : (Fintype.card V : ℝ) ≤ (3 + 1) * R.card := by exact_mod_cast hcard
    linarith
  · have hyR : y ∉ R := by
      rcases mem_symmDiff.1 hy with h | h
      · exact disjoint_left.1 hI h.1
      · exact disjoint_left.1 hF h.1
    obtain ⟨b, hb, hadj⟩ := hdom y hyR
    have h1 : insert b ((symmDiff I F).filter fun x => H.Adj y x) ⊆ univ.filter fun x => H.Adj y x := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨mem_univ _, hadj⟩
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    have h2 : b ∉ (symmDiff I F).filter fun x => H.Adj y x := by
      rw [mem_filter, mem_symmDiff]
      rintro ⟨h | h, -⟩
      · exact disjoint_left.1 hI h.1 hb
      · exact disjoint_left.1 hF h.1 hb
    have h3 := card_le_card h1
    rw [card_insert_of_notMem h2] at h3
    have := filter_card_le hdeg y
    omega

section LineGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma lineGraph_adj_cases {y x : G.edgeSet} {u v : V} (hy : y.1 = s(u, v)) (h : G.lineGraph.Adj y x) :
    u ∈ x.1 ∨ v ∈ x.1 := by
  obtain ⟨-, w, hw, hw'⟩ := h
  have hw : w ∈ y.1 := hw
  rw [hy, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact Or.inl hw'
  · exact Or.inr hw'

variable [DecidableRel G.lineGraph.Adj]

lemma lineGraph_degree {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) : G.lineGraph.maxDegree ≤ 2 * Δ := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun y => ?_
  obtain ⟨u, v, hy⟩ : ∃ u v, y.1 = s(u, v) := by
    induction h : y.1 with | h u v => exact ⟨u, v, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : (G.lineGraph.neighborFinset y).image Subtype.val ⊆ G.incidenceFinset u ∪ G.incidenceFinset v := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    rw [SimpleGraph.mem_neighborFinset] at hz
    rw [mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset]
    exact (lineGraph_adj_cases hy hz).imp (fun h => ⟨z.2, h⟩) fun h => ⟨z.2, h⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective, SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.card_incidenceFinset_eq_degree] at h2
  have := (G.degree_le_maxDegree u).trans hdeg
  have := (G.degree_le_maxDegree v).trans hdeg
  omega

/-- In a line graph, an element has at most two neighbours in an independent set. -/
lemma lineGraph_two {F : Finset G.edgeSet} (hF : ∀ a ∈ F, ∀ b ∈ F, ¬ G.lineGraph.Adj a b) (y : G.edgeSet) :
    (F.filter fun x => G.lineGraph.Adj y x).card ≤ 2 := by
  obtain ⟨u, v, hy⟩ : ∃ u v, y.1 = s(u, v) := by
    induction h : y.1 with | h u v => exact ⟨u, v, rfl⟩
  have h1 : (F.filter fun x => G.lineGraph.Adj y x) ⊆ (F.filter fun x => u ∈ x.1) ∪ F.filter fun x => v ∈ x.1 := by
    intro x hx
    obtain ⟨hx, hadj⟩ := mem_filter.1 hx
    rw [mem_union, mem_filter, mem_filter]
    exact (lineGraph_adj_cases hy hadj).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  have h2 : ∀ w : V, (F.filter fun x => w ∈ x.1).card ≤ 1 := fun w => by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hab
    exact hF a ha.1 b hb.1 ⟨hab, w, ha.2, hb.2⟩
  have := (card_le_card h1).trans (card_union_le _ _)
  have := h2 u; have := h2 v
  omega

end LineGraph

/-- **Matchings of graphs of bounded degree.** -/
theorem matchingStatement : MatchingStatement := by
  intro Δ
  obtain ⟨n₀, h⟩ := narrow_criterion (2 * Δ) (α := 1 / (2 * Δ + 1)) (by positivity)
  refine ⟨n₀, fun V _ _ G _ _ hdeg he => ?_⟩
  have hL := lineGraph_degree hdeg
  obtain ⟨R, hR, -, hcard⟩ := exists_max_indep G.lineGraph (filter_card_le hL)
  refine h G.edgeSet G.lineGraph R (by rwa [← SimpleGraph.edgeFinset_card]) hL hR ?_ fun I F hI hF _ _ y hy => ?_
  · have : (Fintype.card G.edgeSet : ℝ) ≤ (2 * Δ + 1) * R.card := by exact_mod_cast hcard
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact this
  · have key : ∀ I F : Finset G.edgeSet, (∀ a ∈ I, ∀ b ∈ I, ¬ G.lineGraph.Adj a b) →
        (∀ a ∈ F, ∀ b ∈ F, ¬ G.lineGraph.Adj a b) → y ∈ I →
        ((symmDiff I F).filter fun x => G.lineGraph.Adj y x).card ≤ 2 := by
      intro I F hI hF hyI
      refine (card_le_card fun x hx => ?_).trans (lineGraph_two hF y)
      obtain ⟨hx, hadj⟩ := mem_filter.1 hx
      rcases mem_symmDiff.1 hx with h | h
      · exact absurd hadj (hI y hyI x h.1)
      · exact mem_filter.2 ⟨h.1, hadj⟩
    rcases mem_symmDiff.1 hy with h | h
    · exact key I F hI hF h.1
    · rw [symmDiff_comm]; exact key F I hF hI h.1

end IndepPos
