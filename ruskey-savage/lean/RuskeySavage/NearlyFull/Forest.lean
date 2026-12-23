module

public import RuskeySavage.NearlyFull.Pieces

@[expose] public section

/-!
# Few free edges in one direction, step 7: the linear forest

From perfect matchings of the copies of the two layers we obtain a set of edges `F₀ ⊇ M` such that every
vertex of the regions has degree two, every other vertex has degree one, and every vertex of the regions is
joined to a vertex outside the regions (`forest`). For the last point, start from an end of a piece: the
`out` end of this piece is matched outside the core or with a piece of smaller rank.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {M : Finset (Sym2 (V n))} {s : Fin n} {J : Bool → Finset (Fin n)}
  {D Vh : Finset (V n)} {χ : V n → Bool} {p : Bool}

/-- The vertex lies in the region of its own layer. -/
def InX (s : Fin n) (J : Bool → Finset (Fin n)) (D : Finset (V n)) (v : V n) : Prop := v ∈ Wreg J D (v s)

lemma inX_of_mem {j : Bool} {v : V n} (h : v ∈ Xreg s J D j) : InX s J D v ∧ v s = j := by
  obtain ⟨h1, h2⟩ := mem_Xreg.1 h
  exact ⟨by rw [InX, h2]; exact h1, h2⟩

lemma inX_core {v : V n} (h : v ∈ Core J D) : InX s J D v := mem_Core.1 h _

/-- A vertex of a region outside the core is matched with a vertex outside the regions. -/
lemma leave (d : Data M s J D Vh χ p) {v : V n} (hv : InX s J D v) (hT : v ∉ Core J D) :
    s(v, fl s v) ∈ M ∧ ¬ InX s J D (fl s v) := by
  have hD : v ∉ D := fun h => hT (subset_Core h)
  refine ⟨by by_contra h; exact hD ((d.hD v).2 h), fun h => hT (mem_Core.2 fun j => ?_)⟩
  unfold InX at h hv
  rw [mem_Wreg_fl (d.dirs.vert _), fl_self] at h
  cases hj : v s <;> rw [hj] at h hv <;> cases j <;> assumption

open Classical in
/-- The vertical edges added at the holes of `Vh`. -/
noncomputable def Ve (s : Fin n) (Vh : Finset (V n)) : Finset (Sym2 (V n)) :=
  Vh.image fun v => s(v, fl s v)

lemma mem_Ve {v w : V n} : s(v, w) ∈ Ve s Vh ↔ w = fl s v ∧ (v ∈ Vh ∨ fl s v ∈ Vh) := by
  classical
  unfold Ve
  rw [mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, Or.inl ha⟩
    · exact ⟨(fl_fl s _).symm, Or.inr (by rwa [fl_fl])⟩
  · rintro ⟨rfl, h | h⟩
    · exact ⟨v, h, rfl⟩
    · exact ⟨_, h, by rw [fl_fl, Sym2.eq_swap]⟩

open Classical in
lemma deg_Ve (v : V n) : deg (Ve s Vh) v = if v ∈ Vh ∨ fl s v ∈ Vh then 1 else 0 := by
  split_ifs with h
  · unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl s v), ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
      rw [(mem_Ve.1 he).1]
    · rintro rfl
      exact ⟨mem_Ve.2 ⟨rfl, h⟩, Sym2.mem_mk_left _ _⟩
  · rw [deg_eq_zero_iff]
    intro e he hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact h (mem_Ve.1 he).2

/-- What the matching of the copies provides. -/
structure Match (M : Finset (Sym2 (V n))) (s : Fin n) (J : Bool → Finset (Fin n)) (D Vh : Finset (V n))
    (ω : V n → Bool × Bool) (ρ : V n → ℕ) (F : V n × Bool → V n × Bool) : Prop where
  rank : ∀ v, ρ (oth M s Vh v) = ρ v
  mem : ∀ j, ∀ c ∈ Cset M s J D Vh ω j, F c ∈ Cset M s J D Vh ω j
  al : ∀ j, ∀ c ∈ Cset M s J D Vh ω j, Al M J D ρ c (F c)
  inv : ∀ j, ∀ c ∈ Cset M s J D Vh ω j, F (F c) = c

section Forest

variable {ω : V n → Bool × Bool} {ρ : V n → ℕ} {F : V n × Bool → V n × Bool}

open Classical in
/-- The edges added in the two layers. -/
noncomputable def Ne (M : Finset (Sym2 (V n))) (s : Fin n) (J : Bool → Finset (Fin n))
    (D Vh : Finset (V n)) (ω : V n → Bool × Bool) (F : V n × Bool → V n × Bool) :
    Finset (Sym2 (V n)) :=
  (univ.filter fun c => c ∈ Cset M s J D Vh ω (c.1 s)).image fun c => s(c.1, (F c).1)

lemma mem_Ne {e : Sym2 (V n)} :
    e ∈ Ne M s J D Vh ω F ↔ ∃ c, c ∈ Cset M s J D Vh ω (c.1 s) ∧ s(c.1, (F c).1) = e := by
  simp [Ne]

lemma cset_layer {j : Bool} {c : V n × Bool} (h : c ∈ Cset M s J D Vh ω j) : c.1 s = j :=
  (mem_Xreg.1 (mem_Cset.1 h).1).2

lemma mem_cset_iff {c : V n × Bool} :
    c ∈ Cset M s J D Vh ω (c.1 s) ↔ InX s J D c.1 ∧ IsCopy M s J D Vh ω c := by
  rw [mem_Cset, mem_Xreg]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, rfl⟩, h.2⟩⟩

/-- A vertex with two copies is a hole. -/
lemma two_copies (d : Data M s J D Vh χ p) {v : V n} (h1 : IsCopy M s J D Vh ω (v, true))
    (h2 : IsCopy M s J D Vh ω (v, false)) : ¬ Cov M v := by
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact absurd h2.2 (by simp)
  rcases h1 with h1 | ⟨-, h1⟩
  · exact absurd h2.1 h1.1
  have h4 : ¬ Cov M (tw s Vh v) := by
    rcases h1 with h1 | h1
    · exact h1
    · rcases h3 with h3 | h3
      · exact h3
      · exact absurd (h1.trans h3.symm) (by simp)
  by_cases hv : v ∈ Vh
  · exact d.hole v hv
  · have : tw s Vh v = v := by
      have h5 : fl s v ∉ Vh := h2.2
      simp only [tw, hv, h5, or_self, ite_false]
    rwa [this] at h4

open Classical in
/-- Number of added edges at a vertex. -/
lemma deg_Ne (d : Data M s J D Vh χ p) (hF : Match M s J D Vh ω ρ F) (v : V n) :
    deg (Ne M s J D Vh ω F) v =
      (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).card := by
  have h1 : (Ne M s J D Vh ω F).filter (fun e => v ∈ e) =
      (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).image
        fun b => s(v, (F (v, b)).1) := by
    ext e
    rw [mem_filter, mem_Ne, mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hv⟩
      rcases Sym2.mem_iff.1 hv with h | h
      · refine ⟨c.2, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [h]; exact hc
        · rw [h]
      · have h2 := hF.mem _ c hc
        have h3 := cset_layer h2
        refine ⟨(F c).2, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [h, h3]; exact h2
        · rw [h, Prod.mk.eta, hF.inv _ c hc, Sym2.eq_swap]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨(v, b), (mem_filter.1 hb).2, rfl⟩, Sym2.mem_mk_left _ _⟩
  unfold deg
  rw [h1, card_image_of_injOn]
  intro b hb b' hb' hbb
  have hb1 := (mem_filter.1 (mem_coe.1 hb)).2
  have hb1' := (mem_filter.1 (mem_coe.1 hb')).2
  have h2 : (F (v, b)).1 = (F (v, b')).1 := Sym2.congr_right.1 hbb
  by_contra hne
  -- the two copies of `v` are matched with the two copies of the same vertex
  have h3 : (F (v, b)).2 ≠ (F (v, b')).2 := fun h => hne (by
    have := congrArg F (Prod.ext h2 h)
    rw [hF.inv _ _ hb1, hF.inv _ _ hb1'] at this
    exact (Prod.mk.inj this).2)
  have h4 : ∀ (u : V n) (c c' : Bool), c ≠ c' → IsCopy M s J D Vh ω (u, c) →
      IsCopy M s J D Vh ω (u, c') → ¬ Cov M u := by
    intro u c c' hcc hc hc'
    cases c <;> cases c'
    · exact absurd rfl hcc
    · exact two_copies d hc' hc
    · exact two_copies d hc hc'
    · exact absurd rfl hcc
  have h5 := h4 v b b' hne (mem_Cset.1 hb1).2 (mem_Cset.1 hb1').2
  have h6 := h4 (F (v, b)).1 _ _ h3 (mem_Cset.1 (hF.mem _ _ hb1)).2
    (by rw [h2]; exact (mem_Cset.1 (hF.mem _ _ hb1')).2)
  obtain ⟨i, hi⟩ := adj_iff_flip.1 (hF.al _ _ hb1).1
  rw [hi] at h6
  exact h6 (d.indep v h5 i)

open Classical in
/-- In the regions, the degree in `M`, the degree in the vertical edges added at `Vh` and the number of
copies add up to two. -/
lemma copies_total (d : Data M s J D Vh χ p) (ω : V n → Bool × Bool) {v : V n} (hv : InX s J D v) :
    deg M v + deg (Ve s Vh) v +
      (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).card = 2 := by
  have hc : ∀ b, (v, b) ∈ Cset M s J D Vh ω (v s) ↔ IsCopy M s J D Vh ω (v, b) := fun b =>
    (mem_cset_iff (c := (v, b))).trans (and_iff_right hv)
  rw [deg_Ve, filter_congr fun b _ => hc b]
  have hone : ∀ b₀ : Bool, (∀ b, IsCopy M s J D Vh ω (v, b) ↔ b = b₀) →
      (univ.filter fun b : Bool => IsCopy M s J D Vh ω (v, b)).card = 1 := by
    intro b₀ h
    rw [card_eq_one]
    exact ⟨b₀, by ext b; simp [h]⟩
  by_cases hT : v ∈ Core J D
  · by_cases hs : fl s v ∈ Vh
    · have h1 := d.cov_saturated hs
      have h2 : (univ.filter fun b : Bool => IsCopy M s J D Vh ω (v, b)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro b - (h | h)
        · exact h.1 hT
        · exact h.1.2 hs
      rw [deg_eq_one d.hM h1, h2, ite_eq_left (Or.inr hs)]
    · have hend : IsEnd s J D Vh v := ⟨hT, hs⟩
      by_cases hv' : v ∈ Vh
      · have h1 : tw s Vh v = fl s v := by simp only [tw, hv', true_or, ite_true]
        have h2 : Cov M (tw s Vh v) := by rw [h1]; exact d.indep v (d.hole v hv') s
        rw [deg_eq_zero.2 (d.hole v hv'), ite_eq_left (Or.inl hv'), hone (outb M s Vh ω v)]
        intro b
        constructor
        · rintro (h | ⟨-, h | h⟩)
          · exact absurd hT h.1
          · exact absurd h2 h
          · exact h
        · exact fun h => Or.inr ⟨hend, Or.inr h⟩
      · have h1 : tw s Vh v = v := by simp only [tw, hv', hs, or_self, ite_false]
        rw [ite_eq_right (by tauto)]
        by_cases hcov : Cov M v
        · rw [deg_eq_one d.hM hcov, hone (outb M s Vh ω v)]
          intro b
          constructor
          · rintro (h | ⟨-, h | h⟩)
            · exact absurd hT h.1
            · exact absurd (by rw [h1]; exact hcov) h
            · exact h
          · exact fun h => Or.inr ⟨hend, Or.inr h⟩
        · have h2 : (univ.filter fun b : Bool => IsCopy M s J D Vh ω (v, b)) = univ := by
            refine filter_true_of_mem fun b _ => Or.inr ⟨hend, Or.inl ?_⟩
            rw [h1]; exact hcov
          rw [deg_eq_zero.2 hcov, h2]; simp
  · have h1 : v ∉ D := fun h => hT (subset_Core h)
    have h2 : v ∉ Vh := fun h => h1 (d.hole_mem (d.hole v h))
    have h3 : fl s v ∉ Vh := fun h => hT ((d.core_fl v).1 (subset_Core (d.hole_mem (d.hole _ h))))
    rw [deg_eq_one d.hM (d.cov_of_notMem h1), ite_eq_right (by tauto), hone true]
    intro b
    constructor
    · rintro (h | h)
      · exact h.2
      · exact absurd h.1.1 hT
    · exact fun h => Or.inl ⟨hT, h⟩

/-- **The linear forest.** -/
theorem forest (d : Data M s J D Vh χ p) (hF : Match M s J D Vh ω ρ F) :
    ∃ F₀ : Finset (Sym2 (V n)), M ⊆ F₀ ∧ (∀ e ∈ F₀, e ∈ (Q n).edgeSet) ∧
      (∀ v, ¬ InX s J D v → deg F₀ v = 1) ∧ (∀ v, InX s J D v → deg F₀ v = 2) ∧
      (∀ v, InX s J D v → ∃ w, ¬ InX s J D w ∧ Reach F₀ v w) ∧
      ∀ v w, s(v, w) ∈ F₀ → ¬ InX s J D v → w = fl s v := by
  classical
  have hd1 : Disjoint M (Ve s Vh) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he'
    exact d.hole v hv ⟨_, he⟩
  have hd2 : Disjoint (M ∪ Ve s Vh) (Ne M s J D Vh ω F) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨c, hc, rfl⟩ := mem_Ne.1 he'
    rcases mem_union.1 he with h | h
    · exact (hF.al _ c hc).2.1 h
    · have h1 := cset_layer (hF.mem _ c hc)
      rw [(mem_Ve.1 h).1, fl_self] at h1
      cases h2 : c.1 s <;> rw [h2] at h1 <;> simp at h1
  have hout : ∀ v, ¬ InX s J D v → Cov M v ∧ v ∉ Vh ∧ fl s v ∉ Vh := by
    intro v hv
    have h1 : v ∉ Core J D := fun h => hv (inX_core h)
    refine ⟨d.cov_of_notMem fun h => h1 (subset_Core h), fun h => h1 (subset_Core (d.hole_mem (d.hole v h))),
      fun h => h1 ((d.core_fl v).1 (subset_Core (d.hole_mem (d.hole _ h))))⟩
  have hdeg : ∀ v, deg (M ∪ Ve s Vh ∪ Ne M s J D Vh ω F) v = deg M v + deg (Ve s Vh) v +
      (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).card := by
    intro v
    rw [deg_union_of_disjoint hd2, deg_union_of_disjoint hd1, deg_Ne d hF]
  have hM' : ∀ e ∈ M, e ∈ M ∪ Ve s Vh ∪ Ne M s J D Vh ω F := fun e he =>
    mem_union_left _ (mem_union_left _ he)
  have hV' : ∀ e ∈ Ve s Vh, e ∈ M ∪ Ve s Vh ∪ Ne M s J D Vh ω F := fun e he =>
    mem_union_left _ (mem_union_right _ he)
  refine ⟨M ∪ Ve s Vh ∪ Ne M s J D Vh ω F, hM', ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · rcases mem_union.1 he with he | he
      · exact d.hM.1 e he
      · obtain ⟨v, -, rfl⟩ := mem_image.1 he; exact edge_flip_mem s v
    · obtain ⟨c, hc, rfl⟩ := mem_Ne.1 he
      exact (hF.al _ c hc).1
  · intro v hv
    obtain ⟨h1, h2, h3⟩ := hout v hv
    have h4 : (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun b _ h => hv ((mem_cset_iff (c := (v, b))).1 h).1
    rw [hdeg, deg_eq_one d.hM h1, deg_Ve, h4, ite_eq_right (by tauto)]
  · intro v hv
    rw [hdeg]
    exact copies_total d ω hv
  · -- every vertex of the regions leaves the regions
    set G := M ∪ Ve s Vh ∪ Ne M s J D Vh ω F with hG
    have htw : ∀ v, Reach G v (tw s Vh v) := by
      intro v
      by_cases h : v ∈ Vh ∨ fl s v ∈ Vh
      · have : tw s Vh v = fl s v := by simp only [tw, h, ite_true]
        rw [this]
        exact Components.reach_of_pair_mem (hV' _ (mem_Ve.2 ⟨rfl, h⟩))
      · have : tw s Vh v = v := by simp only [tw, h, ite_false]
        rw [this]
        exact Reachable.refl _
    have hmate : ∀ v, Reach G v (mate M v) := by
      intro v
      by_cases h : Cov M v
      · exact Components.reach_of_pair_mem (hM' _ (mate_mem h))
      · rw [mate_hole h]
        exact Reachable.refl _
    have hoth : ∀ v, Reach G v (oth M s Vh v) := fun v =>
      ((htw v).trans' (hmate _)).trans' (htw _)
    have hnc : ∀ v, InX s J D v → v ∉ Core J D → ∃ w, ¬ InX s J D w ∧ Reach G v w := by
      intro v hv hT
      obtain ⟨h1, h2⟩ := leave d hv hT
      exact ⟨_, h2, Components.reach_of_pair_mem (hM' _ h1)⟩
    have hend : ∀ m, ∀ v, ρ v = m → IsEnd s J D Vh v → ∃ w, ¬ InX s J D w ∧ Reach G v w := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hvm hv
        -- the `out` end of the piece
        obtain ⟨o, ho1, ho2, ho3, ho4⟩ : ∃ o, Reach G v o ∧ IsEnd s J D Vh o ∧ ρ o = ρ v ∧
            IsCopy M s J D Vh ω (o, true) := by
          by_cases hc : Cov M (tw s Vh v)
          · cases hb : outb M s Vh ω v with
            | true => exact ⟨v, Reachable.refl _, hv, rfl, Or.inr ⟨hv, Or.inr hb.symm⟩⟩
            | false =>
              refine ⟨oth M s Vh v, hoth v, d.oth_isEnd hv, hF.rank v,
                Or.inr ⟨d.oth_isEnd hv, Or.inr ?_⟩⟩
              rw [outb_oth d.hM ω hc, hb]; rfl
          · exact ⟨v, Reachable.refl _, hv, rfl, Or.inr ⟨hv, Or.inl hc⟩⟩
        have hoC : (o, true) ∈ Cset M s J D Vh ω (o s) :=
          (mem_cset_iff (c := (o, true))).2 ⟨inX_core ho2.1, ho4⟩
        have h1 := hF.mem _ _ hoC
        obtain ⟨-, -, h2⟩ := hF.al _ _ hoC
        have h3 : Reach G o (F (o, true)).1 := Components.reach_of_pair_mem
          (mem_union_right _ (mem_Ne.2 ⟨(o, true), hoC, rfl⟩))
        have h4 : InX s J D (F (o, true)).1 := (inX_of_mem (mem_Cset.1 h1).1).1
        by_cases hq : (F (o, true)).1 ∈ Core J D
        · have h5 : ρ (F (o, true)).1 < ρ o := by
            rcases h2 with h | h | h | h
            · exact absurd ho2.1 h
            · exact absurd hq h
            · exact h.2.2
            · exact absurd h.1 (by simp)
          have h6 : IsEnd s J D Vh (F (o, true)).1 := by
            rcases (mem_Cset.1 h1).2 with h | h
            · exact absurd hq h.1
            · exact h.1
          obtain ⟨w, hw1, hw2⟩ := ih _ (by omega) _ rfl h6
          exact ⟨w, hw1, (ho1.trans' h3).trans' hw2⟩
        · obtain ⟨w, hw1, hw2⟩ := hnc _ h4 hq
          exact ⟨w, hw1, (ho1.trans' h3).trans' hw2⟩
    intro v hv
    by_cases hT : v ∈ Core J D
    · by_cases hs : fl s v ∈ Vh
      · have h1 : IsEnd s J D Vh (fl s v) := by
          refine ⟨(d.core_fl v).2 hT, fun h => ?_⟩
          rw [fl_fl] at h
          exact d.hole v h (d.cov_saturated hs)
        obtain ⟨w, hw1, hw2⟩ := hend _ _ rfl h1
        exact ⟨w, hw1, (Components.reach_of_pair_mem (hV' _ (mem_Ve.2 ⟨rfl, Or.inr hs⟩))).trans' hw2⟩
      · exact hend _ _ rfl ⟨hT, hs⟩
    · exact hnc v hv hT
  · intro v w he hv
    obtain ⟨h1, h2, h3⟩ := hout v hv
    rcases mem_union.1 he with he | he
    · rcases mem_union.1 he with he | he
      · rw [← mate_eq d.hM he]
        exact d.mate_vert fun h => hv (inX_core (subset_Core h))
      · exact (mem_Ve.1 he).1
    · obtain ⟨c, hc, h4⟩ := mem_Ne.1 he
      have h5 := (inX_of_mem (mem_Cset.1 hc).1).1
      have h6 := (inX_of_mem (mem_Cset.1 (hF.mem _ c hc)).1).1
      rcases Sym2.eq_iff.1 h4 with ⟨h7, -⟩ | ⟨-, h7⟩
      · exact absurd (h7 ▸ h5) hv
      · exact absurd (h7 ▸ h6) hv

end Forest

end Combined.FewHoles
