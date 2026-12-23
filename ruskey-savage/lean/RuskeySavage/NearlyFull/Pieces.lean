module

public import RuskeySavage.NearlyFull.PerfectMatching
public import RuskeySavage.NearlyFull.Colors

@[expose] public section

/-!
# Few free edges in one direction, step 6: pieces, colours, ranks

Notation: `mate M v` is the partner of `v` in the matching `M`, or `v` itself if `v` is a hole. `Vh` is a
set of holes at which the vertical edge is added. The *pieces* are the components of `M ∪ {v v^s : v ∈ Vh}`
inside the core. The end of the piece of `v` other than `v` is `oth v`. A vertex of the core with `v^s ∈ Vh`
is already saturated; the others are the *ends* (`IsEnd`).

Every piece receives a random orientation (from its `out` end to its `in` end; a hole outside `Vh` is both)
and a random colour. The red pieces are ranked from the outside by their `in` ends, the blue ones by their
`out` ends (`exists_ranks`). An added edge inside the core has to lead from an `out` end to an `in` end of
smaller rank, all red pieces being above all blue ones. With this rule every copy keeps many allowed
neighbours (`layer`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage

open scoped Classical in
/-- The vertex is covered by `M`. -/
def Cov {n : ℕ} (M : Finset (Sym2 (V n))) (v : V n) : Prop := ∃ w, s(v, w) ∈ M

section Mate

variable {n : ℕ} {M : Finset (Sym2 (V n))}

open Classical in
/-- Partner of `v`, or `v` itself for a hole. -/
noncomputable def mate (M : Finset (Sym2 (V n))) (v : V n) : V n :=
  if h : ∃ w, s(v, w) ∈ M then h.choose else v

lemma mate_mem {v : V n} (h : Cov M v) : s(v, mate M v) ∈ M := by
  have h' : ∃ w, s(v, w) ∈ M := h
  unfold mate
  rw [dite_eq_left h']
  exact h'.choose_spec

lemma mate_hole {v : V n} (h : ¬ Cov M v) : mate M v = v := by
  have h' : ¬ ∃ w, s(v, w) ∈ M := h
  unfold mate
  rw [dite_eq_right h']

lemma mate_eq (hM : IsMatchingOf (Q n) M) {v w : V n} (h : s(v, w) ∈ M) : mate M v = w := by
  have h1 := mate_mem (⟨w, h⟩ : Cov M v)
  exact Sym2.congr_right.1 (eq_of_deg_le_one (hM.2 v) h1 h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))

lemma mate_mate (hM : IsMatchingOf (Q n) M) (v : V n) : mate M (mate M v) = v := by
  by_cases h : Cov M v
  · exact mate_eq hM (by rw [Sym2.eq_swap]; exact mate_mem h)
  · rw [mate_hole h, mate_hole h]

lemma cov_mate {v : V n} (h : Cov M v) : Cov M (mate M v) :=
  ⟨v, by rw [Sym2.eq_swap]; exact mate_mem h⟩

lemma mate_adj (hM : IsMatchingOf (Q n) M) {v : V n} (h : Cov M v) : (Q n).Adj v (mate M v) :=
  hM.1 _ (mate_mem h)

lemma deg_eq_one (hM : IsMatchingOf (Q n) M) {v : V n} (h : Cov M v) : deg M v = 1 := by
  refine le_antisymm (hM.2 v) (deg_pos_iff.2 ⟨_, mate_mem h, Sym2.mem_mk_left _ _⟩)

lemma deg_eq_zero {v : V n} : deg M v = 0 ↔ ¬ Cov M v := by
  rw [deg_eq_zero_iff]
  constructor
  · rintro h ⟨w, hw⟩; exact h _ hw (Sym2.mem_mk_left _ _)
  · intro h e he hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact h ⟨w, he⟩

end Mate

/-- The data fixed before the random choice. -/
structure Data {n : ℕ} (M : Finset (Sym2 (V n))) (s : Fin n) (J : Bool → Finset (Fin n))
    (D Vh : Finset (V n)) (χ : V n → Bool) (p : Bool) : Prop where
  hM : IsMatchingOf (Q n) M
  dirs : Dirs s J
  hD : ∀ v, v ∈ D ↔ s(v, fl s v) ∉ M
  indep : ∀ v, ¬ Cov M v → ∀ i, Cov M (fl i v)
  hole : ∀ v ∈ Vh, ¬ Cov M v
  chi : ∀ v ∈ Vh, χ v = p
  chi_s : ∀ v, χ (fl s v) = χ v

section Pieces

variable {n : ℕ} {M : Finset (Sym2 (V n))} {s : Fin n} {J : Bool → Finset (Fin n)}
  {D Vh : Finset (V n)} {χ : V n → Bool} {p : Bool}

open Classical in
/-- Exchange a hole of `Vh` with the vertex above or below it. -/
noncomputable def tw (s : Fin n) (Vh : Finset (V n)) (v : V n) : V n :=
  if v ∈ Vh ∨ fl s v ∈ Vh then fl s v else v

/-- The other end of the piece. -/
noncomputable def oth (M : Finset (Sym2 (V n))) (s : Fin n) (Vh : Finset (V n)) (v : V n) : V n :=
  tw s Vh (mate M (tw s Vh v))

/-- Ends of pieces: vertices of the core that are not yet saturated. -/
def IsEnd (s : Fin n) (J : Bool → Finset (Fin n)) (D Vh : Finset (V n)) (v : V n) : Prop :=
  v ∈ Core J D ∧ fl s v ∉ Vh

open Classical in
/-- Representative of an edge of `M` (its even end) or of a hole. -/
noncomputable def rep (M : Finset (Sym2 (V n))) (w : V n) : V n :=
  if Cov M w ∧ ¬ IsEvenV w then mate M w else w

/-- `true` for an `out` end. -/
noncomputable def outb (M : Finset (Sym2 (V n))) (s : Fin n) (Vh : Finset (V n))
    (ω : V n → Bool × Bool) (v : V n) : Bool :=
  decide (IsEvenV (tw s Vh v)) == (ω (rep M (tw s Vh v))).1

/-- `true` for a red piece. -/
noncomputable def redb (M : Finset (Sym2 (V n))) (s : Fin n) (Vh : Finset (V n))
    (ω : V n → Bool × Bool) (v : V n) : Bool := (ω (rep M (tw s Vh v))).2

lemma tw_tw (v : V n) : tw s Vh (tw s Vh v) = v := by
  by_cases h : v ∈ Vh ∨ fl s v ∈ Vh
  · have h' : fl s v ∈ Vh ∨ fl s (fl s v) ∈ Vh := by rw [fl_fl]; exact h.symm
    simp only [tw, h, h', ite_true]
    exact fl_fl _ _
  · simp only [tw, h, ite_false]

lemma oth_oth (hM : IsMatchingOf (Q n) M) (v : V n) : oth M s Vh (oth M s Vh v) = v := by
  unfold oth
  rw [tw_tw, mate_mate hM, tw_tw]

lemma rep_mate (hM : IsMatchingOf (Q n) M) (w : V n) : rep M (mate M w) = rep M w := by
  by_cases h : Cov M w
  · have h1 := cov_mate h
    have h2 : IsEvenV (mate M w) ↔ ¬ IsEvenV w := by
      obtain ⟨i, hi⟩ := adj_iff_flip.1 (mate_adj hM h)
      rw [hi]; exact CubeParity.even_flip i w
    by_cases h3 : IsEvenV w
    · simp only [rep, h, h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true,
        ite_false]
      exact mate_mate hM w
    · simp only [rep, h, h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true,
        ite_false]
  · rw [mate_hole h]

lemma redb_oth (hM : IsMatchingOf (Q n) M) (ω : V n → Bool × Bool) (v : V n) :
    redb M s Vh ω (oth M s Vh v) = redb M s Vh ω v := by
  unfold redb oth
  rw [tw_tw, rep_mate hM]

lemma outb_oth (hM : IsMatchingOf (Q n) M) (ω : V n → Bool × Bool) {v : V n} (h : Cov M (tw s Vh v)) :
    outb M s Vh ω (oth M s Vh v) = !outb M s Vh ω v := by
  unfold outb oth
  rw [tw_tw, rep_mate hM, even_of_adj (mate_adj hM h)]
  cases decide (IsEvenV (tw s Vh v)) <;> cases (ω (rep M (tw s Vh v))).1 <;> rfl

namespace Data

variable (d : Data M s J D Vh χ p)

include d

lemma hole_mem {v : V n} (h : ¬ Cov M v) : v ∈ D := (d.hD v).2 fun h' => h ⟨_, h'⟩

lemma core_fl (v : V n) : fl s v ∈ Core J D ↔ v ∈ Core J D := by
  rw [mem_Core, mem_Core]
  exact forall_congr' fun j => mem_Wreg_fl (d.dirs.vert _) v

lemma mate_vert {v : V n} (h : v ∉ D) : mate M v = fl s v :=
  mate_eq d.hM (by by_contra h'; exact h ((d.hD v).2 h'))

lemma cov_of_notMem {v : V n} (h : v ∉ D) : Cov M v := by
  by_contra h'; exact h (d.hole_mem h')

lemma mate_mem_D {v : V n} (h : v ∈ D) : mate M v ∈ D := by
  by_cases hc : Cov M v
  · by_contra h'
    have h1 := d.mate_vert h'
    rw [mate_mate d.hM] at h1
    refine (d.hD v).1 h ?_
    have h2 : fl s v = mate M v := by
      have := congrArg (fl s) h1
      rwa [fl_fl] at this
    rw [h2]; exact mate_mem hc
  · rwa [mate_hole hc]

lemma mate_mem_core {v : V n} (h : v ∈ Core J D) : mate M v ∈ Core J D := by
  by_cases hD : v ∈ D
  · exact subset_Core (d.mate_mem_D hD)
  · rw [d.mate_vert hD]; exact (d.core_fl v).2 h

lemma tw_mem_core {v : V n} (h : v ∈ Core J D) : tw s Vh v ∈ Core J D := by
  unfold tw
  split_ifs
  · exact (d.core_fl v).2 h
  · exact h

lemma cov_saturated {v : V n} (h : fl s v ∈ Vh) : Cov M v := by
  have := d.indep _ (d.hole _ h) s
  rwa [fl_fl] at this

lemma oth_isEnd {v : V n} (h : IsEnd s J D Vh v) : IsEnd s J D Vh (oth M s Vh v) := by
  refine ⟨d.tw_mem_core (d.mate_mem_core (d.tw_mem_core h.1)), fun h' => ?_⟩
  -- otherwise `mate (tw v)` is a hole, so `tw v` is that hole and `v` is saturated
  have h1 : fl s (oth M s Vh v) = mate M (tw s Vh v) := by
    have e := tw_tw (s := s) (Vh := Vh) (mate M (tw s Vh v))
    rw [show tw s Vh (mate M (tw s Vh v)) = oth M s Vh v from rfl] at e
    rw [← e]
    simp only [tw, h', or_true, ite_true]
  rw [h1] at h'
  have h2 : ¬ Cov M (tw s Vh v) := fun hc => d.hole _ h' (cov_mate hc)
  rw [mate_hole h2] at h'
  have h3 : tw s Vh (tw s Vh v) = fl s (tw s Vh v) := by
    conv_lhs => unfold tw
    rw [show (if v ∈ Vh ∨ fl s v ∈ Vh then fl s v else v) = tw s Vh v from rfl]
    simp only [h', true_or, ite_true]
  rw [tw_tw] at h3
  exact h.2 (by rw [h3, fl_fl]; exact h')

/-- A neighbour with the other value of `χ` is not concerned by the vertical edges added at `Vh`. -/
lemma tw_of_chi {q : V n} (h : χ q ≠ p) : tw s Vh q = q ∧ fl s q ∉ Vh := by
  have h1 : q ∉ Vh := fun h' => h (d.chi q h')
  have h2 : fl s q ∉ Vh := fun h' => h ((d.chi_s q).symm.trans (d.chi _ h'))
  exact ⟨by simp only [tw, h1, h2, or_self, ite_false], h2⟩

lemma isEnd_of_chi {q : V n} (h : χ q ≠ p) (hq : q ∈ Core J D) : IsEnd s J D Vh q :=
  ⟨hq, (d.tw_of_chi h).2⟩

end Data

/-! ## Available directions and colours -/

open Classical in
/-- Directions of the layer of `v` along a free edge to a vertex with the other value of `χ`. -/
noncomputable def Av (M : Finset (Sym2 (V n))) (s : Fin n) (J : Bool → Finset (Fin n)) (χ : V n → Bool)
    (p : Bool) (v : V n) : Finset (Fin n) :=
  (J (v s)).filter fun i => χ (fl i v) ≠ p ∧ s(v, fl i v) ∉ M

lemma mem_Av {v : V n} {i : Fin n} :
    i ∈ Av M s J χ p v ↔ i ∈ J (v s) ∧ χ (fl i v) ≠ p ∧ s(v, fl i v) ∉ M := by simp [Av]

lemma rep_inj (hM : IsMatchingOf (Q n) M) (v : V n) :
    Function.Injective fun i : Fin n => rep M (fl i v) := by
  intro i i' h
  have hpar : ∀ i, IsEvenV (fl i v) ↔ ¬ IsEvenV v := fun i => CubeParity.even_flip i v
  dsimp only at h
  by_cases hv : IsEvenV v
  · have h1 : ∀ i, ¬ IsEvenV (fl i v) := fun i h => (hpar i).1 h hv
    have h2 : ∀ i, Cov M (fl i v) → IsEvenV (mate M (fl i v)) := by
      intro i hc
      obtain ⟨m, hm⟩ := adj_iff_flip.1 (mate_adj hM hc)
      rw [hm, CubeParity.even_flip]; exact h1 i
    by_cases c : Cov M (fl i v) <;> by_cases c' : Cov M (fl i' v)
    · simp only [rep, c, c', h1, not_false_eq_true, and_self, ite_true] at h
      have := congrArg (mate M) h
      rw [mate_mate hM, mate_mate hM] at this
      exact flip_inj_left this
    · simp only [rep, c, c', h1, not_false_eq_true, and_self, ite_true, false_and, ite_false] at h
      exact absurd (h ▸ h2 i c) (h1 i')
    · simp only [rep, c, c', h1, not_false_eq_true, and_self, ite_true, false_and, ite_false] at h
      exact absurd (h.symm ▸ h2 i' c') (h1 i)
    · simp only [rep, c, c', false_and, ite_false] at h
      exact flip_inj_left h
  · have h1 : ∀ i, IsEvenV (fl i v) := fun i => (hpar i).2 hv
    simp only [rep, h1, not_true_eq_false, and_false, ite_false] at h
    exact flip_inj_left h

open Classical in
/-- **The colouring**: every vertex of the core has, among its available neighbours, many vertices that are
outside the core or are red `out` ends, and as many that are outside the core or are blue `in` ends. -/
theorem exists_colours (d : Data M s J D Vh χ p) {u₀ k : ℕ}
    (hu : ∀ v ∈ Core J D, u₀ ≤ (Av M s J χ p v).card)
    (hnum : ((2 * (Core J D).card : ℕ) : ℝ) * (7 / 8) ^ (u₀ - 2 * k) * 2 ^ (2 * k) < 1) :
    ∃ ω : V n → Bool × Bool, ∀ v ∈ Core J D, ∀ κ : Bool, 2 * k ≤ ((Av M s J χ p v).filter fun i =>
      fl i v ∉ Core J D ∨ (redb M s Vh ω (fl i v) = κ ∧ outb M s Vh ω (fl i v) = κ)).card := by
  set S : V n → Finset (Fin n) := fun v => (Av M s J χ p v).filter fun i => fl i v ∈ Core J D with hS
  set I : Finset (V n × Bool) := ((Core J D) ×ˢ univ).filter fun q => u₀ - 2 * k ≤ (S q.1).card with hI
  have hIc : I.card ≤ 2 * (Core J D).card := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  obtain ⟨ω, hω⟩ := exists_colouring I (fun q => (S q.1).image fun i => rep M (fl i q.1))
    (fun q => (decide (IsEvenV q.1) == !q.2, q.2)) (u₀ - 2 * k) (2 * k) (fun q hq => by
      rw [card_image_of_injective _ (rep_inj d.hM q.1)]
      exact (mem_filter.1 hq).2) (by
      refine lt_of_le_of_lt ?_ hnum
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      exact_mod_cast hIc)
  refine ⟨ω, fun v hv κ => ?_⟩
  by_cases hvI : u₀ - 2 * k ≤ (S v).card
  · refine (hω (v, κ) (mem_filter.2 ⟨mem_product.2 ⟨hv, mem_univ _⟩, hvI⟩)).trans ?_
    refine card_le_card_of_surjOn (fun i => rep M (fl i v)) ?_
    intro x hx
    obtain ⟨hx, hxω⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨hiA, hiT⟩ := mem_filter.1 hi
    refine ⟨i, mem_coe.2 (mem_filter.2 ⟨hiA, Or.inr ?_⟩), rfl⟩
    have h1 := (d.tw_of_chi (mem_Av.1 hiA).2.1).1
    dsimp only at hxω
    unfold redb outb
    rw [h1, hxω]
    refine ⟨rfl, ?_⟩
    rw [even_of_adj (adj_flip i v)]
    cases decide (IsEvenV v) <;> cases κ <;> rfl
  · have h1 := card_filter_add_card_filter_not (s := Av M s J χ p v) (fun i => fl i v ∈ Core J D)
    have h2 := hu v hv
    have h3 : (S v).card = ((Av M s J χ p v).filter fun i => fl i v ∈ Core J D).card := rfl
    have h4 : ((Av M s J χ p v).filter fun i => ¬ fl i v ∈ Core J D).card ≤ _ :=
      card_le_card (monotone_filter_right (Av M s J χ p v) (fun i _ (h : ¬ fl i v ∈ Core J D) =>
        (Or.inl h : fl i v ∉ Core J D ∨ (redb M s Vh ω (fl i v) = κ ∧ outb M s Vh ω (fl i v) = κ))))
    omega

open Classical in
/-- **The ranking of the pieces of colour `κ`.** -/
theorem exists_ranks (d : Data M s J D Vh χ p) {k : ℕ} {ω : V n → Bool × Bool}
    (hω : ∀ v ∈ Core J D, ∀ κ : Bool, 2 * k ≤ ((Av M s J χ p v).filter fun i =>
      fl i v ∉ Core J D ∨ (redb M s Vh ω (fl i v) = κ ∧ outb M s Vh ω (fl i v) = κ)).card)
    (hnum : 2 * Real.logb 2 (Core J D).card < k) (κ : Bool) :
    ∃ r : V n → ℕ, (∀ v, r (oth M s Vh v) = r v) ∧ ∀ v, IsEnd s J D Vh v → redb M s Vh ω v = κ →
      (¬ Cov M (tw s Vh v) ∨ outb M s Vh ω v = !κ) → k ≤ ((Av M s J χ p v).filter fun i =>
        fl i v ∉ Core J D ∨ (outb M s Vh ω (fl i v) = κ ∧ redb M s Vh ω (fl i v) = κ ∧
          r (fl i v) < r v)).card := by
  set E : Finset (V n) := (Core J D).filter fun v => IsEnd s J D Vh v ∧ redb M s Vh ω v = κ with hE
  have hmemE : ∀ v, v ∈ E ↔ IsEnd s J D Vh v ∧ redb M s Vh ω v = κ := fun v => by
    rw [hE, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
  set φ : V n → Finset (V n) → Prop := fun v L => ∀ t, (t = v ∨ t = oth M s Vh v) →
    (¬ Cov M (tw s Vh t) ∨ outb M s Vh ω t = !κ) → k ≤ ((Av M s J χ p t).filter fun i =>
      fl i t ∉ Core J D ∨ (outb M s Vh ω (fl i t) = κ ∧ fl i t ∈ L)).card with hφ
  have hEo : ∀ v ∈ E, oth M s Vh v ∈ E := fun v hv => by
    obtain ⟨h1, h2⟩ := (hmemE v).1 hv
    exact (hmemE _).2 ⟨d.oth_isEnd h1, (redb_oth d.hM ω v).trans h2⟩
  obtain ⟨r, h1, h2⟩ := exists_rank (oth M s Vh) (oth_oth d.hM) E φ
    (fun v L L' hL h t ht hc => (h t ht hc).trans (card_le_card fun i hi => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨h3, h4.imp_right fun h5 => ⟨h5.1, hL h5.2⟩⟩))
    (fun v L h t ht hc => h t (by
      rcases ht with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (oth_oth d.hM v)) hc)
    (fun S hSE hne hSo => by
      by_contra! hno
      -- half of the vertices of `S` have many neighbours in `S`
      set B := S.filter fun t => k ≤ (univ.filter fun i : Fin n => fl i t ∈ S).card with hB
      have hor : ∀ v ∈ S, v ∈ B ∨ oth M s Vh v ∈ B := by
        intro v hv
        have h3 := hno v hv
        simp only [hφ, not_forall] at h3
        obtain ⟨t, ht, hc, h4⟩ := h3
        have htS : t ∈ S := by
          rcases ht with rfl | rfl
          · exact hv
          · exact hSo v hv
        have htB : t ∈ B := by
          refine mem_filter.2 ⟨htS, ?_⟩
          have h5 := hω t ((hmemE t).1 (hSE htS)).1.1 κ
          have h6 : ((Av M s J χ p t).filter fun i => fl i t ∉ Core J D ∨
              (redb M s Vh ω (fl i t) = κ ∧ outb M s Vh ω (fl i t) = κ)) ⊆
              ((Av M s J χ p t).filter fun i => fl i t ∉ Core J D ∨
                (outb M s Vh ω (fl i t) = κ ∧ fl i t ∈ E \ S)) ∪
              (univ.filter fun i : Fin n => fl i t ∈ S) := by
            intro i hi
            obtain ⟨h7, h8⟩ := mem_filter.1 hi
            by_cases hiS : fl i t ∈ S
            · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hiS⟩)
            · refine mem_union_left _ (mem_filter.2 ⟨h7, ?_⟩)
              by_cases hiT : fl i t ∈ Core J D
              · have h9 := h8.resolve_left (not_not.2 hiT)
                exact Or.inr ⟨h9.2, mem_sdiff.2 ⟨(hmemE _).2
                  ⟨d.isEnd_of_chi (mem_Av.1 h7).2.1 hiT, h9.1⟩, hiS⟩⟩
              · exact Or.inl hiT
          have h7 := (card_le_card h6).trans (card_union_le _ _)
          omega
        rcases ht with rfl | rfl
        · exact Or.inl htB
        · exact Or.inr htB
      have hBS : B ⊆ S := filter_subset _ _
      have h3 : S.card ≤ 2 * B.card := by
        have h4 : S ⊆ B ∪ B.image (oth M s Vh) := by
          intro v hv
          rcases hor v hv with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_image.2 ⟨_, h, oth_oth d.hM v⟩)
        have := (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
        omega
      have h4 := sparse hBS fun v hv => (mem_filter.1 hv).2
      have hpos : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
      have h5 : (S.card : ℝ) ≤ 2 * B.card := by exact_mod_cast h3
      have h6 : S.card ≤ (Core J D).card := card_le_card (hSE.trans (filter_subset _ _))
      have h7 : Real.logb 2 S.card ≤ Real.logb 2 (Core J D).card :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast h6)
      have h8 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h9 : (k : ℝ) * S.card ≤ (2 * Real.logb 2 S.card) * S.card := by nlinarith
      have h10 := le_of_mul_le_mul_right h9 hpos
      linarith) hEo
  refine ⟨r, h1, fun v hv hκ hc => ?_⟩
  refine (h2 v ((hmemE v).2 ⟨hv, hκ⟩) v (Or.inl rfl) hc).trans (card_le_card fun i hi => ?_)
  obtain ⟨h3, h4⟩ := mem_filter.1 hi
  refine mem_filter.2 ⟨h3, h4.imp_right fun h5 => ?_⟩
  obtain ⟨h6, h7⟩ := mem_filter.1 h5.2
  exact ⟨h5.1, ((hmemE _).1 h6).2, h7⟩

/-! ## Copies and allowed edges -/

/-- Copies in the layer `j`. A vertex outside the core has the single copy `true`; an end has the copy
`out` or `in` given by the orientation, and both if it is a hole outside `Vh`. -/
def IsCopy (M : Finset (Sym2 (V n))) (s : Fin n) (J : Bool → Finset (Fin n)) (D Vh : Finset (V n))
    (ω : V n → Bool × Bool) (c : V n × Bool) : Prop :=
  (c.1 ∉ Core J D ∧ c.2 = true) ∨
    (IsEnd s J D Vh c.1 ∧ (¬ Cov M (tw s Vh c.1) ∨ c.2 = outb M s Vh ω c.1))

open Classical in
/-- The copies of the layer `j`. -/
noncomputable def Cset (M : Finset (Sym2 (V n))) (s : Fin n) (J : Bool → Finset (Fin n))
    (D Vh : Finset (V n)) (ω : V n → Bool × Bool) (j : Bool) : Finset (V n × Bool) :=
  ((Xreg s J D j) ×ˢ univ).filter (IsCopy M s J D Vh ω)

lemma mem_Cset {ω : V n → Bool × Bool} {j : Bool} {c : V n × Bool} :
    c ∈ Cset M s J D Vh ω j ↔ c.1 ∈ Xreg s J D j ∧ IsCopy M s J D Vh ω c := by simp [Cset]

/-- The allowed edges for the ranking `ρ`. -/
def Al (M : Finset (Sym2 (V n))) (J : Bool → Finset (Fin n)) (D : Finset (V n)) (ρ : V n → ℕ)
    (c c' : V n × Bool) : Prop :=
  (Q n).Adj c.1 c'.1 ∧ s(c.1, c'.1) ∉ M ∧ (c.1 ∉ Core J D ∨ c'.1 ∉ Core J D ∨
    (c.2 = true ∧ c'.2 = false ∧ ρ c'.1 < ρ c.1) ∨ (c.2 = false ∧ c'.2 = true ∧ ρ c.1 < ρ c'.1))

/-- **The matching problem of a layer.** -/
theorem layer (d : Data M s J D Vh χ p) {u₀ k τ : ℕ}
    (hu : ∀ v, u₀ ≤ (Av M s J χ p v).card) (hk : k ≤ u₀)
    (hnum1 : ((2 * (Core J D).card : ℕ) : ℝ) * (7 / 8) ^ (u₀ - 2 * k) * 2 ^ (2 * k) < 1)
    (hnum2 : 2 * Real.logb 2 (Core J D).card < k) (hτ : (Core J D).card ≤ τ) :
    ∃ (ω : V n → Bool × Bool) (ρ : V n → ℕ), (∀ v, ρ (oth M s Vh v) = ρ v) ∧ ∀ j,
      Layer (J j) (Xreg s J D j) (Core J D) (Cset M s J D Vh ω j) (Al M J D ρ) k (D.card * (n + 1)) τ := by
  classical
  obtain ⟨ω, hω⟩ := exists_colours d (fun v _ => hu v) hnum1
  obtain ⟨rr, hr1, hr2⟩ := exists_ranks d hω hnum2 true
  obtain ⟨rb, hb1, hb2⟩ := exists_ranks d hω hnum2 false
  obtain ⟨R, hR⟩ : ∃ R, ∀ v, rr v < R ∧ rb v < R := by
    refine ⟨univ.sup rr + univ.sup rb + 1, fun v => ?_⟩
    have h1 := le_sup (f := rr) (mem_univ v)
    have h2 := le_sup (f := rb) (mem_univ v)
    omega
  set ρ : V n → ℕ := fun v => if redb M s Vh ω v = true then R + (R - rr v) else rb v with hρ
  have hρr : ∀ v, redb M s Vh ω v = true → ρ v = R + (R - rr v) := fun v h => by simp only [hρ, h, ite_true]
  have hρb : ∀ v, redb M s Vh ω v = false → ρ v = rb v := fun v h => by
    simp only [hρ, h, Bool.false_eq_true, ite_false]
  refine ⟨ω, ρ, fun v => ?_, fun j => ?_⟩
  · simp only [hρ, redb_oth d.hM, hr1, hb1]
  refine ⟨fun i hi v hv => (Xreg_fl d.dirs hi v).2 hv, fun S hS hne hc => Xreg_conn d.dirs hS hne hc,
    exists_reps d.dirs D j, hτ, fun c hc => (mem_Cset.1 hc).1, fun v hv hT => ?_, ?_, fun c c' h => h.1,
    ?_, ?_⟩
  · refine ⟨mem_Cset.2 ⟨hv, Or.inl ⟨hT, rfl⟩⟩, fun h => ?_⟩
    rcases (mem_Cset.1 h).2 with h' | h'
    · exact absurd h'.2 (by simp)
    · exact hT h'.1.1
  · rintro c c' ⟨h1, h2, h3⟩
    refine ⟨h1.symm, by rwa [Sym2.eq_swap], ?_⟩
    tauto
  · intro v hv w hw hvT hwT hvw
    refine ⟨hvw, fun h => ?_, Or.inl hvT⟩
    dsimp only at h
    have h1 := d.mate_vert fun h' => hvT (subset_Core h')
    rw [mate_eq d.hM h] at h1
    have h2 := (mem_Xreg.1 hw).2
    rw [h1, fl_self, (mem_Xreg.1 hv).2] at h2
    cases j <;> simp at h2
  · rintro ⟨v, b⟩ hc
    obtain ⟨hvX, hcop⟩ := mem_Cset.1 hc
    dsimp only at hvX hcop ⊢
    have hvs : v s = j := (mem_Xreg.1 hvX).2
    -- an available neighbour with a suitable copy counts
    have key : ∀ (P : Fin n → Prop) [DecidablePred P], k ≤ ((Av M s J χ p v).filter P).card →
        (∀ i ∈ Av M s J χ p v, P i → ∃ b', IsCopy M s J D Vh ω (fl i v, b') ∧
          (v ∉ Core J D ∨ fl i v ∉ Core J D ∨ (b = true ∧ b' = false ∧ ρ (fl i v) < ρ v) ∨
            (b = false ∧ b' = true ∧ ρ v < ρ (fl i v)))) →
        k ≤ ((J j).filter fun i => ∃ b', (fl i v, b') ∈ Cset M s J D Vh ω j ∧
          Al M J D ρ (v, b) (fl i v, b')).card := by
      intro P _ h1 h2
      refine h1.trans (card_le_card fun i hi => ?_)
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      obtain ⟨b', h5, h6⟩ := h2 i h3 h4
      obtain ⟨h7, -, h8⟩ := mem_Av.1 h3
      rw [hvs] at h7
      exact mem_filter.2 ⟨h7, b', mem_Cset.2 ⟨(Xreg_fl d.dirs h7 v).2 hvX, h5⟩, adj_flip i v, h8, h6⟩
    have hcopy : ∀ i ∈ Av M s J χ p v, fl i v ∈ Core J D → ∀ b', b' = outb M s Vh ω (fl i v) →
        IsCopy M s J D Vh ω (fl i v, b') := fun i hi hT b' hb' =>
      Or.inr ⟨d.isEnd_of_chi (mem_Av.1 hi).2.1 hT, Or.inr hb'⟩
    rcases hcop with ⟨hvT, -⟩ | ⟨hend, hcop⟩
    · refine key (fun _ => True) (by simpa using hk.trans (hu v)) fun i hi _ => ?_
      by_cases hT : fl i v ∈ Core J D
      · exact ⟨_, hcopy i hi hT _ rfl, Or.inl hvT⟩
      · exact ⟨true, Or.inl ⟨hT, rfl⟩, Or.inl hvT⟩
    · cases hred : redb M s Vh ω v with
      | true =>
        cases b with
        | true =>
          refine key _ (le_trans (by omega) (hω v hend.1 false)) fun i hi h => ?_
          by_cases hT : fl i v ∈ Core J D
          · obtain ⟨h1, h2⟩ := h.resolve_left (not_not.2 hT)
            refine ⟨false, hcopy i hi hT _ h2.symm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))⟩
            rw [hρb _ h1, hρr _ hred]
            have := (hR (fl i v)).2
            omega
          · exact ⟨true, Or.inl ⟨hT, rfl⟩, Or.inr (Or.inl hT)⟩
        | false =>
          refine key _ (hr2 v hend hred (hcop.imp_right fun h => h.symm)) fun i hi h => ?_
          by_cases hT : fl i v ∈ Core J D
          · obtain ⟨h1, h2, h3⟩ := h.resolve_left (not_not.2 hT)
            refine ⟨true, hcopy i hi hT _ h1.symm, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))⟩
            rw [hρr _ h2, hρr _ hred]
            have := (hR v).1
            omega
          · exact ⟨true, Or.inl ⟨hT, rfl⟩, Or.inr (Or.inl hT)⟩
      | false =>
        cases b with
        | true =>
          refine key _ (hb2 v hend hred (hcop.imp_right fun h => h.symm)) fun i hi h => ?_
          by_cases hT : fl i v ∈ Core J D
          · obtain ⟨h1, h2, h3⟩ := h.resolve_left (not_not.2 hT)
            refine ⟨false, hcopy i hi hT _ h1.symm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))⟩
            rw [hρb _ h2, hρb _ hred]
            exact h3
          · exact ⟨true, Or.inl ⟨hT, rfl⟩, Or.inr (Or.inl hT)⟩
        | false =>
          refine key _ (le_trans (by omega) (hω v hend.1 true)) fun i hi h => ?_
          by_cases hT : fl i v ∈ Core J D
          · obtain ⟨h1, h2⟩ := h.resolve_left (not_not.2 hT)
            refine ⟨true, hcopy i hi hT _ h2.symm, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))⟩
            rw [hρr _ h1, hρb _ hred]
            have := (hR v).2
            omega
          · exact ⟨true, Or.inl ⟨hT, rfl⟩, Or.inr (Or.inl hT)⟩

end Pieces

end Combined.FewHoles
