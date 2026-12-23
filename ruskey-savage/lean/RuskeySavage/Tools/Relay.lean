module

public import RuskeySavage.Tools.RegionPoincare

@[expose] public section

/-!
# The Poincaré inequality by relays

Places `α` lie above a region, at most two per position. `RelayHyp` collects hypotheses (i), (ii), (iii)
of the article. The conclusion is `relay`, with the explicit exponent `C' = 2C + ρ₀ + 5` and the explicit
threshold `n ≥ 7`, `(2 l₀ + 1) 2n (n+1)^ρ₀ ≤ n^(ρ₀+2)`.

Two hypotheses of the article are not used by the proof, so they do not appear in `RelayHyp`: that every
edge of `H` lies above an edge of the cube, and that the members of `A x` lie above neighbors of `x`.

Steps of the proof (the article names them good pairs, degree at least two, degree one, back to places):
* `good_sum_le`: the good pairs, by paths and Cauchy-Schwarz;
* `star_sum_le`: reading a place on its representative;
* `dir_sum_le`: the part of degree one, by (iii);
* `relay_sum_le`, `relay`: the sum of the parts, and back to the places.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Paths and Cauchy-Schwarz -/

lemma sqDiff_nonneg (g : α → ℝ) (e : Sym2 α) : 0 ≤ sqDiff g e := by
  induction e using Sym2.ind with | h u v => exact sq_nonneg _

lemma walk_sq_le {G : SimpleGraph α} (g : α → ℝ) {u v : α} (w : G.Walk u v) :
    (g u - g v) ^ 2 ≤ w.length * (w.edges.map (sqDiff g)).sum := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    rw [Walk.length_cons, Walk.edges_cons, List.map_cons, List.sum_cons, sqDiff_mk]
    set S := (w.edges.map (sqDiff g)).sum
    have hS : 0 ≤ S := List.sum_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact sqDiff_nonneg g e
    push_cast
    set l : ℝ := (w.length : ℝ)
    have hl : 0 ≤ l := Nat.cast_nonneg _
    have e1 : g a - g c = (g a - g b) + (g b - g c) := by ring
    rw [e1]
    set x := g a - g b
    set y := g b - g c
    rcases hl.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at ih
      have hy : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ih (sq_nonneg _))
      rw [hy, ← h0]; nlinarith
    · have h1 : 0 ≤ l * (l * x ^ 2 + S - 2 * x * y) := by nlinarith [sq_nonneg (l * x - y)]
      have h2 : 0 ≤ l * x ^ 2 + S - 2 * x * y := nonneg_of_mul_nonneg_right h1 hpos
      nlinarith

lemma mem_support_of_mem_edges {G : SimpleGraph α} {u v : α} (w : G.Walk u v) {e : Sym2 α}
    (he : e ∈ w.edges) {x : α} (hx : x ∈ e) : x ∈ w.support := by
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact w.fst_mem_support_of_mem_edges he
    · exact w.snd_mem_support_of_mem_edges he

open Classical in
/-- Along a walk of `H` with at most `L` edges, all satisfying `P`. -/
lemma walk_bound {H : Finset (Sym2 α)} (g : α → ℝ) {u v : α} (w : (edgeGraph H).Walk u v) {L : ℕ}
    (hL : w.length ≤ L) {P : Sym2 α → Prop} (hP : ∀ e ∈ w.edges, P e) :
    (g u - g v) ^ 2 ≤ L * ∑ e ∈ H, if P e then sqDiff g e else 0 := by
  have h1 := walk_sq_le g w.bypass
  have hnd : w.bypass.edges.Nodup :=
    Walk.edges_nodup_of_support_nodup w.bypass_isPath.support_nodup
  rw [← List.sum_toFinset _ hnd] at h1
  have hlen : (w.bypass.length : ℝ) ≤ L := by
    exact_mod_cast w.length_bypass_le_length.trans hL
  refine h1.trans (mul_le_mul hlen ?_ (sum_nonneg fun _ _ => sqDiff_nonneg g _) (by positivity))
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => sqDiff_nonneg g _
  have he' := w.edges_bypass_subset_edges (List.mem_toFinset.1 he)
  refine mem_filter.2 ⟨?_, hP e he'⟩
  have := Walk.edges_subset_edgeSet _ he'
  rw [edgeGraph, edgeSet_fromEdgeSet] at this
  exact this.1

/-! ## Hypotheses -/

/-- Hypotheses (i), (ii), (iii) of the relay lemma. -/
structure RelayHyp (C : ℝ) (l₀ ρ₀ : ℕ) (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool)
    (pos : α → V n) (H : Finset (Sym2 α)) (A : V n → Finset α) : Prop where
  pos_mem : ∀ p, pos p ∈ region o j
  fiber : ∀ x, (univ.filter fun p => pos p = x).card ≤ 2
  nonempty : ∀ x ∈ region o j, (A x).Nonempty
  star : ∀ p, ∀ q ∈ A (pos p), s(p, q) ∈ H
  path : ∀ x ∈ region o j, ∀ p ∈ A x, ∀ q ∈ A x, ∃ w : (edgeGraph H).Walk p q, w.length ≤ l₀ ∧
    ∀ r ∈ w.support, hammingDist x (pos r) ≤ ρ₀
  good : ∀ x ∈ region o j, ∀ i, GoodPair M o i x → ∃ p ∈ A x, ∃ q ∈ A (fl i x), s(p, q) ∈ H
  dir : ∀ i ∈ hdirs o, (n : ℝ) ^ (-C) * (2 : ℝ) ^ (hdirs o).card ≤
    (univ.filter fun x : V n => x ∈ region o j ∧ x i = false ∧
      ∃ p q, pos p = x ∧ pos q = fl i x ∧ s(p, q) ∈ H).card

/-- Unweighted energy over the edges of `H`. -/
def edgeSum (H : Finset (Sym2 α)) (g : α → ℝ) : ℝ := ∑ e ∈ H, sqDiff g e

lemma edgeSum_nonneg (H : Finset (Sym2 α)) (g : α → ℝ) : 0 ≤ edgeSum H g :=
  sum_nonneg fun _ _ => sqDiff_nonneg g _

variable {C : ℝ} {l₀ ρ₀ : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
  {pos : α → V n} {H : Finset (Sym2 α)} {A : V n → Finset α}

/-- A choice of `r(x) ∈ A x`. -/
lemma RelayHyp.exists_rep (h : RelayHyp C l₀ ρ₀ M o j pos H A) :
    ∃ r : V n → α, ∀ x ∈ region o j, r x ∈ A x := by
  classical
  have hne : (region o j).Nonempty := by
    rw [← card_pos, card_region]; unfold regSize; positivity
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p₀, -⟩ := h.nonempty x₀ hx₀
  refine ⟨fun x => if hx : x ∈ region o j then (h.nonempty x hx).choose else p₀, fun x hx => ?_⟩
  simp only [dif_pos hx]
  exact (h.nonempty x hx).choose_spec

/-! ## Good pairs -/

/-- An edge `e` of `H` is close to the pair `{x, x^i}`. -/
def Near (ρ₀ : ℕ) (pos : α → V n) (i : Fin n) (x : V n) (e : Sym2 α) : Prop :=
  ∃ p ∈ e, hammingDist x (pos p) ≤ ρ₀ ∨ hammingDist (fl i x) (pos p) ≤ ρ₀

open Classical in
/-- For a good pair, `ĝ(x) - ĝ(x^i)` is read on a simple path of `H` with at most `2 l₀ + 1` edges, all
close to the pair. -/
lemma good_pair_le (h : RelayHyp C l₀ ρ₀ M o j pos H A) {r : V n → α}
    (hr : ∀ x ∈ region o j, r x ∈ A x) (g : α → ℝ) {i : Fin n} {x : V n} (hx : x ∈ region o j)
    (hg : GoodPair M o i x) :
    (g (r x) - g (r (fl i x))) ^ 2 ≤
      (2 * l₀ + 1) * ∑ e ∈ H, if Near ρ₀ pos i x e then sqDiff g e else 0 := by
  have hx' : fl i x ∈ region o j := (fl_mem_region hg.1).2 hx
  obtain ⟨p, hp, q, hq, hpq⟩ := h.good x hx i hg
  obtain ⟨w₁, hl₁, hw₁⟩ := h.path x hx _ (hr x hx) p hp
  obtain ⟨w₂, hl₂, hw₂⟩ := h.path _ hx' q hq _ (hr _ hx')
  have near₁ : ∀ e ∈ w₁.edges, Near ρ₀ pos i x e := fun e he => by
    induction e using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left _ _, Or.inl (hw₁ a
        (mem_support_of_mem_edges w₁ he (Sym2.mem_mk_left _ _)))⟩
  have near₂ : ∀ e ∈ w₂.edges, Near ρ₀ pos i x e := fun e he => by
    induction e using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left _ _, Or.inr (hw₂ a
        (mem_support_of_mem_edges w₂ he (Sym2.mem_mk_left _ _)))⟩
  have hcast : (2 * (l₀ : ℝ) + 1) = ((2 * l₀ + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  by_cases hpq' : p = q
  · -- the middle edge is a loop: no step is needed
    subst hpq'
    refine walk_bound g (w₁.append w₂) (by rw [Walk.length_append]; omega) fun e he => ?_
    rw [Walk.edges_append, List.mem_append] at he
    exact he.elim (near₁ e) (near₂ e)
  · have hadj : (edgeGraph H).Adj p q := by
      rw [edgeGraph, fromEdgeSet_adj]; exact ⟨hpq, hpq'⟩
    refine walk_bound g (w₁.append (Walk.cons hadj w₂))
      (by rw [Walk.length_append, Walk.length_cons]; omega) fun e he => ?_
    rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact near₁ e he
    · exact ⟨p, Sym2.mem_mk_left _ _, Or.inl (hw₁ p w₁.end_mem_support)⟩
    · exact near₂ e he

open Classical in
/-- An edge is close to at most `4 (n+1)^ρ₀` pairs of a given direction, counted with their ends. -/
lemma card_near_le (i : Fin n) (e : Sym2 α) :
    (univ.filter fun x => Near ρ₀ pos i x e).card ≤ 4 * (n + 1) ^ ρ₀ := by
  induction e using Sym2.ind with
  | h a b =>
    let B : V n → Finset (V n) := fun c => univ.filter fun x => hammingDist c x ≤ ρ₀
    have hB : ∀ c, (B c).card ≤ (n + 1) ^ ρ₀ := fun c => RuskeySavage.card_ball_le c ρ₀
    have hsub : (univ.filter fun x => Near ρ₀ pos i x s(a, b)) ⊆
        (B (pos a) ∪ (B (pos a)).image (fl i)) ∪ (B (pos b) ∪ (B (pos b)).image (fl i)) := by
      intro x hx
      obtain ⟨p, hp, hd⟩ := (mem_filter.1 hx).2
      have key : ∀ c, (hammingDist x c ≤ ρ₀ ∨ hammingDist (fl i x) c ≤ ρ₀) →
          x ∈ B c ∪ (B c).image (fl i) := by
        intro c hc
        rcases hc with hc | hc
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by rwa [hammingDist_comm]⟩)
        · exact mem_union_right _ (mem_image.2 ⟨fl i x, mem_filter.2 ⟨mem_univ _, by
            rwa [hammingDist_comm]⟩, fl_fl i x⟩)
      rcases Sym2.mem_iff.1 hp with rfl | rfl
      · exact mem_union_left _ (key _ hd)
      · exact mem_union_right _ (key _ hd)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (B (pos a)) ((B (pos a)).image (fl i))
    have h3 := card_union_le (B (pos b)) ((B (pos b)).image (fl i))
    have h4 : ((B (pos a)).image (fl i)).card ≤ _ := card_image_le
    have h5 : ((B (pos b)).image (fl i)).card ≤ _ := card_image_le
    have h6 := hB (pos a)
    have h7 := hB (pos b)
    omega

open Classical in
/-- **The estimate on good pairs** (each pair counted twice). -/
lemma good_sum_le (h : RelayHyp C l₀ ρ₀ M o j pos H A)
    (hn : (2 * l₀ + 1) * (2 * n) * (n + 1) ^ ρ₀ ≤ n ^ (ρ₀ + 2)) {r : V n → α}
    (hr : ∀ x ∈ region o j, r x ∈ A x) (g : α → ℝ) :
    ∑ i ∈ hdirs o, ∑ x ∈ region o j,
        (if ¬ GoodPair M o i x then 0 else (g (r x) - g (r (fl i x))) ^ 2) ≤
      2 * (n : ℝ) ^ (ρ₀ + 2) * edgeSum H g := by
  have h1 : ∀ i ∈ hdirs o, ∑ x ∈ region o j,
      (if ¬ GoodPair M o i x then 0 else (g (r x) - g (r (fl i x))) ^ 2) ≤
        (2 * l₀ + 1) * ((4 * (n + 1) ^ ρ₀) * edgeSum H g) := by
    intro i _
    calc _ ≤ ∑ x ∈ region o j,
          (2 * l₀ + 1) * ∑ e ∈ H, (if Near ρ₀ pos i x e then sqDiff g e else 0) :=
        sum_le_sum fun x hx => by
          by_cases hg : GoodPair M o i x
          · rw [if_neg (not_not.2 hg)]; exact good_pair_le h hr g hx hg
          · rw [if_pos hg]
            exact mul_nonneg (by positivity) (sum_nonneg fun e _ => by
              split_ifs <;> [exact sqDiff_nonneg g e; exact le_rfl])
      _ = (2 * l₀ + 1) * ∑ e ∈ H, ∑ x ∈ region o j,
          (if Near ρ₀ pos i x e then sqDiff g e else 0) := by rw [← mul_sum, sum_comm]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold edgeSum
        rw [mul_sum]
        refine sum_le_sum fun e _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sqDiff_nonneg g e)
        have := (card_le_card (filter_subset_filter (fun x => Near ρ₀ pos i x e)
          (subset_univ (region o j)))).trans (card_near_le (ρ₀ := ρ₀) (pos := pos) i e)
        exact_mod_cast this
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hd : ((hdirs o).card : ℝ) ≤ n := by exact_mod_cast card_hdirs_le o
  have hn' : (2 * (l₀ : ℝ) + 1) * (2 * n) * (n + 1) ^ ρ₀ ≤ (n : ℝ) ^ (ρ₀ + 2) := by
    exact_mod_cast hn
  have hE := edgeSum_nonneg H g
  calc ((hdirs o).card : ℝ) * ((2 * l₀ + 1) * ((4 * (n + 1) ^ ρ₀) * edgeSum H g))
      ≤ n * ((2 * l₀ + 1) * ((4 * (n + 1) ^ ρ₀) * edgeSum H g)) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
    _ = 2 * ((2 * (l₀ : ℝ) + 1) * (2 * n) * (n + 1) ^ ρ₀) * edgeSum H g := by ring
    _ ≤ _ := by gcongr

/-! ## Reading a place on its representative -/

/-- `∑_p (g_p - ĝ(pos p))²` is at most twice the energy of `H`. -/
lemma star_sum_le (h : RelayHyp C l₀ ρ₀ M o j pos H A) {r : V n → α}
    (hr : ∀ x ∈ region o j, r x ∈ A x) (g : α → ℝ) :
    ∑ p, (g p - g (r (pos p))) ^ 2 ≤ 2 * edgeSum H g := by
  classical
  have hmem : ∀ p, s(p, r (pos p)) ∈ H := fun p => h.star p _ (hr _ (h.pos_mem p))
  calc ∑ p, (g p - g (r (pos p))) ^ 2
      ≤ ∑ p, ∑ e ∈ H, (if p ∈ e then sqDiff g e else 0) := sum_le_sum fun p _ => by
        have := single_le_sum (f := fun e => if p ∈ e then sqDiff g e else 0)
          (fun e _ => by split_ifs <;> [exact sqDiff_nonneg g e; exact le_rfl]) (hmem p)
        simpa using this
    _ = ∑ e ∈ H, ∑ p, (if p ∈ e then sqDiff g e else 0) := sum_comm
    _ ≤ ∑ e ∈ H, 2 * sqDiff g e := sum_le_sum fun e _ => by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sqDiff_nonneg g e)
        have : (univ.filter fun p => p ∈ e).card ≤ 2 := by
          induction e using Sym2.ind with
          | h a b =>
            refine (card_le_card (t := {a, b}) fun p hp => ?_).trans card_le_two
            simpa using (mem_filter.1 hp).2
        exact_mod_cast this
    _ = 2 * edgeSum H g := by rw [edgeSum, mul_sum]

/-! ## Degree one -/

/-- The positions counted in hypothesis (iii). -/
noncomputable def dirSet (o : Option (Fin n)) (j : Bool) (pos : α → V n) (H : Finset (Sym2 α))
    (i : Fin n) : Finset (V n) := by
  classical exact univ.filter fun x : V n => x ∈ region o j ∧ x i = false ∧
    ∃ p q, pos p = x ∧ pos q = fl i x ∧ s(p, q) ∈ H

/-- `∑ (ĝ(x) - ĝ(x^i))²` over the pairs of (iii) in direction `i`. -/
lemma dir_sum_le (h : RelayHyp C l₀ ρ₀ M o j pos H A) {r : V n → α}
    (hr : ∀ x ∈ region o j, r x ∈ A x) (g : α → ℝ) {i : Fin n} (hi : i ∈ hdirs o) :
    ∑ x ∈ dirSet o j pos H i, (g (r x) - g (r (fl i x))) ^ 2 ≤ 15 * edgeSum H g := by
  classical
  have hP : ∀ x ∈ dirSet o j pos H i, x ∈ region o j ∧ x i = false ∧
      ∃ p q, pos p = x ∧ pos q = fl i x ∧ s(p, q) ∈ H := fun x hx => (mem_filter.1 hx).2
  let F : α → ℝ := fun p => (g p - g (r (pos p))) ^ 2
  let Φ : V n → ℝ := fun y => ∑ p ∈ univ.filter (fun p => pos p = y), F p
  have hF : ∀ p, 0 ≤ F p := fun p => sq_nonneg _
  have hΦ : ∀ y, 0 ≤ Φ y := fun y => sum_nonneg fun p _ => hF p
  have hΦsum : ∑ y ∈ region o j, Φ y = ∑ p, F p :=
    sum_fiberwise_of_maps_to (fun p _ => h.pos_mem p) F
  have hle : ∀ p, F p ≤ Φ (pos p) := fun p =>
    single_le_sum (f := F) (fun q _ => hF q) (mem_filter.2 ⟨mem_univ p, rfl⟩)
  have : Nonempty α := ⟨r fun _ => false⟩
  choose! p q hp hq hpq using fun x hx => (hP x hx).2.2
  have hsub : dirSet o j pos H i ⊆ region o j := fun x hx => (hP x hx).1
  have h1 : ∑ x ∈ dirSet o j pos H i, sqDiff g s(p x, q x) ≤ edgeSum H g := by
    have hinj : Set.InjOn (fun x => s(p x, q x)) (dirSet o j pos H i : Set (V n)) := by
      intro x hx y hy hxy
      rcases Sym2.eq_iff.1 hxy with ⟨e1, -⟩ | ⟨e1, -⟩
      · rw [← hp x hx, ← hp y hy, e1]
      · exfalso
        have e2 : x = fl i y := by rw [← hp x hx, ← hq y hy, e1]
        have e3 := (hP x hx).2.1
        rw [e2, fl_same, (hP y hy).2.1] at e3
        simp at e3
    rw [← sum_image (f := sqDiff g) hinj]
    exact sum_le_sum_of_subset_of_nonneg (fun e he => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he; exact hpq x hx) fun e _ _ => sqDiff_nonneg g e
  have h2 : ∑ x ∈ dirSet o j pos H i, (Φ x + Φ (fl i x)) ≤ 2 * ∑ p, F p := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => add_nonneg (hΦ _) (hΦ _)).trans ?_
    rw [sum_add_distrib, sum_region_fl hi j Φ, hΦsum]
    linarith
  have h3 := star_sum_le h hr g
  have h4 : ∀ x ∈ dirSet o j pos H i, (g (r x) - g (r (fl i x))) ^ 2 ≤
      3 * ((Φ x + Φ (fl i x)) + sqDiff g s(p x, q x)) := by
    intro x hx
    have a1 := hle (p x)
    have a2 := hle (q x)
    rw [hp x hx] at a1
    rw [hq x hx] at a2
    have b1 : F (p x) = (g (p x) - g (r x)) ^ 2 := by simp only [F, hp x hx]
    have b2 : F (q x) = (g (q x) - g (r (fl i x))) ^ 2 := by simp only [F, hq x hx]
    rw [b1] at a1
    rw [b2] at a2
    rw [sqDiff_mk]
    nlinarith [sq_nonneg ((g (r x) - g (p x)) - (g (p x) - g (q x))),
      sq_nonneg ((g (p x) - g (q x)) - (g (q x) - g (r (fl i x)))),
      sq_nonneg ((g (r x) - g (p x)) - (g (q x) - g (r (fl i x))))]
  have h5 := sum_le_sum h4
  rw [← mul_sum, sum_add_distrib] at h5
  change ∑ p, F p ≤ _ at h3
  linarith

/-! ## Conclusion -/

/-- Numerical end of the proof of the relay lemma. -/
lemma relay_numeric {x K N S G : ℝ} (hx : 7 ≤ x) (hK : 1 ≤ K) (hN : x ^ 3 ≤ N) (hS : 0 ≤ S)
    (hG : 2 * G ≤ N * S) :
    4 * S + 4 * (x * (K * (30 * S + 8 * G) / 4) + G) ≤ K * (N * x ^ 3) * S := by
  have hx3 : 49 * x ≤ x ^ 3 := by nlinarith [mul_self_nonneg (x - 7)]
  have hN343 : (343 : ℝ) ≤ N := by linarith
  have hNS : 343 * S ≤ N * S := mul_le_mul_of_nonneg_right hN343 hS
  have hNS0 : 0 ≤ N * S := by linarith
  have t2 : K * (30 * S + 8 * G) ≤ K * (5 * (N * S)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have t3 : x * (K * (30 * S + 8 * G)) ≤ x * (K * (5 * (N * S))) :=
    mul_le_mul_of_nonneg_left t2 (by linarith)
  have hKNS : N * S ≤ K * (N * S) := le_mul_of_one_le_left hNS0 hK
  have t5 : K * (N * S) ≤ x * (K * (N * S)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have t6 : 49 * x * (K * (N * S)) ≤ x ^ 3 * (K * (N * S)) :=
    mul_le_mul_of_nonneg_right hx3 (by linarith)
  have e1 : K * (N * x ^ 3) * S = x ^ 3 * (K * (N * S)) := by ring
  have t7 : 0 ≤ x * (K * (N * S)) := by linarith
  rw [e1]
  linarith

/-- The bound in terms of the unweighted energy of `H`. -/
theorem relay_sum_le (h : RelayHyp C l₀ ρ₀ M o j pos H A) (hM : ∀ v, deg M v ≤ 1) (hC : 0 ≤ C)
    (hρ : 1 ≤ ρ₀) (hn7 : 7 ≤ n) (hn : (2 * l₀ + 1) * (2 * n) * (n + 1) ^ ρ₀ ≤ n ^ (ρ₀ + 2))
    (g : α → ℝ) : ∃ c : ℝ,
    ∑ p, (g p - c) ^ 2 ≤ (n : ℝ) ^ C * (n : ℝ) ^ (ρ₀ + 5) * edgeSum H g := by
  classical
  obtain ⟨r, hr⟩ := h.exists_rep
  set S := edgeSum H g with hS
  have hS0 : 0 ≤ S := edgeSum_nonneg H g
  set K : ℝ := (n : ℝ) ^ C with hK
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn7' : (7 : ℝ) ≤ n := by exact_mod_cast hn7
  have hK1 : 1 ≤ K := Real.one_le_rpow hn1 hC
  have hKinv : (n : ℝ) ^ (-C) = K⁻¹ := Real.rpow_neg (by linarith) C
  set c := regMean o j fun x => g (r x) with hc
  let f : V n → ℝ := fun x => g (r x) - c
  have hf0 : ∑ x ∈ region o j, f x = 0 := sum_sub_regMean o j _
  obtain ⟨a, g₂, hrep, hnorm, hg₂, -⟩ := degree_split o j f hf0
  -- degree at least two
  have hgood := good_sum_le h hn hr g
  have hcube := cubeE_le_good o j (fun i x => ¬ GoodPair M o i x)
    (fun i _ x => not_congr ⟨fun hg => by simpa only [fl_fl] using hg.symm, fun hg => hg.symm⟩)
    (fun x i hi i' hi' h1 h2 => not_goodPair_unique hM hi hi' h1 h2) f
  have hsame : ∀ i x, f x - f (fl i x) = g (r x) - g (r (fl i x)) := fun i x => by
    simp only [f]; ring
  simp only [hsame] at hcube
  set N : ℝ := (n : ℝ) ^ (ρ₀ + 2) with hN
  have hN0 : 0 ≤ N := by positivity
  set G := ∑ x ∈ region o j, g₂ x ^ 2 with hG
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  have hGle : 2 * G ≤ N * S := by linarith
  -- degree one
  have hd : ∀ i ∈ hdirs o, ∀ x, f x - f (fl i x) = 2 * a i * sg i x + (g₂ x - g₂ (fl i x)) := by
    intro i hi x
    rw [hrep x, hrep (fl i x)]
    have : ∑ k ∈ hdirs o, a k * sg k x - ∑ k ∈ hdirs o, a k * sg k (fl i x) = 2 * a i * sg i x := by
      rw [← sum_sub_distrib, sum_eq_single_of_mem i hi fun k _ hk => by
        rw [sg_fl_other hk, sub_self], sg_fl_same]
      ring
    linarith
  have hone : ∀ i ∈ hdirs o, regSize o * a i ^ 2 ≤ K * (30 * S + 8 * G) / 4 := by
    intro i hi
    have h1 : ∑ x ∈ dirSet o j pos H i, 4 * a i ^ 2 ≤ ∑ x ∈ dirSet o j pos H i,
        (2 * (g (r x) - g (r (fl i x))) ^ 2 + 4 * (g₂ x ^ 2 + g₂ (fl i x) ^ 2)) := by
      refine sum_le_sum fun x _ => ?_
      have h3 := hd i hi x
      rw [hsame] at h3
      have h4 : 4 * a i ^ 2 = ((g (r x) - g (r (fl i x))) - (g₂ x - g₂ (fl i x))) ^ 2 := by
        rw [h3]
        have := sg_sq i x
        linear_combination (-4 * a i ^ 2) * this
      rw [h4]
      nlinarith [sq_nonneg ((g (r x) - g (r (fl i x))) + (g₂ x - g₂ (fl i x))),
        sq_nonneg (g₂ x + g₂ (fl i x))]
    have h2 : ∑ x ∈ dirSet o j pos H i, (g₂ x ^ 2 + g₂ (fl i x) ^ 2) ≤ 2 * G := by
      have hsub : dirSet o j pos H i ⊆ region o j := fun x hx => (mem_filter.1 hx).2.1
      refine (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by positivity).trans ?_
      rw [sum_add_distrib, sum_region_fl hi j fun x => g₂ x ^ 2]
      linarith
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    have h3 := dir_sum_le h hr g hi
    have h4 : K⁻¹ * (regSize o : ℝ) ≤ (dirSet o j pos H i).card := by
      have := h.dir i hi
      rw [hKinv] at this
      unfold regSize dirSet
      push_cast
      convert this
    have h5 : K⁻¹ * (regSize o : ℝ) * (4 * a i ^ 2) ≤ 30 * S + 8 * G :=
      (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith)
    have hKpos : 0 < K := by linarith
    have h6 : (regSize o : ℝ) * a i ^ 2 = K * (K⁻¹ * (regSize o : ℝ) * (4 * a i ^ 2)) / 4 := by
      field_simp
    rw [h6]
    have := mul_le_mul_of_nonneg_left h5 hKpos.le
    linarith
  have hdeg1 : regSize o * ∑ i ∈ hdirs o, a i ^ 2 ≤ n * (K * (30 * S + 8 * G) / 4) := by
    rw [mul_sum]
    refine (sum_le_sum hone).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_hdirs_le o) ?_
    have : 0 ≤ K := by linarith
    positivity
  -- back to the places
  refine ⟨c, ?_⟩
  have hstar := star_sum_le h hr g
  have hback : ∑ p, f (pos p) ^ 2 ≤ 2 * ∑ x ∈ region o j, f x ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := pos) (fun p _ => h.pos_mem p), mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.fiber x) (sq_nonneg _)
  have hfin : ∑ p, (g p - c) ^ 2 ≤
      2 * ∑ p, (g p - g (r (pos p))) ^ 2 + 2 * ∑ p, f (pos p) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    simp only [f]
    nlinarith [sq_nonneg ((g p - g (r (pos p))) - (g (r (pos p)) - c))]
  rw [hnorm] at hback
  have hNge : (n : ℝ) ^ 3 ≤ N := pow_le_pow_right₀ hn1 (by omega)
  have hNe : (n : ℝ) ^ (ρ₀ + 5) = N * (n : ℝ) ^ 3 := by rw [hN]; ring
  rw [hNe]
  exact (show _ ≤ 4 * S + 4 * (n * (K * (30 * S + 8 * G) / 4) + G) by linarith).trans
    (relay_numeric hn7' hK1 hNge hS0 hGle)

/-- The unweighted mean minimizes `∑ (g - c)²`. -/
lemma sum_sq_mean_le {β : Type*} [Fintype β] (g : β → ℝ) (c : ℝ) :
    ∑ p, (g p - (∑ q, g q) / Fintype.card β) ^ 2 ≤ ∑ p, (g p - c) ^ 2 := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp
  · set m := (∑ q, g q) / Fintype.card β with hm
    have hcard : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
    have h0 : ∑ p, (g p - m) = 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm, mul_div_cancel₀ _ hcard.ne',
        sub_self]
    have h1 : ∀ p, (g p - c) ^ 2 = (g p - m) ^ 2 + 2 * (m - c) * (g p - m) + (m - c) ^ 2 :=
      fun p => by ring
    simp only [h1, sum_add_distrib, ← mul_sum, h0]
    have : 0 ≤ ∑ _p : β, (m - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith

/-- `edgeSum H g ≤ n^C E_Ω(g)` when `Ω ≥ n^{-C}` on `H`. -/
lemma edgeSum_le (hn1 : 1 ≤ n) {Ω : Sym2 α → ℝ} (hΩ : ∀ e, 0 ≤ Ω e)
    (hlow : ∀ e ∈ H, (n : ℝ) ^ (-C) ≤ Ω e) (g : α → ℝ) :
    edgeSum H g ≤ (n : ℝ) ^ C * energy Ω g := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  unfold edgeSum energy
  rw [mul_sum]
  refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    fun e _ _ => mul_nonneg (Real.rpow_nonneg hn0.le _) (mul_nonneg (hΩ e) (sqDiff_nonneg g e)))
  have h1 : 1 ≤ (n : ℝ) ^ C * Ω e := by
    calc (1 : ℝ) = (n : ℝ) ^ C * (n : ℝ) ^ (-C) := by
          rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow e he) (Real.rpow_nonneg hn0.le _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sqDiff_nonneg g e) h1

/-- **The relay lemma** (Poincaré inequality by relays), with `C' = 2C + ρ₀ + 5`. -/
theorem relay (h : RelayHyp C l₀ ρ₀ M o j pos H A) (hM : ∀ v, deg M v ≤ 1) (hC : 0 ≤ C)
    (hρ : 1 ≤ ρ₀) (hn7 : 7 ≤ n) (hn : (2 * l₀ + 1) * (2 * n) * (n + 1) ^ ρ₀ ≤ n ^ (ρ₀ + 2))
    {Ω : Sym2 α → ℝ} (hΩ : ∀ e, 0 ≤ Ω e) (hlow : ∀ e ∈ H, (n : ℝ) ^ (-C) ≤ Ω e) (g : α → ℝ) :
    ∑ p, (g p - (∑ q, g q) / Fintype.card α) ^ 2 ≤
      (n : ℝ) ^ (2 * C + ρ₀ + 5) * energy Ω g := by
  obtain ⟨c, hc⟩ := relay_sum_le h hM hC hρ hn7 hn g
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := edgeSum_le (H := H) (by omega : 1 ≤ n) hΩ hlow g
  have e1 : (n : ℝ) ^ (2 * C + ρ₀ + 5) = (n : ℝ) ^ C * (n : ℝ) ^ (ρ₀ + 5) * (n : ℝ) ^ C := by
    rw [← Real.rpow_natCast (n : ℝ) (ρ₀ + 5), ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    congr 1; push_cast; ring
  rw [e1, mul_assoc]
  exact ((sum_sq_mean_le g c).trans hc).trans (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (Real.rpow_nonneg hn0.le _) (by positivity)))

end Combined.Proofs
