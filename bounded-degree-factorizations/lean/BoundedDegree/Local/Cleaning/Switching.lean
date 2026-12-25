module

public import BoundedDegree.Local.Plan

@[expose] public section

/-!
# Four-vertex switchings of regular graphs and inclusion probabilities (Lemma II.7(a))

The law is given by nonnegative weights which a switching changes by a factor at most `kap`;
`kap = 1` is the uniform law (cleaning), `kap = 2` the tilted laws (pattern counts).
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- Neighbours as a finset. -/
def nb (G : SimpleGraph (Fin N)) (v : Fin N) : Finset (Fin N) := univ.filter (G.Adj v)

lemma mem_nb {G : SimpleGraph (Fin N)} {v w : Fin N} : w ∈ nb G v ↔ G.Adj v w := by simp [nb]

lemma isRegular_iff_nb {G : SimpleGraph (Fin N)} : IsRegular G k ↔ ∀ v, (nb G v).card = k := by
  have : ∀ v, (G.neighborSet v).ncard = (nb G v).card := by
    intro v
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp [nb]
  exact forall_congr' fun v => by rw [this]

/-- Replace the edges `xy`, `x'y'` by `xy'`, `x'y`. -/
def sw (G : SimpleGraph (Fin N)) (x y x' y' : Fin N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet
    ((G.edgeSet \ {s(x, y), s(x', y')}) ∪ {s(x, y'), s(x', y)})

lemma sw_adj (G : SimpleGraph (Fin N)) (x y x' y' u v : Fin N) :
    (sw G x y x' y').Adj u v ↔
      ((G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(x', y')) ∨ s(u, v) = s(x, y') ∨ s(u, v) = s(x', y)) ∧ u ≠ v := by
  simp only [sw, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- The four vertices are distinct and the switching is possible. -/
structure Swable (G : SimpleGraph (Fin N)) (x y x' y' : Fin N) : Prop where
  xx : x ≠ x'
  xy' : x ≠ y'
  yx' : y ≠ x'
  yy : y ≠ y'
  a1 : G.Adj x y
  a2 : G.Adj x' y'
  n1 : ¬G.Adj x y'
  n2 : ¬G.Adj x' y

variable {G : SimpleGraph (Fin N)} {x y x' y' : Fin N}

lemma Swable.xy (h : Swable G x y x' y') : x ≠ y := h.a1.ne
lemma Swable.x'y' (h : Swable G x y x' y') : x' ≠ y' := h.a2.ne

lemma Swable.back (h : Swable G x y x' y') : Swable (sw G x y x' y') x y' x' y := by
  have h1 := h.xx; have h2 := h.xy'; have h3 := h.yx'; have h4 := h.yy
  have h5 := h.xy; have h6 := h.x'y'
  refine ⟨h1, h5, h6.symm, h4.symm, ?_, ?_, ?_, ?_⟩
  · rw [sw_adj]; exact ⟨Or.inr (Or.inl rfl), h2⟩
  · rw [sw_adj]; exact ⟨Or.inr (Or.inr rfl), h3.symm⟩
  · rw [sw_adj]
    rintro ⟨(⟨-, c, -⟩ | c | c), -⟩
    · exact c rfl
    · rcases Sym2.eq_iff.1 c with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h4 h, h2 h]
    · rcases Sym2.eq_iff.1 c with ⟨h, -⟩ | ⟨h, -⟩
      exacts [h1 h, h5 h]
  · rw [sw_adj]
    rintro ⟨(⟨-, -, c⟩ | c | c), -⟩
    · exact c rfl
    · rcases Sym2.eq_iff.1 c with ⟨h, -⟩ | ⟨h, -⟩
      exacts [h1 h.symm, h6 h]
    · rcases Sym2.eq_iff.1 c with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h4 h.symm, h3 h.symm]

lemma sw_sw (h : Swable G x y x' y') : sw (sw G x y x' y') x y' x' y = G := by
  ext u v
  rw [sw_adj, sw_adj]
  have e : ∀ a b : Fin N, G.Adj a b → s(u, v) = s(a, b) → G.Adj u v := by
    intro a b hab hs
    exact (SimpleGraph.mem_edgeSet G).1 (hs ▸ (SimpleGraph.mem_edgeSet G).2 hab)
  have m1 : s(u, v) = s(x, y') → ¬G.Adj u v := fun hs ha =>
    h.n1 ((SimpleGraph.mem_edgeSet G).1 (hs ▸ (SimpleGraph.mem_edgeSet G).2 ha))
  have m2 : s(u, v) = s(x', y) → ¬G.Adj u v := fun hs ha =>
    h.n2 ((SimpleGraph.mem_edgeSet G).1 (hs ▸ (SimpleGraph.mem_edgeSet G).2 ha))
  constructor
  · rintro ⟨(⟨⟨h' | h' | h', -⟩, n1, n2⟩ | h' | h'), -⟩
    · exact h'.1
    · exact absurd h' n1
    · exact absurd h' n2
    · exact e _ _ h.a1 h'
    · exact e _ _ h.a2 h'
  · intro ha
    refine ⟨?_, ha.ne⟩
    by_cases c1 : s(u, v) = s(x, y)
    · exact Or.inr (Or.inl c1)
    by_cases c2 : s(u, v) = s(x', y')
    · exact Or.inr (Or.inr c2)
    exact Or.inl ⟨⟨Or.inl ⟨ha, c1, c2⟩, ha.ne⟩, fun c => m1 c ha, fun c => m2 c ha⟩

/-- At a vertex `u` which loses `a` and gains `b`, the degree is unchanged. -/
lemma card_exchange {G H : SimpleGraph (Fin N)} {u a b : Fin N} (ha : G.Adj u a) (hb : ¬G.Adj u b)
    (h : ∀ v, H.Adj u v ↔ (G.Adj u v ∧ v ≠ a) ∨ v = b) : (nb H u).card = (nb G u).card := by
  have e : nb H u = insert b ((nb G u).erase a) := by
    ext v
    rw [mem_nb, h, mem_insert, mem_erase, mem_nb, or_comm, and_comm]
  rw [e, card_insert_of_notMem, card_erase_add_one (mem_nb.2 ha)]
  exact fun hm => hb (mem_nb.1 (mem_erase.1 hm).2)

lemma sw_comm (G : SimpleGraph (Fin N)) (x y x' y' : Fin N) : sw G x y x' y' = sw G x' y' x y := by
  unfold sw
  rw [Set.pair_comm (s(x, y)), Set.pair_comm (s(x, y'))]

lemma sw_flip (G : SimpleGraph (Fin N)) (x y x' y' : Fin N) : sw G x y x' y' = sw G y x y' x' := by
  unfold sw
  rw [Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := y') (b := x'), Sym2.eq_swap (a := y) (b := x'),
    Sym2.eq_swap (a := y') (b := x), Set.pair_comm (s(x', y))]

lemma Swable.comm (h : Swable G x y x' y') : Swable G x' y' x y :=
  ⟨h.xx.symm, h.yx'.symm, h.xy'.symm, h.yy.symm, h.a2, h.a1, h.n2, h.n1⟩

lemma Swable.flip (h : Swable G x y x' y') : Swable G y x y' x' :=
  ⟨h.yy, h.yx', h.xy', h.xx, h.a1.symm, h.a2.symm, fun c => h.n2 c.symm, fun c => h.n1 c.symm⟩

lemma sw_adj_first (h : Swable G x y x' y') (v : Fin N) :
    (sw G x y x' y').Adj x v ↔ (G.Adj x v ∧ v ≠ y) ∨ v = y' := by
  have h1 := h.xx; have h2 := h.xy'; have h5 := h.xy
  rw [sw_adj]
  constructor
  · rintro ⟨(⟨ha, c1, -⟩ | c | c), -⟩
    · exact Or.inl ⟨ha, fun hv => c1 (by rw [hv])⟩
    · rcases Sym2.eq_iff.1 c with ⟨-, h⟩ | ⟨h, -⟩
      exacts [Or.inr h, absurd h h2]
    · rcases Sym2.eq_iff.1 c with ⟨h, -⟩ | ⟨h, -⟩
      exacts [absurd h h1, absurd h h5]
  · rintro (⟨ha, hv⟩ | rfl)
    · refine ⟨Or.inl ⟨ha, fun c => ?_, fun c => ?_⟩, ha.ne⟩
      · rcases Sym2.eq_iff.1 c with ⟨-, h⟩ | ⟨h, -⟩
        exacts [hv h, h5 h]
      · rcases Sym2.eq_iff.1 c with ⟨h, -⟩ | ⟨h, -⟩
        exacts [h1 h, h2 h]
    · exact ⟨Or.inr (Or.inl rfl), h2⟩

lemma card_nb_sw_x (h : Swable G x y x' y') : (nb (sw G x y x' y') x).card = (nb G x).card :=
  card_exchange h.a1 h.n1 (sw_adj_first h)

lemma card_nb_sw (h : Swable G x y x' y') (v : Fin N) : (nb (sw G x y x' y') v).card = (nb G v).card := by
  by_cases c1 : v = x
  · subst c1; exact card_nb_sw_x h
  by_cases c2 : v = x'
  · subst c2; rw [sw_comm]; exact card_nb_sw_x h.comm
  by_cases c3 : v = y
  · subst c3; rw [sw_flip]; exact card_nb_sw_x h.flip
  by_cases c4 : v = y'
  · subst c4; rw [sw_comm, sw_flip]; exact card_nb_sw_x h.comm.flip
  congr 1
  ext w
  rw [mem_nb, mem_nb, sw_adj]
  simp only [ne_eq, Sym2.eq_iff, c1, c2, c3, c4, false_and, or_false, not_false_eq_true, and_true]
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩

lemma sw_isRegular (h : Swable G x y x' y') (hG : IsRegular G k) : IsRegular (sw G x y x' y') k := by
  rw [isRegular_iff_nb] at hG ⊢
  intro v
  rw [card_nb_sw h, hG]

/-- The graphs of `regs N k` containing the pairs of `F`. -/
def withE (N k : ℕ) (F : Finset (Sym2 (Fin N))) : Finset (SimpleGraph (Fin N)) :=
  (regs N k).filter fun G => ∀ e ∈ F, e ∈ G.edgeSet

/-- The ordered edges of `G` on which the switching removing `xy` is available. -/
def good (G : SimpleGraph (Fin N)) (x y : Fin N) (F : Finset (Sym2 (Fin N))) : Finset (Fin N × Fin N) :=
  univ.filter fun p => Swable G x y p.1 p.2 ∧ s(p.1, p.2) ∉ F

lemma card_pairs_le (S : Finset (Fin N)) (T : Fin N → Finset (Fin N)) {b : ℕ} (hT : ∀ a ∈ S, (T a).card ≤ b) :
    (univ.filter fun p : Fin N × Fin N => p.1 ∈ S ∧ p.2 ∈ T p.1).card ≤ S.card * b := by
  have : (univ.filter fun p : Fin N × Fin N => p.1 ∈ S ∧ p.2 ∈ T p.1)
      = S.biUnion fun a => (T a).image (Prod.mk a) := by
    ext ⟨a, c⟩
    simp
  rw [this]
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => card_image_le.trans (hT a ha)

lemma card_good (hG : IsRegular G k) {x y : Fin N} (hxy : G.Adj x y) (F : Finset (Sym2 (Fin N)))
    (hN : 32 ≤ N) (hk : 8 * k ≤ N) (hF : 32 * F.card ≤ N * k) : N * k ≤ 2 * (good G x y F).card := by
  rw [isRegular_iff_nb] at hG
  set all : Finset (Fin N × Fin N) := univ.filter fun p => G.Adj p.1 p.2 with hall
  have hallc : all.card = N * k := by
    have : all = univ.biUnion fun a => (nb G a).image (Prod.mk a) := by
      ext ⟨a, c⟩; simp [hall, mem_nb]
    rw [this, card_biUnion]
    · rw [sum_congr rfl fun a _ => (card_image_of_injective _ (Prod.mk_right_injective a)).trans (hG a)]
      simp
    · intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [mem_image, Prod.mk.injEq] at h1 h2
      obtain ⟨_, _, e1, _⟩ := h1
      obtain ⟨_, _, e2, _⟩ := h2
      exact hab (e1.trans e2.symm)
  -- the excluded pairs
  set B1 : Finset (Fin N × Fin N) := univ.filter fun p => p.1 ∈ ({x, y} : Finset (Fin N)) ∧ p.2 ∈ nb G p.1 with hB1
  set B2 := B1.image Prod.swap with hB2
  set B3 : Finset (Fin N × Fin N) := (univ.filter fun p : Fin N × Fin N =>
    p.1 ∈ nb G x ∧ p.2 ∈ nb G p.1).image Prod.swap with hB3
  set B4 : Finset (Fin N × Fin N) := univ.filter fun p => p.1 ∈ nb G y ∧ p.2 ∈ nb G p.1 with hB4
  set B5 : Finset (Fin N × Fin N) := F.biUnion fun e => univ.filter fun p => s(p.1, p.2) = e with hB5
  have hsub : all ⊆ good G x y F ∪ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) := by
    rintro ⟨a, b⟩ hp
    have hab : G.Adj a b := by simpa [hall] using hp
    rw [mem_union]
    by_cases c1 : a = x ∨ a = y
    · right
      have : (a, b) ∈ B1 := by simp [hB1, mem_nb, c1, hab]
      simp only [mem_union]; tauto
    by_cases c2 : b = x ∨ b = y
    · right
      have : (a, b) ∈ B2 := by
        rw [hB2, mem_image]
        exact ⟨(b, a), by simp [hB1, mem_nb, c2, hab.symm], rfl⟩
      simp only [mem_union]; tauto
    by_cases c3 : G.Adj x b
    · right
      have : (a, b) ∈ B3 := by
        rw [hB3, mem_image]
        exact ⟨(b, a), by simp [mem_nb, c3, hab.symm], rfl⟩
      simp only [mem_union]; tauto
    by_cases c4 : G.Adj a y
    · right
      have : (a, b) ∈ B4 := by simp [hB4, mem_nb, c4.symm, hab]
      simp only [mem_union]; tauto
    by_cases c5 : s(a, b) ∈ F
    · right
      have : (a, b) ∈ B5 := by
        rw [hB5, mem_biUnion]
        exact ⟨_, c5, by simp⟩
      simp only [mem_union]; tauto
    left
    rw [not_or] at c1 c2
    refine mem_filter.2 ⟨mem_univ _, ?_, c5⟩
    exact ⟨Ne.symm c1.1, Ne.symm c2.1, Ne.symm c1.2, Ne.symm c2.2, hxy, hab, c3, c4⟩
  have h1 : B1.card ≤ 2 * k := by
    refine (card_pairs_le _ _ fun a _ => (hG a).le).trans (Nat.mul_le_mul_right _ ?_)
    exact card_insert_le _ _
  have h2 : B2.card ≤ 2 * k := card_image_le.trans h1
  have h3 : B3.card ≤ k * k := by
    refine card_image_le.trans ((card_pairs_le _ _ fun a _ => (hG a).le).trans ?_)
    rw [hG]
  have h4 : B4.card ≤ k * k := by
    refine (card_pairs_le _ _ fun a _ => (hG a).le).trans ?_
    rw [hG]
  have h5 : B5.card ≤ F.card * 2 := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
      rintro ⟨c, d⟩ hc
      simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff] at hc
      simpa [Prod.ext_iff] using hc
  have hb : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5).card ≤ 2 * k + 2 * k + k * k + k * k + F.card * 2 := by
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)
  have htot := (card_le_card hsub).trans (card_union_le _ _)
  rw [hallc] at htot
  have e1 : 8 * (k * k) ≤ N * k := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hk
  have e2 : 32 * k ≤ N * k := Nat.mul_le_mul_right _ hN
  omega

/-- **Lemma II.7(a)**, one edge. -/
lemma incl_step (w : SimpleGraph (Fin N) → ℝ) (hw : ∀ G, 0 ≤ w G) {kap : ℝ} (hkap : 0 ≤ kap)
    (hsw : ∀ G ∈ regs N k, ∀ x y x' y', Swable G x y x' y' → w G ≤ kap * w (sw G x y x' y'))
    (hN : 32 ≤ N) (hk0 : 1 ≤ k) (hk : 8 * k ≤ N) (F : Finset (Sym2 (Fin N))) (x y : Fin N) (hxy : x ≠ y)
    (he : s(x, y) ∉ F) (hF : 32 * (F.card + 1) ≤ N * k) :
    ∑ G ∈ withE N k (insert s(x, y) F), w G ≤ 2 * kap * k / N * ∑ G ∈ withE N k F, w G := by
  set S1 := withE N k (insert s(x, y) F) with hS1
  set T1 := (withE N k F).filter fun G => ¬G.Adj x y with hT1
  set P := S1.sigma fun G => good G x y (insert s(x, y) F) with hP
  set Q := T1.sigma fun G => (univ.filter fun p : Fin N × Fin N => p.1 ∈ nb G y ∧ p.2 ∈ nb G x) with hQ
  have hcardF : (insert s(x, y) F).card = F.card + 1 := card_insert_of_notMem he
  have hmem : ∀ z ∈ P, IsRegular z.1 k ∧ (∀ e ∈ insert s(x, y) F, e ∈ z.1.edgeSet) ∧
      Swable z.1 x y z.2.1 z.2.2 ∧ s(z.2.1, z.2.2) ∉ insert s(x, y) F := by
    intro z hz
    rw [hP, mem_sigma, hS1, withE, mem_filter, mem_regs, good, mem_filter] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.2.1, hz.2.2.2⟩
  have low : (N * k : ℝ) / 2 * ∑ G ∈ S1, w G ≤ ∑ z ∈ P, w z.1 := by
    rw [hP, sum_sigma, mul_sum]
    refine sum_le_sum fun G hG => ?_
    simp only [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw G)
    rw [hS1, withE, mem_filter, mem_regs] at hG
    have := card_good hG.1 (x := x) (y := y) ((SimpleGraph.mem_edgeSet _).1 (hG.2 _ (mem_insert_self _ _)))
      (insert s(x, y) F) hN hk (by rw [hcardF]; exact hF)
    have : (N : ℝ) * k ≤ 2 * ((good G x y (insert s(x, y) F)).card : ℝ) := by exact_mod_cast this
    linarith
  have mid : ∑ z ∈ P, w z.1 ≤ kap * ∑ z ∈ P, w (sw z.1 x y z.2.1 z.2.2) := by
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨h1, _, h3, _⟩ := hmem z hz
    exact hsw z.1 (mem_regs.2 h1) _ _ _ _ h3
  have up : ∑ z ∈ P, w (sw z.1 x y z.2.1 z.2.2) ≤ ∑ z ∈ Q, w z.1 := by
    set f : (Σ _ : SimpleGraph (Fin N), Fin N × Fin N) → (Σ _ : SimpleGraph (Fin N), Fin N × Fin N) :=
      fun z => ⟨sw z.1 x y z.2.1 z.2.2, z.2⟩ with hf
    have hinj : Set.InjOn f P := by
      intro a ha b hb hab
      obtain ⟨_, _, ha3, _⟩ := hmem a ha
      obtain ⟨_, _, hb3, _⟩ := hmem b hb
      simp only [hf, Sigma.mk.injEq, heq_eq_eq] at hab
      obtain ⟨h1, h2⟩ := hab
      have : a.1 = b.1 := by
        rw [← sw_sw ha3, ← sw_sw hb3, h1, h2]
      exact Sigma.ext this (heq_of_eq h2)
    have himg : P.image f ⊆ Q := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
      obtain ⟨h1, h2, h3, h4⟩ := hmem a ha
      have hb := h3.back
      rw [hQ, mem_sigma, hT1, mem_filter, withE, mem_filter, mem_regs]
      refine ⟨⟨⟨sw_isRegular h3 h1, ?_⟩, ?_⟩, ?_⟩
      · intro e heF
        have hee : e ∈ a.1.edgeSet := h2 e (mem_insert_of_mem heF)
        have n1 : e ≠ s(x, y) := fun c => he (c ▸ heF)
        have n2 : e ≠ s(a.2.1, a.2.2) := fun c => h4 (c ▸ mem_insert_of_mem heF)
        simp only [hf, sw, SimpleGraph.edgeSet_fromEdgeSet]
        refine ⟨Or.inl ⟨hee, ?_⟩, a.1.not_isDiag_of_mem_edgeSet hee⟩
        simp [n1, n2]
      · show ¬(sw a.1 x y a.2.1 a.2.2).Adj x y
        rw [sw_adj_first h3]
        rintro (⟨-, c⟩ | c)
        exacts [c rfl, h3.yy c]
      · refine mem_filter.2 ⟨mem_univ _, mem_nb.2 ?_, mem_nb.2 ?_⟩
        · exact hb.a2.symm
        · exact hb.a1
    calc ∑ z ∈ P, w (sw z.1 x y z.2.1 z.2.2) = ∑ z ∈ P.image f, w z.1 := by rw [sum_image hinj]
      _ ≤ ∑ z ∈ Q, w z.1 := sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hw _
  have fin : ∑ z ∈ Q, w z.1 ≤ (k * k : ℝ) * ∑ G ∈ withE N k F, w G := by
    rw [hQ, sum_sigma]
    refine le_trans (sum_le_sum (g := fun G => (k * k : ℝ) * w G) fun G hG => ?_) ?_
    · simp only [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hw G)
      rw [hT1, mem_filter, withE, mem_filter, mem_regs, isRegular_iff_nb] at hG
      have := card_pairs_le (nb G y) (fun _ => nb G x) (b := k) fun _ _ => (hG.1.1 x).le
      rw [hG.1.1 y] at this
      exact_mod_cast this
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hw _)
        (by positivity)
  have all := low.trans (mid.trans (mul_le_mul_of_nonneg_left (up.trans fin) hkap))
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have : ∑ G ∈ S1, w G ≤ (kap * ((k * k : ℝ) * ∑ G ∈ withE N k F, w G)) / ((N * k : ℝ) / 2) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact all
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **Lemma II.7(a).** -/
theorem incl_weight (w : SimpleGraph (Fin N) → ℝ) (hw : ∀ G, 0 ≤ w G) {kap : ℝ} (hkap : 0 ≤ kap)
    (hsw : ∀ G ∈ regs N k, ∀ x y x' y', Swable G x y x' y' → w G ≤ kap * w (sw G x y x' y'))
    (hN : 32 ≤ N) (hk0 : 1 ≤ k) (hk : 8 * k ≤ N) (F : Finset (Sym2 (Fin N))) (hd : ∀ e ∈ F, ¬e.IsDiag)
    (hF : 32 * F.card ≤ N * k) :
    ∑ G ∈ withE N k F, w G ≤ (2 * kap * k / N) ^ F.card * ∑ G ∈ regs N k, w G := by
  induction F using Finset.induction_on with
  | empty => simp [withE]
  | insert e F he ih =>
    obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x, y) := by
      induction e using Sym2.ind with
      | _ x y => exact ⟨x, y, rfl⟩
    rw [card_insert_of_notMem he] at hF ⊢
    have hxy : x ≠ y := fun h => hd _ (mem_insert_self _ _) (Sym2.mk_isDiag_iff.2 h)
    refine (incl_step w hw hkap hsw hN hk0 hk F x y hxy he hF).trans ?_
    rw [pow_succ', mul_assoc (2 * kap * (k : ℝ) / N)]
    exact mul_le_mul_of_nonneg_left
      (ih (fun e he' => hd e (mem_insert_of_mem he')) (by omega)) (by positivity)

/-- **Lemma XV.2**: inclusion probabilities in a uniform `k`-regular graph. -/
theorem incl_uniform (hN : 32 ≤ N) (hk0 : 1 ≤ k) (hk : 8 * k ≤ N) (F : Finset (Sym2 (Fin N)))
    (hd : ∀ e ∈ F, ¬e.IsDiag) (hF : 32 * F.card ≤ N * k) :
    ((withE N k F).card : ℝ) ≤ (2 * k / N) ^ F.card * (regs N k).card := by
  have := incl_weight (N := N) (k := k) (fun _ => 1) (fun _ => zero_le_one) zero_le_one
    (fun _ _ _ _ _ _ _ => by simp) hN hk0 hk F hd hF
  simpa using this

end

end BoundedDegree.Local
