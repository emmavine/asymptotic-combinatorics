module

public import Duplex.Exchange.Defects

@[expose] public section

/-!
# The excluded centres

Each of the ten properties of `Good` holds for all cells `f` of the square but `n ^ (2 - 2 u)`.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {G : Type} [AddCommGroup G] (g : Grid S G) {η Q : ℝ}

/-- All centres off a small set have a property. -/
def Mostly (E : Exps) (n : ℕ) (c : ℝ) (P : Cell → Prop) : Prop := ∃ Z : Finset Cell, (#Z : ℝ) ≤ n ^ᵣ (2 - c * E.u) ∧ ∀ f ∉ Z, P f

section Tools
variable (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q)
include h hη hQ

theorem Mostly.and {c c' : ℝ} {P P' : Cell → Prop} (h1 : Mostly E n c P) (h2 : Mostly E n c P') (hc : c' + 1 / 100 ≤ c) :
    Mostly E n c' fun f => P f ∧ P' f := by
  obtain ⟨Z, hZ, h1⟩ := h1
  obtain ⟨Z', hZ', h2⟩ := h2
  have hu : c' * E.u + η ≤ c * E.u := by
    have h3 : η ≤ 1 / 100 * E.u := by expo E
    have h4 : 0 ≤ E.u := by expo E
    nlinarith
  refine ⟨Z ∪ Z', ?_, fun f hf => ⟨h1 f fun h3 => hf (mem_union_left _ h3), h2 f fun h3 => hf (mem_union_right _ h3)⟩⟩
  have h3 : (#(Z ∪ Z') : ℝ) ≤ #Z + #Z' := by exact_mod_cast card_union_le _ _
  exact h3.trans (h.le_add hZ hZ' (by linarith) (by linarith))

theorem mostly_layers (S : Selection B E) {P : ℕ → Cell → Prop} (h1 : ∀ i ≤ S.m, Mostly E n 3 (P i)) :
    Mostly E n 2 fun f => ∀ i ≤ S.m, P i f := by
  choose! Z hZ h1 using h1
  refine ⟨(range (S.m + 1)).biUnion Z, card_layers h hQ S Z hZ (by expo E), fun f hf i hi => h1 i hi f fun h2 => hf ?_⟩
  exact mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), h2⟩

theorem mostly_touch (B : Table V Cell n) (W : Finset Cell) (hW : (#W : ℝ) ≤ n ^ᵣ (1 - 4 * E.u)) :
    Mostly E n 2 fun f => ∀ e ∈ W, Disjoint (B.A f) (B.A e) := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  refine ⟨univ.filter fun f => ∃ e ∈ W, ¬ Disjoint (B.A f) (B.A e), ?_, fun f hf e he => by_contra fun h1 => hf (mem_where.mpr ⟨e, he, h1⟩)⟩
  exact (B.card_touch_set W).trans (h.le_const_mul (by linarith) (h.le_mul hW h.self.le (Nat.cast_nonneg _) le_rfl)
    (by positivity) (by expo E))

theorem mostly_hit (B : Table V Cell n) (T : Finset (V × Cell × Cell)) (hT : (#T : ℝ) ≤ n ^ᵣ (2 - 4 * E.u)) :
    Mostly E n 3 fun f => ∀ t ∈ T, ¬ B.Hit f t.2.1 t.2.2 := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  refine ⟨univ.filter fun f => ∃ t ∈ T, B.Hit f t.2.1 t.2.2, ?_, fun f hf t ht h1 => hf (mem_where.mpr ⟨t, ht, h1⟩)⟩
  refine (Nat.cast_le.mpr (B.card_hit_exists T _ fun f hf => (mem_filter.mp hf).2)).trans ?_
  push_cast
  exact h.le_const_mul (by linarith) hT (Nat.cast_nonneg _) (by expo E)

theorem mostly_many (B : Table V Cell n) (T : Finset (V × Cell × Cell)) {a c : ℝ} (hT : (#T : ℝ) ≤ n ^ᵣ c)
    (hc : c - a + 3 * E.u ≤ 2) (U : Cell → Finset V) (hU : ∀ f, ∀ v ∈ U f, ∃ t ∈ T, t.1 = v ∧ B.Hit f t.2.1 t.2.2) :
    Mostly E n 2 fun f => (#(U f) : ℝ) ≤ n ^ᵣ a := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  refine ⟨univ.filter fun f => n ^ᵣ a ≤ #(U f), ?_, fun f hf => le_of_not_ge fun h1 => hf (mem_filter.mpr ⟨mem_univ _, h1⟩)⟩
  exact (B.card_hit_many T (h.pos _) U hU).trans
    (h.le_div (h.le_const_mul (by linarith) hT (Nat.cast_nonneg _) le_rfl) le_rfl (by expo E))

/-- Weighted count of the touched cells of a set. -/
theorem mostly_light (B : Table V Cell n) (W : Finset Cell) {w : Cell → ℝ} (hw : ∀ e, 0 ≤ w e) {a c : ℝ}
    (hW : ∑ e ∈ W, w e ≤ n ^ᵣ c) (hc : 1 + c - a + 4 * E.u ≤ 2) :
    Mostly E n 3 fun f => ∑ e ∈ W with ¬ Disjoint (B.A f) (B.A e), w e ≤ n ^ᵣ a := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  have h1 := sum_touch_le (A := B.A) (k := 3) (d := n) (fun e => (B.three e).le) B.star_le W (w := w) fun e _ => hw e
  refine ⟨univ.filter fun f => n ^ᵣ a ≤ ∑ e ∈ W with ¬ Disjoint (B.A f) (B.A e), w e, ?_,
    fun f hf => le_of_not_ge fun h2 => hf (mem_filter.mpr ⟨mem_univ _, h2⟩)⟩
  refine (card_large_le (fun f => sum_nonneg fun e _ => hw e) (h.pos a) h1).trans
    (h.le_div (a := 1 + c + η) ?_ le_rfl (by expo E))
  rw [mul_assoc]
  exact h.le_const_mul (by push_cast; linarith) (h.le_mul h.self.le hW (sum_nonneg fun e _ => hw e) le_rfl)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun e _ => hw e)) le_rfl

end Tools

namespace Grid
variable (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q)
include h hη hQ

theorem few_central (S : Selection B E) : Mostly E n 2 fun f => Disjoint (B.A f) S.marks := by
  refine ⟨univ.filter fun f => ∃ v ∈ S.marks, v ∈ B.A f, ?_, fun f hf => disjoint_left.mpr fun v hv hv' => hf (mem_where.mpr ⟨v, hv', hv⟩)⟩
  have h2 : (#{f | ∃ v ∈ S.marks, v ∈ B.A f} : ℝ) ≤ #S.marks * (n : ℝ) := by
    exact_mod_cast card_touch_letters B.star_le S.marks
  exact h2.trans (h.le_mul (S.card_marks h hη hQ) h.self.le (Nat.cast_nonneg _) (by expo E))

/-- No cell of the centre has two marks. -/
theorem few_double_mark (S : Selection B E) :
    Mostly E n 2 fun f => ∀ e, ¬ Disjoint (B.A e) (B.A f) → #(B.A e ∩ S.marks) ≤ 1 := by
  let W : Finset Cell := univ.filter fun e => 1 < #(B.A e ∩ S.marks)
  have h1 : #W ≤ #S.marks * #S.marks := by
    rw [← card_product]
    refine (card_le_card (t := (S.marks ×ˢ S.marks).image fun p => B.join p.1 p.2) fun e he => ?_).trans card_image_le
    have he := (mem_filter.mp he).2
    obtain ⟨v, hv, w, hw, hne⟩ := one_lt_card.mp he
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    obtain ⟨h3, h4⟩ := mem_inter.mp hw
    exact mem_image.mpr ⟨(v, w), mem_product.mpr ⟨h2, h4⟩, (B.eq_join h1 h3 (B.ty_ne h1 h3 hne)).symm⟩
  have h2 : (#W : ℝ) ≤ #S.marks * (#S.marks : ℝ) := by exact_mod_cast h1
  have h3 := S.card_marks h hη hQ
  obtain ⟨Z, hZ, h4⟩ := mostly_touch h hη hQ B W (h2.trans (h.le_mul h3 h3 (Nat.cast_nonneg _) (by expo E)))
  exact ⟨Z, hZ, fun f hf e he => by_contra fun h5 => he (h4 f hf e (mem_where.mpr (not_le.mp h5))).symm⟩

/-- **Few demands of each layer.** -/
theorem few_count (S : Selection B E) : Mostly E n 2 fun f => ∀ i ≤ S.m,
    (#{e ∈ S.cand i | Disjoint (B.A e) (S.X 0) ∧ ¬ Disjoint (B.A f) (B.A e)} : ℝ) ≤ n ^ᵣ (E.s i + 2 * E.b) := by
  refine mostly_layers h hη hQ S fun i hi => ?_
  obtain ⟨Z, hZ, h1⟩ := mostly_light h hη hQ B (E := E) {e ∈ S.cand i | Disjoint (B.A e) (S.X 0)} (w := fun _ => 1)
    (fun _ => zero_le_one) (a := E.s i + 2 * E.b) (c := 1 + E.s i + E.b + 2 * E.ε)
    (by simpa using S.card_cand h hη hQ hi) (by expo E)
  refine ⟨Z, hZ, fun f hf => le_trans (le_of_eq ?_) (h1 f hf)⟩
  rw [filter_filter]
  simp

/-- **Two real places at one role**, the first exceptional, the other not later. -/
theorem few_partner : Mostly E n 2 fun f => ∀ i ≤ S.m, ∀ v ∉ S.X 0, ∀ i' ≤ i, ∀ e ∈ g.exc v i, ∀ e' ∈ S.role v i',
    ¬ B.Hit f e e' := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  refine mostly_layers h hη hQ S fun i hi => ?_
  let T : Finset (V × Cell × Cell) := univ.filter fun t =>
    t.1 ∉ S.X 0 ∧ t.2.1 ∈ g.exc t.1 i ∧ ∃ i' ≤ i, t.2.2 ∈ S.role t.1 i'
  suffices hT : (#T : ℝ) ≤ n ^ᵣ (2 - 4 * E.u) by
    obtain ⟨Z, hZ, h1⟩ := mostly_hit h hη hQ B T hT
    exact ⟨Z, hZ, fun f hf v hv i' hi' e he e' he' => h1 f hf (v, e, e') (mem_where.mpr ⟨hv, he, i', hi', he'⟩)⟩
  rcases i with _ | i
  · refine (B.card_triples T {e ∈ S.cand 0 | Disjoint (B.A e) (S.X 0)} (fun v => if v ∈ S.X 0 then ∅ else
      {e ∈ S.R 0 | v ∈ B.A e}) (N := n ^ᵣ (1 - E.Δ)) (fun v => ?_) fun t ht => ?_).trans ?_
    · split_ifs with hv
      · simpa using (h.pos _).le
      · exact S.deg_R₀ v hv
    · obtain ⟨h1, h2, i', h3, h4⟩ := mem_where.mp ht
      obtain rfl := Nat.le_zero.mp h3
      have h5 := exc_sub h2
      rw [if_neg h1]
      exact ⟨mem_filter.mpr ⟨Selection.cand_R (Selection.mem_role.mp h5).1 (Selection.role_X₀ h5 h1),
        (Selection.role_mem h5).1⟩, mem_filter.mpr ⟨(Selection.mem_role.mp h4).1, Selection.role_X₀ h4 h1⟩,
        (Selection.role_mem h4).1⟩
    · exact h.le_mul (h.le_const_mul (by linarith) (S.card_cand h hη hQ hi) (Nat.cast_nonneg _) le_rfl) le_rfl
        (h.pos _).le (by rw [E.s_zero]; expo E)
  · have h1 : (#((range (i + 1 + 1)).biUnion fun j => ({e ∈ S.cand j | Disjoint (B.A e) (S.X 0)} : Finset Cell)) : ℝ) ≤
        n ^ᵣ (1 + E.s (i + 1) + E.b + 3 * E.ε) := by
      have h2 := card_biUnion_le (s := range (i + 1 + 1))
        (t := fun j => ({e ∈ S.cand j | Disjoint (B.A e) (S.X 0)} : Finset Cell))
      refine (Nat.cast_le.mpr h2).trans ?_
      rw [Nat.cast_sum]
      refine h.le_sum_const (a := 1 + E.s (i + 1) + E.b + 2 * E.ε) ?_ (fun j hj => ?_) (by expo E)
      · rw [card_range]
        exact (by exact_mod_cast (by omega : i + 1 + 1 ≤ S.m + 1) : _ ≤ ((S.m + 1 : ℕ) : ℝ)).trans (levels S hQ)
      · have h3 := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact (S.card_cand h hη hQ (h3.trans hi)).trans (h.mono (by have := E.s_mono h3; linarith))
    refine (B.card_triples T _ (fun v => g.exc v (i + 1)) (g.card_exc h hη hi) fun t ht => ?_).trans
      (h.le_mul (h.le_const_mul (by linarith) h1 (Nat.cast_nonneg _) le_rfl) le_rfl (h.pos _).le ?_)
    · obtain ⟨h1, h2, i', h3, h4⟩ := mem_where.mp ht
      exact ⟨h2, mem_biUnion.mpr ⟨i', mem_range.mpr (Nat.lt_succ_of_le h3),
        mem_filter.mpr ⟨(Selection.mem_role.mp h4).1, Selection.role_X₀ h4 h1⟩⟩, (Selection.role_mem h4).1⟩
    · have h2 := exp_gap E (i := i)
      expo E

/-- **No excluded entry without mark is demanded.** -/
theorem few_defect_free : Mostly E n 2 fun f => ∀ i ≤ S.m, ∀ e ∈ g.defect none i, Disjoint (B.A e) (B.A f) := by
  have h1 := card_layers h hQ S (fun i => g.defect none i) (fun i hi => g.card_defect h hη hQ hi none) le_rfl
  obtain ⟨Z, hZ, h2⟩ := mostly_touch h hη hQ B _ (h1.trans (h.mono (by expo E)))
  exact ⟨Z, hZ, fun f hf i hi e he =>
    (h2 f hf e (mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), he⟩)).symm⟩

/-- **No excluded entry of a role is demanded.** The sum is over the central letter of the support, then over the entries. -/
theorem few_defect_role : Mostly E n 2 fun f => ∀ y ∈ B.A f, ∀ r, ∀ i ≤ S.m, ∀ e ∈ g.defect (some (y, r)) i,
    ∀ x ∈ B.A e, x ∈ B.A f → x = y := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  let W : V × Fin 3 → Finset Cell := fun p => (range (S.m + 1)).biUnion fun i => g.defect (some p) i
  have h1 : ∀ p, (#(W p) : ℝ) ≤ n ^ᵣ (1 - E.s₀ / 2 + η) := fun p =>
    card_layers h hQ S _ (fun i hi => g.card_defect h hη hQ hi (some p)) le_rfl
  let K : V × Fin 3 → Finset Cell := fun p => (W p).biUnion fun e => ({x ∈ B.A e | x ≠ p.1} : Finset V).biUnion
    fun x => {f | x ∈ B.A f ∧ p.1 ∈ B.A f}
  have h3 : ∀ p, #(K p) ≤ #(W p) * 3 := fun p =>
    card_biUnion_le_card_mul _ _ _ fun e _ => (card_biUnion_le_card_mul _ _ 1 fun x hx =>
      B.card_two (mem_filter.mp hx).2).trans (by rw [mul_one]; exact (card_filter_le _ _).trans (B.three e).le)
  refine ⟨univ.biUnion K, ?_, fun f hf y hy r i hi e he x hx hx' => ?_⟩
  · refine (Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun p _ => h3 p))).trans ?_
    rw [Nat.cast_sum]
    have h5 : (#(univ : Finset (V × Fin 3)) : ℝ) ≤ n ^ᵣ (1 + η) := by
      rw [card_univ, Fintype.card_prod, B.card_letters, Fintype.card_fin]
      push_cast
      rw [show (3 * (n : ℝ) * 3) = 9 * n by ring]
      exact h.le_const_mul (by linarith) h.self.le (Nat.cast_nonneg _) le_rfl
    refine h.le_sum h5 (a := 1 - E.s₀ / 2 + 2 * η) (fun p _ => ?_) (by expo E)
    push_cast
    exact h.le_mul_const (by linarith) (h1 p) (Nat.cast_nonneg _) (by linarith)
  · by_contra hne
    exact hf (mem_biUnion.mpr ⟨(y, r), mem_univ _, mem_biUnion.mpr ⟨e, mem_biUnion.mpr
      ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), he⟩, mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx, hne⟩,
        mem_where.mpr ⟨hx', hy⟩⟩⟩⟩)

/-- **A marked demand and another demand** have no common letter which is neither a mark nor central. -/
theorem few_meeting (S : Selection B E) : Mostly E n 2 fun f => ∀ u ∉ S.marks, ∀ e ∈ S.lost, ∀ e' ∈ S.lost, u ∈ B.A e →
    u ∈ B.A e' → ¬ Disjoint (B.A e) S.marks → ¬ B.Hit f e e' := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  let T : Finset (V × Cell × Cell) := univ.filter fun t => t.1 ∉ S.marks ∧ t.2.1 ∈ S.lost ∧
    t.2.2 ∈ S.lost ∧ t.1 ∈ B.A t.2.1 ∧ t.1 ∈ B.A t.2.2 ∧ ¬ Disjoint (B.A t.2.1) S.marks
  have hT : (#T : ℝ) ≤ n ^ᵣ (2 - 4 * E.u) := by
    refine (B.card_triples T S.lost (fun v => if v ∈ S.marks then ∅ else
      univ.filter fun e => v ∈ B.A e ∧ ¬ Disjoint (B.A e) S.marks) (N := n ^ᵣ 0.5) (fun v => ?_) fun t ht => ?_).trans
      (h.le_mul (h.le_const_mul (by linarith) (S.card_lost h hη hQ) (Nat.cast_nonneg _) le_rfl) le_rfl (h.pos _).le (by expo E))
    · split_ifs with hv
      · simpa using (h.pos _).le
      · refine le_trans ?_ ((S.card_marks h hη hQ).trans (h.mono (by expo E)))
        exact_mod_cast B.card_star_touch v S.marks hv
    · obtain ⟨h1, -, h3, h4, h5, h6⟩ := mem_where.mp ht
      rw [if_neg h1]
      exact ⟨mem_where.mpr ⟨h4, h6⟩, h3, h5⟩
  obtain ⟨Z, hZ, h1⟩ := mostly_hit h hη hQ B T hT
  refine ⟨Z, hZ.trans (h.mono (by expo E)), fun f hf u hu e he e' he' h2 h3 h4 => ?_⟩
  exact h1 f hf (u, e, e') (mem_where.mpr ⟨hu, he, he', h2, h3, h4⟩)

/-- **Few artificial marks with two real places.** -/
theorem few_dup (S : Selection B E) : Mostly E n 2 fun f => (#{v | v ∉ S.Xs ∧ ∃ e ∈ S.single, ∃ e' ∈ S.single,
    v ∈ B.A e ∧ v ∈ B.A e' ∧ B.Hit f e e'} : ℝ) ≤ n ^ᵣ (E.s S.m - E.b / 2) := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  let T : Finset (V × Cell × Cell) := univ.filter fun t => t.1 ∉ S.Xs ∧ t.2.1 ∈ S.single ∧ t.2.2 ∈ S.single ∧
    t.1 ∈ B.A t.2.1 ∧ t.1 ∈ B.A t.2.2
  have h1 : (#T : ℝ) ≤ n ^ᵣ (2 + E.s S.m - E.b + 3 * E.ε) := by
    refine (B.card_triples T S.single (fun v => if v ∈ S.Xs then ∅ else
      univ.filter fun e => (∃ i ≤ S.m, e ∈ S.R i) ∧ v ∈ B.A e)
      (N := n ^ᵣ (1 - E.b)) (fun v => ?_) fun t ht => ?_).trans (h.le_mul (h.le_const_mul (by linarith)
        (S.card_single h hη hQ) (Nat.cast_nonneg _) le_rfl) le_rfl (h.pos _).le (by expo E))
    · split_ifs with hv
      · simpa using (h.pos _).le
      · exact S.deg_R v fun i hi hX => hv (Selection.X_sub hi hX)
    · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_where.mp ht
      obtain ⟨i, hi, h6⟩ := mem_biUnion.mp h2
      rw [if_neg h1]
      exact ⟨mem_where.mpr ⟨⟨i, Nat.lt_succ_iff.mp (mem_range.mp hi), h6⟩, h4⟩, h3, h5⟩
  refine mostly_many h hη hQ B T h1 (by expo E) _ fun f v hv => ?_
  obtain ⟨h2, e, he, e', he', h3, h4, h5⟩ := mem_where.mp hv
  exact ⟨(v, e, e'), mem_where.mpr ⟨h2, he, he', h3, h4⟩, rfl, h5⟩

/-- **Few double pivots.** -/
theorem few_double : Mostly E n 2 fun f =>
    (#{u | ∃ e ∈ g.pivots u, ∃ e' ∈ g.pivots u, B.Hit f e e'} : ℝ) ≤ n ^ᵣ (E.s₀ / 2) := by
  let T : Finset (V × Cell × Cell) := univ.biUnion fun u => ({u} : Finset V) ×ˢ (g.pivots u ×ˢ g.pivots u)
  have h1 : (#T : ℝ) ≤ n ^ᵣ (2 + 331 * E.b) := by
    refine le_trans ?_ (g.sum_sq_pivots h hη hQ)
    have h2 : #T ≤ ∑ u, #(g.pivots u) ^ 2 := card_biUnion_le.trans (sum_le_sum fun u _ => by
      rw [card_product, card_product, card_singleton, one_mul, pow_two])
    exact_mod_cast h2
  refine mostly_many h hη hQ B T h1 (by expo E) _ fun f u hu => ?_
  obtain ⟨e, he, e', he', h5⟩ := mem_where.mp hu
  exact ⟨(u, e, e'), mem_biUnion.mpr ⟨u, mem_univ _, mem_product.mpr ⟨mem_singleton_self _, mem_product.mpr ⟨he, he'⟩⟩⟩,
    rfl, h5⟩

/-- **A small charge on the demands.** -/
theorem few_charge : Mostly E n 2 fun f =>
    ∑ e ∈ S.lost with ¬ Disjoint (B.A f) (B.A e), ∑ v ∈ B.A e, g.c v ≤ n ^ᵣ (-E.b / 2) := by
  have h1 : ∑ e ∈ S.lost, ∑ v ∈ B.A e, g.c v = ∑ v, (#{e ∈ S.lost | v ∈ B.A e} : ℝ) * g.c v := by
    have h2 : ∀ e ∈ S.lost, ∑ v ∈ B.A e, g.c v = ∑ v, if v ∈ B.A e then g.c v else 0 := fun e _ => by
      rw [sum_ite_mem, univ_inter]
    rw [sum_congr rfl h2, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  obtain ⟨Z, hZ, h2⟩ := mostly_light h hη hQ B (E := E) S.lost (w := fun e => ∑ v ∈ B.A e, g.c v)
    (fun e => sum_nonneg fun v _ => g.c_nonneg v) (a := -E.b / 2) (c := 1 - E.b + η + 2 * E.u) (by
      rw [h1]
      calc _ ≤ ∑ v, n ^ᵣ (1 - E.b + η) * g.c v := sum_le_sum fun v _ => by
            by_cases hv : v ∈ S.Xs
            · rw [g.c_X v hv, mul_zero, mul_zero]
            · exact mul_le_mul_of_nonneg_right (S.deg_lost h hη hQ hv) (g.c_nonneg v)
        _ = n ^ᵣ (1 - E.b + η) * ∑ v, g.c v := (mul_sum _ _ _).symm
        _ ≤ _ := h.le_mul le_rfl g.c_sum (sum_nonneg fun v _ => g.c_nonneg v) le_rfl) (by expo E)
  exact ⟨Z, hZ.trans (h.mono (by expo E)), h2⟩

end Grid

end

end Duplex.Exchange
