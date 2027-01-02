module

public import Duplex.Exchange.Sizes

@[expose] public section

/-!
# Few boxes, few exceptional candidates, few excluded entries, few pivots

After the initial layer, the number of boxes is small by the three families of `Grid`. At the initial layer the excluded
entries come from the lemma on partial sums.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {G : Type} [AddCommGroup G] (g : Grid S G) {η Q : ℝ}

/-- Membership in a set given by a property, for any decision procedure. -/
theorem mem_where {α : Type*} [Fintype α] {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst univ ↔ p a := by simp

/-- Elements of the small fibres of a map. -/
theorem card_small_fibres {α ι : Type*} [Fintype ι] (W : Finset α) (k : α → ι) (H : ℕ) :
    #{e ∈ W | #{e' ∈ W | k e' = k e} < H} ≤ #{β | ∃ e ∈ W, k e = β} * H := by
  refine (card_le_card (t := ({β | ∃ e ∈ W, k e = β} : Finset ι).biUnion fun β =>
    {e ∈ W | k e = β ∧ #{e' ∈ W | k e' = β} < H}) fun e he => ?_).trans (card_biUnion_le_card_mul _ _ _ fun β _ => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨k e, mem_filter.mpr ⟨mem_univ _, e, h1, rfl⟩, mem_filter.mpr ⟨h1, rfl, h2⟩⟩
  · by_cases h : #{e' ∈ W | k e' = β} < H
    · exact (card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩).trans h.le
    · rw [filter_eq_empty_iff.mpr fun e _ h' => h h'.2, card_empty]
      exact Nat.zero_le _

namespace Grid

theorem exp_gap (E : Exps) {i : ℕ} : E.s (i + 1) ≤ E.s i + E.b ∧ E.s₀ ≤ E.s i := ⟨E.s_succ_le i, E.le_s i⟩

theorem cand_dom {i : ℕ} {e : Cell} (he : e ∈ S.cand (i + 1)) : e ∈ S.dom i := (mem_filter.mp he).2.2.2 i rfl

/-- **Few exceptional candidates at each role.** -/
theorem card_exc (h : Large η Q n) (hη : 1000 * η ≤ E.p) {i : ℕ} (hi : i + 1 ≤ S.m) (v : V) :
    (#(g.exc v (i + 1)) : ℝ) ≤ n ^ᵣ (1 - 2 * E.s i + 322 * E.b) := by
  have h1 : (#{β | ∃ e ∈ S.role v (i + 1), g.box (i + 1) (g.site.sig e) = β} : ℝ) ≤
      n ^ᵣ (1 - 3 * E.s i + 300 * E.b) := by
    by_cases hv : v ∈ S.Xs
    · refine le_trans ?_ (g.few_role i hi v hv)
      exact_mod_cast card_le_card fun β hβ => by
        obtain ⟨e, he, h2⟩ := mem_where.mp hβ
        refine mem_where.mpr ⟨e, cand_dom (Selection.mem_role.mp he).1, ?_, h2⟩
        exact (Selection.role_sub he Selection.Xs_sub).antisymm
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(Selection.role_mem he).1, hv⟩))
    · refine le_trans ?_ (g.few_cells i hi)
      exact_mod_cast card_le_card fun β hβ => by
        obtain ⟨e, he, h2⟩ := mem_where.mp hβ
        refine mem_where.mpr ⟨e, cand_dom (Selection.mem_role.mp he).1, disjoint_left.mpr fun w hw hw' => ?_, h2⟩
        exact hv (mem_singleton.mp (Selection.role_sub he Selection.Xs_sub (mem_inter.mpr ⟨hw, hw'⟩)) ▸ hw')
  have h2 : (#(g.exc v (i + 1)) : ℝ) ≤
      #{β | ∃ e ∈ S.role v (i + 1), g.box (i + 1) (g.site.sig e) = β} * (size E n (i + 1) : ℝ) := by
    have h3 : #(g.exc v (i + 1)) ≤ #{β | ∃ e ∈ S.role v (i + 1), g.box (i + 1) (g.site.sig e) = β} * size E n (i + 1) := by
      have h4 := card_small_fibres (S.role v (i + 1)) (fun e => g.box (i + 1) (g.site.sig e)) (size E n (i + 1))
      refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
      · unfold exc
        congr!
      · congr!
    exact_mod_cast h3
  have h3 := exp_gap E (i := i)
  exact h2.trans (h.le_mul h1 (h.le_ceil (a := E.s (i + 1) + 20 * E.b) le_rfl (by have := s_pos E (i + 1); expo E) le_rfl)
    (Nat.cast_nonneg _) (by expo E))

/-- **Few boxes of values.** -/
theorem card_boxes (h : Large η Q n) (hη : 1000 * η ≤ E.p) {i : ℕ} (hi : i + 1 ≤ S.m) (κ : Index V) :
    (#{β | ∃ e ∈ g.ent κ (i + 1), g.key κ (i + 1) e = β} : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 301 * E.b) := by
  have h1 : ({β | ∃ e ∈ g.ent κ (i + 1), g.key κ (i + 1) e = β} : Finset (Fin (g.M (i + 1)))) ⊆
      (univ.filter fun β => ∃ e ∈ S.dom i, Disjoint (B.A e) S.Xs ∧ g.box (i + 1) (∑ v ∈ B.A e, g.a v) = β) ∪
      univ.filter fun β => ∃ e ∈ S.dom i, ∃ e' ∈ S.dom i, ∃ v ∈ B.A e ∩ B.A e', B.A e ∩ S.Xs ⊆ {v} ∧
        B.A e' ∩ S.Xs ⊆ {v} ∧ g.box (i + 1) (∑ w ∈ B.A e, g.a w - ∑ w ∈ B.A e', g.a w) = β := by
    intro β hβ
    obtain ⟨e, he, rfl⟩ := mem_where.mp hβ
    have hd := cand_dom (ent_cand he)
    rcases κ with _ | ⟨y, r⟩
    · refine mem_union_left _ ?_
      exact mem_where.mpr ⟨e, hd, (Selection.mem_free.mp he).2.mono_right Selection.Xs_sub, rfl⟩
    · obtain ⟨-, v, h0, h1, h2, h3, h4⟩ := mem_filter.mp he
      have h5 := exc_sub h3
      have h6 := val_role (g := g) (y := y) (r := r) h5
      rcases hp : S.plc v y with _ | e'
      · rw [hp] at h6
        have h7 := Selection.plc_none (Selection.role_mem h5).2 h0 hp
        have h8 : v ∉ S.Xs := disjoint_left.mp (Selection.dom_off h7) (B.join_left _ _ (h1 ▸ h2))
        refine mem_union_left _ ?_
        refine mem_where.mpr ⟨e, hd, disjoint_left.mpr fun w hw hw' => ?_, ?_⟩
        · exact h8 (mem_singleton.mp (Selection.role_sub h5 Selection.Xs_sub (mem_inter.mpr ⟨hw, hw'⟩)) ▸ hw')
        · rw [key, h6]
          show _ = g.box (i + 1) (g.site.sig e - 0)
          rw [sub_zero]
          rfl
      · rw [hp] at h6
        obtain ⟨i', h7, h8, h9, -⟩ := h4 e' hp
        have h10 : e' ∈ S.dom i := by
          obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by omega⟩
          exact S.anti i j (by omega) (by omega) (cand_dom (Selection.mem_role.mp h9).1)
        refine mem_union_right _ ?_
        refine mem_where.mpr ⟨e, hd, e', h10, v, mem_inter.mpr ⟨(Selection.role_mem h5).1, (Selection.role_mem h9).1⟩,
          Selection.role_sub h5 Selection.Xs_sub, Selection.role_sub h9 Selection.Xs_sub, ?_⟩
        rw [key, h6]
        rfl
  have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card h1).trans (card_union_le _ _))
  push_cast at h2
  exact h2.trans (h.le_add (g.few_cells i hi) (g.few_diff i hi) (by expo E) (by expo E))

/-- At the initial layer, the entries have small degrees. -/
theorem ent_deg (h : Large η Q n) (κ : Index V) (v : V) :
    (#{e ∈ g.ent κ 0 | v ∈ B.A e} : ℝ) ≤ n ^ᵣ (1 - E.Δ) := by
  by_cases hv : v ∈ S.X 0
  · rw [filter_eq_empty_iff.mpr fun e he hve => disjoint_left.mp (ent_X₀ he) hve hv, card_empty, Nat.cast_zero]
    exact (h.pos _).le
  · refine le_trans ?_ (S.deg_R₀ v hv)
    exact_mod_cast card_le_card fun e he => by
      obtain ⟨he, hve⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨Selection.cand_R (ent_cand he) (ent_X₀ he), hve⟩

/-- **Few excluded entries**, in each collection. -/
theorem card_defect (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q) {i : ℕ} (hi : i ≤ S.m) (κ : Index V) :
    (#(g.defect κ i) : ℝ) ≤ n ^ᵣ (1 - E.s₀ / 2) := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  have h3 : ∀ e, #(B.A e) ≤ 3 := fun e => (B.three e).le
  have hne : ∀ e, (B.A e).Nonempty := fun e => ⟨_, B.lab_mem e 0⟩
  rcases i with _ | i
  · obtain ⟨Bad, -, h1, h2⟩ := scarce_sums h hη (by linarith) B.three (ent := g.ent κ 0) (g.val κ)
      (g.gauge.ball (err E n 0)) (g.box 0) (fun _ hg => g.gauge.neg_mem hg) (g.near 0 hi) g.close_zero
      (g.ent_deg h κ) g.card_zero
    have h4 : g.defect κ 0 ⊆ Bad := fun e he => by
      obtain ⟨he, h5, h6⟩ := mem_filter.mp he
      by_contra hb
      exact h6 ⟨rfl, h2 e he h5 hb⟩
    refine (Nat.cast_le.mpr (card_le_card h4)).trans (h1.le.trans ?_)
    exact h.le_div h.self.le le_rfl (by expo E)
  · let T : Finset (Fin (g.M (i + 1))) := {β | ∃ e ∈ g.ent κ (i + 1), g.key κ (i + 1) e = β}
    have h1 : g.defect κ (i + 1) ⊆ T.biUnion fun β => {e ∈ g.ent κ (i + 1) | g.key κ (i + 1) e = β ∧
        Scarce B.A (g.ent κ (i + 1)) (g.key κ (i + 1)) (size E n (i + 1)) e} := fun e he => by
      obtain ⟨he, h5, -⟩ := mem_filter.mp he
      refine mem_biUnion.mpr ⟨_, ?_, mem_filter.mpr ⟨he, rfl, h5⟩⟩
      exact mem_where.mpr ⟨e, he, rfl⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun β _ => card_scarce_le h3 hne β)
    have h4 : (#(g.defect κ (i + 1)) : ℝ) ≤ #T * (30 * (size E n (i + 1) : ℝ) ^ 2) := by exact_mod_cast h2
    have h5 : (size E n (i + 1) : ℝ) ≤ n ^ᵣ (E.s (i + 1) + 20 * E.b + η) :=
      h.le_ceil (a := E.s (i + 1) + 20 * E.b) le_rfl (by have := s_pos E (i + 1); expo E) le_rfl
    have h6 := exp_gap E (i := i)
    exact h4.trans (h.le_mul (g.card_boxes h hη hi κ) (h.le_const_mul (by linarith)
      (h.le_pow 2 h5 (Nat.cast_nonneg _) le_rfl) (by positivity) le_rfl) (by positivity) (by expo E))

/-! ### Pivots of the cells without mark -/

/-- The cells of a layer with a given pivot. -/
def pivAt (i : ℕ) (u : V) : Finset Cell := {q ∈ S.free i | g.piv none i q = some u}

theorem sum_pivAt (i : ℕ) : ∑ u, #(g.pivAt i u) ≤ #(S.free i) := by
  simp only [pivAt, card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun q _ => ?_
  rw [← card_filter]
  exact card_le_one.mpr fun u hu u' hu' => Option.some.inj ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hu').2)

theorem pivAt_sub {i : ℕ} (hi : i ≤ S.m) {u : V} {q : Cell} (hq : q ∈ g.pivAt i u) :
    q ∈ S.R i ∧ u ∈ B.A q ∧ u ∉ S.marks := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hq
  have h3 := (pick_some h2).2.1
  obtain ⟨h4, h5⟩ := Selection.mem_free.mp h1
  exact ⟨Selection.cand_R h4 (h5.mono_right ((Selection.X_sub hi).trans Selection.Xs_sub)), h3, disjoint_left.mp h5 h3⟩

/-- Squares of the numbers of cells with a given pivot, in one layer. -/
theorem sum_sq_pivAt (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q) {i : ℕ} (hi : i ≤ S.m) :
    ∑ u, (#(g.pivAt i u) : ℝ) ^ 2 ≤ n ^ᵣ (2 + 330 * E.b) := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  rcases i with _ | i
  · have h1 : ∀ u, (#(g.pivAt 0 u) : ℝ) ≤ n ^ᵣ (1 - E.Δ) := fun u => by
      refine le_trans ?_ (g.ent_deg h none u)
      exact_mod_cast card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (g.pivAt_sub hi hq).2.1⟩
    have h2 : (#(S.free 0) : ℝ) ≤ n ^ᵣ (1 + E.s 0 + E.ε) := by
      refine le_trans ?_ (S.card_R 0 hi)
      exact_mod_cast card_le_card fun q hq => Selection.cand_R (ent_cand (g := g) (κ := none) hq) (ent_X₀ (g := g) (κ := none) hq)
    have h3 : (∑ u, (#(g.pivAt 0 u) : ℝ)) ≤ #(S.free 0) := by exact_mod_cast g.sum_pivAt 0
    calc ∑ u, (#(g.pivAt 0 u) : ℝ) ^ 2 ≤ ∑ u, n ^ᵣ (1 - E.Δ) * #(g.pivAt 0 u) := sum_le_sum fun u _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (h1 u) (Nat.cast_nonneg _)
      _ ≤ n ^ᵣ (1 - E.Δ) * #(S.free 0) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h3 (h.pos _).le
      _ ≤ _ := h.le_mul le_rfl h2 (Nat.cast_nonneg _) (by rw [E.s_zero]; expo E)
  · let T : Finset (Fin (g.M (i + 1))) := {β | ∃ e ∈ g.ent none (i + 1), g.key none (i + 1) e = β}
    let U : Finset V := T.biUnion fun β => if Abundant B.A (g.ent none (i + 1)) (g.key none (i + 1)) (size E n (i + 1)) β
      then ∅ else univ.filter fun u => 10 * size E n (i + 1) ≤ boxDeg B.A (g.ent none (i + 1)) (g.key none (i + 1)) β u
    have h1 : ∀ u ∉ U, #(g.pivAt (i + 1) u) = 0 := fun u hu => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq, h2⟩ := mem_filter.mp hq
      obtain ⟨h3, -, h4⟩ := pick_some h2
      refine hu (mem_biUnion.mpr ⟨g.key none (i + 1) q, ?_, ?_⟩)
      · exact mem_where.mpr ⟨q, hq, rfl⟩
      · rw [if_neg h3, mem_filter]
        exact ⟨mem_univ _, h4⟩
    have h2 : #U ≤ #T * (3 * size E n (i + 1)) := card_biUnion_le_card_mul _ _ _ fun β _ => by
      split_ifs with ha
      · simp
      · exact card_pivots_le (fun e => (B.three e).le) (size_pos h _) B.linear ha
    have h3 : ∀ u, (#(g.pivAt (i + 1) u) : ℝ) ≤ n ^ᵣ (0.50 + E.s (i + 1) + 2 * E.b) := fun u => by
      by_cases hu : u ∈ S.marks
      · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun q hq => (g.pivAt_sub hi hq).2.2 hu), Nat.cast_zero]
        exact (h.pos _).le
      · by_contra! hc
        refine hu (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i + 1, hi, hc.le.trans ?_⟩))
        exact_mod_cast card_le_card fun q hq => mem_filter.mpr ⟨(g.pivAt_sub hi hq).1, (g.pivAt_sub hi hq).2.1⟩
    have h4 : (#U : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 301 * E.b + (E.s (i + 1) + 20 * E.b + 2 * η)) := by
      have h5 : (#U : ℝ) ≤ #T * (3 * (size E n (i + 1) : ℝ)) := by exact_mod_cast h2
      exact h5.trans (h.le_mul (g.card_boxes h hη hi none) (h.le_const_mul (by linarith)
        (h.le_ceil (a := E.s (i + 1) + 20 * E.b) le_rfl (by have := s_pos E (i + 1); expo E) le_rfl)
        (Nat.cast_nonneg _) (by linarith)) (by positivity) le_rfl)
    have h5 : ∑ u, (#(g.pivAt (i + 1) u) : ℝ) ^ 2 = ∑ u ∈ U, (#(g.pivAt (i + 1) u) : ℝ) ^ 2 :=
      (sum_subset (subset_univ _) fun u _ hu => by rw [h1 u hu]; simp).symm
    rw [h5]
    have h6 := exp_gap E (i := i)
    exact h.le_sum h4 (fun u _ => h.le_pow 2 (h3 u) (Nat.cast_nonneg _) le_rfl) (by expo E)

/-- **Pairs of cells without mark and with the same pivot.** -/
theorem sum_sq_pivots (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q) :
    ∑ u, (#(g.pivots u) : ℝ) ^ 2 ≤ n ^ᵣ (2 + 331 * E.b) := by
  have h1 : ∀ u, (#(g.pivots u) : ℝ) ^ 2 ≤ ((S.m + 1 : ℕ) : ℝ) * ∑ i ∈ range (S.m + 1), (#(g.pivAt i u) : ℝ) ^ 2 := fun u => by
    have h2 : g.pivots u ⊆ (range (S.m + 1)).biUnion fun i => g.pivAt i u := fun q hq => by
      obtain ⟨-, i, hi, h3, h4⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), mem_filter.mpr ⟨h3, h4⟩⟩
    have h3 : (#(g.pivots u) : ℝ) ≤ ∑ i ∈ range (S.m + 1), (#(g.pivAt i u) : ℝ) := by
      exact_mod_cast (card_le_card h2).trans card_biUnion_le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := range (S.m + 1)) (f := fun i => (#(g.pivAt i u) : ℝ))
  refine (sum_le_sum fun u _ => h1 u).trans ?_
  rw [← mul_sum, sum_comm]
  refine h.le_const_mul (levels S hQ) (h.le_sum_const (a := 2 + 330 * E.b) (by rw [card_range]; exact levels S hQ)
    (fun i hi => g.sum_sq_pivAt h hη hQ (Nat.lt_succ_iff.mp (mem_range.mp hi))) le_rfl) (by positivity) (by expo E)

end Grid

end

end Duplex.Exchange
