module

public import Resolutions.Steps
public import Resolutions.Reuse
public import Groups.Labels.Finish
public import Groups.Labels.Asym
public import Groups.Install.Tools

/-!
# A list of rectangles on the columns `V`, seen on the names of the first kind; the pairs of the digits
-/

@[expose] public section

namespace Resolutions.Lab

open Finset
open Groups (Rect Gen Clean Carried ZeroMargins uses)
open scoped Classical

/-! ## Pushing rectangles along an injection of the columns -/

section Push

variable {J X Y : Type} [DecidableEq J] [DecidableEq X] [DecidableEq Y] {f : X → Y} (hf : Function.Injective f)

def push (f : X → Y) (r : Rect J X) : Rect J Y := ((r.1.1, f r.1.2), (r.2.1, f r.2.2))

theorem push_pos {r : Rect J X} {i : J} {y : Y} : (push f r).Pos (i, y) ↔ ∃ x, y = f x ∧ r.Pos (i, x) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := r
  simp only [push, Rect.Pos, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨b, h2, .inl ⟨h1, rfl⟩⟩
    · exact ⟨d, h2, .inr ⟨h1, rfl⟩⟩
  · rintro ⟨x, rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · exact .inl ⟨h1, rfl⟩
    · exact .inr ⟨h1, rfl⟩

theorem push_neg {r : Rect J X} {i : J} {y : Y} : (push f r).Neg (i, y) ↔ ∃ x, y = f x ∧ r.Neg (i, x) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := r
  simp only [push, Rect.Neg, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨d, h2, .inl ⟨h1, rfl⟩⟩
    · exact ⟨b, h2, .inr ⟨h1, rfl⟩⟩
  · rintro ⟨x, rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · exact .inl ⟨h1, rfl⟩
    · exact .inr ⟨h1, rfl⟩

theorem push_out {r : Rect J X} {i : J} {y : Y} (h : ∀ x, y ≠ f x) : (push f r).ent (i, y) = 0 := by
  unfold push Rect.ent
  rw [if_neg (h _), if_neg (h _)]; ring

include hf

theorem push_ent {r : Rect J X} {i : J} {x : X} : (push f r).ent (i, f x) = r.ent (i, x) := by
  unfold push Rect.ent
  simp only [hf.eq_iff]

theorem push_inj : Function.Injective (push (J := J) f) := by
  rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
  simp only [push, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1.1, hf h.1.2⟩, h.2.1, hf h.2.2⟩

theorem pos_iff {r : Rect J X} {i : J} {x : X} : (push f r).Pos (i, f x) ↔ r.Pos (i, x) := by
  rw [push_pos]
  exact ⟨fun ⟨x', h, q⟩ => by rw [hf h]; exact q, fun q => ⟨x, rfl, q⟩⟩

theorem neg_iff {r : Rect J X} {i : J} {x : X} : (push f r).Neg (i, f x) ↔ r.Neg (i, x) := by
  rw [push_neg]
  exact ⟨fun ⟨x', h, q⟩ => by rw [hf h]; exact q, fun q => ⟨x, rfl, q⟩⟩

theorem filter_push (l : Finset (Rect J X)) (P : Rect J Y → Prop) (Q : Rect J X → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ r, P (push f r) → Q r) : ((l.image (push f)).filter P).card ≤ (l.filter Q).card := by
  rw [filter_image]
  exact card_image_le.trans (card_le_card fun r hr => mem_filter.2 ⟨(mem_filter.1 hr).1, h r (mem_filter.1 hr).2⟩)

theorem uses_push (l : Finset (Rect J X)) (i : J) (x : X) : uses (l.image (push f)) (i, f x) ≤ uses l (i, x) :=
  filter_push hf l _ _ fun _ h => h.imp (pos_iff hf).1 (neg_iff hf).1

omit hf in
theorem uses_out (l : Finset (Rect J X)) (i : J) {y : Y} (h : ∀ x, y ≠ f x) : uses (l.image (push f)) (i, y) = 0 := by
  unfold uses
  rw [card_eq_zero, filter_eq_empty_iff]
  intro r hr q
  obtain ⟨r', _, rfl⟩ := mem_image.1 hr
  rcases q with q | q
  · obtain ⟨x, e, _⟩ := push_pos.1 q; exact h x e
  · obtain ⟨x, e, _⟩ := push_neg.1 q; exact h x e

theorem gen_push {l : Finset (Rect J X)} {D : J × Y → ℤ} (h : Gen l fun p => D (p.1, f p.2)) (h0 : ∀ i y, (∀ x, y ≠ f x) → D (i, y) = 0) :
    Gen (l.image (push f)) D := by
  obtain ⟨S, hS, cl, sum⟩ := h
  refine ⟨S.image (push f), image_subset_image hS, ?_, ?_⟩
  · rintro ⟨i, y⟩
    by_cases hy : ∃ x, y = f x
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨(filter_push hf S _ _ fun _ h => (pos_iff hf).1 h).trans (cl (i, x)).1,
        (filter_push hf S _ _ fun _ h => (neg_iff hf).1 h).trans (cl (i, x)).2⟩
    · push Not at hy
      constructor
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr q => ?_)]
        · exact Nat.zero_le _
        · obtain ⟨r', _, rfl⟩ := mem_image.1 hr
          obtain ⟨x, e, _⟩ := push_pos.1 q; exact hy x e
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr q => ?_)]
        · exact Nat.zero_le _
        · obtain ⟨r', _, rfl⟩ := mem_image.1 hr
          obtain ⟨x, e, _⟩ := push_neg.1 q; exact hy x e
  · rintro ⟨i, y⟩
    rw [sum_image fun r _ r' _ e => push_inj hf e]
    by_cases hy : ∃ x, y = f x
    · obtain ⟨x, rfl⟩ := hy
      simp only [push_ent hf]
      exact sum (i, x)
    · push Not at hy
      rw [h0 i y hy]
      exact sum_eq_zero fun r _ => push_out hy

end Push

/-! ## The names of the first kind -/

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- The table on the names. -/
def sg3 (sg : ι × W → ℤ) (p : ι × (Fin 3 × W)) : ℤ := if p.2.1 = 0 then sg (p.1, p.2.2) else 0

def ph3 (Φ : Finset (ι × W)) : Finset (ι × (Fin 3 × W)) := univ.filter fun p => p.2.1 = 0 ∧ (p.1, p.2.2) ∈ Φ

theorem mem_ph3 {Φ : Finset (ι × W)} {i : ι} {k : Fin 3} {v : W} : (i, (k, v)) ∈ ph3 Φ ↔ k = 0 ∧ (i, v) ∈ Φ := by simp [ph3]

/-- A column of `V` as a name. -/
def nm3 (V : Finset W) (x : {v // v ∈ V}) : Fin 3 × W := (0, x.1)

omit [Fintype W] [DecidableEq W] in
theorem nm3_inj (V : Finset W) : Function.Injective (nm3 V) := fun x y h => Subtype.ext (congrArg Prod.snd h)

omit [Fintype W] [DecidableEq W] in
theorem not_nm3 {V : Finset W} {k : Fin 3} {v : W} (h : ¬∃ x, ((k, v) : Fin 3 × W) = nm3 V x) : k ≠ 0 ∨ v ∉ V := by
  by_contra q
  push Not at q
  exact h ⟨⟨v, q.2⟩, Prod.ext q.1 rfl⟩

theorem sum_V {V : Finset W} (F : W → ℤ) (h : ∀ v ∉ V, F v = 0) : ∑ x : {v // v ∈ V}, F x.1 = ∑ v, F v := by
  rw [sum_coe_sort V F]
  exact sum_subset (subset_univ _) fun v _ hv => h v hv

/-- A list on `ι × V` gives a list on the names. -/
theorem blockList_push {V : Finset W} {sg : ι × W → ℤ} {Φ : Finset (ι × W)} (supp : ∀ p, sg p ≠ 0 → p.2 ∈ V) (ne : ∃ p, sg p ≠ 0)
    {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) {l : Finset (Rect ι {v // v ∈ V})} (h1 : ∀ r ∈ l, r.Ok)
    (h2 : ∀ D, Carried (fun p : ι × {v // v ∈ V} => sg (p.1, p.2.1)) D → ZeroMargins D → Gen l D)
    (h3 : ∀ r ∈ l, ∀ p, (r.Pos p → sg (p.1, p.2.1) ≠ -1 ∧ (p.1, p.2.1) ∉ Φ) ∧ (r.Neg p → sg (p.1, p.2.1) ≠ 1 ∧ (p.1, p.2.1) ∉ Φ))
    (h4 : ∀ p, (uses l p : ℝ) ≤ C)
    (h5 : ∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧ (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1)
    (h6 : ∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ m)
    (h7 : ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ m) :
    Groups.Labels.BlockList (sg3 sg) (ph3 Φ) C m (l.image (push (nm3 V))) := by
  have inj := nm3_inj V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r0 hr0
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hr0
    exact ⟨(h1 r hr).1, fun e => (h1 r hr).2 (inj e)⟩
  · intro r0 hr0
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hr0
    rfl
  · intro r0 hr0
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hr0
    obtain ⟨⟨i, v⟩, h⟩ := ne
    exact ⟨i, v, by show (if (0 : Fin 3) = 0 then sg (i, v) else 0) ≠ 0; rw [if_pos rfl]; exact h⟩
  · intro D hD hr hc
    have zero : ∀ i k v, (k ≠ 0 ∨ v ∉ V) → D (i, (k, v)) = 0 := by
      intro i k v h
      have hs : sg3 sg (i, (k, v)) = 0 := by
        unfold sg3
        split_ifs with q
        · rcases h with h | h
          · exact absurd q h
          · by_contra z; exact h (supp _ z)
        · rfl
      rcases hD (i, (k, v)) with e | e
      · exact e
      · rw [e, hs]
    refine gen_push inj (h2 _ (fun p => ?_) ⟨fun i => ?_, fun x => hc (nm3 V x)⟩) fun i y hy => ?_
    · have := hD (p.1, nm3 V p.2)
      unfold sg3 nm3 at this
      rwa [if_pos rfl] at this
    · have h := sum_V (V := V) (fun v => D (i, ((0 : Fin 3), v))) fun v hv => zero i 0 v (.inr hv)
      exact h.trans (hr i 0)
    · obtain ⟨k, v⟩ := y
      exact zero i k v (not_nm3 fun ⟨x, e⟩ => hy x e)
  · rintro r0 hr0 ⟨i, k, v⟩
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hr0
    constructor
    · intro q
      obtain ⟨x, e, q0⟩ := push_pos.1 q
      have e1 : k = 0 := congrArg Prod.fst e
      have e2 : v = x.1 := congrArg Prod.snd e
      subst e1 e2
      have := (h3 r hr (i, x)).1 q0
      unfold sg3
      rw [if_pos rfl, mem_ph3]
      exact ⟨this.1, fun z => this.2 z.2⟩
    · intro q
      obtain ⟨x, e, q0⟩ := push_neg.1 q
      have e1 : k = 0 := congrArg Prod.fst e
      have e2 : v = x.1 := congrArg Prod.snd e
      subst e1 e2
      have := (h3 r hr (i, x)).2 q0
      unfold sg3
      rw [if_pos rfl, mem_ph3]
      exact ⟨this.1, fun z => this.2 z.2⟩
  · rintro ⟨i, y⟩
    by_cases hy : ∃ x, y = nm3 V x
    · obtain ⟨x, rfl⟩ := hy
      exact (Nat.cast_le.2 (uses_push inj l i x)).trans (h4 _)
    · push Not at hy
      rw [uses_out l i hy, Nat.cast_zero]; exact hC
  · rintro ⟨i, y⟩ j
    by_cases hy : ∃ x, y = nm3 V x
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨(filter_push inj l _ (fun r => r.Pos (i, x) ∧ r.Rows i j) fun _ h => ⟨(pos_iff inj).1 h.1, h.2⟩).trans (h5 (i, x) j).1,
        (filter_push inj l _ (fun r => r.Neg (i, x) ∧ r.Rows i j) fun _ h => ⟨(neg_iff inj).1 h.1, h.2⟩).trans (h5 (i, x) j).2⟩
    · push Not at hy
      constructor
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr q => ?_)]
        · exact Nat.zero_le _
        · obtain ⟨r', _, rfl⟩ := mem_image.1 hr
          obtain ⟨x, e, _⟩ := push_pos.1 q.1; exact hy x e
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr q => ?_)]
        · exact Nat.zero_le _
        · obtain ⟨r', _, rfl⟩ := mem_image.1 hr
          obtain ⟨x, e, _⟩ := push_neg.1 q.1; exact hy x e
  · intro i k
    refine le_trans (Nat.cast_le.2 ?_) (h6 i)
    have sub : (univ.filter fun v : W => 0 < uses (l.image (push (nm3 V))) (i, (k, v))) ⊆
        (univ.filter fun x => 0 < uses l (i, x)).image Subtype.val := by
      intro v hv
      have hv := (mem_filter.1 hv).2
      by_cases hy : ∃ x, ((k, v) : Fin 3 × W) = nm3 V x
      · obtain ⟨x, e⟩ := hy
        rw [e] at hv
        exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hv.trans_le (uses_push inj l i x)⟩, (congrArg Prod.snd e).symm⟩
      · push Not at hy
        rw [uses_out l i hy] at hv
        exact absurd hv (lt_irrefl _)
    exact (card_le_card sub).trans card_image_le
  · intro y
    by_cases hy : ∃ x, y = nm3 V x
    · obtain ⟨x, rfl⟩ := hy
      refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) (h7 x)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans_le (uses_push inj l i x)⟩
    · push Not at hy
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ q => ?_)]
      · rw [Nat.cast_zero]; exact hm
      · rw [uses_out l i hy] at q; exact absurd q (lt_irrefl _)

/-- Without signs the empty list is sufficient. -/
theorem blockList_empty {sg : ι × W → ℤ} (h : ∀ p, sg p = 0) (Φ : Finset (ι × W)) {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) :
    Groups.Labels.BlockList (sg3 sg) (ph3 Φ) C m ∅ := by
  have z : ∀ p, sg3 sg p = 0 := fun p => by unfold sg3; split_ifs <;> simp [h]
  refine ⟨by simp, by simp, by simp, fun D hD _ _ => Groups.Labels.gen_empty fun p => ?_, by simp, fun p => ?_, fun p j => ?_, fun i k => ?_,
    fun v => ?_⟩
  · rcases hD p with q | q
    · exact q
    · rw [q, z]
  · simpa [uses] using hC
  · simp
  · simpa [uses] using hm
  · simpa [uses] using hm

/-! ## The pairs of the digits -/

variable [AddCommGroup W]

/-- Disjoint pairs of points of `V` with prescribed differences. -/
theorem exists_pairs {V : Finset W} {S : Type} [Fintype S] [DecidableEq S] (val : S → W) (hv : ∀ s, val s ≠ 0) (N K : ℕ)
    (hV : Vᶜ.card ≤ K) (h : 2 * K + 4 * (Fintype.card S * N) < Fintype.card W) :
    ∃ zp zm : S × Fin N → W, Function.Injective (Sum.elim zp zm) ∧ (∀ P, zp P - zm P = val P.1) ∧ ∀ P, zp P ∈ V ∧ zm P ∈ V := by
  obtain ⟨z, F⟩ := Groups.Inst.greedy_choice (N := Empty) (univ : Finset (S × Fin N)) (fun P z => z ∈ V ∧ z - val P.1 ∈ V)
    (fun P z P' z' => z = z' ∨ z - val P.1 = z' - val P'.1 ∨ z = z' - val P'.1 ∨ z - val P.1 = z')
    (fun P z P' z' h => by
      rcases h with h | h | h | h
      · exact .inl h.symm
      · exact .inr (.inl h.symm)
      · exact .inr (.inr (.inr h.symm))
      · exact .inr (.inr (.inl h.symm)))
    (fun _ _ _ => False) 1 fun P _ t _ _ z F => by
      let B : Finset W := (Vᶜ ∪ Vᶜ.image fun x => x + val P.1) ∪ ((t.image z ∪ t.image fun P' => z P' - val P'.1 + val P.1) ∪
        ((t.image fun P' => z P' - val P'.1) ∪ t.image fun P' => z P' + val P.1))
      have ct : t.card ≤ Fintype.card S * N := by
        refine (card_le_univ t).trans (le_of_eq ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
      have hB : B.card < Fintype.card W := by
        refine lt_of_le_of_lt ?_ h
        have c1 : (Vᶜ ∪ Vᶜ.image fun x => x + val P.1).card ≤ 2 * K :=
          (card_union_le _ _).trans ((Nat.add_le_add hV (card_image_le.trans hV)).trans (by omega))
        have c2 : ((t.image z ∪ t.image fun P' => z P' - val P'.1 + val P.1) ∪
            ((t.image fun P' => z P' - val P'.1) ∪ t.image fun P' => z P' + val P.1)).card ≤ 4 * (Fintype.card S * N) := by
          refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
            ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))).trans (by omega))
        exact (card_union_le _ _).trans (Nat.add_le_add c1 c2)
      obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := univ) (by rwa [card_univ])
      simp only [B, mem_union, not_or, mem_image, not_exists, not_and, mem_compl, not_not] at hx
      obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩, x5, x6⟩ := hx
      refine ⟨x, ⟨x1, by_contra fun q => x2 _ q (sub_add_cancel _ _)⟩, fun P' hP' q => ?_, fun v hv => hv.elim⟩
      rcases q with q | q | q | q
      · exact x3 P' hP' q.symm
      · exact x4 P' hP' (by rw [← q, sub_add_cancel])
      · exact x5 P' hP' q.symm
      · exact x6 P' hP' (by rw [← q, sub_add_cancel])
  have conf := fun P P' (ne : P ≠ P') => F.conf P (mem_univ _) P' (mem_univ _) ne
  refine ⟨z, fun P => z P - val P.1, ?_, fun P => sub_sub_cancel _ _, fun P => F.good P (mem_univ _)⟩
  rintro (P | P) (P' | P') e
  · by_contra ne
    exact conf P P' (fun q => ne (by rw [q])) (.inl e)
  · by_cases q : P = P'
    · subst q
      have e : z P = z P - val P.1 := e
      exact absurd (sub_eq_self.1 e.symm) (hv P.1)
    · exact absurd (.inr (.inr (.inl e))) (conf P P' q)
  · by_cases q : P = P'
    · subst q
      have e : z P - val P.1 = z P := e
      exact absurd (sub_eq_self.1 e) (hv P.1)
    · exact absurd (.inr (.inr (.inr e))) (conf P P' q)
  · by_contra ne
    exact conf P P' (fun q => ne (by rw [q])) (.inr (.inl e))

end Resolutions.Lab
