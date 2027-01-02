module

public import Duplex.Exchange.Demands

@[expose] public section

/-!
# The pivot of a demand is neither a mark nor a central letter

At one mark, the values of a box come from a translate of this box: it meets at most four boxes of signatures, each with less than
`H` exceptional candidates. So the mark is on less than `4 H` entries of the box. And a central letter which is on `10 H` entries
of the collection would give more demands than the bound of `count`.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {G : Type} [AddCommGroup G] {g : Grid S G} {η Q : ℝ}

theorem size_ge (E : Exps) (n i : ℕ) : room E n i ≤ size E n i := Nat.le_ceil _

namespace Grid

/-- **Four boxes.** A mark is on few entries of a box of a collection. -/
theorem mark_deg {y v : V} {r : Fin 3} {i : ℕ} (hi : i ≤ S.m) (hv : v ∈ S.marks) (β : Fin (g.M i)) :
    boxDeg B.A (g.ent (some (y, r)) i) (g.key (some (y, r)) i) β v ≤ 4 * size E n i := by
  let t := g.site.osig (S.plc v y)
  let T : Finset (Fin (g.M i)) := {β' | ∃ x, g.box i x = β ∧ g.box i (x + t) = β'}
  have h1 : ({e ∈ inBox (g.ent (some (y, r)) i) (g.key (some (y, r)) i) β | v ∈ B.A e} : Finset Cell) ⊆
      T.biUnion fun β' => {e ∈ g.exc v i | g.box i (g.site.sig e) = β'} := by
    intro e he
    obtain ⟨he, hve⟩ := mem_filter.mp he
    obtain ⟨he, hβ⟩ := mem_filter.mp he
    obtain ⟨-, w, -, -, -, h2, -⟩ := mem_filter.mp he
    have h3 : v = w := mem_singleton.mp ((Selection.mem_role.mp (exc_sub h2)).2 ▸ mem_inter.mpr ⟨hve, hv⟩)
    subst h3
    have h4 : g.val (some (y, r)) e + t = g.site.sig e := by rw [val_role (exc_sub h2), sub_add_cancel]
    exact mem_biUnion.mpr ⟨g.box i (g.site.sig e), mem_filter.mpr ⟨mem_univ _, _, hβ, by rw [h4]⟩,
      mem_filter.mpr ⟨h2, rfl⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (size E n i) fun β' _ => ?_).trans
    (Nat.mul_le_mul_right _ (g.shift i hi β t)))
  by_cases h5 : ∃ e ∈ g.exc v i, g.box i (g.site.sig e) = β'
  · obtain ⟨e, he, rfl⟩ := h5
    exact (card_le_card fun e' he' => mem_filter.mpr ⟨exc_sub (mem_filter.mp he').1, (mem_filter.mp he').2⟩).trans
      (mem_filter.mp he).2.le
  · rw [filter_eq_empty_iff.mpr fun e he h6 => h5 ⟨e, he, h6⟩, card_empty]
    exact Nat.zero_le _

namespace Good
variable {f q : Cell} {u : V} (hf : g.Good f) {kept : Finset Cell}
include hf

/-- The two kinds of demands which need an exchange. -/
theorem need_cases (hq : q ∈ (g.request f kept).need) :
    (Disjoint (B.A q) S.marks ∧ S.coll f q = none ∧ q ∈ S.free (S.lev q) ∧ q ∉ S.dom S.m ∧ ¬ Disjoint (B.A q) (B.A f)) ∨
    ∃ v k, S.spot f v k = some q ∧ q ∈ g.exc v (S.lev q) ∧
      S.coll f q = some (B.lab f ((B.ty v).succAbove k.rev), B.ty v) := by
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.mp hq
    exact .inl ⟨h3, hf.coll_free h3, Selection.mem_free.mpr ⟨(hf.cand h2 h1).2, h3⟩, h1, h2⟩
  · obtain ⟨-, v, k, h1, h2⟩ := mem_filter.mp hq
    exact .inr ⟨v, k, h1, h2, (hf.odd_ent h1 h2).1⟩

theorem need_ent (hq : q ∈ (g.request f kept).need) : q ∈ g.ent (S.coll f q) (S.lev q) := by
  rcases hf.need_cases hq with ⟨-, h1, h2, -⟩ | ⟨v, k, h1, h2, -⟩
  · rw [h1]
    exact h2
  · exact (hf.odd_ent h1 h2).2

theorem need_off (hq : q ∈ (g.request f kept).need) : q ∉ S.dom S.m ∧ ¬ Disjoint (B.A q) (B.A f) ∧ S.lev q ≤ S.m := by
  rcases hf.need_cases hq with ⟨-, -, -, h1, h2⟩ | ⟨v, k, h1, -⟩
  · exact ⟨h1, h2, (hf.cand h2 h1).1⟩
  · exact ⟨(Selection.spot_some h1).2.2.1, Selection.spot_touch h1, (hf.spot_role h1).1⟩

theorem own_spec (hu : u ∈ (g.request f kept).own q) : g.piv (S.coll f q) (S.lev q) q = some u := by
  simpa [Request.own, request] using hu

theorem own_mem (hu : u ∈ (g.request f kept).own q) : u ∈ B.A q := (pick_some (hf.own_spec hu)).2.1

theorem pivot_marks (h : Large η Q n) (hq : q ∈ (g.request f kept).need) (hu : u ∈ (g.request f kept).own q) :
    u ∉ S.marks := by
  intro hm
  obtain ⟨-, h2, h3⟩ := pick_some (hf.own_spec hu)
  rcases hf.need_cases hq with ⟨h1, -⟩ | ⟨v, k, -, -, h1⟩
  · exact disjoint_left.mp h1 h2 hm
  · rw [h1] at h3
    have h4 := h3.trans (mark_deg (hf.need_off hq).2.2 hm _)
    have := size_pos (E := E) h (S.lev q)
    omega

/-- **The pivot is not central.** -/
theorem pivot_central (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hq : q ∈ (g.request f kept).need)
    (hu : u ∈ (g.request f kept).own q) : u ∉ B.A f := by
  intro hc
  obtain ⟨-, -, h3⟩ := pick_some (hf.own_spec hu)
  have hi := (hf.need_off hq).2.2
  have h4 : boxDeg B.A (g.ent (S.coll f q) (S.lev q)) (g.key (S.coll f q) (S.lev q)) (g.key (S.coll f q) (S.lev q) q) u ≤
      #{e ∈ S.cand (S.lev q) | Disjoint (B.A e) (S.X 0) ∧ ¬ Disjoint (B.A f) (B.A e)} := by
    refine card_le_card fun e he => ?_
    obtain ⟨he, hue⟩ := mem_filter.mp he
    have h5 := (mem_filter.mp he).1
    exact mem_filter.mpr ⟨ent_cand h5, ent_X₀ h5, not_disjoint_iff.mpr ⟨u, hc, hue⟩⟩
  have h5 : ((10 * size E n (S.lev q) : ℕ) : ℝ) ≤ n ^ᵣ (E.s (S.lev q) + 2 * E.b) :=
    (by exact_mod_cast h3.trans h4 : _ ≤ _).trans (hf.count _ hi)
  have h6 := size_ge E n (S.lev q)
  have h7 : n ^ᵣ (E.s (S.lev q) + 2 * E.b) ≤ room E n (S.lev q) := h.mono (by expo E)
  have h8 : 0 < room E n (S.lev q) := h.pos _
  push_cast at h5
  linarith

end Good

end Grid

end

end Duplex.Exchange
