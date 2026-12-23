module

public import RuskeySavage.Foundations.Fink.Theorem
public import RuskeySavage.Basic.Regions

@[expose] public section

/-!
# Few free edges in one direction, step 2: the two regions

The direction `s` is vertical. The other directions are split into two parts `J true` and `J false`. In the
layer `x_s = j` the cube is cut into the subcubes with free directions `J j`; the label of such a subcube is
the part `J (!j)` of the coordinates. `Wreg J D j` is the union of the subcubes whose label belongs to a
connected set of labels that contains the labels of `D`. For the connected set we take, for every `d ∈ D`,
the words obtained by replacing the coordinates of `d` by `false`, one after the other.

* `mem_Wreg_fl`: `Wreg J D j` does not depend on the directions outside `J (!j)`.
* `Xreg_conn`: the region `Xreg s J D j` of the layer `j` is connected.
* `exists_reps`: it is covered by at most `|D| (n+1)` subcubes.
* `card_core_le`: the two unions of subcubes have a small intersection.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {s : Fin n} {J : Bool → Finset (Fin n)} {D : Finset (V n)}

lemma fl_self (i : Fin n) (v : V n) : fl i v i = !v i := flip_apply_self i v

lemma fl_ne {i k : Fin n} (h : k ≠ i) (v : V n) : fl i v k = v k := flip_apply_ne h v

lemma fl_fl (i : Fin n) (v : V n) : fl i (fl i v) = v := RuskeySavage.flip_flip i v

/-- The non-vertical directions are split into `J true` and `J false`. -/
structure Dirs (s : Fin n) (J : Bool → Finset (Fin n)) : Prop where
  vert : ∀ j, s ∉ J j
  disj : ∀ j, ∀ i ∈ J j, i ∉ J (!j)
  cover : ∀ i, i = s ∨ ∃ j, i ∈ J j

lemma Dirs.other (h : Dirs s J) {j : Bool} {i : Fin n} (hi : i ∉ J j) : i = s ∨ i ∈ J (!j) := by
  rcases h.cover i with h1 | ⟨j', h1⟩
  · exact Or.inl h1
  · have : j' = !j := by
      cases j <;> cases j' <;> first | rfl | exact absurd h1 hi
    exact Or.inr (this ▸ h1)

/-- The first `k` coordinates are replaced by `false`. -/
def cutv (k : ℕ) (d : V n) : V n := fun i => if i.val < k then false else d i

open Classical in
/-- Union of the subcubes (free directions `J j` and `s`) whose label is one of the chosen labels. -/
noncomputable def Wreg (J : Bool → Finset (Fin n)) (D : Finset (V n)) (j : Bool) : Finset (V n) :=
  univ.filter fun v => ∃ d ∈ D, ∃ k ≤ n, ∀ i ∈ J (!j), v i = cutv k d i

lemma mem_Wreg {j : Bool} {v : V n} :
    v ∈ Wreg J D j ↔ ∃ d ∈ D, ∃ k ≤ n, ∀ i ∈ J (!j), v i = cutv k d i := by
  classical
  simp [Wreg]

lemma Wreg_congr {j : Bool} {v w : V n} (h : ∀ i ∈ J (!j), v i = w i) :
    v ∈ Wreg J D j ↔ w ∈ Wreg J D j := by
  rw [mem_Wreg, mem_Wreg]
  constructor
  · rintro ⟨d, hd, k, hk, h'⟩
    exact ⟨d, hd, k, hk, fun i hi => (h i hi).symm.trans (h' i hi)⟩
  · rintro ⟨d, hd, k, hk, h'⟩
    exact ⟨d, hd, k, hk, fun i hi => (h i hi).trans (h' i hi)⟩

lemma mem_Wreg_fl {j : Bool} {i : Fin n} (hi : i ∉ J (!j)) (v : V n) :
    fl i v ∈ Wreg J D j ↔ v ∈ Wreg J D j :=
  Wreg_congr fun k hk => fl_ne (fun h : k = i => hi (h ▸ hk)) v

lemma subset_Wreg (j : Bool) : D ⊆ Wreg J D j := fun d hd =>
  mem_Wreg.2 ⟨d, hd, 0, Nat.zero_le _, fun i _ => by simp [cutv]⟩

/-- The region of the layer `x_s = j`. -/
noncomputable def Xreg (s : Fin n) (J : Bool → Finset (Fin n)) (D : Finset (V n)) (j : Bool) :
    Finset (V n) := (Wreg J D j).filter fun v => v s = j

lemma mem_Xreg {j : Bool} {v : V n} : v ∈ Xreg s J D j ↔ v ∈ Wreg J D j ∧ v s = j := by
  simp [Xreg]

lemma Xreg_fl (h : Dirs s J) {j : Bool} {i : Fin n} (hi : i ∈ J j) (v : V n) :
    fl i v ∈ Xreg s J D j ↔ v ∈ Xreg s J D j := by
  rw [mem_Xreg, mem_Xreg, mem_Wreg_fl (h.disj j i hi),
    fl_ne (fun h' : s = i => h.vert j (by rw [h']; exact hi))]

/-- The first `m` coordinates other than `s` are replaced by `false`. -/
private def slide (s : Fin n) (m : ℕ) (v : V n) : V n := fun i => if i ≠ s ∧ i.val < m then false else v i

private lemma slide_succ (s : Fin n) (m : ℕ) (hm : m < n) (v : V n) :
    slide s (m + 1) v = slide s m v ∨ slide s (m + 1) v = fl ⟨m, hm⟩ (slide s m v) := by
  by_cases h : slide s m v ⟨m, hm⟩ = slide s (m + 1) v ⟨m, hm⟩
  · left
    funext i
    by_cases hi : i = ⟨m, hm⟩
    · subst hi; exact h.symm
    · have : i.val ≠ m := fun h' => hi (Fin.ext h')
      have h1 : i.val < m + 1 ↔ i.val < m := by omega
      simp only [slide, h1]
  · right
    funext i
    by_cases hi : i = ⟨m, hm⟩
    · subst hi
      rw [fl_self]
      cases h1 : slide s m v ⟨m, hm⟩ <;> cases h2 : slide s (m + 1) v ⟨m, hm⟩ <;> simp_all
    · have : i.val ≠ m := fun h' => hi (Fin.ext h')
      have h1 : i.val < m + 1 ↔ i.val < m := by omega
      rw [fl_ne hi]
      simp only [slide, h1]

/-- **The region of a layer is connected**: a nonempty part of it that no direction leaves is the whole
region. -/
theorem Xreg_conn (h : Dirs s J) {j : Bool} {S : Finset (V n)} (hS : S ⊆ Xreg s J D j) (hne : S.Nonempty)
    (hc : ∀ v ∈ S, ∀ i, fl i v ∈ Xreg s J D j → fl i v ∈ S) : S = Xreg s J D j := by
  have hsl : ∀ v ∈ Xreg s J D j, ∀ m, slide s m v ∈ Xreg s J D j := by
    intro v hv m
    obtain ⟨hv, hvs⟩ := mem_Xreg.1 hv
    refine mem_Xreg.2 ⟨?_, by simp [slide, hvs]⟩
    obtain ⟨d, hd, k, hk, h'⟩ := mem_Wreg.1 hv
    refine mem_Wreg.2 ⟨d, hd, min n (max k m), min_le_left _ _, fun i hi => ?_⟩
    have his : i ≠ s := fun h' => h.vert _ (h' ▸ hi)
    have hin := i.2
    have := h' i hi
    simp only [slide, cutv, this, his, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> first | rfl | omega
  have hiff : ∀ v ∈ Xreg s J D j, ∀ m ≤ n, (v ∈ S ↔ slide s m v ∈ S) := by
    intro v hv m hm
    induction m with
    | zero =>
      have : slide s 0 v = v := by funext i; simp [slide]
      rw [this]
    | succ m ih =>
      rw [ih (by omega)]
      rcases slide_succ s m (by omega) v with e | e
      · rw [e]
      · have h1 := hsl v hv (m + 1)
        have h0 := hsl v hv m
        rw [e] at h1 ⊢
        refine ⟨fun h2 => hc _ h2 _ h1, fun h2 => ?_⟩
        have h3 := hc _ h2 ⟨m, by omega⟩
        rw [fl_fl] at h3
        exact h3 h0
  have hend : ∀ v ∈ Xreg s J D j, slide s n v = fun i => if i = s then j else false := by
    intro v hv
    funext i
    have := (mem_Xreg.1 hv).2
    by_cases hi : i = s
    · subst hi; simp [slide, this]
    · simp [slide, hi]
  obtain ⟨u, hu⟩ := hne
  refine Finset.Subset.antisymm hS fun v hv => ?_
  rw [hiff v hv n le_rfl, hend v hv, ← hend u (hS hu), ← hiff u (hS hu) n le_rfl]
  exact hu

/-- The region of a layer is covered by at most `|D| (n+1)` subcubes. -/
theorem exists_reps (h : Dirs s J) (D : Finset (V n)) (j : Bool) :
    ∃ Rep : Finset (V n), Rep.card ≤ D.card * (n + 1) ∧
      ∀ v ∈ Xreg s J D j, ∃ r ∈ Rep, v ∈ Fink.region (J j) r := by
  classical
  refine ⟨(D ×ˢ range (n + 1)).image fun q => Function.update (cutv q.2 q.1) s j, ?_, ?_⟩
  · refine card_image_le.trans_eq ?_
    rw [card_product, card_range]
  · intro v hv
    obtain ⟨hv, hvs⟩ := mem_Xreg.1 hv
    obtain ⟨d, hd, k, hk, h'⟩ := mem_Wreg.1 hv
    refine ⟨_, mem_image.2 ⟨(d, k), mem_product.2 ⟨hd, mem_range.2 (by omega)⟩, rfl⟩, ?_⟩
    rw [Fink.mem_region]
    intro i hi
    rcases h.other hi with rfl | hi'
    · simp [hvs]
    · have his : i ≠ s := fun h' => h.vert _ (h' ▸ hi')
      rw [Function.update_of_ne his]
      exact h' i hi'

/-- The core: the vertices that lie in both unions of subcubes. -/
noncomputable def Core (J : Bool → Finset (Fin n)) (D : Finset (V n)) : Finset (V n) :=
  Wreg J D true ∩ Wreg J D false

lemma mem_Core {v : V n} : v ∈ Core J D ↔ ∀ j, v ∈ Wreg J D j := by
  simp [Core, Bool.forall_bool, and_comm]

lemma subset_Core : D ⊆ Core J D := fun _ hd => mem_Core.2 fun j => subset_Wreg j hd

theorem card_core_le (h : Dirs s J) (D : Finset (V n)) :
    (Core J D).card ≤ 2 * (D.card * (n + 1)) ^ 2 := by
  classical
  set P := D ×ˢ range (n + 1) with hP
  have h1 : Core J D ⊆ ((P ×ˢ P) ×ˢ (univ : Finset Bool)).image fun q i =>
      if i = s then q.2 else if i ∈ J false then cutv q.1.1.2 q.1.1.1 i else
        cutv q.1.2.2 q.1.2.1 i := by
    intro v hv
    obtain ⟨d, hd, k, hk, h1⟩ := mem_Wreg.1 (mem_Core.1 hv true)
    obtain ⟨d', hd', k', hk', h2⟩ := mem_Wreg.1 (mem_Core.1 hv false)
    refine mem_image.2 ⟨(((d, k), (d', k')), v s), ?_, ?_⟩
    · simp only [hP, mem_product, mem_range, mem_univ, and_true]
      exact ⟨⟨hd, by omega⟩, hd', by omega⟩
    · funext i
      by_cases his : i = s
      · subst his; simp
      · by_cases hi : i ∈ J false
        · simp only [his, hi, ite_true, ite_false]
          exact (h1 i hi).symm
        · simp only [his, hi, ite_false]
          exact (h2 i ((h.other hi).resolve_left his)).symm
  refine (card_le_card h1).trans (card_image_le.trans_eq ?_)
  rw [card_product, card_product, hP, card_product, card_range, card_univ, Fintype.card_bool]
  ring

/-- If there are fewer labels than words, some vertex lies in none of the two unions. -/
theorem exists_outside (h : Dirs s J) (D : Finset (V n))
    (hc : ∀ j, D.card * (n + 1) < 2 ^ (J j).card) : ∃ v : V n, ∀ j, v ∉ Wreg J D j := by
  classical
  have key : ∀ j, ∃ u : V n, u ∉ Wreg J D j := by
    intro j
    by_contra! hall
    have h1 : (Fink.region (J (!j)) (fun _ : Fin n => false)).card ≤ (D ×ˢ range (n + 1)).card := by
      have h2 : Fink.region (J (!j)) (fun _ : Fin n => false) ⊆ (D ×ˢ range (n + 1)).image
          fun q i => if i ∈ J (!j) then cutv q.2 q.1 i else false := by
        intro v hv
        rw [Fink.mem_region] at hv
        obtain ⟨d, hd, k, hk, h'⟩ := mem_Wreg.1 (hall v)
        refine mem_image.2 ⟨(d, k), mem_product.2 ⟨hd, mem_range.2 (by omega)⟩, ?_⟩
        funext i
        by_cases hi : i ∈ J (!j)
        · simp only [hi, ite_true]; exact (h' i hi).symm
        · simp only [hi, ite_false]; exact (hv i hi).symm
      exact (card_le_card h2).trans card_image_le
    rw [Fink.card_region, card_product, card_range] at h1
    exact absurd (hc (!j)) (not_lt.2 h1)
  obtain ⟨u, hu⟩ := key true
  obtain ⟨w, hw⟩ := key false
  refine ⟨fun i => if i ∈ J false then u i else w i, fun j => ?_⟩
  cases j with
  | true =>
    rw [Wreg_congr (w := u) fun i hi => by simp [show i ∈ J false from hi]]
    exact hu
  | false =>
    have : ∀ i ∈ J (!false), i ∉ J false := fun i hi => h.disj true i hi
    rw [Wreg_congr (w := w) fun i hi => by simp [this i hi]]
    exact hw

end Combined.FewHoles
