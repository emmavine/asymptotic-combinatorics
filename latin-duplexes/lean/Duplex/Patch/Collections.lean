module

public import Duplex.Patch.Data
public import Duplex.PartialSums.Instance

@[expose] public section

/-!
# Entries of a collection: many disjoint ones, a pivot, or few

The entries of a collection are sorted into the boxes of a grid of values. A box is abundant if it contains `H` disjoint
cells. An entry of another box has a pivot if one of its letters is on at least `10 H` entries of the box. The other entries
are scarce: at most `30 H ^ 2` in each box. At the initial level, almost all of them are near partial sums.
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell ι : Type*} (A : Cell → Finset V) (ent : Finset Cell) (key : Cell → ι) (H : ℕ)

/-- The entries of a box. -/
def inBox (β : ι) : Finset Cell := {e ∈ ent | key e = β}

def Abundant (β : ι) : Prop := ∃ F ⊆ inBox ent key β, H ≤ #F ∧ (F : Set Cell).PairwiseDisjoint A

/-- Number of entries of the box at a letter. -/
def boxDeg (β : ι) (u : V) : ℕ := #{e ∈ inBox ent key β | u ∈ A e}

/-- The pivot, if there is one. -/
def pick (e : Cell) : Option V :=
  if h : ¬ Abundant A ent key H (key e) ∧ ∃ u ∈ A e, 10 * H ≤ boxDeg A ent key (key e) u then some h.2.choose else none

def Scarce (e : Cell) : Prop :=
  ¬ Abundant A ent key H (key e) ∧ ∀ u ∈ A e, boxDeg A ent key (key e) u < 10 * H

variable {A ent key H}

theorem pick_scarce {e : Cell} (h : Scarce A ent key H e) : pick A ent key H e = none :=
  dif_neg fun h' => by
    obtain ⟨u, hu, h1⟩ := h'.2
    exact absurd (h.2 u hu) (not_lt.mpr h1)

theorem pick_some {e : Cell} {u : V} (h : pick A ent key H e = some u) :
    ¬ Abundant A ent key H (key e) ∧ u ∈ A e ∧ 10 * H ≤ boxDeg A ent key (key e) u := by
  unfold pick at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact ⟨h'.1, h'.2.choose_spec⟩

/-- An entry which is not scarce has many entries of its box which are disjoint except for the pivot. -/
theorem many_of_not_scarce (hl : ∀ e e' v w, v ≠ w → v ∈ A e → w ∈ A e → v ∈ A e' → w ∈ A e' → e = e') {e : Cell}
    (h : ¬ Scarce A ent key H e) : ∃ F ⊆ ent, H ≤ #F ∧
      (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → A e₁ ∩ A e₂ ⊆ (pick A ent key H e).toFinset) ∧ ∀ e' ∈ F, key e' = key e := by
  by_cases ha : Abundant A ent key H (key e)
  · obtain ⟨F, h1, h2, h3⟩ := ha
    refine ⟨F, fun e' he' => (mem_filter.mp (h1 he')).1, h2, fun e₁ he₁ e₂ he₂ hne => ?_,
      fun e' he' => (mem_filter.mp (h1 he')).2⟩
    rw [disjoint_iff_inter_eq_empty.mp (h3 he₁ he₂ hne)]
    exact empty_subset _
  · have hu : ∃ u ∈ A e, 10 * H ≤ boxDeg A ent key (key e) u := by
      by_contra! hn
      exact h ⟨ha, hn⟩
    have hp : pick A ent key H e = some (⟨ha, hu⟩ : _ ∧ _).2.choose := dif_pos ⟨ha, hu⟩
    obtain ⟨-, -, hd⟩ := pick_some hp
    generalize Exists.choose _ = u at hp hd
    refine ⟨{e' ∈ inBox ent key (key e) | u ∈ A e'}, fun e' he' => (mem_filter.mp (mem_filter.mp he').1).1,
      le_trans (by omega) hd, fun e₁ he₁ e₂ he₂ hne w hw => ?_, fun e' he' => (mem_filter.mp (mem_filter.mp he').1).2⟩
    rw [hp, Option.toFinset_some, mem_singleton]
    by_contra hwu
    exact hne (hl e₁ e₂ u w (Ne.symm hwu) (mem_filter.mp he₁).2 (mem_inter.mp hw).1 (mem_filter.mp he₂).2
      (mem_inter.mp hw).2)

/-- The letters of a maximal disjoint family meet all the cells of the box. -/
theorem exists_cover (h3 : ∀ e, #(A e) ≤ 3) {β : ι} (ha : ¬ Abundant A ent key H β) :
    ∃ S : Finset V, #S ≤ 3 * H ∧ ∀ e ∈ inBox ent key β, (A e).Nonempty → ¬ Disjoint (A e) S := by
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    ((inBox ent key β).powerset.filter fun F : Finset Cell => (F : Set Cell).PairwiseDisjoint A) card ⟨∅, by simp⟩
  obtain ⟨hM, hd⟩ := mem_filter.mp hM
  have hM := mem_powerset.mp hM
  have hH : #M < H := not_le.mp fun h => ha ⟨M, hM, h, hd⟩
  refine ⟨M.biUnion A, (card_biUnion_le_card_mul _ _ 3 fun e _ => h3 e).trans (by omega), fun e he hne hdis => ?_⟩
  have h1 : ∀ e' ∈ M, Disjoint (A e) (A e') := fun e' he' =>
    hdis.mono_right (subset_biUnion_of_mem A he')
  have h2 : e ∉ M := fun h => hne.ne_empty (disjoint_self_iff_empty _ |>.mp (h1 e h))
  have h4 := hmax (insert e M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hM), by
    rw [coe_insert]
    exact hd.insert fun e' he' _ => h1 e' he'⟩)
  rw [card_insert_of_notMem h2] at h4
  omega

/-- At most `30 H ^ 2` scarce entries in a box. -/
theorem card_scarce_le (h3 : ∀ e, #(A e) ≤ 3) (h0 : ∀ e, (A e).Nonempty) (β : ι) :
    #{e ∈ ent | key e = β ∧ Scarce A ent key H e} ≤ 30 * H ^ 2 := by
  by_cases ha : Abundant A ent key H β
  · rw [filter_eq_empty_iff.mpr]
    · simp
    · rintro e - ⟨rfl, h⟩
      exact h.1 ha
  · obtain ⟨S, hS, hc⟩ := exists_cover h3 ha
    have h1 : ({e ∈ ent | key e = β ∧ Scarce A ent key H e} : Finset Cell) ⊆
        ({u ∈ S | boxDeg A ent key β u < 10 * H} : Finset V).biUnion fun u => {e ∈ inBox ent key β | u ∈ A e} := by
      intro e he
      obtain ⟨he₁, rfl, hs⟩ := mem_filter.mp he
      have hb : e ∈ inBox ent key (key e) := mem_filter.mpr ⟨he₁, rfl⟩
      obtain ⟨u, hu, huS⟩ := not_disjoint_iff.mp (hc e hb (h0 e))
      exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huS, hs.2 u hu⟩, mem_filter.mpr ⟨hb, hu⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (10 * H) fun u hu =>
      (mem_filter.mp hu).2.le).trans ?_)
    have h2 : #({u ∈ S | boxDeg A ent key β u < 10 * H} : Finset V) ≤ 3 * H := (card_filter_le _ _).trans hS
    calc _ ≤ 3 * H * (10 * H) := Nat.mul_le_mul_right _ h2
      _ = 30 * H ^ 2 := by ring

/-- At most `3 H` pivots in a box which is not abundant. -/
theorem card_pivots_le [Fintype V] (h3 : ∀ e, #(A e) ≤ 3) (hH : 0 < H)
    (hl : ∀ e e' v w, v ≠ w → v ∈ A e → w ∈ A e → v ∈ A e' → w ∈ A e' → e = e') {β : ι}
    (ha : ¬ Abundant A ent key H β) : #{u | 10 * H ≤ boxDeg A ent key β u} ≤ 3 * H := by
  obtain ⟨S, hS, hc⟩ := exists_cover h3 ha
  refine (card_le_card fun u hu => ?_).trans hS
  by_contra huS
  have hu := (mem_filter.mp hu).2
  have h1 : ∀ e ∈ ({e ∈ inBox ent key β | u ∈ A e} : Finset Cell), ∃ w ∈ S, w ∈ A e := fun e he => by
    obtain ⟨he, hue⟩ := mem_filter.mp he
    obtain ⟨w, hw, hwS⟩ := not_disjoint_iff.mp (hc e he ⟨u, hue⟩)
    exact ⟨w, hwS, hw⟩
  have h2 : Nonempty V := ⟨u⟩
  choose! w hw hwA using h1
  have h4 : #({e ∈ inBox ent key β | u ∈ A e} : Finset Cell) ≤ #S :=
    card_le_card_of_injOn w (fun e he => hw e he) fun e he e' he' heq => by
      have hwu : u ≠ w e := fun h => huS (h ▸ hw e he)
      refine hl e e' u (w e) hwu (mem_filter.mp he).2 (hwA e he) (mem_filter.mp he').2 ?_
      rw [heq]
      exact hwA e' he'
  unfold boxDeg at hu
  omega

end

noncomputable section

variable {E : Exps} {n : ℕ} {η Q : ℝ}

/-- **Scarce entries at the initial level.** With at most `n K` boxes, at most `16` boxes near a value, and degrees at most
`n ^ (1 - Δ)`, all but `n / K ^ 2` scarce entries have the property `scarce` of `Request.Valid`. The excluded entries do not
depend on the forbidden letters. -/
theorem scarce_sums (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : 130 ≤ Q) {V Cell G : Type} [Fintype V]
    [AddCommGroup G] {A : Cell → Finset V} (h3 : ∀ e, #(A e) = 3) {ent : Finset Cell} (b : Cell → G) (near : Set G)
    {M₀ : ℕ} (box : G → Fin M₀) (hsymm : ∀ g ∈ near, -g ∈ near) (hbox : ∀ g h, box g = box h → g - h ∈ near)
    (hnear : ∀ g, #{β | ∃ g', box g' = β ∧ g' - g ∈ near} ≤ 16)
    (hdeg : ∀ v, (#{e ∈ ent | v ∈ A e} : ℝ) ≤ n ^ᵣ (1 - E.Δ)) (hM : (M₀ : ℝ) ≤ n * n ^ᵣ (2 * E.s₀)) :
    ∃ Bad ⊆ ent, (#Bad : ℝ) < n / n ^ᵣ (4 * E.s₀) ∧
      ∀ e ∈ ent, Scarce A ent (fun e => box (b e)) ⌈room E n 0⌉₊ e → e ∉ Bad → ∀ W : Finset V,
        (#W : ℝ) ≤ n ^ᵣ (54 * E.s₀) → ∃ J ⊆ ent, (#J : ℝ) ≤ n ^ᵣ (36 * E.s₀) ∧ (∀ e ∈ J, Disjoint (A e) W) ∧
          (J : Set Cell).PairwiseDisjoint A ∧ ∑ e' ∈ J, b e' - b e ∈ near := by
  generalize hHdef : ⌈room E n 0⌉₊ = H
  obtain ⟨R, hR⟩ : ∃ R : Finset Cell, ∀ e, e ∈ R ↔ e ∈ ent ∧ Scarce A ent (fun e => box (b e)) H e :=
    ⟨{e ∈ ent | Scarce A ent (fun e => box (b e)) H e}, fun e => mem_filter⟩
  have hne : ∀ e, (A e).Nonempty := fun e => card_pos.mp (by rw [h3 e]; norm_num)
  have e2 : Sums.side E n ^ 2 = n ^ᵣ (4 * E.s₀) := by rw [Sums.side, h.pow]; congr 1; push_cast; ring
  have e18 : Sums.side E n ^ 18 = n ^ᵣ (36 * E.s₀) := by rw [Sums.side, h.pow]; congr 1; push_cast; ring
  have e27 : Sums.side E n ^ 27 = n ^ᵣ (54 * E.s₀) := by rw [Sums.side, h.pow]; congr 1; push_cast; ring
  have hH : (H : ℝ) ≤ n ^ᵣ (E.s₀ + 20 * E.b + η) :=
    hHdef ▸ h.le_ceil (a := E.s₀ + 20 * E.b) (by rw [room, E.s_zero]) (by expo E) le_rfl
  have hHb : (30 : ℝ) * H ^ 2 ≤ n ^ᵣ (4 * E.s₀) :=
    h.le_const_mul (by linarith) (h.le_pow 2 hH (Nat.cast_nonneg _) le_rfl) (by positivity) (by expo E)
  have hL : ∀ g, #{i : R | b i - g ∈ near} ≤ 16 * (30 * H ^ 2) := fun g => by
    have h1 : ({i : R | b i - g ∈ near} : Finset R).map (Function.Embedding.subtype _) ⊆
        ({β | ∃ g', box g' = β ∧ g' - g ∈ near} : Finset (Fin M₀)).biUnion fun β =>
          {e ∈ ent | box (b e) = β ∧ Scarce A ent (fun e => box (b e)) H e} := fun e he => by
      obtain ⟨⟨e, heR⟩, hi, rfl⟩ := mem_map.mp he
      obtain ⟨he, hs⟩ := (hR e).mp heR
      exact mem_biUnion.mpr ⟨box (b e), mem_filter.mpr ⟨mem_univ _, b e, rfl, (mem_filter.mp hi).2⟩,
        mem_filter.mpr ⟨he, rfl, hs⟩⟩
    have c1 := card_le_card h1
    rw [card_map] at c1
    have c2 : ∀ β, #{e ∈ ent | box (b e) = β ∧ Scarce A ent (fun e => box (b e)) H e} ≤ 30 * H ^ 2 := fun β => by
      convert card_scarce_le (ent := ent) (H := H) (key := fun e => box (b e)) (fun e => (h3 e).le) hne β
    have c3 := card_biUnion_le_card_mul ({β | ∃ g', box g' = β ∧ g' - g ∈ near} : Finset (Fin M₀))
      (fun β => {e ∈ ent | box (b e) = β ∧ Scarce A ent (fun e => box (b e)) H e}) (30 * H ^ 2) fun β _ => c2 β
    exact c1.trans (c3.trans (Nat.mul_le_mul_right (30 * H ^ 2) (hnear g)))
  have hD : ∀ v, #{i : R | v ∈ A i} ≤ ⌊n ^ᵣ (1 - E.Δ)⌋₊ := fun v => by
    rw [← card_map (Function.Embedding.subtype _)]
    refine (card_le_card fun e he => ?_).trans (Nat.le_floor (hdeg v))
    obtain ⟨⟨e, heR⟩, hi, rfl⟩ := mem_map.mp he
    exact mem_filter.mpr ⟨((hR e).mp heR).1, (mem_filter.mp hi).2⟩
  obtain ⟨Bad, hB, hgood⟩ := Sums.partialSums_scale h hη (by linarith) (I := R) (fun i => A i) (fun i => b i) near box
    (fun i => ⟨hne i, (h3 i).le⟩) hsymm hbox hL hD hM (by
      rw [e2]; push_cast; linarith) (Nat.floor_le (h.pos _).le)
  refine ⟨Bad.map (Function.Embedding.subtype _), fun e he => ?_, by rw [card_map, ← e2]; exact hB,
    fun e he hs hb W hW => ?_⟩
  · obtain ⟨⟨e, heR⟩, -, rfl⟩ := mem_map.mp he
    exact ((hR e).mp heR).1
  · have heR : e ∈ R := (hR e).mpr ⟨he, hs⟩
    obtain ⟨J, -, h1, h2, h4, h5⟩ := hgood ⟨e, heR⟩
      (fun hb' => hb (mem_map.mpr ⟨⟨e, heR⟩, hb', rfl⟩)) W (by rw [e27]; exact hW)
    refine ⟨J.map (Function.Embedding.subtype _), fun e' he' => ?_, by rw [card_map, ← e18]; exact h1,
      fun e' he' => ?_, ?_, ?_⟩
    · obtain ⟨⟨e', h6⟩, -, rfl⟩ := mem_map.mp he'
      exact ((hR e').mp h6).1
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp he'
      exact h2 i hi
    · rintro e₁ he₁ e₂ he₂ hne'
      obtain ⟨i₁, hi₁, rfl⟩ := mem_map.mp he₁
      obtain ⟨i₂, hi₂, rfl⟩ := mem_map.mp he₂
      exact h4 hi₁ hi₂ fun h7 => hne' (by rw [h7])
    · rw [sum_map]
      exact h5

end

end Duplex.Patch
