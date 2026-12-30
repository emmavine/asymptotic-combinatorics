module

public import Decomp.Reserve.Basic

@[expose] public section

/-!
# The second phase: distribution of the remaining arcs among the colours

`dr` is what the first phase has left of the deterministic arcs and of the skips. The remaining arcs are divided into pieces (`Pc`), which are regular bipartite graphs;
`exists_factors` gives one permutation for each colour.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

/-- The number of the colours of group `≥ j`. -/
def hhf {T : ℕ} (h w r : ℕ) (fd : Fin T → ℕ) (j : ℕ) : ℕ := if j = 0 then h - w else if hj : j < T then fd ⟨j, hj⟩ else r

/-- The numerical conditions of the second phase; `w = p - (q + b)`. -/
structure NumB {T : ℕ} (h w r : ℕ) (fd : Fin T → ℕ) : Prop where
  deg : ∀ j, fd j + w ≤ h
  three : w + 3 ≤ h
  mono : ∀ j < T, hhf h w r fd (j + 1) ≤ hhf h w r fd j
  aux : r + 2 ≤ hhf h w r fd (T - 1)

/-- The kinds of pieces: ordinary transitions with the skips, deterministic and free parts of the decisive transitions, designated matchings and the rest of the windows. -/
inductive Pc (T r : ℕ) : Type
  | ord
  | det (j : Fin T)
  | fre (j : Fin T)
  | win (j : Fin r) (i : Fin 3)
  | rest (j : Fin r)

variable {V U C : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p} {copies : L.Ty → Finset (Commutator.Vertex → V)} {l : Fin T}

/-- The stage `s` is in the window `j`. -/
def InWin (L : Layout T) (j : Fin L.r) (s : ℕ) : Prop := L.wa j ≤ s ∧ s < L.wa j + 1883

lemma InWin.unique {j j' : Fin L.r} {s : ℕ} (h1 : InWin L j s) (h2 : InWin L j' s) : j = j' := by
  by_contra c
  unfold InWin at h1 h2
  rcases L.wa_disj _ _ c with h | h <;> omega

/-- The stages of the rows of a piece. -/
def At (L : Layout T) : Pc T L.r → ℕ → Prop
  | .ord, s => T ≤ s ∧ ¬ IsWin L s
  | .det j, s => s = j
  | .fre j, s => s = j
  | .win j _, s => InWin L j s
  | .rest j, s => InWin L j s

/-- The colours of a piece; `co j` are the three special colours of the window `j`. -/
def CSet {r : ℕ} (g : C → ℕ) (co : Fin r → Fin 3 → C) : Pc T r → Set C
  | .ord => Set.univ
  | .det j => {c | g c < j}
  | .fre j => {c | (j : ℕ) ≤ g c}
  | .win j i => {co j i}
  | .rest j => (Set.range (co j))ᶜ

/-- The arcs of a piece. -/
def Rel (cell : V → L.Cell) (S : Sk V U p) (mt : Fin 3 → V → V) (dr : V → V → Prop) : Pc T L.r → V → V → Prop
  | .ord, x, y => (T ≤ ((cell x).1 : ℕ) ∧ ¬ IsWin L (cell x).1) ∧ dr x y
  | .det j, x, y => ((cell x).1 : ℕ) = j ∧ 0 < (j : ℕ) ∧ dr x y
  | .fre j, x, y => ((cell x).1 : ℕ) = j ∧ (S.fre x y ∨ ((j : ℕ) = 0 ∧ dr x y))
  | .win j i, x, y => InWin L j (cell x).1 ∧ mt i x = y
  | .rest j, x, y => InWin L j (cell x).1 ∧ dr x y

/-- The stage from which the arcs to `y` come. -/
def pd (cell : V → L.Cell) (y : V) : Fin L.K := (cell y).1 - 1

lemma pd_iff {y : V} {s : Fin L.K} : pd cell y = s ↔ (cell y).1 = s + 1 := sub_eq_iff_eq_add

/-- What the first phase has left. -/
structure Rem (S : Sk V U p) (dr : V → V → Prop) (w : ℕ) : Prop where
  sub : ∀ x y, dr x y → S.ds x y
  out : ∀ x, {y | dr x y}.ncard + w = {y | S.ds x y}.ncard
  inn : ∀ y, {x | dr x y}.ncard + w = {x | S.ds x y}.ncard

/-- Every colour uses exactly one piece at every stage. -/
lemma piece_unique (hgeo : Geo L e z₀) (g : C → ℕ) (co : Fin L.r → Fin 3 → C) (hco : ∀ j, Function.Injective (co j)) (c : C) (s : ℕ) :
    ∃! π : Pc T L.r, c ∈ CSet g co π ∧ At L π s := by
  by_cases h1 : s < T
  · have nw : ∀ j, ¬ InWin L j s := fun j hj => by have := (show IsWin L s from ⟨j, hj⟩).ge hgeo; omega
    by_cases h2 : g c < s
    · refine ⟨.det ⟨s, h1⟩, ⟨h2, rfl⟩, ?_⟩
      rintro (_ | j | j | ⟨j, i⟩ | j) ⟨k1, k2⟩
      · exact absurd k2.1 (by omega)
      · have k2 : s = j := k2
        exact congrArg _ (Fin.ext k2.symm)
      · have k2 : s = j := k2
        have k1 : (j : ℕ) ≤ g c := k1
        omega
      · exact absurd k2 (nw j)
      · exact absurd k2 (nw j)
    · refine ⟨.fre ⟨s, h1⟩, ⟨not_lt.1 h2, rfl⟩, ?_⟩
      rintro (_ | j | j | ⟨j, i⟩ | j) ⟨k1, k2⟩
      · exact absurd k2.1 (by omega)
      · have k2 : s = j := k2
        have k1 : g c < (j : ℕ) := k1
        omega
      · have k2 : s = j := k2
        exact congrArg _ (Fin.ext k2.symm)
      · exact absurd k2 (nw j)
      · exact absurd k2 (nw j)
  · have nT : ∀ j : Fin T, s ≠ j := fun j => by have := j.2; omega
    by_cases h2 : IsWin L s
    · obtain ⟨j, hj⟩ := h2
      by_cases h3 : ∃ i, co j i = c
      · obtain ⟨i, rfl⟩ := h3
        refine ⟨.win j i, ⟨rfl, hj⟩, ?_⟩
        rintro (_ | j' | j' | ⟨j', i'⟩ | j') ⟨k1, k2⟩
        · exact absurd ⟨j, hj⟩ k2.2
        · exact absurd k2 (nT j')
        · exact absurd k2 (nT j')
        · obtain rfl := InWin.unique k2 hj
          have k1 : co j' i = co j' i' := k1
          rw [hco j' k1]
        · obtain rfl := InWin.unique k2 hj
          exact absurd ⟨i, rfl⟩ k1
      · refine ⟨.rest j, ⟨h3, hj⟩, ?_⟩
        rintro (_ | j' | j' | ⟨j', i'⟩ | j') ⟨k1, k2⟩
        · exact absurd ⟨j, hj⟩ k2.2
        · exact absurd k2 (nT j')
        · exact absurd k2 (nT j')
        · obtain rfl := InWin.unique k2 hj
          have k1 : c = co j' i' := k1
          exact absurd ⟨i', k1.symm⟩ h3
        · obtain rfl := InWin.unique k2 hj; rfl
    · refine ⟨.ord, ⟨trivial, not_lt.1 h1, h2⟩, ?_⟩
      rintro (_ | j' | j' | ⟨j', i'⟩ | j') ⟨k1, k2⟩
      · rfl
      · exact absurd k2 (nT j')
      · exact absurd k2 (nT j')
      · exact absurd ⟨j', k2⟩ h2
      · exact absurd ⟨j', k2⟩ h2

/-- The number of vertices of a stage without short level. -/
lemma stage_card (hsize : ∀ x, #{v | lv cell v = x} + (if x ∈ L.Sh then L.t else 0) = 30 * L.u) (s : Fin L.K) (hs : ∀ x ∈ L.Sh, x.1 ≠ s) :
    #{v | (cell v).1 = s} = 3 ^ T * (30 * L.u) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun v => (cell v).2.1) (t := univ) fun _ _ => mem_univ _]
  have : ∀ z : Word T, #{v ∈ ({v | (cell v).1 = s} : Finset V) | (cell v).2.1 = z} = 30 * L.u := by
    intro z
    have h1 := hsize (s, z)
    rw [if_neg fun h => hs _ h rfl, add_zero] at h1
    rw [← h1]; congr 1; ext v
    simp only [mem_filter, mem_univ, true_and, lv, Prod.mk.injEq]
  rw [sum_congr rfl fun z _ => this z, sum_const, card_univ, Layout.card_word, smul_eq_mul]

namespace Skel

variable (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S)
include H

/-- The designated matchings are onto the next stage. -/
lemma win_surj (N : Network G cell copies l mt) {j : Fin L.r} {s : Fin L.K} (hs : InWin L j s) (i : Fin 3) {y : V} (hy : (cell y).1 = s + 1) :
    ∃ x, (cell x).1 = s ∧ mt i x = y := by
  classical
  have hw := (show IsWin L s from ⟨j, hs⟩).ge H.geo
  have v1 := val_next' H.K2 hw.2
  have e2 := H.geo.e12
  have c1 := stage_card H.size s fun x hx h => by have := ((H.geo.sh x).1 hx).1; rw [h] at this; omega
  have c2 := stage_card H.size (s + 1) fun x hx h => by have := ((H.geo.sh x).1 hx).1; rw [h, v1] at this; omega
  have inW : ∀ x, (cell x).1 = s → InW cell j x := fun x hx => by unfold InW sg'; rw [hx]; exact hs
  have sub : (({v | (cell v).1 = s} : Finset V).image (mt i)) ⊆ ({v | (cell v).1 = s + 1} : Finset V) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have hx := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, Fin.ext ?_⟩
    have := N.stage j x (inW x hx) i
    unfold sg' at this
    rw [this, v1, hx]
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn, c1, c2]
    intro x hx x' hx' h
    exact N.inj j x x' (inW x (mem_filter.1 hx).2) (inW x' (mem_filter.1 hx').2) i h)
  have : y ∈ ({v | (cell v).1 = s + 1} : Finset V) := mem_filter.2 ⟨mem_univ _, hy⟩
  rw [← eq] at this
  obtain ⟨x, hx, h⟩ := mem_image.1 this
  exact ⟨x, (mem_filter.1 hx).2, h⟩

/-- The stages of the ends of a deterministic arc or of a skip. -/
lemma ds_stage {x y : V} (hd : S.ds x y) : pd cell y = (cell x).1 ∨ (((cell x).1 : ℕ) = T + 1 ∧ (pd cell y : ℕ) = T + 1 + e) := by
  rcases hd with hd | hd
  · exact .inl (pd_iff.2 (H.det_stage hd))
  · obtain ⟨h1, h2, -⟩ := H.skp_stage hd
    refine .inr ⟨h1, ?_⟩
    have g1 := H.geo.big; have g2 := H.geo.e12
    have : pd cell y = ⟨T + 1 + e, by omega⟩ := pd_iff.2 (Fin.ext (by rw [val_next' H.K2 (by simp only; omega), h2]; simp only; omega))
    rw [this]

lemma des_stage (N : Network G cell copies l mt) {j : Fin L.r} {x : V} (hx : InWin L j (cell x).1) (i : Fin 3) : pd cell (mt i x) = (cell x).1 := by
  have h1 : sg' cell (mt i x) = sg' cell x + 1 := N.stage j x hx i
  exact pd_iff.2 (Fin.ext (by rw [val_next' H.K2 ((show IsWin L _ from ⟨j, hx⟩).ge H.geo).2]; exact h1))

lemma fre_stage {x y : V} (hf : S.fre x y) : pd cell y = (cell x).1 := by
  obtain ⟨j, h1, h2, -⟩ := H.fre_lv x y hf
  have := H.geo.big; have := j.2
  exact pd_iff.2 (Fin.ext (by rw [val_next' H.K2 (by omega), h2, h1]))

/-- The stages of the ends of an arc of a piece. -/
lemma rel_stage (N : Network G cell copies l mt) {dr : V → V → Prop} {w : ℕ} (R : Rem S dr w) (π : Pc T L.r) {x y : V} (hr : Rel cell S mt dr π x y) :
    At L π (cell x).1 ∧ At L π (pd cell y) := by
  have low : ∀ s : ℕ, s ≤ T + 3 → ¬ IsWin L s := fun s hs h => by have := h.ge H.geo; omega
  have g2 := H.geo.e12
  rcases π with _ | j | j | ⟨j, i⟩ | j
  · refine ⟨hr.1, ?_⟩
    rcases H.ds_stage (R.sub _ _ hr.2) with h1 | ⟨h1, h2⟩
    · rw [h1]; exact hr.1
    · rw [h2]; exact ⟨by omega, low _ (by omega)⟩
  · refine ⟨hr.1, ?_⟩
    rcases H.ds_stage (R.sub _ _ hr.2.2) with h1 | ⟨h1, h2⟩
    · rw [h1]; exact hr.1
    · have := hr.1; have := j.2; omega
  · refine ⟨hr.1, ?_⟩
    rcases hr.2 with h | ⟨-, h⟩
    · rw [H.fre_stage h]; exact hr.1
    · rcases H.ds_stage (R.sub _ _ h) with h1 | ⟨h1, h2⟩
      · rw [h1]; exact hr.1
      · have := hr.1; have := j.2; omega
  · obtain ⟨h1, rfl⟩ := hr
    exact ⟨h1, by rw [H.des_stage N h1]; exact h1⟩
  · refine ⟨hr.1, ?_⟩
    rcases H.ds_stage (R.sub _ _ hr.2) with h1 | ⟨h1, h2⟩
    · rw [h1]; exact hr.1
    · have h3 := (show IsWin L _ from ⟨j, hr.1⟩).ge H.geo; omega

end Skel

end

end Decomp.Reserve
