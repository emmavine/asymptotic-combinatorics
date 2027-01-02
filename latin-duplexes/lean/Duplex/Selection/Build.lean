module

public import Duplex.Selection.Output
public import Duplex.Selection.Layers

@[expose] public section

/-!
# The construction of the output
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {F₀ : Finset (Cell n)}
  {I : Finset (Letter n)} {m : ℕ} {q : ℕ → State L}

/-- The letters whose stars are removed in the layer `i`. -/
def stars (q : ℕ → State L) (i : ℕ) : Finset (Letter n) := if i = 0 then (q 0).P.X else (q i).P.X \ (q 0).P.X

theorem mem_part {α : Type*} [Fintype α] {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst univ ↔ p a := by simp

theorem mem_sub_part {α : Type*} {W : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst W ↔ a ∈ W ∧ p a := mem_filter

theorem mem_family {α β : Type*} {inst : DecidableEq β} {W : Finset α} {t : α → Finset β} {b : β} :
    b ∈ @Finset.biUnion α β inst W t ↔ ∃ a ∈ W, b ∈ t a := mem_biUnion

namespace History

variable (hq : History K E η F₀ I m q)
include hq

theorem stars_sub {i : ℕ} (hi : i ≤ m) : stars q i ⊆ (q m).P.X := by
  unfold stars
  split_ifs
  · exact (hq.le_le (Nat.zero_le m) le_rfl).X
  · exact sdiff_subset.trans (hq.le_le hi le_rfl).X

theorem mem_stars {v : Letter n} : (∃ i ≤ m, v ∈ stars q i) ↔ v ∈ (q m).P.X := by
  refine ⟨fun ⟨i, hi, h1⟩ => hq.stars_sub hi h1, fun h1 => ?_⟩
  by_cases h2 : v ∈ (q 0).P.X
  · exact ⟨0, Nat.zero_le _, by rw [stars, if_pos rfl]; exact h2⟩
  · refine ⟨m, le_rfl, ?_⟩
    rw [stars, if_neg fun h => h2 (by rwa [h] at h1)]
    exact mem_sdiff.mpr ⟨h1, h2⟩

/-- **The layers of removed cells and letters.** -/
def selection (H : Setting K E η Q J h) : Exchange.Selection (Exchange.ofLatin H.square) E where
  m := m
  F := (q m).P.F
  R i := (q i).P.R
  X := stars q
  dom i := dom K (q i).P
  m_le := (hq.valid m le_rfl).layer
  card_F := (hq.valid m le_rfl).budget.sizes.card_F
  anti i j hij hj := (hq.le_le hij hj).dom
  off i hi e he := by
    obtain ⟨h1, h2⟩ := (mem_dom.mp he).1
    exact ⟨fun h => h1 ((hq.le_le hi le_rfl).R h), h2.mono_right (hq.stars_sub hi)⟩
  seen i hi f hf e h1 h2 := by
    refine mem_dom.mpr ⟨⟨(h2 i le_rfl).1, disjoint_left.mpr fun v hv hX => ?_⟩, .inr ⟨f, (hq.le_le hi le_rfl).F hf, fun h => h1 h.symm⟩⟩
    by_cases h3 : v ∈ (q 0).P.X
    · exact disjoint_left.mp (h2 0 (Nat.zero_le _)).2 hv (by rw [stars, if_pos rfl]; exact h3)
    · refine disjoint_left.mp (h2 i le_rfl).2 hv ?_
      rw [stars, if_neg fun h => h3 (by rwa [h] at hX)]
      exact mem_sdiff.mpr ⟨hX, h3⟩
  card_R i hi := by
    have hv := hq.valid i hi
    have h1 := H.rank_le hv.layer (by linarith [hv.length H] : ((q i).p : ℝ) ≤ 4 * Real.log n + 1) hv.cuts ((hv.tests H).trans (Nat.le_succ _))
    have hη := H.margin
    have hη0 := H.eta
    exact hv.budget.card_R.trans (H.large.le_mul (a := 7 * η) (by linarith) le_rfl (H.large.pos _).le (by expo E))
  card_X₀ := by
    have hv := hq.valid 0 (Nat.zero_le _)
    have h1 := H.rank_le hv.layer (by linarith [hv.length H] : ((q 0).p : ℝ) ≤ 4 * Real.log n + 1) hv.cuts ((hv.tests H).trans (Nat.le_succ _))
    have hη := H.margin
    have h2 := hv.budget.card_X
    rw [hq.zero, sdiff_empty] at h2
    rw [stars, if_pos rfl]
    refine h2.trans (H.large.le_mul h1 le_rfl (H.large.pos _).le ?_)
    rw [E.s_zero, cap, if_pos rfl]
    expo E
  card_X i hi h0 := by
    have hv := hq.valid i hi
    have h1 := H.rank_le hv.layer (by linarith [hv.length H] : ((q i).p : ℝ) ≤ 4 * Real.log n + 1) hv.cuts ((hv.tests H).trans (Nat.le_succ _))
    have hη := H.margin
    have h2 := hv.budget.card_X
    rw [hq.later i hi h0] at h2
    rw [stars, if_neg h0.ne']
    refine h2.trans (H.large.le_mul h1 le_rfl (H.large.pos _).le ?_)
    rw [cap, if_neg h0.ne']
    expo E
  deg_R₀ v hv := by
    have h1 := (hq.valid 0 (Nat.zero_le _)).budget.deg v (by rwa [stars, if_pos rfl] at hv)
    rw [cap, if_pos rfl] at h1
    exact (Nat.cast_le.mpr (card_le_card fun e he => mem_filter.mpr (mem_sub_part.mp he))).trans h1
  deg_R v hv := by
    have h1 : v ∉ (q m).P.X := fun h => by
      obtain ⟨i, hi, h2⟩ := hq.mem_stars.mpr h
      exact hv i hi h2
    refine (Nat.cast_le.mpr (card_le_card fun e he => ?_)).trans ((hq.valid m le_rfl).budget.sizes.deg_R v h1)
    obtain ⟨⟨i, hi, h2⟩, h3⟩ := mem_part.mp he
    exact mem_filter.mpr ⟨(hq.le_le hi le_rfl).R h2, h3⟩

theorem selection_Xs (H : Setting K E η Q J h) : (hq.selection H).Xs = (q m).P.X := by
  ext v
  rw [← hq.mem_stars]
  refine mem_family.trans ?_
  constructor
  · rintro ⟨i, hi, h1⟩
    exact ⟨i, Nat.lt_succ_iff.mp (mem_range.mp hi), h1⟩
  · rintro ⟨i, hi, h1⟩
    exact ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), h1⟩

/-- One layer. -/
def layer (H : Setting K E η Q J h) (hT : (q m).T.Holds (dom K (q m).P)) (i : ℕ) (hi : i ≤ m) :
    Signature.Layer n E η Q (E.γ / 2) (atom E η) J (E.s i) where
  F := frame K (q i).P
  hot := K.hot
  ρ := K.ref
  g := refGap
  φ := (q i).φ
  δ := (q i).δ
  p := (q i).p
  stage := (hq.valid i hi).stage H
  C₀ := (q i).C₀
  before := (hq.valid i hi).chain
  test := (q i).T
  kept := (hq.valid i hi).kept
  holds := by
    rcases Nat.lt_or_eq_of_le hi with h1 | rfl
    · exact hq.holds i h1
    · exact hT

/-- **The layers**, for the count of signatures. -/
def layers (H : Setting K E η Q J h) (he : Ended K E h m (q m)) :
    Signature.Layers (hq.selection H) η Q (E.γ / 2) (atom E η) J where
  layer i hi := hq.layer H he.holds i hi
  square _ _ := rfl
  dom _ _ := rfl
  len _ hi := (hq.le_le hi le_rfl).p
  lifts _ hi j hj := (hq.le_le hi le_rfl).δ j hj
  letters x := by
    rw [hq.selection_Xs H, ← live_union (K := K) (P := (q m).P), mem_union]
    rfl
  three i hi := hq.three i hi
  two := he.two
  v_le := by
    have hη := H.margin
    unfold atom
    expo E

/-- **The output.** -/
def output (H : Setting K E η Q J h) (he : Ended K E h m (q m)) : Output K H.square E η Q J h F₀ I where
  sel := hq.selection H
  layers := hq.layers H he
  last := (q m).P
  F_eq := rfl
  X_eq := hq.selection_Xs H
  R_eq := rfl
  R_sub i hi := (hq.le_le hi le_rfl).R
  frame_eq := rfl
  hot_eq := rfl
  ref_eq := rfl
  gap_eq := rfl
  centres := (hq.le_le (Nat.zero_le m) le_rfl).F.trans hq.centres
  imposed := by
    change I ⊆ stars q 0
    rw [stars, if_pos rfl]
    exact hq.imposed
  sizes := (hq.valid m le_rfl).budget.sizes
  line z hz := by
    have hv := hq.valid m le_rfl
    exact hv.budget.sizes.line H hv.chain' hv.chain (q m).T (E.le_s m) hv.kept he.holds hz
  fits := he.half
  resist A hA x := (hq.valid m le_rfl).resist H he.holds hA x
  closed := he.full

end History

/-- **The selection.** From a core and a population of allowed centres, with at most one imposed letter. -/
theorem exists_output (H : Setting K E η Q J h) {F₀ : Finset (Cell n)} (h0 : F₀ ⊆ K.cen) (h1 : n ^ᵣ (2 - E.p) ≤ #F₀)
    {I : Finset (Letter n)} (h2 : #I ≤ 1) : Nonempty (Output K H.square E η Q J h F₀ I) := by
  obtain ⟨q, hq⟩ := exists_history H h0 h1 h2
  obtain ⟨m, q', hq', he⟩ := exists_end H E.top 0 q (by omega) hq
  exact ⟨hq'.output H he⟩

end

end Duplex.Selection
