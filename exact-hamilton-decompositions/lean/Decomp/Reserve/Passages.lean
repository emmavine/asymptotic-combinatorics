module

public import Decomp.Reserve.Fill
public import Decomp.Reserve.Free
public import Decomp.Reserve.Basic

@[expose] public section

/-!
# The skips and all the deterministic passages

* `skip_matching`: a matching of the host between the levels `X` and `Z`.
* `passages`: one graph for all the passages from a level to its successor, with prescribed degrees, for the deterministic or for the backward kind.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Decomp.Thin Realization Realization.Slicing

noncomputable section

variable {V σ' : Type} [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] {T : ℕ} {a β D κ Cₑ : ℝ} {nn : ℕ → ℕ} {n M : ℕ} {G : SimpleGraph V} {I J : Finset V}
  {sd : ℕ → σ'} {i₀ j₀ : σ'} {pt : V → σ'} {μ : (Vertex → V) → ℝ} {L : Layout T} [NeZero L.K] {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}
  {vt : Fin L.K × Word T → Finset V} {mt : Fin 3 → V → V} {l : Fin T} {e : ℕ} {z₀ : Word T}

/-- The demand of the kind `i` for the passage from the level `x` to its successor. -/
def dem (i : Fin 3) (x : Fin L.K × Word T) : Dem L := (x.1, x.2, passE x.1 x.2, i)

namespace Base

variable (H : Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀)
include H

lemma vt_not {x : Fin L.K × Word T} {v : V} (hv : v ∈ vt x) : lv cell v ≠ x := by
  intro h
  by_cases hx : x ∈ L.Sh
  · have h1 := mem_lvl.1 (H.virt.sub x hx hv)
    have h2 : lv cell v = lend L x := h1
    exact H.choice.ne x hx (by rw [← h2, h]; exact hx)
  · rw [H.virt.none x hx] at hv; exact notMem_empty _ hv

/-- The real vertices of a completed level. -/
lemma real_iff {x : Fin L.K × Word T} {v : V} : (v ∈ Ex cell vt x ∧ v ∉ vt x) ↔ lv cell v = x := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases mem_union.1 h1 with h | h
    · exact mem_lvl.1 h
    · exact absurd h h2
  · intro h
    exact ⟨mem_union_left _ (mem_lvl.2 h), fun h' => H.vt_not h' h⟩

lemma vt_card (x : Fin L.K × Word T) : #(vt x) = if x ∈ L.Sh then L.t else 0 := by
  split_ifs with h
  · exact H.virt.card x h
  · rw [H.virt.none x h, card_empty]

/-- The successor of a level from the stage `T` on. -/
lemma nx_high {x : Fin L.K × Word T} (h : T ≤ (x.1 : ℕ)) : nx x = (x.1 + 1, x.2) := by
  rw [nx_apply, passE_ord h, Equiv.Perm.one_apply]

/-- The four situations of a passage relatively to the short levels. -/
lemma short_cases (x : Fin L.K × Word T) : (nx x ∈ L.Sh → x ∉ L.Sh → (x.1 : ℕ) = T + 1 ∧ x.2 = z₀) ∧ (x ∈ L.Sh → nx x ∉ L.Sh → (x.1 : ℕ) = T + 1 + e ∧ x.2 = z₀) ∧
    ((x.1 : ℕ) = T + 1 → x.2 = z₀ → nx x ∈ L.Sh ∧ x ∉ L.Sh) ∧ (((nx x).1 : ℕ) = T + 2 + e → (nx x).2 = z₀ → x ∈ L.Sh ∧ nx x ∉ L.Sh) := by
  have g1 := H.geo.big
  have g2 := H.geo.e12
  have K2 : 2 ≤ L.K := by omega
  have v := val_next K2 x.1
  have hs := x.1.2
  have hx := H.geo.sh x
  have hn := H.geo.sh (nx x)
  by_cases hT : T ≤ (x.1 : ℕ)
  · have e1 : ((nx x).1 : ℕ) = if (x.1 : ℕ) + 1 = L.K then 0 else (x.1 : ℕ) + 1 := v
    have e2 : (nx x).2 = x.2 := by rw [H.nx_high hT]
    rw [e2] at hn
    rw [hx, hn, e1, e2]
    by_cases hz : x.2 = z₀
    · simp only [hz, and_true]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    · simp only [hz, and_false]
      tauto
  · have e1 : ((nx x).1 : ℕ) = (x.1 : ℕ) + 1 := by rw [nx_apply]; exact val_next' K2 (by omega)
    rw [hx, hn, e1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- **The matching between `X` and `Z`** in the host. -/
theorem skip_matching (a0 : 0 < a) (hT : (n : ℝ) ^ (-a / 20) ≤ 1) (hT' : (n : ℝ) ^ (-a / 10) ≤ 1) (hn : 1 ≤ n) : ∃ f : V → V,
    ∀ v, ((cell v).1 : ℕ) = T + 1 → (cell v).2.1 = z₀ → (G.Adj v (f v) ∧ ((cell (f v)).1 : ℕ) = T + 2 + e ∧ (cell (f v)).2.1 = z₀) ∧
      ∀ v', ((cell v').1 : ℕ) = T + 1 → (cell v').2.1 = z₀ → f v = f v' → v = v' := by
  classical
  have g1 := H.geo.big
  have g2 := H.geo.e12
  let X : Fin L.K × Word T := (⟨T + 1, by omega⟩, z₀)
  let Z : Fin L.K × Word T := (⟨T + 2 + e, by omega⟩, z₀)
  have hX : X ∉ L.Sh := fun h => by have h1 : T + 2 ≤ T + 1 := ((H.geo.sh _).1 h).1.1; omega
  have hZ : Z ∉ L.Sh := fun h => by have h1 : T + 2 + e < T + 2 + e := ((H.geo.sh _).1 h).1.2; omega
  obtain ⟨Y, hY⟩ := H.pair_block a0 hT hT' hn X Z (H.opposite (H.parts.imp (fun h => h.2) fun h => by
    have h2 := h.2.2
    change Even (T + 1) ↔ ¬ Even (T + 2 + e)
    rw [h2, Nat.even_add_one, show T + 2 + 2 = T + 4 by ring, Nat.even_add]
    simp [show Even 4 by decide]))
  have bs := hY.sec.bisto
  obtain ⟨g, k1, -, k3, k4⟩ := integral_matrix (fun (v : {v // v ∈ Ex cell vt X}) (w : {w // w ∈ Ex cell vt Z}) => Y v w) (fun _ => 1) (fun _ => 1) bs.nonneg
    (fun x y => (single_le_sum (fun y _ => bs.nonneg x y) (mem_univ y)).trans (bs.row x).le) (fun x => by rw [bs.row, Nat.cast_one]) fun y => by rw [bs.col, Nat.cast_one]
  have row : ∀ x, ∃ y, g x y := fun x => by
    by_contra c
    have := k3 x
    rw [sum_eq_zero fun y _ => by unfold ones; exact if_neg fun h => c ⟨y, h⟩] at this
    norm_num at this
  have col : ∀ x x' y, g x y → g x' y → x = x' := fun x x' y h h' => by
    have := k4 y
    rw [sum_ones_col, Nat.cast_one, Nat.cast_eq_one, Set.ncard_eq_one] at this
    obtain ⟨w, hw⟩ := this
    exact ((Set.ext_iff.1 hw x).1 h).trans ((Set.ext_iff.1 hw x').1 h').symm
  choose F hF using row
  have mX : ∀ v, ((cell v).1 : ℕ) = T + 1 → (cell v).2.1 = z₀ → v ∈ Ex cell vt X := fun v h1 h2 => (H.ex_mem hX).2 (Prod.ext (Fin.ext h1) h2)
  refine ⟨fun v => if h : v ∈ Ex cell vt X then F ⟨v, h⟩ else v, fun v h1 h2 => ?_⟩
  have hv := mX v h1 h2
  simp only [dif_pos hv]
  refine ⟨⟨hY.adj _ _ (k1 _ _ (hF ⟨v, hv⟩)), ?_⟩, fun v' h1' h2' h => ?_⟩
  · have := (H.ex_mem hZ).1 (F ⟨v, hv⟩).2
    exact ⟨congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) this, congrArg Prod.snd this⟩
  · have hv' := mX v' h1' h2'
    rw [dif_pos hv'] at h
    have h3 := hF ⟨v', hv'⟩
    rw [← Subtype.ext h] at h3
    exact congrArg Subtype.val (col _ _ _ (hF ⟨v, hv⟩) h3)

open Classical in
/-- **All the passages of one kind.** `w s` is the degree at the stage `s`, `P` the set of the tails of the skips. -/
theorem passages {W : Dem L → V → V → ℝ} {b B' : ℝ} (hW : ∀ k : Dem L, Blk G (Des cell mt) (Ex cell vt (k.1, k.2.1)) (Ex cell vt (k.1 + 1, k.2.2.1)) b (a4 a) B' D 4 nn n (W k))
    (hfill : ∀ (X X' : Finset V) (W : V → V → ℝ) (u t : ℕ) (E : V → V → Prop) (R R' P P' : Finset V), Blk G (Des cell mt) X X' b (a4 a) B' D 4 nn n W → 2 ≤ u → (t : ℝ) ≤ (n : ℝ) ^ (a4 a / 4) →
      u * b ≤ 1 / 6 → (∀ v w, E v w → W v w ≠ 0) →
      (∀ f, En (ones fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => E v w) f ≤ u / 20 * En (fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => W v w) f) →
      R ⊆ X → R' ⊆ X' → P ⊆ X → P' ⊆ X' → Form R R' P P' u t →
      ∃ Gd : V → V → Prop, (∀ v w, Gd v w → W v w ≠ 0 ∧ v ∉ R ∧ w ∉ R') ∧ (∀ v w, E v w → v ∉ R → w ∉ R' → Gd v w) ∧
        (∀ v ∈ X, v ∉ R → {w | Gd v w}.ncard + (if v ∈ P then 1 else 0) = u) ∧ ∀ w ∈ X', w ∉ R' → {v | Gd v w}.ncard + (if w ∈ P' then 1 else 0) = u)
    (i : Fin 3) (w : ℕ → ℕ) (u₀ : ℕ) (hw2 : ∀ s < L.K, 2 ≤ w s) (hwb : ∀ s < L.K, (w s : ℝ) * b ≤ 1 / 6) (hw1 : w (T + 1) = u₀) (hw1' : w (T + 1 + e) = u₀) (ht : (L.t : ℝ) ≤ (n : ℝ) ^ (a4 a / 4))
    (E : Fin L.K × Word T → V → V → Prop) (hE : ∀ x v w, E x v w → W (dem i x) v w ≠ 0)
    (hEn : ∀ (x : Fin L.K × Word T) f, En (ones fun (v : {v // v ∈ Ex cell vt x}) (w : {w // w ∈ Ex cell vt (nx x)}) => E x v w) f ≤
      w x.1 / 20 * En (fun (v : {v // v ∈ Ex cell vt x}) (w : {w // w ∈ Ex cell vt (nx x)}) => W (dem i x) v w) f)
    {f : V → V} (hf : ∀ v, ((cell v).1 : ℕ) = T + 1 → (cell v).2.1 = z₀ → (G.Adj v (f v) ∧ ((cell (f v)).1 : ℕ) = T + 2 + e ∧ (cell (f v)).2.1 = z₀) ∧
      ∀ v', ((cell v').1 : ℕ) = T + 1 → (cell v').2.1 = z₀ → f v = f v' → v = v')
    {P : Finset V} (hP : ∀ v ∈ P, ((cell v).1 : ℕ) = T + 1 ∧ (cell v).2.1 = z₀) (hPc : #P = u₀ * L.t) :
    ∃ g : V → V → Prop, (∀ x y, g x y → W (dem i (lv cell x)) x y ≠ 0 ∧ lv cell y = nx (lv cell x)) ∧ (∀ x y, E (lv cell x) x y → lv cell y = nx (lv cell x) → g x y) ∧
      (∀ x, {y | g x y}.ncard + (if x ∈ P then 1 else 0) = w (cell x).1) ∧
      ∀ y (s : Fin L.K), (cell y).1 = s + 1 → {x | g x y}.ncard + (if y ∈ P.image f then 1 else 0) = w s := by
  have g1 := H.geo.big
  have g2 := H.geo.e12
  have fP : ∀ v ∈ P.image f, ((cell v).1 : ℕ) = T + 2 + e ∧ (cell v).2.1 = z₀ := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact (hf u (hP u hu).1 (hP u hu).2).1.2
  have cP : #(P.image f) = u₀ * L.t := by
    rw [card_image_of_injOn fun v hv v' hv' h => (hf v (hP v hv).1 (hP v hv).2).2 v' (hP v' hv').1 (hP v' hv').2 h, hPc]
  let Q : Fin L.K × Word T → Finset V := fun x => if (x.1 : ℕ) = T + 1 ∧ x.2 = z₀ then P else ∅
  let Q' : Fin L.K × Word T → Finset V := fun x => if ((nx x).1 : ℕ) = T + 2 + e ∧ (nx x).2 = z₀ then P.image f else ∅
  have ex : ∀ x : Fin L.K × Word T, ∃ Gd : V → V → Prop, (∀ v w, Gd v w → W (dem i x) v w ≠ 0 ∧ v ∉ vt x ∧ w ∉ vt (nx x)) ∧ (∀ v w, E x v w → v ∉ vt x → w ∉ vt (nx x) → Gd v w) ∧
      (∀ v ∈ Ex cell vt x, v ∉ vt x → {w | Gd v w}.ncard + (if v ∈ Q x then 1 else 0) = w x.1) ∧ ∀ u ∈ Ex cell vt (nx x), u ∉ vt (nx x) → {v | Gd v u}.ncard + (if u ∈ Q' x then 1 else 0) = w x.1 := by
    intro x
    obtain ⟨c1, c2, c3, c4⟩ := H.short_cases x
    refine hfill (Ex cell vt x) (Ex cell vt (nx x)) (W (dem i x)) (w x.1) L.t (E x) (vt x) (vt (nx x)) (Q x) (Q' x) (hW (dem i x)) (hw2 _ x.1.2) ht (hwb _ x.1.2) (hE x) (hEn x)
      subset_union_right subset_union_right (fun v hv => ?_) (fun v hv => ?_) ?_
    · simp only [Q] at hv
      split_ifs at hv with h
      · exact ((H.real_iff (x := x)).2 (Prod.ext (Fin.ext ((hP v hv).1.trans h.1.symm)) ((hP v hv).2.trans h.2.symm))).1
      · exact absurd hv (notMem_empty _)
    · simp only [Q'] at hv
      split_ifs at hv with h
      · exact ((H.real_iff (x := nx x)).2 (Prod.ext (Fin.ext ((fP v hv).1.trans h.1.symm)) ((fP v hv).2.trans h.2.symm))).1
      · exact absurd hv (notMem_empty _)
    · by_cases h1 : x ∈ L.Sh <;> by_cases h2 : nx x ∈ L.Sh
      · left
        refine ⟨by rw [H.vt_card, H.vt_card, if_pos h1, if_pos h2], by rw [H.vt_card, if_pos h1], if_neg fun h => (c3 h.1 h.2).2 h1, if_neg fun h => (c4 h.1 h.2).2 h2⟩
      · right; right
        obtain ⟨h3, h4⟩ := c2 h1 h2
        refine ⟨by rw [H.vt_card, if_pos h1], H.virt.none _ h2, if_neg fun h => (c3 h.1 h.2).2 h1, ?_⟩
        have h5 : ((nx x).1 : ℕ) = T + 2 + e ∧ (nx x).2 = z₀ := by
          rw [H.nx_high (by omega)]
          refine ⟨?_, h4⟩
          rw [val_next' (by omega) (by omega), h3]; omega
        simp only [Q']; rw [if_pos h5, cP, h3, hw1']
      · right; left
        obtain ⟨h3, h4⟩ := c1 h2 h1
        refine ⟨H.virt.none _ h1, by rw [H.vt_card, if_pos h2], ?_, if_neg fun h => (c4 h.1 h.2).2 h2⟩
        simp only [Q]; rw [if_pos ⟨h3, h4⟩, hPc, h3, hw1]
      · left
        refine ⟨by rw [H.vt_card, H.vt_card, if_neg h1, if_neg h2], by rw [H.vt_card, if_neg h1]; omega, if_neg fun h => h2 (c3 h.1 h.2).1, if_neg fun h => h1 (c4 h.1 h.2).1⟩
  choose Gd k1 k2 k3 k4 using ex
  have rl : ∀ x v w, Gd x v w → lv cell v = x ∧ lv cell w = nx x := fun x v w h => by
    obtain ⟨h1, h2, h3⟩ := k1 x v w h
    exact ⟨H.real_iff.1 ⟨(hW (dem i x)).row _ _ h1, h2⟩, H.real_iff.1 ⟨(hW (dem i x)).col _ _ h1, h3⟩⟩
  refine ⟨fun v w => Gd (lv cell v) v w, fun x y h => ⟨(k1 _ _ _ h).1, (rl _ _ _ h).2⟩, fun x y h h' => ?_, fun x => ?_, fun y s hy => ?_⟩
  · exact k2 _ _ _ h (H.real_iff.2 rfl).2 (H.real_iff.2 h').2
  · obtain ⟨h1, h2⟩ := (H.real_iff (x := lv cell x)).2 rfl
    refine Eq.trans ?_ (k3 _ x h1 h2)
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [Q]
    split_ifs with h
    · rfl
    · exact ⟨fun h' => absurd (hP x h') h, fun h' => absurd h' (notMem_empty _)⟩
  · set x := nx.symm (lv cell y) with hx
    have hnx : nx x = lv cell y := Equiv.apply_symm_apply _ _
    have hxs : x.1 = s := by
      have h1 : (nx x).1 = (cell y).1 := by rw [hnx]; rfl
      rw [hy] at h1; exact add_right_cancel h1
    obtain ⟨h1, h2⟩ := (H.real_iff (x := nx x)).2 hnx.symm
    have h3 := k4 x y h1 h2
    rw [← hxs, ← h3]
    congr 1
    · congr 1; ext v
      constructor
      · intro h
        have h : Gd (lv cell v) v y := h
        have h4 := (rl _ _ _ h).2
        have : lv cell v = x := by rw [hx, h4, Equiv.symm_apply_apply]
        rw [this] at h; exact h
      · intro h
        have h : Gd x v y := h
        change Gd (lv cell v) v y
        rw [(rl _ _ _ h).1]; exact h
    · refine if_congr ?_ rfl rfl
      simp only [Q']
      split_ifs with h
      · rfl
      · refine ⟨fun h' => absurd ?_ h, fun h' => absurd h' (notMem_empty _)⟩
        rw [hnx]; exact fP y h'

end Base

end

end Decomp.Reserve
