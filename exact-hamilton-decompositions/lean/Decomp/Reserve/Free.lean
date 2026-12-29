module

public import Decomp.Reserve.Supports
public import Decomp.Reserve.Blocks
public import Decomp.Reserve.Orient
public import Decomp.Round.Regular

@[expose] public section

/-!
# The free parts of the decisive transitions

`free_part`: between two levels whose words differ in the digit `j` and agree after it, a `k j`-regular graph is taken in the free support; for each suffix the union of these graphs is
regular of degree `2 · 3 ^ j · k j`, and it is a sector after division by its degree.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Decomp.Thin Realization Realization.Slicing

noncomputable section

/-- The words of a free arc at the transition `j`. -/
def Nxt {T : ℕ} (j : Fin T) (z z' : Word T) : Prop := z' j ≠ z j ∧ ∀ i, j < i → z' i = z i

/-- The number of words with a given suffix and a digit `j` different from a given one. -/
lemma nxt_count {T : ℕ} (j : Fin T) (c : ZMod 3) (s : Word T) : {z : Word T | z j ≠ c ∧ ∀ i, j < i → z i = s i}.ncard = 2 * 3 ^ (j : ℕ) := by
  classical
  let F : Fin T → Finset (ZMod 3) := fun i => if i < j then univ else if i = j then univ.erase c else {s i}
  have e : {z : Word T | z j ≠ c ∧ ∀ i, j < i → z i = s i} = (Fintype.piFinset F : Set (Word T)) := by
    ext z
    simp only [Set.mem_setOf_eq, mem_coe, Fintype.mem_piFinset, F]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases lt_trichotomy i j with h | rfl | h
      · rw [if_pos h]; exact mem_univ _
      · rw [if_neg (lt_irrefl _), if_pos rfl]; exact mem_erase.2 ⟨h1, mem_univ _⟩
      · rw [if_neg h.not_gt, if_neg h.ne']; exact mem_singleton.2 (h2 i h)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h j; rw [if_neg (lt_irrefl _), if_pos rfl] at this; exact (mem_erase.1 this).1
      · have := h i; rw [if_neg hi.not_gt, if_neg hi.ne'] at this; exact mem_singleton.1 this
  rw [e, Set.ncard_coe_finset, Fintype.card_piFinset]
  have h1 : ∀ i, #(F i) = (if i < j then 3 else 1) * if i = j then 2 else 1 := by
    intro i
    simp only [F]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_pos h, if_neg h.ne, card_univ, ZMod.card]
    · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl, if_pos rfl, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    · rw [if_neg h.not_gt, if_neg h.not_gt, if_neg h.ne', if_neg h.ne', card_singleton]
  rw [prod_congr rfl fun i _ => h1 i, prod_mul_distrib, prod_ite_eq' univ j, if_pos (mem_univ _), prod_ite, prod_const_one, mul_one, prod_const]
  have : #(univ.filter fun i : Fin T => i < j) = j := by
    rw [show (univ.filter fun i : Fin T => i < j) = Iio j by ext; simp, Fin.card_Iio]
  rw [this, mul_comm]

lemma third (a b : ZMod 3) : ∃ c, c ≠ a ∧ c ≠ b := by revert a b; decide

variable {V σ' : Type} [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] {T : ℕ} {a β D κ Cₑ : ℝ} {nn : ℕ → ℕ} {n M : ℕ} {G : SimpleGraph V} {I J : Finset V}
  {sd : ℕ → σ'} {i₀ j₀ : σ'} {pt : V → σ'} {μ : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)} {vt : Fin L.K × Word T → Finset V}
  {mt : Fin 3 → V → V} {l : Fin T} {e : ℕ} {z₀ : Word T}

/-- A level which is not short has no virtual place. -/
lemma Base.ex_mem (H : Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀) {x : Fin L.K × Word T} (hx : x ∉ L.Sh) {v : V} : v ∈ Ex cell vt x ↔ lv cell v = x := by
  unfold Ex Place.ext
  rw [H.virt.none x hx, union_empty, mem_lvl]; rfl

lemma Base.u_pos (H : Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀) : 0 < L.u := by
  have h := H.dens_pos.1
  by_contra c
  rw [show L.u = 0 by omega] at h; simp at h

/-- The dispersion of the free parts. -/
def a5 (a κ : ℝ) : ℝ := min (a4 a / 2) (min (κ / 11 / 32) (κ / 8))

lemma a4_pos {a : ℝ} (ha : 0 < a) : 0 < a4 a := lt_min (by positivity) (by norm_num)

lemma a5_pos {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) : 0 < a5 a κ := lt_min (by have := a4_pos ha; positivity) (lt_min (by positivity) (by positivity))

set_option maxHeartbeats 1000000 in
theorem free_part (a β D κ : ℝ) (T : ℕ) (ha : 0 < a) (hβ : 0 ≤ β) (hD : 0 < D) (hκ : 0 < κ) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V σ' : Type) [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] (Cₑ : ℝ) (M : ℕ) (G : SimpleGraph V) (I J : Finset V) (sd : ℕ → σ') (i₀ j₀ : σ') (pt : V → σ')
      (μ : (Vertex → V) → ℝ) (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (vt : Fin L.K × Word T → Finset V) (mt : Fin 3 → V → V)
      (l : Fin T) (e : ℕ) (z₀ : Word T) (W : Dem L → V → V → ℝ) (k : Fin T → ℕ), Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀ →
      (∀ k : Dem L, Blk G (Des cell mt) (Ex cell vt (k.1, k.2.1)) (Ex cell vt (k.1 + 1, k.2.2.1)) (2 / m0 n κ) (a4 a) (β + a + 1) D 4 nn n (W k)) →
      (∀ j, (n : ℝ) ^ (κ / 11) ≤ k j) → (∀ j, (k j : ℝ) * (2 / m0 n κ) ≤ (n : ℝ) ^ (-κ)) →
      ∃ fre : V → V → Prop, (∀ v w, fre v w → ∃ s z z', W (s, z, z', 1) v w ≠ 0) ∧
        (∀ x y, fre x y → ∃ j : Fin T, ((cell x).1 : ℕ) = j ∧ ((cell y).1 : ℕ) = j + 1 ∧ (cell y).2.1 j ≠ (cell x).2.1 j ∧ ∀ i, j < i → (cell y).2.1 i = (cell x).2.1 i) ∧
        (∀ x (j : Fin T), ((cell x).1 : ℕ) = j → {y | fre x y}.ncard = 2 * 3 ^ (j : ℕ) * k j) ∧ (∀ y (j : Fin T), ((cell y).1 : ℕ) = j + 1 → {x | fre x y}.ncard = 2 * 3 ^ (j : ℕ) * k j) ∧
        ∀ (j : Fin T) (s : {i : Fin T // j < i} → ZMod 3), IsSector (a5 a κ / 2) (β + a + 3) (D + 1) 5 nn n
          (Extract.blk (fun (x : {v : V // ((cell v).1 : ℕ) = j}) (i : {i : Fin T // j < i}) => (cell x.1).2.1 i)
            (fun (y : {v : V // ((cell v).1 : ℕ) = j + 1}) (i : {i : Fin T // j < i}) => (cell y.1).2.1 i) (scaled (fun x y => fre x y) (2 * 3 ^ (j : ℕ) * k j : ℕ)) s) := by
  classical
  obtain ⟨n₁, h₁⟩ := regularSector (a4 a) (β + a + 1) D 4 (κ / 11) κ (a4_pos ha) (by linarith) hD (by norm_num) (by linarith) hκ nn
  obtain ⟨n₂, h₂⟩ := union_sector (a5 a κ) (β + a + 2) D 4 (3 ^ T) (a5_pos ha hκ) (by linarith) hD (by norm_num)
  refine ⟨max (max n₁ n₂) 1, fun n hn V σ' _ _ _ _ Cₑ M G I J sd i₀ j₀ pt μ L _ cell copies vt mt l e z₀ W k H hW hk hk' => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have g2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have big := H.geo.big
  have K2 : 2 ≤ L.K := by omega
  let sj : Fin T → Fin L.K := fun j => ⟨j, by have := j.2; omega⟩
  have sj1 : ∀ j, ((sj j + 1 : Fin L.K) : ℕ) = j + 1 := fun j => val_next' (s := sj j) K2 (show (j : ℕ) + 1 < L.K by have := j.2; omega)
  have ns : ∀ j z, (sj j, z) ∉ L.Sh := fun j z h => by have h1 : T + 2 ≤ (j : ℕ) := ((H.geo.sh _).1 h).1.1; have := j.2; omega
  have ns' : ∀ j z, (sj j + 1, z) ∉ L.Sh := fun j z h => by have h1 : T + 2 ≤ ((sj j + 1 : Fin L.K) : ℕ) := ((H.geo.sh _).1 h).1.1; have := j.2; rw [sj1] at h1; omega
  have card : ∀ x : Fin L.K × Word T, Fintype.card {v // v ∈ Ex cell vt x} = 30 * L.u := fun x => by rw [Fintype.card_coe]; exact ext_card H.placed.placed H.virt H.choice x
  have reg : ∀ (j : Fin T) (z z' : Word T), ∃ Gr : {v // v ∈ Ex cell vt (sj j, z)} → {w // w ∈ Ex cell vt (sj j + 1, z')} → Prop, (∀ x y, Gr x y → W (sj j, z, z', 1) x y ≠ 0) ∧
      IsSector (a5 a κ) (β + a + 2) D 4 nn n (scaled Gr (k j)) := by
    intro j z z'
    have hB := hW (sj j, z, z', 1)
    have : Nonempty {v // v ∈ Ex cell vt (sj j, z)} := Fintype.card_pos_iff.1 (by rw [card]; have := H.u_pos; omega)
    obtain ⟨Gr, k1, -, -, k4, -⟩ := h₁ n g1 _ _ _ (k j) hB.sec (hk j) fun x y => (mul_le_mul_of_nonneg_left (hB.le _ _) (Nat.cast_nonneg _)).trans (hk' j)
    exact ⟨Gr, k1, k4.mono n1 le_rfl (by linarith) le_rfl le_rfl⟩
  choose Gr r1 r2 using reg
  let Gv : Fin T → Word T → Word T → V → V → Prop := fun j z z' v w => ∃ (hv : v ∈ Ex cell vt (sj j, z)) (hw : w ∈ Ex cell vt (sj j + 1, z')), Gr j z z' ⟨v, hv⟩ ⟨w, hw⟩
  let fre : V → V → Prop := fun v w => ∃ j : Fin T, (cell v).1 = sj j ∧ Nxt j (cell v).2.1 (cell w).2.1 ∧ Gv j (cell v).2.1 (cell w).2.1 v w
  have lvw : ∀ {j z z' v w}, Gv j z z' v w → lv cell v = (sj j, z) ∧ lv cell w = (sj j + 1, z') := fun ⟨hv, hw, _⟩ => ⟨(H.ex_mem (ns _ _)).1 hv, (H.ex_mem (ns' _ _)).1 hw⟩
  have flv : ∀ x y, fre x y → ∃ j : Fin T, ((cell x).1 : ℕ) = j ∧ ((cell y).1 : ℕ) = j + 1 ∧ (cell y).2.1 j ≠ (cell x).2.1 j ∧ ∀ i, j < i → (cell y).2.1 i = (cell x).2.1 i := by
    rintro x y ⟨j, h1, h2, h3⟩
    refine ⟨j, by rw [h1], ?_, h2.1, h2.2⟩
    have := congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) (lvw h3).2
    exact this.trans (sj1 j)
  have sec : ∀ (j : Fin T) (s : {i : Fin T // j < i} → ZMod 3), IsSector (a5 a κ / 2) (β + a + 3) (D + 1) 5 nn n
      (Extract.blk (fun (x : {v : V // ((cell v).1 : ℕ) = j}) (i : {i : Fin T // j < i}) => (cell x.1).2.1 i)
        (fun (y : {v : V // ((cell v).1 : ℕ) = j + 1}) (i : {i : Fin T // j < i}) => (cell y.1).2.1 i) (scaled (fun x y => fre x y) (2 * 3 ^ (j : ℕ) * k j : ℕ)) s) := by
    intro j s
    let ι := {z : Word T // ∀ i (hi : j < i), z i = s ⟨i, hi⟩}
    let α := {x : {v : V // ((cell v).1 : ℕ) = j} // (fun i : {i : Fin T // j < i} => (cell x.1).2.1 i) = s}
    let γ := {y : {v : V // ((cell v).1 : ℕ) = j + 1} // (fun i : {i : Fin T // j < i} => (cell y.1).2.1 i) = s}
    let P : α → ι := fun x => ⟨(cell x.1.1).2.1, fun i hi => congrFun x.2 ⟨i, hi⟩⟩
    let Q : γ → ι := fun y => ⟨(cell y.1.1).2.1, fun i hi => congrFun y.2 ⟨i, hi⟩⟩
    let N : ι → ι → Prop := fun z z' => z'.1 j ≠ z.1 j
    have cnt : ∀ (z : ι) (S : Set ι), (∀ z' : ι, z' ∈ S ↔ z'.1 j ≠ z.1 j) → S.ncard = 2 * 3 ^ (j : ℕ) := by
      intro z S hS
      rw [← nxt_count j (z.1 j) z.1, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext w
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨(hS w).1 hw, fun i hi => (w.2 i hi).trans (z.2 i hi).symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨w, fun i hi => (h2 i hi).trans (z.2 i hi)⟩, (hS _).2 h1, rfl⟩
    have chain : ∀ z z' : ι, ∃ z₁ z₂, N z z₁ ∧ N z₂ z₁ ∧ N z₂ z' := by
      intro z z'
      obtain ⟨c₂, h1, h2⟩ := third (z'.1 j) (z.1 j)
      obtain ⟨c₁, h3, h4⟩ := third (z.1 j) c₂
      have mk : ∀ c : ZMod 3, ∃ w : ι, w.1 j = c := fun c => ⟨⟨Function.update z.1 j c, fun i hi => by rw [Function.update_of_ne hi.ne']; exact z.2 i hi⟩, by simp⟩
      obtain ⟨w₁, e1⟩ := mk c₁
      obtain ⟨w₂, e2⟩ := mk c₂
      refine ⟨w₁, w₂, ?_, ?_, ?_⟩
      · change w₁.1 j ≠ z.1 j; rw [e1]; exact h3
      · change w₁.1 j ≠ w₂.1 j; rw [e1, e2]; exact h4
      · change z'.1 j ≠ w₂.1 j; rw [e2]; exact h1.symm
    have cι : Fintype.card ι ≤ 3 ^ T := (Fintype.card_subtype_le _).trans_eq (Layout.card_word T)
    have main := h₂ n g2 nn α γ ι P Q N (2 * 3 ^ (j : ℕ)) (k j) (fun x y => fre x.1.1 y.1.1) cι (fun z => cnt z _ fun z' => Iff.rfl) (fun z' => cnt z' _ fun z => ne_comm) chain
      (fun x y h => by
        obtain ⟨j', h1, -, h3, -⟩ := flv _ _ h
        have : j' = j := Fin.ext (h1.symm.trans x.1.2)
        subst this; exact h3) (fun z z' hN => ?_)
    · refine (congrArg _ ?_).mp (main.mono n1 le_rfl (show β + a + 2 + 1 ≤ β + a + 3 by linarith) le_rfl (show (4 : ℝ) + 1 ≤ 5 by norm_num))
      funext x y; rfl
    · let er : {x : α // P x = z} ≃ {v // v ∈ Ex cell vt (sj j, z.1)} :=
        { toFun := fun x => ⟨x.1.1.1, (H.ex_mem (ns _ _)).2 (Prod.ext (Fin.ext x.1.1.2) (congrArg Subtype.val x.2))⟩
          invFun := fun v => ⟨⟨⟨v, by have := congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) ((H.ex_mem (ns _ _)).1 v.2); exact this⟩,
            by funext i; have := congrArg Prod.snd ((H.ex_mem (ns _ _)).1 v.2); exact (congrFun this i).trans (z.2 i i.2)⟩, Subtype.ext (congrArg Prod.snd ((H.ex_mem (ns _ _)).1 v.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let ec : {y : γ // Q y = z'} ≃ {w // w ∈ Ex cell vt (sj j + 1, z'.1)} :=
        { toFun := fun x => ⟨x.1.1.1, (H.ex_mem (ns' _ _)).2 (Prod.ext (Fin.ext (x.1.1.2.trans (sj1 j).symm)) (congrArg Subtype.val x.2))⟩
          invFun := fun v => ⟨⟨⟨v, by have := congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) ((H.ex_mem (ns' _ _)).1 v.2); exact this.trans (sj1 j)⟩,
            by funext i; have := congrArg Prod.snd ((H.ex_mem (ns' _ _)).1 v.2); exact (congrFun this i).trans (z'.2 i i.2)⟩, Subtype.ext (congrArg Prod.snd ((H.ex_mem (ns' _ _)).1 v.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine (congrArg _ ?_).mp ((r2 j z.1 z'.1).reindex er ec)
      funext x y
      unfold scaled
      congr 1
      have hx : (cell x.1.1.1).2.1 = z.1 := congrArg Subtype.val x.2
      have hy : (cell y.1.1.1).2.1 = z'.1 := congrArg Subtype.val y.2
      have key : Gr j z.1 z'.1 (er x) (ec y) ↔ fre x.1.1.1 y.1.1.1 := by
        constructor
        · intro h
          refine ⟨j, Fin.ext x.1.1.2, ?_, ?_⟩
          · rw [hx, hy]; exact ⟨hN, fun i hi => (z'.2 i hi).trans (z.2 i hi).symm⟩
          · rw [hx, hy]; exact ⟨_, _, h⟩
        · rintro ⟨j', h1, -, h3⟩
          have : j' = j := Fin.ext ((congrArg Fin.val h1).symm.trans x.1.1.2)
          subst this
          rw [hx, hy] at h3
          obtain ⟨_, _, h⟩ := h3; exact h
      by_cases c : fre x.1.1.1 y.1.1.1
      · unfold ones; rw [if_pos (key.2 c), if_pos c]
      · unfold ones; rw [if_neg fun h => c (key.1 h), if_neg c]
  have k0 : ∀ j, 0 < k j := fun j => by
    have := (rpow_pos n1 (κ / 11)).trans_le (hk j); exact_mod_cast this
  refine ⟨fre, fun v w ⟨j, h1, h2, hv, hw, h3⟩ => ⟨_, _, _, r1 _ _ _ _ _ h3⟩, flv, fun x j hx => ?_, fun y j hy => ?_, sec⟩
  · have h1 := (sec j fun i => (cell x).2.1 i).bisto.row ⟨⟨x, hx⟩, rfl⟩
    have f0 : ((2 * 3 ^ (j : ℕ) * k j : ℕ) : ℝ) ≠ 0 := by have := k0 j; positivity
    have h2 : ∑ y : {y : {v : V // ((cell v).1 : ℕ) = j + 1} // (fun i : {i : Fin T // j < i} => (cell y.1).2.1 i) = fun i : {i : Fin T // j < i} => (cell x).2.1 i}, ones (fun (_ : Unit) (y : V) => fre x y) () y.1.1 =
        ((2 * 3 ^ (j : ℕ) * k j : ℕ) : ℝ) := by
      have h3 := h1
      unfold Extract.blk scaled at h3
      rw [← sum_div, div_eq_one_iff_eq f0] at h3
      exact h3
    have h4 := sum_ones_row (fun (_ : Unit) (y : {y : {v : V // ((cell v).1 : ℕ) = j + 1} // (fun i : {i : Fin T // j < i} => (cell y.1).2.1 i) = fun i : {i : Fin T // j < i} => (cell x).2.1 i}) => fre x y.1.1) ()
    have h5 := h4.symm.trans h2
    rw [Nat.cast_inj] at h5
    rw [← h5, ← Set.ncard_image_of_injective _ (Subtype.val_injective.comp Subtype.val_injective)]
    congr 1; ext y
    constructor
    · intro hy
      obtain ⟨j', q1, q2, -, q4⟩ := flv x y hy
      have : j' = j := Fin.ext (q1.symm.trans hx)
      subst this
      exact ⟨⟨⟨y, q2⟩, funext fun i => q4 i i.2⟩, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  · have h1 := (sec j fun i => (cell y).2.1 i).bisto.col ⟨⟨y, hy⟩, rfl⟩
    have f0 : ((2 * 3 ^ (j : ℕ) * k j : ℕ) : ℝ) ≠ 0 := by have := k0 j; positivity
    have h2 : ∑ x : {x : {v : V // ((cell v).1 : ℕ) = j} // (fun i : {i : Fin T // j < i} => (cell x.1).2.1 i) = fun i : {i : Fin T // j < i} => (cell y).2.1 i}, ones (fun (x : V) (_ : Unit) => fre x y) x.1.1 () =
        ((2 * 3 ^ (j : ℕ) * k j : ℕ) : ℝ) := by
      have h3 := h1
      unfold Extract.blk scaled at h3
      rw [← sum_div, div_eq_one_iff_eq f0] at h3
      exact h3
    have h4 := sum_ones_col (fun (x : {x : {v : V // ((cell v).1 : ℕ) = j} // (fun i : {i : Fin T // j < i} => (cell x.1).2.1 i) = fun i : {i : Fin T // j < i} => (cell y).2.1 i}) (_ : Unit) => fre x.1.1 y) ()
    have h5 := h4.symm.trans h2
    rw [Nat.cast_inj] at h5
    rw [← h5, ← Set.ncard_image_of_injective _ (Subtype.val_injective.comp Subtype.val_injective)]
    congr 1; ext x
    constructor
    · intro hx
      obtain ⟨j', q1, q2, -, q4⟩ := flv x y hx
      have : j' = j := Fin.ext (by omega)
      subst this
      exact ⟨⟨⟨x, q1⟩, funext fun i => (q4 i i.2).symm⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx

end

end Decomp.Reserve
