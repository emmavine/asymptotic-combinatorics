module

public import Decomp.Reserve.Base
public import Decomp.Extract.Tools
public import Decomp.Round.Short

@[expose] public section

/-!
# The sectors between two completed levels

`pair_block`: for any two levels on opposite sides there is a matrix on the vertices, supported on the edges of the host between the completed levels which are not designated,
which is a sector with the common exponents and has entries `O(n ^ κ / n)`. `next_block` is the case of two consecutive stages, in the cyclic order.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Realization Realization.Slicing Decomp.Mask

noncomputable section

/-- A matrix supported on the undesignated edges between two sets of vertices, which is a sector. -/
structure Blk {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Ds : V → V → Prop) (X X' : Finset V) (b a B D F : ℝ) (nn : ℕ → ℕ) (n : ℕ) (Y : V → V → ℝ) : Prop where
  adj : ∀ v w, Y v w ≠ 0 → G.Adj v w
  des : ∀ v w, Y v w ≠ 0 → ¬ Ds v w
  row : ∀ v w, Y v w ≠ 0 → v ∈ X
  col : ∀ v w, Y v w ≠ 0 → w ∈ X'
  nonneg : ∀ v w, 0 ≤ Y v w
  le : ∀ v w, Y v w ≤ b
  sec : IsSector a B D F nn n fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => Y v w

lemma Blk.symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Ds : V → V → Prop} {X X' : Finset V} {b a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} {Y : V → V → ℝ}
    (hD : ∀ v w, Ds v w → Ds w v) (h : Blk G Ds X X' b a B D F nn n Y) : Blk G Ds X' X b a B D F nn n fun v w => Y w v :=
  ⟨fun v w hv => (h.adj w v hv).symm, fun v w hv hd => h.des w v hv (hD _ _ hd), fun v w hv => h.col w v hv, fun v w hv => h.row w v hv, fun v w => h.nonneg w v, fun v w => h.le w v,
    Thin.sector_transpose h.sec⟩

lemma des_symm {V : Type} {T : ℕ} {L : Layout T} {cell : V → L.Cell} {mt : Fin 3 → V → V} (v w : V) (h : Des cell mt v w) : Des cell mt w v := by
  obtain ⟨j, c, h⟩ := h; exact ⟨j, c, h.symm⟩

variable {V σ' : Type} [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] {T : ℕ} {a β D κ Cₑ : ℝ} {nn : ℕ → ℕ} {n M : ℕ} {G : SimpleGraph V} {I J : Finset V}
  {sd : ℕ → σ'} {i₀ j₀ : σ'} {pt : V → σ'} {μ : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)} {vt : Fin L.K × Word T → Finset V}
  {mt : Fin 3 → V → V} {l : Fin T} {e : ℕ} {z₀ : Word T}

/-- The completed level. -/
abbrev Ex (cell : V → L.Cell) (vt : Fin L.K × Word T → Finset V) (x : Fin L.K × Word T) : Finset V := Place.ext cell vt x

/-- The bound for the entries. -/
def entB (T n : ℕ) (κ : ℝ) : ℝ := 2 * (3 ^ T * (n : ℝ) ^ κ) / n

namespace Base

variable (H : Base a β D κ Cₑ nn n M G I J sd i₀ j₀ pt μ L cell copies vt mt l e z₀)
include H

lemma n0 : 0 < n := H.frame.deg_pos

lemma dens_pos : (0 : ℝ) < 30 * (L.u / M) ∧ 1 / (30 * (L.u / M : ℝ)) ≤ 3 ^ T * (n : ℝ) ^ κ := by
  have M0 := H.frame.M0
  have h1 := H.sizes.uM
  have u0 : (0 : ℝ) < L.u := by
    rcases (Nat.cast_nonneg (α := ℝ) L.u).eq_or_lt with h | h
    · rw [← h, mul_zero] at h1; linarith
    · exact h
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : 3 ^ T * (n : ℝ) ^ κ * (30 * (L.u / M)) = (30 * 3 ^ T * (n : ℝ) ^ κ * L.u) / M := by ring
  rw [this, le_div_iff₀ M0, one_mul]; exact h1

/-- The entries of the walk in a restriction, divided by the density. -/
lemma ent (S : Finset (I ⊕ J)) (v : I) (w : J) : 0 ≤ cut (blk G n I J) S v w / (30 * (L.u / M)) ∧ cut (blk G n I J) S v w / (30 * (L.u / M)) ≤ 3 ^ T * (n : ℝ) ^ κ / n := by
  obtain ⟨p0, p1⟩ := H.dens_pos
  have nr : (0 : ℝ) < n := by exact_mod_cast H.n0
  have w0 := fun x y => walk_nonneg G n x y
  have h0 := cut_nonneg (Y := blk G n I J) (fun x y => w0 x y) S v w
  refine ⟨div_nonneg h0 p0.le, ?_⟩
  have h1 : cut (blk G n I J) S v w ≤ 1 / n := by
    refine (cut_le (Y := blk G n I J) (fun x y => w0 x y) S v w).trans ?_
    unfold blk walkMatrix
    split_ifs
    · rw [one_div]
    · positivity
  rw [div_eq_mul_one_div]
  calc cut (blk G n I J) S v w * (1 / (30 * (L.u / M))) ≤ 1 / n * (3 ^ T * (n : ℝ) ^ κ) := mul_le_mul h1 p1 (by positivity) (by positivity)
    _ = _ := by ring

/-- From a matrix on the places to a matrix on the vertices. -/
lemma lift {Ds : V → V → Prop} {X X' : Finset V} (hX : X ⊆ I) (hX' : X' ⊆ J) {a' B' D' F' ε : ℝ} (hε : ε ≤ 1) (Z : I → J → ℝ)
    (h1 : ∀ v w, Z v w = 0 ∨ |Z v w - cut (blk G n I J) (rc I J X X') v w / (30 * (L.u / M))| ≤ ε * (cut (blk G n I J) (rc I J X X') v w / (30 * (L.u / M))))
    (h2 : ∀ (v : I) (w : J), (v : V) ∈ X → (w : V) ∈ X' → Ds v w → Z v w = 0)
    (h3 : IsSector a' B' D' F' nn n fun (v : Rows (rc I J X X')) (w : Cols (rc I J X X')) => Z v w) : ∃ Y, Blk G Ds X X' (entB T n κ) a' B' D' F' nn n Y := by
  classical
  let Y : V → V → ℝ := fun v w => if h : v ∈ X ∧ w ∈ X' then Z ⟨v, hX h.1⟩ ⟨w, hX' h.2⟩ else 0
  have ne : ∀ v w, Y v w ≠ 0 → ∃ (hv : v ∈ X) (hw : w ∈ X'), Z ⟨v, hX hv⟩ ⟨w, hX' hw⟩ ≠ 0 := fun v w h => by
    by_cases c : v ∈ X ∧ w ∈ X'
    · exact ⟨c.1, c.2, by simpa only [Y, dif_pos c] using h⟩
    · exact absurd (dif_neg c) h
  have bd : ∀ v w, 0 ≤ Z v w ∧ Z v w ≤ entB T n κ := fun v w => by
    obtain ⟨c0, c1⟩ := H.ent (rc I J X X') v w
    set c := cut (blk G n I J) (rc I J X X') v w / (30 * (L.u / M))
    have e2 : entB T n κ = 2 * (3 ^ T * (n : ℝ) ^ κ / n) := by unfold entB; ring
    have h5 := mul_le_mul_of_nonneg_right hε c0
    rcases h1 v w with h | h
    · rw [h, e2]; exact ⟨le_rfl, by linarith⟩
    · obtain ⟨h3, h4⟩ := abs_le.1 h
      rw [e2]; exact ⟨by linarith, by linarith⟩
  refine ⟨Y, fun v w h => ?_, fun v w h hd => ?_, fun v w h => (ne v w h).1, fun v w h => (ne v w h).2.1, fun v w => ?_, fun v w => ?_, ?_⟩
  · obtain ⟨hv, hw, hZ⟩ := ne v w h
    by_contra c
    have : cut (blk G n I J) (rc I J X X') ⟨v, hX hv⟩ ⟨w, hX' hw⟩ = 0 := by
      have : blk G n I J ⟨v, hX hv⟩ ⟨w, hX' hw⟩ = 0 := if_neg c
      unfold cut; rw [this]; simp
    rcases h1 ⟨v, hX hv⟩ ⟨w, hX' hw⟩ with h | h
    · exact hZ h
    · rw [this] at h; simp only [zero_div, mul_zero, sub_zero] at h; exact hZ (abs_nonpos_iff.1 h)
  · obtain ⟨hv, hw, hZ⟩ := ne v w h
    exact hZ (h2 _ _ hv hw hd)
  · by_cases c : v ∈ X ∧ w ∈ X'
    · simp only [Y, dif_pos c]; exact (bd _ _).1
    · simp only [Y, dif_neg c]; exact le_rfl
  · by_cases c : v ∈ X ∧ w ∈ X'
    · simp only [Y, dif_pos c]; exact (bd _ _).2
    · simp only [Y, dif_neg c]; unfold entB; positivity
  · let er : {v // v ∈ X} ≃ Rows (rc I J X X') :=
      { toFun := fun v => ⟨⟨v, hX v.2⟩, by rw [mem_active]; exact v.2⟩
        invFun := fun v => ⟨v.1, by have := v.2; rw [mem_active] at this; exact this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ec : {w // w ∈ X'} ≃ Cols (rc I J X X') :=
      { toFun := fun w => ⟨⟨w, hX' w.2⟩, by rw [mem_active]; exact w.2⟩
        invFun := fun w => ⟨w.1, by have := w.2; rw [mem_active] at this; exact this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h4 := h3.reindex er ec
    refine (congrArg _ ?_).mp h4
    funext v w
    simp only [Y, dif_pos (show (v : V) ∈ X ∧ (w : V) ∈ X' from ⟨v.2, w.2⟩)]
    rfl

/-- Virtual places are outside the windows. -/
lemma ext_stage {x : Fin L.K × Word T} {v : V} (hv : v ∈ Ex cell vt x) (h : 2 * T + 20 ≤ sg' cell v) : ((cell v).1, (cell v).2.1) = x := by
  rcases H.virt.mem_ext hv with h1 | ⟨hx, h1⟩
  · exact mem_lvl.1 h1
  · exfalso
    have h2 := mem_lvl.1 h1
    have h3 : sg' cell v = (lend L x).1 := congrArg (fun y : Fin L.K × Word T => (y.1 : ℕ)) h2
    have h4 := lend_val H.geo hx
    have h5 := ((H.geo.sh x).1 hx).1
    have := H.geo.e12
    omega

/-- The two levels are on the two sides, the first one on the rows. -/
lemma pair_block_aux (a0 : 0 < a) (hT : (n : ℝ) ^ (-a / 20) ≤ 1) (hT' : (n : ℝ) ^ (-a / 10) ≤ 1) (hn : 1 ≤ n) (x y : Fin L.K × Word T) (hx : sd x.1 = i₀) (hy : sd y.1 = j₀) :
    ∃ Y, Blk G (Des cell mt) (Ex cell vt x) (Ex cell vt y) (entB T n κ) (a / 3) (β + a) D 3 nn n Y := by
  have hI := H.frame.mem_I
  have hJ := H.frame.mem_J
  have sub : Ex cell vt x ⊆ I := fun v h => (hI v).2 ((ext_side H.placed.placed H.virt H.choice h).trans hx)
  have sub' : Ex cell vt y ⊆ J := fun v h => (hJ v).2 ((ext_side H.placed.placed H.virt H.choice h).trans hy)
  by_cases hc : Consec L x.1 y.1
  · -- in a window
    obtain ⟨Z, z1, z2, z3⟩ := H.free x.1 y.1 hc hx hy x.2 y.2
    have ex : ∀ w : Fin L.K × Word T, (∃ j, L.wa j ≤ (w.1 : ℕ) ∧ (w.1 : ℕ) < L.wa j + 1884) → Ex cell vt w = lvl cell w := fun w ⟨j, h1, h2⟩ => ext_window H.virt h1 h2
    have e1 : Ex cell vt x = lvl cell x := ex x (by obtain ⟨j, o, ho, h | h⟩ := hc <;> exact ⟨j, by omega, by omega⟩)
    have e2 : Ex cell vt y = lvl cell y := ex y (by obtain ⟨j, o, ho, h | h⟩ := hc <;> exact ⟨j, by omega, by omega⟩)
    rw [e1] at sub ⊢
    rw [e2] at sub' ⊢
    exact H.lift sub sub' hT Z z2 (fun v w _ _ h => z1 v w h) (z3.mono hn le_rfl (by linarith) le_rfl (by norm_num))
  · obtain ⟨-, Z, z1, z2⟩ := H.placed.level_sector hI hJ H.virt H.choice H.sizes.short x y hx hy
    refine H.lift sub sub' hT' Z (fun v w => .inr (z1 v w)) (fun v w hv hw hd => ?_) (z2.mono hn (by linarith) (by linarith) le_rfl (by norm_num))
    exfalso
    have h1 := H.net.des_consec hd
    have big : 2 * T + 20 ≤ sg' cell (v : V) ∧ 2 * T + 20 ≤ sg' cell (w : V) := by
      obtain ⟨j, o, ho, h | h⟩ := h1 <;> have := H.geo.win j <;> exact ⟨by omega, by omega⟩
    have k1 := congrArg (fun y : Fin L.K × Word T => (y.1 : ℕ)) (H.ext_stage hv big.1)
    have k2 := congrArg (fun y : Fin L.K × Word T => (y.1 : ℕ)) (H.ext_stage hw big.2)
    unfold sg' at h1
    simp only at k1 k2
    rw [k1, k2] at h1
    exact hc h1

/-- **The sector between two levels on opposite sides.** -/
theorem pair_block (a0 : 0 < a) (hT : (n : ℝ) ^ (-a / 20) ≤ 1) (hT' : (n : ℝ) ^ (-a / 10) ≤ 1) (hn : 1 ≤ n) (x y : Fin L.K × Word T)
    (h : (sd x.1 = i₀ ∧ sd y.1 = j₀) ∨ (sd x.1 = j₀ ∧ sd y.1 = i₀)) :
    ∃ Y, Blk G (Des cell mt) (Ex cell vt x) (Ex cell vt y) (entB T n κ) (a / 3) (β + a) D 3 nn n Y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact H.pair_block_aux a0 hT hT' hn x y h1 h2
  · obtain ⟨Y, hY⟩ := H.pair_block_aux a0 hT hT' hn y x h2 h1
    exact ⟨_, hY.symm des_symm⟩

/-- Two stages of different parity are on opposite sides. -/
lemma opposite {s s' : ℕ} (h : i₀ = j₀ ∨ (Even s ↔ ¬ Even s')) : (sd s = i₀ ∧ sd s' = j₀) ∨ (sd s = j₀ ∧ sd s' = i₀) := by
  rw [H.alt s, H.alt s']
  rcases h with rfl | h
  · simp
  · by_cases c : Even s
    · exact .inl ⟨if_pos c, if_neg (h.1 c)⟩
    · exact .inr ⟨if_neg c, if_pos (by by_contra c'; exact c (h.2 c'))⟩

/-- Consecutive stages, in the cyclic order. -/
lemma opposite_next [NeZero L.K] (s : Fin L.K) : (sd s = i₀ ∧ sd (s + 1 : Fin L.K) = j₀) ∨ (sd s = j₀ ∧ sd (s + 1 : Fin L.K) = i₀) := by
  refine H.opposite (H.parts.imp (fun h => h.2) fun h => ?_)
  have h2 : 2 ≤ L.K := by have := H.geo.big; omega
  have h3 := h.1
  have := s.2
  rw [val_next h2]
  rw [Nat.even_iff] at h3 ⊢
  split_ifs with c
  · simp only [Nat.not_even_iff]; omega
  · simp only [Nat.not_even_iff]; omega

/-- **The sector between the levels of two consecutive stages.** -/
theorem next_block [NeZero L.K] (a0 : 0 < a) (hT : (n : ℝ) ^ (-a / 20) ≤ 1) (hT' : (n : ℝ) ^ (-a / 10) ≤ 1) (hn : 1 ≤ n) (s : Fin L.K) (z z' : Word T) :
    ∃ Y, Blk G (Des cell mt) (Ex cell vt (s, z)) (Ex cell vt (s + 1, z')) (entB T n κ) (a / 3) (β + a) D 3 nn n Y :=
  H.pair_block a0 hT hT' hn _ _ (H.opposite_next s)

end Base

end

end Decomp.Reserve
