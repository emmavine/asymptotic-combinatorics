module

public import Decomp.Reserve.Levels
public import Decomp.Round.Private

@[expose] public section

/-!
# One passage: private sectors and regular graphs

* `privates`: `p` disjoint sparse sectors in the support of one sector.
* `fill`: a graph of given degree in the support of one sector, which contains given entries; some rows and columns (the virtual places) are removed, and the degree is one less at the
  ends of the skips.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Thin Realization Realization.Slicing

noncomputable section

/-- **Private sectors in one block.** -/
theorem privates (a B D γ : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hγ : 0 < γ) (hγ4 : γ ≤ 4) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (Ds : V → V → Prop) (X X' : Finset V) (b : ℝ) (W : V → V → ℝ) (p : ℕ), Blk G Ds X X' b a B D 4 nn n W → (p : ℝ) ≤ n → p * (n : ℝ) ^ γ * b ≤ 1 →
      ∃ Y : Fin p → V → V → ℝ, (∀ c v w, Y c v w ≠ 0 → W v w ≠ 0) ∧ (∀ c c' v w, Y c v w ≠ 0 → Y c' v w ≠ 0 → c = c') ∧
        (∀ c, IsSector (min (a / 2) (γ / 16)) (B + 1) D 5 nn n fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => Y c v w) ∧
        ∀ f, En (ones fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => ∃ c, Y c v w ≠ 0) f ≤ 2 * p * (n : ℝ) ^ γ * En (fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => W v w) f := by
  classical
  obtain ⟨K, K0, h0⟩ := private_sectors a B D 4 ha hB hD (by norm_num)
  obtain ⟨n₁, h1⟩ := h0 γ 1 hγ (by norm_num) nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (ev_pow K (show -(γ / 4) < 0 by linarith)))
  refine ⟨max n₁ n₂, fun n hn V _ _ G Ds X X' b W p H hp hb => ?_⟩
  obtain ⟨n1, e1⟩ := h2 n ((le_max_right _ _).trans hn)
  rw [Real.rpow_zero] at e1
  have g0 : 0 < (n : ℝ) ^ γ := rpow_pos n1 γ
  obtain ⟨A, A1, A2, A3⟩ := h1 n ((le_max_left _ _).trans hn) _ _ _ p ((n : ℝ) ^ γ) H.sec (by rwa [Real.rpow_one]) le_rfl (rpow_mono n1 hγ4)
    fun x y => (mul_le_mul_of_nonneg_left (H.le _ _) (by positivity)).trans hb
  choose Y y1 y2 y3 using fun c => (A2 c).sector
  have small : K * ((n : ℝ) ^ γ) ^ (-(1 / 4) : ℝ) ≤ 1 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), show γ * -(1 / 4) = -(γ / 4) by ring]; exact e1
  have yA : ∀ c x y, Y c x y ≠ 0 → A c x y := fun c x y h => by
    by_contra c'
    have h1 := y1 c x y
    have : scaled (A c) ((n : ℝ) ^ γ) x y = 0 := by unfold scaled ones; rw [if_neg c', zero_div]
    rw [this, mul_zero, sub_zero] at h1
    exact h (abs_nonpos_iff.1 h1)
  let Z : Fin p → V → V → ℝ := fun c v w => if h : v ∈ X ∧ w ∈ X' then Y c ⟨v, h.1⟩ ⟨w, h.2⟩ else 0
  have ne : ∀ c v w, Z c v w ≠ 0 → ∃ (hv : v ∈ X) (hw : w ∈ X'), A c ⟨v, hv⟩ ⟨w, hw⟩ := fun c v w h => by
    by_cases q : v ∈ X ∧ w ∈ X'
    · exact ⟨q.1, q.2, yA c _ _ (by simpa only [Z, dif_pos q] using h)⟩
    · exact absurd (dif_neg q) h
  refine ⟨Z, fun c v w h => ?_, fun c c' v w h h' => ?_, fun c => ?_, fun f => ?_⟩
  · obtain ⟨hv, hw, hA⟩ := ne c v w h
    exact (A2 c).sub _ _ hA
  · obtain ⟨hv, hw, hA⟩ := ne c v w h
    obtain ⟨_, _, hA'⟩ := ne c' v w h'
    exact A1 c c' _ _ hA hA'
  · refine (congrArg _ ?_).mp ((y2 c).mono n1 le_rfl le_rfl le_rfl (show (4 : ℝ) + 1 ≤ 5 by norm_num))
    funext v w
    simp only [Z, dif_pos (show (v : V) ∈ X ∧ (w : V) ∈ X' from ⟨v.2, w.2⟩)]
  · refine le_trans (En_mono (fun v w => ?_) f) (A3 f)
    by_cases q : ∃ c, Z c v w ≠ 0
    · obtain ⟨c, hc⟩ := q
      obtain ⟨hv, hw, hA⟩ := ne c v w hc
      unfold ones
      rw [if_pos ⟨c, hc⟩, if_pos ⟨c, hA⟩]
    · unfold ones; rw [if_neg q]; split_ifs <;> norm_num

/-- The three forms of a passage: no skip; the columns contain virtual places and the skips begin at `P`; the rows contain virtual places and the skips end at `P'`. -/
def Form {V : Type} (R R' P P' : Finset V) (u t : ℕ) : Prop :=
  (#R = #R' ∧ #R ≤ t ∧ P = ∅ ∧ P' = ∅) ∨ (R = ∅ ∧ #R' = t ∧ #P = u * t ∧ P' = ∅) ∨ (#R = t ∧ R' = ∅ ∧ P = ∅ ∧ #P' = u * t)

open Classical in
/-- **A regular graph in one block**, without the rows `R` and the columns `R'`. -/
theorem fill (a B D : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (Ds : V → V → Prop) (X X' : Finset V) (b : ℝ) (W : V → V → ℝ) (u t : ℕ) (E : V → V → Prop) (R R' P P' : Finset V), Blk G Ds X X' b a B D 4 nn n W → 2 ≤ u → (t : ℝ) ≤ (n : ℝ) ^ (a / 4) →
      u * b ≤ 1 / 6 → (∀ v w, E v w → W v w ≠ 0) →
      (∀ f, En (ones fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => E v w) f ≤ u / 20 * En (fun (v : {v // v ∈ X}) (w : {w // w ∈ X'}) => W v w) f) →
      R ⊆ X → R' ⊆ X' → P ⊆ X → P' ⊆ X' → Form R R' P P' u t →
      ∃ Gd : V → V → Prop, (∀ v w, Gd v w → W v w ≠ 0 ∧ v ∉ R ∧ w ∉ R') ∧ (∀ v w, E v w → v ∉ R → w ∉ R' → Gd v w) ∧
        (∀ v ∈ X, v ∉ R → {w | Gd v w}.ncard + (if v ∈ P then 1 else 0) = u) ∧ ∀ w ∈ X', w ∉ R' → {v | Gd v w}.ncard + (if w ∈ P' then 1 else 0) = u := by
  obtain ⟨n₀, h0⟩ := shortLevel a B D 4 ha hB hD (by norm_num) nn
  refine ⟨n₀, fun n hn V _ _ G Ds X X' b W u t E R R' P P' H hu ht hb hE hEn hR hR' hP hP' hF => ?_⟩
  -- from a graph on the block to a graph on the vertices
  have back : ∀ (g : {v // v ∈ X} → {w // w ∈ X'} → Prop) (r : {v // v ∈ X} → ℕ) (c : {w // w ∈ X'} → ℕ), (∀ x y, g x y → W x y ≠ 0 ∧ (x : V) ∉ R ∧ (y : V) ∉ R') → (∀ (x : {v // v ∈ X}) (y : {w // w ∈ X'}), E x y → (x : V) ∉ R → (y : V) ∉ R' → g x y) →
      (∀ x : {v // v ∈ X}, (x : V) ∉ R → ∑ y, ones g x y = (r x : ℝ)) → (∀ y : {w // w ∈ X'}, (y : V) ∉ R' → ∑ x, ones g x y = (c y : ℝ)) → (∀ x : {v // v ∈ X}, r x + (if (x : V) ∈ P then 1 else 0) = u) →
      (∀ y : {w // w ∈ X'}, c y + (if (y : V) ∈ P' then 1 else 0) = u) →
      ∃ Gd : V → V → Prop, (∀ v w, Gd v w → W v w ≠ 0 ∧ v ∉ R ∧ w ∉ R') ∧ (∀ v w, E v w → v ∉ R → w ∉ R' → Gd v w) ∧
        (∀ v ∈ X, v ∉ R → {w | Gd v w}.ncard + (if v ∈ P then 1 else 0) = u) ∧ ∀ w ∈ X', w ∉ R' → {v | Gd v w}.ncard + (if w ∈ P' then 1 else 0) = u := by
    intro g r c g1 g2 g3 g4 g5 g6
    refine ⟨fun v w => ∃ (hv : v ∈ X) (hw : w ∈ X'), g ⟨v, hv⟩ ⟨w, hw⟩, fun v w ⟨hv, hw, h⟩ => g1 _ _ h, fun v w h h1 h2 => ?_, fun v hv h1 => ?_, fun w hw h1 => ?_⟩
    · have := hE v w h
      exact ⟨H.row _ _ this, H.col _ _ this, g2 _ _ h h1 h2⟩
    · rw [← g5 ⟨v, hv⟩]
      congr 1
      have h2 := g3 ⟨v, hv⟩ h1
      have h3 : ∑ y, ones g ⟨v, hv⟩ y = ({y | g ⟨v, hv⟩ y}.ncard : ℝ) := by
        unfold ones; rw [sum_boole, Set.ncard_eq_toFinset_card']; congr 2; ext; simp
      rw [h3, Nat.cast_inj] at h2
      rw [← h2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext w
      constructor
      · rintro ⟨_, hw, h⟩; exact ⟨⟨w, hw⟩, h, rfl⟩
      · rintro ⟨⟨w, hw⟩, h, rfl⟩; exact ⟨hv, hw, h⟩
    · rw [← g6 ⟨w, hw⟩]
      congr 1
      have h2 := g4 ⟨w, hw⟩ h1
      have h3 : ∑ x, ones g x ⟨w, hw⟩ = ({x | g x ⟨w, hw⟩}.ncard : ℝ) := by
        unfold ones; rw [sum_boole, Set.ncard_eq_toFinset_card']; congr 2; ext; simp
      rw [h3, Nat.cast_inj] at h2
      rw [← h2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext v
      constructor
      · rintro ⟨hv, _, h⟩; exact ⟨⟨v, hv⟩, h, rfl⟩
      · rintro ⟨⟨v, hv⟩, h, rfl⟩; exact ⟨hv, hw, h⟩
  have key := fun t' (ht' : t' ≤ t) => h0 n hn {v // v ∈ X} {w // w ∈ X'} (fun v w => W v w) u t' (fun v w => E v w) H.sec hu (le_trans (by exact_mod_cast ht') ht)
    (fun x y => (mul_le_mul_of_nonneg_left (H.le _ _) (Nat.cast_nonneg _)).trans hb) (fun x y h => hE _ _ h) hEn
  have cs : ∀ {S X : Finset V}, S ⊆ X → #(S.subtype fun v => v ∈ X) = #S := fun {S X} h => by
    rw [card_subtype]; congr 1; exact filter_true_of_mem h
  have hu1 : ((u - 1 : ℕ) : ℝ) = u - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases hF with ⟨f1, f2, rfl, rfl⟩ | ⟨rfl, f1, f2, rfl⟩ | ⟨f1, rfl, rfl, f2⟩
  · obtain ⟨-, -, k⟩ := key #R f2
    obtain ⟨g, g1, g2, g3, g4⟩ := k (R.subtype fun v => v ∈ X) (R'.subtype fun v => v ∈ X') (cs hR) ((cs hR').trans f1.symm)
    simp only [Finset.mem_subtype] at g1 g2 g3 g4
    exact back g (fun _ => u) (fun _ => u) g1 g2 g3 g4 (fun x => by simp) fun y => by simp
  · obtain ⟨k, -, -⟩ := key t le_rfl
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := k (R'.subtype fun v => v ∈ X') (P.subtype fun v => v ∈ X) ((cs hR').trans f1) ((cs hP).trans f2)
    simp only [Finset.mem_subtype] at g1 g2 g3 g4 g5
    refine back g (fun x => if (x : V) ∈ P then u - 1 else u) (fun _ => u) (fun x y h => ⟨(g1 x y h).1, notMem_empty _, (g1 x y h).2⟩) (fun x y h _ h' => g2 x y h h') (fun x _ => ?_) g3
      (fun x => by split_ifs <;> omega) fun y => by simp
    split_ifs with c
    · rw [hu1]; exact g5 x c
    · exact g4 x c
  · obtain ⟨-, k, -⟩ := key t le_rfl
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := k (R.subtype fun v => v ∈ X) (P'.subtype fun v => v ∈ X') ((cs hR).trans f1) ((cs hP').trans f2)
    simp only [Finset.mem_subtype] at g1 g2 g3 g4 g5
    refine back g (fun _ => u) (fun x => if (x : V) ∈ P' then u - 1 else u) (fun x y h => ⟨(g1 x y h).1, (g1 x y h).2, notMem_empty _⟩) (fun x y h h' _ => g2 x y h h') g3 (fun x _ => ?_)
      (fun x => by simp) fun y => by split_ifs <;> omega
    split_ifs with c
    · rw [hu1]; exact g5 x c
    · exact g4 x c

end

end Decomp.Reserve
