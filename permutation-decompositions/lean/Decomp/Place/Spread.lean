module

public import Decomp.Place.Retouch
public import Decomp.Place.Energy

@[expose] public section

/-!
# The changes are spread out: the restrictions and the energy of the copies survive
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Matrix ArcMarginals Realization Decomp.Sector Decomp.Mask
open Realization.Slicing hiding ind

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

/-- The ball in the host. -/
abbrev gb (G : SimpleGraph V) (r : ℕ) (v : V) : Finset V := Realization.Families.ball G r v

lemma gb_sym (r : ℕ) (u v : V) : u ∈ gb G r v ↔ v ∈ gb G r u := by
  rw [Realization.Families.mem_ball, Realization.Families.mem_ball]; exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma gb_card (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (r : ℕ) (v : V) : #(gb G r v) ≤ (d + 1) ^ r := by
  classical exact Realization.Families.card_ball (fun x => deg_card H x) r v

/-- Places at distance `j` have vertices at distance `j`. -/
lemma ball_vx (j : ℕ) {z y : I ⊕ J} (h : y ∈ ball (blk G d I J) j z) : Realization.Families.Near G j (vx z) (vx y) := by
  induction j generalizing y with
  | zero =>
    simp only [ball, pow_zero, mem_filter, mem_univ, true_and, Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    rw [h]; exact Realization.Families.Near.refl _ _ _
  | succ j ih =>
    simp only [ball, mem_filter, mem_univ, true_and, pow_succ, Matrix.mul_apply] at h
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := ih (y := w) (by simp only [ball, mem_filter, mem_univ, true_and]; exact left_ne_zero_of_mul hw)
    have h2 := right_ne_zero_of_mul hw
    refine h1.trans (Realization.Families.Near.step ?_)
    by_cases c : w = y
    · exact .inl (by rw [c])
    · right
      rw [Matrix.add_apply, Matrix.one_apply_ne c, zero_add, Mw_apply] at h2
      have adj : ∀ (x : I) (x' : J), blk G d I J x x' ≠ 0 → G.Adj x x' := fun x x' q => by
        by_contra c; exact q (if_neg c)
      rcases w with x | x <;> rcases y with x' | x'
      · exact absurd rfl h2
      · exact adj x x' h2
      · exact (adj x' x h2).symm
      · exact absurd rfl h2

variable {ch : Finset (Finset V)} {cell cell' : V → R.Cell} {b j₁ : ℕ}

open Classical in
/-- The places of the changes. -/
def chPl (I J : Finset V) (ch : Finset (Finset V)) : Finset (I ⊕ J) := univ.filter fun z => ∃ W ∈ ch, vx z ∈ W

/-- A ball meets at most one change. -/
lemma chPl_ball (H : Changes b (gb G (2 * j₁)) ch cell cell') {j : ℕ} (hj : j ≤ j₁) (z : I ⊕ J) :
    #(univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ y ∈ chPl I J ch) ≤ 2 * b := by
  classical
  rcases (univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ y ∈ chPl I J ch).eq_empty_or_nonempty with e | ⟨y₀, hy₀⟩
  · rw [e]; simp
  obtain ⟨b0, c0⟩ := (mem_filter.1 hy₀).2
  obtain ⟨W, hW, hy⟩ := (mem_filter.1 c0).2
  refine (card_le_card (t := pls I J W) fun y hy' => ?_).trans ((pls_card W).trans (Nat.mul_le_mul_left 2 (H.card W hW)))
  obtain ⟨b1, c1⟩ := (mem_filter.1 hy').2
  obtain ⟨W', hW', hyW⟩ := (mem_filter.1 c1).2
  by_cases q : W = W'
  · subst q; exact mem_filter.2 ⟨mem_univ _, hyW⟩
  · refine absurd (Realization.Families.mem_ball.2 ?_) (H.far W hW W' hW' q _ hy _ hyW)
    exact ((ball_vx j b0).symm.trans (ball_vx j b1)).mono (by omega)

/-- **The restrictions survive.** -/
lemma near_active (H : Changes b (gb G (2 * j₁)) ch cell cell') {j : ℕ} (hj : j ≤ j₁) (U U' : Finset R.Cell) {r : ℝ} (hr : 2 * (b : ℝ) ≤ r / 2)
    {S : Finset (I ⊕ J)} (hS : Mask.Near (blk G d I J) j (r / 2) S (active I J cell U U')) : Mask.Near (blk G d I J) j r S (active I J cell' U U') := by
  classical
  intro z
  have sub : (univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ ¬(y ∈ S ↔ y ∈ active I J cell' U U')) ⊆
      (univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ ¬(y ∈ S ↔ y ∈ active I J cell U U')) ∪
        univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ y ∈ chPl I J ch := by
    intro y hy
    obtain ⟨h1, h2⟩ := (mem_filter.1 hy).2
    by_cases c : y ∈ S ↔ y ∈ active I J cell U U'
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, mem_filter.2 ⟨mem_univ _, H.cover _ fun e => h2 (c.trans ?_)⟩⟩)
      rw [mem_active, mem_active]
      rcases y with x | x
      · have e : cell (x : V) = cell' x := e
        simp only [Sum.elim_inl, e]
      · have e : cell (x : V) = cell' x := e
        simp only [Sum.elim_inr, e]
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, c⟩)
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := chPl_ball (d := d) H hj z
  have h3 := hS z
  have h4 : (#(univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ ¬(y ∈ S ↔ y ∈ active I J cell' U U')) : ℝ) ≤
      #(univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ ¬(y ∈ S ↔ y ∈ active I J cell U U')) + (2 * b : ℕ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  push_cast at h4
  refine (le_of_eq ?_).trans (h4.trans (by linarith : _ ≤ r))
  congr!

/-- The mass of a slow function on the changed places. -/
lemma chPl_mass (hY : IsSector a β D F nn n (blk G d I J)) (H : Changes b (gb G (2 * j₁)) ch cell cell') (hn : 2 ≤ n) (hF : 0 ≤ F)
    (hnn : nn ⌈(F + 1) * j₁⌉₊ ≤ n) {θ : ℝ} (hθ : (n : ℝ) ^ (-a / 8) ≤ θ) {g : I ⊕ J → ℝ} (hg : g ∈ slowSpace (placeWalk (blk G d I J)) θ) (g0 : ∑ x, g x = 0) :
    ∑ z ∈ chPl I J ch, g z ^ 2 ≤ 2 * b * (n : ℝ) ^ (β - 3 / 4 * (a * j₁)) * En (blk G d I J) g := by
  classical
  have n1 : 1 ≤ n := by omega
  have r0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have θ0 : 0 < θ := (pp _).trans_le hθ
  set Y := blk G d I J
  have near : Mask.Near Y j₁ (2 * b : ℕ) (chPl I J ch) ∅ := fun z => by
    refine Nat.cast_le.2 (le_trans (card_le_card fun y hy => ?_) (chPl_ball (d := d) H le_rfl z))
    obtain ⟨h1, h2⟩ := (mem_filter.1 hy).2
    exact mem_filter.2 ⟨mem_univ _, h1, by simpa using h2⟩
  have gs : gapSet (chPl I J ch) ∅ = chPl I J ch := by ext y; simp [mem_gapSet]
  have entry : ∀ u v, (Mw Y ^ j₁) u v ≤ (n : ℝ) ^ (-(a * j₁)) := fun u v => by
    refine (hY.Mpow_le hn hF j₁ hnn u v).trans (le_of_eq ?_)
    rw [rpow_pow]; congr 1; ring
  have h1 := fun x => near.step hY.bisto le_rfl entry (pp _).le x
  rw [gs] at h1
  have h2 := slow_mass hY.toIsWeakSector n1 θ0 j₁ hg g0 (ind_nonneg (chPl I J ch)) (mul_nonneg (Nat.cast_nonneg _) (pp _).le) h1
  have inv : (θ⁻¹ ^ j₁) ^ 2 ≤ (n : ℝ) ^ (1 / 4 * (a * j₁)) := by
    have h1 : θ⁻¹ ≤ (n : ℝ) ^ (a / 8) := by
      refine (inv_anti₀ (pp _) hθ).trans (le_of_eq ?_)
      rw [← Real.rpow_neg r0.le]; congr 1; ring
    refine (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.2 θ0.le) _) (pow_le_pow_left₀ (inv_nonneg.2 θ0.le) h1 _) 2).trans (le_of_eq ?_)
    rw [rpow_pow, rpow_pow]; congr 1; push_cast; ring
  have E0 := En_nonneg hY.bisto.nonneg g
  have e1 : ∑ x, ind (chPl I J ch) x * g x ^ 2 = ∑ z ∈ chPl I J ch, g z ^ 2 := by simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [e1] at h2
  refine h2.trans ?_
  push_cast
  calc 2 * (b : ℝ) * (n : ℝ) ^ (-(a * j₁)) * ((θ⁻¹ ^ j₁) ^ 2 * ((n : ℝ) ^ β * En Y g)) ≤ 2 * b * (n : ℝ) ^ (-(a * j₁)) * ((n : ℝ) ^ (1 / 4 * (a * j₁)) * ((n : ℝ) ^ β * En Y g)) := by
        have := (pp (-(a * j₁))).le
        have := mul_nonneg (pp β).le E0
        gcongr
    _ = 2 * b * ((n : ℝ) ^ (-(a * j₁)) * (n : ℝ) ^ (1 / 4 * (a * j₁)) * (n : ℝ) ^ β) * En Y g := by ring
    _ = _ := by rw [rpow_mul_rpow n1, rpow_mul_rpow n1]; congr 3; ring

/-- **The energy of the final copies**: the kept candidates, and the added ones. -/
lemma final_energy (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) {h : SG R ν pt a c₀ n d}
    (ω : ((sys R ν pt).space h).Outcome) {K' : Finset (Cnd R ν)} (hK' : Pack K') (hch : ∀ e ∈ K', Sys.Kept ω e ∨ vts e ∈ ch) {Q : Finset (R.Ty × B × B)}
    (hQ : ArcSet R Arc sB i₀ j₀ Q) (g : I ⊕ J → ℝ) :
    En (copyEdges I J (fun t => (ofTy K' t).image fun e => e.2.1) Q) g ≤
      ∑ e : Cnd R ν, qf (cform (I := I) (J := J) Q e.1 e.2.1 (Sys.kp ω e)) g + 4 * Fintype.card B ^ 2 * ∑ z ∈ chPl I J ch, g z ^ 2 := by
  classical
  refine (En_copyEdges (I := I) (J := J) _ Q (fun t φ hφ z hz _ => ?_) g).trans ?_
  · obtain ⟨e, -, rfl⟩ := mem_image.1 hφ
    exact ⟨(H.mem_I _).2 ((L.side _ e.2.2 _).trans (hQ.row z hz)), (H.mem_J _).2 ((L.side _ e.2.2 _).trans (hQ.col z hz))⟩
  have e1 : ∑ t, ∑ φ ∈ (ofTy K' t).image (fun e => e.2.1), cen Q t φ g = ∑ e ∈ K', cen Q e.1 e.2.1 g := by
    rw [← sum_fiberwise K' (fun e => e.1)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_image fun e he e' he' q => Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) (Subtype.ext q)]
    exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
  rw [e1, ← sum_filter_add_sum_filter_not K' (fun e => Sys.Kept ω e)]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun e he => ?_)) (sum_le_sum_of_subset_of_nonneg (subset_univ (K'.filter fun e => Sys.Kept ω e)) fun e _ _ => ?_)
    · rw [qf_cform, show Sys.kp ω e = 1 from if_pos (mem_filter.1 he).2, one_mul]
    · rw [qf_cform]; exact mul_nonneg (Sys.kp0 ω e) (cen_nonneg _ _ _ _)
  · refine (sum_le_sum fun e _ => cen_le Q e.1 e.2.1 g).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => sq_nonneg _
      obtain ⟨e, he, hz⟩ := mem_biUnion.1 hz
      exact mem_filter.2 ⟨mem_univ _, vts e, (hch e (mem_filter.1 he).1).resolve_left (mem_filter.1 he).2, (mem_filter.1 hz).2⟩
    · intro e he e' he' hne
      refine disjoint_left.2 fun z hz hz' => hne ?_
      exact hK' e (mem_filter.1 he).1 e' (mem_filter.1 he').1 (vx z) (mem_filter.1 hz).2 (mem_filter.1 hz').2

end

end Decomp.Place
