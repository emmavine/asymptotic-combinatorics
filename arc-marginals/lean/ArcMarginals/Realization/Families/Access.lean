module

public import ArcMarginals.Realization.Families.Marks
public import ArcMarginals.Realization.Families.Bridges

@[expose] public section

/-!
# One outcome of the marks and of the two families: network, access fields, balls
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network Realization.RoutingMain
  Realization.System Realization.Routing

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {lev : ι → ZMod k} {P : ι → ι → ℝ} {Γ : SimpleGraph ι} {h : ℕ}

/-! ## The sets of marks -/

variable {Kk : ℕ}

/-- The marks of the two attachment kinds. -/
def mA (S : Fin (Kk + 2) → Finset ι) : Finset ι := S ⟨0, by omega⟩

def mZ (S : Fin (Kk + 2) → Finset ι) : Finset ι := S ⟨1, by omega⟩

/-- The points of level `0` marked with one of the other kinds. -/
noncomputable def mU (lev : ι → ZMod k) (S : Fin (Kk + 2) → Finset ι) : Finset ι :=
  ((univ.filter fun c : Fin (Kk + 2) => 2 ≤ c.val).biUnion S).filter fun x => lev x = 0

noncomputable def mS (lev : ι → ZMod k) (S : Fin (Kk + 2) → Finset ι) : Finset ι := mA S ∪ mZ S ∪ mU lev S

lemma mU_sub (S : Fin (Kk + 2) → Finset ι) : mU lev S ⊆ mS lev S := subset_union_right

lemma mU_lev (S : Fin (Kk + 2) → Finset ι) : ∀ x ∈ mU lev S, lev x = 0 := fun _ h => (mem_filter.1 h).2

lemma mS_sub (S : Fin (Kk + 2) → Finset ι) : mS lev S ⊆ univ.biUnion S := by
  intro x hx
  rcases mem_union.1 hx with h | h
  · rcases mem_union.1 h with h | h
    exacts [mem_biUnion.2 ⟨_, mem_univ _, h⟩, mem_biUnion.2 ⟨_, mem_univ _, h⟩]
  · obtain ⟨c, -, hc⟩ := mem_biUnion.1 (mem_filter.1 h).1
    exact mem_biUnion.2 ⟨c, mem_univ _, hc⟩

/-- Each point of `S` is a mark of some kind, the kind of the `U` points being at least `2`. -/
lemma kind_of_U {S : Fin (Kk + 2) → Finset ι} {x : ι} (hx : x ∈ mU lev S) : ∃ c : Fin (Kk + 2), 2 ≤ c.val ∧ x ∈ S c := by
  obtain ⟨c, hc, m⟩ := mem_biUnion.1 (mem_filter.1 hx).1
  exact ⟨c, (mem_filter.1 hc).2, m⟩

section

variable {Hs t : ℕ} {χ : ℝ} {S : Fin (Kk + 2) → Finset ι} (mk : Marked3 lev P Γ Hs t h χ S)
include mk

lemma A_near {x y : ι} (hx : x ∈ mA S) (hy : y ∈ mS lev S) (near : Near Γ Hs x y) : x = y ∧ y ∈ mA S := by
  rcases mem_union.1 hy with hy | hy
  · rcases mem_union.1 hy with hy | hy
    · exact ⟨(mk.sep _ _ _ _ hx hy near).1, hy⟩
    · have := congrArg Fin.val (mk.sep _ _ _ _ hx hy near).2
      simp at this
  · obtain ⟨c, c2, m⟩ := kind_of_U hy
    have := congrArg Fin.val (mk.sep _ _ _ _ hx m near).2
    simp only at this
    omega

lemma Z_near {x y : ι} (hx : x ∈ mZ S) (hy : y ∈ mS lev S) (near : Near Γ Hs x y) : x = y ∧ y ∈ mZ S := by
  rcases mem_union.1 hy with hy | hy
  · rcases mem_union.1 hy with hy | hy
    · have := congrArg Fin.val (mk.sep _ _ _ _ hx hy near).2
      simp at this
    · exact ⟨(mk.sep _ _ _ _ hx hy near).1, hy⟩
  · obtain ⟨c, c2, m⟩ := kind_of_U hy
    have := congrArg Fin.val (mk.sep _ _ _ _ hx m near).2
    simp only at this
    omega

lemma S_near (hH : 0 ≤ Hs) {x y : ι} (hx : x ∈ mS lev S) (hy : y ∈ mS lev S) (near : Near Γ Hs x y) : x = y := by
  have key : ∀ z, z ∈ mS lev S → ∃ c, z ∈ S c := fun z hz => by
    obtain ⟨c, -, hc⟩ := mem_biUnion.1 (mS_sub S hz)
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := key x hx
  obtain ⟨c', hc'⟩ := key y hy
  exact (mk.sep c c' x y hc hc' near).1

lemma S_count {r : ℕ} (hr : 2 * r ≤ Hs) : LocalCount Γ r (mS lev S) 1 := by
  intro x
  refine card_le_one.2 fun y hy z hz => ?_
  obtain ⟨y1, y2⟩ := mem_filter.1 hy
  obtain ⟨z1, z2⟩ := mem_filter.1 hz
  have n2 : Near Γ (r + r) y z := Near.trans (Near.symm y2) z2
  exact S_near mk (Nat.zero_le _) y1 z1 (Near.mono n2 (by omega))

end

/-! ## Reaching a mark -/

variable (H : Rank a B D cd nn n h k lev P Γ)
include H

lemma reach_near {M : Fin 3} {i : ℕ} {u x : ι} (hi : i ≤ h) (c : iterP (fam lev P M) i (indS {x}) u ≠ 0) :
    Near Γ i u x := by
  rw [iter_op] at c
  obtain ⟨w, hw⟩ := op_reach (mats H.walk) H.supp x _ _ c
  exact ⟨w, by simpa using hw⟩

lemma reach_lev {i : ℕ} {u x : ι} (c : iterP P i (indS {x}) u ≠ 0) : lev x = lev u + i := by
  have := (H.chainP (lev u)).pow_supp i 0 u (mem_filter.2 ⟨mem_univ _, by rw [Nat.cast_zero, add_zero]⟩) x c
  rw [Nat.zero_add] at this
  exact (mem_filter.1 this).2

/-! ## The outcome -/

/-- The numerical relations between the radii. -/
structure Radii (k h H0 Jm J3 J1 Hs : ℕ) : Prop where
  Jm1 : 1 ≤ Jm
  J31 : 1 ≤ J3
  J11 : 1 ≤ J1
  Jmh : Jm ≤ h
  J3h : J3 ≤ h
  J1h : J1 ≤ h
  Hs : 4 * ((J3 + Jm + H0) + J1 + (Jm + J3) + J3 + Jm + H0) + 10 ≤ Hs
  k : Jm + J3 + 4 ≤ k

variable {H0 Jm J3 J1 Hs t : ℕ} {χ cI cIII : ℝ} {S : Fin (Kk + 2) → Finset ι} [Nonempty ι]
  (rad : Radii k h H0 Jm J3 J1 Hs) (mk : Marked3 lev P Γ Hs t h χ S)
  {ω1 : ∀ d, (demI H (mU_sub (lev := lev) S) (mU_lev S) d).Om}
  (ok1 : Routed H (demI H (mU_sub (lev := lev) S) (mU_lev S)) J1 (Jm + J3) (J3 + Jm + H0) 3 cI ω1)

include rad mk ok1

/-- A visit of family I close to a mark is impossible: the walk would start too close to it. -/
lemma far_I {x w : ι} (hx : x ∈ mA S ∨ x ∈ mZ S) {r : ℕ} (hr : r ≤ Jm + J3) (near : Near Γ r x w)
    (hw : w ∈ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1) : False := by
  obtain ⟨d, -, hd⟩ := mem_biUnion.1 hw
  obtain ⟨e, τ, l, p⟩ := (mem_pts _).1 hd
  have xS : x ∈ mS lev S := by
    rcases hx with h | h
    exacts [mem_union_left _ (mem_union_left _ h), mem_union_left _ (mem_union_right _ h)]
  have hτ : τ < J1 := by
    refine ok1.ok.near_BS l (mem_biUnion.2 ⟨x, xS, mem_ball.2 ?_⟩)
    rw [p]; exact Near.mono near hr
  have n1 := demand_near H _ e (ω1 d) (ok1.ok.pos_prob d) τ l
  rw [p] at n1
  have n2 : Near Γ Hs x ((demI H (mU_sub (lev := lev) S) (mU_lev S) d).st e) :=
    Near.mono (Near.trans near (Near.symm n1)) (by have := rad.Hs; omega)
  have stU : (demI H (mU_sub (lev := lev) S) (mU_lev S) d).st e ∈ mU lev S := by
    cases e
    exacts [upt_mem _ _, upt_mem _ _]
  obtain ⟨c, c2, m⟩ := kind_of_U stU
  rcases hx with h | h
  all_goals
    have := congrArg Fin.val (mk.sep _ _ _ _ h m n2).2
    simp only at this
    omega

lemma apart_of {m : ℕ} (C : Cyc lev P m (allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1))
    (fa : {x // x ∈ mA S} → Fin m) (fz : {x // x ∈ mZ S} → Fin m) (ia : Function.Injective fa)
    (iz : Function.Injective fz) : Apart C (mA S) (mZ S) fa fz := by
  refine ⟨fun x hx c => ?_, fun x hx c => ?_, fun x hx c => ?_, ia, iz⟩
  · exact far_I H rad mk ok1 (Or.inl hx) (Nat.zero_le _) (Near.refl _ _ _) (cpts_sub C c)
  · exact far_I H rad mk ok1 (Or.inr hx) (Nat.zero_le _) (Near.refl _ _ _) (cpts_sub C c)
  · have := congrArg Fin.val (mk.sep _ _ _ _ hx c (Near.refl Γ Hs x)).2
    simp at this

variable {m : ℕ} {C : Cyc lev P m (allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1)}
  {fa : {x // x ∈ mA S} → Fin m} {fz : {x // x ∈ mZ S} → Fin m} (ap : Apart C (mA S) (mZ S) fa fz)
  {ω3 : ∀ d, (demIII (C := C) (fa := fa) (fz := fz) H d).Om}
  (ok3 : Routed H (demIII (C := C) (fa := fa) (fz := fz) H) J3 Jm H0 1 cIII ω3)

include ap ok3

/-- No point of a path reaches a mark in `i ∈ [1, Jm)` steps. -/
lemma clear_mark {x w : ι} (hx : x ∈ mA S ∨ x ∈ mZ S) {i : ℕ} (i1 : 1 ≤ i) (iJ : i < Jm) (near : Near Γ i w x)
    (hlev : (x ∈ mA S → lev x = lev w + i) ∧ (x ∈ mZ S → lev w = lev x + i))
    (hw : w ∈ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1 ∨
      w ∈ allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω3) : False := by
  have near' : Near Γ Jm x w := Near.mono (Near.symm near) iJ.le
  rcases hw with hw | hw
  · exact far_I H rad mk ok1 hx (Nat.le_add_right _ _) near' hw
  obtain ⟨d, -, hd⟩ := mem_biUnion.1 hw
  obtain ⟨e, τ, l, p⟩ := (mem_pts _).1 hd
  have xS : x ∈ S3 C (mA S) (mZ S) := by
    rcases hx with h | h
    exacts [mem_union_left _ (mem_union_left _ h), mem_union_left _ (mem_union_right _ h)]
  have hτ : τ < J3 := by
    refine ok3.ok.near_BS l (mem_biUnion.2 ⟨x, xS, mem_ball.2 ?_⟩)
    rw [p]; exact near'
  have n1 := demand_near H _ e (ω3 d) (ok3.ok.pos_prob d) τ l
  rw [p] at n1
  have n2 : Near Γ (i + τ) x ((demIII (C := C) (fa := fa) (fz := fz) H d).st e) :=
    Near.trans (Near.symm near) (Near.symm n1)
  have stS := (demIII (C := C) (fa := fa) (fz := fz) H d).st_mem e
  have notC : (demIII (C := C) (fa := fa) (fz := fz) H d).st e ∉ cpts C := fun c =>
    far_I H rad mk ok1 hx (r := i + τ) (by omega) n2 (cpts_sub C c)
  have stM : (demIII (C := C) (fa := fa) (fz := fz) H d).st e ∈ mS lev S := by
    rcases mem_union.1 stS with h | h
    · exact mem_union_left _ h
    · exact absurd h notC
  have n3 : Near Γ Hs x ((demIII (C := C) (fa := fa) (fz := fz) H d).st e) :=
    Near.mono n2 (by have := rad.Hs; omega)
  have small : ((i + τ : ℕ) : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro dv
    have := Nat.le_of_dvd (by omega) dv
    have := rad.k
    omega
  have lv := demand_lev H _ e (ω3 d) (ok3.ok.pos_prob d) τ l
  rw [p] at lv
  have mate : (demIII (C := C) (fa := fa) (fz := fz) H d).mat e = if e then 0 else 1 := by
    cases e <;> rfl
  rcases hx with hx | hx
  · have q := (A_near mk hx stM n3).1
    have et : e = true := by
      cases e
      swap
      · rfl
      exfalso
      change x = bend C fa d at q
      rcases d with q1 | q1 | q1 | q1 <;> simp only [bend] at q
      · exact ap.A_far _ hx (q ▸ L_cpts C _ _)
      · exact ap.A_far _ hx (q ▸ L_cpts C _ _)
      · exact ap.A_far _ hx (q ▸ L_cpts C _ _)
      · exact ap.AZ _ hx (q ▸ q1.2)
    have h1 := lv.1 (by rw [mate, et]; rfl)
    rw [← q] at h1
    have h2 := hlev.1 hx
    apply small
    have h3 : lev w + 0 = lev w + ((i + τ : ℕ) : ZMod k) := by
      rw [add_zero, Nat.cast_add, ← add_assoc, ← h2, ← h1]
    exact (add_left_cancel h3).symm
  · have q := (Z_near mk hx stM n3).1
    have ef : e = false := by
      cases e
      · rfl
      exfalso
      change x = bstart C fz d at q
      rcases d with q1 | q1 | q1 | q1 <;> simp only [bstart] at q
      · exact ap.Z_far _ hx (q ▸ R_cpts C _ _)
      · exact ap.Z_far _ hx (q ▸ R_cpts C _ _)
      · exact ap.AZ _ q1.2 (q ▸ hx)
      · exact ap.Z_far _ hx (q ▸ R_cpts C _ _)
    have h1 := lv.2 (by rw [mate, ef]; rfl)
    rw [← q] at h1
    have h2 := hlev.2 hx
    apply small
    have h3 : lev x + 0 = lev x + ((i + τ : ℕ) : ZMod k) := by
      rw [add_zero, Nat.cast_add, ← add_assoc, ← h2, ← h1]
    exact (add_left_cancel h3).symm

/-- Boundedly many touched points in the balls of radius `H0`. -/
lemma ball_count (x : ι) (T : Finset ι) (hT : T ⊆ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1 ∪
    allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω3) :
    (ball Γ H0 x ∩ T).card ≤ (3 * 1 * J1 + 2 * J1) + (1 * (1 + (3 * 1 * J1 + 2 * J1)) * J3 + 2 * J3) := by
  have countI : ∀ y, (ball Γ (J3 + Jm + H0) y ∩ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1).card ≤
      3 * 1 * J1 + 2 * J1 := fun y =>
    Routed.count H ok1 (demI_mult H _ _) rad.J11 (S_count mk (by have := rad.Hs; omega)) y
  have count3 : LocalCount Γ (J3 + max Jm H0) (S3 C (mA S) (mZ S)) (1 + (3 * 1 * J1 + 2 * J1)) := by
    intro y
    have sub : (S3 C (mA S) (mZ S)).filter (fun z => ∃ w : Γ.Walk y z, w.length ≤ J3 + max Jm H0) ⊆
        (mS lev S).filter (fun z => ∃ w : Γ.Walk y z, w.length ≤ J3 + max Jm H0) ∪
        (ball Γ (J3 + Jm + H0) y ∩ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1) := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_filter.1 hz
      rcases mem_union.1 z1 with z1 | z1
      · exact mem_union_left _ (mem_filter.2 ⟨mem_union_left _ z1, z2⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨mem_ball.2 (Near.mono z2 (by omega)), cpts_sub C z1⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ (countI y)))
    exact S_count mk (by have := rad.Hs; omega) y
  have c3 := Routed.count H ok3 (demIII_mult H ap) rad.J31 count3 x
  have c1 : (ball Γ H0 x ∩ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1).card ≤ 3 * 1 * J1 + 2 * J1 :=
    (card_le_card (inter_subset_inter_right fun z hz => mem_ball.2 (Near.mono (mem_ball.1 hz) (by omega)))).trans
      (countI x)
  have sub : ball Γ H0 x ∩ T ⊆ ball Γ H0 x ∩ allPts (demI H (mU_sub (lev := lev) S) (mU_lev S)) ω1 ∪
      ball Γ H0 x ∩ allPts (demIII (C := C) (fa := fa) (fz := fz) H) ω3 := by
    rw [← inter_union_distrib_left]
    exact inter_subset_inter_left hT
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c3))

end Realization.Families
