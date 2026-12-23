module

public import ArcMarginals.Realization.Families.Stage

@[expose] public section

/-!
# Family I: the cycles
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network Realization.RoutingMain
  Realization.System

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {lev : ι → ZMod k} {P : ι → ι → ℝ} {Γ : SimpleGraph ι} {h : ℕ} {S U0 : Finset ι}

/-- The common bound on the lengths. -/
noncomputable def Lm (k : ℕ) (B D : ℝ) (n : ℕ) : ℕ := (2 * Tm B D n + 1) * k

/-! ## The demands -/

/-- The point number `m` of `U0`. -/
noncomputable def upt (U0 : Finset ι) (m : ℕ) (hm : m < U0.card) : ι := (U0.equivFin.symm ⟨m, hm⟩).1

lemma upt_mem (m : ℕ) (hm : m < U0.card) : upt U0 m hm ∈ U0 := (U0.equivFin.symm ⟨m, hm⟩).2

lemma upt_inj {m m' : ℕ} {hm : m < U0.card} {hm' : m' < U0.card} (e : upt U0 m hm = upt U0 m' hm') : m = m' := by
  have h := U0.equivFin.symm.injective (Subtype.ext e)
  exact Fin.mk.inj h

lemma two_j (j : Fin (U0.card / 2)) : 2 * j.val < U0.card ∧ 2 * j.val + 1 < U0.card := by
  have := j.isLt; omega

noncomputable def endx (U0 : Finset ι) (j : Fin (U0.card / 2)) : ι := upt U0 (2 * j.val) (two_j j).1

noncomputable def endy (U0 : Finset ι) (j : Fin (U0.card / 2)) : ι := upt U0 (2 * j.val + 1) (two_j j).2

lemma end_ne (j : Fin (U0.card / 2)) : endx U0 j ≠ endy U0 j := fun e => by
  have := upt_inj e; omega

variable (H : Rank a B D cd nn n h k lev P Γ) [Nonempty ι] (sub : U0 ⊆ S) (V0 : ∀ x ∈ U0, lev x = 0)

lemma len_le (H : Rank a B D cd nn n h k lev P Γ) : 2 * Tm B D n ≤ Lm k B D n := by
  have := H.k2
  unfold Lm
  nlinarith

noncomputable def demI (p : Fin (U0.card / 2) × Fin 3) : Demand (fam lev P) S (Lm k B D n) :=
  bridgeDemand (mats H.walk) 2 (x := endx U0 p.1) (y := endy U0 p.1) (sub (upt_mem _ _)) (sub (upt_mem _ _))
    (len := 2 * Tm B D n) (T := Tm B D n) (l := lsize lev) H.lpos (fun _ hs x y => H.maxQ hs x y)
    (H.lowQ (V0 _ (upt_mem _ _)) (V0 _ (upt_mem _ _))) (len_le H)

lemma demI_mult : Mult (demI H sub V0) 3 := by
  intro x
  set F := univ.filter fun p : (Fin (U0.card / 2) × Fin 3) × Bool => (demI H sub V0 p.1).st p.2 = x with hF
  have key : ∀ p ∈ F, ∃ hm : 2 * p.1.1.val + (if p.2 then 0 else 1) < U0.card, upt U0 _ hm = x := by
    rintro ⟨⟨j, t⟩, e⟩ hp
    have h := (mem_filter.1 hp).2
    cases e
    · exact ⟨(two_j j).2, h⟩
    · exact ⟨(two_j j).1, h⟩
  have inj : Set.InjOn (fun p : (Fin (U0.card / 2) × Fin 3) × Bool => p.1.2) F := by
    rintro ⟨⟨j, t⟩, e⟩ hp ⟨⟨j', t'⟩, e'⟩ hp' (tt : t = t')
    obtain ⟨_, h1⟩ := key _ hp
    obtain ⟨_, h2⟩ := key _ hp'
    have m := upt_inj (h1.trans h2.symm)
    dsimp only at m
    have : j.val = j'.val ∧ e = e' := by
      cases e <;> cases e' <;> simp at m ⊢ <;> omega
    rw [Fin.ext this.1, this.2, tt]
  have := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) inj
  simpa using this

/-! ## Lengths are even -/

lemma Q0_ne {x y : ι} (c : Q0 lev P x y ≠ 0) : (lev x = 0 ∧ lev y = 1) ∨ (lev x = 1 ∧ lev y = 0) := by
  unfold Q0 at c
  split_ifs at c with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl c

/-- Along a chain of `Q0` from level `0`, the level is the parity of the position. -/
lemma chain_lev (H : Rank a B D cd nn n h k lev P Γ) (p : ℕ → ι) (m : ℕ) (h0 : lev (p 0) = 0)
    (c : ∀ i < m, Q0 lev P (p i) (p (i + 1)) ≠ 0) : ∀ i ≤ m, lev (p i) = ((i % 2 : ℕ) : ZMod k) := by
  have ne := H.walk.two
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    have l := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · have e' : (i + 1) % 2 = 1 := by omega
      rw [e, Nat.cast_zero] at l
      rw [e', Nat.cast_one]
      rcases Q0_ne (c i (by omega)) with q | q
      · exact q.2
      · exact absurd (q.1.symm.trans l) ne
    · have e' : (i + 1) % 2 = 0 := by omega
      rw [e, Nat.cast_one] at l
      rw [e', Nat.cast_zero]
      rcases Q0_ne (c i (by omega)) with q | q
      · exact absurd (l.symm.trans q.1) ne
      · exact q.2

/-! ## The cycles -/

/-- A system of `m` disjoint cycles, inside `V`. -/
structure Cyc (lev : ι → ZMod k) (P : ι → ι → ℝ) (m : ℕ) (V : Finset ι) where
  s : Fin m → ℕ
  L : ∀ j, ZMod (s j) → ι
  R : ∀ j, ZMod (s j) → ι
  ne : ∀ j, NeZero (s j)
  even : ∀ j, Even (s j)
  injL : Function.Injective fun p : Σ j, ZMod (s j) => L p.1 p.2
  injR : Function.Injective fun p : Σ j, ZMod (s j) => R p.1 p.2
  levL : ∀ j i, lev (L j i) = 0
  levR : ∀ j i, lev (R j i) = 1
  coupled : ∀ j i, P (L j i) (R j i) ≠ 0
  swapped : ∀ j i, P (L j i) (R j (i + 1)) ≠ 0
  memL : ∀ j i, L j i ∈ V
  memR : ∀ j i, R j i ∈ V

/-- One cycle, as a periodic sequence. -/
structure OneCycle (lev : ι → ZMod k) (P : ι → ι → ℝ) (V : Finset ι) where
  s : ℕ
  s2 : 2 ≤ s
  even : Even s
  v : ℕ → ι
  adj : ∀ m < 2 * s, Q0 lev P (v m) (v ((m + 1) % (2 * s))) ≠ 0
  inj : ∀ m < 2 * s, ∀ m' < 2 * s, v m = v m' → m = m'
  lv : ∀ m < 2 * s, lev (v m) = ((m % 2 : ℕ) : ZMod k)
  mem : ∀ m < 2 * s, v m ∈ V

include H

lemma one_cycle (ω : ∀ i, (demI H sub V0 i).Om) {J μ : ℕ} {BS : Finset ι} {N : ι → ι → Prop}
    (ok : Success (demI H sub V0) BS N J μ ω) (j : Fin (U0.card / 2)) :
    ∃ C : OneCycle lev P (allPts (demI H sub V0) ω), ∀ m < 2 * C.s,
      (∃ t, C.v m ∈ pts (demI H sub V0) ω (j, t)) ∧
      (C.v m ∈ S → C.v m = endx U0 j ∨ C.v m = endy U0 j) := by
  have path : ∀ t : Fin 3, ∃ p, PathIn (Q0 lev P) (endx U0 j) (endy U0 j) (pts (demI H sub V0) ω (j, t)) p := fun t =>
    bridge_path (mats H.walk) 2 (sub (upt_mem _ _)) (sub (upt_mem _ _)) H.lpos
      (fun _ hs x y => H.maxQ hs x y) (H.lowQ (V0 _ (upt_mem _ _)) (V0 _ (upt_mem _ _))) (len_le H) le_rfl
      ω ok (j, t) rfl
  choose p hp using path
  -- the paths as sequences
  set x := endx U0 j with hx
  set y := endy U0 j with hy
  set w : Fin 3 → ℕ → ι := fun t i => (p t).getD i x with hw
  set e : Fin 3 → ℕ := fun t => (p t).length - 1 with he
  have len : ∀ t, (p t).length = e t + 1 := by
    intro t
    have : (p t) ≠ [] := fun c => by
      have h1 := (hp t).head
      rw [c] at h1
      simp at h1
    have := List.length_pos_iff.2 this
    simp only [he]; omega
  have get : ∀ t i (hi : i < (p t).length), w t i = (p t)[i] := fun t i hi => by
    simp only [hw]; exact List.getD_eq_getElem _ _ hi
  have w0 : ∀ t, w t 0 = x := by
    intro t
    have h1 := (hp t).head
    rw [List.head?_eq_getElem?] at h1
    simp only [hw]
    rw [List.getD_eq_getElem?_getD, h1]; rfl
  have we : ∀ t, w t (e t) = y := by
    intro t
    have h1 := (hp t).last
    rw [List.getLast?_eq_getElem?] at h1
    simp only [hw, he]
    rw [List.getD_eq_getElem?_getD, h1]; rfl
  have chain : ∀ t i, i < e t → Q0 lev P (w t i) (w t (i + 1)) ≠ 0 := by
    intro t i hi
    have l := len t
    rw [get t i (by omega), get t (i + 1) (by omega)]
    exact List.isChain_iff_getElem.1 (hp t).chain i (by omega)
  have winj : ∀ t i i', i ≤ e t → i' ≤ e t → w t i = w t i' → i = i' := by
    intro t i i' h1 h2 c
    have l := len t
    rw [get t i (by omega), get t i' (by omega)] at c
    exact (hp t).nodup.getElem_inj_iff.1 c
  have wmem : ∀ t i, i ≤ e t → w t i ∈ pts (demI H sub V0) ω (j, t) := by
    intro t i hi
    have l := len t
    rw [get t i (by omega)]
    exact (hp t).sub _ (List.getElem_mem _)
  have lv : ∀ t i, i ≤ e t → lev (w t i) = ((i % 2 : ℕ) : ZMod k) := fun t =>
    chain_lev H (w t) (e t) (by rw [w0]; exact V0 _ (upt_mem _ _)) (chain t)
  have even : ∀ t, e t % 2 = 0 := by
    intro t
    have l := lv t (e t) le_rfl
    rw [we, show lev y = 0 from V0 _ (upt_mem _ _)] at l
    rcases Nat.mod_two_eq_zero_or_one (e t) with c | c
    · exact c
    · rw [c, Nat.cast_one] at l
      exact absurd l.symm H.walk.two
  have two : ∀ t, 2 ≤ e t := by
    intro t
    have : e t ≠ 0 := fun c => by
      have h1 := we t
      rw [c, w0] at h1
      exact end_ne j h1
    have := even t
    omega
  -- two lengths agree mod four
  obtain ⟨t, t', tt, four⟩ : ∃ t t' : Fin 3, t ≠ t' ∧ e t % 4 = e t' % 4 := by
    have h0 := even 0
    have h1 := even 1
    have h2 := even 2
    have c : e 0 % 4 = e 1 % 4 ∨ e 0 % 4 = e 2 % 4 ∨ e 1 % 4 = e 2 % 4 := by omega
    rcases c with c | c | c
    exacts [⟨0, 1, by decide, c⟩, ⟨0, 2, by decide, c⟩, ⟨1, 2, by decide, c⟩]
  set α := e t with hα
  set β := e t' with hβ
  have α2 : 2 ≤ α := two t
  have β2 : 2 ≤ β := two t'
  have αe : α % 2 = 0 := even t
  have βe : β % 2 = 0 := even t'
  set s := (α + β) / 2 with hs
  have s2 : 2 * s = α + β := by omega
  set v : ℕ → ι := fun m => if m ≤ α then w t m else w t' (α + β - m) with hv
  have v1 : ∀ m ≤ α, v m = w t m := fun m hm => if_pos hm
  have v2 : ∀ m, α < m → v m = w t' (α + β - m) := fun m hm => if_neg (by omega)
  -- the interior of the second path is outside `S`
  have inS : ∀ t i, i ≤ e t → w t i ∈ S → w t i = x ∨ w t i = y := by
    intro t i hi hS
    obtain ⟨d, τ, l, q⟩ := (mem_pts (demI H sub V0)).1 (wmem t i hi)
    obtain ⟨-, h2⟩ := ok.visit_S l (q ▸ hS)
    rw [← q, h2]
    cases d
    exacts [Or.inr rfl, Or.inl rfl]
  have cross : ∀ i ≤ α, ∀ i', 0 < i' → i' < β → w t i ≠ w t' i' := by
    intro i hi i' h1 h2 c
    have m1 := wmem t i hi
    have m2 := wmem t' i' (by omega)
    rw [← c] at m2
    have hS := ok.disjoint (i := (j, t)) (j := (j, t')) (fun q => tt (Prod.ext_iff.1 q).2) m1 m2
    rw [c] at hS
    rcases inS t' i' (by omega) hS with q | q
    · rw [← w0 t'] at q
      have := winj t' i' 0 (by omega) (Nat.zero_le _) q
      omega
    · rw [← we t'] at q
      have := winj t' i' β (by omega) le_rfl q
      omega
  have mem : ∀ m < 2 * s, (∃ t, v m ∈ pts (demI H sub V0) ω (j, t)) := by
    intro m hm
    rcases le_or_gt m α with c | c
    · exact ⟨t, v1 m c ▸ wmem t m c⟩
    · exact ⟨t', v2 m c ▸ wmem t' _ (by omega)⟩
  refine ⟨⟨s, by omega, ?_, v, fun m hm => ?_, fun m hm m' hm' c => ?_, fun m hm => ?_, fun m hm => ?_⟩,
    fun m hm => ⟨mem m hm, fun hS => ?_⟩⟩
  · exact Nat.even_iff.2 (by omega)
  · rcases lt_trichotomy m α with c | c | c
    · rw [Nat.mod_eq_of_lt (by omega), v1 m (by omega), v1 (m + 1) (by omega)]
      exact chain t m c
    · subst c
      rw [Nat.mod_eq_of_lt (by omega), v1 α le_rfl, v2 (α + 1) (by omega), show α + β - (α + 1) = β - 1 by omega,
        we t, ← we t', Q0_symm H.walk]
      have := chain t' (β - 1) (by omega)
      rwa [show β - 1 + 1 = β by omega] at this
    · rcases (show m + 1 < 2 * s ∨ m + 1 = 2 * s by omega) with d | d
      · rw [Nat.mod_eq_of_lt d, v2 m c, v2 (m + 1) (by omega), Q0_symm H.walk]
        have := chain t' (α + β - (m + 1)) (by omega)
        rwa [show α + β - (m + 1) + 1 = α + β - m by omega] at this
      · rw [d, Nat.mod_self, v2 m c, v1 0 (Nat.zero_le _), show α + β - m = 1 by omega, w0, ← w0 t',
          Q0_symm H.walk]
        exact chain t' 0 (by omega)
  · rcases le_or_gt m α with c1 | c1 <;> rcases le_or_gt m' α with c2 | c2
    · rw [v1 m c1, v1 m' c2] at c
      exact winj t m m' c1 c2 c
    · rw [v1 m c1, v2 m' c2] at c
      exact absurd c (cross m c1 _ (by omega) (by omega))
    · rw [v2 m c1, v1 m' c2] at c
      exact absurd c.symm (cross m' c2 _ (by omega) (by omega))
    · rw [v2 m c1, v2 m' c2] at c
      have := winj t' _ _ (by omega) (by omega) c
      omega
  · rcases le_or_gt m α with c | c
    · rw [v1 m c]; exact lv t m c
    · rw [v2 m c, lv t' _ (by omega), show (α + β - m) % 2 = m % 2 by omega]
  · obtain ⟨t, h⟩ := mem m hm
    exact mem_biUnion.2 ⟨_, mem_univ _, h⟩
  · obtain ⟨t, h⟩ := mem m hm
    obtain ⟨d, τ, l, q⟩ := (mem_pts (demI H sub V0)).1 h
    obtain ⟨-, h2⟩ := ok.visit_S l (q ▸ hS)
    change v m = x ∨ v m = y
    rw [← q, h2]
    cases d
    exacts [Or.inr rfl, Or.inl rfl]

theorem cycles_exist (ω : ∀ i, (demI H sub V0 i).Om) {J μ : ℕ} {BS : Finset ι} {N : ι → ι → Prop}
    (ok : Success (demI H sub V0) BS N J μ ω) :
    Nonempty (Cyc lev P (U0.card / 2) (allPts (demI H sub V0) ω)) := by
  choose C hC using fun j => one_cycle H sub V0 ω ok j
  -- different cycles are disjoint
  have disj : ∀ j j' m m', m < 2 * (C j).s → m' < 2 * (C j').s → (C j).v m = (C j').v m' → j = j' := by
    intro j j' m m' hm hm' c
    by_contra ne
    obtain ⟨⟨t, h1⟩, s1⟩ := hC j m hm
    obtain ⟨⟨t', h2⟩, s2⟩ := hC j' m' hm'
    rw [← c] at h2
    have hS := ok.disjoint (i := (j, t)) (j := (j', t')) (fun q => ne (Prod.ext_iff.1 q).1) h1 h2
    have a1 := s1 hS
    have a2 := s2 (c ▸ hS)
    rw [← c] at a2
    have key : ∀ z, (z = endx U0 j ∨ z = endy U0 j) → (z = endx U0 j' ∨ z = endy U0 j') → False := by
      intro z p q
      apply ne
      apply Fin.ext
      rcases p with p | p <;> rcases q with q | q <;> have := upt_inj (p.symm.trans q) <;> omega
    exact key _ a1 a2
  have pos : ∀ j, 0 < (C j).s := fun j => by have := (C j).s2; omega
  haveI ne : ∀ j, NeZero (C j).s := fun j => ⟨(pos j).ne'⟩
  have lt : ∀ j (i : ZMod (C j).s), 2 * i.val < 2 * (C j).s := fun j i => by
    have := ZMod.val_lt i; omega
  set L : ∀ j, ZMod (C j).s → ι := fun j i => (C j).v (2 * i.val) with hL
  set R : ∀ j, ZMod (C j).s → ι := fun j i => (C j).v ((2 * i.val + (2 * (C j).s - 1)) % (2 * (C j).s)) with hR
  have rlt : ∀ j (i : ZMod (C j).s), (2 * i.val + (2 * (C j).s - 1)) % (2 * (C j).s) < 2 * (C j).s :=
    fun j i => Nat.mod_lt _ (by have := pos j; omega)
  have rodd : ∀ j (i : ZMod (C j).s), ((2 * i.val + (2 * (C j).s - 1)) % (2 * (C j).s)) % 2 = 1 := by
    intro j i
    have := pos j
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
    omega
  have levL : ∀ j i, lev (L j i) = 0 := fun j i => by
    rw [hL]
    dsimp only
    rw [(C j).lv _ (lt j i), Nat.mul_mod_right, Nat.cast_zero]
  have levR : ∀ j i, lev (R j i) = 1 := fun j i => by
    rw [hR]
    dsimp only
    rw [(C j).lv _ (rlt j i), rodd, Nat.cast_one]
  have arc : ∀ j i m, lev (L j i) = 0 → Q0 lev P (L j i) ((C j).v m) ≠ 0 → P (L j i) ((C j).v m) ≠ 0 := by
    intro j i m l c
    rwa [Q0_row_V0 H.walk l] at c
  refine ⟨⟨fun j => (C j).s, L, R, ne, fun j => (C j).even, ?_, ?_, levL, levR, ?_, ?_,
    fun j i => (C j).mem _ (lt j i), fun j i => (C j).mem _ (rlt j i)⟩⟩
  · rintro ⟨j, i⟩ ⟨j', i'⟩ c
    obtain rfl := disj j j' _ _ (lt j i) (lt j' i') c
    have := (C j).inj _ (lt j i) _ (lt j i') c
    rw [ZMod.val_injective _ (show i.val = i'.val by omega)]
  · rintro ⟨j, i⟩ ⟨j', i'⟩ c
    obtain rfl := disj j j' _ _ (rlt j i) (rlt j' i') c
    have e := (C j).inj _ (rlt j i) _ (rlt j i') c
    have h1 := ZMod.val_lt i
    have h2 := ZMod.val_lt i'
    have : i.val = i'.val := by
      have m : 2 * i.val ≡ 2 * i'.val [MOD 2 * (C j).s] := Nat.ModEq.add_right_cancel' _ e
      have := Nat.ModEq.eq_of_lt_of_lt m (lt j i) (lt j i')
      omega
    rw [ZMod.val_injective _ this]
  · intro j i
    have s := pos j
    refine arc j i _ (levL j i) ?_
    have h := (C j).adj _ (rlt j i)
    have e : ((2 * i.val + (2 * (C j).s - 1)) % (2 * (C j).s) + 1) % (2 * (C j).s) = 2 * i.val := by
      rw [Nat.mod_add_mod, show 2 * i.val + (2 * (C j).s - 1) + 1 = 2 * i.val + 2 * (C j).s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (lt j i)]
    rw [e] at h
    rwa [Q0_symm H.walk] at h
  · intro j i
    have s := pos j
    have il := ZMod.val_lt i
    have e : (2 * (i + 1).val + (2 * (C j).s - 1)) % (2 * (C j).s) = 2 * i.val + 1 := by
      have v1 : (i + 1).val = (i.val + 1) % (C j).s := by
        haveI : Fact (1 < (C j).s) := ⟨by have := (C j).s2; omega⟩
        rw [ZMod.val_add, ZMod.val_one]
      rw [v1, ← Nat.mul_mod_mul_left, Nat.mod_add_mod,
        show 2 * (i.val + 1) + (2 * (C j).s - 1) = 2 * i.val + 1 + 2 * (C j).s by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    change P (L j i) ((C j).v ((2 * (i + 1).val + (2 * (C j).s - 1)) % (2 * (C j).s))) ≠ 0
    rw [e]
    refine arc j i _ (levL j i) ?_
    have h := (C j).adj _ (lt j i)
    rwa [Nat.mod_eq_of_lt (show 2 * i.val + 1 < 2 * (C j).s by omega)] at h

end Realization.Families
