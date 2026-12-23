module

public import Mathlib

@[expose] public section

/-!
# Oriented exchangers and merging into one circuit
-/

set_option linter.unusedSectionVars false

namespace Realization.System

open Equiv Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `σ` leads from `a` to `b` without using the successor of any point of `S`. -/
def Leads (σ : Perm ι) (S : Set ι) (a b : ι) : Prop :=
  ∃ m : ℕ, (σ ^ m) a = b ∧ ∀ t < m, (σ ^ t) a ∉ S

lemma pow_eq_of_avoid {σ τ : Perm ι} {S : Set ι} (h : ∀ x ∉ S, τ x = σ x) {a : ι} :
    ∀ m : ℕ, (∀ t < m, (σ ^ t) a ∉ S) → (τ ^ m) a = (σ ^ m) a
  | 0, _ => rfl
  | m + 1, hm => by
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply,
      pow_eq_of_avoid h m fun t ht => hm t (ht.trans (Nat.lt_succ_self m)), h _ (hm m (Nat.lt_succ_self m))]

lemma Leads.transfer {σ τ : Perm ι} {S : Set ι} (h : ∀ x ∉ S, τ x = σ x) {a b : ι}
    (l : Leads σ S a b) : Leads τ S a b := by
  obtain ⟨m, hm, hav⟩ := l
  refine ⟨m, (pow_eq_of_avoid h m hav).trans hm, fun t ht => ?_⟩
  rw [pow_eq_of_avoid h t fun u hu => hav u (hu.trans ht)]
  exact hav t ht

lemma sameCycle_pow_self (σ : Perm ι) (a : ι) (m : ℕ) : σ.SameCycle a ((σ ^ m) a) :=
  ⟨m, by rw [zpow_natCast]⟩

lemma Leads.sameCycle {σ : Perm ι} {S : Set ι} {a b : ι} (l : Leads σ S a b) : σ.SameCycle a b := by
  obtain ⟨m, hm, -⟩ := l
  exact hm ▸ sameCycle_pow_self σ a m

/-- From the successor of a point of `S`, the orbit comes back to `S`. -/
lemma exists_leads (σ : Perm ι) (S : Set ι) {x : ι} (hx : x ∈ S) : ∃ y ∈ S, Leads σ S (σ x) y := by
  classical
  have ex : ∃ m : ℕ, (σ ^ m) (σ x) ∈ S := by
    refine ⟨orderOf σ - 1, ?_⟩
    have e : (σ ^ (orderOf σ - 1)) (σ x) = x := by
      rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
      rfl
    rwa [e]
  exact ⟨_, Nat.find_spec ex, Nat.find ex, rfl, fun t ht => Nat.find_min ex ht⟩

/-- Two returns from different successors of `S` reach different points. -/
lemma Leads.unique_start {σ : Perm ι} {S : Set ι} {x x' y : ι} (hx : x ∈ S) (hx' : x' ∈ S)
    (h : Leads σ S (σ x) y) (h' : Leads σ S (σ x') y) : x = x' := by
  obtain ⟨m, hm, hav⟩ := h
  obtain ⟨m', hm', hav'⟩ := h'
  have key : ∀ (x x' : ι) (m m' : ℕ), x' ∈ S → m ≤ m' → (σ ^ m) (σ x) = (σ ^ m') (σ x') →
      (∀ t < m', (σ ^ t) (σ x') ∉ S) → x ∈ S → x = x' := by
    intro x x' m m' _ hle he hav' hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, Perm.mul_apply] at he
    have he' : σ x = (σ ^ d) (σ x') := (σ ^ m).injective he
    cases d with
    | zero => exact σ.injective he'
    | succ d =>
      rw [pow_succ', Perm.mul_apply] at he'
      have hmem : (σ ^ d) (σ x') ∈ S := σ.injective he' ▸ hx
      exact absurd hmem (hav' d (by omega))
  rcases le_total m m' with hle | hle
  · exact key x x' m m' hx' hle (hm.trans hm'.symm) hav' hx
  · exact (key x' x m' m hx hle (hm'.trans hm.symm) hav hx').symm

/-! ## One exchanger -/

section One

variable {s : ℕ} [NeZero s] (L : ZMod s → ι) (hL : Injective L)

/-- The rotation `L i → L (i+1)`, identity elsewhere. -/
noncomputable def rot : Perm ι :=
  (Equiv.addRight (1 : ZMod s)).extendDomain (Equiv.ofInjective L hL)

lemma rot_apply (i : ZMod s) : rot L hL (L i) = L (i + 1) := by
  have h := Equiv.Perm.extendDomain_apply_image (Equiv.addRight (1 : ZMod s))
    (Equiv.ofInjective L hL) i
  simpa [rot] using h

lemma rot_apply_not {x : ι} (hx : x ∉ Set.range L) : rot L hL x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ hx

/-- The switched permutation. -/
noncomputable def switch (σ : Perm ι) : Perm ι := σ * rot L hL

lemma switch_apply (σ : Perm ι) (i : ZMod s) : switch L hL σ (L i) = σ (L (i + 1)) := by
  rw [switch, Perm.mul_apply, rot_apply]

lemma switch_apply_not (σ : Perm ι) {x : ι} (hx : x ∉ Set.range L) : switch L hL σ x = σ x := by
  rw [switch, Perm.mul_apply, rot_apply_not L hL hx]

variable {L hL}

/-- **The exchanger.** The `bridge` paths avoid the exits of the exchanger. -/
theorem merge_one (hs : Even s) (σ : Perm ι)
    (bridge : ∀ i : ZMod s, i ≠ 0 → i ≠ 1 → Leads σ (Set.range L) (σ (L i)) (L (i + 1)))
    (hne : ¬ σ.SameCycle (L 1) (L 2)) :
    (∀ x y, σ.SameCycle x y → (switch L hL σ).SameCycle x y) ∧
      (switch L hL σ).SameCycle (L 1) (L 2) := by
  classical
  set τ := switch L hL σ with hτ
  have s2 : 2 ≤ s := by
    have := NeZero.ne s
    obtain ⟨r, hr⟩ := hs; omega
  haveI : Fact (1 < s) := ⟨by omega⟩
  have c0 : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
  have nat_ne : ∀ j : ℕ, 2 ≤ j → j < s → (j : ZMod s) ≠ 0 ∧ (j : ZMod s) ≠ 1 := by
    intro j h2 hj
    constructor <;> intro h <;> have := congrArg ZMod.val h
    · rw [ZMod.val_natCast_of_lt hj, ZMod.val_zero] at this; omega
    · rw [ZMod.val_natCast_of_lt hj, ZMod.val_one] at this; omega
  -- in `σ`, all the `L j` with `j ≠ 1` are on the cycle of `L 2`
  have cyc : ∀ j : ℕ, 2 ≤ j → j ≤ s → σ.SameCycle (L 2) (L (j : ZMod s)) := by
    intro j h2
    induction j, h2 using Nat.le_induction with
    | base => intro _; rw [Nat.cast_ofNat]
    | succ j h2 ih =>
      intro hj
      obtain ⟨n0, n1⟩ := nat_ne j h2 (by omega)
      have h := (bridge _ n0 n1).sameCycle
      rw [Perm.sameCycle_apply_left] at h
      rw [Nat.cast_succ]
      exact (ih (by omega)).trans h
  have L0 : σ.SameCycle (L 2) (L 0) := c0 ▸ cyc s s2 le_rfl
  -- returns to the exchanger, transported to `τ`
  have off : ∀ x ∉ Set.range L, τ x = σ x := fun x hx => switch_apply_not L hL σ hx
  have ret : ∀ j : ZMod s, ∃ k : ZMod s, Leads σ (Set.range L) (σ (L j)) (L k) ∧
      τ.SameCycle (σ (L j)) (L k) := by
    intro j
    obtain ⟨y, ⟨k, rfl⟩, l⟩ := exists_leads σ (Set.range L) (x := L j) ⟨j, rfl⟩
    exact ⟨k, l, (l.transfer off).sameCycle⟩
  have back : ∀ j k : ZMod s, Leads σ (Set.range L) (σ (L j)) (L k) → σ.SameCycle (L j) (L k) :=
    fun j k l => Perm.sameCycle_apply_left.1 l.sameCycle
  -- the return from the successor of `L 1` is `L 1`
  have r1 : τ.SameCycle (σ (L 1)) (L 1) := by
    obtain ⟨k, l, t⟩ := ret 1
    by_cases hk : k = 1
    · rwa [hk] at t
    refine absurd ?_ hne
    have hv : ((k.val : ℕ) : ZMod s) = k := ZMod.natCast_zmod_val k
    have h2k : σ.SameCycle (L 2) (L k) := by
      rcases Nat.lt_or_ge k.val 2 with h | h
      · have : k.val = 0 := by
          rcases (show k.val = 0 ∨ k.val = 1 by omega) with h0 | h0
          · exact h0
          · rw [h0, Nat.cast_one] at hv; exact absurd hv.symm hk
        rw [← hv, this, Nat.cast_zero]; exact L0
      · rw [← hv]; exact cyc _ h (ZMod.val_lt k).le
    exact (back _ _ l).trans h2k.symm
  -- the return from the successor of `L 0` is `L 2`
  have r0 : τ.SameCycle (σ (L 0)) (L 2) := by
    obtain ⟨k, l, t⟩ := ret 0
    have k1 : k ≠ 1 := by
      intro h; subst h
      exact hne ((L0.trans (back _ _ l)).symm)
    by_cases hk : k = 2
    · rwa [hk] at t
    have n0 : k - 1 ≠ 0 := sub_ne_zero.2 k1
    have n1 : k - 1 ≠ 1 := fun h => hk (by rw [sub_eq_iff_eq_add] at h; rw [h, one_add_one_eq_two])
    have b := bridge _ n0 n1
    rw [sub_add_cancel] at b
    have := Leads.unique_start (S := Set.range L) ⟨0, rfl⟩ ⟨k - 1, rfl⟩ l b
    exact absurd (hL this).symm n0
  have hop : ∀ j : ZMod s, τ.SameCycle (L j) (σ (L (j + 1))) := fun j => by
    rw [← switch_apply L hL σ j, ← hτ, Perm.sameCycle_apply_right]
  have two : ∀ j : ℕ, j + 1 < s → 1 ≤ j → τ.SameCycle (L (j : ZMod s)) (L ((j + 2 : ℕ) : ZMod s)) := by
    intro j hj h1
    obtain ⟨n0, n1⟩ := nat_ne (j + 1) (by omega) hj
    have b := ((bridge _ n0 n1).transfer off).sameCycle
    rw [Nat.cast_succ] at b
    have h := (hop (j : ZMod s)).trans b
    have e : (j : ZMod s) + 1 + 1 = ((j + 2 : ℕ) : ZMod s) := by push_cast; ring
    rwa [e] at h
  have odd : ∀ m : ℕ, 2 * m + 1 < s → τ.SameCycle (L 1) (L ((2 * m + 1 : ℕ) : ZMod s)) := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.mul_zero, Nat.zero_add, Nat.cast_one]
    | succ m ih =>
      intro hm
      have := two (2 * m + 1) (by omega) (by omega)
      exact (ih (by omega)).trans this
  have even : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ s → τ.SameCycle (L 2) (L ((2 * m : ℕ) : ZMod s)) := by
    intro m h1
    induction m, h1 using Nat.le_induction with
    | base => intro _; rw [Nat.mul_one, Nat.cast_ofNat]
    | succ m h1 ih =>
      intro hm
      have := two (2 * m) (by omega) (by omega)
      exact (ih (by omega)).trans this
  obtain ⟨r, hr⟩ := hs
  have h12 : τ.SameCycle (L 1) (L 2) := by
    have h := odd (r - 1) (by omega)
    refine h.trans ((hop _).trans ?_)
    have e : ((2 * (r - 1) + 1 : ℕ) : ZMod s) + 1 = 0 := by
      rw [← Nat.cast_succ, show (2 * (r - 1) + 1).succ = s by omega, c0]
    rw [e]; exact r0
  have all : ∀ j : ZMod s, τ.SameCycle (L 1) (L j) := by
    intro j
    have hv : ((j.val : ℕ) : ZMod s) = j := ZMod.natCast_zmod_val j
    have hlt : j.val < s := ZMod.val_lt j
    rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · by_cases h0 : m = 0
      · have : j = 0 := by rw [← hv, hm, h0, Nat.add_zero, Nat.cast_zero]
        rw [this]
        have h0' : τ.SameCycle (L 0) (σ (L 1)) := by simpa using hop 0
        have h := h0'.trans r1
        exact h.symm
      · have h := even m (by omega) (by omega)
        rw [show 2 * m = j.val by omega, hv] at h
        exact h12.trans h
    · have h := odd m (by omega)
      rwa [← hm, hv] at h
  refine ⟨fun x y h => ?_, h12⟩
  have step : ∀ x, τ.SameCycle x (σ x) := by
    intro x
    by_cases hx : x ∈ Set.range L
    · obtain ⟨j, rfl⟩ := hx
      have h := hop (j - 1)
      rw [sub_add_cancel] at h
      exact (all j).symm.trans ((all (j - 1)).trans h)
    · rw [← off x hx, Perm.sameCycle_apply_right]
  have pows : ∀ (n : ℕ) (x : ι), τ.SameCycle x ((σ ^ n) x) := by
    intro n x
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (step _)
  obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq''
  exact hn ▸ pows n x

end One

/-! ## Merging all the cycles -/

lemma Leads.mono {σ : Perm ι} {S T : Set ι} (h : S ⊆ T) {a b : ι} (l : Leads σ T a b) :
    Leads σ S a b := by
  obtain ⟨m, hm, hav⟩ := l
  exact ⟨m, hm, fun t ht hmem => hav t ht (h hmem)⟩

/-- **Merging.** Exchangers `j : J` with pairwise distinct points `L j i`. If the bridges
of every exchanger avoid all the points of all the exchangers, and if the cycles of `σ₀` and the pairs
`L j 1 ~ L j 2` connect everything, then switching some of the exchangers gives one single cycle. -/
theorem merge_all {J : Type*} [Fintype J] (s : J → ℕ) [∀ j, NeZero (s j)] (hs : ∀ j, Even (s j))
    (L : ∀ j, ZMod (s j) → ι) (hL : Injective fun p : Σ j, ZMod (s j) => L p.1 p.2) (σ₀ : Perm ι)
    (S : Set ι) (hS : ∀ x, x ∈ S ↔ ∃ j i, L j i = x)
    (bridge : ∀ j, ∀ i : ZMod (s j), i ≠ 0 → i ≠ 1 → Leads σ₀ S (σ₀ (L j i)) (L j (i + 1)))
    (conn : ∀ x y, Relation.EqvGen
      (fun x y => σ₀.SameCycle x y ∨ ∃ j, x = L j 1 ∧ y = L j 2) x y) :
    ∃ σ : Perm ι, (∀ x y, σ.SameCycle x y) ∧ (∀ x ∉ S, σ x = σ₀ x) ∧
      ∀ j i, σ (L j i) = σ₀ (L j i) ∨ σ (L j i) = σ₀ (L j (i + 1)) := by
  classical
  have inj : ∀ j, Injective (L j) := fun j a b h => by
    have := hL (a₁ := ⟨j, a⟩) (a₂ := ⟨j, b⟩) h
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  have disj : ∀ j j' a b, L j a = L j' b → j = j' := fun j j' a b h =>
    (Sigma.mk.inj_iff.1 (hL (a₁ := ⟨j, a⟩) (a₂ := ⟨j', b⟩) h)).1
  have main : ∀ T : Finset J, ∃ σ : Perm ι, (∀ x ∉ S, σ x = σ₀ x) ∧
      (∀ j ∉ T, ∀ i, σ (L j i) = σ₀ (L j i)) ∧
      (∀ j i, σ (L j i) = σ₀ (L j i) ∨ σ (L j i) = σ₀ (L j (i + 1))) ∧
      (∀ x y, σ₀.SameCycle x y → σ.SameCycle x y) ∧ ∀ j ∈ T, σ.SameCycle (L j 1) (L j 2) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨σ₀, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => Or.inl rfl, fun _ _ h => h,
        fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | @insert j T hj ih =>
      obtain ⟨σ, off, unused, val, coarse, merged⟩ := ih
      by_cases hc : σ.SameCycle (L j 1) (L j 2)
      · refine ⟨σ, off, fun j' h i => unused j' (fun c => h (Finset.mem_insert_of_mem c)) i, val,
          coarse, fun j' h => ?_⟩
        rcases Finset.mem_insert.1 h with rfl | h
        · exact hc
        · exact merged j' h
      have br : ∀ i : ZMod (s j), i ≠ 0 → i ≠ 1 →
          Leads σ (Set.range (L j)) (σ (L j i)) (L j (i + 1)) := by
        intro i h0 h1
        rw [unused j hj i]
        refine ((bridge j i h0 h1).transfer off).mono ?_
        rintro x ⟨a, rfl⟩
        exact (hS _).2 ⟨j, a, rfl⟩
      obtain ⟨co, m12⟩ := merge_one (hL := inj j) (hs j) σ br hc
      have other : ∀ j', j' ≠ j → ∀ i, switch (L j) (inj j) σ (L j' i) = σ (L j' i) := by
        intro j' h i
        refine switch_apply_not _ _ σ ?_
        rintro ⟨a, ha⟩
        exact h (disj _ _ _ _ ha).symm
      refine ⟨switch (L j) (inj j) σ, fun x hx => ?_, fun j' h i => ?_, fun j' i => ?_,
        fun x y h => co x y (coarse x y h), fun j' h => ?_⟩
      · rw [switch_apply_not _ _ σ fun ⟨a, ha⟩ => hx ((hS x).2 ⟨j, a, ha⟩), off x hx]
      · have h1 : j' ≠ j := fun c => h (c ▸ Finset.mem_insert_self _ _)
        rw [other j' h1, unused j' fun c => h (Finset.mem_insert_of_mem c)]
      · by_cases h : j' = j
        · subst h
          right
          rw [switch_apply, unused j' hj]
        · rw [other j' h]; exact val j' i
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact m12
        · exact co _ _ (merged j' h)
  obtain ⟨σ, off, -, val, coarse, merged⟩ := main Finset.univ
  refine ⟨σ, fun x y => ?_, off, val⟩
  induction conn x y with
  | rel x y h =>
    rcases h with h | ⟨j, rfl, rfl⟩
    · exact coarse _ _ h
    · exact merged j (Finset.mem_univ j)
  | refl x => exact Perm.SameCycle.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## A concrete exchanger with `s = 4`

Eight points: `L i = i`, `R i = 4 + i`. Fixed arcs: the bridges `R 2 → L 3`, `R 3 → L 0`, and the two outer
paths, here single arcs closing each traversal. Before switching there are two oriented circuits, after it a
single one, and only the four successors of the `L i` have changed. -/

/-- `L i → R i`, `R 0 → L 2`, `R 1 → L 1`, `R 2 → L 3`, `R 3 → L 0`. -/
def exBefore : Perm (Fin 8) where
  toFun := ![4, 5, 6, 7, 2, 1, 3, 0]
  invFun := ![7, 5, 4, 6, 0, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The same with `L i → R (i+1)`. -/
def exAfter : Perm (Fin 8) where
  toFun := ![5, 6, 7, 4, 2, 1, 3, 0]
  invFun := ![7, 5, 4, 6, 3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- Two circuits before, one after. -/
theorem exchanger_example :
    ¬ exBefore.SameCycle 1 2 ∧ (∀ x y, exAfter.SameCycle x y) ∧ ∀ x : Fin 8, 4 ≤ x → exAfter x = exBefore x := by
  refine ⟨?_, ?_, by decide⟩
  · rintro h
    have inv : ∀ x : Fin 8, (x = 1 ∨ x = 5) → (exBefore x = 1 ∨ exBefore x = 5) := by decide
    obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq''
    have : ∀ n : ℕ, (exBefore ^ n) 1 = 1 ∨ (exBefore ^ n) 1 = 5 := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact inv _ ih
    rcases this n with h | h <;> rw [hn] at h <;> exact absurd h (by decide)
  · have all : ∀ x : Fin 8, exAfter.SameCycle 0 x := by
      have h : ∀ x : Fin 8, ∃ n : Fin 8, (exAfter ^ (n : ℕ)) 0 = x := by decide
      intro x
      obtain ⟨n, hn⟩ := h x
      exact hn ▸ sameCycle_pow_self _ _ _
    exact fun x y => (all x).symm.trans (all y)

end Realization.System
