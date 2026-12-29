module

public import ArcMarginals.Realization.System.Network

@[expose] public section

/-!
# The network from anchored paths (combinatorial part)
-/

set_option linter.unusedSectionVars false

namespace Realization.Network

open Finset Function Relation Realization.System

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One imposed arc. -/
def Arc (R : Finset (ι × ι)) (u v : ι) : Prop := (u, v) ∈ R

/-- What the routing has to deliver, combinatorially. -/
structure Frame {k : ℕ} (lev : ι → ZMod k) (R : Finset (ι × ι)) (P : ι → ι → ℝ) where
  /-- number of cycles -/
  m : ℕ
  s : Fin m → ℕ
  ne : ∀ j, NeZero (s j)
  L : ∀ j, ZMod (s j) → ι
  Rr : ∀ j, ZMod (s j) → ι
  wiring : PartialWiring lev R
  supp : ∀ p ∈ R, P p.1 p.2 ≠ 0
  even : ∀ j, Even (s j)
  inj : Injective fun p : Σ j, ZMod (s j) => L p.1 p.2
  coupled : ∀ j i, (L j i, Rr j i) ∈ R
  swapped : ∀ j i, P (L j i) (Rr j (i + 1)) ≠ 0
  bridge : ∀ j i, i ≠ 0 → i ≠ 1 →
    ReflTransGen (fun u v => (u, v) ∈ R ∧ ∀ j' i', L j' i' ≠ u) (Rr j i) (L j (i + 1))
  /-- cycle `j` is linked to cycle `j + 1` -/
  next : ∀ j j' : Fin m, j'.val = j.val + 1 → ReflTransGen (Arc R) (Rr j 0) (L j' 1)
  /-- every imposed arc lies on a chain anchored at a cycle -/
  anchored : ∀ x ∈ exits R, (∃ j i, ReflTransGen (Arc R) x (L j i)) ∨ ∃ j i, ReflTransGen (Arc R) (Rr j i) x

lemma eqv_of_chain {r E : ι → ι → Prop} (h : ∀ u v, r u v → EqvGen E u v) {a b : ι}
    (c : ReflTransGen r a b) : EqvGen E a b := by
  induction c with
  | refl => exact EqvGen.refl _
  | tail _ hr ih => exact ih.trans _ _ _ (h _ _ hr)

theorem network_of_frame {k : ℕ} {lev : ι → ZMod k} {R : Finset (ι × ι)} {P : ι → ι → ℝ}
    (F : Frame lev R P) : Network lev R P := by
  haveI := F.ne
  refine ⟨F.wiring, F.supp, ⟨⟨Fin F.m, inferInstance, F.s, F.ne, F.L, F.Rr⟩, ?_⟩⟩
  set E : ι → ι → Prop := fun u v => (u, v) ∈ R ∨ ∃ j, u = F.L j 1 ∧ v = F.L j 2 with hE
  have arc : ∀ u v, Arc R u v → EqvGen E u v := fun u v h => EqvGen.rel _ _ (Or.inl h)
  have chain : ∀ a b, ReflTransGen (Arc R) a b → EqvGen E a b := fun a b c => eqv_of_chain arc c
  have cpl : ∀ j i, EqvGen E (F.L j i) (F.Rr j i) := fun j i => arc _ _ (F.coupled j i)
  -- all the exits of one exchanger
  have one : ∀ j (i : ZMod (F.s j)), EqvGen E (F.L j 1) (F.L j i) := by
    intro j
    have s2 : 2 ≤ F.s j := by
      have := (F.ne j).out
      obtain ⟨r, hr⟩ := F.even j
      omega
    haveI : Fact (1 < F.s j) := ⟨by omega⟩
    have h12 : EqvGen E (F.L j 1) (F.L j 2) := EqvGen.rel _ _ (Or.inr ⟨j, rfl, rfl⟩)
    have up : ∀ t : ℕ, 2 ≤ t → t ≤ F.s j → EqvGen E (F.L j 1) (F.L j (t : ZMod (F.s j))) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [Nat.cast_ofNat]; exact h12
      | succ t h2 ih =>
        intro hle
        have n0 : (t : ZMod (F.s j)) ≠ 0 := fun c => by
          have := congrArg ZMod.val c
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        have n1 : (t : ZMod (F.s j)) ≠ 1 := fun c => by
          have := congrArg ZMod.val c
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at this; omega
        have br : EqvGen E (F.Rr j t) (F.L j (t + 1)) :=
          eqv_of_chain (fun u v h => arc u v h.1) (F.bridge j _ n0 n1)
        rw [Nat.cast_succ]
        exact (ih (by omega)).trans _ _ _ ((cpl j _).trans _ _ _ br)
    intro i
    have hv : ((i.val : ℕ) : ZMod (F.s j)) = i := ZMod.natCast_zmod_val i
    rcases Nat.lt_or_ge i.val 2 with h | h
    · rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h0
      · have e : i = ((F.s j : ℕ) : ZMod (F.s j)) := by
          rw [ZMod.natCast_self, ← hv, h0, Nat.cast_zero]
        rw [e]; exact up _ s2 le_rfl
      · have e : i = 1 := by rw [← hv, h0, Nat.cast_one]
        rw [e]; exact EqvGen.refl _
    · rw [← hv]; exact up _ h (ZMod.val_lt i).le
  -- all the exchangers
  have all : ∀ (t : ℕ) (h0 : 0 < F.m) (h : t < F.m), EqvGen E (F.L ⟨0, h0⟩ 1) (F.L ⟨t, h⟩ 1) := by
    intro t h0
    induction t with
    | zero => intro _; exact EqvGen.refl _
    | succ t ih =>
      intro h
      have ht : t < F.m := by omega
      refine (ih ht).trans _ _ _ ((one ⟨t, ht⟩ 0).trans _ _ _ ((cpl ⟨t, ht⟩ 0).trans _ _ _ ?_))
      exact chain _ _ (F.next ⟨t, ht⟩ ⟨t + 1, h⟩ rfl)
  have base : ∀ (j j' : Fin F.m) i i', EqvGen E (F.L j i) (F.L j' i') := by
    intro j j' i i'
    have h0 : 0 < F.m := j.pos
    have a := (all j.val h0 j.isLt).trans _ _ _ (one j i)
    have b := (all j'.val h0 j'.isLt).trans _ _ _ (one j' i')
    exact (a.symm _ _).trans _ _ _ b
  have anch : ∀ x ∈ exits R, ∃ j i, EqvGen E x (F.L j i) := by
    intro x hx
    rcases F.anchored x hx with ⟨j, i, c⟩ | ⟨j, i, c⟩
    · exact ⟨j, i, chain _ _ c⟩
    · exact ⟨j, i, ((cpl j i).trans _ _ _ (chain _ _ c)).symm _ _⟩
  refine
    { even := F.even
      inj := F.inj
      coupled := F.coupled
      swapped := F.swapped
      bridge := F.bridge
      connected := fun x hx y hy => ?_ }
  obtain ⟨j, i, hx'⟩ := anch x hx
  obtain ⟨j', i', hy'⟩ := anch y hy
  exact hx'.trans _ _ _ ((base j j' i i').trans _ _ _ (hy'.symm _ _))

end Realization.Network
