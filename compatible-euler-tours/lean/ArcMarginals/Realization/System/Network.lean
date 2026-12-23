module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Realization.System.Exchange

@[expose] public section

/-!
# The network and its merging
-/

set_option linter.unusedSectionVars false

namespace Realization.System

open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A family of exchangers: `L j i` are the exits which may be switched, `Rr j i` the entry coupled to `L j i`. -/
structure Exchangers (ι : Type) where
  J : Type
  fin : Fintype J
  s : J → ℕ
  ne : ∀ j, NeZero (s j)
  L : ∀ j, ZMod (s j) → ι
  Rr : ∀ j, ZMod (s j) → ι

attribute [instance] Exchangers.fin Exchangers.ne

/-- `X` is a system of exchangers of the landmarks `R`. -/
structure ExchangersOK (R : Finset (ι × ι)) (P : ι → ι → ℝ) (X : Exchangers ι) : Prop where
  even : ∀ j, Even (X.s j)
  inj : Injective fun p : Σ j, ZMod (X.s j) => X.L p.1 p.2
  coupled : ∀ j i, (X.L j i, X.Rr j i) ∈ R
  swapped : ∀ j i, P (X.L j i) (X.Rr j (i + 1)) ≠ 0
  /-- family III: from `R i` a chain of landmarks leads to `L (i+1)`, avoiding all exchanger exits -/
  bridge : ∀ j i, i ≠ 0 → i ≠ 1 →
    Relation.ReflTransGen (fun u v => (u, v) ∈ R ∧ ∀ j' i', X.L j' i' ≠ u) (X.Rr j i) (X.L j (i + 1))
  connected : ∀ x ∈ exits R, ∀ y ∈ exits R,
    Relation.EqvGen (fun u v => (u, v) ∈ R ∨ ∃ j, u = X.L j 1 ∧ v = X.L j 2) x y

/-- The network: landmarks in the support, one level up, carrying a connected system of exchangers. -/
structure Network {k : ℕ} (lev : ι → ZMod k) (R : Finset (ι × ι)) (P : ι → ι → ℝ) : Prop where
  wiring : PartialWiring lev R
  supp : ∀ p ∈ R, P p.1 p.2 ≠ 0
  exch : ∃ X : Exchangers ι, ExchangersOK R P X

lemma leads_of_chain {R : Finset (ι × ι)} {h : Equiv.Perm ι} (hR : ∀ p ∈ R, h p.1 = p.2) {S : Set ι}
    {a b : ι} {r : ι → ι → Prop} (hr : ∀ u v, r u v → (u, v) ∈ R ∧ u ∉ S)
    (c : Relation.ReflTransGen r a b) : Leads h S a b := by
  induction c using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | @head a c hac _ ih =>
    obtain ⟨m, hm, hav⟩ := ih
    replace hac := hr _ _ hac
    have e : h a = c := hR _ hac.1
    refine ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, e, hm], fun t ht => ?_⟩
    cases t with
    | zero => exact hac.2
    | succ t =>
      rw [pow_succ, Equiv.Perm.mul_apply, e]
      exact hav t (by omega)

/-- **Actions and merging**: one single circuit, changing landmark couplings only. -/
theorem exists_circuit {k : ℕ} {lev : ι → ZMod k} {R : Finset (ι × ι)} {P : ι → ι → ℝ}
    (N : Network lev R P) (h : Equiv.Perm ι) (hR : ∀ p ∈ R, h p.1 = p.2)
    (free : ∀ x, x ∉ exits R → P x (h x) ≠ 0) (cyc : CyclesMeet R h) :
    ∃ H : Equiv.Perm ι, IsCircuit H ∧ (∀ x, P x (H x) ≠ 0) ∧ ∀ x, x ∉ exits R → H x = h x := by
  obtain ⟨X, ok⟩ := N.exch
  set S : Set ι := {x | ∃ j i, X.L j i = x} with hS
  have Sex : ∀ x ∈ S, x ∈ exits R := by
    rintro x ⟨j, i, rfl⟩
    exact mem_image.2 ⟨_, ok.coupled j i, rfl⟩
  have val : ∀ j i, h (X.L j i) = X.Rr j i := fun j i => hR _ (ok.coupled j i)
  have br : ∀ j, ∀ i : ZMod (X.s j), i ≠ 0 → i ≠ 1 → Leads h S (h (X.L j i)) (X.L j (i + 1)) := by
    intro j i h0 h1
    rw [val]
    refine leads_of_chain hR (fun u v huv => ⟨huv.1, ?_⟩) (ok.bridge j i h0 h1)
    rintro ⟨j', i', e⟩
    exact huv.2 j' i' e
  have conn : ∀ x y, Relation.EqvGen
      (fun x y => h.SameCycle x y ∨ ∃ j, x = X.L j 1 ∧ y = X.L j 2) x y := by
    intro x y
    obtain ⟨x', sx, ex⟩ := cyc x
    obtain ⟨y', sy, ey⟩ := cyc y
    have mid := Relation.EqvGen.mono (p := fun x y => h.SameCycle x y ∨ ∃ j, x = X.L j 1 ∧ y = X.L j 2)
      (fun u v huv => by
        rcases huv with huv | huv
        · have e : h u = v := hR _ huv
          exact Or.inl ⟨1, by rw [zpow_one, e]⟩
        · exact Or.inr huv) x' y' (ok.connected x' ex y' ey)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl sx))
      (Relation.EqvGen.trans _ _ _ mid (Relation.EqvGen.rel _ _ (Or.inl sy.symm)))
  obtain ⟨H, one, off, two⟩ := merge_all X.s ok.even X.L ok.inj h S (fun _ => Iff.rfl) br conn
  refine ⟨H, one, fun x => ?_, fun x hx => off x fun c => hx (Sex x c)⟩
  by_cases hx : x ∈ S
  · obtain ⟨j, i, rfl⟩ := hx
    rcases two j i with e | e
    · rw [e, val]; exact N.supp _ (ok.coupled j i)
    · rw [e, val]; exact ok.swapped j i
  · rw [off x hx]
    by_cases he : x ∈ exits R
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      rw [hR p hp]; exact N.supp p hp
    · exact free x he

end Realization.System
