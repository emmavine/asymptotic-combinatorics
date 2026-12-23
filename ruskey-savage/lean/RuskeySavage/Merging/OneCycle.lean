module

public import RuskeySavage.Statements.Landmarks
public import RuskeySavage.Merging.Exchanges

@[expose] public section

/-!
# From the squares and the landmarks to a single cycle

`stepOneCycle_of` proves `StepOneCycle` from `StepSkeleton` and `StepLandmarks`. The merging of the cycles does not use
the orientation of the pieces: the orientation of the permutation given by the landmark theorem is forgotten.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The links of an oriented permutation `h`, seen without orientation: the exit of `x` is linked to the entry
of `h x`. -/
def mateOf {ι : Type} (h : Equiv.Perm ι) (e : ι × Bool) : ι × Bool :=
  if e.2 then (h e.1, false) else (h.symm e.1, true)

lemma mateOf_mate {ι : Type} (h : Equiv.Perm ι) : IsMate (mateOf h) := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, c⟩ <;> cases c <;> simp [mateOf]

/-- Same cycle of `h`: same cycle without orientation. -/
lemma sameCyc_of_sameCycle {ι : Type} [Finite ι] {h : Equiv.Perm ι} {x y : ι}
    (hxy : h.SameCycle x y) (c d : Bool) : SameCyc twin (mateOf h) (x, c) (y, d) := by
  have htw : ∀ x c d, SameCyc twin (mateOf h) (x, c) (x, d) := by
    intro x c d
    by_cases hcd : c = d
    · subst hcd; exact Relation.EqvGen.refl _
    · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      cases c <;> cases d <;> simp_all [twin]
  have hst : ∀ x, SameCyc twin (mateOf h) (x, true) (h x, false) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
  have : ∀ i : ℕ, SameCyc twin (mateOf h) (x, c) ((h ^ i) x, c) := by
    intro i
    induction i with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans _ _ _ ((htw _ c true).trans _ _ _ ((hst _).trans _ _ _ (htw _ false c)))
  exact (this i).trans _ _ _ (htw _ c d)

/-- If every cycle of `h` meets a landmark and if the squares connect the landmarks, exchanges on the squares
give a single cycle of allowed links. The result is not oriented. -/
theorem single_cycle_of_skeleton {a B : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))}
    {o : Option (Fin n)} {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type}
    [Fintype ι] {inn out : ι → Place n} {lev : ι → ZMod k} {R : Finset (ι × ι)}
    {Ws : Sym2 (Place n) → ℝ} (hD : LandmarkData a B k M o P Lk inn out lev R Ws) {κ : Type}
    [Fintype κ] {Sq : κ → SkelSquare ι} (hS : SkeletonOK Lk inn out R Sq) {h : Equiv.Perm ι}
    (hR : ∀ x y, (x, y) ∈ R → h x = y) (hW : ∀ x, ¬ ExitSet R x → Ws s(out x, inn (h x)) ≠ 0)
    (hc : ∀ x, ∃ y, h.SameCycle x y ∧ ExitSet R y) :
    ∃ g : ι × Bool → ι × Bool, IsMate g ∧ OneCyc twin g ∧
      ∀ e, s(plc inn out e, plc inn out (g e)) ∈ Lk := by
  classical
  -- the links of `h` are allowed
  have hlk : ∀ x, s(out x, inn (h x)) ∈ Lk := by
    intro x
    by_cases he : ExitSet R x
    · obtain ⟨y, hy⟩ := he
      rw [hR x y hy]; exact (hD.R_link x y hy).1
    · exact (hD.supp _ _ (hW x he)).1
  have e1 : ∀ j, h (Sq j).s₁ = (Sq j).t₁ := fun j => hR _ _ (hS.side₁ j)
  have e2 : ∀ j, h (Sq j).s₂ = (Sq j).t₂ := fun j => hR _ _ (hS.side₂ j)
  let r : ι × Bool → ι × Bool → Prop := fun x y => CycStep twin (mateOf h) x y ∨
    ∃ j ∈ (univ : Finset κ), x = ((Sq j).s₁, true) ∧ y = ((Sq j).s₂, true)
  have hsub : ∀ u v, SameCyc twin (mateOf h) u v → Relation.EqvGen r u v := fun u v huv =>
    Relation.EqvGen.mono (fun _ _ h => Or.inl h) u v huv
  have hconn : ∀ x y, Relation.EqvGen r x y := by
    rintro ⟨x, c⟩ ⟨y, d⟩
    obtain ⟨x', hx, hx'⟩ := hc x
    obtain ⟨y', hy, hy'⟩ := hc y
    have h2 : ∀ u v, Relation.EqvGen (fun u v => (u, v) ∈ R ∨
        ∃ j, u = (Sq j).s₁ ∧ v = (Sq j).s₂) u v → Relation.EqvGen r (u, true) (v, true) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with huv | ⟨j, rfl, rfl⟩
        · refine hsub _ _ (sameCyc_of_sameCycle ?_ _ _)
          rw [← hR u v huv]
          exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl h u)
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨j, mem_univ j, rfl, rfl⟩)
      | refl u => exact Relation.EqvGen.refl _
      | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _
      (hsub _ _ (sameCyc_of_sameCycle hx c true)) (h2 _ _ (hS.connected x' y' hx' hy')))
      (Relation.EqvGen.symm _ _ (hsub _ _ (sameCyc_of_sameCycle hy d true)))
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_oneCyc twin_mate (fun j => ((Sq j).s₁, true))
    (fun j => ((Sq j).t₁, false)) (fun j => ((Sq j).s₂, true)) (fun j => ((Sq j).t₂, false))
    (univ : Finset κ) (fun j _ j' _ hne => by
      obtain ⟨d1, d2, d3, d4⟩ := hS.disjoint j j' hne
      have t1 : (Sq j).t₁ ≠ (Sq j').t₁ := fun h' => d1 (h.injective (by rw [e1, e1, h']))
      have t2 : (Sq j).t₁ ≠ (Sq j').t₂ := fun h' => d2 (h.injective (by rw [e1, e2, h']))
      have t3 : (Sq j).t₂ ≠ (Sq j').t₁ := fun h' => d3 (h.injective (by rw [e2, e1, h']))
      have t4 : (Sq j).t₂ ≠ (Sq j').t₂ := fun h' => d4 (h.injective (by rw [e2, e2, h']))
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [mem_insert, mem_singleton] at he he'
      rcases he with rfl | rfl | rfl | rfl <;> simp_all)
    (mateOf_mate h) (fun j _ => by simp [mateOf, e1]) (fun j _ => by simp [mateOf, e2]) hconn
  refine ⟨g, hg1, hg2, fun e => ?_⟩
  have hgen : ∀ e, s(plc inn out e, plc inn out (mateOf h e)) ∈ Lk := by
    rintro ⟨x, c⟩
    cases c with
    | true => simpa [plc, mateOf] using hlk x
    | false =>
      have := hlk (h.symm x)
      rw [Equiv.apply_symm_apply, Sym2.eq_swap] at this
      simpa [plc, mateOf] using this
  have hmap : ∀ a b c d : ι × Bool, s(a, b) = s(c, d) →
      s(plc inn out a, plc inn out b) = s(plc inn out c, plc inn out d) := fun a b c d hh => by
    have := congrArg (Sym2.map (plc inn out)) hh
    simpa using this
  rcases hg3 e with h' | ⟨j, -, h' | h'⟩
  · rw [h']; exact hgen e
  · rw [hmap _ _ _ _ h']; simpa [plc] using hS.outs j
  · rw [hmap _ _ _ _ h']; simpa [plc] using hS.inns j

/-- **The joining theorem**, from the skeleton and the landmark theorem. -/
theorem stepOneCycle_of (hS : StepSkeleton) (hL : StepLandmarks) : StepOneCycle := by
  intro a B C ha hB hC
  obtain ⟨d, t, hd, ht, hat, k₁, hS⟩ := hS a B C ha hB hC
  obtain ⟨k₀, hL⟩ := hL (a / 2) (B + 1) d t (by positivity) (by linarith) hd ht hat
  refine ⟨max 3 (max k₀ k₁), le_max_left _ _, ?_⟩
  obtain ⟨c, C', hc, hC', n₁, hS⟩ :=
    hS (max 3 (max k₀ k₁)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨n₂, hL⟩ :=
    hL (max 3 (max k₀ k₁)) ((le_max_left _ _).trans (le_max_right _ _)) c C' hc hC'
  refine ⟨max n₁ n₂, fun n hn M o P Lk ι hι inn out lev W l hD => ?_⟩
  obtain ⟨R, Ws, A, Z, κ, hκ, Sq, hLD, hAcc, hSk⟩ :=
    hS n ((le_max_left _ _).trans hn) M o P Lk ι hι inn out lev W l hD
  obtain ⟨h, h1, h2, h3⟩ :=
    hL n ((le_max_right _ _).trans hn) M o P Lk ι hι inn out lev R Ws A Z hLD hAcc
  exact single_cycle_of_skeleton hLD hSk h1 h2 h3

end Combined
