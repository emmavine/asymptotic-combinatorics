module

public import HamBip.Long.Rec
public import HamBip.LongCycle
public import HamBip.Steps

/-!
# `IntegralFormula`

The number of `σ` such that `σ` and `π σ` are long cycles satisfies the recursion of `Rec.lean`: remove a point `p` from `σ` and from
`π σ`.
-/

@[expose] public section

namespace HamBip.LongC

open Finset Equiv
open LongCycle (long_contract)
open scoped Classical

noncomputable section

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The number of `σ` such that `σ` and `π σ` are long cycles. -/
def Nn (π : Perm X) : ℕ := (univ.filter fun σ : Perm X => Long σ ∧ Long (π * σ)).card

theorem long_iff (σ : Perm X) : Long σ ↔ LongCycle.Long σ := Iff.rfl

theorem fix_iff {ρ : Perm X} {p : X} (h : ρ p = p) (z : X) : ρ z ≠ p ↔ z ≠ p := by
  refine not_congr ⟨fun e => ρ.injective (e.trans h.symm), fun e => by rw [e]; exact h⟩

/-- The restriction to the points other than `p`. -/
def sub (ρ : Perm X) (p : X) (h : ρ p = p) : Perm {z // z ≠ p} := ρ.subtypePerm (p := fun z => z ≠ p) (fix_iff h)

theorem ofSubtype_sub (ρ : Perm X) (p : X) (h : ρ p = p) : Perm.ofSubtype (sub ρ p h) = ρ :=
  Perm.ofSubtype_subtypePerm _ fun x hx e => hx (by rw [e]; exact h)

theorem F_sub (ρ : Perm X) (p : X) (h : ρ p = p) (x : ℝ) : F (sub ρ p h) x = F ρ x := by
  rw [F_eq, F_eq]
  conv_rhs => rw [← ofSubtype_sub ρ p h, Perm.cycleType_ofSubtype]

/-- Removal of `p` from a long cycle. -/
theorem long_sub {σ : Perm X} {p : X} (hp : σ p ≠ p) :
    Long σ ↔ Long (sub (swap p (σ p) * σ) p (LongCycle.remove_self σ p)) := long_contract σ p hp (LongCycle.remove_ne_iff σ p)

/-- The `σ` with `σ p = z`. -/
theorem fiber_card (π : Perm X) {p z : X} (hz1 : z ≠ p) (hz2 : π z ≠ p) :
    ((univ.filter fun σ : Perm X => Long σ ∧ Long (π * σ)).filter fun σ => σ p = z).card = Nn (sub (ch π p z) p ch_p) := by
  unfold Nn
  -- the permutation `σ` with `σ p = z` and its restriction
  have back : ∀ ρ : Perm {u // u ≠ p}, (Perm.ofSubtype ρ) p = p := fun ρ => Perm.ofSubtype_apply_of_not_mem ρ (fun h => h rfl)
  have rem : ∀ σ : Perm X, σ p = z → swap p (π z) * π * σ = ch π p z * (swap p z * σ) := by
    intro σ _
    unfold ch
    rw [mul_assoc (swap p (π z) * π), ← mul_assoc (swap p z), swap_mul_self, one_mul]
  have sub_mul : ∀ (a b : Perm X) (ha : a p = p) (hb : b p = p) (hab : (a * b) p = p), sub (a * b) p hab = sub a p ha * sub b p hb :=
    fun a b ha hb hab => Equiv.ext fun u => rfl
  have key : ∀ σ : Perm X, (e : σ p = z) → (h : (swap p z * σ) p = p) →
      ((Long σ ∧ Long (π * σ)) ↔ Long (sub (swap p z * σ) p h) ∧ Long (sub (ch π p z) p ch_p * sub (swap p z * σ) p h)) := by
    intro σ e h
    have a1 : σ p ≠ p := by rw [e]; exact hz1
    have a2 : (π * σ) p ≠ p := by rw [Perm.mul_apply, e]; exact hz2
    refine and_congr ?_ ?_
    · rw [long_sub a1]
      have : swap p (σ p) * σ = swap p z * σ := by rw [e]
      simp only [this]
    · rw [long_sub a2]
      have e2 : swap p ((π * σ) p) * (π * σ) = ch π p z * (swap p z * σ) := by
        rw [Perm.mul_apply, e, ← mul_assoc]; exact rem σ e
      have h3 : (ch π p z * (swap p z * σ)) p = p := by rw [Perm.mul_apply, h, ch_p]
      rw [← sub_mul _ _ ch_p h h3]
      simp only [e2]
  have hs : ∀ σ : Perm X, σ p = z → (swap p z * σ) p = p := fun σ e => by rw [Perm.mul_apply, e, swap_apply_right]
  refine card_bij' (fun σ _ => if e : σ p = z then sub (swap p z * σ) p (hs σ e) else 1)
    (fun ρ _ => swap p z * Perm.ofSubtype ρ) (fun σ hσ => ?_) (fun ρ hρ => ?_) (fun σ hσ => ?_) (fun ρ hρ => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    rw [dif_pos h2]
    exact mem_filter.2 ⟨mem_univ _, (key σ h2 (hs σ h2)).1 (mem_filter.1 h1).2⟩
  · have e : (swap p z * Perm.ofSubtype ρ) p = z := by rw [Perm.mul_apply, back, swap_apply_left]
    have r : swap p z * (swap p z * Perm.ofSubtype ρ) = Perm.ofSubtype ρ := by rw [← mul_assoc, swap_mul_self, one_mul]
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (key _ e (hs _ e)).2 ?_⟩, e⟩
    have : sub (swap p z * (swap p z * Perm.ofSubtype ρ)) p (hs _ e) = ρ := by
      simp only [r]
      exact Perm.ofSubtype_injective (ofSubtype_sub _ p (back ρ))
    rw [this]; exact (mem_filter.1 hρ).2
  · have h2 := (mem_filter.1 hσ).2
    rw [dif_pos h2, ofSubtype_sub, ← mul_assoc, swap_mul_self, one_mul]
  · have e : (swap p z * Perm.ofSubtype ρ) p = z := by rw [Perm.mul_apply, back, swap_apply_left]
    have r : swap p z * (swap p z * Perm.ofSubtype ρ) = Perm.ofSubtype ρ := by rw [← mul_assoc, swap_mul_self, one_mul]
    rw [dif_pos e]
    simp only [r]
    exact Perm.ofSubtype_injective (ofSubtype_sub _ p (back ρ))

theorem Nn_rec (π : Perm X) (p : X) (hX : 2 ≤ Fintype.card X) :
    Nn π = ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), Nn (sub (ch π p z) p ch_p) := by
  have maps : ∀ σ ∈ univ.filter (fun σ : Perm X => Long σ ∧ Long (π * σ)), σ p ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p) := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := (mem_filter.1 hσ).2
    exact mem_filter.2 ⟨mem_univ _, LongCycle.Long.apply_ne hX h1 p, LongCycle.Long.apply_ne hX h2 p⟩
  have := card_eq_sum_card_fiberwise maps
  refine this.trans (sum_congr rfl fun z hz => ?_)
  obtain ⟨hz1, hz2⟩ := (mem_filter.1 hz).2
  exact fiber_card π hz1 hz2

end

/-- The formula, for every finite set. -/
theorem Nn_eq : ∀ (m : ℕ) (X : Type) [Fintype X] [DecidableEq X], Fintype.card X = m + 1 → ∀ π : Perm X,
    (Nn π : ℝ) = m.factorial * ∫ x in (0 : ℝ)..1, F π x := by
  intro m
  induction m with
  | zero =>
    intro X _ _ hX π
    have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.1 hX.le
    have e : π = 1 := Subsingleton.elim _ _
    have h1 : Nn π = 1 := by
      have : (univ.filter fun σ : Perm X => Long σ ∧ Long (π * σ)) = {1} := by
        ext σ
        rw [mem_filter, mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨mem_univ _, fun x y => by rw [Subsingleton.elim x y], fun x y => by rw [Subsingleton.elim x y]⟩⟩
      unfold Nn; rw [this, card_singleton]
    rw [h1, e]
    simp [F_one]
  | succ m ih =>
    intro X _ _ hX π
    have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨p⟩ := this
    have cs : Fintype.card {z // z ≠ p} = m + 1 := by
      rw [Fintype.card_subtype_compl, hX, Fintype.card_subtype_eq]; rfl
    have hr := integral_rec π p (by omega)
    rw [Nn_rec π p (by omega)]
    push_cast
    rw [sum_congr rfl fun z _ => ih {z // z ≠ p} cs (sub (ch π p z) p ch_p), ← mul_sum]
    simp only [F_sub]
    rw [← hr, hX, Nat.factorial_succ]
    push_cast; ring

/-- **Lemma 4.1.** -/
theorem integralFormula : IntegralFormula := by
  intro κ hκ π
  have h := Nn_eq (κ - 1) (Fin κ) (by rw [Fintype.card_fin]; omega) π
  unfold Nn at h
  simp only [F_eq] at h
  exact h

end

end HamBip.LongC
