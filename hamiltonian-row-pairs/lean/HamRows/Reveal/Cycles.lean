module

public import HamRows.Reveal.Law

/-!
# The cycles of the pairs of rows while the new row is revealed

`Cyc A β σ`: `β` has the values of `σ` outside `A`, and all the columns of `A` are in the same cycle of `β⁻¹ σ`. This is preserved by a
step `(x, σ x)`, with the new permutation `rep β x (σ x)`; and a step closes no cycle as long as `A` has another column.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open scoped Classical

variable {n : ℕ}

/-- If a point `x` is removed, the other points of a cycle stay in the same cycle. -/
theorem sameCycle_remove {X : Type*} [DecidableEq X] [Finite X] (f : Perm X) {x : X} (hx : f x ≠ x) {u v : X} (hu : u ≠ x) (hv : v ≠ x)
    (h : f.SameCycle u v) : (swap x (f x) * f).SameCycle u v := by
  set τ := swap x (f x) * f with hτ
  let pr : X → X := fun z => if z = x then f x else z
  have step : ∀ z, τ.SameCycle (pr z) (pr (f z)) := by
    intro z
    by_cases hz : z = x
    · have e1 : pr z = f x := if_pos hz
      have e2 : pr (f z) = f x := by rw [hz]; exact if_neg hx
      rw [e1, e2]
    · have e1 : pr z = z := if_neg hz
      by_cases h' : f z = x
      · have e2 : pr (f z) = τ z := (if_pos h').trans (LongCycle.remove_of_eq f x h').symm
        rw [e1, e2]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      · have e2 : pr (f z) = τ z := (if_neg h').trans (LongCycle.remove_of_ne f x hz h').symm
        rw [e1, e2]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have all : ∀ (i : ℕ) z, τ.SameCycle (pr z) (pr ((f ^ i) z)) := by
    intro i
    induction i with
    | zero => intro z; exact Perm.SameCycle.refl _ _
    | succ i ih => intro z; rw [pow_succ', Perm.mul_apply]; exact (ih z).trans (step _)
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  have := all i u
  rwa [hi, show pr u = u from if_neg hu, show pr v = v from if_neg hv] at this

def Cyc (A : Finset (Fin n)) (β σ : Perm (Fin n)) : Prop :=
  (∀ c ∉ A, β c = σ c) ∧ ∀ u ∈ A, ∀ v ∈ A, (β⁻¹ * σ).SameCycle u v

theorem cyc_univ {β σ : Perm (Fin n)} : Cyc univ β σ ↔ IsHam β σ :=
  ⟨fun h c d => h.2 c (mem_univ _) d (mem_univ _), fun h => ⟨fun c hc => absurd (mem_univ c) hc, fun u _ v _ => h u v⟩⟩

/-- No cycle is closed as long as there is another column. -/
theorem Cyc.ne {A : Finset (Fin n)} {β σ : Perm (Fin n)} (h : Cyc A β σ) {x : Fin n} (hx : x ∈ A) (hA : 2 ≤ A.card) : β x ≠ σ x := by
  intro e
  obtain ⟨z, hz, hne⟩ := exists_mem_ne (by omega : 1 < A.card) x
  have fix : (β⁻¹ * σ) x = x := by rw [Perm.mul_apply, ← e]; exact β.symm_apply_apply x
  exact hne ((h.2 x hx z hz).eq_of_left fix).symm

theorem rep_eq (β σ : Perm (Fin n)) (x : Fin n) :
    (rep β x (σ x))⁻¹ * σ = swap x ((β⁻¹ * σ) x) * (β⁻¹ * σ) := by
  unfold rep
  rw [mul_inv_rev, swap_inv, mul_assoc, ← mul_assoc β⁻¹, mul_swap_eq_swap_mul, mul_assoc]
  congr 2
  exact β.symm_apply_apply x

theorem Cyc.step {A : Finset (Fin n)} {β σ : Perm (Fin n)} (h : Cyc A β σ) {x : Fin n} (hx : x ∈ A) (ne : β x ≠ σ x) :
    Cyc (A.erase x) (rep β x (σ x)) σ := by
  refine ⟨fun c hc => ?_, fun u hu v hv => ?_⟩
  · by_cases cx : c = x
    · rw [cx, rep_self]
    · have cA : c ∉ A := fun q => hc (mem_erase.2 ⟨cx, q⟩)
      rw [rep, Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => cx (β.injective e)) fun e => cx (σ.injective ((h.1 c cA).symm.trans e))]
      exact h.1 c cA
  · rw [rep_eq]
    refine sameCycle_remove _ (fun e => ne ?_) (mem_erase.1 hu).1 (mem_erase.1 hv).1 (h.2 u (mem_erase.1 hu).2 v (mem_erase.1 hv).2)
    rw [Perm.mul_apply] at e
    exact ((Perm.inv_eq_iff_eq).1 e).symm

/-! ## Along the process -/

/-- The invariant: for the matchings which agree with the steps and form Hamiltonian pairs with all the rows of `R`. -/
def Inv (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : Prop :=
  Ok (hostG h) l ∧ ∀ σ ∈ pms (hostG h) l, (∀ r ∈ R, IsHam (row h r) σ) → (∀ r ∈ R, Cyc (st l).1 (bet (row h r) l) σ) ∧ Open_ h R l

theorem open_nil (h : List (Perm (Fin n))) (R : Finset ℕ) : Open_ h R [] := by
  intro s a e; simp at e

theorem open_append {h : List (Perm (Fin n))} {R : Finset ℕ} {l : List (Stp n)} {a : Stp n} (o : Open_ h R l) (na : ¬Closes h R l a) :
    Open_ h R (l ++ [a]) := by
  intro s b hb
  rcases Nat.lt_or_ge s l.length with hs | hs
  · rw [List.getElem?_append_left hs] at hb
    rw [List.take_append_of_le_length hs.le]
    exact o s b hb
  · have hs' : s = l.length := by
      by_contra q
      have : (l ++ [a]).length ≤ s := by rw [List.length_append, List.length_singleton]; omega
      rw [List.getElem?_eq_none this] at hb
      exact absurd hb (by simp)
    subst hs'
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hb
    have : a = b := by simpa using hb
    subst this
    rw [List.take_left]; exact na

theorem inv_step {h : List (Perm (Fin n))} {R : Finset ℕ} {l : List (Stp n)} (hl : l.length + 1 < n) (i : Inv h R l) {a : Stp n}
    (ha : (rKern (hostG h)).p l a ≠ 0) : Inv h R (l ++ [a]) := by
  refine ⟨ok_step i.1 (by omega) ha, fun σ hσ ham => ?_⟩
  obtain ⟨x, y, rfl, hx, hy⟩ := step_of_ne i.1 (by omega) ha
  rw [pms_some hx hy] at hσ
  obtain ⟨h1, h2⟩ := mem_filter.1 hσ
  obtain ⟨c, o⟩ := i.2 σ h1 ham
  have two : 2 ≤ (st l).1.card := by have := i.1.1; omega
  subst h2
  refine ⟨fun r hr => ?_, open_append o ?_⟩
  · rw [st_append, bet_append]
    exact (c r hr).step hx ((c r hr).ne hx two)
  · rintro ⟨r, hr, x', y', e, q⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact (c r hr).ne hx two q

theorem revealHam : RevealHam := by
  intro n h _ R _ T hT
  by_cases ne : ∃ σ : Perm (Fin n), ∀ c, hostG h c (σ c)
  · rw [ex_inst _ (fun a b => Classical.propDecidable _), ← E_av T]
    unfold Schedules.Kern.pr
    refine E_mono_inv _ (I := Inv h R) T [] ⟨ok_nil ne, fun σ _ ham => ⟨fun r hr => ?_, open_nil h R⟩⟩
      (fun l a hl i ha => inv_step (by simp at hl; omega) i ha) fun l _ i => ?_
    · exact cyc_univ.2 (ham r hr)
    · by_cases o : Open_ h R l
      · rw [if_pos o]
        unfold av
        refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
        rw [sum_boole]
        exact Nat.cast_le.2 (card_filter_le _ _)
      · rw [if_neg o]
        unfold av
        rw [sum_eq_zero fun σ hσ => if_neg fun ham => o (i.2 σ hσ ham).2, zero_div]
  · have e : matchings (hostG h) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun σ hσ => ne ⟨σ, mem_matchings'.1 hσ⟩
    unfold ex
    rw [e, sum_empty, zero_div]
    exact Schedules.Kern.E_nonneg _ fun _ => by split_ifs <;> norm_num

end HamRows.Reveal
