module

public import ArcMarginals.Realization.Steps

@[expose] public section

/-!
# Cyclic classes: composition of the matchings and expansion of a circuit
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Reduction

open Finset Function

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r] (cls : V → ZMod r)

/-- The class `V_i`, as a type. -/
abbrev Cl (i : ZMod r) : Type := {x : V // cls x = i}

/-- The indices of the matched blocks. -/
abbrev Idx (r : ℕ) : Type := {i : ZMod r // i ≠ 0}

/-- One matching per block `i ≠ 0`. -/
abbrev Matchings : Type := (i : Idx r) → (Cl cls i.1 ≃ Cl cls (i.1 + 1))

variable {cls}

/-- Follow the matching of the class of `x` (nothing on class `0`). -/
def step (h : Matchings cls) (x : V) : V :=
  if hx : cls x ≠ 0 then (h ⟨cls x, hx⟩ ⟨x, rfl⟩ : V) else x

lemma step_eq (h : Matchings cls) (i : Idx r) (u : Cl cls i.1) : step h u.1 = (h i u : V) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨x, hx⟩ := u
  change cls x = i at hx
  subst hx
  rw [step, dif_pos hi]

lemma cls_step (h : Matchings cls) (x : V) (hx : cls x ≠ 0) : cls (step h x) = cls x + 1 := by
  rw [step, dif_pos hx]
  exact (h ⟨cls x, hx⟩ ⟨x, rfl⟩).2

lemma natCast_succ_ne (k : ℕ) (hk : k + 1 < r) : (k : ZMod r) + 1 ≠ 0 := by
  intro h
  have h' : ((k + 1 : ℕ) : ZMod r) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h') (by omega)

lemma cls_iter (h : Matchings cls) (y : Cl cls (1 : ZMod r)) :
    ∀ k, k < r → cls ((step h)^[k] y.1) = (k : ZMod r) + 1 := by
  intro k
  induction k with
  | zero => intro _; simpa using y.2
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    rw [iterate_succ_apply', cls_step h _ (by rw [h1]; exact natCast_succ_ne k hk), h1]
    push_cast; ring

lemma step_inj (h : Matchings cls) (x x' : V) (hx : cls x ≠ 0) (hc : cls x = cls x')
    (he : step h x = step h x') : x = x' := by
  have e1 := step_eq h ⟨cls x, hx⟩ ⟨x, rfl⟩
  have e2 := step_eq h ⟨cls x, hx⟩ ⟨x', hc.symm⟩
  have : h ⟨cls x, hx⟩ ⟨x, rfl⟩ = h ⟨cls x, hx⟩ ⟨x', hc.symm⟩ := Subtype.ext (by rw [← e1, ← e2]; exact he)
  exact congrArg Subtype.val ((h ⟨cls x, hx⟩).injective this)

lemma iter_inj (h : Matchings cls) (k : ℕ) (hk : k < r) :
    Injective fun y : Cl cls (1 : ZMod r) => (step h)^[k] y.1 := by
  induction k with
  | zero => exact fun y y' e => Subtype.ext e
  | succ k ih =>
    intro y y' e
    simp only [iterate_succ_apply'] at e
    have h1 := cls_iter h y k (by omega)
    have h2 := cls_iter h y' k (by omega)
    exact ih (by omega) (step_inj h _ _ (by rw [h1]; exact natCast_succ_ne k hk) (h1.trans h2.symm) e)

/-- `h_k ∘ ⋯ ∘ h_1`. -/
noncomputable def comp (hcard : ∀ i j : ZMod r, Fintype.card (Cl cls i) = Fintype.card (Cl cls j))
    (h : Matchings cls) (k : ℕ) (hk : k < r) (j : ZMod r) (hj : (k : ZMod r) + 1 = j) :
    Cl cls (1 : ZMod r) ≃ Cl cls j :=
  Equiv.ofBijective (fun y => ⟨(step h)^[k] y.1, (cls_iter h y k hk).trans hj⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ e => iter_inj h k hk (congrArg Subtype.val e), hcard _ _⟩)

lemma comp_val (hcard : ∀ i j : ZMod r, Fintype.card (Cl cls i) = Fintype.card (Cl cls j))
    (h : Matchings cls) (k : ℕ) (hk : k < r) (j : ZMod r) (hj : (k : ZMod r) + 1 = j)
    (y : Cl cls (1 : ZMod r)) : (comp hcard h k hk j hj y : V) = (step h)^[k] y.1 := rfl

lemma last_cast : ((r - 1 : ℕ) : ZMod r) + 1 = 0 := by
  have h : r - 1 + 1 = r := Nat.sub_add_cancel (NeZero.one_le)
  have : ((r - 1 + 1 : ℕ) : ZMod r) = 0 := by rw [h]; exact ZMod.natCast_self r
  simpa using this

/-- `τ = h_{r-1} ∘ ⋯ ∘ h_1`. -/
noncomputable def tau (hcard : ∀ i j : ZMod r, Fintype.card (Cl cls i) = Fintype.card (Cl cls j))
    (h : Matchings cls) : Cl cls (1 : ZMod r) ≃ Cl cls (0 : ZMod r) :=
  comp hcard h (r - 1) (Nat.sub_lt NeZero.one_le one_pos) 0 last_cast

/-- The expanded map. -/
def glueFun (e : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h : Matchings cls)
    (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) (x : V) : V :=
  if hx : cls x = 0 then (e (Ht ⟨x, hx⟩) : V) else step h x

lemma cls_glue (e : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h : Matchings cls)
    (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) (x : V) : cls (glueFun e h Ht x) = cls x + 1 := by
  unfold glueFun
  split_ifs with hx
  · rw [(e _).2, hx, zero_add]
  · exact cls_step h x hx

lemma glue_inj (e : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h : Matchings cls)
    (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) : Injective (glueFun e h Ht) := by
  intro x x' he
  have hc : cls x = cls x' := by
    have := congrArg cls he
    rw [cls_glue e h Ht x, cls_glue e h Ht x'] at this
    exact add_right_cancel this
  by_cases hx : cls x = 0
  · have hx' : cls x' = 0 := hc ▸ hx
    unfold glueFun at he
    rw [dif_pos hx, dif_pos hx'] at he
    exact congrArg Subtype.val (Ht.injective (e.injective (Subtype.ext he)))
  · have hx' : cls x' ≠ 0 := hc ▸ hx
    unfold glueFun at he
    rw [dif_neg hx, dif_neg hx'] at he
    exact step_inj h x x' hx hc he

/-- The expanded permutation. -/
noncomputable def glue (e : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h : Matchings cls)
    (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) : Equiv.Perm V :=
  Equiv.ofBijective (glueFun e h Ht) (Finite.injective_iff_bijective.1 (glue_inj e h Ht))

lemma glue_zero (e : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h : Matchings cls)
    (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) (x : Cl cls (0 : ZMod r)) :
    glue e h Ht x.1 = (e (Ht x) : V) := by
  change glueFun e h Ht x.1 = _
  unfold glueFun
  rw [dif_pos x.2]

lemma glue_other (e : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h : Matchings cls)
    (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) (i : Idx r) (u : Cl cls i.1) :
    glue e h Ht u.1 = (h i u : V) := by
  change glueFun e h Ht u.1 = _
  unfold glueFun
  rw [dif_neg (by rw [u.2]; exact i.2), step_eq]

lemma glue_injective2 (e e' : Cl cls (0 : ZMod r) ≃ Cl cls (1 : ZMod r)) (h h' : Matchings cls)
    (Ht Ht' : Equiv.Perm (Cl cls (0 : ZMod r))) (he : h = h' → e = e')
    (hg : glue e h Ht = glue e' h' Ht') : h = h' ∧ Ht = Ht' := by
  have hh : h = h' := by
    funext i
    refine Equiv.ext fun u => Subtype.ext ?_
    rw [← glue_other e h Ht i u, ← glue_other e' h' Ht' i u, hg]
  refine ⟨hh, Equiv.ext fun x => e.injective (Subtype.ext ?_)⟩
  have h1 := glue_zero e h Ht x
  have h2 := glue_zero e' h' Ht' x
  rw [hg, h2, ← he hh] at h1
  exact h1.symm

/-- **Expansion.** A circuit of class `0` gives a circuit of `V`. -/
lemma glue_circuit (hcard : ∀ i j : ZMod r, Fintype.card (Cl cls i) = Fintype.card (Cl cls j))
    (h : Matchings cls) (Ht : Equiv.Perm (Cl cls (0 : ZMod r))) (hHt : IsCircuit Ht) :
    IsCircuit (glue (tau hcard h).symm h Ht) := by
  set τ := tau hcard h with hτ
  set H := glue τ.symm h Ht with hH
  have hr : r - 1 < r := Nat.sub_lt NeZero.one_le one_pos
  have walk : ∀ (y : Cl cls (1 : ZMod r)) k, k < r → (H ^ k) y.1 = (step h)^[k] y.1 := by
    intro y k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), iterate_succ_apply']
      have h1 := cls_iter h y k (by omega)
      have h2 : cls ((step h)^[k] y.1) ≠ 0 := by rw [h1]; exact natCast_succ_ne k hk
      change glueFun τ.symm h Ht _ = _
      unfold glueFun
      rw [dif_neg h2]
  have turn : ∀ y : Cl cls (1 : ZMod r), (H ^ r) y.1 = (τ.symm (Ht (τ y))).1 := by
    intro y
    have e : H ^ r = H ^ (r - 1 + 1) := congrArg (H ^ ·) (Nat.sub_add_cancel NeZero.one_le).symm
    rw [e, pow_succ', Equiv.Perm.mul_apply, walk y _ hr]
    exact glue_zero τ.symm h Ht (τ y)
  have turns : ∀ (j : ℕ) (y : Cl cls (1 : ZMod r)), (H ^ (r * j)) y.1 = (τ.symm ((Ht ^ j) (τ y))).1 := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, turn, ih, τ.apply_symm_apply, pow_succ,
        Equiv.Perm.mul_apply]
  have base : ∀ y y' : Cl cls (1 : ZMod r), H.SameCycle y.1 y'.1 := by
    intro y y'
    obtain ⟨j, -, -, hj⟩ := (hHt (τ y) (τ y')).exists_pow_eq Ht
    have : (H ^ (r * j)) y.1 = y'.1 := by rw [turns, hj, τ.symm_apply_apply]
    rw [← this]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have reach : ∀ x : V, ∃ y : Cl cls (1 : ZMod r), H.SameCycle y.1 x := by
    intro x
    set k := (cls x - 1).val with hk
    have hk' : k < r := ZMod.val_lt _
    have hkc : (k : ZMod r) + 1 = cls x := by rw [hk, ZMod.natCast_zmod_val]; ring
    set y := (comp hcard h k hk' (cls x) hkc).symm ⟨x, rfl⟩ with hy
    have h1 : (step h)^[k] y.1 = x := by
      rw [← comp_val hcard h k hk' (cls x) hkc, hy, Equiv.apply_symm_apply]
    refine ⟨y, ?_⟩
    have h2 : (H ^ k) y.1 = x := by rw [walk y k hk', h1]
    rw [← h2]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  intro x x'
  obtain ⟨y, hy⟩ := reach x
  obtain ⟨y', hy'⟩ := reach x'
  exact hy.symm.trans ((base y y').trans hy')

/-! ## Product laws -/

section Product

variable {I : Type} [Fintype I] [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- Conditioning a product law on all coordinates but one. -/
lemma prob_prod_split (ν : (i : I) → K i → ℝ) (h1 : ∀ i, ∑ a, ν i a = 1) (i0 : I)
    (E : ((i : I) → K i) → Prop) :
    prob (fun h => ∏ i, ν i (h i)) E =
      ∑ h : (i : I) → K i, (∏ i, ν i (h i)) * prob (ν i0) (fun a => E (update h i0 a)) := by
  classical
  set ρ : ((i : I) → K i) → ℝ := fun h => ∏ i, ν i (h i) with hρ
  have swap : ∀ (h : (i : I) → K i) (a : K i0), ρ (update h i0 a) * ν i0 (h i0) = ρ h * ν i0 a := by
    intro h a
    simp only [hρ]
    rw [← mul_prod_erase univ (fun i => ν i (update h i0 a i)) (mem_univ i0),
      ← mul_prod_erase univ (fun i => ν i (h i)) (mem_univ i0), update_self]
    rw [prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    ring
  let φ : ((i : I) → K i) × K i0 → ((i : I) → K i) × K i0 := fun p => (update p.1 i0 p.2, p.1 i0)
  have inv : Involutive φ := by
    intro p
    simp only [φ, update_self, update_idem, update_eq_self]
  have key : ∑ p : ((i : I) → K i) × K i0, ρ p.1 * ν i0 p.2 * (if E p.1 then 1 else 0)
      = ∑ p : ((i : I) → K i) × K i0, ρ p.1 * ν i0 p.2 * (if E (update p.1 i0 p.2) then 1 else 0) := by
    rw [← Equiv.sum_comp (inv.toPerm φ) (fun p => ρ p.1 * ν i0 p.2 * (if E p.1 then 1 else 0))]
    refine sum_congr rfl fun p _ => ?_
    have e : inv.toPerm φ p = (update p.1 i0 p.2, p.1 i0) := rfl
    rw [e]
    dsimp only
    rw [swap]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  have l : prob ρ E = ∑ h, ∑ a, ρ h * ν i0 a * (if E h then 1 else 0) := by
    unfold prob
    refine sum_congr rfl fun h _ => ?_
    rw [← sum_mul, ← mul_sum, h1, mul_one]
    split_ifs <;> simp
  rw [l, key]
  refine sum_congr rfl fun h _ => ?_
  have e : prob (ν i0) (fun a => E (update h i0 a)) = ∑ a, ν i0 a * (if E (update h i0 a) then 1 else 0) := by
    unfold prob
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [e, mul_sum]
  exact sum_congr rfl fun a _ => by simp only [hρ, mul_assoc]

lemma sum_prod_law (ν : (i : I) → K i → ℝ) (h1 : ∀ i, ∑ a, ν i a = 1) :
    ∑ h : (i : I) → K i, ∏ i, ν i (h i) = 1 := by
  rw [← Fintype.prod_sum (fun i a => ν i a)]
  simp [h1]

end Product

end Realization.Reduction
