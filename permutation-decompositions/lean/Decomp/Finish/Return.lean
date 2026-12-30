module

public import Mathlib
public import Decomp.Circuit

@[expose] public section

/-!
# First return maps

`Walk S σ x y`: one goes from `x` to `y` by steps `a → σ a` made at points `a ∈ S`. The first return map `ret σ E` of a
permutation to a set `E` is a permutation of `E`; when every cycle of `σ` meets `E`, `σ` is a circuit if and only if its
return map is. Finally, `ret_eq_of_crossing` compares the return maps of two permutations which only differ inside a window.
-/

namespace Decomp

open Equiv Equiv.Perm Relation

variable {V : Type*}

/-- Steps of `σ` made at points of `S`. -/
def Walk (S : Set V) (σ : Perm V) : V → V → Prop := ReflTransGen fun a b => a ∈ S ∧ σ a = b

namespace Walk

variable {S S' : Set V} {σ τ : Perm V} {x y z : V}

lemma refl (x : V) : Walk S σ x x := ReflTransGen.refl

lemma trans (h : Walk S σ x y) (h' : Walk S σ y z) : Walk S σ x z := ReflTransGen.trans h h'

lemma step (hx : x ∈ S) : Walk S σ x (σ x) := ReflTransGen.single ⟨hx, rfl⟩

lemma mono (hS : S ⊆ S') (h : Walk S σ x y) : Walk S' σ x y := ReflTransGen.mono (fun _ _ h => ⟨hS h.1, h.2⟩) _ _ h

lemma congr (h : ∀ a ∈ S, σ a = τ a) (hw : Walk S σ x y) : Walk S τ x y :=
  ReflTransGen.mono (fun a _ hab => ⟨hab.1, (h a hab.1).symm.trans hab.2⟩) _ _ hw

lemma sameCycle (h : Walk S σ x y) : σ.SameCycle x y := by
  induction h with
  | refl => exact SameCycle.refl _ _
  | tail _ h ih => exact ih.trans (h.2 ▸ sameCycle_apply_self σ _)

/-- Two walks from the same point: one continues the other. -/
lemma total (h : Walk S σ x y) (h' : Walk S σ x z) : Walk S σ y z ∨ Walk S σ z y :=
  ReflTransGen.total_of_right_unique (fun _ _ _ h1 h2 => h1.2.symm.trans h2.2) h h'

/-- A walk starting outside `S` does not move. -/
lemma eq_of_notMem (h : Walk S σ x y) (hx : x ∉ S) : y = x := by
  rcases ReflTransGen.cases_head h with h | ⟨_, h, _⟩
  · exact h.symm
  · exact absurd h.1 hx

lemma unique (h : Walk S σ x y) (hy : y ∉ S) (h' : Walk S σ x z) (hz : z ∉ S) : y = z := by
  rcases h.total h' with h | h
  · exact (h.eq_of_notMem hy).symm
  · exact h.eq_of_notMem hz

/-- Backwards, two walks to the same point: one continues the other. -/
lemma total_left (h : Walk S σ x z) (h' : Walk S σ y z) : Walk S σ x y ∨ Walk S σ y x := by
  induction h with
  | refl => exact .inr h'
  | @tail b c hb hbc ih =>
    rcases ReflTransGen.cases_tail h' with h | ⟨b', hb', hbc'⟩
    · subst h
      exact .inl (ReflTransGen.tail hb hbc)
    · obtain rfl : b' = b := σ.injective (hbc'.2.trans hbc.2.symm)
      exact ih hb'

/-- The first visit to `E` among the first `n` iterates. -/
lemma exists_first {E : Set V} (n : ℕ) (x : V) (h : (σ ^ n) x ∈ E) :
    ∃ m ≤ n, (σ ^ m) x ∈ E ∧ Walk Eᶜ σ x ((σ ^ m) x) := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, h, refl _⟩
  | succ n ih =>
    by_cases hx : x ∈ E
    · exact ⟨0, Nat.zero_le _, hx, refl _⟩
    · rw [pow_succ, Perm.mul_apply] at h
      obtain ⟨m, hm, h1, h2⟩ := ih (σ x) h
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · rwa [pow_succ, Perm.mul_apply]
      · rw [pow_succ, Perm.mul_apply]
        exact (step hx).trans h2

end Walk

section Ret

variable [Finite V] (σ : Perm V) (E : Set V)

lemma exists_ret (x : E) : ∃ y : E, Walk Eᶜ σ (σ x) y := by
  obtain ⟨n, hn⟩ := (sameCycle_apply_self σ (x : V)).symm.exists_nat_pow_eq
  obtain ⟨m, -, h1, h2⟩ := Walk.exists_first (σ := σ) (E := E) n (σ x) (by rw [hn]; exact x.2)
  exact ⟨⟨_, h1⟩, h2⟩

/-- The first point of `E` met after `x`. -/
noncomputable def retFun (x : E) : E := (exists_ret σ E x).choose

lemma retFun_walk (x : E) : Walk Eᶜ σ (σ x) (retFun σ E x) := (exists_ret σ E x).choose_spec

lemma retFun_injective : Function.Injective (retFun σ E) := by
  intro x y h
  have h1 := retFun_walk σ E x
  have h2 := retFun_walk σ E y
  rw [h] at h1
  have key : ∀ x y : E, Walk Eᶜ σ (σ x) (σ y) → x = y := by
    intro x y h
    rcases ReflTransGen.cases_tail h with h | ⟨b, _, hb⟩
    · exact Subtype.ext (σ.injective h.symm)
    · exact absurd y.2 (σ.injective hb.2 ▸ hb.1)
  rcases h1.total_left h2 with h | h
  · exact key x y h
  · exact (key y x h).symm

/-- **The first return map** to `E`, a permutation of `E`. -/
noncomputable def ret : Perm E := Equiv.ofBijective (retFun σ E) (Finite.injective_iff_bijective.1 (retFun_injective σ E))

variable {σ E}

lemma ret_walk (x : E) : Walk Eᶜ σ (σ x) (ret σ E x) := retFun_walk σ E x

lemma ret_eq {x y : E} (h : Walk Eᶜ σ (σ x) y) : ret σ E x = y :=
  Subtype.ext ((ret_walk x).unique (fun h => h (ret σ E x).2) h fun h => h y.2)

lemma sameCycle_ret (x : E) : σ.SameCycle (x : V) (ret σ E x) :=
  (sameCycle_apply_self σ (x : V)).trans (ret_walk x).sameCycle

/-- If the return map is a circuit and every cycle meets `E`, the permutation is a circuit. -/
theorem isCircuit_of_ret (h : IsCircuit (ret σ E)) (hE : ∀ v, ∃ e ∈ E, σ.SameCycle v e) : IsCircuit σ :=
  h.of_project (fun e : E => (e : V)) sameCycle_ret fun v => by
    obtain ⟨e, he, h⟩ := hE v
    exact ⟨⟨e, he⟩, h⟩

/-- The return map of a circuit is a circuit. -/
theorem IsCircuit.ret (h : IsCircuit σ) (E : Set V) : IsCircuit (ret σ E) := by
  have key : ∀ (n : ℕ) (x y : E), (σ ^ n) (x : V) = y → (Decomp.ret σ E).SameCycle x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hxy
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : x = y := Subtype.ext hxy
        exact SameCycle.refl _ _
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [Nat.succ_eq_add_one, pow_succ, Perm.mul_apply] at hxy
        obtain ⟨m, hm, h1, h2⟩ := Walk.exists_first (σ := σ) (E := E) n (σ x) (by rw [hxy]; exact y.2)
        have h3 : Decomp.ret σ E x = ⟨_, h1⟩ := ret_eq h2
        refine (sameCycle_apply_self _ x).trans ?_
        rw [h3]
        refine ih (n - m) (by omega) _ _ ?_
        rw [← hxy, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hm]
  intro x y
  obtain ⟨n, hn⟩ := (h (x : V) y).exists_nat_pow_eq
  exact key n x y hn

/-- **Comparison of return maps.** `σ` and `σ'` coincide outside the window `R`; one enters `R` only through `E ⊆ R`, and
only from outside. If `e` crosses `R` under `σ'` to the point `y` where `e'` leaves under `σ`, the returns are the same. -/
theorem ret_eq_of_crossing {σ σ' : Perm V} {R : Set V} (hER : E ⊆ R) (hoff : ∀ x ∉ R, σ' x = σ x)
    (hin : ∀ x ∉ R, σ x ∈ R → σ x ∈ E) (hnot : ∀ x ∈ R, σ x ∉ E) (hnot' : ∀ x ∈ R, σ' x ∉ E)
    {e e' : E} {y : V} (hy : y ∉ R) (h' : Walk R σ' e y) (h : Walk R σ e' y) : ret σ' E e = ret σ E e' := by
  -- the part of the walk after `e` stays outside `E`
  have tail : ∀ {τ : Perm V} {e : E}, (∀ x ∈ R, τ x ∉ E) → Walk R τ e y → Walk Eᶜ τ (τ e) y := by
    intro τ e hτ hw
    rcases ReflTransGen.cases_head hw with h | ⟨b, hb, hw⟩
    · exact absurd (hER e.2) (h ▸ hy)
    · obtain rfl : τ e = b := hb.2
      have key : ∀ z, Walk R τ (τ e) z → Walk Eᶜ τ (τ e) z ∧ z ∉ E := by
        intro z hz
        induction hz with
        | refl => exact ⟨Walk.refl _, hτ e hb.1⟩
        | tail _ hbc ih => exact ⟨ih.1.trans (hbc.2 ▸ Walk.step ih.2), hbc.2 ▸ hτ _ hbc.1⟩
      exact (key y hw).1
  have h1 : Walk Eᶜ σ (σ e') y := tail hnot h
  have h2 : Walk Eᶜ σ' (σ' e) y := tail hnot' h'
  -- from `y` to the return of `e'`
  have hyE : y ∉ E := fun h => hy (hER h)
  have h3 : Walk Eᶜ σ y (ret σ E e') := by
    rcases h1.total (ret_walk e') with h | h
    · exact h
    · have := h.eq_of_notMem fun h => h (ret σ E e').2
      exact absurd (ret σ E e').2 (this ▸ hyE)
  -- this walk stays outside `R`
  have h4 : ∀ z, Walk Eᶜ σ y z → Walk Rᶜ σ y z ∧ (z ∉ R ∨ z ∈ E) := by
    intro z hz
    induction hz with
    | refl => exact ⟨Walk.refl _, .inl hy⟩
    | @tail b c _ hbc ih =>
      have hb : b ∉ R := ih.2.resolve_right hbc.1
      refine ⟨ih.1.trans (hbc.2 ▸ Walk.step hb), ?_⟩
      by_cases hc : c ∈ R
      · exact .inr (hbc.2 ▸ hin b hb (hbc.2 ▸ hc))
      · exact .inl hc
  have h5 : Walk Eᶜ σ' y (ret σ E e') :=
    ((h4 _ h3).1.congr fun a ha => (hoff a ha).symm).mono (Set.compl_subset_compl.2 hER)
  exact ret_eq (h2.trans h5)

end Ret

end Decomp
