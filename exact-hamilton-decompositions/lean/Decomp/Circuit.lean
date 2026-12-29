module

public import Mathlib

@[expose] public section

/-!
# Circuits: projection to a subset, merging by transpositions, skew products

A *circuit* is a permutation with a single orbit. The three tools of this file are
* `IsCircuit.of_project`: if the return map to a set of entries met by every orbit is a circuit, so is the permutation;
* `fusion`: optional transpositions, in a prescribed order, can merge all the cycles of a permutation as soon as the
  transpositions and the initial cycles together connect the points;
* `isCircuit_skew`: a skew product over a circuit is a circuit when the total increment generates the fibre.
-/

namespace Decomp

open Equiv Equiv.Perm Relation

variable {V W X : Type*}

/-- A permutation with a single orbit. -/
def IsCircuit (σ : Perm V) : Prop := ∀ x y, σ.SameCycle x y

lemma sameCycle_apply_self (σ : Perm V) (x : V) : σ.SameCycle x (σ x) := ⟨1, by simp⟩

/-- Projection to entries: `R` is a circuit on `W`, `e : W → V` follows `R` inside the cycles of `σ`, and every cycle of
`σ` contains some `e w`. Then `σ` is a circuit. -/
theorem IsCircuit.of_project {σ : Perm V} {R : Perm W} (hR : IsCircuit R) (e : W → V)
    (h1 : ∀ w, σ.SameCycle (e w) (e (R w))) (h2 : ∀ v, ∃ w, σ.SameCycle v (e w)) : IsCircuit σ := by
  have hpow : ∀ (n : ℕ) w, σ.SameCycle (e w) (e ((R ^ n) w)) := by
    intro n
    induction n with
    | zero => intro w; exact SameCycle.refl _ _
    | succ n ih =>
      intro w
      rw [pow_succ', Perm.mul_apply]
      exact (ih w).trans (h1 _)
  have hz : ∀ w w', σ.SameCycle (e w) (e w') := by
    intro w w'
    obtain ⟨i, hi⟩ := hR w w'
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [zpow_natCast] at hi
      rw [← hi]
      exact hpow n w
    · have : w = (R ^ n) w' := by
        rw [← hi]; simp
      rw [this]
      exact (hpow n w').symm
  intro x y
  obtain ⟨w, hw⟩ := h2 x
  obtain ⟨w', hw'⟩ := h2 y
  exact (hw.trans (hz w w')).trans hw'.symm

/-- A relation preserved by one step of `σ` is preserved along the cycles. -/
lemma sameCycle_of_step {σ τ : Perm V} (h : ∀ x, τ.SameCycle x (σ x)) {x y : V} (hxy : σ.SameCycle x y) :
    τ.SameCycle x y := by
  have hpow : ∀ (n : ℕ) w, τ.SameCycle w ((σ ^ n) w) := by
    intro n
    induction n with
    | zero => intro w; exact SameCycle.refl _ _
    | succ n ih =>
      intro w
      rw [pow_succ', Perm.mul_apply]
      exact (ih w).trans (h _)
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast] at hi
    rw [← hi]
    exact hpow n x
  · have : x = (σ ^ n) y := by
      rw [← hi]; simp
    rw [this]
    exact (hpow n y).symm

section Merge

variable [Finite W] [DecidableEq W]

/-- Along the cycle of `a`, a transposition with a point of another cycle changes nothing before the return to `a`. -/
lemma sameCycle_mul_swap_aux {Q : Perm W} {a b : W} (h : ¬ Q.SameCycle a b) :
    (Q * swap a b).SameCycle (Q a) a := by
  have hex : ∃ n : ℕ, (Q ^ n) (Q a) = a := by
    obtain ⟨n, hn⟩ := (sameCycle_apply_self Q a).symm.exists_nat_pow_eq
    exact ⟨n, hn⟩
  classical
  have hm := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, (Q ^ j) (Q a) ≠ a := fun j hj => Nat.find_min hex hj
  have key : ∀ j ≤ Nat.find hex, (Q * swap a b).SameCycle (Q a) ((Q ^ j) (Q a)) := by
    intro j
    induction j with
    | zero => intro _; exact SameCycle.refl _ _
    | succ j ih =>
      intro hj
      have ha : (Q ^ j) (Q a) ≠ a := hlt j (by omega)
      have hb : (Q ^ j) (Q a) ≠ b := by
        intro hb
        exact h ⟨j + 1, by rw [← hb]; norm_cast⟩
      have : (Q ^ (j + 1)) (Q a) = (Q * swap a b) ((Q ^ j) (Q a)) := by
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]
      rw [this]
      exact (ih (by omega)).trans (sameCycle_apply_self _ _)
  have := key _ le_rfl
  rwa [hm] at this

/-- A transposition of two points in different cycles merges these cycles. -/
lemma sameCycle_merge {Q : Perm W} {a b : W} (h : ¬ Q.SameCycle a b) : (Q * swap a b).SameCycle a b := by
  have h1 := sameCycle_mul_swap_aux h
  have h2 : (Q * swap a b) b = Q a := by simp
  have h3 := sameCycle_apply_self (Q * swap a b) b
  rw [h2] at h3
  exact (h3.trans h1).symm

/-- A transposition of two points in different cycles only enlarges the cycles. -/
lemma sameCycle_mul_swap {Q : Perm W} {a b : W} (h : ¬ Q.SameCycle a b) {x y : W} (hxy : Q.SameCycle x y) :
    (Q * swap a b).SameCycle x y := by
  refine sameCycle_of_step (fun x => ?_) hxy
  by_cases ha : x = a
  · subst ha
    exact (sameCycle_mul_swap_aux h).symm
  by_cases hb : x = b
  · subst hb
    have := sameCycle_mul_swap_aux (Q := Q) (a := x) (b := a) fun h' => h h'.symm
    rw [swap_comm] at this
    exact this.symm
  have := sameCycle_apply_self (Q * swap a b) x
  rwa [Perm.mul_apply, swap_apply_of_ne_of_ne ha hb] at this

/-- The product of the optional transpositions `(a i, b i)`, `i` running over the list `l` in physical order: the first
element of `l` acts first. -/
def optSwaps {ι : Type*} (a b : ι → W) (ε : ι → Bool) : List ι → Perm W
  | [] => 1
  | i :: l => optSwaps a b ε l * (if ε i then swap (a i) (b i) else 1)

omit [Finite W] in
lemma optSwaps_append {ι : Type*} (a b : ι → W) (ε : ι → Bool) (l l' : List ι) :
    optSwaps a b ε (l ++ l') = optSwaps a b ε l' * optSwaps a b ε l := by
  induction l with
  | nil => simp [optSwaps]
  | cons i l ih => simp [optSwaps, ih, mul_assoc]

omit [Finite W] in
lemma optSwaps_congr {ι : Type*} (a b : ι → W) {ε ε' : ι → Bool} {l : List ι} (h : ∀ i ∈ l, ε i = ε' i) :
    optSwaps a b ε l = optSwaps a b ε' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [optSwaps]
    rw [ih fun j hj => h j (List.mem_cons_of_mem _ hj), h i List.mem_cons_self]

/-- **Connected network** (partition form). The commands can be chosen so that every cycle of `P` stays inside a cycle
and the two ends of every transposition are in a common cycle. -/
theorem exists_optSwaps_sameCycle {ι : Type*} (P : Perm W) (a b : ι → W) {l : List ι} (hl : l.Nodup) :
    ∃ ε : ι → Bool, (∀ x y, P.SameCycle x y → (P * optSwaps a b ε l).SameCycle x y) ∧
      ∀ i ∈ l, (P * optSwaps a b ε l).SameCycle (a i) (b i) := by
  classical
  induction l with
  | nil => exact ⟨fun _ => false, by simp [optSwaps]⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ε, h1, h2⟩ := ih hl
    set Q := P * optSwaps a b ε l with hQ
    have upd : ∀ c : Bool, P * optSwaps a b (Function.update ε i c) (i :: l) =
        Q * (if c then swap (a i) (b i) else 1) := by
      intro c
      have : optSwaps a b (Function.update ε i c) l = optSwaps a b ε l := by
        refine optSwaps_congr a b fun j hj => ?_
        rw [Function.update_of_ne]
        rintro rfl
        exact hi hj
      simp only [optSwaps, this, Function.update_self, hQ, mul_assoc]
    by_cases hab : Q.SameCycle (a i) (b i)
    · refine ⟨Function.update ε i false, ?_, ?_⟩
      · intro x y hxy
        rw [upd]
        simpa using h1 x y hxy
      · intro j hj
        rw [upd]
        rcases List.mem_cons.1 hj with rfl | hj
        · simpa using hab
        · simpa using h2 j hj
    · refine ⟨Function.update ε i true, ?_, ?_⟩
      · intro x y hxy
        rw [upd]
        simpa using sameCycle_mul_swap hab (h1 x y hxy)
      · intro j hj
        rw [upd]
        rcases List.mem_cons.1 hj with rfl | hj
        · simpa using sameCycle_merge hab
        · simpa using sameCycle_mul_swap hab (h2 j hj)

/-- **Connected network** (Lemma 3.2 of the article). `P` is the return permutation at the reference setting; the optional
transpositions act in the order of `l`, before the return. If the pairs `(a i, b i)` and the cycles of `P` together connect
all the points, some choice of the commands gives a single cycle. -/
theorem fusion {ι : Type*} (P : Perm W) (a b : ι → W) {l : List ι} (hl : l.Nodup)
    (hconn : ∀ x y, EqvGen (fun x y => P.SameCycle x y ∨ ∃ i ∈ l, x = a i ∧ y = b i) x y) :
    ∃ ε : ι → Bool, IsCircuit (P * optSwaps a b ε l) := by
  obtain ⟨ε, h1, h2⟩ := exists_optSwaps_sameCycle P a b hl
  refine ⟨ε, fun x y => ?_⟩
  induction hconn x y with
  | rel x y h =>
    rcases h with h | ⟨i, hi, rfl, rfl⟩
    · exact h1 x y h
    · exact h2 i hi
  | refl x => exact SameCycle.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Merge

/-! ## Skew products -/

section Skew

variable {A : Type*} [AddCommGroup A]

/-- The skew product `(x, d) ↦ (τ x, d + f x)`. -/
def skew (τ : Perm X) (f : X → A) : Perm (X × A) where
  toFun p := (τ p.1, p.2 + f p.1)
  invFun p := (τ.symm p.1, p.2 - f (τ.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma skew_apply (τ : Perm X) (f : X → A) (p : X × A) : skew τ f p = (τ p.1, p.2 + f p.1) := rfl

lemma skew_pow_apply (τ : Perm X) (f : X → A) (n : ℕ) (x : X) (d : A) :
    (skew τ f ^ n) (x, d) = ((τ ^ n) x, d + ∑ i ∈ Finset.range n, f ((τ ^ i) x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, skew_apply, Finset.sum_range_succ, pow_succ', Perm.mul_apply, add_assoc]

/-- For a circuit, the first `|X|` iterates of a point enumerate `X`. -/
lemma IsCircuit.bijective_pow [Fintype X] {τ : Perm X} (h : IsCircuit τ) (x : X) :
    Function.Bijective fun i : Fin (Fintype.card X) => (τ ^ (i : ℕ)) x := by
  classical
  have hsurj : Function.Surjective fun i : Fin (Fintype.card X) => (τ ^ (i : ℕ)) x := by
    intro y
    have hc : Function.minimalPeriod τ x ≤ Fintype.card X := by
      have hinj : Function.Injective fun i : Fin (Function.minimalPeriod τ x) => (τ ^ (i : ℕ)) x := by
        intro i j hij
        simp only [← Perm.iterate_eq_pow] at hij
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij)
      simpa using Fintype.card_le_of_injective _ hinj
    obtain ⟨n, hn⟩ := (h x y).exists_nat_pow_eq
    have hpos : 0 < Function.minimalPeriod τ x := by
      obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite τ)
      refine Function.IsPeriodicPt.minimalPeriod_pos hm ?_
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow, hm', Perm.one_apply]
    refine ⟨⟨n % Function.minimalPeriod τ x, (Nat.mod_lt _ hpos).trans_le hc⟩, ?_⟩
    simp only [← Perm.iterate_eq_pow] at hn ⊢
    rw [Function.iterate_mod_minimalPeriod_eq, hn]
  exact (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp⟩

lemma IsCircuit.pow_card_apply [Fintype X] {τ : Perm X} (h : IsCircuit τ) (x : X) :
    (τ ^ Fintype.card X) x = x := by
  classical
  obtain ⟨i, hi⟩ := (h.bijective_pow x).2 ((τ ^ Fintype.card X) x)
  simp only at hi
  by_contra hne
  have hi0 : (i : ℕ) ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Perm.one_apply] at hi
    exact hne hi.symm
  have hlt := i.2
  -- `τ ^ (card - i)` fixes `τ ^ i x`, hence `x`
  have h3 : (τ ^ (Fintype.card X - i)) x = x := by
    apply (τ ^ (i : ℕ)).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hi]
  have h4 := (h.bijective_pow x).1 (a₁ := ⟨Fintype.card X - i, by omega⟩) (a₂ := ⟨0, by omega⟩)
    (by simpa using h3)
  have := congrArg Fin.val h4
  simp only at this
  omega

/-- **Skew products over a circuit.** If the sum `s` of the increments over the base generates `A` by natural multiples,
the skew product is a circuit. -/
theorem isCircuit_skew [Fintype X] {τ : Perm X} (h : IsCircuit τ) (f : X → A)
    (hs : ∀ d : A, ∃ n : ℕ, n • ∑ x, f x = d) : IsCircuit (skew τ f) := by
  have hsum : ∀ x, ∑ i ∈ Finset.range (Fintype.card X), f ((τ ^ i) x) = ∑ y, f y := by
    intro x
    rw [Finset.sum_range]
    exact Function.Bijective.sum_comp (h.bijective_pow x) f
  have hturn : ∀ x d, (skew τ f).SameCycle (x, d) (x, d + ∑ y, f y) := by
    intro x d
    refine ⟨(Fintype.card X : ℕ), ?_⟩
    rw [zpow_natCast, skew_pow_apply, h.pow_card_apply, hsum]
  have hturns : ∀ x d (n : ℕ), (skew τ f).SameCycle (x, d) (x, d + n • ∑ y, f y) := by
    intro x d n
    induction n with
    | zero => simpa using SameCycle.refl _ _
    | succ n ih =>
      have := ih.trans (hturn x _)
      rwa [add_assoc, ← succ_nsmul] at this
  have hfib : ∀ x d d', (skew τ f).SameCycle (x, d) (x, d') := by
    intro x d d'
    obtain ⟨n, hn⟩ := hs (d' - d)
    have := hturns x d n
    rwa [hn, add_sub_cancel] at this
  rintro ⟨x, d⟩ ⟨y, d'⟩
  obtain ⟨n, hn⟩ := (h x y).exists_nat_pow_eq
  have h1 : (skew τ f).SameCycle (x, d) (y, d + ∑ i ∈ Finset.range n, f ((τ ^ i) x)) :=
    ⟨n, by rw [zpow_natCast, skew_pow_apply, hn]⟩
  exact h1.trans (hfib y _ _)

end Skew

/-- Conjugation by a bijection preserves circuits. -/
lemma IsCircuit.conj {σ : Perm V} (h : IsCircuit σ) (e : V ≃ W) : IsCircuit ((e.symm.trans σ).trans e) :=
  h.of_project (σ := (e.symm.trans σ).trans e) e
    (fun w => by simpa using sameCycle_apply_self ((e.symm.trans σ).trans e) (e w))
    fun v => ⟨e.symm v, by simpa using SameCycle.refl _ _⟩

end Decomp
