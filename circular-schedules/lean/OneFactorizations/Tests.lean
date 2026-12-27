module

public import OneFactorizations.Statement

@[expose] public section

/-!
# Sanity tests for the definitions

* a generic recursive count of tuples of pairwise compatible elements;
* `K_4` has 6 ordered one-factorizations, `K_6` has 720 (checked by the kernel);
* `K_{2n}` always has one (round robin), so the counted set is never empty.
-/

namespace OneFactorizations

open Finset

/-- Two matchings are disjoint: no vertex has the same mate in both. -/
def Apart {V : Type*} (σ τ : Equiv.Perm V) : Prop := ∀ v, σ v ≠ τ v

instance {V : Type*} [Fintype V] [DecidableEq V] : DecidableRel (Apart (V := V)) :=
  fun _ _ => by unfold Apart; infer_instance

instance {V : Type*} [Fintype V] [DecidableEq V] :
    DecidablePred (IsMatching (V := V)) := fun _ => by unfold IsMatching; infer_instance

theorem Apart.symm {V : Type*} {σ τ : Equiv.Perm V} (h : Apart σ τ) : Apart τ σ :=
  fun v => (h v).symm

/-- A one-factorization is the same thing as `N - 1` pairwise disjoint perfect matchings. -/
theorem isOneFactorization_iff {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) :
    IsOneFactorization F ↔
      (∀ i, IsMatching (F i)) ∧ Pairwise fun i j => Apart (F i) (F j) := by
  constructor
  · rintro ⟨hm, hu⟩
    refine ⟨hm, fun i j hij u h => hij ?_⟩
    exact (hu u (F i u) ((hm i).1 u).symm).unique rfl h.symm
  · rintro ⟨hm, hd⟩
    refine ⟨hm, fun u v huv => ?_⟩
    let g : Fin (N - 1) → {w : Fin N // w ≠ u} := fun i => ⟨F i u, (hm i).1 u⟩
    have hg : Function.Injective g := by
      intro i j h
      by_contra hij
      exact hd hij u (congrArg Subtype.val h)
    have hc : Fintype.card (Fin (N - 1)) = Fintype.card {w : Fin N // w ≠ u} := by
      simp [Fintype.card_subtype_compl]
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hc⟩).2 ⟨v, huv.symm⟩
    have hi' : F i u = v := congrArg Subtype.val hi
    exact ⟨i, hi', fun j hj => hg (Subtype.ext (hj.trans hi'.symm))⟩

section Count

variable {α : Type*} (r : α → α → Prop) [DecidableRel r]

/-- The number of ordered `k`-tuples of pairwise `r`-related elements of `S`, computed greedily. -/
def cnt : ℕ → Finset α → ℕ
  | 0, _ => 1
  | k + 1, S => ∑ a ∈ S, cnt k (S.filter (r a))

theorem natCard_tuples (hs : ∀ a b, r a b → r b a) (hi : ∀ a, ¬ r a a) [Finite α] :
    ∀ (k : ℕ) (S : Finset α),
      Nat.card {F : Fin k → α // (∀ i, F i ∈ S) ∧ Pairwise fun i j => r (F i) (F j)}
        = cnt r k S := by
  intro k
  induction k with
  | zero =>
    intro S
    have : Unique {F : Fin 0 → α // (∀ i, F i ∈ S) ∧ Pairwise fun i j => r (F i) (F j)} :=
      { default := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
        uniq := fun x => Subtype.ext (funext fun i => i.elim0) }
    simp [cnt]
  | succ k ih =>
    intro S
    have e : {F : Fin (k + 1) → α // (∀ i, F i ∈ S) ∧ Pairwise fun i j => r (F i) (F j)} ≃
        Σ a : S, {G : Fin k → α // (∀ i, G i ∈ S.filter (r a)) ∧
          Pairwise fun i j => r (G i) (G j)} :=
      { toFun := fun F => ⟨⟨F.1 0, F.2.1 0⟩, Fin.tail F.1,
          fun i => mem_filter.2 ⟨F.2.1 _, F.2.2 (Fin.succ_ne_zero i).symm⟩,
          fun i j hij => F.2.2 (fun h => hij (Fin.succ_injective _ h))⟩
        invFun := fun x => ⟨Fin.cons x.1.1 x.2.1, by
          constructor
          · intro i
            induction i using Fin.cases with
            | zero => simp
            | succ i => simpa using (mem_filter.1 (x.2.2.1 i)).1
          · intro i j hij
            induction i using Fin.cases with
            | zero =>
              induction j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ j => simpa using (mem_filter.1 (x.2.2.1 j)).2
            | succ i =>
              induction j using Fin.cases with
              | zero => simpa using hs _ _ (mem_filter.1 (x.2.2.1 i)).2
              | succ j => simpa using x.2.2.2 (fun h => hij (by rw [h]))⟩
        left_inv := fun F => Subtype.ext (Fin.cons_self_tail F.1)
        right_inv := fun x => by
          obtain ⟨⟨a, ha⟩, G, hG⟩ := x
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma, cnt]
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun a _ => ih _

end Count

/-- The perfect matchings of `K_N`. -/
def matchings (N : ℕ) : Finset (Equiv.Perm (Fin N)) := univ.filter IsMatching

theorem numOneFactorizations_eq_cnt (N : ℕ) :
    numOneFactorizations N = cnt Apart (N - 1) (matchings N) := by
  cases N with
  | zero =>
    have : Unique {F : Fin (0 - 1) → Equiv.Perm (Fin 0) // IsOneFactorization F} :=
      { default := ⟨fun i => i.elim0, fun i => i.elim0, fun u => u.elim0⟩
        uniq := fun x => Subtype.ext (funext fun i => i.elim0) }
    simp [numOneFactorizations, cnt]
  | succ m =>
    rw [← natCard_tuples Apart (fun _ _ h => h.symm)
      (fun a h => h (0 : Fin (m + 1)) rfl)]
    unfold numOneFactorizations
    refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
    simp [isOneFactorization_iff, matchings]

/-- `K_4` has `6 = 1 * 3!` ordered one-factorizations. -/
theorem numOneFactorizations_four : numOneFactorizations 4 = 6 := by
  rw [numOneFactorizations_eq_cnt]; decide +kernel

/-- `K_6` has `720 = 6 * 5!` ordered one-factorizations. -/
theorem numOneFactorizations_six : numOneFactorizations 6 = 720 := by
  rw [numOneFactorizations_eq_cnt]; decide +kernel

/-! ## Round robin -/

section RoundRobin

variable (m : ℕ)

/-- Colour `i` of the round robin schedule on `ZMod m` plus a point at infinity. -/
def rrFun (i : ZMod m) : Option (ZMod m) → Option (ZMod m)
  | none => some i
  | some x => if x = i then none else some (2 * i - x)

variable {m}

theorem two_mul_cancel (hm : Odd m) {a b : ZMod m} (h : 2 * a = 2 * b) : a = b := by
  have hu : IsUnit ((2 : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 hm)
  exact hu.mul_left_cancel (by simpa using h)

theorem rrFun_invol (hm : Odd m) (i : ZMod m) : Function.Involutive (rrFun m i) := by
  rintro (_ | x)
  · simp [rrFun]
  · by_cases h : x = i
    · simp [rrFun, h]
    · have h' : 2 * i - x ≠ i := fun e => h (by linear_combination -e)
      simp [rrFun, h, h']

theorem rrFun_ne (hm : Odd m) (i : ZMod m) (v : Option (ZMod m)) : rrFun m i v ≠ v := by
  rcases v with _ | x
  · simp [rrFun]
  · by_cases h : x = i
    · simp [rrFun, h]
    · simp only [rrFun, if_neg h, ne_eq, Option.some.injEq]
      exact fun e => h (two_mul_cancel hm (by linear_combination -e))

theorem rrFun_apart (hm : Odd m) {i j : ZMod m} (hij : i ≠ j) (v : Option (ZMod m)) :
    rrFun m i v ≠ rrFun m j v := by
  rcases v with _ | x
  · simpa [rrFun] using hij
  · by_cases h : x = i
    · have h' : x ≠ j := h ▸ hij
      simp [rrFun, h, hij]
    · by_cases h' : x = j
      · simp [rrFun, h', hij.symm]
      · simp only [rrFun, if_neg h, if_neg h', ne_eq, Option.some.injEq]
        exact fun e => hij (two_mul_cancel hm (by linear_combination e))

end RoundRobin

/-- There is a one-factorization of `K_{2n}` for every `n ≥ 1`. -/
theorem exists_oneFactorization {n : ℕ} (hn : 0 < n) :
    ∃ F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)), IsOneFactorization F := by
  have : NeZero (2 * n - 1) := ⟨by omega⟩
  have hm : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  let e : Option (ZMod (2 * n - 1)) ≃ Fin (2 * n) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_option, ZMod.card]; omega)
  let c : Fin (2 * n - 1) ≃ ZMod (2 * n - 1) :=
    (Fintype.equivFinOfCardEq (ZMod.card _)).symm
  refine ⟨fun i => e.permCongr (rrFun_invol hm (c i)).toPerm, ?_⟩
  rw [isOneFactorization_iff]
  refine ⟨fun i => ⟨fun v h => ?_, fun v => ?_⟩, fun i j hij v h => ?_⟩
  · apply rrFun_ne hm (c i) (e.symm v)
    have := congrArg e.symm h
    simpa [Equiv.permCongr_apply] using this
  · simp [Equiv.permCongr_apply, rrFun_invol hm (c i) (e.symm v)]
  · apply rrFun_apart hm (c.injective.ne hij) (e.symm v)
    have := congrArg e.symm h
    simpa [Equiv.permCongr_apply] using this

theorem numOneFactorizations_pos {n : ℕ} (hn : 0 < n) : 0 < numOneFactorizations (2 * n) := by
  obtain ⟨F, hF⟩ := exists_oneFactorization hn
  have : Nonempty {F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)) // IsOneFactorization F} :=
    ⟨⟨F, hF⟩⟩
  exact Nat.card_pos

end OneFactorizations
