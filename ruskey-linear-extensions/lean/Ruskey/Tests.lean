module

public import Ruskey.Main
public import Ruskey.Orientations

/-!
# Tests of the statements

* `Anti k` (no relation): every linear extension has `k - 1` jumps and the parity gap is `0`. The hypotheses of the
  theorems hold for this family, with every exponent `a < 1`, and the graph of the permutations is Hamiltonian for large `k`.
* `Fin k` (total order): one linear extension, no jump, parity gap `1`.
* `P4` (four elements, one relation `0 < 3`): the parity gap is `0`, there are two jumps at least, but there is **no**
  Hamiltonian cycle. The hypothesis on the jumps cannot be removed.
-/

@[expose] public section

namespace Ruskey

open Finset Filter

section General

variable {α : Type} [Fintype α] [PartialOrder α]

lemma gap_eq_zero_of_free (k : Fin (Fintype.card α - 1)) (h : ∀ x : LinExt α, Free x k) : parityGap α = 0 := by
  have h1 := LocalSys.sum_s (S := exSys α) k (chi (Fintype.equivFin α))
  have h2 : ∀ x : LinExt α, chi (Fintype.equivFin α) ((exSys α).s k x) = -chi (Fintype.equivFin α) x :=
    fun x => chi_mv _ k x (mv_ne_iff.2 (h x))
  rw [sum_congr rfl fun x _ => h2 x, sum_neg_distrib] at h1
  have h3 : ∑ x : LinExt α, chi (Fintype.equivFin α) x = 0 := by linarith
  have h4 := gap_cast (α := α)
  rw [h3, abs_zero] at h4
  exact_mod_cast h4

end General

/-! ## No relation -/

/-- The poset with `k` elements and no relation. -/
def Anti (k : ℕ) : Type := Fin k

instance (k : ℕ) : Fintype (Anti k) := inferInstanceAs (Fintype (Fin k))

instance (k : ℕ) : PartialOrder (Anti k) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h _ := h

lemma card_anti (k : ℕ) : Fintype.card (Anti k) = k := Fintype.card_fin k

lemma anti_free {k : ℕ} (x : LinExt (Anti k)) (i) : Free x i := fun h => h.ne h.le

lemma anti_jumps {k : ℕ} (x : LinExt (Anti k)) : jumps x = k - 1 := by
  have h := deg_eq x
  have h2 : (exSys (Anti k)).deg x = ((k - 1 : ℕ) : ℝ) := by
    unfold LocalSys.deg LocalSys.av
    have h1 : ∀ i, (if (exSys (Anti k)).s i x = x then (0 : ℝ) else 1) = 1 := fun i =>
      if_neg (mv_ne_iff.2 (anti_free x i))
    rw [sum_congr rfl fun i _ => h1 i]
    simp [card_anti]
  rw [h2] at h
  exact_mod_cast h.symm

lemma anti_gap {k : ℕ} (hk : 2 ≤ k) : parityGap (Anti k) = 0 :=
  gap_eq_zero_of_free ⟨0, by rw [card_anti]; omega⟩ fun x => anti_free x _

/-- The theorem applies: the graph of all permutations with adjacent exchanges is Hamiltonian for large `k`. -/
theorem anti_hamiltonian : ∃ k₀ : ℕ, ∀ k ≥ k₀, (extGraph (Anti k)).IsHamiltonian := by
  obtain ⟨n₀, H⟩ := hamiltonicity (1 / 2) (by norm_num)
  refine ⟨max n₀ 4, fun k hk => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hk
  refine ((H (Anti k) (by rw [card_anti]; exact hk.1) fun x => ?_).1).2 (anti_gap (by omega))
  rw [card_anti, anti_jumps, ← Real.sqrt_eq_rpow, Nat.cast_sub (by omega), Nat.cast_one]
  have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk.2
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-! ## Total orders -/

lemma chain_jumps {k : ℕ} (x : LinExt (Fin k)) : jumps x = 0 := by
  unfold jumps
  rw [Set.ncard_eq_zero (Set.finite_lt_nat (Fintype.card (Fin k)) |>.subset fun i hi => by
    obtain ⟨h, -⟩ := hi; simp only [Set.mem_setOf_eq]; omega)]
  refine Set.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨h, h1, h2⟩ := hi
  exact (le_total _ _).elim h1 h2

lemma chain_gap (k : ℕ) : parityGap (Fin k) = 1 := by
  have hsub : ∀ x y : LinExt (Fin k), x = y := fun x y => by
    have hf : ∀ x : LinExt (Fin k), ∀ i, ¬ Free x i := fun x i h =>
      (le_total _ _).elim (free_iff.1 h).1 (free_iff.1 h).2
    by_contra hne
    have h := conn (fun z => if z = x then (1 : ℝ) else 0) (fun i z => by rw [mv_not_free (hf z i)]) x y
    simp only [if_true, if_neg (Ne.symm hne)] at h
    exact one_ne_zero h
  obtain ⟨x⟩ : Nonempty (LinExt (Fin k)) := inferInstance
  have h1 := gap_cast (α := Fin k)
  rw [Fintype.sum_eq_single x fun y hy => absurd (hsub y x) hy] at h1
  have h2 : |chi (Fintype.equivFin (Fin k)) x| = 1 := by
    rcases chi_cases (Fintype.equivFin (Fin k)) x with h | h <;> rw [h] <;> simp
  rw [h2] at h1
  exact_mod_cast h1

/-! ## Four elements, one relation -/

/-- Toughness: if removing `S` leaves at least `r ≥ 2` components, then `S` has at least `r` elements. -/
lemma tough {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsHamiltonianCycle) (S : Finset V) {r : ℕ} (hr : 2 ≤ r) (col : V → ℕ)
    (hadj : ∀ x y, G.Adj x y → x ∉ S → y ∉ S → col x = col y) (hsurj : ∀ c < r, ∃ x, x ∉ S ∧ col x = c) :
    r ≤ S.card := by
  obtain ⟨σ, -, hσ, -, hcyc⟩ := exists_orientations (G := G) ⟨v, p, hp, rfl⟩
  have key : ∀ c : Fin r, ∃ x, x ∉ S ∧ col x = c ∧ σ x ∈ S := by
    intro c
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hxc⟩ := hsurj c c.2
    obtain ⟨c', hc', hne⟩ : ∃ c' < r, c' ≠ (c : ℕ) := by
      rcases Nat.eq_zero_or_pos (c : ℕ) with h | h
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    obtain ⟨y, hy, hyc⟩ := hsurj c' hc'
    obtain ⟨i, -, hi⟩ := (hcyc x y).exists_pow_eq'
    have : ∀ i : ℕ, (σ ^ i) x ∉ S ∧ col ((σ ^ i) x) = c := by
      intro i
      induction i with
      | zero => exact ⟨hx, hxc⟩
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have h1 := hc _ ih.1 ih.2
        exact ⟨h1, by rw [← hadj _ _ (hσ _) ih.1 h1, ih.2]⟩
    have h2 := (this i).2
    rw [hi, hyc] at h2
    exact hne h2
  choose f hf1 hf2 hf3 using key
  have h1 := card_le_card_of_injOn (s := (univ : Finset (Fin r))) (t := S) (fun c => σ (f c)) (fun c _ => hf3 c)
    fun c _ c' _ h => Fin.ext (by rw [← hf2 c, ← hf2 c', σ.injective h])
  simpa using h1

/-- Four elements, with the only relation `0 < 3`. -/
def P4 : Type := Fin 4

instance : Fintype P4 := inferInstanceAs (Fintype (Fin 4))

/-- The element, as a number. -/
def P4.val (x : P4) : Fin 4 := x

instance : PartialOrder P4 where
  le x y := x.val = y.val ∨ (x.val = 0 ∧ y.val = 3)
  le_refl _ := Or.inl rfl
  le_trans := by
    have : ∀ x y z : Fin 4, (x = y ∨ x = 0 ∧ y = 3) → (y = z ∨ y = 0 ∧ z = 3) → (x = z ∨ x = 0 ∧ z = 3) := by decide
    exact this
  le_antisymm := by
    have : ∀ x y : Fin 4, (x = y ∨ x = 0 ∧ y = 3) → (y = x ∨ y = 0 ∧ x = 3) → x = y := by decide
    exact this

lemma P4_lt_iff (x y : P4) : x < y ↔ x.val = 0 ∧ y.val = 3 := by
  have : ∀ x y : Fin 4, ((x = y ∨ x = 0 ∧ y = 3) ∧ ¬ (y = x ∨ y = 0 ∧ x = 3)) ↔ x = 0 ∧ y = 3 := by decide
  exact lt_iff_le_not_ge.trans (this x y)

/-- An extension of `P4` as a permutation of `Fin 4`. -/
def prm (x : LinExt P4) : Equiv.Perm (Fin 4) := x.1

/-- The condition for a permutation of `Fin 4` to be an extension of `P4`. -/
def Ok (f : Equiv.Perm (Fin 4)) : Prop := ∀ i j, f i = 0 ∧ f j = 3 → i < j

instance : DecidablePred Ok := fun f => by unfold Ok; infer_instance

lemma prm_ok (x : LinExt P4) : Ok (prm x) := fun i j h => x.2 i j ((P4_lt_iff _ _).2 h)

def ofOk (f : Equiv.Perm (Fin 4)) (h : Ok f) : LinExt P4 := ⟨f, fun i j hij => h i j ((P4_lt_iff _ _).1 hij)⟩

lemma prm_inj : Function.Injective prm := fun _ _ h => Subtype.ext h

/-- Component of an extension after the removal of four vertices (which get the value `5`). -/
def colour (f : Equiv.Perm (Fin 4)) : ℕ :=
  if f 0 = 0 then (if f 1 = 3 then 1 else if f 3 = 3 then 0 else 5)
  else if f 2 = 0 then 3 else if f 3 = 3 then 5 else if f 0 = 1 then 2 else 4

lemma colour_adj : ∀ f : Equiv.Perm (Fin 4), Ok f → ∀ i : Fin 3, Ok ((Equiv.swap i.castSucc i.succ).trans f) →
    colour f ≠ 5 → colour ((Equiv.swap i.castSucc i.succ).trans f) ≠ 5 →
    colour f = colour ((Equiv.swap i.castSucc i.succ).trans f) := by decide +kernel

lemma colour_card : (univ.filter fun f : Equiv.Perm (Fin 4) => Ok f ∧ colour f = 5).card = 4 := by decide +kernel

lemma colour_surj : ∀ c < 5, ∃ f : Equiv.Perm (Fin 4), Ok f ∧ colour f = c := by decide +kernel

/-- **No Hamiltonian cycle** for `P4`. -/
theorem P4_not_hamiltonian : ¬ (extGraph P4).IsHamiltonian := by
  classical
  intro h
  have hcard : Fintype.card (LinExt P4) ≠ 1 := by
    intro hc
    obtain ⟨f, hf, hf'⟩ := colour_surj 0 (by norm_num)
    obtain ⟨g, hg, hg'⟩ := colour_surj 1 (by norm_num)
    have h1 := Fintype.card_le_one_iff.1 hc.le (ofOk f hf) (ofOk g hg)
    have h2 : f = g := congrArg prm h1
    rw [h2, hg'] at hf'
    exact one_ne_zero hf'
  obtain ⟨x, p, hp⟩ := h hcard
  have h5 := tough hp (univ.filter fun x => colour (prm x) = 5) (r := 5) (by norm_num) (fun x => colour (prm x)) ?_ ?_
  · have h1 : (univ.filter fun x : LinExt P4 => colour (prm x) = 5).card ≤
        (univ.filter fun f : Equiv.Perm (Fin 4) => Ok f ∧ colour f = 5).card :=
      card_le_card_of_injOn prm (fun x hx => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        exact ⟨prm_ok x, hx⟩) prm_inj.injOn
    rw [colour_card] at h1
    omega
  · intro x y hxy hx hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨i, hi, hy'⟩ := swapAt_iff.2 (adj_iff.1 hxy)
    have hi3 : i < 3 := by have : Fintype.card P4 = 4 := rfl; omega
    have e : prm y = (Equiv.swap (⟨i, hi3⟩ : Fin 3).castSucc (⟨i, hi3⟩ : Fin 3).succ).trans (prm x) := hy'
    have h1 := prm_ok y
    rw [e] at h1 hy ⊢
    exact colour_adj (prm x) (prm_ok x) ⟨i, hi3⟩ h1 hx hy
  · intro c hc
    obtain ⟨f, hf, hf'⟩ := colour_surj c hc
    refine ⟨ofOk f hf, ?_, hf'⟩
    simp only [mem_filter, mem_univ, true_and]
    change ¬ colour f = 5
    omega

/-- The parity gap of `P4` is zero: exchange the two free elements. -/
theorem P4_gap : parityGap P4 = 0 := by
  classical
  have hok : ∀ f : Equiv.Perm (Fin 4), Ok f → Ok (f.trans (Equiv.swap 1 2)) := by decide +kernel
  let e : P4 ≃ Fin (Fintype.card P4) := Equiv.refl (Fin 4)
  let ψ : LinExt P4 → LinExt P4 := fun x => ofOk ((prm x).trans (Equiv.swap 1 2)) (hok _ (prm_ok x))
  have hψ : Function.Involutive ψ := fun x => prm_inj (by
    change ((prm x).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 2) = prm x
    ext i; simp)
  have h1 : ∀ x, chi e (ψ x) = -chi e x := by
    intro x
    have h2 : Equiv.Perm.sign ((prm x).trans (Equiv.swap 1 2)) = -Equiv.Perm.sign (prm x) := by
      have : (prm x).trans (Equiv.swap 1 2) = Equiv.swap 1 2 * prm x := rfl
      rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide)]; simp
    change (((Equiv.Perm.sign ((prm x).trans (Equiv.swap 1 2)) : ℤˣ) : ℤ) : ℝ) =
      -(((Equiv.Perm.sign (prm x) : ℤˣ) : ℤ) : ℝ)
    rw [h2]; push_cast; rfl
  have h3 := Equiv.sum_comp (Function.Involutive.toPerm ψ hψ) (chi e)
  have h4 : ∑ x, chi e (ψ x) = ∑ x, chi e x := h3
  rw [sum_congr rfl fun x _ => h1 x, sum_neg_distrib] at h4
  have h5 := parityGap_eq (α := P4) e
  rw [show ∑ x, chi e x = 0 by linarith, abs_zero] at h5
  exact_mod_cast h5

end Ruskey
