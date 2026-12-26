module

public import Spectrum.Small.Almost

/-!
# Lemma `count`: many triples `(t, a, x)` have a favourable symbol
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

theorem sign_ham (Sq : Square J F) (n2 : 2 ≤ n) {t a : Fin n} (ta : t ≠ a) (H : Ham F t a) :
    Perm.sign (Pm F t a) = -(-1) ^ n := by
  set P := Pm F t a with hP
  have x0 : Fin n := ⟨0, by omega⟩
  have O : Orbit P x0 := orbit H x0
  have nf : ∀ x, P x ≠ x := fun x => no_fix Sq ta x
  have cyc : P.IsCycle := by
    refine ⟨x0, nf x0, fun y _ => ?_⟩
    obtain ⟨i, _, e⟩ := O.surj y
    exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]; exact e⟩
  have supp : P.support = univ := eq_univ_of_forall fun x => Perm.mem_support.2 (nf x)
  rw [cyc.sign, supp, card_univ, Fintype.card_fin]

theorem odd_n (Sq : Square J F) (n2 : 2 ≤ n) {t a d : Fin n} (ta : t ≠ a) (td : t ≠ d) (ad : a ≠ d)
    (H1 : Ham F t a) (H2 : Ham F t d) (H3 : Ham F a d) : n % 2 = 1 := by
  have s1 := sign_ham Sq n2 ta H1
  have s2 := sign_ham Sq n2 td H2
  have s3 := sign_ham Sq n2 ad H3
  have e : Pm F a d = (Pm F t a)⁻¹ * Pm F t d := by simp [Pm, mul_inv_rev, mul_assoc]
  rw [e, map_mul, map_inv, s1, s2] at s3
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow] at s3
    exact absurd s3 (by decide)
  · exact Nat.odd_iff.1 h

/-- For `n` odd the square of a Hamiltonian cycle is a cycle. -/
theorem orbit_sq {P : Perm (Fin n)} {x : Fin n} (O : Orbit P x) (odd : n % 2 = 1) : Orbit (P ^ 2) x := by
  have it : ∀ k, (P ^ 2 : Perm (Fin n))^[k] x = P^[2 * k % n] x := by
    intro k
    rw [Perm.coe_pow, ← Function.iterate_mul]
    exact (Function.IsPeriodicPt.iterate_mod_apply O.per _).symm
  have inj : ∀ i j, i < n → j < n → (P ^ 2 : Perm (Fin n))^[i] x = (P ^ 2 : Perm (Fin n))^[j] x → i = j := by
    intro i j hi hj e
    rw [it, it] at e
    have h := O.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
    have v : ∀ k, k < n → 2 * k % n = if 2 * k < n then 2 * k else 2 * k - n := by
      intro k hk
      split_ifs with c
      · exact Nat.mod_eq_of_lt c
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [v i hi, v j hj] at h
    split_ifs at h <;> omega
  have surj : ∀ y, ∃ i < n, (P ^ 2 : Perm (Fin n))^[i] x = y := by
    have bij : Set.SurjOn (fun i => (P ^ 2 : Perm (Fin n))^[i] x) (range n) (univ : Finset (Fin n)) := by
      refine surjOn_of_injOn_of_card_le _ (fun _ _ => mem_univ _) (fun i hi j hj e => ?_) (by simp)
      exact inj i j (mem_range.1 (mem_coe.1 hi)) (mem_range.1 (mem_coe.1 hj)) e
    intro y
    obtain ⟨i, hi, e⟩ := bij (mem_coe.2 (mem_univ y))
    exact ⟨i, mem_range.1 (mem_coe.1 hi), e⟩
  refine ⟨inj, surj, ?_⟩
  rw [it, show 2 * n % n = 0 from Nat.mul_mod_left 2 n]
  rfl

/-- The number of rows from which `P²` goes backwards in the numbering `σ`. -/
noncomputable def wt (σ : Fin n → ℕ) (P : Perm (Fin n)) : ℕ := (univ.filter fun x => σ (P (P x)) < σ x).card

/-- Cutting the cycle of `P²`: classes on which two numberings are opposite. -/
theorem classes {σ τ : Fin n → ℕ} (σi : Function.Injective σ) (τi : Function.Injective τ) {P : Perm (Fin n)}
    (O : Orbit (P ^ 2) x0) (nf : ∀ x, P (P x) ≠ x) :
    ∃ κ : Fin n → ℕ, (∀ u, κ u ≤ wt σ P + wt τ P⁻¹) ∧
      ∀ u v, κ u = κ v → u ≠ v → (σ u < σ v ↔ τ v < τ u) := by
  set S := univ.filter fun x => σ (P (P x)) < σ x ∨ τ x < τ (P (P x)) with hS
  have cS : S.card ≤ wt σ P + wt τ P⁻¹ := by
    rw [hS, filter_or]
    refine (card_union_le _ _).trans (Nat.add_le_add le_rfl (le_of_eq ?_))
    unfold wt
    refine card_equiv (P ^ 2) fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    have e : P⁻¹ (P⁻¹ ((P ^ 2 : Perm (Fin n)) x)) = x := by
      rw [sq, Perm.mul_apply]; simp
    rw [e]
    rfl
  choose idx hi he using O.surj
  set xx : ℕ → Fin n := fun k => (P ^ 2 : Perm (Fin n))^[k] x0 with hxx
  set κ : Fin n → ℕ := fun u => ((range (idx u)).filter fun k => xx k ∈ S).card with hκ
  refine ⟨κ, fun u => ?_, ?_⟩
  · refine le_trans (card_le_card_of_injOn xx (fun k hk => (mem_filter.1 (mem_coe.1 hk)).2)
      fun k hk l hl e => ?_) cS
    have a := mem_range.1 (mem_filter.1 (mem_coe.1 hk)).1
    have b := mem_range.1 (mem_filter.1 (mem_coe.1 hl)).1
    exact O.inj k l (a.trans (hi u)) (b.trans (hi u)) e
  have step : ∀ u v, κ u = κ v → idx u < idx v → σ u < σ v ∧ τ v < τ u := by
    intro u v k lt
    have free : ∀ l, idx u ≤ l → l < idx v → xx l ∉ S := by
      intro l a b h
      have sub : (range (idx u)).filter (fun k => xx k ∈ S) ⊆ (range (idx v)).filter fun k => xx k ∈ S :=
        filter_subset_filter _ (range_mono lt.le)
      have eq := eq_of_subset_of_card_le sub (le_of_eq k.symm)
      have : l ∈ (range (idx u)).filter fun k => xx k ∈ S := eq ▸ mem_filter.2 ⟨mem_range.2 b, h⟩
      exact absurd (mem_range.1 (mem_filter.1 this).1) (not_lt.2 a)
    have mono : ∀ d, idx u + d ≤ idx v → 0 < d → σ (xx (idx u)) < σ (xx (idx u + d)) ∧
        τ (xx (idx u + d)) < τ (xx (idx u)) := by
      intro d
      induction d with
      | zero => omega
      | succ d ih =>
        intro le _
        have nS := free (idx u + d) (by omega) (by omega)
        have nxt : xx (idx u + d + 1) = P (P (xx (idx u + d))) := by
          simp only [hxx, Function.iterate_succ_apply']
          rw [sq, Perm.mul_apply]
        rw [hS, mem_filter] at nS
        simp only [mem_univ, true_and, not_or, not_lt] at nS
        have s1 : σ (xx (idx u + d)) < σ (xx (idx u + d + 1)) := by
          rw [nxt]
          exact lt_of_le_of_ne nS.1 fun e => nf _ (σi e).symm
        have s2 : τ (xx (idx u + d + 1)) < τ (xx (idx u + d)) := by
          rw [nxt]
          exact lt_of_le_of_ne nS.2 fun e => nf _ (τi e)
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h
          exact ⟨s1, s2⟩
        · obtain ⟨a, b⟩ := ih (by omega) h
          exact ⟨a.trans s1, s2.trans b⟩
    have h := mono (idx v - idx u) (by omega) (by omega)
    rw [show idx u + (idx v - idx u) = idx v by omega] at h
    have eu : xx (idx u) = u := he u
    have ev : xx (idx v) = v := he v
    rwa [eu, ev] at h
  intro u v k ne
  rcases lt_trichotomy (idx u) (idx v) with h | h | h
  · obtain ⟨a, b⟩ := step u v k h
    exact ⟨fun _ => b, fun _ => a⟩
  · exact absurd ((he u).symm.trans (h ▸ he v)) ne
  · obtain ⟨a, b⟩ := step v u k.symm h
    exact ⟨fun c => absurd c (not_lt.2 a.le), fun c => absurd c (not_lt.2 b.le)⟩

/-- Three orders are not pairwise opposite. -/
theorem three_orders {σ1 σ2 σ3 : Fin n → ℕ} (i1 : Function.Injective σ1) (i2 : Function.Injective σ2)
    (i3 : Function.Injective σ3) {κ1 κ2 κ3 : Fin n → ℕ} {m1 m2 m3 : ℕ} (b1 : ∀ u, κ1 u ≤ m1) (b2 : ∀ u, κ2 u ≤ m2)
    (b3 : ∀ u, κ3 u ≤ m3) (h1 : ∀ u v, κ1 u = κ1 v → u ≠ v → (σ1 u < σ1 v ↔ σ2 v < σ2 u))
    (h2 : ∀ u v, κ2 u = κ2 v → u ≠ v → (σ2 u < σ2 v ↔ σ3 v < σ3 u))
    (h3 : ∀ u v, κ3 u = κ3 v → u ≠ v → (σ3 u < σ3 v ↔ σ1 v < σ1 u)) :
    n ≤ (m1 + 1) * (m2 + 1) * (m3 + 1) := by
  have inj : Function.Injective fun u : Fin n =>
      (((⟨κ1 u, Nat.lt_succ_of_le (b1 u)⟩ : Fin (m1 + 1)), (⟨κ2 u, Nat.lt_succ_of_le (b2 u)⟩ : Fin (m2 + 1))),
        (⟨κ3 u, Nat.lt_succ_of_le (b3 u)⟩ : Fin (m3 + 1))) := by
    intro u v e
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    by_contra ne
    have key : ∀ u v : Fin n, κ1 u = κ1 v → κ2 u = κ2 v → κ3 u = κ3 v → u ≠ v → σ1 u < σ1 v → False := by
      intro u v e1 e2 e3 ne lt
      have a := (h1 u v e1 ne).1 lt
      have b : σ2 u < σ2 v → σ3 v < σ3 u := (h2 u v e2 ne).1
      have c := (h2 v u e2.symm ne.symm).1 a
      have d := (h3 u v e3 ne).1 c
      omega
    rcases lt_trichotomy (σ1 u) (σ1 v) with h | h | h
    · exact key u v e.1.1 e.1.2 e.2 ne h
    · exact ne (i1 h)
    · exact key v u e.1.1.symm e.1.2.symm e.2.symm (Ne.symm ne) h
  have c := Fintype.card_le_of_injective _ inj
  simpa [Fintype.card_prod] using c

/-- If there is no bad triangle, many ordered pairs are good. -/
theorem many_good {α : Type*} [DecidableEq α] (H : Finset α) (good : α → α → Prop) [DecidableRel good]
    (tri : ∀ t ∈ H, ∀ a ∈ H, ∀ g ∈ H, t ≠ a → t ≠ g → a ≠ g → good t a ∨ good t g ∨ good a g) :
    H.card * (H.card - 3) ≤ 4 * ∑ t ∈ H, ((H.erase t).filter fun a => good t a).card := by
  set h := H.card with hh
  by_cases all : ∀ t ∈ H, h - 1 ≤ 2 * ((H.erase t).filter fun a => good t a).card
  · have s := sum_le_sum all
    rw [sum_const, smul_eq_mul, ← mul_sum, ← hh] at s
    have : h * (h - 3) ≤ h * (h - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  push Not at all
  obtain ⟨t, tH, few⟩ := all
  set B := (H.erase t).filter fun a => ¬good t a with hB
  have split := card_filter_add_card_filter_not (s := H.erase t) (fun a => good t a)
  rw [card_erase_of_mem tH, ← hh, ← hB] at split
  have inB : ∀ a ∈ B, a ∈ H ∧ a ≠ t ∧ ¬good t a := fun a ha =>
    ⟨mem_of_mem_erase (mem_filter.1 ha).1, (mem_erase.1 (mem_filter.1 ha).1).1, (mem_filter.1 ha).2⟩
  have each : ∀ a ∈ B, B.card - 1 ≤ ((H.erase a).filter fun g => good a g).card := by
    intro a ha
    obtain ⟨aH, at', ng⟩ := inB a ha
    rw [← card_erase_of_mem ha]
    refine card_le_card fun g hg => ?_
    obtain ⟨ga, gB⟩ := mem_erase.1 hg
    obtain ⟨gH, gt, ng'⟩ := inB g gB
    refine mem_filter.2 ⟨mem_erase.2 ⟨ga, gH⟩, ?_⟩
    rcases tri t tH a aH g gH at'.symm gt.symm ga.symm with q | q | q
    exacts [absurd q ng, absurd q ng', q]
  have s := sum_le_sum each
  rw [sum_const, smul_eq_mul] at s
  have le : ∑ a ∈ B, ((H.erase a).filter fun g => good a g).card ≤
      ∑ t ∈ H, ((H.erase t).filter fun a => good t a).card :=
    sum_le_sum_of_subset fun a ha => (inB a ha).1
  have big : h - 1 ≤ 2 * B.card := by omega
  have key : h * (h - 3) ≤ 4 * (B.card * (B.card - 1)) := by
    have e : 4 * (B.card * (B.card - 1)) = (2 * B.card) * (2 * B.card - 2) := by
      have : 2 * B.card - 2 = 2 * (B.card - 1) := by omega
      rw [this]; ring
    rw [e]
    rcases Nat.lt_or_ge h 4 with q | q
    · have : h - 3 = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    obtain ⟨k, hk⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩
    have hb4 : k + 4 ≤ 2 * B.card := by omega
    have m3 := Nat.mul_le_mul hb4 (show k + 1 ≤ 2 * B.card - 2 by omega)
    rw [hk, show k + 4 - 3 = k + 1 by omega]
    exact m3
  exact key.trans (Nat.mul_le_mul_left 4 (s.trans le))

end Spectrum
