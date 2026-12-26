module

public import Groups.Dense.Levels
public import Groups.Network.Main

/-!
# `StepDense`

Each real column is transferred to a formal column (these transfers respect the signs allowed); the `2^k` formal columns carry the
tables of `levels`.
-/

@[expose] public section

namespace Groups.Lists

open Finset

section Top

variable {J X K : Type} [Fintype J] [Fintype X] [Fintype K] [DecidableEq J] [DecidableEq X] [DecidableEq K]

/-- The values of the transfers and of the last table. -/
def Tv (σ : X → K) (D : J × X → ℤ) (W : J × K → ℤ) : X ⊕ Unit → J × (X ⊕ K) → ℤ
  | .inl x, p => trE (fun i => D (i, x)) (.inl x) (.inr (σ x)) p
  | .inr _, (_, .inl _) => 0
  | .inr _, (i, .inr y) => W (i, y)

lemma Tv_cross {σ : X → K} (hσ : Function.Injective σ) {D : J × X → ℤ} {W : J × K → ℤ}
    (hD : ∀ p, D p = -1 ∨ D p = 0 ∨ D p = 1) (hW : ∀ i x, W (i, σ x) = D (i, x)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p : J × (X ⊕ K)) :
    ∀ t t' : X ⊕ Unit, t ≠ t' →
      (match t with
        | .inl x => Tv σ D W (.inl x) p = ε
        | .inr u => p.2.isRight = true ∧ Tv σ D W (.inr u) p ≠ -ε) →
      ¬(match t' with
        | .inl x => Tv σ D W (.inl x) p = ε
        | .inr u => p.2.isRight = true ∧ Tv σ D W (.inr u) p ≠ -ε) := by
  -- a transfer has a value different from zero only in its two columns
  have key : ∀ x, Tv σ D W (.inl x) p = ε → p.2 = .inl x ∨ (p.2 = .inr (σ x) ∧ D (p.1, x) = -ε) := by
    intro x h
    simp only [Tv, trE] at h
    by_cases h1 : p.2 = .inl x
    · exact Or.inl h1
    · by_cases h2 : p.2 = .inr (σ x)
      · rw [if_neg h1, if_pos h2] at h
        exact Or.inr ⟨h2, by linarith⟩
      · rw [if_neg h1, if_neg h2] at h
        rcases hε with rfl | rfl <;> norm_num at h
  have last : ∀ x u, Tv σ D W (.inl x) p = ε → p.2.isRight = true → Tv σ D W (.inr u) p ≠ -ε → False := by
    intro x u h1 h2 h3
    rcases key x h1 with h | ⟨h, h'⟩
    · rw [h] at h2; simp at h2
    · obtain ⟨i, s⟩ := p
      dsimp only at h h'
      subst h
      exact h3 ((hW i x).trans h')
  rintro (x | u) (x' | u') ht h1 h2 <;> dsimp only at h1 h2
  · refine ht (congrArg _ ?_)
    rcases key x h1 with h | ⟨h, -⟩ <;> rcases key x' h2 with h' | ⟨h', -⟩ <;> rw [h] at h'
    · exact Sum.inl_injective h'
    · exact absurd h' Sum.inl_ne_inr
    · exact absurd h' Sum.inr_ne_inl
    · exact hσ (Sum.inr_injective h')
  · exact last x u' h1 h2.1 h2.2
  · exact last x' u h2 h1.1 h1.2
  · exact ht rfl

end Top

theorem stepDense : StepDense := by
  classical
  rintro ⟨C0, hC0⟩
  set C : ℝ := |C0| with hC
  have C1 : 0 ≤ C := abs_nonneg _
  have C2 : C0 ≤ C := le_abs_self _
  refine ⟨3 * C + 14 * C + 14 * (C * (2 + C)) + 5 * C + 100 * (C * (2 + C)), ?_⟩
  intro J X _ _ _ _ Ap Am
  set c : ℝ := C * (2 + C) with hc
  have c0 : 0 ≤ c := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hJ | hJ
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 hJ
    refine ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, inferInstance, ∅, by simp, fun D _ _ => ⟨∅, empty_subset _, ?_, ?_⟩,
      by simp, fun p => ?_, fun i => isEmptyElim i, fun i => i.elim, fun x => ?_, ?_⟩
    · intro p; simp
    · rintro ⟨i | i, x⟩
      · exact isEmptyElim i
      · exact i.elim
    · simp only [uses, filter_empty, card_empty, Nat.cast_zero]; positivity
    · simp [colUses, hJ]
    · simp [hJ]
  -- the network
  obtain ⟨F, _, _, A, a1, a2, a3, a4⟩ := hC0 J
  set lJ : ℝ := Fintype.card J * Real.log (2 * Fintype.card J) with hlJ
  have J1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have half : ∀ {z : ℝ}, 1 ≤ z → (1 : ℝ) / 2 ≤ Real.log (2 * z) := by
    intro z hz
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * z by linarith)
    linarith [Real.log_two_gt_d9]
  have l1 : (Fintype.card J : ℝ) ≤ 2 * lJ := by
    have := mul_le_mul_of_nonneg_left (half J1) (show (0 : ℝ) ≤ Fintype.card J by linarith)
    rw [hlJ]; linarith
  have l0 : 1 / 2 ≤ lJ := by linarith
  have Acard : (A.card : ℝ) ≤ c * lJ := by
    have h1 : A.card ≤ ∑ v : J ⊕ F, (A.filter fun e => e.1 = v ∨ e.2 = v).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      exact sum_le_sum fun v _ => card_le_card fun e he => mem_filter.2 ⟨(mem_filter.1 he).1, Or.inl (mem_filter.1 he).2⟩
    have h2 : (A.card : ℝ) ≤ (Fintype.card J + Fintype.card F) * C := by
      refine (Nat.cast_le.2 h1).trans ?_
      rw [Nat.cast_sum]
      refine (sum_le_card_nsmul _ _ C fun v _ => (a3 v).trans C2).trans_eq ?_
      rw [card_univ, Fintype.card_sum, nsmul_eq_mul]; push_cast; ring
    have h3 : (Fintype.card F : ℝ) ≤ C * lJ := a2.trans (mul_le_mul_of_nonneg_right C2 (by linarith))
    have h4 := mul_le_mul_of_nonneg_right (add_le_add l1 h3) C1
    rw [hc]; linarith
  let N : Net J C (c * lJ) := ⟨F, A, a1, fun v => (a3 v).trans C2, Acard, a4⟩
  set M : ℝ := c * lJ with hM
  have M0 : 0 ≤ M := by positivity
  -- the levels
  obtain ⟨k, k1, k2, k3⟩ : ∃ k : ℕ, Fintype.card X ≤ 2 ^ k ∧ ((k : ℝ) * 2 ^ k ≤ 4 * (Fintype.card X * Real.log (2 * Fintype.card X))) ∧
      (Fintype.card X : ℝ) ≤ 2 * (Fintype.card X * Real.log (2 * Fintype.card X)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with hX | hX
    · exact ⟨0, by simp [hX], by simp [hX], by simp [hX]⟩
    · obtain ⟨k, k1, k2, k3⟩ := Network.exists_level _ hX
      have X1 : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
      have h1 := half X1
      refine ⟨k, k1, ?_, ?_⟩
      · refine (mul_le_mul k3 k2 (by positivity) (by linarith)).trans_eq (by ring)
      · have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ Fintype.card X by linarith)
        linarith
  set lX : ℝ := Fintype.card X * Real.log (2 * Fintype.card X) with hlX
  have X0 : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  have lX0 : 0 ≤ lX := by linarith
  obtain ⟨K, _, _, hK, L, g1, g2, g3⟩ := levels N C1 M0 k
  obtain ⟨e⟩ : Nonempty (K ≃ X ⊕ Fin (2 ^ k - Fintype.card X)) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, hK]; omega
  let σ : X → K := fun x => e.symm (.inl x)
  have hσ : Function.Injective σ := e.symm.injective.comp Sum.inl_injective
  let Λ : X ⊕ Unit → Lst J (X ⊕ K) := fun t => match t with
    | .inl x => transfer N (.inl x) (.inr (σ x)) (by simp) (fun i => Ap (i, x)) fun i => Am (i, x)
    | .inr _ => L.push id Sum.inr Function.injective_id Sum.inr_injective
  have gen : ∀ D : J × X → ℤ, (∀ p, D p = 0 ∨ (D p = 1 ∧ Ap p) ∨ (D p = -1 ∧ Am p)) → ZeroMargins D →
      (Lst.glue Λ).hide.Makes D (fun _ => True) fun _ => True := by
    intro D hD hz
    have D1 : ∀ p, D p = -1 ∨ D p = 0 ∨ D p = 1 := fun p => by
      rcases hD p with h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h.1), Or.inl h.1]
    let W : J × K → ℤ := fun p => (e p.2).elim (fun x => D (p.1, x)) fun _ => 0
    have W1 : ∀ i x, W (i, σ x) = D (i, x) := fun i x => by simp only [W, σ, Equiv.apply_symm_apply, Sum.elim_inl]
    have W2 : ∀ p, W p = -1 ∨ W p = 0 ∨ W p = 1 := by
      rintro ⟨i, y⟩
      simp only [W]
      rcases e y with x | x
      exacts [D1 _, Or.inr (Or.inl rfl)]
    have W3 : ZeroMargins W := by
      constructor
      · intro i
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
        simp only [W, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]
        exact hz.1 i
      · intro y
        simp only [W]
        rcases e y with x | x
        exacts [hz.2 x, sum_const_zero]
    let Z : ℤ → X ⊕ Unit → J × (X ⊕ K) → Prop := fun ε t p => match t with
      | .inl x => Tv σ D W (.inl x) p = ε
      | .inr u => p.2.isRight = true ∧ Tv σ D W (.inr u) p ≠ -ε
    have gz : ∀ t, (Λ t).Makes (Tv σ D W t) (Z 1 t) (Z (-1) t) := by
      rintro (x | u)
      · refine transfer_gz N (c := (.inl x : X ⊕ K)) (c' := .inr (σ x)) (by simp) (fun i => D1 (i, x)) (hz.2 x) (fun i h => ?_)
          fun i h => ?_
        · rcases hD (i, x) with h1 | h1 | h1
          · rw [h1] at h; norm_num at h
          · exact h1.2
          · rw [h1.1] at h; norm_num at h
        · rcases hD (i, x) with h1 | h1 | h1
          · rw [h1] at h; norm_num at h
          · rw [h1.1] at h; norm_num at h
          · exact h1.2
      · refine Lst.push_makes L _ _ _ _ _ _ (g1 W W2 W3).strong (fun i y => rfl) ?_ ?_ ?_
        · rintro ⟨i, x | y⟩ hp
          · rfl
          · exact absurd rfl (hp i y)
        · rintro i y ⟨-, h⟩
          exact ⟨rfl, h⟩
        · rintro i y ⟨-, h⟩
          exact ⟨rfl, fun h' => h (h'.trans (by norm_num))⟩
    have m := Lst.glue_makes' Λ gz fun p t t' ht =>
      ⟨Tv_cross hσ D1 W1 (Or.inl rfl) p t t' ht, Tv_cross hσ D1 W1 (Or.inr rfl) p t t' ht⟩
    have un : ∀ F : Unit → ℤ, ∑ u, F u = F () := fun F => by simp
    have m2 := Lst.hide_makes m fun i y => by
      rw [Fintype.sum_sum_type, un]
      simp only [Tv, trE, reduceCtorEq, if_false, Sum.inr.injEq, zero_sub]
      by_cases h : ∃ x, σ x = y
      · obtain ⟨x, rfl⟩ := h
        rw [W1, sum_eq_single x (fun x' _ hx => by rw [if_neg fun h => hx (hσ h.symm)]; ring) (fun h => absurd (mem_univ _) h),
          if_pos rfl]
        ring
      · have h1 : W (i, y) = 0 := by
          simp only [W]
          rcases h2 : e y with x | x
          · exact absurd ⟨x, by simp only [σ]; rw [← h2, Equiv.symm_apply_apply]⟩ h
          · rfl
        rw [h1, sum_eq_zero fun x _ => by rw [if_neg fun h' => h ⟨x, h'.symm⟩]; ring]; rfl
    have e2 : (fun p : J × X => ∑ t, Tv σ D W t (p.1, .inl p.2)) = D := by
      funext ⟨i, x⟩
      dsimp only
      rw [Fintype.sum_sum_type, un]
      simp only [Tv, trE, reduceCtorEq, if_false, Sum.inl.injEq, sub_zero, add_zero, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
        if_true]
    rw [e2] at m2
    exact m2.weak (fun _ _ => trivial) fun _ _ => trivial
  have sg : (Lst.glue Λ).hide.Sg Ap Am := by
    refine Lst.hide_sg ?_
    have h := Lst.glue_sg Λ (Ap := fun _ p => ∀ x, p.2 = .inl x → Ap (p.1, x)) (Am := fun _ p => ∀ x, p.2 = .inl x → Am (p.1, x)) (by
      rintro (x | u)
      · intro r hr i s
        obtain ⟨h1, h2⟩ := transfer_sg N (c := (.inl x : X ⊕ K)) (c' := .inr (σ x)) (by simp) r hr i s
        constructor
        · rintro hp x' h3
          dsimp only at h3
          subst h3
          rcases h1 hp with ⟨h4, h5⟩ | ⟨h4, -⟩
          · have h4 := Sum.inl_injective h4
            subst h4; exact h5
          · exact absurd h4 Sum.inl_ne_inr
        · rintro hp x' h3
          dsimp only at h3
          subst h3
          rcases h2 hp with ⟨h4, h5⟩ | ⟨h4, -⟩
          · have h4 := Sum.inl_injective h4
            subst h4; exact h5
          · exact absurd h4 Sum.inl_ne_inr
      · exact Lst.push_sg L _ _ _ _ (Ap := fun _ => True) (Am := fun _ => True) (fun _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
          (fun i y _ x h => absurd h Sum.inr_ne_inl) fun i y _ x h => absurd h Sum.inr_ne_inl)
    exact fun r hr i x => ⟨fun hp => ((h r hr i x).1 hp).elim fun _ h => h, fun hp => ((h r hr i x).2 hp).elim fun _ h => h⟩
  -- the bounds
  have bd : (Lst.glue Λ).hide.Bd (3 * C) (fun _ => C) (fun _ => 14 * C * lX) (fun _ => M) (3 * M + C) (14 * M * lX) := by
    let υ : X ⊕ Unit → J × (X ⊕ K) → ℝ := fun t p => match t with
      | .inl x => if p.2 = .inl x ∨ p.2 = .inr (σ x) then C else 0
      | .inr _ => if p.2.isRight = true then 2 * C else 0
    let ρ : X ⊕ Unit → J → ℝ := fun t _ => match t with
      | .inl _ => C
      | .inr _ => 3 * C * (k * 2 ^ k)
    let χ : X ⊕ Unit → X ⊕ K → ℝ := fun t s => match t with
      | .inl x => if s = .inl x ∨ s = .inr (σ x) then M else 0
      | .inr _ => if s.isRight = true then 2 * M else 0
    let ν : X ⊕ Unit → ℝ := fun t => match t with
      | .inl _ => M
      | .inr _ => 3 * M * (k * 2 ^ k)
    have each : ∀ t, (Λ t).Bd (3 * C) (υ t) (ρ t) (χ t) (3 * M + C) (ν t) := by
      rintro (x | u)
      · exact (transfer_bd N (c := (.inl x : X ⊕ K)) (c' := .inr (σ x)) (by simp) (Pp := fun i => Ap (i, x))
          (Pn := fun i => Am (i, x)) (show C ≤ 3 * M + C by linarith) M0).mono (by linarith) (fun _ => le_rfl) (fun _ => le_rfl)
          (fun _ => le_rfl) le_rfl le_rfl
      · refine Lst.push_bd L _ _ _ _ g2 (by linarith) (fun i y => ?_) (fun p => ?_) (fun _ => le_rfl) (fun _ => ?_)
          (fun y => ?_) fun s => ?_
        · exact le_rfl
        · change 0 ≤ if p.2.isRight = true then 2 * C else 0
          split_ifs <;> linarith
        · change 0 ≤ 3 * C * (k * 2 ^ k)
          positivity
        · exact le_rfl
        · change 0 ≤ if s.isRight = true then 2 * M else 0
          split_ifs <;> linarith
    have un : ∀ F : Unit → ℝ, ∑ u, F u = F () := fun F => by simp
    have split : ∀ F : X ⊕ Unit → ℝ, ∑ t, F t = ∑ x, F (.inl x) + F (.inr ()) := fun F => by rw [Fintype.sum_sum_type, un]
    have one : ∀ (z : ℝ), 0 ≤ z → ∀ s : X ⊕ K, ∑ x, (if s = .inl x ∨ s = .inr (σ x) then z else 0) ≤ z := by
      intro z hz s
      refine sum_ite_one _ hz ?_
      rcases s with s | s <;> intro i j h1 h2 <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at h1 h2
      · exact h1.symm.trans h2
      · exact hσ (h1.symm.trans h2)
    have cnt : ∀ z : ℝ, 0 ≤ z → ∑ _x : X, z + 3 * z * (k * 2 ^ k) ≤ 14 * z * lX := by
      intro z hz
      rw [sum_const, card_univ, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left k3 hz
      have h2 := mul_le_mul_of_nonneg_left k2 hz
      linarith
    have gb := (Lst.glue_bd Λ (show 0 ≤ 3 * C by linarith) each).mono le_rfl (fun _ => le_rfl) (ρ' := fun _ => 14 * C * lX)
      (N' := 14 * M * lX) (fun i => by rw [split]; exact cnt C C1) (fun _ => le_rfl) le_rfl (by rw [split]; exact cnt M M0)
    refine Lst.hide_bd gb (by linarith) C1 (by linarith) (by positivity) M0 (by linarith) ?_ ?_ ?_ ?_
    · intro i x
      rw [split]
      have h1 := one C C1 (.inl x)
      change _ + (0 : ℝ) ≤ C
      rw [add_zero]; exact h1
    · intro i y
      rw [split]
      have h1 := one C C1 (.inr y)
      refine (add_le_add h1 (show _ ≤ 2 * C from le_rfl)).trans ?_
      linarith
    · intro x
      rw [split]
      have h1 := one M M0 (.inl x)
      change _ + (0 : ℝ) ≤ M
      rw [add_zero]; exact h1
    · intro y
      rw [split]
      have h1 := one M M0 (.inr y)
      refine (add_le_add h1 (show _ ≤ 2 * M from le_rfl)).trans ?_
      linarith
  have rf : (Lst.glue Λ).hide.Rf C := by
    refine Lst.hide_rf (Lst.glue_rf ?_)
    rintro (x | u)
    exacts [transfer_rf N _, Lst.push_rf g3 _ _ _ _]
  set Q := (Lst.glue Λ).hide
  have B1 : 14 * C * lX ≤ (3 * C + 14 * C + 14 * c + 5 * C + 100 * c) * lX := by
    refine mul_le_mul_of_nonneg_right ?_ lX0; linarith
  have B2 : 3 * M + C ≤ (3 * C + 14 * C + 14 * c + 5 * C + 100 * c) * lJ := by
    have h1 := mul_le_mul_of_nonneg_left l0 C1
    have h2 : 0 ≤ c * lJ := M0
    have h3 : 0 ≤ C * lJ := by positivity
    rw [hM]; linarith
  refine ⟨Q.F, Q.Y, Q.fF, Q.fY, Q.dF, Q.dY, Q.l, Q.ok, fun D hD hz => ?_, sg, fun p => ?_, fun i => (bd.row0 i).trans B1,
    fun f => (rf f).trans (by linarith), fun s => ?_, bd.card.trans ?_⟩
  · obtain ⟨S, h1, h2, h3, -⟩ := gen D hD hz
    exact ⟨S, h1, h2, h3⟩
  · obtain ⟨a | a, b | b⟩ := p
    · exact (bd.uses0 a b).trans (by linarith)
    · exact (bd.usesC _ b).trans (by linarith)
    · exact (bd.usesR a _).trans (by linarith)
    · exact (bd.usesR a _).trans (by linarith)
  · refine le_trans ?_ B2
    rcases s with s | s
    · exact (bd.col0 s).trans (by linarith)
    · exact bd.colf s
  · have e3 : (Fintype.card J : ℝ) * Fintype.card X * Real.log (2 * Fintype.card J) * Real.log (2 * Fintype.card X) = lJ * lX := by
      rw [hlJ, hlX]; ring
    rw [e3, hM]
    have h1 : 0 ≤ lJ * lX := by positivity
    have h2 := mul_nonneg c0 h1
    have h3 := mul_nonneg C1 h1
    linarith

theorem denseLists : DenseLists := stepDense Network.networks

end Groups.Lists
