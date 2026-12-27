module

public import HamBip.Long.Asym

/-!
# `TwoCycles` (Lemma 4.2) and `EdgeProb` (Lemma 4.3)
-/

@[expose] public section

namespace HamBip.LongC

open Finset Equiv
open scoped Classical

noncomputable section

section
variable {X : Type} [Fintype X] [DecidableEq X]

theorem Nn_Iv (hX : 1 ≤ Fintype.card X) (π : Perm X) : (Nn π : ℝ) = (Fintype.card X - 1).factorial * Iv π :=
  Nn_eq (Fintype.card X - 1) X (by omega) π

theorem Iv_one : Iv (1 : Perm X) = 1 := by unfold Iv; simp [F_one]

theorem fac_pos (m : ℕ) : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos

theorem Iv_nonneg (hX : 1 ≤ Fintype.card X) (π : Perm X) : 0 ≤ Iv π := by
  have h := Nn_Iv hX π
  have : 0 ≤ ((Fintype.card X - 1).factorial : ℝ) * Iv π := by rw [← h]; positivity
  exact nonneg_of_mul_nonneg_right this (fac_pos _)

theorem Iv_le_one (hX : 1 ≤ Fintype.card X) (π : Perm X) : Iv π ≤ 1 := by
  have h : Nn π ≤ Nn (1 : Perm X) := card_le_card fun σ hσ => by
    have := (mem_filter.1 hσ).2.1
    exact mem_filter.2 ⟨mem_univ _, this, by rw [one_mul]; exact this⟩
  have h : (Nn π : ℝ) ≤ Nn (1 : Perm X) := by exact_mod_cast h
  rw [Nn_Iv hX, Nn_Iv hX, Iv_one] at h
  exact le_of_mul_le_mul_left h (fac_pos _)

theorem Iv_of_odd (π : Perm X) (h : Perm.sign π = -1) : Iv π = 0 := by rw [Iv_half, h]; norm_num

/-- `Iv` depends on the cycle type only. -/
theorem Iv_congr {Y : Type} [Fintype Y] [DecidableEq Y] {π : Perm X} {τ : Perm Y} (h : π.cycleType = τ.cycleType) : Iv π = Iv τ := by
  unfold Iv
  congr 1
  funext x
  rw [F_eq, F_eq, h]

/-- If the integral is positive, it is at least `1 / (s - 1)!`. -/
theorem Iv_lower (π : Perm X) (h : 0 < Iv π) (hπ : π ≠ 1) : 1 / ((π.support.card - 1).factorial : ℝ) ≤ Iv π := by
  set ρ : Perm {x // π x ≠ x} := π.subtypePerm (p := fun x => π x ≠ x) (fun x => not_congr ⟨fun e => π.injective e, fun e => congrArg π e⟩) with hρ
  have e : Perm.ofSubtype ρ = π := Perm.ofSubtype_subtypePerm _ fun x hx => hx
  have ct : ρ.cycleType = π.cycleType := by
    conv_rhs => rw [← e, Perm.cycleType_ofSubtype]
  have cs : Fintype.card {x // π x ≠ x} = π.support.card := by rw [Fintype.card_subtype]; rfl
  have s1 : 1 ≤ π.support.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => hπ (Perm.support_eq_empty_iff.1 h))
  have n := Nn_Iv (by rw [cs]; exact s1) ρ
  rw [cs, Iv_congr ct] at n
  have pos : 0 < Nn ρ := by
    have : (0 : ℝ) < Nn ρ := by rw [n]; exact mul_pos (fac_pos _) h
    exact_mod_cast this
  have one : (1 : ℝ) ≤ Nn ρ := by exact_mod_cast pos
  rw [n] at one
  rw [div_le_iff₀ (fac_pos _), mul_comm]; exact one

theorem Iv_sub (ρ : Perm X) (p : X) (h : ρ p = p) : Iv (sub ρ p h) = Iv ρ := by unfold Iv; simp only [F_sub]

theorem card_sub (p : X) : Fintype.card {z // z ≠ p} = Fintype.card X - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The number of `σ` with `σ p = z`. -/
theorem fiber_Iv (hX : 2 ≤ Fintype.card X) (π : Perm X) {p z : X} (hz1 : z ≠ p) (hz2 : π z ≠ p) :
    (((univ.filter fun σ : Perm X => Long σ ∧ Long (π * σ)).filter fun σ => σ p = z).card : ℝ) =
      (Fintype.card X - 2).factorial * Iv (ch π p z) := by
  rw [fiber_card π hz1 hz2, Nn_Iv (by rw [card_sub]; omega), Iv_sub, card_sub]; rfl

theorem sign_ch {π : Perm X} {p z : X} (hz1 : z ≠ p) (hz2 : π z ≠ p) : Perm.sign (ch π p z) = Perm.sign π := by
  unfold ch
  rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_swap hz2.symm, Perm.sign_swap hz1.symm]
  simp

theorem Iv_ch_eq {π : Perm X} {p z : X} (hz1 : z ≠ p) (h : π p = p ∨ π z = z) : Iv (ch π p z) = Iv π := by
  rcases h with h | h
  · rw [ch_fixed h hz1]
  · refine Iv_congr ?_
    have : ch π p z = swap p z * π * (swap p z)⁻¹ := by unfold ch; rw [h, swap_inv]
    rw [this, Perm.cycleType_conj]

/-- **The integral changes little when a point is removed.** -/
theorem Iv_ratio : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (π : Perm X) (p z : X), z ≠ p → π z ≠ p →
    |Iv (ch π p z) - Iv π| * π.support.card ≤ C * Iv π := by
  refine ⟨160 + 80 * (Nat.factorial 80 : ℝ), by positivity, fun X _ _ π p z hz1 hz2 => ?_⟩
  have hX2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff.2 ⟨z, p, hz1⟩
  have hX1 : 1 ≤ Fintype.card X := by omega
  have I0 := Iv_nonneg hX1 π
  have I0' := Iv_nonneg hX1 (ch π p z)
  have C0 : (0 : ℝ) ≤ 160 + 80 * (Nat.factorial 80 : ℝ) := by positivity
  by_cases triv : π p = p ∨ π z = z
  · rw [Iv_ch_eq hz1 triv, sub_self, abs_zero, zero_mul]; exact mul_nonneg C0 I0
  push Not at triv
  obtain ⟨hp, hz⟩ := triv
  have hπ : π ≠ 1 := fun e => hp (by rw [e]; rfl)
  -- the parity
  rcases Int.units_eq_one_or (Perm.sign π) with hs | hs
  swap
  · rw [Iv_of_odd _ ((sign_ch hz1 hz2).trans hs), Iv_of_odd _ hs]; simp
  have hs' : Perm.sign (ch π p z) = 1 := (sign_ch hz1 hz2).trans hs
  set q := π.symm p with hq
  have πq : π q = p := π.apply_symm_apply p
  have qp : q ≠ p := fun e => hp (by rw [← e]; exact πq.trans e.symm)
  -- the supports
  have sup1 : (ch π p z).support ⊆ π.support := by
    intro u hu
    rw [Perm.mem_support] at hu ⊢
    by_cases a : u = p
    · rw [a]; exact hp
    by_cases b : u = z
    · rw [b]; exact hz
    by_cases c : u = q
    · rw [c, πq]; exact qp.symm
    · rwa [ch_of a b c] at hu
  have sup2 : π.support ⊆ (ch π p z).support ∪ {p, z, q} := by
    intro u hu
    rw [mem_union, Perm.mem_support]
    by_cases a : u ∈ ({p, z, q} : Finset X)
    · exact .inr a
    · refine .inl ?_
      simp only [mem_insert, mem_singleton, not_or] at a
      rw [ch_of a.1 a.2.1 a.2.2]; exact Perm.mem_support.1 hu
  have n1 := card_le_card sup1
  have n2 := (card_le_card sup2).trans (card_union_le _ _)
  have n3 : ({p, z, q} : Finset X).card ≤ 3 := card_le_three
  set s := π.support.card with hsd
  set s' := (ch π p z).support.card with hsd'
  have s1 : 1 ≤ s := card_pos.2 ⟨p, Perm.mem_support.2 hp⟩
  have s0 : (0 : ℝ) < s := by exact_mod_cast s1
  by_cases big : 80 ≤ s
  · -- large supports: the asymptotic formula
    have hs3 : 77 ≤ s' := by omega
    have ne' : ch π p z ≠ 1 := fun e => by
      have : s' = 0 := by rw [hsd', e, Perm.support_one, card_empty]
      omega
    have a1 := Iv_asym π hπ
    have a2 := Iv_asym (ch π p z) ne'
    rw [hs] at a1; rw [hs'] at a2
    rw [← hsd] at a1; rw [← hsd'] at a2
    have S : (80 : ℝ) ≤ s := by exact_mod_cast big
    have S' : (77 : ℝ) ≤ s' := by exact_mod_cast hs3
    have d1 : (s : ℝ) ≤ s' + 3 := by exact_mod_cast n2.trans (Nat.add_le_add_left n3 _)
    have d2 : (s' : ℝ) ≤ s := by exact_mod_cast n1
    have t0 : (0 : ℝ) < s' := by linarith
    norm_num at a1 a2
    set I := Iv π
    set I' := Iv (ch π p z)
    have b1 : |(s : ℝ) * I - 2| ≤ 1 := a1.trans (by rw [div_le_one s0]; linarith)
    have low : 1 ≤ (s : ℝ) * I := by linarith [(abs_le.1 b1).1]
    -- `s' (I' - I) = (s' I' - 2) - (s I - 2) + (s - s') I`
    have e : (s' : ℝ) * (I' - I) = (s' * I' - 2) - (s * I - 2) + (s - s') * I := by ring
    have b2 : |(s' : ℝ) * (I' - I)| ≤ 70 / s' + 70 / s + 3 * I := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a2 a1)) ?_)
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ s - s' by linarith), abs_of_nonneg I0]
      exact mul_le_mul_of_nonneg_right (by linarith) I0
    rw [abs_mul, abs_of_pos t0] at b2
    -- `1/s ≤ I`, `1/s' ≤ (80/77) I`
    have c1 : 70 / (s : ℝ) ≤ 70 * I := by
      rw [div_le_iff₀ s0]; linarith
    have c2 : 70 / (s' : ℝ) ≤ 73 * I := by
      rw [div_le_iff₀ t0]
      have : (s : ℝ) * I ≤ (s' + 3) * I := mul_le_mul_of_nonneg_right d1 I0
      have : 3 * I ≤ 3 / 77 * (s' * I) := by have := mul_le_mul_of_nonneg_right S' I0; linarith
      linarith
    have b3 : (s' : ℝ) * |I' - I| ≤ 146 * I := by linarith
    have b4 : (s : ℝ) * |I' - I| ≤ 160 * I := by
      have h1 : (s : ℝ) * |I' - I| ≤ (s' + 3) * |I' - I| := mul_le_mul_of_nonneg_right d1 (abs_nonneg _)
      have h2 : 3 * |I' - I| ≤ 3 / 77 * (s' * |I' - I|) := by have := mul_le_mul_of_nonneg_right S' (abs_nonneg (I' - I)); linarith
      linarith
    have : 0 ≤ 80 * (Nat.factorial 80 : ℝ) * I := by positivity
    rw [mul_comm]; linarith
  · -- small supports: a finite number of types
    push Not at big
    rcases I0.eq_or_lt with h0 | h0
    · -- no `σ` at all
      have f1 := fiber_Iv hX2 π hz1 hz2
      have f2 : (((univ.filter fun σ : Perm X => Long σ ∧ Long (π * σ)).filter fun σ => σ p = z).card : ℝ) ≤ Nn π := by
        exact_mod_cast card_le_card (filter_subset _ _)
      rw [Nn_Iv hX1, ← h0, mul_zero, f1] at f2
      have : Iv (ch π p z) ≤ 0 := nonpos_of_mul_nonpos_right f2 (fac_pos _)
      have : Iv (ch π p z) = 0 := le_antisymm this I0'
      rw [this, ← h0]; simp
    · have low := Iv_lower π h0 hπ
      have fle : ((s - 1).factorial : ℝ) ≤ Nat.factorial 80 := by exact_mod_cast Nat.factorial_le (by omega)
      have low' : 1 ≤ (Nat.factorial 80 : ℝ) * Iv π := by
        rw [div_le_iff₀ (fac_pos _)] at low
        have := mul_le_mul_of_nonneg_left fle I0
        linarith
      have d : |Iv (ch π p z) - Iv π| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Iv_le_one hX1 π, Iv_le_one hX1 (ch π p z)]
      have S : (s : ℝ) ≤ 80 := by exact_mod_cast big.le
      have := mul_le_mul d S s0.le zero_le_one
      nlinarith

end

/-! ## Bijections between two sets -/

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (ρ₁ ρ₂ : Y ≃ X)

theorem mul_trans (g : X ≃ Y) : dif ρ₁ ρ₂ * g.trans ρ₁ = g.trans ρ₂ := by
  ext x; simp [dif, Perm.mul_apply]

theorem mov_eq : mov ρ₁ ρ₂ = (dif ρ₁ ρ₂).support.card := rfl

theorem card_Clo : (Clo ρ₁ ρ₂).card = Nn (dif ρ₁ ρ₂) := by
  refine card_bij' (fun g _ => g.trans ρ₁) (fun σ _ => σ.trans ρ₁.symm) (fun g hg => ?_) (fun σ hσ => ?_) (fun g _ => ?_) fun σ _ => ?_
  · have := (mem_filter.1 hg).2
    exact mem_filter.2 ⟨mem_univ _, this.1, by rw [mul_trans]; exact this.2⟩
  · have h := (mem_filter.1 hσ).2
    have e : (σ.trans ρ₁.symm).trans ρ₁ = σ := by ext x; simp
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [e]; exact h.1
    · rw [← mul_trans ρ₁ ρ₂, e]; exact h.2
  · ext x; simp
  · ext x; simp

theorem card_Clo_edge (x : X) (y : Y) : ((Clo ρ₁ ρ₂).filter fun g => g x = y).card =
    ((univ.filter fun σ : Perm X => Long σ ∧ Long (dif ρ₁ ρ₂ * σ)).filter fun σ => σ x = ρ₁ y).card := by
  refine card_bij' (fun g _ => g.trans ρ₁) (fun σ _ => σ.trans ρ₁.symm) (fun g hg => ?_) (fun σ hσ => ?_) (fun g _ => ?_) fun σ _ => ?_
  · obtain ⟨h, e⟩ := mem_filter.1 hg
    have := (mem_filter.1 h).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, this.1, by rw [mul_trans]; exact this.2⟩, congrArg ρ₁ e⟩
  · obtain ⟨h, e'⟩ := mem_filter.1 hσ
    have h := (mem_filter.1 h).2
    have e : (σ.trans ρ₁.symm).trans ρ₁ = σ := by ext x; simp
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [e]; exact h.1
    · rw [← mul_trans ρ₁ ρ₂, e]; exact h.2
    · change ρ₁.symm (σ x) = y; rw [e', ρ₁.symm_apply_apply]
  · ext x; simp
  · ext x; simp

end

/-- **Lemma 4.2.** -/
theorem twoCycles : TwoCycles := by
  refine ⟨70, by norm_num, fun X Y _ _ _ _ ρ₁ ρ₂ hX => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have n := Nn_Iv hX (dif ρ₁ ρ₂)
    rw [Iv_of_odd _ h, mul_zero, ← card_Clo] at n
    exact card_eq_zero.1 (by exact_mod_cast n)
  · have e : dif ρ₁ ρ₂ = 1 := by rw [← h]; ext x; simp [dif]
    have n := Nn_Iv hX (dif ρ₁ ρ₂)
    rw [e, Iv_one, mul_one] at n
    have n : Nn (1 : Perm X) = (Fintype.card X - 1).factorial := by exact_mod_cast n
    rw [card_Clo, e, n]; exact Nat.mul_factorial_pred (by omega)
  · have ne : dif ρ₁ ρ₂ ≠ 1 := by
      intro e
      refine h (Equiv.ext fun y => ?_)
      have := Equiv.congr_fun e (ρ₁ y)
      simpa [dif] using this.symm
    have a := Iv_asym _ ne
    have f : (Fintype.card X : ℝ) * (Fintype.card X - 1).factorial = (Fintype.card X).factorial := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : Fintype.card X ≠ 0)
    rw [card_Clo, Nn_Iv hX, mov_eq, ← f]
    have k0 : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card X ≠ 0 by omega)
    have f0 := (fac_pos (Fintype.card X - 1)).ne'
    refine le_trans (le_of_eq ?_) a
    congr 2
    field_simp

/-- **Lemma 4.3.** -/
theorem edgeProb : EdgeProb := by
  obtain ⟨C, C0, H⟩ := Iv_ratio
  refine ⟨C, C0, fun X Y _ _ _ _ ρ₁ ρ₂ x y hX => ⟨fun h g hg e => ?_, fun h1 h2 => ?_⟩⟩
  · have hg := (mem_filter.1 hg).2
    rcases h with h | h
    · exact LongCycle.Long.apply_ne hX hg.1 x (by change ρ₁ (g x) = x; rw [e]; exact h.symm)
    · exact LongCycle.Long.apply_ne hX hg.2 x (by change ρ₂ (g x) = x; rw [e]; exact h.symm)
  · set π := dif ρ₁ ρ₂ with hπ
    have πz : π (ρ₁ y) = ρ₂ y := by simp [hπ, dif]
    have z1 : ρ₁ y ≠ x := h1.symm
    have z2 : π (ρ₁ y) ≠ x := by rw [πz]; exact h2.symm
    have f1 := fiber_Iv hX π z1 z2
    rw [← card_Clo_edge] at f1
    have f2 := Nn_Iv (by omega) π
    rw [← card_Clo] at f2
    have fac : ((Fintype.card X : ℝ) - 1) * (Fintype.card X - 2).factorial = (Fintype.card X - 1).factorial := by
      have : (Fintype.card X - 1) * (Fintype.card X - 1 - 1).factorial = (Fintype.card X - 1).factorial :=
        Nat.mul_factorial_pred (by omega)
      have h : ((Fintype.card X - 1 : ℕ) : ℝ) * ((Fintype.card X - 1 - 1).factorial : ℝ) = ((Fintype.card X - 1).factorial : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    constructor
    · intro h
      have e : Iv (ch π x (ρ₁ y)) = Iv π := Iv_ch_eq z1 (h.imp id fun h => by rw [πz, h])
      have : (((Fintype.card X - 1) * ((Clo ρ₁ ρ₂).filter fun g => g x = y).card : ℕ) : ℝ) = (Clo ρ₁ ρ₂).card := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, f1, f2, ← mul_assoc, fac, e]
      exact_mod_cast this
    · have r := H X π x (ρ₁ y) z1 z2
      rw [f1, f2, ← mul_assoc, fac, ← mul_sub, abs_mul, abs_of_pos (fac_pos _), mov_eq, mul_assoc]
      have := mul_le_mul_of_nonneg_left r (fac_pos (Fintype.card X - 1)).le
      linarith

/-- The two implications of `Steps.lean`. -/
theorem stepTwoCycles : StepTwoCycles := fun _ => twoCycles
theorem stepEdge : StepEdge := fun _ => edgeProb

end

end HamBip.LongC
