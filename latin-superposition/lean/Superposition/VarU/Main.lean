module

public import Superposition.Conc.Zeta
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The variance for a fixed `U` is close to its mean

`pairsH = ∑ (w - 1)² - n⁴ + n³`. One exchange of two rows changes the sum of squares by `4 ⟨M, E⟩ + O(n³)`, where
`M = B T'` has the square norm `tr T'³` and `E` is the change of the incidence matrix `B`. The sum over the exchanges of
`⟨M, E⟩²` is controlled by Bessel's inequality, and the Poincaré inequality gives the concentration.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- Centred number of agreements. -/
noncomputable def cw (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (p q : Fin n × Fin n) : ℝ :=
  (co (tg a b U p) (tg a b U q) : ℝ) - 1

/-- The sum of squares. -/
noncomputable def ssq (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℝ := ∑ p, ∑ q, cw a b U p q ^ 2

theorem cw_symm (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (p q : Fin n × Fin n) : cw a b U p q = cw a b U q p := by
  unfold cw; rw [co_comm]

theorem cw_row {b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (a : Fin n → Perm (Fin n)) (U : Perm (Fin n))
    (p : Fin n × Fin n) : ∑ q, cw a b U p q = 0 := by
  unfold cw
  rw [sum_sub_distrib, sum_co hb a U, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem pairsH_eq {b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (a : Fin n → Perm (Fin n))
    (U : Perm (Fin n)) : pairsH a b U = ssq a b U + ((n : ℝ) ^ 3 - (n : ℝ) ^ 4) := by
  have cP : ((univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h : ∀ p, ∑ q, (if p = q then (0 : ℝ) else (co (tg a b U p) (tg a b U q) : ℝ) * (co (tg a b U p) (tg a b U q) - 1)) =
      ∑ q, cw a b U p q ^ 2 - n * (n - 1) := by
    intro p
    have e : ∀ q, (if p = q then (0 : ℝ) else (co (tg a b U p) (tg a b U q) : ℝ) * (co (tg a b U p) (tg a b U q) - 1)) =
        cw a b U p q ^ 2 + cw a b U p q - if p = q then (n : ℝ) * (n - 1) else 0 := by
      intro q
      unfold cw
      split_ifs with pq
      · subst pq; rw [co_self]; ring
      · ring
    simp only [e, sum_sub_distrib, sum_add_distrib, cw_row hb a U p, sum_ite_eq, mem_univ, if_true]; ring
  unfold pairsH ssq
  simp only [h, sum_sub_distrib, sum_const, nsmul_eq_mul, cP]; ring

/-- `M = B T'`. -/
noncomputable def MM (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (y v : Fin n) (q : Fin n × Fin n) : ℝ :=
  ∑ p, if tg a b U p y = v then cw a b U p q else 0

theorem MM_norm {b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (a : Fin n → Perm (Fin n))
    (U : Perm (Fin n)) : ∑ y, ∑ v, ∑ q, MM a b U y v q ^ 2 = tr3 a b U := by
  have e : ∀ y v q, MM a b U y v q ^ 2 = ∑ p, ∑ r, (if tg a b U p y = v then (if tg a b U r y = v then (1 : ℝ) else 0) else 0) *
      (cw a b U p q * cw a b U r q) := by
    intro y v q
    unfold MM
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  have one : ∀ p r : Fin n × Fin n, ∑ y, ∑ v, (if tg a b U p y = v then (if tg a b U r y = v then (1 : ℝ) else 0) else 0) =
      cw a b U p r + 1 := by
    intro p r
    have : ∀ y, ∑ v, (if tg a b U p y = v then (if tg a b U r y = v then (1 : ℝ) else 0) else 0) =
        if tg a b U p y = tg a b U r y then 1 else 0 := by
      intro y
      rw [sum_ite_eq, if_pos (mem_univ _)]; exact if_congr eq_comm rfl rfl
    simp only [this]
    rw [sum_boole]; unfold cw co; ring
  have sw : ∑ y, ∑ v, ∑ q, MM a b U y v q ^ 2 = ∑ q, ∑ p, ∑ r, (cw a b U p r + 1) * (cw a b U p q * cw a b U r q) := by
    simp only [e, ← one, sum_mul]
    have s1 : ∀ y, ∑ v, ∑ q, ∑ p, ∑ r, (if tg a b U p y = v then (if tg a b U r y = v then (1 : ℝ) else 0) else 0) *
        (cw a b U p q * cw a b U r q) = ∑ q, ∑ p, ∑ r, ∑ v,
          (if tg a b U p y = v then (if tg a b U r y = v then (1 : ℝ) else 0) else 0) * (cw a b U p q * cw a b U r q) := by
      intro y
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_comm
    simp only [s1]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_comm
  rw [sw]
  have two : ∀ q, ∑ p, ∑ r, (cw a b U p r + 1) * (cw a b U p q * cw a b U r q) =
      ∑ p, ∑ r, cw a b U p r * (cw a b U p q * cw a b U r q) := by
    intro q
    have z : ∑ p, ∑ r, cw a b U p q * cw a b U r q = 0 := by
      rw [← sum_mul_sum]
      have : ∑ p, cw a b U p q = 0 := by simp only [cw_symm a b U _ q]; exact cw_row hb a U q
      rw [this, zero_mul]
    simp only [add_mul, one_mul, sum_add_distrib, z, add_zero]
  simp only [two]
  unfold tr3
  change _ = ∑ p, ∑ q, ∑ r, cw a b U p q * cw a b U q r * cw a b U r p
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  rw [cw_symm a b U p q]; ring

/-- The part of `M` which one row sees. -/
noncomputable def GG (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (x u : Fin n) : ℝ :=
  ∑ q : Fin n × Fin n, MM a b U (a q.1 x) (b q.2 u) q

/-- **Bessel.** -/
theorem GG_norm {b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (a : Fin n → Perm (Fin n))
    (U : Perm (Fin n)) : ∑ x, ∑ u, GG a b U x u ^ 2 ≤ (n : ℝ) ^ 2 * tr3 a b U := by
  have h : ∀ x u, GG a b U x u ^ 2 ≤ (n : ℝ) ^ 2 * ∑ q : Fin n × Fin n, MM a b U (a q.1 x) (b q.2 u) q ^ 2 := by
    intro x u
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n × Fin n))) (f := fun q => MM a b U (a q.1 x) (b q.2 u) q)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at this
    unfold GG
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  refine (sum_le_sum fun x _ => sum_le_sum fun u _ => h x u).trans (le_of_eq ?_)
  simp only [← mul_sum]
  congr 1
  rw [← MM_norm hb a U]
  have s1 : ∑ x, ∑ u, ∑ q : Fin n × Fin n, MM a b U (a q.1 x) (b q.2 u) q ^ 2 =
      ∑ q : Fin n × Fin n, ∑ x, ∑ u, MM a b U (a q.1 x) (b q.2 u) q ^ 2 := by
    have : ∀ x, ∑ u, ∑ q : Fin n × Fin n, MM a b U (a q.1 x) (b q.2 u) q ^ 2 =
        ∑ q : Fin n × Fin n, ∑ u, MM a b U (a q.1 x) (b q.2 u) q ^ 2 := fun x => sum_comm
    simp only [this]; exact sum_comm
  have s2 : ∑ y, ∑ v, ∑ q, MM a b U y v q ^ 2 = ∑ q, ∑ y, ∑ v, MM a b U y v q ^ 2 := by
    have : ∀ y, ∑ v, ∑ q, MM a b U y v q ^ 2 = ∑ q, ∑ v, MM a b U y v q ^ 2 := fun y => sum_comm
    simp only [this]; exact sum_comm
  rw [s1, s2]
  refine sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp (a q.1) fun y => ∑ v, MM a b U y v q ^ 2]
  exact sum_congr rfl fun x _ => Equiv.sum_comp (b q.2) fun v => MM a b U (a q.1 x) v q ^ 2

/-! ## One exchange of two rows -/

/-- The change of the incidence matrix. -/
noncomputable def EE (a b : Fin n → Perm (Fin n)) (U U' : Perm (Fin n)) (y v : Fin n) (p : Fin n × Fin n) : ℝ :=
  (if tg a b U' p y = v then 1 else 0) - if tg a b U p y = v then 1 else 0

/-- The change of the agreements. -/
theorem co_change (a b : Fin n → Perm (Fin n)) (U U' : Perm (Fin n)) (p q : Fin n × Fin n) :
    cw a b U' p q - cw a b U p q = ∑ y, ∑ v, ((if tg a b U p y = v then 1 else 0) * EE a b U U' y v q +
      EE a b U U' y v p * (if tg a b U q y = v then 1 else 0) + EE a b U U' y v p * EE a b U U' y v q) := by
  have e : ∀ W : Perm (Fin n), cw a b W p q + 1 =
      ∑ y, ∑ v, (if tg a b W p y = v then (1 : ℝ) else 0) * if tg a b W q y = v then 1 else 0 := by
    intro W
    have : ∀ y, ∑ v, (if tg a b W p y = v then (1 : ℝ) else 0) * (if tg a b W q y = v then 1 else 0) =
        if tg a b W p y = tg a b W q y then 1 else 0 := by
      intro y
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq, if_pos (mem_univ _)]; exact if_congr eq_comm rfl rfl
    simp only [this]
    rw [sum_boole]; unfold cw co; ring
  have : cw a b U' p q - cw a b U p q = (cw a b U' p q + 1) - (cw a b U p q + 1) := by ring
  rw [this, e, e, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold EE; ring

section
variable {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
  (U : Perm (Fin n)) (x₁ x₂ : Fin n)

theorem EE_abs (y v : Fin n) (p : Fin n × Fin n) : |EE a b U (U * swap x₁ x₂) y v p| ≤ 1 := by
  unfold EE; split_ifs <;> norm_num

theorem EE_zero {y v : Fin n} {p : Fin n × Fin n} (h1 : (a p.1)⁻¹ y ≠ x₁) (h2 : (a p.1)⁻¹ y ≠ x₂) :
    EE a b U (U * swap x₁ x₂) y v p = 0 := by
  have : tg a b (U * swap x₁ x₂) p y = tg a b U p y := by
    unfold tg; simp only [Perm.mul_apply]; rw [swap_apply_of_ne_of_ne h1 h2]
  unfold EE; rw [this]; ring

include ha hb in
/-- At most four pairs change at a cell. -/
theorem EE_row (y v : Fin n) : ∑ p, |EE a b U (U * swap x₁ x₂) y v p| ≤ 4 := by
  classical
  set U' := U * swap x₁ x₂ with hU'
  -- the possible pairs: the first symbol comes from the row, the second one from the cell
  set A : Finset (Fin n × Fin n) := {((par a y)⁻¹ x₁, mate a b U y v ((par a y)⁻¹ x₁)),
    ((par a y)⁻¹ x₂, mate a b U y v ((par a y)⁻¹ x₂)), ((par a y)⁻¹ x₁, mate a b U' y v ((par a y)⁻¹ x₁)),
    ((par a y)⁻¹ x₂, mate a b U' y v ((par a y)⁻¹ x₂))} with hA
  have cA : A.card ≤ 4 := card_le_four
  have out : ∀ p ∉ A, |EE a b U U' y v p| = 0 := by
    rintro ⟨c, i⟩ hp
    rw [abs_eq_zero]
    have row : ∀ x, (a c)⁻¹ y = x → c = (par a y)⁻¹ x := by
      intro x h
      rw [eq_comm, Perm.inv_eq_iff_eq, ← h]; exact (par_apply ha y c).symm
    by_cases h1 : (a c)⁻¹ y = x₁ ∨ (a c)⁻¹ y = x₂
    · have n1 : ¬tg a b U (c, i) y = v := by
        intro h
        have := (tg_eq_iff ha hb U y v c i).1 h
        refine hp ?_
        rw [hA]
        rcases h1 with h1 | h1
        · rw [this, row _ h1]; simp
        · rw [this, row _ h1]; simp
      have n2 : ¬tg a b U' (c, i) y = v := by
        intro h
        have := (tg_eq_iff ha hb U' y v c i).1 h
        refine hp ?_
        rw [hA]
        rcases h1 with h1 | h1
        · rw [this, row _ h1]; simp
        · rw [this, row _ h1]; simp
      unfold EE; rw [if_neg n1, if_neg n2]; ring
    · push Not at h1
      exact EE_zero U x₁ x₂ h1.1 h1.2
  rw [← sum_subset (subset_univ A) fun p _ hp => out p hp]
  refine (sum_le_sum fun p _ => EE_abs U x₁ x₂ y v p).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast cA

/-- The first order term. -/
theorem first_order : ∑ q, ∑ y, ∑ v, EE a b U (U * swap x₁ x₂) y v q * MM a b U y v q =
    GG a b U x₁ (U x₂) + GG a b U x₂ (U x₁) - GG a b U x₁ (U x₁) - GG a b U x₂ (U x₂) := by
  set U' := U * swap x₁ x₂ with hU'
  have e : ∀ q : Fin n × Fin n, ∑ y, ∑ v, EE a b U U' y v q * MM a b U y v q =
      ∑ x, (MM a b U (a q.1 x) (b q.2 (U' x)) q - MM a b U (a q.1 x) (b q.2 (U x)) q) := by
    intro q
    rw [← Equiv.sum_comp (a q.1)]
    refine sum_congr rfl fun x _ => ?_
    have t : ∀ W : Perm (Fin n), tg a b W q (a q.1 x) = b q.2 (W x) := by
      intro W; unfold tg; simp only [Perm.mul_apply]
      rw [show (a q.1)⁻¹ (a q.1 x) = x from symm_apply_apply _ _]
    unfold EE
    simp only [t, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
    rw [sum_ite_eq, if_pos (mem_univ _), sum_ite_eq, if_pos (mem_univ _)]
  simp only [e]
  rw [sum_comm]
  have g : ∀ x u, ∑ q : Fin n × Fin n, MM a b U (a q.1 x) (b q.2 u) q = GG a b U x u := fun x u => rfl
  simp only [sum_sub_distrib, g]
  by_cases h : x₁ = x₂
  · subst h
    have : U' = U := by rw [hU', swap_self]; rfl
    rw [this]; ring
  have split : ∀ f : Fin n → ℝ, ∑ x, f x = f x₁ + f x₂ + ∑ x ∈ (univ.erase x₁).erase x₂, f x := by
    intro f
    rw [← add_sum_erase _ _ (mem_univ x₁), ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm h, mem_univ x₂⟩), add_assoc]
  rw [split fun x => GG a b U x (U' x), split fun x => GG a b U x (U x)]
  have rest : ∑ x ∈ (univ.erase x₁).erase x₂, GG a b U x (U' x) = ∑ x ∈ (univ.erase x₁).erase x₂, GG a b U x (U x) := by
    refine sum_congr rfl fun x hx => ?_
    have h2 := (mem_erase.1 hx).1
    have h1 := (mem_erase.1 (mem_erase.1 hx).2).1
    rw [hU', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have u1 : U' x₁ = U x₂ := by rw [hU', Perm.mul_apply, swap_apply_left]
  have u2 : U' x₂ = U x₁ := by rw [hU', Perm.mul_apply, swap_apply_right]
  rw [rest, u1, u2]; ring
end

end Superposition
