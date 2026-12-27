module

public import HamBip.Dec.Sign

/-!
# The direct coincidences

`tail`: for a uniform bijection `σ : X → Y`, the number of points of `A` whose image is in `B` exceeds `|A| |B| / |X|` by `Δ` with
probability at most `exp (-Δ² / (4 n))`.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open scoped Classical

noncomputable section

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (B : Finset Y)

/-- The bijections which send `T` into `B`. -/
def gd (T : Finset X) : Finset (X ≃ Y) := univ.filter fun σ => ∀ x ∈ T, σ x ∈ B

/-- One more point. -/
theorem gd_insert {T : Finset X} {x : X} (hx : x ∉ T) : (gd B (insert x T)).card * Fintype.card Y ≤ (gd B T).card * B.card := by
  rw [← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.trans (swap (q.1 x) q.2), q.1 x)) (fun q hq => ?_) ?_
  · obtain ⟨h1, _⟩ := mem_product.1 (mem_coe.1 hq)
    have h1 := (mem_filter.1 h1).2
    refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun t ht => ?_⟩, h1 x (mem_insert_self _ _)⟩)
    change swap (q.1 x) q.2 (q.1 t) ∈ B
    have ne : q.1 t ≠ q.1 x := fun e => hx (q.1.injective e ▸ ht)
    by_cases h2 : q.1 t = q.2
    · rw [h2, swap_apply_right]; exact h1 x (mem_insert_self _ _)
    · rw [swap_apply_of_ne_of_ne ne h2]; exact h1 t (mem_insert_of_mem ht)
  · rintro ⟨σ, b⟩ _ ⟨σ', b'⟩ _ e
    have e1 : σ.trans (swap (σ x) b) = σ'.trans (swap (σ' x) b') := congrArg Prod.fst e
    have e2 : σ x = σ' x := congrArg Prod.snd e
    have e3 : b = b' := by
      have := Equiv.congr_fun e1 x
      change swap (σ x) b (σ x) = swap (σ' x) b' (σ' x) at this
      rwa [swap_apply_left, swap_apply_left] at this
    subst e3
    refine Prod.ext (Equiv.ext fun t => ?_) rfl
    have := Equiv.congr_fun e1 t
    change swap (σ x) b (σ t) = swap (σ' x) b (σ' t) at this
    rw [e2] at this
    exact (swap (σ' x) b).injective this

theorem gd_le (hY : 0 < Fintype.card Y) (T : Finset X) :
    ((gd B T).card : ℝ) ≤ ((B.card : ℝ) / Fintype.card Y) ^ T.card * Fintype.card (X ≃ Y) := by
  have k0 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  induction T using Finset.induction_on with
  | empty => rw [card_empty, pow_zero, one_mul]; exact_mod_cast card_le_univ _
  | insert x T hx ih =>
    have h : ((gd B (insert x T)).card : ℝ) * Fintype.card Y ≤ (gd B T).card * B.card := by exact_mod_cast gd_insert B hx
    rw [card_insert_of_notMem hx, pow_succ]
    have h1 : ((gd B (insert x T)).card : ℝ) ≤ (gd B T).card * (B.card / Fintype.card Y) := by
      rw [← mul_div_assoc, le_div_iff₀ k0]; exact h
    refine h1.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans (le_of_eq (by ring)))

/-- The exponential moment. -/
theorem mgf (hY : 0 < Fintype.card Y) (A : Finset X) {z : ℝ} (hz : 0 ≤ z) :
    ∑ σ : X ≃ Y, (1 + z) ^ (A.filter fun x => σ x ∈ B).card ≤ (1 + z * (B.card / Fintype.card Y)) ^ A.card * Fintype.card (X ≃ Y) := by
  have e1 : ∀ σ : X ≃ Y, (1 + z) ^ (A.filter fun x => σ x ∈ B).card = ∑ T ∈ A.powerset, if ∀ x ∈ T, σ x ∈ B then z ^ T.card else 0 := by
    intro σ
    have h := Finset.prod_one_add (s := A.filter fun x => σ x ∈ B) (f := fun _ : X => z)
    simp only [prod_const] at h
    rw [h, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    rw [mem_powerset, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨fun x hx => (mem_filter.1 (h hx)).1, fun x hx => (mem_filter.1 (h hx)).2⟩,
      fun h x hx => mem_filter.2 ⟨h.1 hx, h.2 x hx⟩⟩
  have e2 : (1 + z * (B.card / Fintype.card Y : ℝ)) ^ A.card = ∑ T ∈ A.powerset, (z * (B.card / Fintype.card Y : ℝ)) ^ T.card := by
    have h := Finset.prod_one_add (s := A) (f := fun _ : X => z * (B.card / Fintype.card Y : ℝ))
    simp only [prod_const] at h
    exact h
  rw [sum_congr rfl fun σ _ => e1 σ, sum_comm, e2, sum_mul]
  refine sum_le_sum fun T _ => ?_
  have e3 : ∑ σ : X ≃ Y, (if ∀ x ∈ T, σ x ∈ B then z ^ T.card else 0) = z ^ T.card * (gd B T).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [e3, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (gd_le B hY T) (by positivity)

/-- **The upper tail.** -/
theorem tail (hY : 0 < Fintype.card Y) (A : Finset X) {μ Δ N : ℝ} (hN : 0 < N) (hμ : (A.card : ℝ) * B.card ≤ μ * Fintype.card Y)
    (hμ0 : 0 ≤ μ) (hΔ : 0 ≤ Δ) (hs : μ + Δ ≤ N) :
    ((univ.filter fun σ : X ≃ Y => μ + Δ ≤ (A.filter fun x => σ x ∈ B).card).card : ℝ) ≤
      Real.exp (-(Δ ^ 2 / (4 * N))) * Fintype.card (X ≃ Y) := by
  have k0 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  set z : ℝ := Δ / (2 * N) with hz
  have z0 : 0 ≤ z := by positivity
  have z1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; linarith
  set F : ℝ := (Fintype.card (X ≃ Y) : ℝ) with hF
  have F0 : 0 ≤ F := Nat.cast_nonneg _
  -- `1 + z ≥ exp (z - z²)`
  have low : Real.exp (z - z ^ 2) ≤ 1 + z := by
    have h1 : 1 - (z - z ^ 2) ≤ Real.exp (-(z - z ^ 2)) := by have := Real.add_one_le_exp (-(z - z ^ 2)); linarith
    have h2 : 0 < 1 - (z - z ^ 2) := by nlinarith
    have h3 : Real.exp (z - z ^ 2) * Real.exp (-(z - z ^ 2)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (z - z ^ 2) * (1 - (z - z ^ 2)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h3.le
    have h5 : 1 ≤ (1 + z) * (1 - (z - z ^ 2)) := by nlinarith [pow_nonneg z0 3]
    exact le_of_mul_le_mul_right (h4.trans h5) h2
  have m1 : ((univ.filter fun σ : X ≃ Y => μ + Δ ≤ (A.filter fun x => σ x ∈ B).card).card : ℝ) * Real.exp ((μ + Δ) * (z - z ^ 2)) ≤
      ∑ σ : X ≃ Y, (1 + z) ^ (A.filter fun x => σ x ∈ B).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => by positivity)
    have h := (mem_filter.1 hσ).2
    have h0 : 0 ≤ z - z ^ 2 := by nlinarith
    calc Real.exp ((μ + Δ) * (z - z ^ 2)) ≤ Real.exp ((A.filter fun x => σ x ∈ B).card * (z - z ^ 2)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h h0)
      _ = Real.exp (z - z ^ 2) ^ (A.filter fun x => σ x ∈ B).card := by rw [← Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le low _
  have m2 : (1 + z * (B.card / Fintype.card Y : ℝ)) ^ A.card ≤ Real.exp (z * μ) := by
    have h1 : 1 + z * (B.card / Fintype.card Y : ℝ) ≤ Real.exp (z * (B.card / Fintype.card Y : ℝ)) := by
      have := Real.add_one_le_exp (z * (B.card / Fintype.card Y : ℝ)); linarith
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (A.card : ℝ) * (B.card / Fintype.card Y) ≤ μ := by rw [← mul_div_assoc, div_le_iff₀ k0]; exact hμ
    calc (A.card : ℝ) * (z * (B.card / Fintype.card Y)) = z * (A.card * (B.card / Fintype.card Y)) := by ring
      _ ≤ z * μ := mul_le_mul_of_nonneg_left this z0
  have m3 := m1.trans ((mgf B hY A z0).trans (mul_le_mul_of_nonneg_right m2 F0))
  have ex : z * μ - (μ + Δ) * (z - z ^ 2) ≤ -(Δ ^ 2 / (4 * N)) := by
    have h1 : (μ + Δ) * z ^ 2 ≤ N * z ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg z)
    have h2 : N * z ^ 2 = Δ ^ 2 / (4 * N) := by rw [hz]; field_simp; ring
    have h3 : Δ * z = 2 * (Δ ^ 2 / (4 * N)) := by rw [hz]; field_simp; ring
    linarith [show z * μ - (μ + Δ) * (z - z ^ 2) = (μ + Δ) * z ^ 2 - Δ * z by ring]
  have pos := Real.exp_pos ((μ + Δ) * (z - z ^ 2))
  refine le_of_mul_le_mul_right (m3.trans ?_) pos
  calc Real.exp (z * μ) * F = Real.exp (z * μ - (μ + Δ) * (z - z ^ 2)) * F * Real.exp ((μ + Δ) * (z - z ^ 2)) := by
        rw [Real.exp_sub]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ex) F0) pos.le

end

end

end HamBip.Dec
