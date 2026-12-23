module

public import Mathlib

/-!
# Operator bounds for nonnegative finite matrices

`OpBound K c` says that the matrix `K` has `ℓ²` operator norm at most `c`.
-/

@[expose] public section

open Finset

namespace RibbonTilings

variable {α β : Type*} [Fintype α] [Fintype β]

def OpBound (K : α → β → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x : β → ℝ, ∑ a, (∑ b, K a b * x b) ^ 2 ≤ c ^ 2 * ∑ b, x b ^ 2

/-- Schur test. -/
theorem opBound_of_schur (K : α → β → ℝ) (hK : ∀ a b, 0 ≤ K a b) (φ : α → ℝ) (ψ : β → ℝ)
    (hφ : ∀ a, 0 < φ a) (hψ : ∀ b, 0 < ψ b) (c : ℝ) (hc : 0 ≤ c)
    (h1 : ∀ a, ∑ b, K a b * ψ b ≤ c * φ a) (h2 : ∀ b, ∑ a, K a b * φ a ≤ c * ψ b) :
    OpBound K c := by
  refine ⟨hc, fun x => ?_⟩
  have row : ∀ a, (∑ b, K a b * x b) ^ 2 ≤ (c * φ a) * ∑ b, K a b * x b ^ 2 / ψ b := by
    intro a
    have cs : (∑ b, K a b * x b) ^ 2 ≤ (∑ b, K a b * ψ b) * ∑ b, K a b * x b ^ 2 / ψ b := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun b _ => ?_) (fun b _ => ?_)
        (fun b _ => ?_)
      · exact mul_nonneg (hK a b) (hψ b).le
      · exact div_nonneg (mul_nonneg (hK a b) (sq_nonneg _)) (hψ b).le
      · have := (hψ b).ne'
        apply le_of_eq
        field_simp
    refine cs.trans (mul_le_mul_of_nonneg_right (h1 a) (sum_nonneg fun b _ => ?_))
    exact div_nonneg (mul_nonneg (hK a b) (sq_nonneg _)) (hψ b).le
  calc ∑ a, (∑ b, K a b * x b) ^ 2
      ≤ ∑ a, (c * φ a) * ∑ b, K a b * x b ^ 2 / ψ b := sum_le_sum fun a _ => row a
    _ = c * ∑ b, (∑ a, K a b * φ a) * (x b ^ 2 / ψ b) := by
        simp_rw [mul_sum, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
    _ ≤ c * ∑ b, (c * ψ b) * (x b ^ 2 / ψ b) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) hc
        exact mul_le_mul_of_nonneg_right (h2 b) (div_nonneg (sq_nonneg _) (hψ b).le)
    _ = c ^ 2 * ∑ b, x b ^ 2 := by
        rw [sq, mul_assoc, mul_sum univ (fun b => x b ^ 2)]
        congr 1
        exact sum_congr rfl fun b _ => by
          have := (hψ b).ne'
          field_simp

/-- A bound for a matrix is a bound for its transpose. -/
theorem OpBound.transpose {K : α → β → ℝ} {c : ℝ} (h : OpBound K c) :
    OpBound (fun b a => K a b) c := by
  refine ⟨h.1, fun y => ?_⟩
  set x : β → ℝ := fun b => ∑ a, K a b * y a with hx
  set N := ∑ b, x b ^ 2 with hN
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have e : N = ∑ a, y a * ∑ b, K a b * x b := by
    have : N = ∑ b, ∑ a, y a * (K a b * x b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sq]
      nth_rewrite 1 [hx]
      simp only
      rw [sum_mul]
      exact sum_congr rfl fun a _ => by ring
    rw [this, sum_comm]
    exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
  have cs : N ^ 2 ≤ (∑ a, y a ^ 2) * (c ^ 2 * N) := by
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq univ y _).trans ?_
    rw [← e]
    exact mul_le_mul_of_nonneg_left (h.2 x) (sum_nonneg fun _ _ => sq_nonneg _)
  show N ≤ c ^ 2 * ∑ a, y a ^ 2
  rcases hN0.lt_or_eq with hp | h0
  · exact le_of_mul_le_mul_right (by nlinarith) hp
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- **Amplification.** If tensor powers of `K ⊗ Kᵀ` embed entrywise into a matrix `P` of norm at
most `Λ`, then `‖K‖ ^ (2 k) ≤ Λ`. -/
theorem sq_le_of_embedding {γ δ : Type*} [Fintype γ] [Fintype δ] {k : ℕ}
    (K : α → β → ℝ) (hK : ∀ a b, 0 ≤ K a b) (P : γ → δ → ℝ) (hP : ∀ u v, 0 ≤ P u v)
    (Λ : ℝ) (hΛ : OpBound P Λ)
    (ι₁ : (Fin k → α × β) → γ) (ι₂ : (Fin k → β × α) → δ)
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hle : ∀ f g, ∏ m, (K (f m).1 (g m).1 * K (g m).2 (f m).2) ≤ P (ι₁ f) (ι₂ g))
    (x : β → ℝ) (hx : ∀ b, 0 ≤ x b) (u : α → ℝ) (hu : ∀ a, 0 ≤ u a) :
    ((∑ a, (∑ b, K a b * x b) ^ 2) * (∑ b, (∑ a, K a b * u a) ^ 2)) ^ k
      ≤ Λ ^ 2 * ((∑ b, x b ^ 2) * (∑ a, u a ^ 2)) ^ k := by
  classical
  set z : (Fin k → β × α) → ℝ := fun g => ∏ m, (x (g m).1 * u (g m).2) with hz
  have hz0 : ∀ g, 0 ≤ z g := fun g => prod_nonneg fun m _ => mul_nonneg (hx _) (hu _)
  set Z : δ → ℝ := Function.extend ι₂ z 0 with hZ
  -- a product of sums
  have prodsum : ∀ (F : α → β → ℝ), (∑ f : Fin k → α × β, ∏ m, F (f m).1 (f m).2)
      = (∑ a, ∑ b, F a b) ^ k := by
    intro F
    rw [← Fintype.sum_prod_type' F, ← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]
  have prodsum' : ∀ (F : β → α → ℝ), (∑ g : Fin k → β × α, ∏ m, F (g m).1 (g m).2)
      = (∑ b, ∑ a, F b a) ^ k := by
    intro F
    rw [← Fintype.sum_prod_type' F, ← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]
  have nz : ∑ v, Z v ^ 2 = ((∑ b, x b ^ 2) * (∑ a, u a ^ 2)) ^ k := by
    have h1 : ∑ v, Z v ^ 2 = ∑ g, z g ^ 2 := by
      refine (Fintype.sum_of_injective ι₂ h₂ _ _ (fun v hv => ?_) fun g => ?_).symm
      · rw [hZ, Function.extend_apply' _ _ _ (by simpa using hv)]; simp
      · rw [hZ, h₂.extend_apply]
    rw [h1, sum_mul_sum, ← prodsum' fun b a => x b ^ 2 * u a ^ 2]
    exact sum_congr rfl fun g _ => by
      rw [hz]; simp only; rw [← prod_pow]; exact prod_congr rfl fun m _ => by ring
  have low : ((∑ a, (∑ b, K a b * x b) ^ 2) * (∑ b, (∑ a, K a b * u a) ^ 2)) ^ k
      ≤ ∑ w, (∑ v, P w v * Z v) ^ 2 := by
    have key : ∀ f, (∏ m, ((∑ b, K (f m).1 b * x b) * (∑ a, K a (f m).2 * u a)))
        ≤ ∑ v, P (ι₁ f) v * Z v := by
      intro f
      have e1 : ∑ v, P (ι₁ f) v * Z v = ∑ g, P (ι₁ f) (ι₂ g) * z g := by
        refine (Fintype.sum_of_injective ι₂ h₂ _ _ (fun v hv => ?_) fun g => ?_).symm
        · rw [hZ, Function.extend_apply' _ _ _ (by simpa using hv)]; simp
        · rw [hZ, h₂.extend_apply]
      have e2 : (∏ m, ((∑ b, K (f m).1 b * x b) * (∑ a, K a (f m).2 * u a)))
          = ∑ g : Fin k → β × α,
            ∏ m, (K (f m).1 (g m).1 * x (g m).1 * (K (g m).2 (f m).2 * u (g m).2)) := by
        have h := prod_univ_sum (fun _ : Fin k => (univ : Finset (β × α)))
          fun m p => K (f m).1 p.1 * x p.1 * (K p.2 (f m).2 * u p.2)
        rw [Fintype.piFinset_univ] at h
        rw [← h]
        exact prod_congr rfl fun m _ => by
          rw [sum_mul_sum, ← Fintype.sum_prod_type']
      rw [e1, e2]
      refine sum_le_sum fun g _ => ?_
      have : (∏ m, (K (f m).1 (g m).1 * x (g m).1 * (K (g m).2 (f m).2 * u (g m).2)))
          = (∏ m, (K (f m).1 (g m).1 * K (g m).2 (f m).2)) * z g := by
        rw [hz]; simp only; rw [← prod_mul_distrib]
        exact prod_congr rfl fun m _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (hle f g) (hz0 g)
    have eq : ((∑ a, (∑ b, K a b * x b) ^ 2) * (∑ b, (∑ a, K a b * u a) ^ 2)) ^ k
        = ∑ f : Fin k → α × β,
          (∏ m, ((∑ b, K (f m).1 b * x b) * (∑ a, K a (f m).2 * u a))) ^ 2 := by
      rw [sum_mul_sum, ← prodsum fun a b => (∑ b', K a b' * x b') ^ 2 * (∑ a', K a' b * u a') ^ 2]
      exact sum_congr rfl fun f _ => by
        rw [← prod_pow]; exact prod_congr rfl fun m _ => by ring
    rw [eq]
    calc _ ≤ ∑ f, (∑ v, P (ι₁ f) v * Z v) ^ 2 := by
          refine sum_le_sum fun f _ => pow_le_pow_left₀ (prod_nonneg fun m _ => ?_) (key f) 2
          exact mul_nonneg (sum_nonneg fun b _ => mul_nonneg (hK _ _) (hx _))
            (sum_nonneg fun a _ => mul_nonneg (hK _ _) (hu _))
      _ = ∑ w ∈ univ.image ι₁, (∑ v, P w v * Z v) ^ 2 :=
          by rw [sum_image fun a _ b _ h => h₁ h]
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  exact low.trans (nz ▸ hΛ.2 Z)

/-- Conclusion of the amplification: `‖K‖ ≤ Λ ^ (1 / (2 k))`, written with `c ^ (2 k) = Λ ^ 2`. -/
theorem opBound_of_embedding {γ δ : Type*} [Fintype γ] [Fintype δ] {k : ℕ} (hk : k ≠ 0)
    (K : α → β → ℝ) (hK : ∀ a b, 0 ≤ K a b) (P : γ → δ → ℝ) (hP : ∀ u v, 0 ≤ P u v)
    (Λ : ℝ) (hΛ : OpBound P Λ)
    (ι₁ : (Fin k → α × β) → γ) (ι₂ : (Fin k → β × α) → δ)
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hle : ∀ f g, ∏ m, (K (f m).1 (g m).1 * K (g m).2 (f m).2) ≤ P (ι₁ f) (ι₂ g))
    (c : ℝ) (hc : 0 ≤ c) (hcΛ : Λ = c ^ (2 * k)) : OpBound K c := by
  refine ⟨hc, fun x => ?_⟩
  -- it suffices to treat nonnegative vectors
  suffices H : ∀ y : β → ℝ, (∀ b, 0 ≤ y b) →
      ∑ a, (∑ b, K a b * y b) ^ 2 ≤ c ^ 2 * ∑ b, y b ^ 2 by
    refine le_trans (sum_le_sum fun a _ => ?_) ((H (fun b => |x b|) fun b => abs_nonneg _).trans_eq
      (by simp only [sq_abs]))
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans_eq ?_) 2
    exact sum_congr rfl fun b _ => by rw [abs_mul, abs_of_nonneg (hK a b)]
  intro y hy
  set u : α → ℝ := fun a => ∑ b, K a b * y b with hu
  have hu0 : ∀ a, 0 ≤ u a := fun a => sum_nonneg fun b _ => mul_nonneg (hK _ _) (hy _)
  set A := ∑ b, y b ^ 2 with hA
  set B := ∑ a, u a ^ 2 with hB
  set C := ∑ b, (∑ a, K a b * u a) ^ 2 with hC
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  show B ≤ c ^ 2 * A
  rcases hB0.lt_or_eq with hBp | h0
  swap
  · rw [← h0]; positivity
  have main : (B * C) ^ k ≤ Λ ^ 2 * (A * B) ^ k :=
    sq_le_of_embedding K hK P hP Λ hΛ ι₁ ι₂ h₁ h₂ hle y hy u hu0
  have cs : B ^ 2 ≤ A * C := by
    have e : B = ∑ b, y b * ∑ a, K a b * u a := by
      have : B = ∑ a, ∑ b, y b * (K a b * u a) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sq]
        nth_rewrite 1 [hu]
        simp only
        rw [sum_mul]
        exact sum_congr rfl fun b _ => by ring
      rw [this, sum_comm]
      exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
    rw [e]
    exact sum_mul_sq_le_sq_mul_sq univ y _
  have hAp : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at cs; nlinarith
  have step : (B ^ 2) ^ k * B ^ k ≤ ((c ^ 2 * A) ^ 2) ^ k * B ^ k := by
    have h1 : (B ^ 2) ^ k * B ^ k ≤ A ^ k * (B * C) ^ k := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      nlinarith [mul_le_mul_of_nonneg_right cs hB0]
    refine h1.trans ((mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_)
    rw [hcΛ, mul_pow A B, ← pow_mul c (2 * k) 2, ← pow_mul (c ^ 2 * A) 2 k, mul_pow (c ^ 2) A,
      ← pow_mul c 2 (2 * k)]
    have e1 : 2 * k * 2 = 2 * (2 * k) := by ring
    have e2 : A ^ (2 * k) = A ^ k * A ^ k := by rw [two_mul, pow_add]
    rw [e1, e2]; ring
  have h2 : (B ^ 2) ^ k ≤ ((c ^ 2 * A) ^ 2) ^ k := le_of_mul_le_mul_right step (by positivity)
  have h3 : B ^ 2 ≤ (c ^ 2 * A) ^ 2 := le_of_pow_le_pow_left₀ hk (by positivity) h2
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3

end RibbonTilings
