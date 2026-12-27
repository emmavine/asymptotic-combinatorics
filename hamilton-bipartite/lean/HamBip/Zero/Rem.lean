module

public import HamBip.Zero.Count
public import HamBip.LongCycle

/-!
# Sums over the Hamiltonian pairs, by traces

`ham_sum_le`: `|∑ ∏ A(c, q₁ c) ∏ M(c, q₂ c)| ≤ (4 α μ)^n` over the Hamiltonian pairs, if `‖A‖ ≤ α` and `‖M‖ ≤ μ`. A Hamiltonian pair is a
cyclic permutation of the `2 n` vertices which changes the side; the sum over all the orders of the vertices is bounded by
inclusion-exclusion (`HamiltonDecompositions.norm_sum_perm`).
-/

@[expose] public section

namespace HamBip.Zero

open Finset Equiv Matrix
open HamiltonDecompositions (norm_sum_perm)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

/-! ## Long cycles and orders of the vertices -/

theorem long_conj {N : ℕ} {σ τ : Perm (Fin N)} (h : Long τ) : Long (σ * τ * σ⁻¹) := fun x y => by
  rw [Perm.sameCycle_conj]; exact h _ _

theorem long_add (m : ℕ) : Long (Equiv.addRight (1 : Fin (m + 1))) := by
  have key : ∀ k : ℕ, k < m + 1 → ((Equiv.addRight (1 : Fin (m + 1)) ^ k) 0).val = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, Equiv.coe_addRight, Fin.val_add, ih (by omega), Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
  have h0 : ∀ x : Fin (m + 1), (Equiv.addRight (1 : Fin (m + 1))).SameCycle 0 x := fun x => by
    refine ⟨(x.val : ℤ), ?_⟩
    rw [zpow_natCast]; exact Fin.ext (key x.val x.isLt)
  exact fun x y => (h0 x).symm.trans (h0 y)

theorem long_cycleType {N : ℕ} (hN : 2 ≤ N) {θ : Perm (Fin N)} (h : Long θ) : θ.cycleType = {N} := by
  have ne : ∀ x, θ x ≠ x := fun x => LongCycle.Long.apply_ne (by rw [Fintype.card_fin]; exact hN) h x
  have sup : θ.support = univ := eq_univ_iff_forall.2 fun x => Perm.mem_support.2 (ne x)
  have cyc : θ.IsCycle := ⟨⟨0, by omega⟩, ne _, fun y _ => h _ y⟩
  rw [cyc.cycleType, sup, card_univ, Fintype.card_fin]

/-- **The sum over the long cycles.** -/
theorem long_sum_le {N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    ‖∑ θ ∈ (univ : Finset (Perm (Fin N))).filter Long, ∏ v, A v (θ v)‖ ≤ (2 * a) ^ N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  set c := Equiv.addRight (1 : Fin (m + 1)) with hc
  have h := norm_sum_perm m A a ha
  have e1 : ∀ σ : Perm (Fin (m + 1)), ∏ i, A (σ i) (σ (i + 1)) = ∏ v, A v ((σ * c * σ⁻¹) v) := by
    intro σ
    rw [← Equiv.prod_comp σ fun v => A v ((σ * c * σ⁻¹) v)]
    refine prod_congr rfl fun i _ => ?_
    simp [hc, Perm.mul_apply]
  have fib : ∀ θ ∈ (univ : Finset (Perm (Fin (m + 1)))).filter Long, (univ.filter fun σ : Perm (Fin (m + 1)) => σ * c * σ⁻¹ = θ).card = m + 1 := by
    intro θ hθ
    have hθ := (mem_filter.1 hθ).2
    -- one conjugation
    obtain ⟨σ₀, h0⟩ : ∃ σ : Perm (Fin (m + 1)), σ * c * σ⁻¹ = θ := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
        exact ⟨1, Equiv.ext fun x => Subsingleton.elim _ _⟩
      · have : IsConj c θ := by
          rw [Perm.isConj_iff_cycleType_eq, long_cycleType (by omega) (long_add m), long_cycleType (by omega) hθ]
        exact isConj_iff.1 this
    refine Eq.trans ?_ (Fintype.card_fin (m + 1))
    rw [← card_univ]
    refine card_bij (fun σ _ => σ 0) (fun σ _ => mem_univ _) (fun σ hσ σ' hσ' e => ?_) fun v _ => ?_
    · have hσ := (mem_filter.1 hσ).2
      have hσ' := (mem_filter.1 hσ').2
      have pw : ∀ (ρ : Perm (Fin (m + 1))), ρ * c * ρ⁻¹ = θ → ∀ k : ℕ, ρ ((c ^ k) 0) = (θ ^ k) (ρ 0) := by
        intro ρ hρ k
        have : θ ^ k = ρ * c ^ k * ρ⁻¹ := by rw [← hρ, conj_pow]
        rw [this]; simp [Perm.mul_apply]
      refine Equiv.ext fun x => ?_
      obtain ⟨k, hk⟩ := (long_add m 0 x).exists_nat_pow_eq
      rw [← hk, ← hc, pw σ hσ k, pw σ' hσ' k, e]
    · refine ⟨σ₀ * Equiv.addRight (σ₀⁻¹ v), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · have com : Equiv.addRight (σ₀⁻¹ v) * c = c * Equiv.addRight (σ₀⁻¹ v) := Equiv.ext fun x => by
          simp [hc, Perm.mul_apply, add_right_comm]
        rw [_root_.mul_inv_rev, ← h0]
        calc σ₀ * Equiv.addRight (σ₀⁻¹ v) * c * ((Equiv.addRight (σ₀⁻¹ v))⁻¹ * σ₀⁻¹) =
            σ₀ * (Equiv.addRight (σ₀⁻¹ v) * c) * (Equiv.addRight (σ₀⁻¹ v))⁻¹ * σ₀⁻¹ := by group
          _ = σ₀ * c * σ₀⁻¹ := by rw [com]; group
      · simp [Perm.mul_apply]
  have e2 : ∑ σ : Perm (Fin (m + 1)), ∏ i, A (σ i) (σ (i + 1)) =
      ((m + 1 : ℕ) : ℂ) * ∑ θ ∈ (univ : Finset (Perm (Fin (m + 1)))).filter Long, ∏ v, A v (θ v) := by
    rw [sum_congr rfl fun σ _ => e1 σ, ← sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Perm (Fin (m + 1)))).filter Long)
      (g := fun σ => σ * c * σ⁻¹) (fun σ _ => mem_filter.2 ⟨mem_univ _, long_conj (long_add m)⟩), mul_sum]
    refine sum_congr rfl fun θ hθ => ?_
    rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, fib θ hθ, nsmul_eq_mul]
  rw [e2, norm_mul, Complex.norm_natCast] at h
  have m0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ m0
  refine h.trans (le_of_eq ?_)
  push_cast; ring

/-! ## A Hamiltonian pair as a long cycle -/

variable {n : ℕ}

/-- `lft c ↦ rgt (f c)`, `rgt s ↦ lft (g s)`. -/
def alt (f g : Fin n → Fin n) (v : Fin (n + n)) : Fin (n + n) := Fin.addCases (fun c => rgt (f c)) (fun s => lft (g s)) v

@[simp] theorem alt_l (f g : Fin n → Fin n) (c : Fin n) : alt f g (lft c) = rgt (f c) := by simp [alt, lft]
@[simp] theorem alt_r (f g : Fin n → Fin n) (s : Fin n) : alt f g (rgt s) = lft (g s) := by
  unfold alt; exact Fin.addCases_right _

/-- The cyclic permutation. -/
def th (q : Pr n) : Perm (Fin (n + n)) where
  toFun := alt q.1 q.2.symm
  invFun := alt q.2 q.1.symm
  left_inv v := by induction v using side_cases <;> simp
  right_inv v := by induction v using side_cases <;> simp

@[simp] theorem th_l (q : Pr n) (c : Fin n) : th q (lft c) = rgt (q.1 c) := alt_l _ _ _
@[simp] theorem th_r (q : Pr n) (s : Fin n) : th q (rgt s) = lft (q.2.symm s) := alt_r _ _ _

theorem th_long (q : Pr n) (h : IsHam q.1 q.2) : Long (th q) := by
  have sq : ∀ (i : ℕ) (c : Fin n), ((th q) ^ (2 * i)) (lft c) = lft (((q.1⁻¹ * q.2)⁻¹ ^ i) c) := by
    intro i
    induction i with
    | zero => intro c; rfl
    | succ i ih =>
      intro c
      have e : (q.1⁻¹ * q.2)⁻¹ = q.2⁻¹ * q.1 := by group
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, pow_two, Perm.mul_apply, th_l, th_r, ih, pow_succ, Perm.mul_apply, e]
      rfl
  have ll : ∀ c d, (th q).SameCycle (lft c) (lft d) := by
    intro c d
    obtain ⟨i, hi⟩ := (Perm.sameCycle_inv.2 (h c d)).exists_nat_pow_eq
    exact ⟨((2 * i : ℕ) : ℤ), by rw [zpow_natCast, sq, hi]⟩
  have lr : ∀ c s, (th q).SameCycle (lft c) (rgt s) := by
    intro c s
    have := (Perm.sameCycle_apply_right (f := th q)).2 (ll c (q.1.symm s))
    rwa [th_l, q.1.apply_symm_apply] at this
  intro x y
  rcases side x with ⟨c, rfl⟩ | ⟨s, rfl⟩ <;> rcases side y with ⟨d, rfl⟩ | ⟨t, rfl⟩
  · exact ll c d
  · exact lr c t
  · exact (lr d s).symm
  · exact (lr (q.1.symm s) s).symm.trans (lr _ t)

theorem ham_of_long (q : Pr n) (h : Long (th q)) : IsHam q.1 q.2 := by
  intro c d
  have key : ∀ i : ℕ, (∃ x, ((th q) ^ i) (lft c) = lft x ∧ (q.1⁻¹ * q.2).SameCycle c x) ∨
      ∃ x, ((th q) ^ i) (lft c) = rgt (q.1 x) ∧ (q.1⁻¹ * q.2).SameCycle c x := by
    intro i
    induction i with
    | zero => exact .inl ⟨c, rfl, Perm.SameCycle.refl _ _⟩
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with ⟨x, e, hx⟩ | ⟨x, e, hx⟩
      · exact .inr ⟨x, by rw [e, th_l], hx⟩
      · refine .inl ⟨q.2.symm (q.1 x), by rw [e, th_r], ?_⟩
        rw [← Perm.sameCycle_apply_right]
        have : (q.1⁻¹ * q.2) (q.2.symm (q.1 x)) = x := by
          rw [Perm.mul_apply, q.2.apply_symm_apply]; exact q.1.symm_apply_apply x
        rw [this]; exact hx
  obtain ⟨i, hi⟩ := (h (lft c) (lft d)).exists_nat_pow_eq
  rcases key i with ⟨x, e, hx⟩ | ⟨x, e, _⟩
  · rw [hi] at e; rw [lft_inj e]; exact hx
  · rw [hi] at e; exact absurd e (lft_ne_rgt _ _)

/-- The matrix on the `2 n` vertices: `A` from the columns to the symbols, `M` transposed from the symbols to the columns. -/
def Bl2 (A M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (fromBlocks 0 A Mᵀ 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section Bl2
variable (A M : Matrix (Fin n) (Fin n) ℂ) (c d s t : Fin n)
theorem sl : finSumFinEquiv.symm (lft c : Fin (n + n)) = Sum.inl c := finSumFinEquiv_symm_apply_castAdd c
theorem sr : finSumFinEquiv.symm (rgt s : Fin (n + n)) = Sum.inr s := finSumFinEquiv_symm_apply_natAdd s
@[simp] theorem Bl2_ll : Bl2 A M (lft c) (lft d) = 0 := by simp [Bl2, sl]
@[simp] theorem Bl2_lr : Bl2 A M (lft c) (rgt s) = A c s := by simp [Bl2, sl, sr]
@[simp] theorem Bl2_rl : Bl2 A M (rgt s) (lft c) = M c s := by simp [Bl2, sl, sr]
@[simp] theorem Bl2_rr : Bl2 A M (rgt s) (rgt t) = 0 := by simp [Bl2, sr]
end Bl2

theorem prod_sides (f : Fin (n + n) → ℂ) : ∏ v, f v = (∏ c, f (lft c)) * ∏ s, f (rgt s) := Fin.prod_univ_add f

theorem ham_sum_eq (A M : Matrix (Fin n) (Fin n) ℂ) : ∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, M c (q.2 c) =
    ∑ θ ∈ (univ : Finset (Perm (Fin (n + n)))).filter Long, ∏ v, Bl2 A M v (θ v) := by
  have val : ∀ q : Pr n, ∏ v, Bl2 A M v (th q v) = (∏ c, A c (q.1 c)) * ∏ c, M c (q.2 c) := by
    intro q
    rw [prod_sides]
    simp only [th_l, th_r, Bl2_lr, Bl2_rl]
    congr 1
    rw [← Equiv.prod_comp q.2 fun s => M (q.2.symm s) s]
    exact prod_congr rfl fun c _ => by rw [q.2.symm_apply_apply]
  refine sum_of_injOn th (fun q _ q' _ e => ?_) (fun q hq => ?_) (fun θ hθ no => ?_) fun q _ => (val q).symm
  · have h1 : ∀ c, q.1 c = q'.1 c := fun c => rgt_inj (by rw [← th_l, ← th_l, e])
    have h2 : ∀ s, q.2.symm s = q'.2.symm s := fun s => lft_inj (by rw [← th_r, ← th_r, e])
    refine Prod.ext (Equiv.ext h1) ?_
    rw [← q.2.symm_symm, ← q'.2.symm_symm, Equiv.ext h2]
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, th_long q (mem_filter.1 (mem_coe.1 hq)).2⟩)
  · -- a cycle which does not change the side
    by_contra ne
    have ne := prod_ne_zero_iff.1 ne
    have a1 : ∀ c, ∃ s, θ (lft c) = rgt s := fun c => by
      rcases side (θ (lft c)) with ⟨d, h⟩ | h
      · exact absurd (by rw [h, Bl2_ll]) (ne (lft c) (mem_univ _))
      · exact h
    have a2 : ∀ s, ∃ c, θ (rgt s) = lft c := fun s => by
      rcases side (θ (rgt s)) with h | ⟨d, h⟩
      · exact h
      · exact absurd (by rw [h, Bl2_rr]) (ne (rgt s) (mem_univ _))
    choose f hf using a1
    choose g hg using a2
    have fi : Function.Injective f := fun x y h => lft_inj (θ.injective (by rw [hf, hf, h]))
    have gi : Function.Injective g := fun x y h => rgt_inj (θ.injective (by rw [hg, hg, h]))
    let q : Pr n := (Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi), (Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)).symm)
    have e : th q = θ := Equiv.ext fun v => by
      rcases side v with ⟨c, rfl⟩ | ⟨s, rfl⟩
      · rw [th_l, hf]; rfl
      · rw [th_r, hg]; rfl
    refine no ⟨q, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ham_of_long q ?_⟩), e⟩
    rw [e]; exact (mem_filter.1 hθ).2

theorem norm_Bl2 {A M : Matrix (Fin n) (Fin n) ℂ} {b : ℝ} (hA : ‖A‖ ≤ b) (hM : ‖M‖ ≤ b) : ‖Bl2 A M‖ ≤ b := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans hA
  refine HamiltonDecompositions.norm_le_of_mulVec _ b0 fun x => ?_
  have split : ∀ f : Fin (n + n) → ℝ, ∑ v, f v = (∑ c, f (lft c)) + ∑ s, f (rgt s) := fun f => Fin.sum_univ_add f
  have splitC : ∀ f : Fin (n + n) → ℂ, ∑ v, f v = (∑ c, f (lft c)) + ∑ s, f (rgt s) := fun f => Fin.sum_univ_add f
  have e0 : ∀ c, (Bl2 A M *ᵥ x) (lft c) = (A *ᵥ fun s => x (rgt s)) c := fun c => by
    simp only [mulVec, dotProduct, splitC, Bl2_ll, Bl2_lr, zero_mul, sum_const_zero, zero_add]
  have e1 : ∀ s, (Bl2 A M *ᵥ x) (rgt s) = (Mᵀ *ᵥ fun c => x (lft c)) s := fun s => by
    simp only [mulVec, dotProduct, splitC, Bl2_rl, Bl2_rr, zero_mul, sum_const_zero, add_zero, transpose_apply]
  rw [split, split fun v => ‖x v‖ ^ 2]
  simp only [e0, e1]
  have h1 := HamiltonDecompositions.sum_sq_mulVec A fun s => x (rgt s)
  have h2 := sum_sq_transpose M fun c => x (lft c)
  have s1 : (0 : ℝ) ≤ ∑ s, ‖x (rgt s)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : (0 : ℝ) ≤ ∑ c, ‖x (lft c)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have q1 : ‖A‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have q2 : ‖M‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have r1 := h1.trans (mul_le_mul_of_nonneg_right q1 s1)
  have r2 := h2.trans (mul_le_mul_of_nonneg_right q2 s2)
  calc _ ≤ b ^ 2 * ∑ s, ‖x (rgt s)‖ ^ 2 + b ^ 2 * ∑ c, ‖x (lft c)‖ ^ 2 := add_le_add r1 r2
    _ = _ := by ring

/-- **The sum over the Hamiltonian pairs.** -/
theorem ham_sum_le (hn : 1 ≤ n) {A M : Matrix (Fin n) (Fin n) ℂ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hA : ‖A‖ ≤ α) (hM : ‖M‖ ≤ μ) :
    ‖∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, M c (q.2 c)‖ ≤ (4 * α * μ) ^ n := by
  set l : ℝ := √(μ / α) with hl
  have l0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have lc : (l : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
  set b : ℝ := √(α * μ) with hb
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have lb : l * α = b := by
    rw [hl, hb, ← Real.sqrt_sq hα.le, ← Real.sqrt_mul (by positivity)]
    congr 1; rw [Real.sqrt_sq hα.le]; field_simp
  have lb' : l⁻¹ * μ = b := by
    rw [inv_mul_eq_iff_eq_mul₀ l0.ne', ← lb]
    have : l * l = μ / α := Real.mul_self_sqrt (by positivity)
    rw [← mul_assoc, this]; field_simp
  have e : ∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, M c (q.2 c) =
      ∑ q ∈ hp n, (∏ c, ((l : ℂ) • A) c (q.1 c)) * ∏ c, ((l : ℂ)⁻¹ • M) c (q.2 c) := by
    refine sum_congr rfl fun q _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have : (l : ℂ) ^ n * (l : ℂ)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ lc, one_pow]
    linear_combination (-(∏ c, A c (q.1 c)) * ∏ c, M c (q.2 c)) * this
  have nA : ‖(l : ℂ) • A‖ ≤ b := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le, ← lb]
    exact mul_le_mul_of_nonneg_left hA l0.le
  have nM : ‖(l : ℂ)⁻¹ • M‖ ≤ b := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg l0.le, ← lb']
    exact mul_le_mul_of_nonneg_left hM (inv_nonneg.2 l0.le)
  rw [e, ham_sum_eq]
  refine (long_sum_le (by omega) _ (norm_Bl2 nA nM)).trans (le_of_eq ?_)
  have : (2 * b) ^ 2 = 4 * α * μ := by rw [mul_pow, hb, Real.sq_sqrt (by positivity)]; ring
  rw [← two_mul, pow_mul, this]

end

end HamBip.Zero
