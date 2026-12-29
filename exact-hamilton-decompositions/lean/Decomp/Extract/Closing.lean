module

public import Decomp.Extract.Outcome

@[expose] public section

/-!
# Closing a family of paths (Lemma 5.11 of the article)

`closing : Closing`. The entries which would close a path are deleted, the degrees are restored (`remove_loops`), and the realization theorem
with one class gives the cycle. The energies are compared with the original sector `Z`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Extract

open Finset Function Filter Topology Realization Realization.Slicing Realization.Reduction Decomp.Sector Decomp.Thin

noncomputable section

/-- The energy of a matching. -/
lemma En_arcs {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (M : α ≃ β) (f : α ⊕ β → ℝ) :
    En (ones (arcs M)) f = ∑ x, (f (.inl x) - f (.inr (M x))) ^ 2 := by
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (M x) (fun y _ hy => ?_) (by simp)]
  · simp [ones, arcs]
  · rw [ones, if_neg (fun h => hy h.symm), zero_mul]

/-- **One class**: a sector whose loops have a small energy contains a thin perfect matching which `ψ` closes into a cycle. -/
lemma close_one {a B D : ℝ} (ha : 0 < a) (ha1 : a < 1) (hB : 1 ≤ B) (hD : 1 ≤ D) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Z : α → β → ℝ) (ψ : β ≃ α) (θ : ℝ),
      IsSector a B D D nn n Z → 0 ≤ θ → θ ≤ 1 / 3 → (∀ f g, ∑ y, Z (ψ y) y * (f (ψ y) - g y) ^ 2 ≤ θ * QW Z f g) →
      ∃ N : α ≃ β, (∀ x, Z x (N x) ≠ 0) ∧ Decomp.IsCircuit (N.trans ψ) ∧ ∀ f, En (ones (arcs N)) f ≤ C * En Z f := by
  obtain ⟨C₀, h0⟩ := realization (a / 2) (B + 1) (D + 1) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨max 1 (2 * |C₀|), le_max_left _ _, fun nn => ?_⟩
  obtain ⟨n₁, ε, -, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and (ev_ge 2 (show 0 < a / 2 by linarith)))
  refine ⟨max n₁ n₂, fun n hn α β _ _ _ _ Z ψ θ hZ θ0 θ1 hloop => ?_⟩
  obtain ⟨n3, hna⟩ := h2 n ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have hW := hZ.bisto
  have hEF : ∀ f g, ∑ x, Z x (ψ.symm x) * (f x - g (ψ.symm x)) ^ 2 ≤ θ * QW Z f g := fun f g => by
    refine le_trans (le_of_eq ?_) (hloop f g)
    rw [← Equiv.sum_comp ψ]
    simp
  obtain ⟨W', hW', loop, η, η0, -, η1, close⟩ := remove_loops hW ψ.symm θ0 θ1 hEF
  have hadm := reduced_admissible (a := a) (B := B) (D := D) (nn := nn) (n := n) ψ.symm hW hW' loop η0 η1 θ0 θ1 close hEF n3 hna (by linarith)
    (size_log hZ n1 le_rfl) (block_of_gap hZ.gap) hZ.floor hZ.dispersion
  obtain ⟨ν, hν⟩ := h1 n ((le_max_left _ _).trans hn) _ _ _ _ hadm
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero (hν.law.sum_one.trans_ne one_ne_zero)
  obtain ⟨hc, hs⟩ := hν.law.supp σ hσ
  have up : ∀ x y, W' x y ≤ 3 / 2 * Z x y := fun x y => by
    have Z0 := hW.nonneg x y
    rcases eq_or_ne y (ψ.symm x) with h | h
    · rw [h, loop]; have := hW.nonneg x (ψ.symm x); linarith
    · refine (close x y h).2.trans (mul_le_mul_of_nonneg_right (by linarith) Z0)
  refine ⟨σ.trans ψ.symm, fun x hx => ?_, ?_, fun f => ?_⟩
  · refine hs x (le_antisymm ?_ (hW'.nonneg _ _))
    have := up x (ψ.symm (σ x))
    rw [show Z x (ψ.symm (σ x)) = 0 from hx, mul_zero] at this
    exact this
  · have : (σ.trans ψ.symm).trans ψ = σ := by ext x; simp
    rw [this]; exact hc
  · have ht := hν.thin σ hσ 0 (fun x => f (.inl x)) fun x => f (.inr (ψ.symm x))
    have cls : classOf (fun _ : α => (0 : ZMod 1)) 0 = univ := filter_true_of_mem fun x _ => rfl
    rw [cls] at ht
    rw [En_arcs]
    have E0 : 0 ≤ En Z f := En_nonneg hW.nonneg f
    have h3 : ∑ x, ∑ z, W' x (ψ.symm z) * (f (.inl x) - f (.inr (ψ.symm z))) ^ 2 ≤ 3 / 2 * En Z f := by
      rw [En, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [Equiv.sum_comp ψ.symm fun y => W' x y * (f (.inl x) - f (.inr y)) ^ 2, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (up x y) (sq_nonneg _)
    have h30 : 0 ≤ ∑ x, ∑ z, W' x (ψ.symm z) * (f (.inl x) - f (.inr (ψ.symm z))) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hW'.nonneg _ _) (sq_nonneg _)
    calc _ ≤ C₀ * _ := ht
      _ ≤ |C₀| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) h30
      _ ≤ |C₀| * (3 / 2 * En Z f) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ 2 * |C₀| * En Z f := by nlinarith [mul_nonneg (abs_nonneg C₀) E0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) E0

/-- **Closing a family of paths** (Lemma 5.11 of the article). -/
theorem closing : Closing := by
  intro a B D F c ha hB hD hF hc
  set a' := min a (1 / 2) with ha'
  set B' := max B 1 with hB'
  set D' := D + F + 1 with hD'
  have a0 : 0 < a' := lt_min ha (by norm_num)
  have a1 : a' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have b1 : 1 ≤ B' := le_max_right _ _
  have d1 : 1 ≤ D' := by linarith
  obtain ⟨C, hC, h0⟩ := close_one a0 a1 b1 d1
  refine ⟨C, hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  obtain ⟨ε, -, L, ns, hs⟩ := sector_laws stepCouplings_ten a0 a1 b1 d1 nn
  set J : ℕ := ⌈(L + B' + 1) / a'⌉₊ with hJd
  have hJ : L + B' + 1 ≤ a' * J := by
    have := Nat.le_ceil ((L + B' + 1) / a')
    rw [div_le_iff₀ a0] at this
    linarith
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and ((eventually_ge_atTop (nn ⌈(D' + 1) * J⌉₊)).and
    ((eventually_ge_atTop (4 ^ (J + 1))).and (ev_exp_pow 2 c 1 (show 0 < D' + 2 by linarith)))))
  refine ⟨max n₁ (max ns n₂), fun n hn Q Ty _ _ _ ρ χ _ _ _ _ α β _ _ _ _ Y Z η ψ T free hQ hTy hY hZ η0 hYη hZη hη hcover hT => ?_⟩
  obtain ⟨n2, hnn, h4, hr⟩ := h2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n1 : 1 ≤ n := by omega
  have r1 : (1 : ℝ) < n := by exact_mod_cast n2
  have dY := fun q => (hY q).toData n1 (min_le_left a (1 / 2)) (le_max_left B 1) (show D ≤ D' by linarith) (show F ≤ D' by linarith)
  have dZ := hZ.toData n1 (min_le_left a (1 / 2)) (le_max_left B 1) (show D ≤ D' by linarith) (show F ≤ D' by linarith)
  have sz : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ] {W : γ → δ → ℝ}, IsSector a B D F nn n W →
      (Fintype.card γ : ℝ) ≤ Real.exp ((n : ℝ) ^ D') := by
    intro γ δ _ _ _ _ W hW
    refine le_trans ?_ (hW.size.trans (Real.exp_le_exp.2 (rpow_mono n1 (by linarith))))
    exact_mod_cast (by rw [Fintype.card_sum]; omega : Fintype.card γ ≤ Fintype.card (γ ⊕ δ))
  choose ν hν using fun q => hs n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) _ _ _ (dY q)
  obtain ⟨m, m1, m2, m3⟩ := good_outcome (by linarith) dY (fun q => sz (hY q)) dZ (sz hZ) n2 hnn h4 hJ hν η0 hYη hZη hT hcover (by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add hQ hTy) (Real.exp_pos _).le) ?_
    rw [← two_mul]
    exact hr.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg r1 (by norm_num)))
  obtain ⟨N, N1, N2, N3⟩ := h1 n ((le_max_left _ _).trans hn) α β Z (ψ m) (20 * (Fintype.card Ty * η))
    (hZ.mono n1 (min_le_left a (1 / 2)) (le_max_left B 1) (show D ≤ D' by linarith) (show F ≤ D' by linarith)) (by positivity) (by linarith) m3
  exact ⟨m, N, m1, fun q f => by rw [En_arcs]; exact m2 q (fun x => f (.inl x)) fun y => f (.inr y), N1, N2, N3⟩

end

end Decomp.Extract
