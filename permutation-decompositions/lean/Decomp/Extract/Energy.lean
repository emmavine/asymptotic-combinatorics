module

public import ArcMarginals.Realization.Reduction.Energy

@[expose] public section

/-!
# Sparse energies of a random matching, with partial injections
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Extract

open Finset Matrix Realization Realization.Slicing Realization.Reduction

variable {α β ρ χ : Type} [Fintype α] [Fintype β] [Fintype ρ] [Fintype χ]
  [DecidableEq α] [DecidableEq β] [DecidableEq ρ] [DecidableEq χ]

lemma sum_comp_le_on {γ δ : Type} [DecidableEq δ] [Fintype δ] (s : Finset γ) (p : γ → δ) (hp : ∀ u ∈ s, ∀ u' ∈ s, p u = p u' → u = u')
    (F : δ → ℝ) (hF : ∀ x, 0 ≤ F x) : ∑ u ∈ s, F (p u) ≤ ∑ x, F x := by
  rw [← sum_image (s := s) (f := F) (g := p) fun x hx y hy h => hp x hx y hy h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x

set_option maxHeartbeats 1000000 in
/-- **Sparse energies**: `energy_fail` of ArcMarginals, where the maps `p, q` are only injective on the entries with a positive coefficient. The
proof is the one of the library; only the part of the fast functions changes. -/
theorem energy_fail_on {W : α → β → ℝ} (hW : Bistochastic₂ W) {a B D εn L : ℝ} {nn : ℕ → ℕ} {n J : ℕ}
    (hD : 0 ≤ D) (hgap : HasBlockGap W univ univ ((n : ℝ) ^ (-B)))
    (hdisp : Dispersed a D 1 nn n W) (hsize : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ D))
    (hcard : Fintype.card β = Fintype.card α)
    (hn : 2 ≤ n) (hnn : nn ⌈(D + 1) * J⌉₊ ≤ n) (h4 : 4 ^ (J + 1) ≤ n) (hJ : L + B + 1 ≤ a * J)
    {V : ρ → χ → ℝ} {ν : (ρ ≃ χ) → ℝ} (hν : SectorLaw D εn L n V ν)
    (p : ρ → χ → α) (q : ρ → χ → β) (c : ρ → χ → ℝ) {κ : ℝ} (hκ : 0 < κ) (c0 : ∀ u v, 0 ≤ c u v)
    (cκ : ∀ u v, c u v ≤ κ)
    (hsum : ∀ F : α → β → ℝ, (∀ x y, 0 ≤ F x y) →
      ∑ u, ∑ v, V u v * (c u v * F (p u v) (q u v)) ≤ κ * ∑ x, ∑ y, W x y * F x y)
    (hinj : ∀ h : ρ ≃ χ, (∀ u u', c u (h u) ≠ 0 → c u' (h u') ≠ 0 → p u (h u) = p u' (h u') → u = u') ∧
      ∀ u u', c u (h u) ≠ 0 → c u' (h u') ≠ 0 → q u (h u) = q u' (h u') → u = u') :
    prob ν (fun h => ¬ ∀ f g, ∑ u, c u (h u) * (f (p u (h u)) - g (q u (h u))) ^ 2 ≤ 20 * κ * QW W f g)
      ≤ Real.exp (-(n : ℝ) ^ (D + 2)) := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set l : ℝ := (n : ℝ) ^ (-B) with hl
  have l0 : 0 < l := Real.rpow_pos_of_pos hn0 _
  have hgap' : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h := by
    intro h
    obtain ⟨m, hm⟩ := hgap (fun x => h (Sum.inl x)) (fun y => h (Sum.inr y))
    exact ⟨m, by rw [Q1_elim, Fintype.sum_sum_type]; exact hm⟩
  obtain ⟨E⟩ := exists_basis W
  obtain ⟨w, wslow, wQ, wrep⟩ := E.basis_Q hW (β' := 1 / 2) (by norm_num) l0 hgap'
  obtain ⟨d, e, hcardI⟩ : ∃ d : ℕ, ∃ _ : {i : α ⊕ β // (1 / 2 : ℝ) ≤ |E.lam i|} ≃ Fin d,
      d ≤ Fintype.card (α ⊕ β) :=
    ⟨_, Fintype.equivFin _, Fintype.card_subtype_le _⟩
  -- the dimension
  have hdim : (d : ℝ) ≤ Real.exp ((n : ℝ) ^ (D + 1)) := by
    have h1 := hcardI
    rw [Fintype.card_sum, hcard] at h1
    have h2 : (d : ℝ) ≤ 2 * Real.exp ((n : ℝ) ^ D) := by
      have : (d : ℝ) ≤ (Fintype.card α : ℝ) + Fintype.card α := by exact_mod_cast h1
      linarith
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow hn1 hD
    have h6 : 1 + (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := by
      rw [Real.rpow_add hn0, Real.rpow_one]
      have := mul_le_mul_of_nonneg_left hnR (show 0 ≤ (n : ℝ) ^ D by positivity)
      linarith
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 h6
  -- the vectors
  set z : α → β → Fin d → ℝ := fun x y j => w (e.symm j) (Sum.inl x) - w (e.symm j) (Sum.inr y) with hz
  have zdot : ∀ (x : α) (y : β) (t : Fin d → ℝ), z x y ⬝ᵥ t =
      (fun s => ∑ i, t (e i) * w i s) (Sum.inl x) - (fun s => ∑ i, t (e i) * w i s) (Sum.inr y) := by
    intro x y t
    simp only [dotProduct, hz, ← sum_sub_distrib]
    refine (Equiv.sum_comp e _).symm.trans (sum_congr rfl fun i _ => ?_)
    rw [Equiv.symm_apply_apply]; ring
  have tsq : ∀ t : Fin d → ℝ, ∑ i, t (e i) ^ 2 = ∑ j, t j ^ 2 := fun t => Equiv.sum_comp e (fun j => t j ^ 2)
  have zsmall : ∀ (x : α) (y : β), ∑ j, z x y j ^ 2 ≤ (n : ℝ) ^ (-L) := by
    intro x y
    set S := ∑ j, z x y j ^ 2 with hS
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    set φ : α ⊕ β → ℝ := fun s => ∑ i, z x y (e i) * w i s with hφ
    have hzz : φ (Sum.inl x) - φ (Sum.inr y) = S := by
      rw [hS]
      refine (zdot x y (z x y)).symm.trans (sum_congr rfl fun j _ => (sq _).symm)
    have h1 : (φ (Sum.inl x) - φ (Sum.inr y)) ^ 2 ≤
        4 * ((n : ℝ) ^ (-a)) ^ J * ((1 / 2 : ℝ)⁻¹ ^ J) ^ 2 / l * Q1 W φ :=
      small_point hW (β' := 1 / 2) (e := ((n : ℝ) ^ (-a)) ^ J) (by norm_num) (by norm_num) l0 hgap'
        (by positivity) (fun u v => entry_small hW hD hdisp hn hnn u v) (wslow fun i => z x y (e i))
        (Sum.inl x) (Sum.inr y)
    rw [show ((1 / 2 : ℝ)⁻¹ ^ J) ^ 2 = 4 ^ J by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h1
    set K : ℝ := 4 * ((n : ℝ) ^ (-a)) ^ J * 4 ^ J / l with hK
    have K0 : 0 ≤ K := by positivity
    have h2 : S ^ 2 ≤ K * S := by
      rw [← hzz]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ K0)
      rw [hzz]
      exact (wQ fun i => z x y (e i)).trans_eq (tsq _)
    have h3 : S ≤ K := by
      rcases S0.eq_or_lt with h | h
      · rw [← h]; exact K0
      · rw [sq] at h2; exact le_of_mul_le_mul_right h2 h
    refine h3.trans ?_
    have h4' : (4 : ℝ) ^ (J + 1) ≤ n := by exact_mod_cast h4
    have e1 : K = 4 ^ (J + 1) * (((n : ℝ) ^ (-a)) ^ J * (n : ℝ) ^ B) := by
      rw [hK, hl, Real.rpow_neg hn0.le B, div_inv_eq_mul, pow_succ]; ring
    have e2 : ((n : ℝ) ^ (-a)) ^ J * (n : ℝ) ^ B = (n : ℝ) ^ (-a * J + B) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-a)), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    rw [e1, e2]
    refine (mul_le_mul_of_nonneg_right h4' (by positivity)).trans ?_
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- the forms
  set A : ρ → χ → Matrix (Fin d) (Fin d) ℝ := fun u v =>
    (c u v / κ) • vecMulVec (z (p u v) (q u v)) (z (p u v) (q u v)) with hA
  have hc1 : ∀ u v, 0 ≤ c u v / κ ∧ c u v / κ ≤ 1 := fun u v =>
    ⟨div_nonneg (c0 u v) hκ.le, (div_le_one hκ).2 (cκ u v)⟩
  have Aquad : ∀ u v (t : Fin d → ℝ), t ⬝ᵥ (A u v *ᵥ t) = c u v / κ * (z (p u v) (q u v) ⬝ᵥ t) ^ 2 :=
    fun u v t => quad_smul_vec _ _ _
  have Aherm : ∀ u v, (A u v).IsHermitian := fun u v => herm_smul_vec _ _
  have oneherm : ∀ r : ℝ, (r • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := fun r => by
    rw [smul_one_eq_diagonal]; exact isHermitian_diagonal _
  have A1 : ∀ u v, (A u v).PosSemidef ∧ ((n : ℝ) ^ (-L) • 1 - A u v).PosSemidef := by
    intro u v
    constructor
    · have h := psd_of_quad (Aherm u v) isHermitian_zero fun t => by
        rw [zero_mulVec, dotProduct_zero, Aquad]
        exact mul_nonneg (hc1 u v).1 (sq_nonneg _)
      rwa [sub_zero] at h
    · refine psd_of_quad (oneherm _) (Aherm u v) fun t => ?_
      rw [Aquad, quad_one]
      refine (mul_le_of_le_one_left (sq_nonneg _) (hc1 u v).2).trans ?_
      refine (sum_mul_sq_le_sq_mul_sq univ (z (p u v) (q u v)) t).trans ?_
      exact mul_le_mul_of_nonneg_right (zsmall _ _) (sum_nonneg fun _ _ => sq_nonneg _)
  have A2 : (1 - ∑ u, ∑ v, V u v • A u v).PosSemidef := by
    refine psd_of_quad isHermitian_one (herm_sum _ _ fun u _ => herm_sum _ _ fun v _ => ?_) fun t => ?_
    · exact (show IsHermitian (V u v • A u v) from
        Matrix.IsHermitian.ext fun i j => by
          have := (Aherm u v).apply i j
          simp only [star_trivial] at this
          simp [this])
    set φ : α ⊕ β → ℝ := fun s => ∑ i, t (e i) * w i s with hφ
    have h1 : t ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ t) = ∑ j, t j ^ 2 := by
      have h := quad_one (1 : ℝ) t
      rwa [one_smul, one_mul] at h
    have h2 : t ⬝ᵥ ((∑ u, ∑ v, V u v • A u v) *ᵥ t) =
        (∑ u, ∑ v, V u v * (c u v * (φ (Sum.inl (p u v)) - φ (Sum.inr (q u v))) ^ 2)) / κ := by
      rw [quad_sum, sum_div]
      refine sum_congr rfl fun u _ => ?_
      rw [quad_sum, sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Aquad, zdot]
      simp only [hφ]; ring
    rw [h1, h2, div_le_iff₀ hκ, mul_comm]
    refine (hsum (fun x y => (φ (Sum.inl x) - φ (Sum.inr y)) ^ 2) fun _ _ => sq_nonneg _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have h3 := Q1_elim W φ
    unfold QW at h3
    exact h3.symm.le.trans ((wQ fun i => t (e i)).trans_eq (tsq _))
  -- conclusion
  refine le_trans ?_ (hν.conc d hdim A A1 A2)
  unfold prob
  refine sum_le_sum fun h _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  rotate_left
  · exact hν.nonneg h
  · exact le_rfl
  exfalso
  apply h1
  intro f g
  have good : (((10 : ℝ) • 1 - ∑ u, A u (h u))).PosSemidef := not_not.1 h2
  -- slow functions
  have slow : ∀ s ∈ slowSpace (placeWalk W) (1 / 2),
      ∑ u, c u (h u) * (s (Sum.inl (p u (h u))) - s (Sum.inr (q u (h u)))) ^ 2 ≤ 10 * κ * Q1 W s := by
    intro s hs
    obtain ⟨dv, hdv, hrep⟩ := wrep s hs
    set t : Fin d → ℝ := fun j => dv (e.symm j) with ht
    have te : ∀ i, t (e i) = dv i := fun i => by simp [ht]
    have h3 := quad_nonneg_of_psd good t
    rw [sub_mulVec, dotProduct_sub, quad_one, quad_sum, ← tsq t] at h3
    simp only [Aquad, zdot, te] at h3
    rw [hdv] at h3
    have h5 : ∑ u, c u (h u) / κ * (s (Sum.inl (p u (h u))) - s (Sum.inr (q u (h u)))) ^ 2
        = (∑ u, c u (h u) * (s (Sum.inl (p u (h u))) - s (Sum.inr (q u (h u)))) ^ 2) / κ := by
      rw [sum_div]; exact sum_congr rfl fun u _ => by ring
    simp only [← hrep] at h3
    rw [h5, sub_nonneg, div_le_iff₀ hκ] at h3
    linarith
  -- decomposition
  set φ : α ⊕ β → ℝ := Sum.elim f g with hφ
  set y : α ⊕ β → ℝ := star E.U *ᵥ φ with hy
  have hUy : E.U *ᵥ y = φ := by rw [hy, mulVec_mulVec, E.right, one_mulVec]
  obtain ⟨s, r, hsr, hs, hQ, hr⟩ := fast_part hW E y
  rw [hUy] at hsr hQ
  have fast : ∑ u, c u (h u) * (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 ≤ 4 * κ * Q1 W r := by
    set s := univ.filter fun u => c u (h u) ≠ 0 with hsd
    have h1 : ∀ u ∈ s, c u (h u) * (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 ≤
        2 * κ * (r (Sum.inl (p u (h u))) ^ 2 + r (Sum.inr (q u (h u))) ^ 2) := by
      intro u _
      have h2 : (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 ≤
          2 * (r (Sum.inl (p u (h u))) ^ 2 + r (Sum.inr (q u (h u))) ^ 2) := by
        nlinarith [sq_nonneg (r (Sum.inl (p u (h u))) + r (Sum.inr (q u (h u))))]
      refine (mul_le_mul (cκ u (h u)) h2 (sq_nonneg _) hκ.le).trans_eq (by ring)
    have e0 : ∑ u, c u (h u) * (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 =
        ∑ u ∈ s, c u (h u) * (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 := by
      refine (sum_subset (subset_univ _) fun u _ hu => ?_).symm
      have : c u (h u) = 0 := by
        by_contra c0
        exact hu (mem_filter.2 ⟨mem_univ _, c0⟩)
      rw [this, zero_mul]
    rw [e0]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib]
    have i1 := sum_comp_le_on s (fun u => p u (h u)) (fun u hu u' hu' => (hinj h).1 u u' (mem_filter.1 hu).2 (mem_filter.1 hu').2)
      (fun x => r (Sum.inl x) ^ 2) fun _ => sq_nonneg _
    have i2 := sum_comp_le_on s (fun u => q u (h u)) (fun u hu u' hu' => (hinj h).2 u u' (mem_filter.1 hu).2 (mem_filter.1 hu').2)
      (fun x => r (Sum.inr x) ^ 2) fun _ => sq_nonneg _
    have hr' := hr
    rw [Fintype.sum_sum_type] at hr'
    have := mul_le_mul_of_nonneg_left ((add_le_add i1 i2).trans hr') (show 0 ≤ 2 * κ by linarith)
    linarith
  have eQ : QW W f g = Q1 W φ := by rw [Q1_elim]; rfl
  have split : ∀ u, c u (h u) * (f (p u (h u)) - g (q u (h u))) ^ 2 ≤
      2 * (c u (h u) * (s (Sum.inl (p u (h u))) - s (Sum.inr (q u (h u)))) ^ 2) +
      2 * (c u (h u) * (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2) := by
    intro u
    have e1 : f (p u (h u)) - g (q u (h u)) = (s (Sum.inl (p u (h u))) - s (Sum.inr (q u (h u)))) +
        (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) := by
      have a1 := congrFun hsr (Sum.inl (p u (h u)))
      have a2 := congrFun hsr (Sum.inr (q u (h u)))
      simp only [hφ, Sum.elim_inl, Sum.elim_inr, Pi.add_apply] at a1 a2
      rw [a1, a2]; ring
    rw [e1]
    have := mul_nonneg (c0 u (h u)) (sq_nonneg ((s (Sum.inl (p u (h u))) - s (Sum.inr (q u (h u)))) -
      (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u))))))
    nlinarith
  refine (sum_le_sum fun u _ => split u).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, eQ, ← hQ]
  have Qs := Q1_nonneg hW s
  have Qr := Q1_nonneg hW r
  have := slow s hs
  have := mul_nonneg hκ.le Qr
  linarith

end Decomp.Extract
