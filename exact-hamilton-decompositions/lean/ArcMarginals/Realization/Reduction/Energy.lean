module

public import ArcMarginals.Realization.Reduction.Sector
public import ArcMarginals.Realization.SlicingEstimates.Energy

@[expose] public section

/-!
# Sparse energies of a random matching are dominated by the energy of the block
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Reduction

open Finset Matrix Realization.Slicing

variable {α β ρ χ : Type} [Fintype α] [Fintype β] [Fintype ρ] [Fintype χ]
  [DecidableEq α] [DecidableEq β] [DecidableEq ρ] [DecidableEq χ]

/-- `E_W(f,g)`. -/
noncomputable def QW (W : α → β → ℝ) (f : α → ℝ) (g : β → ℝ) : ℝ := ∑ x, ∑ y, W x y * (f x - g y) ^ 2

lemma Q1_elim (W : α → β → ℝ) (φ : α ⊕ β → ℝ) :
    Q1 W φ = QW W (fun x => φ (Sum.inl x)) (fun y => φ (Sum.inr y)) := by
  have hr : ∑ y, ∑ x, W x y * (φ (Sum.inr y) - φ (Sum.inl x)) ^ 2
      = ∑ x, ∑ y, W x y * (φ (Sum.inl x) - φ (Sum.inr y)) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [Q1_eq]
  unfold QW
  simp only [Fintype.sum_sum_type, placeWalk, symW_ll, symW_lr, symW_rl, symW_rr, zero_mul,
    sum_const_zero, zero_add, add_zero]
  rw [hr]; ring

lemma fast_part {W : α → β → ℝ} (hW : Bistochastic₂ W) (E : Basis W) (a : α ⊕ β → ℝ) :
    ∃ s f : α ⊕ β → ℝ, E.U *ᵥ a = s + f ∧ s ∈ slowSpace (placeWalk W) (1 / 2) ∧
      Q1 W s + Q1 W f = Q1 W (E.U *ᵥ a) ∧ ∑ x, f x ^ 2 ≤ 2 * Q1 W f := by
  set a1 : α ⊕ β → ℝ := fun i => if (1 / 2 : ℝ) ≤ |E.lam i| then a i else 0 with ha1
  set a2 : α ⊕ β → ℝ := fun i => if (1 / 2 : ℝ) ≤ |E.lam i| then 0 else a i with ha2
  have hsum : a = a1 + a2 := by
    funext i; simp only [ha1, ha2, Pi.add_apply]; split_ifs <;> simp
  refine ⟨E.U *ᵥ a1, E.U *ᵥ a2, ?_, ?_, ?_, ?_⟩
  · rw [← mulVec_add, ← hsum]
  · exact E.mem_of_coords _ _ fun i hi => by simp [ha1, show ¬ (2⁻¹ : ℝ) ≤ |E.lam i| by simpa using hi]
  · rw [E.quad hW, E.quad hW, E.quad hW, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [ha1, ha2]; split_ifs <;> ring
  · rw [E.norm, E.quad hW, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [ha2]
    split_ifs with c
    · simp
    · have h1 : E.lam i < 1 / 2 := lt_of_le_of_lt (le_abs_self _) (not_le.1 c)
      nlinarith [sq_nonneg (a i)]

lemma sum_comp_le_of_injective {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq δ] (p : γ → δ)
    (hp : Function.Injective p) (F : δ → ℝ) (hF : ∀ x, 0 ≤ F x) : ∑ u, F (p u) ≤ ∑ x, F x := by
  rw [← sum_image (s := univ) (f := F) (g := p) fun x _ y _ h => hp h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x

/-- The entries of `P^J` for a dispersed block. -/
lemma entry_small {W : α → β → ℝ} (hW : Bistochastic₂ W) {a D : ℝ} {nn : ℕ → ℕ} {n J : ℕ} (hD : 0 ≤ D)
    (hdisp : Dispersed a D 1 nn n W) (hn : 2 ≤ n) (hnn : nn ⌈(D + 1) * J⌉₊ ≤ n) (u v : α ⊕ β) :
    (Mw W ^ J) u v ≤ ((n : ℝ) ^ (-a)) ^ J := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set d : ℕ := ⌊(n : ℝ) ^ D⌋₊ + 1 with hd
  have hnD : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow hn1 hD
  have hdle : (d : ℝ) ≤ (n : ℝ) ^ (D + 1) := by
    have h1 : (⌊(n : ℝ) ^ D⌋₊ : ℝ) ≤ (n : ℝ) ^ D := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ D * 2 ≤ (n : ℝ) ^ D * n := mul_le_mul_of_nonneg_left hnR (by positivity)
    rw [Real.rpow_add hn0, Real.rpow_one, hd]; push_cast; linarith
  have hnear : ∀ u, (near W u).card ≤ d := by
    intro u
    have key : ∀ (S : Finset (α ⊕ β)), near W u ⊆ insert u S → (S.card : ℝ) ≤ (n : ℝ) ^ D →
        (near W u).card ≤ d := by
      intro S h1 h2
      have h3 : S.card ≤ ⌊(n : ℝ) ^ D⌋₊ := Nat.le_floor h2
      exact ((card_le_card h1).trans (card_insert_le _ _)).trans (by omega)
    have mem : ∀ z, z ∈ near W u → z ≠ u → placeWalk W u z ≠ 0 := by
      intro z hz hzu h0
      refine (mem_filter.1 hz).2 ?_
      rw [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hzu), Mw_apply, h0, add_zero]
    rcases u with x | y
    · refine key ((univ.filter fun y => W x y ≠ 0).image Sum.inr) (fun z hz => ?_) ?_
      · rcases eq_or_ne z (Sum.inl x) with h | h
        · exact mem_insert.2 (Or.inl h)
        refine mem_insert_of_mem (mem_image.2 ?_)
        have h0 := mem z hz h
        rcases z with x' | y'
        · exact absurd (by simp [placeWalk]) h0
        · exact ⟨y', mem_filter.2 ⟨mem_univ _, by simpa [placeWalk] using h0⟩, rfl⟩
      · rw [card_image_of_injective _ Sum.inr_injective]; exact hdisp.row_deg x
    · refine key ((univ.filter fun x => W x y ≠ 0).image Sum.inl) (fun z hz => ?_) ?_
      · rcases eq_or_ne z (Sum.inr y) with h | h
        · exact mem_insert.2 (Or.inl h)
        refine mem_insert_of_mem (mem_image.2 ?_)
        have h0 := mem z hz h
        rcases z with x' | y'
        · exact ⟨x', mem_filter.2 ⟨mem_univ _, by simpa [placeWalk] using h0⟩, rfl⟩
        · exact absurd (by simp [placeWalk]) h0
      · rw [card_image_of_injective _ Sum.inl_injective]; exact hdisp.col_deg y
  have hdJ : ((d ^ J : ℕ) : ℝ) ≤ (n : ℝ) ^ ⌈(D + 1) * J⌉₊ := by
    push_cast
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hdle J).trans ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (D + 1)), ← Real.rpow_mul hn0.le,
      ← Real.rpow_natCast (n : ℝ) ⌈(D + 1) * J⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
  refine Mpow_entry hW hnear (by omega) (by positivity) (fun S T hS hT => ?_) u v
  have := hdisp.localNorm _ hnn S T (le_trans (by exact_mod_cast hS) hdJ)
    (le_trans (by exact_mod_cast hT) hdJ)
  rwa [one_mul] at this

set_option maxHeartbeats 1000000 in
/-- **Sparse energies.** -/
theorem energy_fail {W : α → β → ℝ} (hW : Bistochastic₂ W) {a B D εn L : ℝ} {nn : ℕ → ℕ} {n J : ℕ}
    (hD : 0 ≤ D) (hgap : HasBlockGap W univ univ ((n : ℝ) ^ (-B)))
    (hdisp : Dispersed a D 1 nn n W) (hsize : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ D))
    (hcard : Fintype.card β = Fintype.card α)
    (hn : 2 ≤ n) (hnn : nn ⌈(D + 1) * J⌉₊ ≤ n) (h4 : 4 ^ (J + 1) ≤ n) (hJ : L + B + 1 ≤ a * J)
    {V : ρ → χ → ℝ} {ν : (ρ ≃ χ) → ℝ} (hν : SectorLaw D εn L n V ν)
    (p : ρ → χ → α) (q : ρ → χ → β) (c : ρ → χ → ℝ) {κ : ℝ} (hκ : 0 < κ) (c0 : ∀ u v, 0 ≤ c u v)
    (cκ : ∀ u v, c u v ≤ κ)
    (hsum : ∀ F : α → β → ℝ, (∀ x y, 0 ≤ F x y) →
      ∑ u, ∑ v, V u v * (c u v * F (p u v) (q u v)) ≤ κ * ∑ x, ∑ y, W x y * F x y)
    (hinj : ∀ h : ρ ≃ χ, Function.Injective (fun u => p u (h u)) ∧ Function.Injective fun u => q u (h u)) :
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
    have h1 : ∀ u, c u (h u) * (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 ≤
        2 * κ * (r (Sum.inl (p u (h u))) ^ 2 + r (Sum.inr (q u (h u))) ^ 2) := by
      intro u
      have h2 : (r (Sum.inl (p u (h u))) - r (Sum.inr (q u (h u)))) ^ 2 ≤
          2 * (r (Sum.inl (p u (h u))) ^ 2 + r (Sum.inr (q u (h u))) ^ 2) := by
        nlinarith [sq_nonneg (r (Sum.inl (p u (h u))) + r (Sum.inr (q u (h u))))]
      refine (mul_le_mul (cκ u (h u)) h2 (sq_nonneg _) hκ.le).trans_eq (by ring)
    refine (sum_le_sum fun u _ => h1 u).trans ?_
    rw [← mul_sum, sum_add_distrib]
    have i1 := sum_comp_le_of_injective _ (hinj h).1 (fun x => r (Sum.inl x) ^ 2) fun _ => sq_nonneg _
    have i2 := sum_comp_le_of_injective _ (hinj h).2 (fun x => r (Sum.inr x) ^ 2) fun _ => sq_nonneg _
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

end Realization.Reduction
