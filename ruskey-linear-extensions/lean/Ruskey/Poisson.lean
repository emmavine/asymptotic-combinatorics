module

public import Ruskey.Local

/-!
# Contraction, the Poisson equation and the spectral gap

`P` is the lazy random walk: choose `i : Fin m` uniformly, then apply `s i` with probability `1/2`. If `P` contracts a
Lipschitz seminorm by a factor `1 - κ`, then the equation `g - P g = h` (`∑ h = 0`) has a solution with small
differences, and `P` satisfies a Poincaré inequality with constant `κ`.
-/

@[expose] public section

namespace Ruskey

open Finset Filter Topology

namespace LocalSys

variable {m : ℕ} {Ω : Type} (S : LocalSys m Ω)

/-- The lazy walk with uniform choice of the move. -/
noncomputable def P (f : Ω → ℝ) (x : Ω) : ℝ := (∑ i, (f x + f (S.s i x))) / (2 * m)

/-- Lipschitz condition along a family of pairs: `R x y d` reads "`x, y` are at distance at most `d`". -/
def Lip (R : Ω → Ω → ℝ → Prop) (f : Ω → ℝ) (L : ℝ) : Prop := ∀ x y d, R x y d → |f x - f y| ≤ L * d

/-- `P` contracts the Lipschitz seminorm. -/
structure Contracts (R : Ω → Ω → ℝ → Prop) (κ M : ℝ) : Prop where
  pos : 0 < κ
  le_one : κ ≤ 1
  m_pos : 0 < m
  M_nonneg : 0 ≤ M
  one_le : ∀ x y d, R x y d → 1 ≤ d
  contract : ∀ f L, 0 ≤ L → Lip R f L → Lip R (S.P f) ((1 - κ) * L)
  move : ∀ i x, S.s i x ≠ x → ∃ d, R x (S.s i x) d ∧ d ≤ M
  conn : ∀ f : Ω → ℝ, (∀ i x, f (S.s i x) = f x) → ∀ x y, f x = f y

variable {S} {R : Ω → Ω → ℝ → Prop} {κ M : ℝ}

lemma Contracts.const_of_lip (h : S.Contracts R κ M) {f : Ω → ℝ} (hf : Lip R f 0) (x y : Ω) : f x = f y := by
  refine h.conn f (fun i x => ?_) x y
  by_cases hx : S.s i x = x
  · rw [hx]
  · obtain ⟨d, hd, -⟩ := h.move i x hx
    have := hf _ _ _ hd
    rw [zero_mul, abs_nonpos_iff] at this
    linarith

lemma exists_lip [Fintype Ω] (h : S.Contracts R κ M) (f : Ω → ℝ) : ∃ L, 0 ≤ L ∧ Lip R f L := by
  refine ⟨∑ x, 2 * |f x|, sum_nonneg fun x _ => by positivity, fun x y d hd => ?_⟩
  have h1 := h.one_le x y d hd
  have h2 : ∀ x, 2 * |f x| ≤ ∑ x, 2 * |f x| := fun x =>
    single_le_sum (f := fun x => 2 * |f x|) (fun x _ => by positivity) (mem_univ x)
  have h3 : 0 ≤ ∑ x, 2 * |f x| := sum_nonneg fun x _ => by positivity
  have h4 := abs_sub (f x) (f y)
  have := h2 x; have := h2 y
  nlinarith

lemma lip_of_tendsto {f : Ω → ℝ} {L : ℕ → ℝ} {l : ℝ} (hL : Tendsto L atTop (𝓝 l)) (h : ∀ t, Lip R f (L t)) :
    Lip R f l := fun x y d hd =>
  ge_of_tendsto (hL.mul_const d) (Eventually.of_forall fun t => h t x y d hd)

lemma sum_s [Fintype Ω] (i : Fin m) (f : Ω → ℝ) : ∑ x, f (S.s i x) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm (S.s i) (S.invol i)) f

lemma sum_P [Fintype Ω] (hm : 0 < m) (f : Ω → ℝ) : ∑ x, S.P f x = ∑ x, f x := by
  unfold P
  rw [← sum_div, sum_comm]
  simp only [sum_add_distrib, sum_s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp; ring

/-- **Poisson equation** with a bound on the differences of the solution. -/
theorem Contracts.poisson [Fintype Ω] (h : S.Contracts R κ M) (hf : Ω → ℝ) (h0 : ∑ x, hf x = 0) {H : ℝ}
    (hH : ∀ x, |hf x| ≤ H) :
    ∃ g : Ω → ℝ, (∀ x, g x - S.P g x = hf x) ∧ ∀ i x, |g x - g (S.s i x)| ≤ 2 * H / κ * M := by
  classical
  rcases isEmpty_or_nonempty Ω with hE | hE
  · exact ⟨fun _ => 0, fun x => hE.elim x, fun _ x => hE.elim x⟩
  obtain ⟨x0⟩ := hE
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨x0⟩).ne'
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH x0)
  let T : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
    { toFun := fun f x => f x - S.P f x + ∑ y, f y
      map_add' := fun f g => by
        funext x; simp only [P, Pi.add_apply, sum_add_distrib]; ring
      map_smul' := fun c f => by
        funext x; simp only [P, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum, ← mul_add]; ring }
  have hTsum : ∀ f, ∑ x, T f x = Fintype.card Ω * ∑ y, f y := fun f => by
    change ∑ x, (f x - S.P f x + ∑ y, f y) = _
    rw [sum_add_distrib, sum_sub_distrib, sum_P h.m_pos, sub_self, zero_add, sum_const, card_univ, nsmul_eq_mul]
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hTf => ?_
    have h1 : ∑ y, f y = 0 := by
      have := hTsum f
      rw [hTf] at this
      simp only [Pi.zero_apply, sum_const_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hN
    have h2 : S.P f = f := by
      funext x
      have h3 : f x - S.P f x + ∑ y, f y = 0 := congrFun hTf x
      linarith
    obtain ⟨L, hL0, hL⟩ := exists_lip h f
    have h3 : ∀ t : ℕ, Lip R f ((1 - κ) ^ t * L) := by
      intro t
      induction t with
      | zero => simpa using hL
      | succ t ih =>
        have := h.contract f _ (mul_nonneg (pow_nonneg (by linarith [h.le_one]) t) hL0) ih
        rw [h2] at this
        rwa [pow_succ', mul_assoc]
    have h4 : Lip R f 0 := by
      refine lip_of_tendsto (L := fun t : ℕ => (1 - κ) ^ t * L) ?_ h3
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - κ) (by linarith [h.le_one])
        (by linarith [h.pos])).mul_const L
      simpa using this
    have h5 := h.const_of_lip h4
    have h6 : ∑ y, f y = Fintype.card Ω * f x0 := by
      rw [sum_congr rfl fun y _ => h5 y x0, sum_const, card_univ, nsmul_eq_mul]
    rw [h6] at h1
    have h7 := (mul_eq_zero.1 h1).resolve_left hN
    funext x
    rw [h5 x x0, h7]; rfl
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 hinj) hf
  have hs : ∑ y, g y = 0 := by
    have := hTsum g
    rw [hg, h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hN
  have hg' : ∀ x, g x - S.P g x = hf x := fun x => by
    have : g x - S.P g x + ∑ y, g y = hf x := congrFun hg x
    linarith
  refine ⟨g, hg', ?_⟩
  obtain ⟨L, hL0, hL⟩ := exists_lip h g
  have hq0 : 0 ≤ 2 * H / κ := div_nonneg (by linarith) h.pos.le
  have h3 : ∀ t : ℕ, Lip R g (2 * H / κ + (1 - κ) ^ t * L) := by
    intro t
    have hpw : 0 ≤ (1 - κ) ^ t := pow_nonneg (by linarith [h.le_one]) t
    induction t with
    | zero =>
      intro x y d hd
      have := hL x y d hd
      have := h.one_le x y d hd
      have : 0 ≤ 2 * H / κ * d := mul_nonneg hq0 (by linarith)
      rw [pow_zero, one_mul, add_mul]; linarith
    | succ t ih =>
      have hpw' : 0 ≤ (1 - κ) ^ t := pow_nonneg (by linarith [h.le_one]) t
      have ih := h.contract g _ (add_nonneg hq0 (mul_nonneg hpw' hL0)) (ih hpw')
      intro x y d hd
      have h1 := ih x y d hd
      have h2 := h.one_le x y d hd
      have e : g x - g y = (S.P g x - S.P g y) + (hf x - hf y) := by rw [← hg' x, ← hg' y]; ring
      have h4 : |hf x - hf y| ≤ 2 * H * d := by
        have := abs_sub (hf x) (hf y)
        have := hH x; have := hH y
        nlinarith
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h4).trans_eq ?_)
      have := h.pos.ne'
      rw [pow_succ]
      field_simp
      ring
  have h4 : Lip R g (2 * H / κ) := by
    refine lip_of_tendsto (L := fun t : ℕ => 2 * H / κ + (1 - κ) ^ t * L) ?_ h3
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - κ) (by linarith [h.le_one])
      (by linarith [h.pos])).mul_const L).const_add (2 * H / κ)
    simpa using this
  intro i x
  by_cases hx : S.s i x = x
  · rw [hx, sub_self, abs_zero]
    exact mul_nonneg hq0 h.M_nonneg
  · obtain ⟨d, hd, hdM⟩ := h.move i x hx
    exact (h4 _ _ _ hd).trans (mul_le_mul_of_nonneg_left hdM hq0)

/-- **Poincaré inequality** (spectral gap) for the lazy walk. -/
theorem Contracts.poincare [Fintype Ω] (h : S.Contracts R κ M) (f : Ω → ℝ) :
    ∃ c : ℝ, κ * ∑ x, (f x - c) ^ 2 ≤ (∑ x, ∑ i, (f x - f (S.s i x)) ^ 2) / (4 * m) := by
  classical
  rcases isEmpty_or_nonempty Ω with hE | hE
  · exact ⟨0, by simp⟩
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Ω)).ne'
  have hN1 : (1 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h.m_pos.ne'
  -- matrix of the walk
  set B : Matrix Ω Ω ℝ := fun x y => (∑ i, ((if y = x then 1 else 0) + if y = S.s i x then 1 else 0)) / (2 * m)
    with hB
  have hBv : ∀ v : Ω → ℝ, ∀ x, ∑ y, B x y * v y = S.P v x := by
    intro v x
    simp only [hB, P, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have hBs : ∀ x y, B x y = B y x := by
    intro x y
    simp only [hB]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1
    · simp only [eq_comm]
    · have : y = S.s i x ↔ x = S.s i y :=
        ⟨fun e => by rw [e, S.invol], fun e => by rw [e, S.invol]⟩
      simp only [this]
  set A : Matrix Ω Ω ℝ := fun x y => (1 - κ) * (if x = y then 1 else 0) - B x y + 1 with hA
  have hAv : ∀ v : Ω → ℝ, ∀ x, ∑ y, A x y * v y = (1 - κ) * v x - S.P v x + ∑ y, v y := by
    intro v x
    rw [← hBv v x]
    simp only [hA, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, one_mul, mul_assoc, ite_mul, zero_mul,
      ← mul_sum, sum_ite_eq, mem_univ, if_true]
  have hherm : A.IsHermitian := by
    ext x y
    change star (A y x) = A x y
    rw [star_trivial]
    simp only [hA, hBs y x, eq_comm (a := y)]
  have hpsd : A.PosSemidef := by
    rw [hherm.posSemidef_iff_eigenvalues_nonneg]
    intro j
    set μ := hherm.eigenvalues j with hμ
    set v : Ω → ℝ := fun x => hherm.eigenvectorBasis j x with hv
    have hev : ∀ x, (1 - κ) * v x - S.P v x + ∑ y, v y = μ * v x := by
      intro x
      have := congrFun (hherm.mulVec_eigenvectorBasis j) x
      rw [← hAv v x]
      simpa [Matrix.mulVec, dotProduct] using this
    have hvne : ∃ x, v x ≠ 0 := by
      by_contra hc
      push Not at hc
      have h1 := hherm.eigenvectorBasis.orthonormal.ne_zero j
      exact h1 (by ext x; exact hc x)
    change 0 ≤ μ
    by_contra hneg
    push Not at hneg
    have hsum : (Fintype.card Ω - κ - μ) * ∑ y, v y = 0 := by
      have h1 := sum_congr rfl fun x (_ : x ∈ (univ : Finset Ω)) => hev x
      rw [sum_add_distrib, sum_sub_distrib, sum_P h.m_pos, ← mul_sum, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul] at h1
      linarith
    have hs0 : ∑ y, v y = 0 :=
      (mul_eq_zero.1 hsum).resolve_left (by have := h.le_one; intro hc; linarith)
    have hPv : S.P v = fun x => (1 - κ - μ) * v x := by
      funext x; have := hev x; rw [hs0] at this; linarith
    have hden : 0 < 1 - κ - μ := by linarith [h.le_one]
    set ρ := (1 - κ) / (1 - κ - μ) with hρ
    have hρ0 : 0 ≤ ρ := div_nonneg (by linarith [h.le_one]) hden.le
    have hρ1 : ρ < 1 := (div_lt_one hden).2 (by linarith)
    obtain ⟨L, hL0, hL⟩ := exists_lip h v
    have h3 : ∀ t : ℕ, Lip R v (ρ ^ t * L) := by
      intro t
      induction t with
      | zero => simpa using hL
      | succ t ih =>
        intro x y d hd
        have h4 := h.contract v _ (mul_nonneg (pow_nonneg hρ0 t) hL0) ih x y d hd
        rw [hPv] at h4
        simp only [← mul_sub, abs_mul, abs_of_pos hden] at h4
        have h5 : |v x - v y| ≤ (1 - κ) * (ρ ^ t * L) * d / (1 - κ - μ) := by
          rw [le_div_iff₀ hden]; linarith
        refine h5.trans_eq ?_
        rw [pow_succ, hρ]; ring
    have h4 : Lip R v 0 := by
      refine lip_of_tendsto (L := fun t : ℕ => ρ ^ t * L) ?_ h3
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const L
    obtain ⟨x, hx⟩ := hvne
    have h6 : ∑ y, v y = Fintype.card Ω * v x := by
      rw [sum_congr rfl fun y _ => h.const_of_lip h4 y x, sum_const, card_univ, nsmul_eq_mul]
    rw [h6] at hs0
    exact hx ((mul_eq_zero.1 hs0).resolve_left hN)
  set c := (∑ x, f x) / Fintype.card Ω with hc
  refine ⟨c, ?_⟩
  set v : Ω → ℝ := fun x => f x - c with hv
  have hv0 : ∑ x, v x = 0 := by
    simp only [hv, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc]
    field_simp; ring
  have h1 := hpsd.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ ∑ x, v x * ((1 - κ) * v x - S.P v x) := by
    refine h1.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    refine sum_congr rfl fun x _ => ?_
    rw [hAv, hv0, add_zero]
  have h3 : ∑ x, v x * (v x - S.P v x) = (∑ x, ∑ i, (f x - f (S.s i x)) ^ 2) / (4 * m) := by
    have e1 : ∀ x, v x * (v x - S.P v x) = (∑ i, (v x ^ 2 - v x * v (S.s i x))) / (2 * m) := by
      intro x
      simp only [P, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum]
      field_simp; ring
    have e2 : ∀ i, ∑ x, (v x ^ 2 - v x * v (S.s i x)) = (∑ x, (f x - f (S.s i x)) ^ 2) / 2 := by
      intro i
      have e3 : ∑ x, (f x - f (S.s i x)) ^ 2 = ∑ x, v x ^ 2 + ∑ x, v (S.s i x) ^ 2 - 2 * ∑ x, v x * v (S.s i x) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [hv]; ring
      rw [e3, sum_s i fun x => v x ^ 2, sum_sub_distrib]; ring
    rw [sum_congr rfl fun x _ => e1 x, ← sum_div, sum_comm, sum_congr rfl fun i _ => e2 i, ← sum_div, sum_comm]
    field_simp; ring
  rw [← h3]
  have h4 : ∑ x, v x * (v x - S.P v x) - κ * ∑ x, v x ^ 2 = ∑ x, v x * ((1 - κ) * v x - S.P v x) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  linarith

end LocalSys

end Ruskey
