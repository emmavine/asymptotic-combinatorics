module

public import BoundedDegree.Local.Cleaning.Degrees

@[expose] public section

/-!
# Dense spots: the deterministic part of the cleaning (Lemmas XV.1 and XV.3)

The article's algorithm is replaced by an existence statement: growing a set of vertices by the same two moves
produces a good set unless a large unbalanced pair or a large dense set exists.
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N j : ℕ}

/-- The matrix `B = A/j - 11ᵀ/N`. -/
def Bm (G : SimpleGraph (Fin N)) (j : ℕ) (u v : Fin N) : ℝ := (if G.Adj u v then 1 else 0) / j - 1 / N

/-- `B(U,V)`. -/
def BUV (G : SimpleGraph (Fin N)) (j : ℕ) (U V : Finset (Fin N)) : ℝ := ∑ u ∈ U, ∑ v ∈ V, Bm G j u v

/-- `‖B_C‖ ≤ θ`, as a bound on the bilinear form. -/
def NormLe (G : SimpleGraph (Fin N)) (j : ℕ) (C : Finset (Fin N)) (θ : ℝ) : Prop :=
  ∀ x y : Fin N → ℝ, |∑ u ∈ C, ∑ v ∈ C, x u * Bm G j u v * y v|
    ≤ θ * Real.sqrt (∑ u ∈ C, x u ^ 2) * Real.sqrt (∑ v ∈ C, y v ^ 2)

/-- `r_v`, the number of neighbours of `v` in `S`. -/
def rS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (v : Fin N) : ℕ := (S.filter (G.Adj v)).card

/-- `e(U,V)`, over ordered pairs. -/
def eUV (G : SimpleGraph (Fin N)) (U V : Finset (Fin N)) : ℕ := ∑ u ∈ U, rS G V u

/-- The edges of `G` with both ends in `S`. -/
def inE (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

lemma mem_inE {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {u v : Fin N} :
    s(u, v) ∈ inE G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp [inE]

/-! ## Lemma XV.1 -/

/-- A linear form bounded on the indicators of the subsets of `C`. -/
lemma layer_bound (f : (Fin N → ℝ) →ₗ[ℝ] ℝ) (C : Finset (Fin N)) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ U ⊆ C, |f (fun i => if i ∈ U then 1 else 0)| ≤ h * Real.sqrt U.card) :
    ∀ U ⊆ C, ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → (∀ i ∉ U, x i = 0) →
      ∃ d : Fin N → ℝ, ∑ i ∈ U, d i = Real.sqrt U.card ∧ ∑ i ∈ U, d i ^ 2 ≤ (harmonic U.card : ℝ) ∧
        |f x| ≤ h * ∑ i ∈ U, x i * d i := by
  intro U
  induction hn : U.card generalizing U with
  | zero =>
    intro _ x _ hx
    rw [card_eq_zero] at hn
    have : x = 0 := funext fun i => hx i (by simp [hn])
    exact ⟨0, by simp [hn], by simp [hn], by simp [hn, this]⟩
  | succ n ih =>
    intro hU x hx0 hx
    have hne : U.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := exists_min_image U x hne
    set x' : Fin N → ℝ := fun i => if i ∈ U then x i - x a else 0 with hx'
    have hcard : (U.erase a).card = n := by rw [card_erase_of_mem ha]; omega
    obtain ⟨d, d1, d2, d3⟩ := ih (U.erase a) hcard ((erase_subset _ _).trans hU) x'
      (fun i => by
        simp only [hx']
        split_ifs with hi
        · exact sub_nonneg.2 (hmin i hi)
        · exact le_rfl)
      (fun i hi => by
        simp only [hx']
        split_ifs with h
        · rw [mem_erase, not_and_or, not_not] at hi
          rcases hi with rfl | hi
          · exact sub_self _
          · exact absurd h hi
        · rfl)
    set da : ℝ := Real.sqrt (n + 1 : ℕ) - Real.sqrt n with hda
    have hcongr : ∀ (g : ℝ → ℝ), ∑ i ∈ U.erase a, g (Function.update d a da i) = ∑ i ∈ U.erase a, g (d i) :=
      fun g => sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1]
    refine ⟨Function.update d a da, ?_, ?_, ?_⟩
    · rw [← add_sum_erase U _ ha, Function.update_self, hcongr fun t => t, d1, hda]
      ring
    · rw [← add_sum_erase U _ ha, Function.update_self, hcongr fun t => t ^ 2, harmonic_succ, Rat.cast_add,
        add_comm]
      refine add_le_add d2 ?_
      have s1 : Real.sqrt n ≤ Real.sqrt (n + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
      have s2 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
      have s3 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n + 1 : ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have s4 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      have s5 : da * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) = 1 := by
        have : da * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) = Real.sqrt (n + 1 : ℕ) ^ 2 - Real.sqrt n ^ 2 := by
          rw [hda]; ring
        rw [this, s3, s4]; push_cast; ring
      have s6 : 0 ≤ da := sub_nonneg.2 s1
      have s7 : da * Real.sqrt (n + 1 : ℕ) ≤ 1 := by
        refine le_trans ?_ s5.le
        exact mul_le_mul_of_nonneg_left (by linarith) s6
      have s8 : da ^ 2 * (n + 1 : ℕ) ≤ 1 := by
        rw [← s3, ← mul_pow]
        exact pow_le_one₀ (mul_nonneg s6 (Real.sqrt_nonneg _)) s7
      have s9 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      push_cast at s8 s9 ⊢
      rw [inv_eq_one_div, le_div_iff₀ s9]
      exact s8
    · have e : x = x a • (fun i => if i ∈ U then (1 : ℝ) else 0) + x' := by
        funext i
        by_cases hi : i ∈ U
        · simp [hx', hi]
        · simp [hx', hi, hx i hi]
      have hfx : f x = x a * f (fun i => if i ∈ U then 1 else 0) + f x' := by
        conv_lhs => rw [e]
        rw [map_add, map_smul, smul_eq_mul]
      have hsum : ∑ i ∈ U, x i * Function.update d a da i = x a * da + ∑ i ∈ U.erase a, x i * d i := by
        rw [← add_sum_erase U _ ha, Function.update_self]
        congr 1
        exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1]
      have hsum' : ∑ i ∈ U.erase a, x' i * d i = (∑ i ∈ U.erase a, x i * d i) - x a * Real.sqrt n := by
        rw [← d1, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i hi => by simp only [hx', if_pos (mem_erase.1 hi).2]; ring
      rw [hfx, hsum]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hx0 a)]
      have h1 := mul_le_mul_of_nonneg_left (hf U hU) (hx0 a)
      rw [hn] at h1
      rw [hsum'] at d3
      refine (add_le_add h1 d3).trans (le_of_eq ?_)
      rw [hda]; ring

lemma nonneg_bound (f : (Fin N → ℝ) →ₗ[ℝ] ℝ) (C : Finset (Fin N)) {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ U ⊆ C, |f (fun i => if i ∈ U then 1 else 0)| ≤ h * Real.sqrt U.card)
    (x : Fin N → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i ∉ C, x i = 0) :
    |f x| ≤ h * (Real.sqrt (harmonic N) * Real.sqrt (∑ i ∈ C, x i ^ 2)) := by
  obtain ⟨d, _, d2, d3⟩ := layer_bound f C hh hf C (subset_refl _) x hx0 hx
  refine d3.trans (mul_le_mul_of_nonneg_left ?_ hh)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (d2.trans ?_)) (Real.sqrt_nonneg _)
  have hC : C.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  have : harmonic C.card ≤ harmonic N := by
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono hC) fun _ _ _ => by positivity
  exact_mod_cast this

/-- **Lemma XV.1.** -/
lemma normLe_of_pairs (G : SimpleGraph (Fin N)) (C : Finset (Fin N)) (hN : 0 < N) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ U ⊆ C, ∀ V ⊆ C, |BUV G j U V| ≤ θ * Real.sqrt (U.card * V.card)) :
    NormLe G j C (4 * θ * (1 + Real.log N)) := by
  set K : ℝ := Real.sqrt (harmonic N) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  set L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => ∑ u ∈ C, ∑ v ∈ C, x u * Bm G j u v * y v)
      (fun a b c => by
        simp only [Pi.add_apply, add_mul, sum_add_distrib])
      (fun r a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
      (fun a b c => by
        simp only [Pi.add_apply, mul_add, sum_add_distrib])
      (fun r a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) with hL
  have hLa : ∀ x y, L x y = ∑ u ∈ C, ∑ v ∈ C, x u * Bm G j u v * y v := fun x y => rfl
  have hind : ∀ U ⊆ C, ∀ V ⊆ C,
      L (fun i => if i ∈ U then 1 else 0) (fun i => if i ∈ V then 1 else 0) = BUV G j U V := by
    intro U hU V hV
    rw [hLa, BUV]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero,
      sum_ite_mem, inter_eq_right.2 hU, inter_eq_right.2 hV]
  have step1 : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → (∀ i ∉ C, x i = 0) → ∀ V ⊆ C,
      |L x (fun i => if i ∈ V then 1 else 0)| ≤ θ * K * Real.sqrt (∑ i ∈ C, x i ^ 2) * Real.sqrt V.card := by
    intro x hx0 hx V hV
    have := nonneg_bound (L.flip (fun i => if i ∈ V then 1 else 0)) C (h := θ * Real.sqrt V.card)
      (mul_nonneg hθ (Real.sqrt_nonneg _)) (fun U hU => by
        rw [LinearMap.flip_apply, hind U hU V hV]
        refine (h U hU V hV).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring) x hx0 hx
    rw [LinearMap.flip_apply] at this
    exact this.trans (le_of_eq (by rw [← hK]; ring))
  have step2 : ∀ x y : Fin N → ℝ, (∀ i, 0 ≤ x i) → (∀ i ∉ C, x i = 0) → (∀ i, 0 ≤ y i) → (∀ i ∉ C, y i = 0) →
      |L x y| ≤ θ * K ^ 2 * Real.sqrt (∑ i ∈ C, x i ^ 2) * Real.sqrt (∑ i ∈ C, y i ^ 2) := by
    intro x y hx0 hx hy0 hy
    have := nonneg_bound (L x) C (h := θ * K * Real.sqrt (∑ i ∈ C, x i ^ 2))
      (mul_nonneg (mul_nonneg hθ hK0) (Real.sqrt_nonneg _)) (fun V hV => step1 x hx0 hx V hV) y hy0 hy
    exact this.trans (le_of_eq (by rw [← hK]; ring))
  intro x y
  set pos : (Fin N → ℝ) → Fin N → ℝ := fun z i => if i ∈ C then max (z i) 0 else 0 with hpos
  have p0 : ∀ z i, 0 ≤ pos z i := fun z i => by
    simp only [hpos]; split_ifs; exacts [le_max_right _ _, le_rfl]
  have pC : ∀ z, ∀ i ∉ C, pos z i = 0 := fun z i hi => by simp [hpos, hi]
  have pn : ∀ z : Fin N → ℝ, Real.sqrt (∑ i ∈ C, pos z i ^ 2) ≤ Real.sqrt (∑ i ∈ C, z i ^ 2) := by
    intro z
    refine Real.sqrt_le_sqrt (sum_le_sum fun i hi => ?_)
    simp only [hpos, if_pos hi]
    rcases le_total (z i) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h]
  have pm : ∀ z : Fin N → ℝ, ∀ i ∈ C, z i = pos z i - pos (-z) i := by
    intro z i hi
    simp only [hpos, if_pos hi, Pi.neg_apply]
    rcases le_total (z i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have four : ∑ u ∈ C, ∑ v ∈ C, x u * Bm G j u v * y v
      = L (pos x - pos (-x)) (pos y - pos (-y)) := by
    rw [hLa]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [Pi.sub_apply, Pi.sub_apply, ← pm x u hu, ← pm y v hv]
  have q : ∀ z w : Fin N → ℝ, (∑ i ∈ C, z i ^ 2 = ∑ i ∈ C, x i ^ 2) → (∑ i ∈ C, w i ^ 2 = ∑ i ∈ C, y i ^ 2) →
      |L (pos z) (pos w)| ≤ θ * K ^ 2 * Real.sqrt (∑ u ∈ C, x u ^ 2) * Real.sqrt (∑ v ∈ C, y v ^ 2) := by
    intro z w hz hw
    refine (step2 _ _ (p0 z) (pC z) (p0 w) (pC w)).trans ?_
    rw [← hz, ← hw]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pn z) (mul_nonneg hθ (sq_nonneg _))) (pn w)
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hθ (sq_nonneg _)) (Real.sqrt_nonneg _))
  have nx : ∑ i ∈ C, (-x) i ^ 2 = ∑ i ∈ C, x i ^ 2 := by simp
  have ny : ∑ i ∈ C, (-y) i ^ 2 = ∑ i ∈ C, y i ^ 2 := by simp
  have a1 := q x y rfl rfl
  have a2 := q x (-y) rfl ny
  have a3 := q (-x) y nx rfl
  have a4 := q (-x) (-y) nx ny
  have hK2 : K ^ 2 ≤ 1 + Real.log N := by
    rw [hK, Real.sq_sqrt]
    · exact harmonic_le_one_add_log N
    · have : (0 : ℚ) ≤ harmonic N := by
        unfold harmonic
        exact sum_nonneg fun _ _ => by positivity
      exact_mod_cast this
  have fin : 4 * (θ * K ^ 2 * Real.sqrt (∑ u ∈ C, x u ^ 2) * Real.sqrt (∑ v ∈ C, y v ^ 2))
      ≤ 4 * θ * (1 + Real.log N) * Real.sqrt (∑ u ∈ C, x u ^ 2) * Real.sqrt (∑ v ∈ C, y v ^ 2) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK2 (mul_nonneg zero_le_four hθ)) (Real.sqrt_nonneg (∑ u ∈ C, x u ^ 2)))
      (Real.sqrt_nonneg (∑ v ∈ C, y v ^ 2))
    linarith only [this]
  refine le_trans ?_ fin
  rw [four]
  simp only [map_sub, LinearMap.sub_apply]
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-! ## Lemma XV.3 -/

/-- The parameters are large enough. -/
structure Big (N j : ℕ) (ρ : ℝ) : Prop where
  r0 : 0 < ρ
  r1 : ρ < 1 / 500
  jN : j ≤ N - 1
  N100 : 100 ≤ N
  j100 : 100 ≤ j
  pw : (100000 : ℝ) ≤ (j : ℝ) ^ ρ
  lg : Real.log N ≤ 201 * Real.log j
  lj : 201 ≤ ρ * (j : ℝ) ^ (1 / 2 : ℝ)
  lj2 : 1000000 * Real.log j ≤ (j : ℝ) ^ (1 / 2 : ℝ)
  lr : 1 ≤ ρ * Real.log j
  lem : 4 * (1 + 201 * Real.log j) ≤ (j : ℝ) ^ ρ

/-- `M = N j^(-60ρ)`. -/
def Mc (N j : ℕ) (ρ : ℝ) : ℝ := N * (j : ℝ) ^ (-(60 * ρ))

variable {ρ : ℝ}

lemma Big.j0 (h : Big N j ρ) : (0 : ℝ) < j := by
  have := h.j100
  exact_mod_cast (by omega : 0 < j)

lemma Big.N0 (h : Big N j ρ) : (0 : ℝ) < N := by
  have := h.N100
  exact_mod_cast (by omega : 0 < N)

lemma Big.j1 (h : Big N j ρ) : (1 : ℝ) ≤ j := by
  have := h.j100
  exact_mod_cast (by omega : 1 ≤ j)

lemma Big.jleN (h : Big N j ρ) : (j : ℝ) ≤ N := by
  have := h.jN
  exact_mod_cast (by omega : j ≤ N)

lemma Big.M1 (h : Big N j ρ) : 1 ≤ Mc N j ρ := by
  have h1 : (j : ℝ) ^ (60 * ρ) ≤ N := by
    refine le_trans ?_ h.jleN
    conv_rhs => rw [← Real.rpow_one j]
    exact Real.rpow_le_rpow_of_exponent_le h.j1 (by have := h.r1; linarith)
  rw [Mc, Real.rpow_neg h.j0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h.j0 _), one_mul]
  exact h1

lemma Big.pow_le (h : Big N j ρ) {a b : ℝ} (hab : a ≤ b) : (j : ℝ) ^ a ≤ (j : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le h.j1 hab

/-- A positive power of `j` is at least the constant of `Big`. -/
lemma Big.pw_le (h : Big N j ρ) {a : ℝ} (ha : ρ ≤ a) : (100000 : ℝ) ≤ (j : ℝ) ^ a := h.pw.trans (h.pow_le ha)

lemma abs_Bm_le (G : SimpleGraph (Fin N)) (u v : Fin N) :
    |Bm G j u v| ≤ (if G.Adj u v then 1 else 0) / j + 1 / N := by
  unfold Bm
  refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ?_)) (le_of_eq (abs_of_nonneg ?_)))
  · split_ifs <;> positivity
  · positivity

lemma BUV_comm (G : SimpleGraph (Fin N)) (U V : Finset (Fin N)) : BUV G j U V = BUV G j V U := by
  unfold BUV
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold Bm
  simp only [G.adj_comm]

lemma abs_BUV_le {G : SimpleGraph (Fin N)} (hG : IsRegular G j) (hj : 0 < j) (hN : 0 < N)
    (U V : Finset (Fin N)) : |BUV G j U V| ≤ 2 * U.card := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [isRegular_iff_nb] at hG
  have row : ∀ u, ∑ v ∈ V, |Bm G j u v| ≤ 2 := by
    intro u
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ V) fun _ _ _ => abs_nonneg _).trans ?_
    refine (sum_le_sum fun v _ => abs_Bm_le G u v).trans ?_
    rw [sum_add_distrib, ← sum_div, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ((nb G u).card : ℝ) / j + (N : ℝ) * (1 / N) ≤ 2
    rw [hG u, div_self hj'.ne', mul_one_div_cancel hN'.ne']
    norm_num
  unfold BUV
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans (row u)).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Lemma XV.3(a).** -/
lemma pair_sizes {G : SimpleGraph (Fin N)} (hG : IsRegular G j) (h : Big N j ρ) {U V : Finset (Fin N)}
    (hUV : (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V|) :
    (j : ℝ) ^ (-(2 * ρ)) * (U ∪ V).card / 4 ≤ Real.sqrt (U.card * V.card) := by
  have hj : 0 < j := by have := h.j100; omega
  have hN : 0 < N := by have := h.N100; omega
  set β : ℝ := (j : ℝ) ^ (-(2 * ρ)) with hβ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos h.j0 _
  have key : ∀ U V : Finset (Fin N), β * Real.sqrt (U.card * V.card) < |BUV G j U V| → U.card ≤ V.card →
      β * V.card / 2 ≤ Real.sqrt (U.card * V.card) := by
    intro U V hb hle
    have h1 := hb.trans_le (abs_BUV_le hG hj hN U V)
    set a : ℝ := (U.card : ℝ) with ha
    set b : ℝ := (V.card : ℝ) with hbb
    have a0 : 0 ≤ a := Nat.cast_nonneg _
    have b0 : 0 ≤ b := Nat.cast_nonneg _
    have hr : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul a0 _
    have sa : Real.sqrt a ^ 2 = a := Real.sq_sqrt a0
    have sb : Real.sqrt b ^ 2 = b := Real.sq_sqrt b0
    have h2 : β * Real.sqrt b * Real.sqrt a ≤ (2 * Real.sqrt a) * Real.sqrt a := by
      have : β * Real.sqrt (a * b) ≤ 2 * a := h1.le
      rw [hr] at this
      nlinarith only [this, sa]
    have ha0 : 0 < Real.sqrt a := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg a) with h0 | h0
      · have : a = 0 := by rw [← sa, ← h0]; ring
        rw [this] at h1
        simp only [zero_mul, Real.sqrt_zero, mul_zero] at h1
        exact absurd h1 (lt_irrefl 0)
      · exact h0
    have h3 := le_of_mul_le_mul_right h2 ha0
    rw [hr]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg b)
    have e4 : β * Real.sqrt b * Real.sqrt b = β * b := by rw [mul_assoc, ← sq, sb]
    linarith only [h4, e4]
  have hu : ((U ∪ V).card : ℝ) ≤ U.card + V.card := by exact_mod_cast card_union_le U V
  rcases le_total U.card V.card with hle | hle
  · have := key U V hUV hle
    have hle' : (U.card : ℝ) ≤ V.card := by exact_mod_cast hle
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_left (show ((U ∪ V).card : ℝ) ≤ 2 * V.card by linarith) hβ0.le
    linarith
  · have := key V U (by rw [BUV_comm, mul_comm (V.card : ℝ)]; exact hUV) hle
    rw [mul_comm (V.card : ℝ)] at this
    have hle' : (V.card : ℝ) ≤ U.card := by exact_mod_cast hle
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_left (show ((U ∪ V).card : ℝ) ≤ 2 * U.card by linarith) hβ0.le
    linarith

lemma eUV_le_inE (G : SimpleGraph (Fin N)) (U V : Finset (Fin N)) : eUV G U V ≤ 2 * (inE G (U ∪ V)).card := by
  set P := (U ×ˢ V).filter fun p => G.Adj p.1 p.2 with hP
  have h1 : eUV G U V = P.card := by
    rw [hP, card_filter, sum_product]
    exact sum_congr rfl fun u _ => card_filter _ _
  rw [h1]
  refine card_le_mul_card_image_of_maps_to (f := fun p : Fin N × Fin N => s(p.1, p.2)) ?_ 2 ?_
  · intro p hp
    rw [hP, mem_filter, mem_product] at hp
    exact mem_inE.2 ⟨hp.2, mem_union_left _ hp.1.1, mem_union_right _ hp.1.2⟩
  · intro e _
    induction e using Sym2.ind with
    | _ a b =>
      refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
      rintro ⟨c, d⟩ hc
      simp only [mem_filter, Sym2.eq_iff] at hc
      simpa [Prod.ext_iff] using hc.2

lemma BUV_eq (G : SimpleGraph (Fin N)) (U V : Finset (Fin N)) :
    BUV G j U V = (eUV G U V : ℝ) / j - U.card * V.card / N := by
  have : ∀ u, ∑ v ∈ V, Bm G j u v = (rS G V u : ℝ) / j - V.card / N := by
    intro u
    unfold Bm rS
    rw [sum_sub_distrib, ← sum_div, sum_boole, sum_const, nsmul_eq_mul, mul_one_div]
  unfold BUV eUV
  simp only [this]
  rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, Nat.cast_sum, mul_div_assoc]

/-- **Lemma XV.3(b).** -/
lemma pair_dense {G : SimpleGraph (Fin N)} (hG : IsRegular G j) (h : Big N j ρ) {U V : Finset (Fin N)}
    (hUV : (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V|)
    (hs : ((U ∪ V).card : ℝ) < Mc N j ρ) :
    ((U ∪ V).card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G (U ∪ V)).card := by
  have hj0 := h.j0
  have hN0 := h.N0
  have hsz := pair_sizes hG h hUV
  set s : ℝ := ((U ∪ V).card : ℝ) with hs'
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have hab : (U.card : ℝ) * V.card ≤ s * s := by
    refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) s0
    · rw [hs']; exact_mod_cast card_le_card (subset_union_left (s₁ := U) (s₂ := V))
    · rw [hs']; exact_mod_cast card_le_card (subset_union_right (s₁ := U) (s₂ := V))
  have h1 : (U.card : ℝ) * V.card / N ≤ s * (j : ℝ) ^ (-(60 * ρ)) := by
    rw [div_le_iff₀ hN0]
    refine hab.trans ?_
    have := mul_le_mul_of_nonneg_left hs.le s0
    refine this.trans (le_of_eq ?_)
    unfold Mc; ring
  set β : ℝ := (j : ℝ) ^ (-(2 * ρ)) with hβ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hj0 _
  have h2 : β * β * s / 4 ≤ β * Real.sqrt (U.card * V.card) := by
    have := mul_le_mul_of_nonneg_left hsz hβ0.le
    refine le_trans (le_of_eq (by ring)) this
  have hββ : β * β = (j : ℝ) ^ (-(4 * ρ)) := by
    rw [hβ, ← Real.rpow_add hj0]; ring_nf
  have e60 : (j : ℝ) ^ (-(4 * ρ)) = (j : ℝ) ^ (-(60 * ρ)) * (j : ℝ) ^ (56 * ρ) := by
    rw [← Real.rpow_add hj0]; ring_nf
  have h56 := h.pw_le (a := 56 * ρ) (by have := h.r0; linarith)
  have h60 : 0 < (j : ℝ) ^ (-(60 * ρ)) := Real.rpow_pos_of_pos hj0 _
  have s_pos : 0 < s := by
    rcases eq_or_lt_of_le s0 with h0 | h0
    · have e0 : U ∪ V = ∅ := by
        have : ((U ∪ V).card : ℝ) = 0 := by rw [← hs']; exact h0.symm
        rw [← card_eq_zero]; exact_mod_cast this
      rw [union_eq_empty] at e0
      rw [e0.1] at hUV
      simp [BUV] at hUV
    · exact h0
  have h3 : s * (j : ℝ) ^ (-(60 * ρ)) < β * β * s / 4 := by
    have m := mul_le_mul_of_nonneg_left h56 (mul_nonneg s0 h60.le)
    have p := mul_pos s_pos h60
    rw [hββ, e60]
    nlinarith only [m, p]
  have hB : β * β * s / 4 < BUV G j U V := by
    have h4 := h2.trans_lt hUV
    rcases abs_cases (BUV G j U V) with ⟨e, _⟩ | ⟨e, _⟩
    · rwa [e] at h4
    · exfalso
      rw [e, BUV_eq] at h4
      have : (0 : ℝ) ≤ (eUV G U V : ℝ) / j := by positivity
      linarith only [h4, h3, h1, this]
  have he : β * β * s / 4 * j ≤ (eUV G U V : ℝ) := by
    rw [BUV_eq] at hB
    have : (0 : ℝ) ≤ (U.card : ℝ) * V.card / N := by positivity
    have : β * β * s / 4 ≤ (eUV G U V : ℝ) / j := by linarith only [hB, this]
    rwa [le_div_iff₀ hj0] at this
  have h2e : (eUV G U V : ℝ) ≤ 2 * (inE G (U ∪ V)).card := by exact_mod_cast eUV_le_inE G U V
  have e1 : (j : ℝ) ^ (-(4 * ρ)) * j = (j : ℝ) ^ (1 - 6 * ρ) * (j : ℝ) ^ (2 * ρ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one j]
    rw [← Real.rpow_add hj0, ← Real.rpow_add hj0]; ring_nf
  have h8 := h.pw_le (a := 2 * ρ) (by have := h.r0; linarith)
  have m := mul_le_mul_of_nonneg_left h8 (mul_nonneg s0 (Real.rpow_nonneg hj0.le (1 - 6 * ρ)))
  have e2 : β * β * s / 4 * j = s * (j : ℝ) ^ (1 - 6 * ρ) * (j : ℝ) ^ (2 * ρ) / 4 := by
    rw [hββ, mul_assoc s, ← e1]; ring
  have p := mul_nonneg s0 (Real.rpow_nonneg hj0.le (1 - 6 * ρ))
  linarith only [m, e2, he, h2e, p]

/-! ## Good sets -/

/-- The properties (s21) of the complement of `S`. -/
def s21 (G : SimpleGraph (Fin N)) (j : ℕ) (ρ : ℝ) (S : Finset (Fin N)) : Prop :=
  (∀ v ∉ S, (rS G S v : ℝ) ≤ (j : ℝ) ^ (1 - 6 * ρ)) ∧ NormLe G j Sᶜ ((j : ℝ) ^ (-ρ))

/-- A set which the cleaning may remove. -/
def GoodS (G : SimpleGraph (Fin N)) (j : ℕ) (ρ : ℝ) (S : Finset (Fin N)) : Prop :=
  (S.card : ℝ) < Mc N j ρ ∧ s21 G j ρ S ∧ (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card

lemma inE_union (G : SimpleGraph (Fin N)) {S T : Finset (Fin N)} (h : Disjoint S T) :
    (inE G S).card + (inE G T).card ≤ (inE G (S ∪ T)).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ ?_) <;> intro e he <;> rw [inE, mem_filter] at he ⊢
    · exact ⟨he.1, fun v hv => mem_union_left _ (he.2 v hv)⟩
    · exact ⟨he.1, fun v hv => mem_union_right _ (he.2 v hv)⟩
  · rw [disjoint_left]
    intro e h1 h2
    rw [inE, mem_filter] at h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      exact disjoint_left.1 h (h1.2 a (Sym2.mem_mk_left a b)) (h2.2 a (Sym2.mem_mk_left a b))

lemma inE_insert (G : SimpleGraph (Fin N)) {S : Finset (Fin N)} {v : Fin N} (hv : v ∉ S) :
    (inE G S).card + rS G S v ≤ (inE G (insert v S)).card := by
  have : rS G S v = ((S.filter (G.Adj v)).image fun w => s(v, w)).card := by
    rw [card_image_of_injective _ fun a b h => Sym2.congr_right.1 h]
    rfl
  rw [this, ← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ ?_)
    · intro e he
      rw [inE, mem_filter] at he ⊢
      exact ⟨he.1, fun w hw => mem_insert_of_mem (he.2 w hw)⟩
    · intro e he
      obtain ⟨w, hw, rfl⟩ := mem_image.1 he
      rw [mem_filter] at hw
      exact mem_inE.2 ⟨hw.2, mem_insert_self _ _, mem_insert_of_mem hw.1⟩
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨w, _, rfl⟩ := mem_image.1 h2
    exact hv (mem_inE.1 h1).2.1

/-- **The cleaning rule succeeds** unless a large unbalanced pair or a large dense set exists. -/
theorem exists_goodS {G : SimpleGraph (Fin N)} (hG : IsRegular G j) (h : Big N j ρ)
    (H1 : ∀ U V : Finset (Fin N), Mc N j ρ ≤ (U ∪ V).card →
      |BUV G j U V| ≤ (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card))
    (H2 : ∀ S : Finset (Fin N), Mc N j ρ ≤ S.card → (S.card : ℝ) < 2 * Mc N j ρ →
      ((inE G S).card : ℝ) < S.card * (j : ℝ) ^ (1 - 6 * ρ)) :
    ∃ S, GoodS G j ρ S := by
  have hj0 := h.j0
  have hN : 0 < N := by have := h.N100; omega
  have main : ∀ n, ∀ S : Finset (Fin N), N - S.card = n → (S.card : ℝ) < Mc N j ρ →
      (S.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G S).card → ∃ T, GoodS G j ρ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hn hS he
      -- a larger set with many edges
      have grow : ∀ T : Finset (Fin N), S.card < T.card → (T.card : ℝ) < 2 * Mc N j ρ →
          (T.card : ℝ) * (j : ℝ) ^ (1 - 6 * ρ) ≤ (inE G T).card → ∃ T, GoodS G j ρ T := by
        intro T hlt h2 heT
        have hTN : T.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
        by_cases hT : (T.card : ℝ) < Mc N j ρ
        · exact ih (N - T.card) (by omega) T rfl hT heT
        · exact absurd heT (not_le.2 (H2 T (not_lt.1 hT) h2))
      by_cases c1 : ∀ v ∉ S, (rS G S v : ℝ) ≤ (j : ℝ) ^ (1 - 6 * ρ)
      swap
      · push Not at c1
        obtain ⟨v, hv, hr⟩ := c1
        refine grow (insert v S) (by rw [card_insert_of_notMem hv]; omega) ?_ ?_
        · rw [card_insert_of_notMem hv]
          push_cast
          have := h.M1
          linarith only [hS, this]
        · rw [card_insert_of_notMem hv]
          have : ((inE G S).card : ℝ) + rS G S v ≤ (inE G (insert v S)).card := by
            exact_mod_cast inE_insert G hv
          push_cast
          linarith only [this, he, hr]
      by_cases c2 : NormLe G j Sᶜ ((j : ℝ) ^ (-ρ))
      · exact ⟨S, hS, ⟨c1, c2⟩, he⟩
      have hex : ∃ U ⊆ Sᶜ, ∃ V ⊆ Sᶜ,
          (j : ℝ) ^ (-(2 * ρ)) * Real.sqrt (U.card * V.card) < |BUV G j U V| := by
        by_contra hc
        push Not at hc
        have hn2 := normLe_of_pairs (j := j) G Sᶜ hN (Real.rpow_nonneg hj0.le (-(2 * ρ))) hc
        refine c2 fun x y => (hn2 x y).trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
        have e : (j : ℝ) ^ (-ρ) = (j : ℝ) ^ (-(2 * ρ)) * (j : ℝ) ^ ρ := by
          rw [← Real.rpow_add hj0]; ring_nf
        have l : 4 * (1 + Real.log N) ≤ (j : ℝ) ^ ρ := by
          have := h.lg
          have := h.lem
          linarith
        have := mul_le_mul_of_nonneg_left l (Real.rpow_nonneg hj0.le (-(2 * ρ)))
        rw [e]; linarith only [this]
      obtain ⟨U, hU, V, hV, hb⟩ := hex
      have hsM : ((U ∪ V).card : ℝ) < Mc N j ρ := by
        by_contra hc
        exact absurd hb (not_lt.2 (H1 U V (not_lt.1 hc)))
      have hdis : Disjoint S (U ∪ V) := by
        rw [disjoint_left]
        intro a ha hau
        rcases mem_union.1 hau with h' | h'
        exacts [mem_compl.1 (hU h') ha, mem_compl.1 (hV h') ha]
      have hne : (U ∪ V).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro e0
        rw [union_eq_empty] at e0
        rw [e0.1] at hb
        simp [BUV] at hb
      have hd := pair_dense hG h hb hsM
      refine grow (S ∪ (U ∪ V)) ?_ ?_ ?_
      · rw [card_union_of_disjoint hdis]
        have := card_pos.2 hne
        omega
      · rw [card_union_of_disjoint hdis, Nat.cast_add]
        linarith only [hS, hsM]
      · rw [card_union_of_disjoint hdis, Nat.cast_add]
        have : ((inE G S).card : ℝ) + (inE G (U ∪ V)).card ≤ (inE G (S ∪ (U ∪ V))).card := by
          exact_mod_cast inE_union G hdis
        linarith only [this, he, hd]
  have h0 : ((∅ : Finset (Fin N)).card : ℝ) < Mc N j ρ := by
    have := h.M1
    simp only [card_empty, Nat.cast_zero]
    linarith
  exact main _ ∅ rfl h0 (by simp)

end

end BoundedDegree.Local
