module

public import Decomp.Sector.Flow
public import Decomp.Sector.Final

@[expose] public section

/-!
# Quadratic forms on the slow functions

* `slow_mass`: a centred slow function has little mass on sets which are spread out by the walk.
* `forms_initial`: concentration of a sum of random positive forms on the centred slow functions, for the initial draw.
* `hit_tail`: the places near the redrawn variables are spread out.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Sector

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Realization.Slicing

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {P : FinProd}
  {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- The value of a quadratic form given by a matrix. -/
def qf {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (g : ι → ℝ) : ℝ := g ⬝ᵥ (M *ᵥ g)

/-- **Slow functions** (Lemma 5.5 of the article). -/
theorem slow_mass (h : IsWeakSector a B D nn n Y) (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {g : α ⊕ β → ℝ}
    (hg : g ∈ slowSpace (placeWalk Y) θ) (h0 : ∑ x, g x = 0) {u : α ⊕ β → ℝ} (u0 : ∀ x, 0 ≤ u x) {mx : ℝ} (mx0 : 0 ≤ mx)
    (hmx : ∀ y, ((Mw Y ^ j) *ᵥ u) y ≤ mx) : ∑ x, u x * g x ^ 2 ≤ mx * ((θ⁻¹ ^ j) ^ 2 * ((n : ℝ) ^ B * En Y g)) := by
  obtain ⟨E⟩ := exists_basis Y
  obtain ⟨v, hv, hv'⟩ := E.invert hθ j hg
  have h1 := mass_le h.bisto j u v u0 hmx
  rw [hv] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_left (h.centred hn h0) (sq_nonneg _))) mx0)

/-- Coordinates on the centred slow functions, orthonormal for the energy. -/
lemma centred_coords (h : IsWeakSector a B D nn n Y) (hn : 1 ≤ n) {θ : ℝ} (hθ1 : θ ≤ 1) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (w : Matrix (α ⊕ β) m ℝ), Fintype.card m ≤ Fintype.card (α ⊕ β) ∧
      (∀ d : m → ℝ, w *ᵥ d ∈ slowSpace (placeWalk Y) θ ∧ ∑ x, (w *ᵥ d) x = 0 ∧ En Y (w *ᵥ d) ≤ ∑ i, d i ^ 2) ∧
      ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 → ∃ d : m → ℝ, ∑ i, d i ^ 2 = En Y g ∧ w *ᵥ d = g := by
  obtain ⟨m, _, _, w, h1, h2, h3, h4⟩ := slow_coords h.bisto hθ1 (rpow_pos hn (-B)) h.gapQ
  obtain ⟨E⟩ := exists_basis Y
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card (α ⊕ β) := ⟨_, rfl⟩
  set mean : m → ℝ := fun i => (∑ x, w i x) / c with hmean
  set w' : Matrix (α ⊕ β) m ℝ := fun x i => w i x - mean i with hw'
  have e : ∀ d x, (w' *ᵥ d) x = (∑ i, d i * w i x) - ∑ i, d i * mean i := by
    intro d x
    change ∑ i, w' x i * d i = _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [hw']; ring
  have cen : ∀ d, ∑ x, (w' *ᵥ d) x = 0 := by
    intro d
    change ∑ x, ∑ i, w' x i * d i = 0
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul]
    have : ∑ x, w' x i = 0 := by
      simp only [hw', sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hmean]
      rcases isEmpty_or_nonempty (α ⊕ β) with he | he
      · simp
      · have : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
        rw [← hc]; field_simp; ring
    rw [this, zero_mul]
  refine ⟨m, inferInstance, inferInstance, w', h1, fun d => ⟨?_, cen d, ?_⟩, fun g hg g0 => ?_⟩
  · have : w' *ᵥ d = (fun x => ∑ i, d i * w i x) - fun _ => ∑ i, d i * mean i := funext fun x => e d x
    rw [this]
    exact Submodule.sub_mem _ (h2 d) (E.const_mem h.bisto hθ1 _)
  · rw [← Q1_eq_En, Q1_shift (W := Y) (w' *ᵥ d) (fun x => ∑ i, d i * w i x) (-∑ i, d i * mean i) fun x => by rw [e]; ring]
    exact h3 d
  · obtain ⟨d, d1, d2⟩ := h4 g hg
    refine ⟨d, by rw [d1, Q1_eq_En], ?_⟩
    have diff : ∀ x y, g x - (w' *ᵥ d) x = g y - (w' *ᵥ d) y := fun x y => by
      have := d2 x y
      rw [e, e]; linarith
    funext x
    have s : ∑ y, (g y - (w' *ᵥ d) y) = 0 := by rw [sum_sub_distrib, g0, cen, sub_zero]
    rw [sum_congr rfl fun y _ => diff y x, sum_const, card_univ, nsmul_eq_mul] at s
    have : (Fintype.card (α ⊕ β) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨x⟩).ne'
    linarith [(mul_eq_zero.1 s).resolve_left this]

set_option maxHeartbeats 800000 in
/-- **Concentration on the slow functions, initial draw.** The forms `X k` are positive, read the variables `reads k`, and are at most
`K` times the mass on `T k`. Each place lies in at most `cv` sets `T k`, and `d` bounds the number of forms sharing a variable with a given one. -/
theorem forms_initial (h : IsWeakSector a B D nn n Y) (hn : 1 ≤ n) {θ : ℝ} (hθ1 : θ ≤ 1) {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : κ → P.Outcome → Matrix (α ⊕ β) (α ⊕ β) ℝ) (T : κ → Finset (α ⊕ β)) (reads : κ → Finset P.ι)
    (hX : ∀ k ω, (X k ω).PosSemidef) (hd : ∀ k, P.DependsOn (X k) ↑(reads k)) {K cv z t : ℝ} {d q : ℕ} (K0 : 0 < K) (cv0 : 0 < cv)
    (z0 : 0 ≤ z) (hXT : ∀ k ω g, qf (X k ω) g ≤ K * ∑ x ∈ T k, g x ^ 2) (hcv : ∀ x, (#(univ.filter fun k => x ∈ T k) : ℝ) ≤ cv)
    (hz : ∀ k, ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 → ∑ x ∈ T k, g x ^ 2 ≤ z * En Y g)
    (hdeg : ∀ k, #(univ.filter fun l => ¬ Disjoint (reads k) (reads l)) ≤ d) (ht : 0 ≤ t) (hq : 2 ≤ q) :
    P.prob (fun ω => ¬ ∀ g ∈ slowSpace (placeWalk Y) θ, ∑ x, g x = 0 →
        |∑ k, (qf (X k ω) g - P.expect fun ω => qf (X k ω) g)| ≤ K * cv * (n : ℝ) ^ B * ((d + 1 : ℕ) * t) * En Y g)
      ≤ (d + 1 : ℕ) * (2 * Fintype.card (α ⊕ β) * ((1 + 4 * q * (z / (cv * (n : ℝ) ^ B))) / (1 + t)) ^ q) := by
  classical
  obtain ⟨m, _, _, w, mcard, wV, wsur⟩ := centred_coords h hn hθ1
  have b0 := rpow_pos hn B
  set M : ℝ := K * cv * (n : ℝ) ^ B with hM
  have M0 : 0 < M := by positivity
  set A : κ → Matrix m m ℝ := fun k => M⁻¹ • (wᵀ * diagonal (fun x => if x ∈ T k then K else 0) * w) with hA
  set Z : κ → P.Outcome → Matrix m m ℝ := fun k ω => M⁻¹ • (wᵀ * X k ω * w) with hZ
  have pull : ∀ (N : Matrix (α ⊕ β) (α ⊕ β) ℝ) (c : m → ℝ), c ⬝ᵥ ((M⁻¹ • (wᵀ * N * w)) *ᵥ c) = M⁻¹ * qf N (w *ᵥ c) := by
    intro N c
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rfl
  have qA : ∀ k c, c ⬝ᵥ (A k *ᵥ c) = M⁻¹ * (K * ∑ x ∈ T k, (w *ᵥ c) x ^ 2) := by
    intro k c
    rw [hA]; simp only
    rw [pull]
    congr 1
    unfold qf dotProduct
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ T k)]
    rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ T k) fun x hx => by rw [mulVec_diagonal, if_neg (mem_filter.1 hx).2]; ring, add_zero,
      filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun x hx => by rw [mulVec_diagonal, if_pos hx]; ring
  have hsym : ∀ N : Matrix (α ⊕ β) (α ⊕ β) ℝ, N.IsHermitian → (M⁻¹ • (wᵀ * N * w)).IsHermitian := by
    intro N hN
    have h1 := isHermitian_conjTranspose_mul_mul w hN
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    exact h1.smul (IsSelfAdjoint.all _)
  have hermA : ∀ k, (A k).IsHermitian := fun k => hsym _ (isHermitian_diagonal _)
  have hermZ : ∀ k ω, (Z k ω).IsHermitian := fun k ω => hsym _ (hX k ω).1
  have En0 := fun c => En_nonneg h.bisto.nonneg (w *ᵥ c)
  have fail := forms_sampling P (fun k i => i ∈ reads k) Z A (η := z / (cv * (n : ℝ) ^ B)) (t := t) (q := q) (χ := d + 1)
    (fun k ω ω' e => by simp only [hZ]; rw [hd k ω ω' fun i hi => e i hi])
    (fun k ω => by
      have h1 := (hX k ω).conjTranspose_mul_mul_same w
      rw [conjTranspose_eq_transpose_of_trivial] at h1
      exact h1.smul (inv_nonneg.2 M0.le))
    (fun k ω => psd_of_quad (hermA k) (hermZ k ω) fun c => by
      rw [qA, hZ]; simp only
      rw [pull]
      exact mul_le_mul_of_nonneg_left (hXT k ω _) (inv_nonneg.2 M0.le))
    (fun k => psd_of_quad ((isHermitian_one).smul (IsSelfAdjoint.all _)) (hermA k) fun c => by
      rw [qA, quad_one]
      obtain ⟨c1, c2, c3⟩ := wV c
      have h1 := (hz k _ c1 c2).trans (mul_le_mul_of_nonneg_left c3 z0)
      have e : z / (cv * (n : ℝ) ^ B) = M⁻¹ * (K * z) := by rw [hM]; field_simp
      rw [e, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 K0.le) (inv_nonneg.2 M0.le))
    (by
      refine psd_of_quad isHermitian_one (herm_sum _ _ fun k _ => hermA k) fun c => ?_
      rw [quad_sum, one_mulVec, sum_congr rfl fun k _ => qA k c, ← mul_sum, ← mul_sum]
      obtain ⟨c1, c2, c3⟩ := wV c
      have s1 : ∑ k, ∑ x ∈ T k, (w *ᵥ c) x ^ 2 ≤ cv * ∑ x, (w *ᵥ c) x ^ 2 := by
        have e : ∑ k, ∑ x ∈ T k, (w *ᵥ c) x ^ 2 = ∑ x, (#(univ.filter fun k => x ∈ T k) : ℝ) * (w *ᵥ c) x ^ 2 := by
          have : ∀ k, ∑ x ∈ T k, (w *ᵥ c) x ^ 2 = ∑ x, if x ∈ T k then (w *ᵥ c) x ^ 2 else 0 := fun k => by
            rw [sum_ite_mem, univ_inter]
          simp only [this]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
        rw [e, mul_sum]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hcv x) (sq_nonneg _)
      have s2 := (h.centred hn c2).trans (mul_le_mul_of_nonneg_left c3 b0.le)
      have e : c ⬝ᵥ c = ∑ i, c i ^ 2 := sum_congr rfl fun i _ => (sq _).symm
      rw [e, inv_mul_le_iff₀ M0, hM]
      calc K * ∑ k, ∑ x ∈ T k, (w *ᵥ c) x ^ 2 ≤ K * (cv * ((n : ℝ) ^ B * ∑ i, c i ^ 2)) :=
            mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left s2 cv0.le)) K0.le
        _ = _ := by ring)
    (div_nonneg z0 (by positivity)) ht hq
  obtain ⟨col, hcol⟩ := greedy (fun k l : κ => ¬ Disjoint (reads k) (reads l)) (fun _ _ c => fun c' => c c'.symm) d univ (fun k _ => hdeg k)
  have fail := fail col fun k l ne hc i h1 h2 => hcol k (mem_univ _) l (mem_univ _) ne (not_disjoint_iff.2 ⟨i, h1, h2⟩) hc
  refine le_trans (prob_mono' P fun ω bad => ?_) (fail.trans ?_)
  · refine fun good => bad fun g hg g0 => ?_
    obtain ⟨c, c1, rfl⟩ := wsur g hg g0
    have h1 := good c
    have e1 : ∀ k, c ⬝ᵥ (Z k ω *ᵥ c) - P.expect (fun y => c ⬝ᵥ (Z k y *ᵥ c))
        = M⁻¹ * (qf (X k ω) (w *ᵥ c) - P.expect fun ω => qf (X k ω) (w *ᵥ c)) := by
      intro k
      simp only [hZ, pull]
      rw [expect_cmul]; ring
    rw [sum_congr rfl fun k _ => e1 k, ← mul_sum, abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_le_iff₀ M0, c1] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  · have r0 : 0 ≤ ((1 + 4 * q * (z / (cv * (n : ℝ) ^ B))) / (1 + t)) ^ q :=
      pow_nonneg (div_nonneg (add_nonneg zero_le_one (mul_nonneg (by positivity) (div_nonneg z0 (by positivity)))) (by linarith)) _
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ r0) (Nat.cast_nonneg _)
    have : (Fintype.card m : ℝ) ≤ Fintype.card (α ⊕ β) := by exact_mod_cast mcard
    linarith

/-! ## The places near the redrawn variables -/

/-- The places of the sets `T k` for which a variable of `reads k` is in `R`. -/
def hitSet {κ : Type} [Fintype κ] (reads : κ → Finset P.ι) (T : κ → Finset (α ⊕ β)) (R : Finset P.ι) : Finset (α ⊕ β) := by
  classical exact (univ.filter fun k => ¬ Disjoint R (reads k)).biUnion T

variable {J : P.Outcome × P.Outcome × Finset P.ι → ℝ} {s : ℕ} {G : ℝ}

open Classical in
/-- **The places near the redrawn variables are spread out.** -/
theorem hit_tail (hY : Bistochastic₂ Y) (R : Resampled P s G J) (s0 : 0 < s) (G0 : 0 ≤ G) {κ : Type} [Fintype κ]
    (reads : κ → Finset P.ι) (T : κ → Finset (α ⊕ β)) (j : ℕ) {ε e₁ e₂ c₁ c₂ m δ : ℝ} (he : ∀ u v, (Mw Y ^ j) u v ≤ ε) (ε0 : 0 ≤ ε)
    (h1 : ∀ k, (#(reads k) : ℝ) ≤ e₁) (h2 : ∀ i, (#(univ.filter fun k => i ∈ reads k) : ℝ) ≤ e₂) (h3 : ∀ k, (#(T k) : ℝ) ≤ c₁)
    (h4 : ∀ x, (#(univ.filter fun k => x ∈ T k) : ℝ) ≤ c₂) (e10 : 0 < e₁) (c20 : 0 < c₂) (c10 : 0 ≤ c₁) (m0 : 0 < m)
    (hm : e₂ * (c₁ * ε) ≤ m * (e₁ * c₂)) (hδ : 16 * G ≤ δ) :
    redrawnProb J (fun Rd => ¬ ∀ x, ((Mw Y ^ j) *ᵥ ind (hitSet reads T Rd)) x ≤ e₁ * c₂ * δ)
      ≤ Fintype.card (α ⊕ β) * Real.exp (-δ / (8 * s * m)) := by
  unfold redrawnProb
  have N0 : 0 < e₁ * c₂ := mul_pos e10 c20
  set c : α ⊕ β → P.ι → ℝ := fun x i => (∑ k, if i ∈ reads k then ∑ y ∈ T k, (Mw Y ^ j) x y else 0) / (e₁ * c₂) with hc
  have P0 := Mpow_nonneg hY j
  have c0 : ∀ x i, 0 ≤ c x i := fun x i => div_nonneg (sum_nonneg fun k _ => by
    split_ifs; exacts [sum_nonneg fun y _ => P0 x y, le_rfl]) N0.le
  have csum : ∀ x, ∑ i, c x i ≤ 1 := by
    intro x
    simp only [hc]
    rw [← sum_div, div_le_one N0, sum_comm]
    calc ∑ k, ∑ i, (if i ∈ reads k then ∑ y ∈ T k, (Mw Y ^ j) x y else 0) ≤ ∑ k, e₁ * ∑ y ∈ T k, (Mw Y ^ j) x y := sum_le_sum fun k _ => by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (h1 k) (sum_nonneg fun y _ => P0 x y)
      _ = e₁ * ∑ y, (#(univ.filter fun k => y ∈ T k) : ℝ) * (Mw Y ^ j) x y := by
          rw [← mul_sum]
          congr 1
          have : ∀ k, ∑ y ∈ T k, (Mw Y ^ j) x y = ∑ y, if y ∈ T k then (Mw Y ^ j) x y else 0 := fun k => by rw [sum_ite_mem, univ_inter]
          simp only [this]
          rw [sum_comm]
          exact sum_congr rfl fun y _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ e₁ * ∑ y, c₂ * (Mw Y ^ j) x y := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h4 y) (P0 x y)) e10.le
      _ = e₁ * c₂ := by rw [← mul_sum, Mpow_row hY, mul_one]
  have cmax : ∀ x i, c x i ≤ m := by
    intro x i
    simp only [hc]
    rw [div_le_iff₀ N0]
    refine le_trans ?_ hm
    rw [← sum_filter]
    calc ∑ k ∈ univ.filter (fun k => i ∈ reads k), ∑ y ∈ T k, (Mw Y ^ j) x y ≤ ∑ _k ∈ univ.filter (fun k => i ∈ reads k), c₁ * ε :=
          sum_le_sum fun k _ => (sum_le_card_nsmul _ _ ε fun y _ => he x y).trans (by
            rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (h3 k) ε0)
      _ ≤ e₂ * (c₁ * ε) := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (h2 i) (mul_nonneg c10 ε0)
  have low : ∀ x (Rd : Finset P.ι), ((Mw Y ^ j) *ᵥ ind (hitSet reads T Rd)) x ≤ e₁ * c₂ * ∑ i ∈ Rd, c x i := by
    intro x Rd
    have e : e₁ * c₂ * ∑ i ∈ Rd, c x i = ∑ k, ∑ i ∈ Rd, if i ∈ reads k then ∑ y ∈ T k, (Mw Y ^ j) x y else 0 := by
      simp only [hc]
      rw [← sum_div, mul_div_cancel₀ _ N0.ne', sum_comm]
    rw [e]
    change ∑ y, (Mw Y ^ j) x y * ind (hitSet reads T Rd) y ≤ _
    have e2 : ∑ y, (Mw Y ^ j) x y * ind (hitSet reads T Rd) y = ∑ y ∈ hitSet reads T Rd, (Mw Y ^ j) x y := by
      simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [e2]
    unfold hitSet
    refine (sum_biUnion_le _ _ _ fun y => P0 x y).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun k _ => ?_
    have nn : ∀ i ∈ Rd, 0 ≤ if i ∈ reads k then ∑ y ∈ T k, (Mw Y ^ j) x y else 0 := fun i _ => by
      split_ifs; exacts [sum_nonneg fun y _ => P0 x y, le_rfl]
    by_cases hdis : Disjoint Rd (reads k)
    · rw [if_neg (not_not.2 hdis)]; exact sum_nonneg nn
    · rw [if_pos hdis]
      obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 hdis
      exact (if_pos hi').symm.le.trans (single_le_sum nn hi)
  calc _ ≤ ∑ o, ∑ x, if δ ≤ ∑ i ∈ o.2.2, c x i then J o else 0 := by
        refine sum_le_sum fun o _ => ?_
        have nn : ∀ x ∈ (univ : Finset (α ⊕ β)), 0 ≤ if δ ≤ ∑ i ∈ o.2.2, c x i then J o else 0 := fun x _ => by
          split_ifs; exacts [R.nonneg o, le_rfl]
        by_cases hb : ∀ x, ((Mw Y ^ j) *ᵥ ind (hitSet reads T o.2.2)) x ≤ e₁ * c₂ * δ
        · rw [if_neg (not_not.2 hb)]; exact sum_nonneg nn
        · rw [if_pos hb]
          push Not at hb
          obtain ⟨x, hx⟩ := hb
          have : δ ≤ ∑ i ∈ o.2.2, c x i := (lt_of_mul_lt_mul_left (hx.trans_le (low x _)) N0.le).le
          exact (if_pos this).symm.le.trans (single_le_sum nn (mem_univ x))
    _ ≤ ∑ _x : α ⊕ β, Real.exp (-δ / (8 * s * m)) := by
        rw [sum_comm]
        exact sum_le_sum fun x _ => touched_tail R.nonneg R.touched s0 G0 (c x) (c0 x) (csum x) m m0 (cmax x) δ hδ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
where
  sum_biUnion_le {κ : Type} (S : Finset κ) (T : κ → Finset (α ⊕ β)) (f : α ⊕ β → ℝ) (f0 : ∀ y, 0 ≤ f y) :
      ∑ y ∈ S.biUnion T, f y ≤ ∑ k ∈ S, ∑ y ∈ T k, f y := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      rw [biUnion_insert, sum_insert hk]
      have := sum_union_inter (s₁ := T k) (s₂ := S.biUnion T) (f := f)
      have h0 : 0 ≤ ∑ y ∈ T k ∩ S.biUnion T, f y := sum_nonneg fun y _ => f0 y
      linarith

end

end Decomp.Sector
