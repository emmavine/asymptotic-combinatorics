module

public import Duplex.Plan.Loads

@[expose] public section

/-!
# Centres whose sums are reproduced by bounded weights

`Fits L F S Z l R δ V b f` : for all `z` in `V` together, the sum of `z` with the weights `common L f` is the sum
with some bounded weights `w`, up to a multiple at most `δ` of `b z`.
If this fails, a separation gives one function of `V` at which the sum is smaller than all sums with bounded weights.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

/-- Separation of a linear form from a compact convex set of linear forms, on a space of functions. -/
theorem separate {M Y : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [Fintype Y] {K : Set M}
    (hK : Convex ℝ K) (hc : IsCompact K) (V : Submodule ℝ (Y → ℝ)) (T : M →ₗ[ℝ] (Y → ℝ) →ₗ[ℝ] ℝ)
    (hT : ∀ z, Continuous fun W => T W z) (t : (Y → ℝ) →ₗ[ℝ] ℝ) (h : ∀ W ∈ K, ∃ z ∈ V, T W z ≠ t z) :
    ∃ z ∈ V, ∀ W ∈ K, t z < T W z := by
  classical
  let e := Module.finBasis ℝ V
  let A : M →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := LinearMap.pi fun i => T.flip (e i)
  have hA : Continuous A := continuous_pi fun i => hT (e i)
  have hno : (fun i => t (e i)) ∉ A '' K := by
    rintro ⟨W, hW, hWt⟩
    obtain ⟨z, hz, hne⟩ := h W hW
    apply hne
    have h2 : z = ∑ i, e.repr ⟨z, hz⟩ i • (e i : Y → ℝ) := by
      refine (congrArg Subtype.val (e.sum_repr ⟨z, hz⟩)).symm.trans ?_
      rw [Submodule.coe_sum]
      rfl
    rw [h2, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    congr 1
    exact congrFun hWt i
  obtain ⟨g, u, h1, h2⟩ := geometric_hahn_banach_point_closed (hK.linear_image A) (hc.image hA).isClosed hno
  have hg (y : Fin (Module.finrank ℝ V) → ℝ) : g y = ∑ i, y i * g (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (y i) = y i • (Pi.single i 1 : Fin (Module.finrank ℝ V) → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  refine ⟨∑ i, g (Pi.single i 1) • (e i : Y → ℝ), V.sum_mem fun i _ => V.smul_mem _ (e i).2, fun W hW => ?_⟩
  have h3 := h1.trans (h2 _ ⟨W, hW, rfl⟩)
  rw [hg, hg] at h3
  simp only [map_sum, map_smul, smul_eq_mul]
  calc _ = ∑ i, t (e i) * g (Pi.single i 1) := sum_congr rfl fun i _ => mul_comm _ _
    _ < _ := h3
    _ = _ := sum_congr rfl fun i _ => mul_comm _ _

variable {n : ℕ}

/-- **Bounded weights for a centre.** The weights lie between `l` and `R + l` times `prob` on the free cells.
On the cells of `v ∈ Z` they have sum two and lie between `l` and `R + l` times twice the normalized `prob`. -/
def Fits (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (l R δ : ℝ) (V : Submodule ℝ (Cell n → ℝ))
    (b : (Cell n → ℝ) →ₗ[ℝ] ℝ) (f : Cell n) : Prop :=
  ∃ (w : Cell n → ℝ) (β : ℝ), |β| ≤ δ ∧
    (∀ z ∈ V, ∑ e ∈ S, common L f e * z e = ∑ e ∈ S, w e * z e + β * b z) ∧
    (∀ e ∈ free L S Z, l * prob L F e ≤ w e ∧ w e ≤ (R + l) * prob L F e) ∧
    (∀ v ∈ Z, ∑ e ∈ single L S Z v, w e = 2) ∧
    ∀ v ∈ Z, ∀ e ∈ single L S Z v, 2 * l * (prob L F e / mass L F S Z v) ≤ w e ∧
      w e ≤ 2 * (R + l) * (prob L F e / mass L F S Z v)

/-- The bounds on the weights, for all cells. -/
def bound (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (c : ℝ) (e : Cell n) : ℝ :=
  if e ∈ free L S Z then c * prob L F e else
    ∑ v ∈ Z, if e ∈ single L S Z v then 2 * c * (prob L F e / mass L F S Z v) else 0

/-- Gluing a function on the free cells and functions on the cells of the extra letters. -/
def glue (L : Square n) (S : Finset (Cell n)) (Z : Finset (Letter n)) (u : Cell n → ℝ) (y : Letter n → Cell n → ℝ) (e : Cell n) : ℝ :=
  if e ∈ free L S Z then u e else ∑ v ∈ Z, if e ∈ single L S Z v then y v e else 0

variable {L : Square n} {F S : Finset (Cell n)} {Z : Finset (Letter n)}

theorem glue_free (u : Cell n → ℝ) (y : Letter n → Cell n → ℝ) {e : Cell n} (he : e ∈ free L S Z) :
    glue L S Z u y e = u e := if_pos he

theorem glue_single (u : Cell n → ℝ) (y : Letter n → Cell n → ℝ) {v : Letter n} (hv : v ∈ Z) {e : Cell n}
    (he : e ∈ single L S Z v) : glue L S Z u y e = y v e := by
  rw [glue, if_neg (not_free he), sum_eq_single_of_mem v hv fun v' _ hne => if_neg fun h => hne (single_unique h he), if_pos he]

theorem glue_mono {u u' : Cell n → ℝ} {y y' : Letter n → Cell n → ℝ} (h : ∀ e ∈ free L S Z, u e ≤ u' e)
    (h' : ∀ v ∈ Z, ∀ e ∈ single L S Z v, y v e ≤ y' v e) : glue L S Z u y ≤ glue L S Z u' y' := fun e => by
  unfold glue
  split_ifs with he
  · exact h e he
  · refine sum_le_sum fun v hv => ?_
    split_ifs with h1
    · exact h' v hv e h1
    · exact le_rfl

theorem bound_eq (c : ℝ) : bound L F S Z c =
    glue L S Z (fun e => c * prob L F e) fun v e => 2 * c * (prob L F e / mass L F S Z v) := rfl

/-- The set of the allowed weights. -/
def Allowed (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (l R δ : ℝ) : Set ((Cell n → ℝ) × ℝ) :=
  (Set.Icc (bound L F S Z l) (bound L F S Z (R + l)) ∩ ⋂ v ∈ Z, {w | ∑ e ∈ single L S Z v, w e = 2}) ×ˢ Set.Icc (-δ) δ

theorem allowed_compact (l R δ : ℝ) : IsCompact (Allowed L F S Z l R δ) := by
  refine (isCompact_Icc.inter_right ?_).prod isCompact_Icc
  exact isClosed_biInter fun v _ => isClosed_eq (by fun_prop) continuous_const

theorem allowed_convex (l R δ : ℝ) : Convex ℝ (Allowed L F S Z l R δ) := by
  refine ((convex_Icc _ _).inter (convex_iInter₂ fun v _ => ?_)).prod (convex_Icc _ _)
  intro x hx y hy a b _ _ hab
  rw [Set.mem_setOf_eq] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx, hy, ← add_mul, hab, one_mul]

/-- The sum with given weights. -/
def evaluate (S : Finset (Cell n)) (b : (Cell n → ℝ) →ₗ[ℝ] ℝ) : ((Cell n → ℝ) × ℝ) →ₗ[ℝ] (Cell n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun W z => ∑ e ∈ S, W.1 e * z e + W.2 * b z)
    (fun W W' z => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]; ring)
    (fun c W z => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc])
    (fun W z z' => by simp only [map_add, Pi.add_apply, mul_add, sum_add_distrib]; ring)
    (fun c W z => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
      congr 1
      · exact sum_congr rfl fun e _ => by ring
      · ring)

theorem evaluate_apply (b : (Cell n → ℝ) →ₗ[ℝ] ℝ) (W : (Cell n → ℝ) × ℝ) (z : Cell n → ℝ) :
    evaluate S b W z = ∑ e ∈ S, W.1 e * z e + W.2 * b z := rfl

/-- The sum of a centre. -/
def centreSum (L : Square n) (S : Finset (Cell n)) (f : Cell n) : (Cell n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ e ∈ S, common L f e * z e
  map_add' y z := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun e _ => by ring

theorem centreSum_apply (f : Cell n) (z : Cell n → ℝ) : centreSum L S f z = ∑ e ∈ S, common L f e * z e := rfl

/-- The least sum with allowed weights is attained. -/
theorem exists_least (hv : ∀ v ∈ Z, 0 < mass L F S Z v) {l R δ : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hR : 1 < R) (hδ : 0 ≤ δ)
    (b : (Cell n → ℝ) →ₗ[ℝ] ℝ) {z : Cell n → ℝ} (hz : ∀ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * z e = 0) :
    ∃ W ∈ Allowed L F S Z l R δ, evaluate S b W z = l * ∑ e ∈ free L S Z, prob L F e * z e - debt L F S Z R z +
      2 * (1 - l) * ∑ v ∈ Z, lowest L F S Z R v z - δ * |b z| := by
  choose! ν hν hν' using fun v (h : v ∈ Z) => exists_low (share_nonneg (hv v h)) (share_sum (hv v h)) hR.le z
  have hR0 : 0 < R := by linarith
  let u (e : Cell n) : ℝ := l * prob L F e + if z e < 0 then R * prob L F e else 0
  let y (v : Letter n) (e : Cell n) : ℝ := 2 * (l * (prob L F e / mass L F S Z v) + (1 - l) * ν v e)
  refine ⟨(glue L S Z u y, if 0 ≤ b z then -δ else δ), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [bound_eq]
    refine glue_mono (fun e _ => ?_) fun v h e _ => ?_
    · have := mul_nonneg hR0.le (prob_nonneg (L := L) (F := F) e)
      simp only [u]
      split_ifs <;> linarith
    · have := mul_nonneg (sub_nonneg.mpr hl1) ((admissible_iff.mp (hν v h)).1 e)
      simp only [y]
      linarith
  · rw [bound_eq]
    refine glue_mono (fun e _ => ?_) fun v h e he => ?_
    · have := mul_nonneg hR0.le (prob_nonneg (L := L) (F := F) e)
      simp only [u]
      split_ifs <;> linarith
    · have h1 := (admissible_iff.mp (hν v h)).2.1 e he
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl1)
      have h3 := mul_nonneg hl (mul_nonneg hR0.le (share_nonneg (hv v h) e he))
      simp only [y]
      linarith
  · refine Set.mem_iInter₂.mpr fun v h => ?_
    change ∑ e ∈ single L S Z v, glue L S Z u y e = 2
    rw [sum_congr rfl fun e he => glue_single u y h he, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
      share_sum (hv v h), (admissible_iff.mp (hν v h)).2.2.2]
    ring
  · change (if 0 ≤ b z then -δ else δ) ∈ _
    split_ifs
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  · rw [evaluate_apply, split_sum (L := L) (Z := Z)]
    have h1 : ∑ e ∈ free L S Z, glue L S Z u y e * z e = l * ∑ e ∈ free L S Z, prob L F e * z e - debt L F S Z R z := by
      rw [debt, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun e he => ?_
      rw [glue_free u y he]
      simp only [u]
      split_ifs with h
      · rw [max_eq_left (by linarith)]
        ring
      · rw [max_eq_right (by linarith)]
        ring
    have h2 : ∑ v ∈ Z, ∑ e ∈ single L S Z v, glue L S Z u y e * z e = 2 * (1 - l) * ∑ v ∈ Z, lowest L F S Z R v z := by
      rw [mul_sum]
      refine sum_congr rfl fun v h => ?_
      rw [sum_congr rfl fun e he => by rw [glue_single u y h he]]
      have h3 : ∀ e ∈ single L S Z v, y v e * z e =
          2 * l * (prob L F e / mass L F S Z v * z e) + 2 * (1 - l) * (ν v e * z e) := fun e _ => by
        simp only [y]
        ring
      rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, ← mul_sum, share_mean (hv v h) (hz v h), lowest, hν' v h]
      ring
    have h4 : (if 0 ≤ b z then -δ else δ) * b z = -(δ * |b z|) := by
      split_ifs with h
      · rw [abs_of_nonneg h]
        ring
      · rw [abs_of_neg (not_le.mp h)]
        ring
    change ∑ e ∈ free L S Z, glue L S Z u y e * z e + ∑ v ∈ Z, ∑ e ∈ single L S Z v, glue L S Z u y e * z e +
      (if 0 ≤ b z then -δ else δ) * b z = _
    rw [h1, h2, h4]
    ring

/-- **A centre which does not fit** has a small sum at all positive multiples of one function of `V`. -/
theorem exists_small (hv : ∀ v ∈ Z, 0 < mass L F S Z v) {l R δ : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hR : 1 < R) (hδ : 0 ≤ δ)
    {V : Submodule ℝ (Cell n → ℝ)} {b : (Cell n → ℝ) →ₗ[ℝ] ℝ}
    (hV : ∀ z ∈ V, ∀ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * z e = 0) {f : Cell n} (hf : ¬ Fits L F S Z l R δ V b f) :
    ∃ z ∈ V, z ≠ 0 ∧ ∀ t : ℝ, 0 < t → centreSum L S f (t • z) ≤ l * ∑ e ∈ free L S Z, prob L F e * (t • z) e -
      debt L F S Z R (t • z) + 2 * (1 - l) * ∑ v ∈ Z, lowest L F S Z R v (t • z) - δ * |b (t • z)| := by
  obtain ⟨z, hz, h⟩ := separate (allowed_convex l R δ) (allowed_compact (L := L) (F := F) (S := S) (Z := Z) l R δ) V
    (evaluate S b) (fun z => by simp only [evaluate_apply]; fun_prop) (centreSum L S f) (by
      by_contra! hc
      obtain ⟨W, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      refine hf ⟨W.1, W.2, abs_le.mpr h4, fun z hz => (h5 z hz).symm, fun e he => ?_, Set.mem_iInter₂.mp h3,
        fun v hv' e he => ?_⟩
      · have h6 := h1 e
        have h7 := h2 e
        rw [bound_eq, glue_free _ _ he] at h6 h7
        exact ⟨h6, h7⟩
      · have h6 := h1 e
        have h7 := h2 e
        rw [bound_eq, glue_single _ _ hv' he] at h6 h7
        exact ⟨h6, h7⟩)
  refine ⟨z, hz, ?_, fun t ht => ?_⟩
  · rintro rfl
    obtain ⟨W, hW, -⟩ := exists_least (δ := δ) hv hl hl1 hR hδ b (hV 0 V.zero_mem)
    simpa using h W hW
  · obtain ⟨W, hW, h1⟩ := exists_least (δ := δ) hv hl hl1 hR hδ b (hV (t • z) (V.smul_mem t hz))
    rw [← h1, map_smul, map_smul]
    exact mul_le_mul_of_nonneg_left (h W hW).le ht.le

end

end Duplex.Plan
