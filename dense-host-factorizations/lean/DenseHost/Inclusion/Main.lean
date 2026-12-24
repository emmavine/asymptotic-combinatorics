module

public import DenseHost.Inclusion.Section8

@[expose] public section

/-!
# Proposition 8.1 from the weak form of Lemma 7.3

The three regimes of the article: `k = min (j, g - j) < N^(1-α)` with the factor `A` itself (`delta_a`) or its complement
(`delta_b`), and `k ≥ N^(1-α)` (`delta_c`).
-/

namespace DenseHost.Motifs

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch
open scoped Classical Topology

noncomputable section

variable {N g j k L t : ℕ} {G : SimpleGraph (Fin N)} {f : Bool} {cf : Motif L → ℝ} {s : ℝ}

/-- The hypotheses shared by the three defect bounds. -/
structure Env (G : SimpleGraph (Fin N)) (g j k L t : ℕ) (f : Bool) (cf : Motif L → ℝ) (s c1 P : ℝ) : Prop where
  ctx : Ctx G g j k f
  hN : 0 < N
  hk : 0 < k
  hjn : 2 * t + 2 ≤ j
  hcf : ∀ F, |cf F| ≤ 1
  hs : 0 ≤ s
  hsC : s * C1 L (2 * t) ≤ (j : ℝ) ^ 2
  hc : 0 < c1
  hc1 : c1 ≤ 1
  hgN : c1 * N ≤ g
  hgle : g ≤ N
  hP : 1 ≤ P
  pres : ∀ E : Finset (Sym2 (Fin N)), E.card ≤ 2 * L + t →
    wIn G k (rho G f cf j s) E ≤ (P * ((k : ℝ) / g)) ^ E.card * wIn G k (rho G f cf j s) ∅

namespace Env

variable {c1 P : ℝ}

lemma facts (h : Env G g j k L t f cf s c1 P) :
    0 < g ∧ 0 < g - k ∧ k ≤ g - k ∧ c1 * N ≤ 2 * ((g - k : ℕ) : ℝ) ∧ (N : ℝ) * ((k : ℝ) / g) ≤ c1⁻¹ * k ∧
      (k : ℝ) / g ≤ 1 := by
  have h1 := h.ctx.le
  have h2 := h.hk
  have hg : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨hg, by omega, by omega, ?_, ?_, ?_⟩
  · have : (g : ℝ) ≤ 2 * ((g - k : ℕ) : ℝ) := by exact_mod_cast (show g ≤ 2 * (g - k) by omega)
    exact h.hgN.trans this
  · have h3 : (N : ℝ) / g ≤ c1⁻¹ := by
      rw [div_le_iff₀ hgr, inv_mul_eq_div, le_div_iff₀ h.hc, mul_comm]; exact h.hgN
    have h5 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) k)
    refine le_trans (le_of_eq ?_) h5
    ring
  · rw [div_le_one hgr]; exact_mod_cast (show k ≤ g by omega)

/-- `N / (g - k) ≤ 2 / c1`. -/
lemma ratio (h : Env G g j k L t f cf s c1 P) : (N : ℝ) / ((g - k : ℕ) : ℝ) ≤ 2 / c1 := by
  obtain ⟨-, hl, -, h4, -, -⟩ := h.facts
  have hl' : (0 : ℝ) < ((g - k : ℕ) : ℝ) := by exact_mod_cast hl
  rw [div_le_iff₀ hl', div_mul_eq_mul_div, le_div_iff₀ h.hc, mul_comm]; exact h4

lemma tau_eq (h : Env G g j k L t f cf s c1 P) : tau (g - k) k = (((g - k : ℕ)) : ℝ)⁻¹ := by
  obtain ⟨-, -, hkl, -, -, -⟩ := h.facts
  unfold tau; rw [max_eq_left hkl]

/-- The reduction of the defect hypothesis to a bound of `∑ QQ`. -/
lemma of_sum (h : Env G g j k L t f cf s c1 P) {w : ℕ} (S : Finset (Sym2 (Fin w))) (a b : Fin w) (hab : a ≠ b)
    (hS : s(a, b) ∉ S) {δ0 : ℝ}
    (hQ : 2 * s * (N / dprod (g - k) k 0 (2 * t + 1)) *
        ∑ φ : Fin w ↪ Fin N, QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) ≤
      δ0 * ((k : ℝ) / g) ^ (S.card + 1) * (N : ℝ) ^ w * wIn G k (rho G f cf j s) ∅) :
    ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) (rho G f cf j s) (im φ S) (φ a) (φ b) ≤
      δ0 * ((k : ℝ) / g) ^ (S.card + 1) * (N : ℝ) ^ w * wIn G k (rho G f cf j s) ∅ := by
  obtain ⟨-, hl, -, -, -, -⟩ := h.facts
  have hD := dprod_pos hl h.hk (2 * t + 1) 0
  have h0 : 0 ≤ 2 * s * ((N : ℝ) / dprod (g - k) k 0 (2 * t + 1)) :=
    mul_nonneg (mul_nonneg zero_le_two h.hs) (div_nonneg (Nat.cast_nonneg _) hD.le)
  have hQ0 : ∀ φ : Fin w ↪ Fin N, 0 ≤ QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) := fun φ =>
    sum_nonneg fun A _ => mul_nonneg (rho_pos _ _ _ _ _ _).le (sum_nonneg fun _ _ => abs_nonneg _)
  refine le_trans ?_ hQ
  have h1 : ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) (rho G f cf j s) (im φ S) (φ a) (φ b) ≤
      ∑ φ ∈ adm G (insert s(a, b) S), 2 * s * (N / dprod (g - k) k 0 (2 * t + 1)) *
        QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) := by
    refine sum_le_sum fun φ _ => ?_
    exact defect_le_QQ (even_two_mul t) h.ctx h.hjn h.hcf h.hs h.hsC hl h.hk _ (fun c => hS (mem_im.1 c))
  refine h1.trans ?_
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun φ _ _ => mul_nonneg h0 (hQ0 φ)

/-- The presence bound for one more edge. -/
lemma pres_ins (h : Env G g j k L t f cf s c1 P) {w : ℕ} (S : Finset (Sym2 (Fin w))) {a b : Fin w}
    (hS : s(a, b) ∉ S) (hSL : S.card + 1 ≤ L) (φ : Fin w ↪ Fin N) :
    wIn G k (rho G f cf j s) (insert s(φ a, φ b) (im φ S)) ≤
      P ^ (2 * L + t) * ((k : ℝ) / g) ^ (S.card + 1) * wIn G k (rho G f cf j s) ∅ := by
  have hc : (insert s(φ a, φ b) (im φ S)).card = S.card + 1 := by
    rw [card_insert_of_notMem (fun c => hS (mem_im.1 c)), card_im]
  have h1 := h.pres _ (show (insert s(φ a, φ b) (im φ S)).card ≤ 2 * L + t by omega)
  rw [hc, mul_pow] at h1
  refine h1.trans ?_
  have hx : 0 ≤ (k : ℝ) / g := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hP (by omega)) (pow_nonneg hx _))
    (wIn_nonneg (fun A => (rho_pos _ _ _ _ _ _).le) _)

/-- The crude part of `∑ QQ`, summed over the placements. -/
lemma sum_const_part (h : Env G g j k L t f cf s c1 P) (ht : 1 ≤ t) {w : ℕ} (S : Finset (Sym2 (Fin w))) {a b : Fin w}
    (hS : s(a, b) ∉ S) (hSL : S.card + 1 ≤ L) {c : ℝ} (hc : 0 ≤ c) :
    ∑ φ : Fin w ↪ Fin N, ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)),
        rho G f cf j s A * ∑ _z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t), c ≤
      (N : ℝ) ^ w * (c * (dprod (g - k) k 0 (2 * t + 1) * (((g - k : ℕ)) : ℝ)⁻¹) *
        (P ^ (2 * L + t) * ((k : ℝ) / g) ^ (S.card + 1) * wIn G k (rho G f cf j s) ∅)) := by
  obtain ⟨-, hl, -, -, -, -⟩ := h.facts
  have hD := dprod_pos hl h.hk (2 * t + 1) 0
  have h0 : 0 ≤ c * (dprod (g - k) k 0 (2 * t + 1) * (((g - k : ℕ)) : ℝ)⁻¹) :=
    mul_nonneg hc (mul_nonneg hD.le (by positivity))
  have h1 : ∀ φ : Fin w ↪ Fin N, ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)),
      rho G f cf j s A * ∑ _z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t), c ≤
      c * (dprod (g - k) k 0 (2 * t + 1) * (((g - k : ℕ)) : ℝ)⁻¹) *
        (P ^ (2 * L + t) * ((k : ℝ) / g) ^ (S.card + 1) * wIn G k (rho G f cf j s) ∅) := by
    intro φ
    have h2 := sum_VS_const_le (n := 2 * t) (by omega) h.ctx.regular rfl hl h.hk (im φ S)
      (insert s(φ a, φ b) (im φ S)) (φ a) (φ b) hc (rho G f cf j s) (fun A => (rho_pos _ _ _ _ _ _).le)
    rw [h.tau_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (h.pres_ins S hS hSL φ) h0)
  refine (sum_le_sum fun φ _ => h1 φ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right card_emb_le (mul_nonneg h0 ?_)
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [h.hP]) _) (by positivity))
    (wIn_nonneg (fun A => (rho_pos _ _ _ _ _ _).le) _)

/-- `N / D * (D / l) ≤ 2 / c1`. -/
lemma ND (h : Env G g j k L t f cf s c1 P) :
    (N : ℝ) / dprod (g - k) k 0 (2 * t + 1) * (dprod (g - k) k 0 (2 * t + 1) * (((g - k : ℕ)) : ℝ)⁻¹) ≤ 2 / c1 := by
  obtain ⟨-, hl, -, -, -, -⟩ := h.facts
  have hD := dprod_pos hl h.hk (2 * t + 1) 0
  refine le_of_eq_of_le ?_ h.ratio
  field_simp

end Env

/-- The constant of `delta_b`. -/
def Kb (L t : ℕ) (c1 P : ℝ) : ℝ := 2 * (2 / c1) * C1 L (2 * t) * P ^ (2 * L + t)

lemma Kb_nonneg (L t : ℕ) {c1 P : ℝ} (hc : 0 < c1) (hP : 1 ≤ P) : 0 ≤ Kb L t c1 P := by
  unfold Kb; have := C1_nonneg L (2 * t); have : 0 ≤ P := by linarith
  positivity

/-- **The crude defect** (regime (b)). -/
theorem delta_b {c1 P : ℝ} (h : Env G g j k L t f cf s c1 P) (ht : 1 ≤ t) {w : ℕ} (S : Finset (Sym2 (Fin w)))
    (a b : Fin w) (hab : a ≠ b) (hS : s(a, b) ∉ S) (hSL : S.card + 1 ≤ L) :
    ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) (rho G f cf j s) (im φ S) (φ a) (φ b) ≤
      (Kb L t c1 P * (s * ((j : ℝ) ^ 2)⁻¹)) * ((k : ℝ) / g) ^ (S.card + 1) * (N : ℝ) ^ w *
        wIn G k (rho G f cf j s) ∅ := by
  obtain ⟨-, hl, -, -, -, -⟩ := h.facts
  have hD := dprod_pos hl h.hk (2 * t + 1) 0
  refine h.of_sum S a b hab hS ?_
  set D := dprod (g - k) k 0 (2 * t + 1) with hDdef
  set W := wIn G k (rho G f cf j s) ∅ with hW
  set x := (k : ℝ) / g with hx
  set c := C1 L (2 * t) * ((j : ℝ) ^ 2)⁻¹ with hc
  have hc0 : 0 ≤ c := mul_nonneg (C1_nonneg _ _) (by positivity)
  have hW0 : 0 ≤ W := wIn_nonneg (fun A => (rho_pos _ _ _ _ _ _).le) _
  have h1 : ∑ φ : Fin w ↪ Fin N, QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) ≤
      (N : ℝ) ^ w * (c * (D * (((g - k : ℕ)) : ℝ)⁻¹) * (P ^ (2 * L + t) * x ^ (S.card + 1) * W)) := by
    refine le_trans (sum_le_sum fun φ _ => ?_) (h.sum_const_part ht S hS hSL hc0)
    refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (rho_pos _ _ _ _ _ _).le
    exact dv_abs_le h.ctx h.hjn h.hcf (mem_filter.1 hA).1 ⟨(mem_VS hz).2.2.1, (mem_VS hz).1⟩
  have h0 : 0 ≤ 2 * s * ((N : ℝ) / D) := mul_nonneg (mul_nonneg zero_le_two h.hs) (div_nonneg (Nat.cast_nonneg _) hD.le)
  refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
  have h2 := h.ND
  rw [← hDdef] at h2
  have hP0 : 0 ≤ P := by linarith [h.hP]
  have hx0 : 0 ≤ x := by positivity
  have h3 : 0 ≤ 2 * s * c * (N : ℝ) ^ w * (P ^ (2 * L + t) * x ^ (S.card + 1) * W) := by
    have := h.hs; positivity
  have e1 : 2 * s * ((N : ℝ) / D) * ((N : ℝ) ^ w * (c * (D * (((g - k : ℕ)) : ℝ)⁻¹) *
      (P ^ (2 * L + t) * x ^ (S.card + 1) * W))) =
      2 * s * c * (N : ℝ) ^ w * (P ^ (2 * L + t) * x ^ (S.card + 1) * W) *
        ((N : ℝ) / D * (D * (((g - k : ℕ)) : ℝ)⁻¹)) := by ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left h2 h3).trans_eq ?_
  rw [hc]; unfold Kb; ring

/-- The constant of the motif count. -/
def Ks (L t : ℕ) (c1 : ℝ) : ℝ := ∑ M ∈ uni L, (2 * (t : ℝ) + 2) * (M.1.1.val : ℝ) ^ 2 * Kn L t M.1.1.val c1⁻¹

lemma Ks_nonneg (L t : ℕ) {c1 : ℝ} (hc : 0 < c1) : 0 ≤ Ks L t c1 :=
  sum_nonneg fun M _ => mul_nonneg (by positivity) (Kn_nonneg _ _ _ (inv_nonneg.2 hc.le))

/-- The constant of `delta_a`. -/
def Ka (L t : ℕ) (c1 P : ℝ) : ℝ := 2 * (2 / c1) ^ (t + 1) * P ^ (2 * L + t) * (C1 L (2 * t) + Ks L t c1)

lemma Ka_nonneg (L t : ℕ) {c1 P : ℝ} (hc : 0 < c1) (hP : 1 ≤ P) : 0 ≤ Ka L t c1 P := by
  unfold Ka; have := C1_nonneg L (2 * t); have := Ks_nonneg L t hc; have : 0 ≤ P := by linarith
  positivity

set_option maxHeartbeats 800000 in
/-- **The defect for the factor itself** (regime (a)). -/
theorem delta_a {c1 P : ℝ} (h : Env G g j k L t false cf s c1 P) (ht : 1 ≤ t) {w : ℕ} (hw : w ≤ L)
    (S : Finset (Sym2 (Fin w))) (a b : Fin w) (hab : a ≠ b) (hS : s(a, b) ∉ S) (hSL : S.card + 1 ≤ L) :
    ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) (rho G false cf j s) (im φ S) (φ a) (φ b) ≤
      (Ka L t c1 P * (s * (((j : ℝ) ^ 3)⁻¹ + ((N : ℝ) * j)⁻¹))) * ((k : ℝ) / g) ^ (S.card + 1) * (N : ℝ) ^ w *
        wIn G k (rho G false cf j s) ∅ := by
  obtain ⟨hg, hl, hkl, hlN, hNx, hx1⟩ := h.facts
  have hD := dprod_pos hl h.hk (2 * t + 1) 0
  have hkj : k = j := by have := h.ctx.kj; simpa using this
  refine h.of_sum S a b hab hS ?_
  set D := dprod (g - k) k 0 (2 * t + 1) with hDdef
  set W := wIn G k (rho G false cf j s) ∅ with hW
  set x := (k : ℝ) / g with hx
  set c := C1 L (2 * t) * ((j : ℝ) ^ 3)⁻¹ with hc
  set l : ℝ := ((g - k : ℕ) : ℝ) with hlr
  have hc0 : 0 ≤ c := mul_nonneg (C1_nonneg _ _) (by positivity)
  have hW0 : 0 ≤ W := wIn_nonneg (fun A => (rho_pos _ _ _ _ _ _).le) _
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := h.hjn; omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast h.hN
  have hl' : (0 : ℝ) < l := by rw [hlr]; exact_mod_cast hl
  have hP0 : 0 ≤ P := by linarith [h.hP]
  have hx0 : 0 ≤ x := by positivity
  set Z : ℝ := ((j : ℝ) ^ 3)⁻¹ + ((N : ℝ) * j)⁻¹ with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set Y : ℝ := P ^ (2 * L + t) * x ^ (S.card + 1) * (N : ℝ) ^ w * W with hY
  have hY0 : 0 ≤ Y := by positivity
  -- pointwise bound
  set T : Motif L → (Fin w ↪ Fin N) → ℝ := fun M φ => ∑ i : Fin (2 * t + 2), ∑ d ∈ darts M.1.2,
    ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), rho G false cf j s A *
      ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
        ((rt M.1.2 d.1 d.2 A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) with hT
  have hpt : ∀ φ : Fin w ↪ Fin N, QQ G false cf j k s (2 * t) (im φ S) (φ a) (φ b) ≤
      (∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), rho G false cf j s A *
        ∑ _z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t), c) + ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ := by
    intro φ
    have e : ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ =
        ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), rho G false cf j s A *
          ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t), ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ *
            ∑ i : Fin (2 * t + 2), ∑ d ∈ darts M.1.2,
              ((rt M.1.2 d.1 d.2 A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) := by
      have e1 : ∀ M : Motif L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ =
          ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
            rho G false cf j s A * (((j : ℝ) ^ M.1.1.val)⁻¹ * ∑ i : Fin (2 * t + 2), ∑ d ∈ darts M.1.2,
              ((rt M.1.2 d.1 d.2 A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ)) := by
        intro M
        rw [hT]; dsimp only
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm, mul_sum]
        refine sum_congr rfl fun A _ => ?_
        have e2 : ∑ i : Fin (2 * t + 2), ∑ d ∈ darts M.1.2, rho G false cf j s A *
            ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
              ((rt M.1.2 d.1 d.2 A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) =
            rho G false cf j s A * ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t), ∑ i : Fin (2 * t + 2), ∑ d ∈ darts M.1.2,
              ((rt M.1.2 d.1 d.2 A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) := by
          simp only [← mul_sum]
          congr 1
          symm
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
        rw [e2, mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => by ring
      rw [sum_congr rfl fun M _ => e1 M, sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun z _ => by rw [mul_sum]
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun A hA => ?_
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (rho_pos _ _ _ _ _ _).le
    have hg' : Good G (cyc (φ a) z (φ b)) := ⟨(mem_VS hz).2.2.1, (mem_VS hz).1⟩
    have hAf : A ∈ factors G k := (mem_filter.1 hA).1
    have hreg : IsRegular A j := h.ctx.reg hAf
    rw [dv_eq hg']
    refine (Vs_fine hreg hg'.inj hg'.ne h.hjn h.hcf).trans (add_le_add le_rfl (sum_le_sum fun M _ => ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold mainVar
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_eps, one_mul, abs_of_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  -- the motifs
  have hmot : ∀ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * ∑ φ : Fin w ↪ Fin N, T M φ ≤
      (2 * (t : ℝ) + 2) * (M.1.1.val : ℝ) ^ 2 * Kn L t M.1.1.val c1⁻¹ * (Y * ((N : ℝ) * k) ^ t * Z) := by
    intro M hM
    have hedges : M.1.2.edgeFinset.card = M.1.1.val := by
      convert (mem_filter.1 hM).2
    have hv3 := motif_three M
    have hvL := motif_le M
    set v := M.1.1.val with hv
    set K := Kn L t v c1⁻¹ with hK
    have hK0 : 0 ≤ K := Kn_nonneg _ _ _ (inv_nonneg.2 h.hc.le)
    have hZ' : (k : ℝ) ^ (v - 1) / N + (k : ℝ) ^ (v - 3) = (j : ℝ) ^ v * Z := by
      have e1 : (j : ℝ) ^ v = (j : ℝ) ^ (v - 1) * j := by rw [← pow_succ]; congr 1; omega
      have e2 : (j : ℝ) ^ v = (j : ℝ) ^ (v - 3) * j ^ 3 := by rw [← pow_add]; congr 1; omega
      have e3 : (j : ℝ) ^ v * ((N : ℝ) * j)⁻¹ = (j : ℝ) ^ (v - 1) / N := by rw [e1]; field_simp
      have e4 : (j : ℝ) ^ v * ((j : ℝ) ^ 3)⁻¹ = (j : ℝ) ^ (v - 3) := by rw [e2]; field_simp
      rw [hZ, mul_add, e3, e4, hkj, add_comm]
    have h1 : ∑ φ : Fin w ↪ Fin N, T M φ ≤ (2 * (t : ℝ) + 2) * (v : ℝ) ^ 2 * K * (Y * ((N : ℝ) * k) ^ t * ((j : ℝ) ^ v * Z)) := by
      set Bd : ℝ := P ^ (2 * L + t) * W * ((N : ℝ) ^ w * x ^ (S.card + 1) * ((N : ℝ) * k) ^ t *
        (K * ((k : ℝ) ^ (v - 1) / N + (k : ℝ) ^ (v - 3)))) with hBd
      have hBd0 : 0 ≤ Bd := by positivity
      have h2 : ∀ i : Fin (2 * t + 2), ∀ d ∈ darts M.1.2,
          ∑ φ : Fin w ↪ Fin N, ∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), rho G false cf j s A *
            ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
              ((rt M.1.2 d.1 d.2 A (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1))).card : ℝ) ≤ Bd := by
        intro i d hd
        exact sum_rt_le (B := c1⁻¹) (P := P) M.2.1 hedges hv3 (mem_filter.1 hd).2 hw S hS hSL hvL h.hN h.hk hx0 hx1
          (inv_nonneg.2 h.hc.le) h.hP hNx (rho G false cf j s) (fun A => (rho_pos _ _ _ _ _ _).le) h.pres i
      have h3 : ∑ φ : Fin w ↪ Fin N, T M φ ≤ ∑ _i : Fin (2 * t + 2), ∑ _d ∈ darts M.1.2, Bd := by
        rw [hT]; dsimp only
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun d hd => h2 i d hd
      refine h3.trans ?_
      rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      have h4 : ((darts M.1.2).card : ℝ) ≤ (v : ℝ) ^ 2 := by exact_mod_cast card_darts_le M.1.2
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hBd0) (Nat.cast_nonneg _)).trans_eq ?_
      rw [hBd, hY, hZ']; push_cast; ring
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have : (j : ℝ) ^ v ≠ 0 := by positivity
    field_simp
  -- assembly
  have h1 : ∑ φ : Fin w ↪ Fin N, QQ G false cf j k s (2 * t) (im φ S) (φ a) (φ b) ≤
      c * (D * l⁻¹) * Y + Ks L t c1 * (Y * ((N : ℝ) * k) ^ t * Z) := by
    refine (sum_le_sum fun φ _ => hpt φ).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ((h.sum_const_part ht S hS hSL hc0).trans_eq (by rw [hY]; ring)) ?_
    rw [sum_comm]
    unfold Ks
    rw [sum_mul]
    refine sum_le_sum fun M hM => ?_
    rw [← mul_sum]
    exact hmot M hM
  have h0 : 0 ≤ 2 * s * ((N : ℝ) / D) := mul_nonneg (mul_nonneg zero_le_two h.hs) (div_nonneg hNr.le hD.le)
  refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
  have hr := h.ratio
  rw [← hlr] at hr
  have h2c : 1 ≤ 2 / c1 := by rw [le_div_iff₀ h.hc]; linarith [h.hc1]
  have hA1 : (N : ℝ) / D * (D * l⁻¹) ≤ (2 / c1) ^ (t + 1) := by
    refine h.ND.trans ?_
    exact le_self_pow₀ h2c (Nat.succ_ne_zero t)
  have hA2 : (N : ℝ) / D * ((N : ℝ) * k) ^ t ≤ (2 / c1) ^ (t + 1) := by
    have e1 : (N : ℝ) / D * ((N : ℝ) * k) ^ t = ((N : ℝ) / l) ^ (t + 1) := by
      have hDe : D = l * (l * k) ^ t := by rw [hDdef, dprod_odd]
      have hkr : (0 : ℝ) < k := by exact_mod_cast h.hk
      rw [hDe, div_pow, mul_pow, mul_pow, pow_succ, pow_succ]
      field_simp
    rw [e1]
    exact pow_le_pow_left₀ (div_nonneg hNr.le hl'.le) hr _
  have hKs := Ks_nonneg L t h.hc
  have hC10 := C1_nonneg L (2 * t)
  have h3 : ((j : ℝ) ^ 3)⁻¹ ≤ Z := le_add_of_nonneg_right (by positivity)
  have hs0 := h.hs
  have e2 : 2 * s * ((N : ℝ) / D) * (c * (D * l⁻¹) * Y + Ks L t c1 * (Y * ((N : ℝ) * k) ^ t * Z)) =
      2 * s * Y * (c * ((N : ℝ) / D * (D * l⁻¹)) + Ks L t c1 * Z * ((N : ℝ) / D * ((N : ℝ) * k) ^ t)) := by ring
  rw [e2]
  have h4 : c * ((N : ℝ) / D * (D * l⁻¹)) + Ks L t c1 * Z * ((N : ℝ) / D * ((N : ℝ) * k) ^ t) ≤
      (C1 L (2 * t) * Z) * (2 / c1) ^ (t + 1) + Ks L t c1 * Z * (2 / c1) ^ (t + 1) := by
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hA2 (mul_nonneg hKs hZ0))
    refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hC10) hA1 ?_ (mul_nonneg hC10 hZ0)
    exact mul_nonneg (div_nonneg hNr.le hD.le) (mul_nonneg hD.le (inv_nonneg.2 hl'.le))
  refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg zero_le_two hs0) hY0)).trans_eq ?_
  rw [hY]; unfold Ka; ring

/-- The constant of the rooted sum. -/
def Kr (L t : ℕ) : ℝ := ∑ M ∈ uni L, (2 * (t : ℝ) + 2) * (4 * (M.1.1.val : ℝ) ^ 4)

lemma Kr_nonneg (L t : ℕ) : 0 ≤ Kr L t := sum_nonneg fun M _ => by positivity

set_option maxHeartbeats 800000 in
/-- **The defect in the dense regime** (regime (c)): `ε` bounds `‖A_H - (j/N) J‖` for the good factors, `β` the weight of
the others. -/
theorem delta_c {c1 P : ℝ} (h : Env G g j k L t f cf s c1 P) (ht : 1 ≤ t) {w : ℕ} (hw : w ≤ L)
    (S : Finset (Sym2 (Fin w))) (a b : Fin w) (hab : a ≠ b) (hS : s(a, b) ∉ S) (hSL : S.card + 1 ≤ L) (hjN : j ≤ N)
    {good : SimpleGraph (Fin N) → Prop} [DecidablePred good] {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hgood : ∀ A ∈ factors G k, good A →
      opNorm (adj (hm G f A) - ((j : ℝ) / N) • of fun _ _ : Fin N => (1 : ℝ)) ≤ ε)
    (hbad : ∑ A ∈ (factors G k).filter (fun A => ¬good A), rho G f cf j s A ≤ β * wIn G k (rho G f cf j s) ∅)
    {Q R : ℝ} (hQ1 : ∀ v : ℕ, v ≤ L → (N : ℝ) ^ v / (j : ℝ) ^ v ≤ Q) (hR : ((k : ℝ) / g)⁻¹ ^ L ≤ R) :
    ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) (rho G f cf j s) (im φ S) (φ a) (φ b) ≤
      (2 * s * ((2 / c1) * C1 L (2 * t) * (P ^ (2 * L + t) * ((j : ℝ) ^ 3)⁻¹ + ((j : ℝ) ^ 2)⁻¹ * β * R) +
        Kr L t * Q * R * (ε + 1) / ((N : ℝ) ^ 2 * k))) * ((k : ℝ) / g) ^ (S.card + 1) * (N : ℝ) ^ w *
        wIn G k (rho G f cf j s) ∅ := by
  obtain ⟨hg, hl, hkl, hlN, hNx, hx1⟩ := h.facts
  have hD := dprod_pos hl h.hk (2 * t + 1) 0
  refine h.of_sum S a b hab hS ?_
  set D := dprod (g - k) k 0 (2 * t + 1) with hDdef
  set W := wIn G k (rho G f cf j s) ∅ with hW
  set x := (k : ℝ) / g with hx
  set l : ℝ := ((g - k : ℕ) : ℝ) with hlr
  set c3 := C1 L (2 * t) * ((j : ℝ) ^ 3)⁻¹ with hc3
  set c2 := C1 L (2 * t) * ((j : ℝ) ^ 2)⁻¹ with hc2
  have hC10 := C1_nonneg L (2 * t)
  have hc30 : 0 ≤ c3 := mul_nonneg hC10 (by positivity)
  have hc20 : 0 ≤ c2 := mul_nonneg hC10 (by positivity)
  have hW0 : 0 ≤ W := wIn_nonneg (fun A => (rho_pos _ _ _ _ _ _).le) _
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := h.hjn; omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast h.hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast h.hk
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hl' : (0 : ℝ) < l := by rw [hlr]; exact_mod_cast hl
  have hP0 : 0 ≤ P := by linarith [h.hP]
  have hx0 : 0 < x := by positivity
  have hQ0 : 0 ≤ Q := le_trans (by positivity) (hQ1 0 (Nat.zero_le _))
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  set bW : ℝ := ∑ A ∈ (factors G k).filter (fun A => ¬good A), rho G f cf j s A with hbW
  have hbW0 : 0 ≤ bW := sum_nonneg fun A _ => (rho_pos _ _ _ _ _ _).le
  set p0 : ℝ := (j : ℝ) / N with hp0
  have hp00 : 0 ≤ p0 := by positivity
  have hp01 : p0 ≤ 1 := by rw [hp0, div_le_one hNr]; exact_mod_cast hjN
  set T : Motif L → (Fin w ↪ Fin N) → ℝ := fun M φ => ∑ i : Fin (2 * t + 2),
    ∑ A ∈ (fIn G k (insert s(φ a, φ b) (im φ S))).filter good, rho G f cf j s A *
      ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
        Dm M.1.2 (hm G f A) p0 (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) with hT
  have hpt : ∀ φ : Fin w ↪ Fin N, QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) ≤
      (∑ A ∈ fIn G k (insert s(φ a, φ b) (im φ S)), rho G f cf j s A *
        ∑ _z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t), c3) +
      c2 * (D * l⁻¹) * bW + ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ := by
    intro φ
    set I := fIn G k (insert s(φ a, φ b) (im φ S)) with hI
    have hIf : ∀ A ∈ I, A ∈ factors G k := fun A hA => (mem_filter.1 hA).1
    set V := fun A => VS G A (im φ S) (φ a) (φ b) (2 * t) with hV
    have hbad' : ∑ A ∈ I.filter (fun A => ¬good A), rho G f cf j s A * ∑ z ∈ V A,
        |dv G f cf j A (cyc (φ a) z (φ b))| ≤ c2 * (D * l⁻¹) * bW := by
      rw [hbW, mul_sum]
      refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (s := I.filter fun A => ¬good A) (fun A hA => ?_) fun A _ _ => ?_)
      · obtain ⟨hAI, -⟩ := mem_filter.1 hA
        rw [mul_comm (c2 * (D * l⁻¹))]
        refine mul_le_mul_of_nonneg_left ?_ (rho_pos _ _ _ _ _ _).le
        have h1 : ∑ z ∈ V A, |dv G f cf j A (cyc (φ a) z (φ b))| ≤ ∑ _z ∈ V A, c2 := sum_le_sum fun z hz =>
          dv_abs_le h.ctx h.hjn h.hcf (hIf A hAI) ⟨(mem_VS hz).2.2.1, (mem_VS hz).1⟩
        refine h1.trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hc20
        have h2 := card_VS_le (n := 2 * t) (by omega) h.ctx.regular rfl hl h.hk (hIf A hAI) (im φ S) (φ a) (φ b)
        rwa [h.tau_eq] at h2
      · obtain ⟨h1, h2⟩ := mem_filter.1 hA
        exact mem_filter.2 ⟨hIf A h1, h2⟩
      · exact mul_nonneg (mul_nonneg hc20 (mul_nonneg hD.le (inv_nonneg.2 hl'.le))) (rho_pos _ _ _ _ _ _).le
    have hgood' : ∑ A ∈ I.filter good, rho G f cf j s A * ∑ z ∈ V A, |dv G f cf j A (cyc (φ a) z (φ b))| ≤
        (∑ A ∈ I, rho G f cf j s A * ∑ _z ∈ V A, c3) + ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ := by
      have e : ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ = ∑ A ∈ I.filter good, rho G f cf j s A *
          ∑ z ∈ V A, ∑ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * ∑ i : Fin (2 * t + 2),
            Dm M.1.2 (hm G f A) p0 (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) := by
        have e1 : ∀ M : Motif L, ((j : ℝ) ^ M.1.1.val)⁻¹ * T M φ = ∑ A ∈ I.filter good, rho G f cf j s A *
            ∑ z ∈ V A, ((j : ℝ) ^ M.1.1.val)⁻¹ * ∑ i : Fin (2 * t + 2),
              Dm M.1.2 (hm G f A) p0 (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) := by
          intro M
          rw [hT]; dsimp only
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun A _ => ?_
          rw [← mul_sum, sum_comm (f := fun i z => Dm M.1.2 (hm G f A) p0 (cyc (φ a) z (φ b) i)
            (cyc (φ a) z (φ b) (i + 1))), ← mul_sum]
          ring
        rw [sum_congr rfl fun M _ => e1 M, sum_comm]
        refine sum_congr rfl fun A _ => ?_
        rw [← mul_sum, sum_comm]
      rw [e]
      have h0 : ∑ A ∈ I.filter good, rho G f cf j s A * ∑ _z ∈ V A, c3 ≤ ∑ A ∈ I, rho G f cf j s A * ∑ _z ∈ V A, c3 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
          mul_nonneg (rho_pos _ _ _ _ _ _).le (sum_nonneg fun _ _ => hc30)
      refine le_trans ?_ (add_le_add h0 le_rfl)
      rw [← sum_add_distrib]
      refine sum_le_sum fun A hA => ?_
      rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (rho_pos _ _ _ _ _ _).le
      have hv := mem_VS hz
      have hg' : Good G (cyc (φ a) z (φ b)) := ⟨hv.2.2.1, hv.1⟩
      have hreg : IsRegular (hm G f A) j := h.ctx.reg (hIf A (mem_filter.1 hA).1)
      rw [dv_eq hg']
      refine (Vs_fine hreg hg'.inj hg'.ne h.hjn h.hcf).trans (add_le_add le_rfl (sum_le_sum fun M _ => ?_))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mainVar_le_Dm M.1.2 (hm G f A) p0 hg'.ne (sum_eps (even_two_mul t) hg' hv.2.1)
    have e0 : QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) =
        ∑ A ∈ I.filter good, rho G f cf j s A * ∑ z ∈ V A, |dv G f cf j A (cyc (φ a) z (φ b))| +
          ∑ A ∈ I.filter (fun A => ¬good A), rho G f cf j s A * ∑ z ∈ V A, |dv G f cf j A (cyc (φ a) z (φ b))| := by
      rw [sum_filter_add_sum_filter_not]; rfl
    rw [e0]
    linarith
  -- the rooted counts
  have hmot : ∀ M ∈ uni L, ((j : ℝ) ^ M.1.1.val)⁻¹ * ∑ φ : Fin w ↪ Fin N, T M φ ≤
      (2 * (t : ℝ) + 2) * (4 * (M.1.1.val : ℝ) ^ 4) * (Q * (ε + 1) * (D / k) * (N : ℝ) ^ w * W / (N : ℝ) ^ 3) := by
    intro M hM
    have hedges : M.1.2.edgeFinset.card = M.1.1.val := by
      convert (mem_filter.1 hM).2
    have hv3 := motif_three M
    have hvL := motif_le M
    set v := M.1.1.val with hv
    have hw2 : 2 ≤ w := by
      have : a.val ≠ b.val := fun c => hab (Fin.ext c)
      have := a.isLt; have := b.isLt; omega
    set Φ : ℝ := 4 * (v : ℝ) ^ 4 * (N : ℝ) ^ (v - 1) * (ε + 1) with hΦ
    have hΦ0 : 0 ≤ Φ := by positivity
    have hsumD : ∀ A ∈ factors G k, good A → ∑ u, ∑ u', Dm M.1.2 (hm G f A) p0 u u' ≤ Φ := by
      intro A hA hg1
      have e : ∑ u, ∑ u', Dm M.1.2 (hm G f A) p0 u u' = ∑ d ∈ darts M.1.2, ∑ u, ∑ u',
          (if u = u' then 0 else |((rt M.1.2 d.1 d.2 (hm G f A) u u').card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ (v - 1)|) := by
        have e1 : ∀ u u', Dm M.1.2 (hm G f A) p0 u u' = ∑ d ∈ darts M.1.2,
            (if u = u' then 0 else |((rt M.1.2 d.1 d.2 (hm G f A) u u').card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ (v - 1)|) := by
          intro u u'
          unfold Dm
          split_ifs
          · rw [sum_const_zero]
          · rfl
        simp only [e1]
        rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      rw [e]
      have h1 : ∀ d ∈ darts M.1.2, ∑ u, ∑ u', (if u = u' then 0 else
          |((rt M.1.2 d.1 d.2 (hm G f A) u u').card : ℝ) - (N : ℝ) ^ (v - 2) * p0 ^ (v - 1)|) ≤
          (v : ℝ) * ((N : ℝ) ^ (v - 1) * ε) + (v : ℝ) ^ 2 * (N : ℝ) ^ (v - 1) := by
        intro d hd
        refine (rt_sum_bound (H := hm G f A) hp00 hp01 (mem_filter.1 hd).2 hedges h.hN hv3).trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgood A hA hg1) (by positivity))
          (by positivity)) le_rfl
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have h2 : ((darts M.1.2).card : ℝ) ≤ (v : ℝ) ^ 2 := by exact_mod_cast card_darts_le M.1.2
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
      have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
      have h3 : (v : ℝ) * ((N : ℝ) ^ (v - 1) * ε) + (v : ℝ) ^ 2 * (N : ℝ) ^ (v - 1) ≤
          (v : ℝ) ^ 2 * ((N : ℝ) ^ (v - 1) * (ε + 1)) := by
        have h4 : (v : ℝ) * ((N : ℝ) ^ (v - 1) * ε) ≤ (v : ℝ) ^ 2 * ((N : ℝ) ^ (v - 1) * ε) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hv1 two_ne_zero) (by positivity)
        nlinarith
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      have h5 : 0 ≤ (v : ℝ) ^ 4 * (N : ℝ) ^ (v - 1) * (ε + 1) := by positivity
      rw [hΦ]; nlinarith
    have h1 : ∑ φ : Fin w ↪ Fin N, T M φ ≤ (2 * (t : ℝ) + 2) * ((N : ℝ) ^ (w - 2) * (D / k) * Φ * W) := by
      rw [hT]; dsimp only
      rw [sum_comm]
      have h2 : ∀ i : Fin (2 * t + 2), ∑ φ : Fin w ↪ Fin N,
          ∑ A ∈ (fIn G k (insert s(φ a, φ b) (im φ S))).filter good, rho G f cf j s A *
            ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
              Dm M.1.2 (hm G f A) p0 (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) ≤
          (N : ℝ) ^ (w - 2) * (D / k) * Φ * W := by
        intro i
        set F : SimpleGraph (Fin N) → (Fin w ↪ Fin N) → ℝ := fun A φ => ∑ z ∈ VS G A (im φ S) (φ a) (φ b) (2 * t),
          Dm M.1.2 (hm G f A) p0 (cyc (φ a) z (φ b) i) (cyc (φ a) z (φ b) (i + 1)) with hF
        have hF0 : ∀ A φ, 0 ≤ F A φ := fun A φ => sum_nonneg fun _ _ => Dm_nonneg _ _ _ _ _
        have h3 : ∑ φ : Fin w ↪ Fin N, ∑ A ∈ (fIn G k (insert s(φ a, φ b) (im φ S))).filter good,
            rho G f cf j s A * F A φ ≤ ∑ A ∈ (factors G k).filter good, rho G f cf j s A * ∑ φ : Fin w ↪ Fin N, F A φ := by
          simp only [mul_sum]
          rw [sum_comm (s := (factors G k).filter good)]
          refine sum_le_sum fun φ _ => sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ =>
            mul_nonneg (rho_pos _ _ _ _ _ _).le (hF0 _ _)
          obtain ⟨h4, h5⟩ := mem_filter.1 hA
          exact mem_filter.2 ⟨(mem_filter.1 h4).1, h5⟩
        refine h3.trans ?_
        have h6 : ∀ A ∈ (factors G k).filter good, rho G f cf j s A * ∑ φ : Fin w ↪ Fin N, F A φ ≤
            rho G f cf j s A * ((N : ℝ) ^ (w - 2) * (D / k * Φ)) := by
          intro A hA
          obtain ⟨hAf, hg1⟩ := mem_filter.1 hA
          refine mul_le_mul_of_nonneg_left ?_ (rho_pos _ _ _ _ _ _).le
          have h7 := sum_emb_step_le (n := 2 * t) hab (regular_sdiff h.ctx.regular hAf)
            (isRegular_iff.2 (mem_factors.1 hAf).1) hkl h.hk (by omega) S
            (D := Dm M.1.2 (hm G f A) p0) (fun _ _ => Dm_nonneg _ _ _ _ _) i
          refine h7.trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsumD A hAf hg1)
            (div_nonneg hD.le hkr.le)) (by positivity)
        refine (sum_le_sum h6).trans ?_
        rw [← sum_mul]
        have h8 : ∑ A ∈ (factors G k).filter good, rho G f cf j s A ≤ W := by
          have e : W = ∑ A ∈ factors G k, rho G f cf j s A := by
            rw [hW]; unfold wIn
            rw [filter_true_of_mem]
            intro A _ d hd
            simp at hd
          rw [e]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => (rho_pos _ _ _ _ _ _).le
        refine (mul_le_mul_of_nonneg_right h8 (mul_nonneg (by positivity)
          (mul_nonneg (div_nonneg hD.le hkr.le) hΦ0))).trans_eq ?_
        ring
      refine (sum_le_sum fun i _ => h2 i).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have e1 : ((j : ℝ) ^ v)⁻¹ * ((2 * (t : ℝ) + 2) * ((N : ℝ) ^ (w - 2) * (D / k) * Φ * W)) =
        (2 * (t : ℝ) + 2) * (4 * (v : ℝ) ^ 4) * (((N : ℝ) ^ v / (j : ℝ) ^ v) * (ε + 1) * (D / k) * (N : ℝ) ^ w * W /
          (N : ℝ) ^ 3) := by
      have e2 : (N : ℝ) ^ (w - 2) = (N : ℝ) ^ w / (N : ℝ) ^ 2 := by
        rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
      have e3 : (N : ℝ) ^ (v - 1) = (N : ℝ) ^ v / N := by
        rw [eq_div_iff hNr.ne', ← pow_succ]; congr 1; omega
      rw [hΦ, e2, e3]; field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hQ1 v hvL) (by positivity)) (div_nonneg hD.le hkr.le)) (by positivity)) hW0
  -- assembly
  set Y : ℝ := x ^ (S.card + 1) * (N : ℝ) ^ w * W with hY
  have hY0 : 0 ≤ Y := by positivity
  have h1 : ∑ φ : Fin w ↪ Fin N, QQ G f cf j k s (2 * t) (im φ S) (φ a) (φ b) ≤
      c3 * (D * l⁻¹) * P ^ (2 * L + t) * Y + (N : ℝ) ^ w * (c2 * (D * l⁻¹) * (β * W)) +
        Kr L t * (Q * (ε + 1) * (D / k) * (N : ℝ) ^ w * W / (N : ℝ) ^ 3) := by
    refine (sum_le_sum fun φ _ => hpt φ).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    refine add_le_add (add_le_add ((h.sum_const_part ht S hS hSL hc30).trans_eq (by rw [hY]; ring)) ?_) ?_
    · rw [sum_const, card_univ, nsmul_eq_mul]
      refine mul_le_mul card_emb_le (mul_le_mul_of_nonneg_left hbad ?_) ?_ (by positivity)
      · exact mul_nonneg hc20 (mul_nonneg hD.le (inv_nonneg.2 hl'.le))
      · exact mul_nonneg (mul_nonneg hc20 (mul_nonneg hD.le (inv_nonneg.2 hl'.le))) hbW0
    · rw [sum_comm]
      unfold Kr
      rw [sum_mul]
      refine sum_le_sum fun M hM => ?_
      rw [← mul_sum]
      exact hmot M hM
  have h0 : 0 ≤ 2 * s * ((N : ℝ) / D) := mul_nonneg (mul_nonneg zero_le_two h.hs) (div_nonneg hNr.le hD.le)
  refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
  have hr := h.ratio
  rw [← hlr] at hr
  have hs0 := h.hs
  have hKr := Kr_nonneg L t
  have e2 : 2 * s * ((N : ℝ) / D) * (c3 * (D * l⁻¹) * P ^ (2 * L + t) * Y + (N : ℝ) ^ w * (c2 * (D * l⁻¹) * (β * W)) +
        Kr L t * (Q * (ε + 1) * (D / k) * (N : ℝ) ^ w * W / (N : ℝ) ^ 3)) =
      2 * s * ((N : ℝ) / l) * (c3 * P ^ (2 * L + t) * Y + c2 * β * ((N : ℝ) ^ w * W)) +
        2 * s * (Kr L t * Q * (ε + 1) / ((N : ℝ) ^ 2 * k) * ((N : ℝ) ^ w * W)) := by
    field_simp
  rw [e2]
  -- the factor `x^(|S|+1)`
  have hxR : 1 ≤ R * x ^ (S.card + 1) := by
    have h2 : 1 ≤ R * x ^ L := by
      have h3 := mul_le_mul_of_nonneg_right hR (pow_pos hx0 L).le
      rwa [← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow] at h3
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hSL) hR0)
  have hNW : (N : ℝ) ^ w * W ≤ R * Y := by
    have := mul_le_mul_of_nonneg_right hxR (show 0 ≤ (N : ℝ) ^ w * W by positivity)
    rw [one_mul] at this
    refine this.trans_eq ?_
    rw [hY]; ring
  have h2 : 2 * s * ((N : ℝ) / l) * (c3 * P ^ (2 * L + t) * Y + c2 * β * ((N : ℝ) ^ w * W)) ≤
      2 * s * (2 / c1) * (c3 * P ^ (2 * L + t) * Y + c2 * β * (R * Y)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hNW (mul_nonneg hc20 hβ))) (by positivity) ?_
    exact mul_nonneg (mul_nonneg zero_le_two hs0) (div_nonneg zero_le_two h.hc.le)
  have h3 : 2 * s * (Kr L t * Q * (ε + 1) / ((N : ℝ) ^ 2 * k) * ((N : ℝ) ^ w * W)) ≤
      2 * s * (Kr L t * Q * (ε + 1) / ((N : ℝ) ^ 2 * k) * (R * Y)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNW (by positivity)) (by positivity)
  refine (add_le_add h2 h3).trans_eq ?_
  rw [hc3, hc2, hY]; ring

end

end DenseHost.Motifs
