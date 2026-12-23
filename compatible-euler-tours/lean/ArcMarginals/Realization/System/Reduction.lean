module

public import ArcMarginals.Realization.System.Statement

@[expose] public section

/-!
# From the network and the removal to the system
-/

set_option linter.unusedSectionVars false

namespace Realization.System

open Finset Filter Topology Toolbox

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma freeW_nonneg {R : Finset (ι × ι)} {P : ι → ι → ℝ} (h : ∀ x y, 0 ≤ P x y) (x y : ι) :
    0 ≤ freeW R P x y := by
  unfold freeW; split_ifs
  exacts [h x y, le_rfl]

lemma freeW_le {R : Finset (ι × ι)} {P : ι → ι → ℝ} (h : ∀ x y, 0 ≤ P x y) (x y : ι) :
    freeW R P x y ≤ P x y := by
  unfold freeW; split_ifs
  exacts [le_rfl, h x y]

/-- Entrywise comparison of walks gives comparison of their iterates. -/
lemma iterP_scale {Q Q' : ι → ι → ℝ} {l : ℝ} (hl : 0 ≤ l) (hQ : ∀ x y, 0 ≤ Q x y)
    (h : ∀ x y, l * Q x y ≤ Q' x y) {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ (j : ℕ) (x : ι), 0 ≤ iterP Q j f x ∧ l ^ j * iterP Q j f x ≤ iterP Q' j f x
  | 0, x => ⟨hf x, by simp [iterP]⟩
  | j + 1, x => by
    have ih := iterP_scale hl hQ h hf j
    refine ⟨sum_nonneg fun y _ => mul_nonneg (hQ x y) (ih y).1, ?_⟩
    change l ^ (j + 1) * ∑ y, Q x y * iterP Q j f y ≤ ∑ y, Q' x y * iterP Q' j f y
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have e : l ^ (j + 1) * (Q x y * iterP Q j f y) = (l * Q x y) * (l ^ j * iterP Q j f y) := by ring
    rw [e]
    exact mul_le_mul (h x y) (ih y).2 (mul_nonneg (pow_nonneg hl j) (ih y).1)
      ((mul_nonneg hl (hQ x y)).trans (h x y))

/-- Same from above. -/
lemma iterP_scale' {Q Q' : ι → ι → ℝ} {u : ℝ} (hu : 0 ≤ u) (hQ' : ∀ x y, 0 ≤ Q' x y)
    (h : ∀ x y, Q' x y ≤ u * Q x y) {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ (j : ℕ) (x : ι), 0 ≤ iterP Q' j f x ∧ iterP Q' j f x ≤ u ^ j * iterP Q j f x
  | 0, x => ⟨hf x, by simp [iterP]⟩
  | j + 1, x => by
    have ih := iterP_scale' hu hQ' h hf j
    refine ⟨sum_nonneg fun y _ => mul_nonneg (hQ' x y) (ih y).1, ?_⟩
    change ∑ y, Q' x y * iterP Q' j f y ≤ u ^ (j + 1) * ∑ y, Q x y * iterP Q j f y
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have e : u ^ (j + 1) * (Q x y * iterP Q j f y) = (u * Q x y) * (u ^ j * iterP Q j f y) := by ring
    rw [e]
    exact mul_le_mul (h x y) (ih y).2 (ih y).1 ((hQ' x y).trans (h x y))

/-- Access estimates survive a small relative change of the weights. -/
lemma access_perturb {R : Finset (ι × ι)} {Q Q' : ι → ι → ℝ} {A Z : Finset ι} {n t : ℕ} {d c C e : ℝ}
    (H : Access R Q A Z n t d c C) (hQ : ∀ x y, 0 ≤ Q x y) (hc : 0 ≤ c) (hC : 0 ≤ C) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hb : ∀ x y, |Q' x y - Q x y| ≤ e * Q x y)
    (hlo : 1 / 2 ≤ (1 - e) ^ t) (hhi : (1 + e) ^ t ≤ 2) : Access R Q' A Z n t d (c / 2) (2 * C) := by
  have lo : ∀ x y, (1 - e) * Q x y ≤ Q' x y := fun x y => by
    have := (abs_le.1 (hb x y)).1; linarith
  have hi : ∀ x y, Q' x y ≤ (1 + e) * Q x y := fun x y => by
    have := (abs_le.1 (hb x y)).2; linarith
  have Q'0 : ∀ x y, 0 ≤ Q' x y := fun x y =>
    (mul_nonneg (by linarith) (hQ x y)).trans (lo x y)
  have ind : ∀ (S : Finset ι) (x : ι), (0 : ℝ) ≤ if x ∈ S then 1 else 0 := fun S x => by
    split_ifs; exacts [zero_le_one, le_rfl]
  have nn : (0 : ℝ) ≤ (n : ℝ) ^ (-d) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have low : ∀ (U U' : ι → ι → ℝ), (∀ x y, 0 ≤ U x y) → (∀ x y, (1 - e) * U x y ≤ U' x y) →
      ∀ (S : Finset ι) (v : ι), c * (n : ℝ) ^ (-d) ≤ iterP U t (fun x => if x ∈ S then 1 else 0) v →
        c / 2 * (n : ℝ) ^ (-d) ≤ iterP U' t (fun x => if x ∈ S then 1 else 0) v := by
    intro U U' hU h S v hv
    have := iterP_scale (by linarith : (0 : ℝ) ≤ 1 - e) hU h (ind S) t v
    refine le_trans ?_ this.2
    have h1 := mul_le_mul hlo hv (mul_nonneg hc nn) (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) t)
    linarith
  have up : ∀ (U U' : ι → ι → ℝ), (∀ x y, 0 ≤ U' x y) → (∀ x y, U' x y ≤ (1 + e) * U x y) →
      ∀ (S : Finset ι) (j : ℕ), j ≤ t → ∀ v,
        iterP U j (fun x => if x ∈ S then 1 else 0) v ≤ C * (n : ℝ) ^ (-d) →
        iterP U' j (fun x => if x ∈ S then 1 else 0) v ≤ 2 * C * (n : ℝ) ^ (-d) := by
    intro U U' hU' h S j hj v hv
    have := iterP_scale' (by linarith : (0 : ℝ) ≤ 1 + e) hU' h (ind S) j v
    refine this.2.trans ?_
    have h2 : (1 + e) ^ j ≤ 2 := (pow_le_pow_right₀ (by linarith) hj).trans hhi
    calc (1 + e) ^ j * iterP U j (fun x => if x ∈ S then 1 else 0) v
        ≤ (1 + e) ^ j * (C * (n : ℝ) ^ (-d)) :=
          mul_le_mul_of_nonneg_left hv (pow_nonneg (by linarith) j)
      _ ≤ 2 * (C * (n : ℝ) ^ (-d)) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hC nn)
      _ = 2 * C * (n : ℝ) ^ (-d) := by ring
  exact
    { subA := H.subA
      subZ := H.subZ
      accA := fun v hv => low Q Q' hQ lo A v (H.accA v hv)
      accZ := fun v hv => low (fun x y => Q y x) (fun x y => Q' y x) (fun x y => hQ y x)
        (fun x y => lo y x) Z v (H.accZ v hv)
      accsup := fun j h1 h2 v =>
        ⟨up Q Q' Q'0 hi A j h2 v (H.accsup j h1 h2 v).1,
          up (fun x y => Q y x) (fun x y => Q' y x) (fun x y => Q'0 y x) (fun x y => hi y x) Z j h2 v
            (H.accsup j h1 h2 v).2⟩ }

/-- A nonnegative matrix below twice a dispersed one is dispersed. -/
lemma dispersed_double {a D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ} {P Q : ι → ι → ℝ}
    (H : Dispersed a D cd nn n P) (hQ : ∀ x y, 0 ≤ Q x y) (h : ∀ x y, Q x y ≤ 2 * P x y)
    (hP : ∀ x y, 0 ≤ P x y) : Dispersed a D (2 * cd) nn n Q := by
  have supp : ∀ x y, Q x y ≠ 0 → P x y ≠ 0 := fun x y hq hp => hq <| by
    have := h x y
    rw [hp, mul_zero] at this
    exact le_antisymm this (hQ x y)
  refine ⟨fun x => ?_, fun y => ?_, fun C hC S T hS hT f g => ?_⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)) (H.row_deg x)
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, supp _ _ hy.2⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)) (H.col_deg y)
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, supp _ _ hx.2⟩
  have key := H.localNorm C hC S T hS hT (fun x => |f x|) (fun y => |g y|)
  simp only [sq_abs] at key
  have bound : |∑ x ∈ S, ∑ y ∈ T, Q x y * f x * g y| ≤
      2 * ∑ x ∈ S, ∑ y ∈ T, P x y * |f x| * |g y| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hQ x y)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h x y) (abs_nonneg (f x)))
      (abs_nonneg (g y))
    refine this.trans_eq (by ring)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at h1
  refine h1.trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left key (sq_nonneg 2)).trans_eq (by ring)

/-- **The reduction.** -/
theorem stepSystem_of (hNet : StepNetwork) (hRem : StepRemoval) (hLand : StepLandmarks) : StepSystem := by
  classical
  intro a B D cd M H₀ ha ha1 hB hD hcd hM
  obtain ⟨H₁, Rem⟩ := hRem a B D cd ha ha1 hB hD hcd
  obtain ⟨d, t, hd, ht, hat, k₁, cD, Net⟩ := hNet a B D cd M (max H₀ H₁) ha ha1 hB hD hcd hM
  obtain ⟨k₂, sx, hsx, Land⟩ := hLand a (B + 1) D (2 * cd) d M t ha ha1 (by linarith) hD
    (by linarith) hd hM ht hat
  refine ⟨max (max k₁ k₂) 1, cD, sx, hsx, fun k hk nn => ?_⟩
  have kk1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have kk2 : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have k1 : 1 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨c, C, c0, C0, Net⟩ := Net k kk1
  obtain ⟨n₃, Net⟩ := Net nn
  obtain ⟨ε₁, hε₁, n₁, Rem⟩ := Rem k cD k1 nn
  obtain ⟨ε₂, hε₂, Lm, nm, n₂, Land⟩ := Land k kk2 (c / 2) (2 * C) (by linarith) (by linarith) nn
  set ε : ℕ → ℝ := fun n => |ε₁ n| + |ε₂ n| with hε
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa using hε₁.abs.add hε₂.abs
  have h1 := hε₁.abs
  rw [abs_zero] at h1
  have lo : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ (1 - |ε₁ n|) ^ t := by
    have : Tendsto (fun n => (1 - |ε₁ n|) ^ t) atTop (𝓝 ((1 - 0) ^ t)) := (h1.const_sub 1).pow t
    rw [sub_zero, one_pow] at this
    exact this.eventually_const_le (by norm_num)
  have hi : ∀ᶠ n : ℕ in atTop, (1 + |ε₁ n|) ^ t ≤ 2 := by
    have : Tendsto (fun n => (1 + |ε₁ n|) ^ t) atTop (𝓝 ((1 + 0) ^ t)) := (h1.const_add 1).pow t
    rw [add_zero, one_pow] at this
    exact this.eventually_le_const (by norm_num)
  have small : ∀ᶠ n : ℕ in atTop, |ε₁ n| ≤ 1 := h1.eventually_le_const zero_lt_one
  have ev : ∀ᶠ n : ℕ in atTop, (n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n) ∧ |ε₁ n| ≤ 1 ∧
      1 / 2 ≤ (1 - |ε₁ n|) ^ t ∧ (1 + |ε₁ n|) ^ t ≤ 2 := by
    filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂, eventually_ge_atTop n₃, small, lo,
      hi] with n a b c d e f
    exact ⟨⟨a, b, c⟩, d, e, f⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨ε, hεt, Lm, nm, n₀, fun n hn ι _ _ lev P Γ Sd => ?_⟩
  obtain ⟨⟨m1, m2, m3⟩, e1, elo, ehi⟩ := hn₀ n hn
  obtain ⟨Ω, fΩ, q, R, A, Z, q0, q1, qx, Q⟩ := Net n m3 ι lev P Γ Sd
  have P0 := Sd.weights.nonneg
  have ball : ∀ (H H' : ℕ), H ≤ H' → ∀ (x : ι) (S : Finset ι), inBall Γ H x S ⊆ inBall Γ H' x S := by
    intro H H' hH x S y hy
    unfold inBall at hy ⊢
    rw [mem_filter] at hy ⊢
    obtain ⟨hyS, w, hw⟩ := hy
    exact ⟨hyS, w, hw.trans hH⟩
  -- the data of every outcome of positive probability
  have data : ∀ ω, q ω ≠ 0 → ∃ (Ps : ι → ι → ℝ) (μ : Equiv.Perm ι → ℝ)
      (J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ),
      FreeWeights lev (R ω) Ps ∧
      (∀ x y, x ∉ exits (R ω) → y ∉ entries (R ω) → |Ps x y - P x y| ≤ ε n * P x y) ∧
      (∀ x y, Ps x y ≠ 0 → P x y ≠ 0) ∧
      ProductLawOK (R ω) Ps (ε n) μ ∧ MatrixConc (R ω) Ps μ n Lm nm ∧
      RepairOK (R ω) Ps n M sx (ε n) μ J := by
    intro ω hω
    obtain ⟨Nw, -, hball, Acc⟩ := Q ω hω
    obtain ⟨Ps, Fw, hPs, hgap⟩ := Rem n m1 ι lev P Γ Sd (R ω) Nw.wiring Nw.supp
      (fun x => (card_le_card (ball H₁ _ (le_max_right _ _) x _)).trans (hball x))
    have f0 := freeW_nonneg (R := R ω) P0
    have hb : ∀ x y, |Ps x y - freeW (R ω) P x y| ≤ |ε₁ n| * freeW (R ω) P x y := fun x y =>
      (hPs x y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (f0 x y))
    have two : ∀ x y, Ps x y ≤ 2 * P x y := fun x y => by
      have h := (abs_le.1 (hb x y)).2
      have h' := mul_le_mul_of_nonneg_right e1 (f0 x y)
      have := freeW_le (R := R ω) P0 x y
      linarith
    have supp : ∀ x y, Ps x y ≠ 0 → P x y ≠ 0 := fun x y hq hp => hq <| by
      have := two x y
      rw [hp, mul_zero] at this
      exact le_antisymm this (Fw.nonneg x y)
    have Ld : LandmarkData a (B + 1) D (2 * cd) nn n lev (R ω) Ps :=
      { levels := Sd.levels
        size := Sd.size
        wiring := Nw.wiring
        weights := Fw
        dispersed := dispersed_double Sd.dispersed Fw.nonneg two P0
        gap := hgap }
    have Acc' := access_perturb Acc f0 c0.le C0.le (abs_nonneg _) e1 hb elo ehi
    obtain ⟨μ, J, PL, MC, RO⟩ := Land n m2 ι lev (R ω) Ps (A ω) (Z ω) Ld Acc'
    have le2 : ε₂ n ≤ ε n := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    have PL' : ProductLawOK (R ω) Ps (ε n) μ :=
      { nonneg := PL.nonneg
        sum_one := PL.sum_one
        supp := PL.supp
        marginal := fun x hx y =>
          (PL.marginal x hx y).trans (mul_le_mul_of_nonneg_right le2 (Fw.nonneg x y))
        density := fun h => by
          refine (PL.density h).trans (mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun x _ => Fw.nonneg _ _))
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) }
    have RO' : RepairOK (R ω) Ps n M sx (ε n) μ J :=
      { nonneg := RO.nonneg
        initial := RO.initial
        supp := RO.supp
        density := fun h => (RO.density h).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le2 (Nat.cast_nonneg _))) (PL.nonneg h))
        touched := RO.touched }
    refine ⟨Ps, μ, J, Fw, fun x y hx hy => ?_, supp, PL', MC, RO'⟩
    have e : freeW (R ω) P x y = P x y := if_pos ⟨hx, hy⟩
    have h := hb x y
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (P0 x y))
  choose! Ps μ J hFw hclose hsupp hPL hMC hRO using data
  -- the merged circuit
  let H : Ω → Equiv.Perm ι → Equiv.Perm ι := fun ω h =>
    if e : ∃ G : Equiv.Perm ι, IsCircuit G ∧ (∀ x, P x (G x) ≠ 0) ∧ ∀ x, x ∉ exits (R ω) → G x = h x
    then e.choose else h
  refine ⟨Ω, fΩ, q, R, Ps, μ, J, H, q0, q1, qx, fun ω hω => ?_⟩
  obtain ⟨Nw, hcard, hball, -⟩ := Q ω hω
  refine ⟨Nw.wiring, Nw.supp, hcard,
    fun x => (card_le_card (ball H₀ _ (le_max_left _ _) x _)).trans (hball x), hFw ω hω, hclose ω hω,
    hPL ω hω, hMC ω hω, hRO ω hω, fun h₀ h₁ T hJ => ?_⟩
  obtain ⟨hR, hfree, hcyc, -, -⟩ := (hRO ω hω).supp _ hJ
  have ex := exists_circuit Nw h₁ hR (fun x hx => hsupp ω hω _ _ (hfree x hx)) hcyc
  have eH : H ω h₁ = ex.choose := dif_pos ex
  rw [eH]
  exact ex.choose_spec

/-- Hence the assembly step, from the random network and the removal corollary. -/
theorem stepSystemAssembly_of (hNet : StepNetwork) (hRem : StepRemoval) : StepSystemAssembly :=
  fun hLand => stepSystem_of hNet hRem hLand

end Realization.System
