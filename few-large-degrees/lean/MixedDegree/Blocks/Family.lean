module

public import MixedDegree.Blocks.Laplace
public import BoundedDegree.Blocks.Typical

@[expose] public section

/-!
# Families of `t` blocks, and the weight of a set of families (the reduction of XI.5 to the uniform law)

Block `ι` has `m ι` colours of degrees `a ι i`; the blocks may be different.
-/

namespace MixedDegree.Blocks

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

local notation "sqF" => OneFactorizations.GaussEstimate.sq

variable {N t : ℕ} {m : Fin t → ℕ} {a : (ι : Fin t) → Fin (m ι) → ℕ}

/-! ## The data -/

/-- A family: at each vertex, one permutation of the places of each block. -/
abbrev Fam (N : ℕ) (a : (ι : Fin t) → Fin (m ι) → ℕ) := Fin N → (ι : Fin t) → Perm (Pl (a ι))

/-- The half-edges `(v, ι, p)`. -/
abbrev Half (N : ℕ) (a : (ι : Fin t) → Fin (m ι) → ℕ) := Fin N × (Σ ι, Pl (a ι))

/-- The labels of the cells. -/
abbrev Lb (m : Fin t → ℕ) := Σ ι : Fin t, Fin (m ι) × Fin (m ι)

/-- The cell map. -/
def cm (π : Fam N a) (h : Half N a) : Lb m := ⟨h.2.1, (h.2.2.1, (π h.1 h.2.1 h.2.2).1)⟩

/-- The block `ι` of a family. -/
abbrev blk (π : Fam N a) (ι : Fin t) : Fin N → Perm (Pl (a ι)) := fun v => π v ι

lemma card_cell (π : Fam N a) (ι : Fin t) (c : Fin (m ι) × Fin (m ι)) :
    Fintype.card {h // cm π h = (⟨ι, c⟩ : Lb m)} = M1 (blk π ι) c := by
  symm
  refine Fintype.card_of_bijective (f := fun h : {h // cm1 (blk π ι) h = c} =>
    (⟨(h.1.1, ⟨ι, h.1.2⟩), by
      have := h.2
      unfold cm1 blk at this
      exact Sigma.ext rfl (heq_of_eq this)⟩ : {h // cm π h = (⟨ι, c⟩ : Lb m)})) ⟨?_, ?_⟩
  · rintro ⟨⟨v, p⟩, hp⟩ ⟨⟨w, q⟩, hq⟩ h
    have h' := congrArg Subtype.val h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
    subst h1 h2
    rfl
  · rintro ⟨⟨v, i, p⟩, hp⟩
    unfold cm at hp
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hp
    subst h1
    exact ⟨⟨(v, p), eq_of_heq h2⟩, rfl⟩

/-- The configurations of a family. -/
abbrev confF (π : Fam N a) := BoundedDegree.Small.conf (cm π)

lemma card_confF (π : Fam N a) : ((confF π).card : ℝ) = ∏ ι : Fin t, w1 (blk π ι) := by
  unfold w1
  rw [BoundedDegree.Blocks.card_conf_gen, Fintype.prod_sigma, Nat.cast_prod]
  refine prod_congr rfl fun ι _ => ?_
  rw [Nat.cast_prod]
  exact prod_congr rfl fun c _ => by rw [card_cell]

/-! ## The integrand with `|x|` -/

section One

variable {k : ℕ} {b : Fin k → ℕ}

/-- All entries of `|y|` are within a factor `1 ± r` of `√(b i b l)`. -/
def Nr (b : Fin k → ℕ) (r : ℝ) : Set (Mat k) :=
  Set.univ.pi fun p => {u : ℝ | |u| ∈ Set.Icc ((1 - r) * Wm b p) ((1 + r) * Wm b p)}

lemma measurableSet_Nr (r : ℝ) : MeasurableSet (Nr b r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc.preimage continuous_abs.measurable

lemma Wm_le (p : Fin k × Fin k) : Wm b p ≤ (∑ i, b i : ℕ) := by
  have h : ∀ i, wa b i ≤ Real.sqrt (∑ i, b i : ℕ) := fun i =>
    Real.sqrt_le_sqrt (by exact_mod_cast single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  unfold Wm
  refine (mul_le_mul (h _) (h _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  exact Real.mul_self_sqrt (Nat.cast_nonneg _)

lemma volume_Nr_le (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 ≤ r) (hr1 : 4 * r * (∑ i, b i : ℕ) ≤ 1) :
    volume (Nr b r) ≤ 1 := by
  unfold Nr
  rw [volume_pi_pi]
  refine prod_le_one' fun p _ => ?_
  have w1 := one_le_Wm hb p
  have wl := Wm_le (b := b) p
  set W := Wm b p with hW
  have s : {u : ℝ | |u| ∈ Set.Icc ((1 - r) * W) ((1 + r) * W)}
      ⊆ Set.Icc ((1 - r) * W) ((1 + r) * W) ∪ Set.Icc (-((1 + r) * W)) (-((1 - r) * W)) := by
    intro u hu
    rcases le_or_gt 0 u with h | h
    · exact Or.inl (by rwa [Set.mem_setOf_eq, abs_of_nonneg h] at hu)
    · rw [Set.mem_setOf_eq, abs_of_neg h] at hu
      exact Or.inr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have rW : 0 ≤ r * W := mul_nonneg hr (by linarith)
  refine (measure_mono s).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left wl (show 0 ≤ 4 * r by linarith)
  nlinarith

lemma volume_Nr_ne_top (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 ≤ r) (hr1 : 4 * r * (∑ i, b i : ℕ) ≤ 1) :
    volume (Nr b r) ≠ ⊤ := ((volume_Nr_le hb hr hr1).trans_lt ENNReal.one_lt_top).ne

/-- `exp (N F(|y|))`. -/
def Wa (N : ℕ) (b : Fin k → ℕ) (y : Mat k) : ℝ := Ws N b (fun p => |y p|)

lemma continuous_Wa : Continuous (Wa N b) :=
  continuous_Ws.comp (continuous_pi fun p => continuous_abs.comp (continuous_apply p))

lemma per_Yx_abs_nonneg (hb : ∀ i, 0 < b i) (y : Mat k) : 0 ≤ per (Yx b fun p => |y p|) := by
  rw [per_Yx hb]
  exact div_nonneg (sum_nonneg fun π _ => prod_nonneg fun p _ => abs_nonneg _) (Aa_pos hb).le

lemma Yx_abs_nonneg (y : Mat k) (p) : 0 ≤ Yx b (fun p => |y p|) p :=
  div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma Wa_nonneg (hb : ∀ i, 0 < b i) (y : Mat k) : 0 ≤ Wa N b y := by
  unfold Wa Ws wt
  exact mul_nonneg (pow_nonneg (div_nonneg (per_Yx_abs_nonneg hb y) (Nat.cast_nonneg _)) _) (Real.exp_nonneg _)

lemma Wa_le_one (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (y : Mat k) : Wa N b y ≤ 1 := by
  have h := per_le_radial hs (x := Yx b fun p => |y p|) (Yx_abs_nonneg y)
  have F0 : (0 : ℝ) < (∑ i, b i)! := by exact_mod_cast Nat.factorial_pos _
  have h1 : per (Yx b fun p => |y p|) / (∑ i, b i)!
      ≤ Real.exp ((sqF (Yx b fun p => |y p|) - (∑ i, b i : ℕ) ^ 2) / (2 * (∑ i, b i : ℕ))) :=
    (div_le_iff₀' F0).2 h
  unfold Wa Ws wt
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (per_Yx_abs_nonneg hb y) F0.le) h1 N)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine le_of_eq ?_
  rw [← Real.exp_zero]
  congr 1
  ring

lemma Wa_le_Dom (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (hN0 : 0 < N) {r : ℝ} (hr : 0 < r)
    (h : 640 * ((∑ i, b i : ℕ) : ℝ) ^ 3 * r ≤ 1) {y : Mat k} (hy : y ∉ Nr b r) : Wa N b y ≤ Dom N b r y := by
  set z : Mat k := fun p => |y p| with hz
  have far : r ^ 2 ≤ sqF (Yx b z - 1) := by
    have e : Yx b z - 1 = Yx b (z - Wm b) := by rw [map_sub, Yx_Wm hb]
    rw [e, sq_Yx hb]
    obtain ⟨p, hp⟩ : ∃ p, |y p| ∉ Set.Icc ((1 - r) * Wm b p) ((1 + r) * Wm b p) := by
      by_contra hc
      apply hy
      intro p _
      by_contra hp
      exact hc ⟨p, hp⟩
    have w1 := one_le_Wm hb p
    have rW : r ≤ r * Wm b p := le_mul_of_one_le_right hr.le w1
    have h1 : r ^ 2 ≤ (z p - Wm b p) ^ 2 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
      have zp : z p = |y p| := rfl
      rcases hp with hp | hp
      · have : r ≤ Wm b p - z p := by rw [zp]; nlinarith
        nlinarith
      · have : r ≤ z p - Wm b p := by rw [zp]; nlinarith
        nlinarith
    exact h1.trans (single_le_sum (f := fun p => (z - Wm b) p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p))
  have p := per_le_far hs (x := Yx b z) (Yx_abs_nonneg y) hr h far
  have q := per_le_quarter hs (x := Yx b z) (Yx_abs_nonneg y)
  have pa : |per (Yx b z)| = per (Yx b z) := abs_of_nonneg (per_Yx_abs_nonneg hb y)
  have key := BoundedDegree.Blocks.abs_wt_le_restDom (N := N) (n := ∑ i, b i) (ρ := r) (x := Yx b z) hs hN0
    (pa.trans_le p) (pa.trans_le q)
  have e : Dom N b r y = Dom N b r z := by
    rw [Dom_eq hb, Dom_eq hb, hz, sq_abs']
  rw [e]
  change wt N (Yx b z) ≤ restDom N (∑ i, b i) r (Yx b z)
  exact (le_abs_self _).trans key

lemma integrableOn_Nr_compl (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (hN0 : 0 < N) {r : ℝ} (hr : 0 < r)
    (h : 640 * ((∑ i, b i : ℕ) : ℝ) ^ 3 * r ≤ 1) :
    IntegrableOn (Wa N b) (Nr b r)ᶜ ∧ ∫ y in (Nr b r)ᶜ, Wa N b y ≤ ∫ y : Mat k, Dom N b r y := by
  have di := integrable_Dom (N := N) hb (by omega : 0 < ∑ i, b i) r
  have m := (measurableSet_Nr (b := b) r).compl
  have i : IntegrableOn (Wa N b) (Nr b r)ᶜ := by
    refine Integrable.mono' di.integrableOn continuous_Wa.aestronglyMeasurable ?_
    refine (ae_restrict_iff' m).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Wa_nonneg hb _)]
    exact Wa_le_Dom hb hs hN0 hr h hy
  refine ⟨i, (setIntegral_mono_on i di.integrableOn m fun y hy => Wa_le_Dom hb hs hN0 hr h hy).trans ?_⟩
  exact setIntegral_le_integral di (Filter.Eventually.of_forall fun x => Dom_nonneg _ _)

/-- The scaling constant of the Gaussian variables. -/
def cs (N : ℕ) (b : Fin k → ℕ) : ℝ := Real.sqrt (N / (∑ i, b i : ℕ))

lemma cs_pos (hs : 0 < ∑ i, b i) (hN : 0 < N) : 0 < cs N b := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast hs
  exact Real.sqrt_pos.2 (div_pos NR sR)

/-- `∫ f(x) dx = c^(k²) ∫ f(c y) dy`. -/
lemma integral_cs (f : Mat k → ℝ) {c : ℝ} (c0 : 0 < c) :
    ∫ x : Mat k, f x = c ^ (k * k) * ∫ y : Mat k, f (c • y) := by
  have h := Measure.integral_comp_smul (volume : Measure (Mat k)) f c
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    abs_of_pos (inv_pos.2 (pow_pos c0 _)), smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]

/-- The weight of a block is the product of the pieces. -/
lemma cs_identity (hb : ∀ i, 0 < b i) :
    cs N b ^ (k * k + (∑ i, b i) * N) * Aa b ^ N * Real.exp (-((N : ℝ) * (∑ i, b i : ℕ) / 2))
        / Real.sqrt (2 * Real.pi) ^ (k * k)
      = Kf N b / (∑ i, b i)! ^ N := by
  have F : (((∑ i, b i)! : ℕ) : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos _).ne')
  unfold Kf cs
  field_simp

/-- The integrand of one block, with `|x|`. -/
def hab (N : ℕ) (b : Fin k → ℕ) (x : Mat k) : ℝ := pY b (fun p => |x p|) ^ N * gw x

lemma hab_nonneg (x : Mat k) : 0 ≤ hab N b x :=
  mul_nonneg (pow_nonneg (sum_nonneg fun π _ => prod_nonneg fun p _ => abs_nonneg _) _) (Real.exp_nonneg _)

lemma hab_cs (hb : ∀ i, 0 < b i) (hs : 0 < ∑ i, b i) (hN : 0 < N) (y : Mat k) :
    cs N b ^ (k * k) * hab N b (cs N b • y) = Kf N b * Real.sqrt (2 * Real.pi) ^ (k * k) * Wa N b y := by
  have c0 := cs_pos hs hN
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast hs
  have c2 : cs N b ^ 2 = N / (∑ i, b i : ℕ) := Real.sq_sqrt (div_pos NR sR).le
  have F0 : (((∑ i, b i)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have s2 : Real.sqrt (2 * Real.pi) ^ (k * k) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  have A0 := (Aa_pos hb).ne'
  have ex : gw (cs N b • y) = Real.exp (-((N : ℝ) * (∑ i, b i : ℕ) / 2))
      * Real.exp (-(N : ℝ) * ((sqF (Yx b fun p => |y p|) - (∑ i, b i : ℕ) ^ 2) / (2 * (∑ i, b i : ℕ)))) := by
    unfold gw
    rw [sq_smul, c2, sq_Yx hb, sq_abs', ← Real.exp_add]
    congr 1
    have := sR.ne'
    field_simp
    ring
  have ab : (fun p => |(cs N b • y) p|) = cs N b • (fun p => |y p|) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos c0]
  have e := cs_identity (N := N) hb
  rw [div_eq_iff s2] at e
  have ep : pY b (fun p => |y p|) = per (Yx b fun p => |y p|) * Aa b := by
    rw [per_Yx hb, div_mul_cancel₀ _ A0]
  unfold hab Wa Ws wt
  rw [ab, pY_smul, ex, mul_pow, ← pow_mul, div_pow, ep, mul_pow]
  rw [pow_add] at e
  have key : Kf N b * Real.sqrt (2 * Real.pi) ^ (k * k)
      = cs N b ^ (k * k) * cs N b ^ ((∑ i, b i) * N) * Aa b ^ N * Real.exp (-((N : ℝ) * (∑ i, b i : ℕ) / 2))
        * (((∑ i, b i)! : ℕ) : ℝ) ^ N := by
    rw [e]
    field_simp
  rw [key]
  field_simp

lemma integrable_hab : Integrable (hab N b) := by
  have h : ∀ ρ : Fin N → Perm (Pl b), Integrable fun x : Mat k => |(∏ c, x c ^ M1 ρ c) * gw x| :=
    fun ρ => (BoundedDegree.Blocks.integrable_mono1 _).abs
  have e : hab N b = fun x => ∑ ρ : Fin N → Perm (Pl b), |(∏ c, x c ^ M1 ρ c) * gw x| := by
    funext x
    unfold hab
    rw [pY_pow, sum_mul]
    refine sum_congr rfl fun ρ _ => ?_
    have g : |gw x| = gw x := abs_of_pos (Real.exp_pos _)
    rw [mono_eq, abs_mul, g, abs_prod]
    simp only [abs_pow]
  rw [e]
  exact integrable_finsetSum _ fun ρ _ => h ρ

lemma w1_le (ρ : Fin N → Perm (Pl b)) :
    w1 ρ ≤ (Real.sqrt (2 * Real.pi) ^ (k * k))⁻¹ * ∫ x : Mat k, mono (fun p => |x p|) ρ * gw x := by
  have s2 : 0 < Real.sqrt (2 * Real.pi) ^ (k * k) := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have e : Real.sqrt (2 * Real.pi) ^ (k * k) * w1 ρ = ∫ x : Mat k, (∏ c, x c ^ M1 ρ c) * gw x := by
    rw [BoundedDegree.Blocks.integral_mono1]
    unfold w1
    simp_rw [BoundedDegree.Blocks.mcount_eq_mom]
  rw [le_inv_mul_iff₀ s2, e]
  have f : (fun x : Mat k => mono (fun p => |x p|) ρ * gw x) = fun x => |(∏ c, x c ^ M1 ρ c) * gw x| := by
    funext x
    have g : |gw x| = gw x := abs_of_pos (Real.exp_pos _)
    rw [mono_eq, abs_mul, g, abs_prod]
    simp only [abs_pow]
  rw [f]
  exact (le_abs_self _).trans (abs_integral_le_integral_abs)

lemma integrable_mono_abs (ρ : Fin N → Perm (Pl b)) :
    Integrable fun x : Mat k => mono (fun p => |x p|) ρ * gw x := by
  have f : (fun x : Mat k => mono (fun p => |x p|) ρ * gw x) = fun x => |(∏ c, x c ^ M1 ρ c) * gw x| := by
    funext x
    have g : |gw x| = gw x := abs_of_pos (Real.exp_pos _)
    rw [mono_eq, abs_mul, g, abs_prod]
    simp only [abs_pow]
  rw [f]
  exact (BoundedDegree.Blocks.integrable_mono1 _).abs

/-- The bound of the monomials near the centre. -/
def Vb (N : ℕ) (b : Fin k → ℕ) (r : ℝ) : ℝ := (cs N b * (1 + r)) ^ ((∑ i, b i) * N) * Aa b ^ N

/-- The three integrals of one block: near the centre, far from it, and everywhere. -/
lemma block_bounds (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (hN : 0 < N) {r : ℝ} (hr : 0 < r)
    (h : 640 * ((∑ i, b i : ℕ) : ℝ) ^ 3 * r ≤ 1) :
    let A : Set (Mat k) := (fun x => (cs N b)⁻¹ • x) ⁻¹' Nr b r
    let S := Real.sqrt (2 * Real.pi) ^ (k * k)
    let D := ∫ y : Mat k, Dom N b r y
    MeasurableSet A ∧
      (∀ ρ : Fin N → Perm (Pl b), ∀ x ∈ A, mono (fun p => |x p|) ρ ≤ Vb N b r) ∧
      (∫ x, Aᶜ.indicator (hab N b) x) ≤ Kf N b * S * D ∧
      (∫ x, hab N b x) ≤ Kf N b * S * (1 + D) ∧
      Vb N b r * (∫ x, A.indicator gw x)
        ≤ Kf N b * S * (Real.exp (2 * N * (∑ i, b i : ℕ) * r) / (∑ i, b i)! ^ N) := by
  intro A S D
  set s : ℕ := ∑ i, b i with hsn
  have s0 : 0 < s := by omega
  set c := cs N b with hc
  have c0 : 0 < c := cs_pos s0 hN
  have S0 : 0 < S := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have D0 : 0 ≤ D := integral_nonneg fun y => Dom_nonneg _ _
  have r4 : 4 * r * (s : ℝ) ≤ 1 := by
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast s0
    have h1 : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ s1 (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 hr.le
    have : 0 ≤ (s : ℝ) * r := mul_nonneg (by linarith) hr.le
    nlinarith
  have mA : MeasurableSet A := (measurableSet_Nr r).preimage (measurable_const_smul _)
  have sc : ∀ x : Mat k, c⁻¹ • (c • x) = x := fun x => inv_smul_smul₀ c0.ne' x
  have KF := Kf_pos (N := N) hb s0 hN
  have fin : volume (Nr b r) ≠ ⊤ := volume_Nr_ne_top hb hr.le r4
  have vol : volume.real (Nr b r) ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (volume_Nr_le hb hr.le r4)
    rwa [ENNReal.toReal_one] at this
  refine ⟨mA, ?_, ?_, ?_, ?_⟩
  · intro ρ x hx
    have hx' : ∀ p, |x p| ≤ c * (1 + r) * Wm b p := by
      intro p
      have h1 := (hx p (Set.mem_univ _)).2
      change |c⁻¹ * x p| ≤ (1 + r) * Wm b p at h1
      rw [abs_mul, abs_of_pos (inv_pos.2 c0), inv_mul_le_iff₀ c0] at h1
      rwa [mul_assoc]
    have one : ∀ π : Perm (Pl b), ∏ p, Wm b (p.1, (π p).1) = Aa b := by
      intro π
      unfold Wm
      rw [prod_mul_distrib, Equiv.prod_comp π (fun p => wa b p.1), ← prod_mul_distrib]
      unfold Aa
      rw [← prod_Pl fun i => (b i : ℝ)]
      exact prod_congr rfl fun p _ => wa_mul _
    unfold mono
    refine (Finset.prod_le_prod₀ (fun v _ => prod_nonneg fun p _ => abs_nonneg _) fun v _ =>
      Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p _ => hx' _).trans (le_of_eq ?_)
    unfold Vb
    rw [← hc, ← hsn]
    simp only [prod_mul_distrib, one]
    simp only [prod_const, card_univ, card_Pl, Fintype.card_fin, ← hsn]
    rw [← pow_mul, ← pow_mul, mul_pow]
  · obtain ⟨wi, wle⟩ := integrableOn_Nr_compl (N := N) hb hs hN hr h
    rw [integral_cs (Aᶜ.indicator (hab N b)) c0, ← integral_const_mul]
    have e : (fun y : Mat k => c ^ (k * k) * Aᶜ.indicator (hab N b) (c • y))
        = (Nr b r)ᶜ.indicator fun y => Kf N b * S * Wa N b y := by
      funext y
      have m : (c • y) ∈ Aᶜ ↔ y ∈ (Nr b r)ᶜ := by
        change c⁻¹ • (c • y) ∉ Nr b r ↔ y ∉ Nr b r
        rw [sc]
      by_cases hy : y ∈ (Nr b r)ᶜ
      · rw [Set.indicator_of_mem (m.2 hy), Set.indicator_of_mem hy, hc, hab_cs hb s0 hN]
      · rw [Set.indicator_of_notMem (fun h => hy (m.1 h)), Set.indicator_of_notMem hy, mul_zero]
    rw [e, integral_indicator (measurableSet_Nr r).compl, integral_const_mul]
    exact mul_le_mul_of_nonneg_left wle (mul_nonneg KF.le S0.le)
  · obtain ⟨wi, wle⟩ := integrableOn_Nr_compl (N := N) hb hs hN hr h
    have win : IntegrableOn (Wa N b) (Nr b r) := by
      refine Measure.integrableOn_of_bounded (M := 1) fin continuous_Wa.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Wa_nonneg hb _)]
      exact Wa_le_one hb hs y
    have wint : Integrable (Wa N b) := by
      have := win.union wi
      rwa [Set.union_compl_self, integrableOn_univ] at this
    rw [integral_cs (hab N b) c0, ← integral_const_mul]
    have e : (fun y : Mat k => c ^ (k * k) * hab N b (c • y)) = fun y => Kf N b * S * Wa N b y :=
      funext fun y => hab_cs hb s0 hN y
    rw [e, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg KF.le S0.le)
    rw [← integral_add_compl (measurableSet_Nr r) wint]
    refine add_le_add ?_ wle
    have := setIntegral_mono_on win (integrableOn_const (C := (1 : ℝ)) fin) (measurableSet_Nr r)
      fun y _ => Wa_le_one hb hs y
    refine this.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact vol
  · have V0 : 0 ≤ Vb N b r := mul_nonneg (pow_nonneg (mul_nonneg c0.le (by linarith)) _)
      (pow_nonneg (Aa_pos hb).le _)
    have h1 : ∫ x, A.indicator gw x ≤ c ^ (k * k) * Real.exp (-((N : ℝ) * (s : ℕ) / 2 * (1 - r) ^ 2)) := by
      rw [integral_cs (A.indicator gw) c0]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg c0.le _)
      have e : (fun y : Mat k => A.indicator gw (c • y)) = (Nr b r).indicator fun y => gw (c • y) := by
        funext y
        have m : (c • y) ∈ A ↔ y ∈ Nr b r := by
          change c⁻¹ • (c • y) ∈ Nr b r ↔ y ∈ Nr b r
          rw [sc]
        by_cases hy : y ∈ Nr b r
        · rw [Set.indicator_of_mem (m.2 hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (fun h => hy (m.1 h)), Set.indicator_of_notMem hy]
      rw [e, integral_indicator (measurableSet_Nr r)]
      have bd : ∀ y ∈ Nr b r, gw (c • y) ≤ Real.exp (-((N : ℝ) * (s : ℕ) / 2 * (1 - r) ^ 2)) := by
        intro y hy
        unfold gw
        refine Real.exp_le_exp.2 ?_
        rw [sq_smul]
        have r1 : r ≤ 1 := by
          have s1 : (1 : ℝ) ≤ s := by exact_mod_cast s0
          have := le_mul_of_one_le_right (show 0 ≤ 4 * r by linarith) s1
          linarith
        have h2 : (s : ℝ) * s * (1 - r) ^ 2 ≤ sqF y := by
          have : ∀ p : Fin k × Fin k, (b p.1 : ℝ) * b p.2 * (1 - r) ^ 2 ≤ y p ^ 2 := by
            intro p
            have h3 := (hy p (Set.mem_univ _)).1
            have w0 : 0 ≤ Wm b p := by have := one_le_Wm hb p; linarith
            have := pow_le_pow_left₀ (mul_nonneg (by linarith) w0) h3 2
            rw [sq_abs, mul_pow] at this
            have w2 : Wm b p ^ 2 = (b p.1 : ℝ) * b p.2 := by
              unfold Wm; rw [mul_pow, wa_sq, wa_sq]
            rw [w2] at this
            linarith
          refine le_trans (le_of_eq ?_) (sum_le_sum fun p (_ : p ∈ univ) => this p)
          rw [← sum_mul, Fintype.sum_prod_type]
          simp only
          rw [← sum_mul_sum, ← Nat.cast_sum, ← hsn]
        have NR : (0 : ℝ) < N := by exact_mod_cast hN
        have sR : (0 : ℝ) < s := by exact_mod_cast s0
        have c2 : c ^ 2 = N / s := by
          rw [hc]; unfold cs; rw [← hsn]; exact Real.sq_sqrt (div_pos NR sR).le
        have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
        have e4 : c ^ 2 * ((s : ℝ) * s * (1 - r) ^ 2) = (N : ℝ) * s * (1 - r) ^ 2 := by
          rw [c2]; field_simp
        rw [e4] at h4
        linarith
      refine (setIntegral_mono_on (Measure.integrableOn_of_bounded (M := 1) fin
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_sq.comp (continuous_const_smul c)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)) (integrableOn_const fin) (measurableSet_Nr r) bd).trans ?_
      · change ‖gw (c • y)‖ ≤ 1
        rw [Real.norm_eq_abs]
        unfold gw
        rw [Real.abs_exp]
        exact Real.exp_le_one_iff.2 (by have := sq_nonneg' (c • y); linarith)
      · rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) vol
    refine (mul_le_mul_of_nonneg_left h1 V0).trans ?_
    have e := cs_identity (N := N) hb
    rw [← hc, ← hsn, pow_add, div_eq_iff S0.ne'] at e
    have expo : (1 + r) ^ (s * N) * Real.exp (-((N : ℝ) * (s : ℕ) / 2 * (1 - r) ^ 2))
        ≤ Real.exp (2 * N * (s : ℕ) * r) * Real.exp (-((N : ℝ) * (s : ℕ) / 2)) := by
      have h2 : (1 + r) ^ (s * N) ≤ Real.exp (((s * N : ℕ) : ℝ) * r) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) _
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have p : 0 ≤ (N : ℝ) * (s : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have q := mul_nonneg p (sq_nonneg r)
      have : (((s * N : ℕ) : ℝ)) = (N : ℝ) * (s : ℕ) := by push_cast; ring
      rw [this]
      nlinarith
    have A0 : 0 ≤ Aa b ^ N := pow_nonneg (Aa_pos hb).le _
    unfold Vb
    rw [← hc, ← hsn, mul_pow c]
    calc c ^ (s * N) * (1 + r) ^ (s * N) * Aa b ^ N
          * (c ^ (k * k) * Real.exp (-((N : ℝ) * (s : ℕ) / 2 * (1 - r) ^ 2)))
        = c ^ (k * k) * c ^ (s * N) * Aa b ^ N
          * ((1 + r) ^ (s * N) * Real.exp (-((N : ℝ) * (s : ℕ) / 2 * (1 - r) ^ 2))) := by ring
      _ ≤ c ^ (k * k) * c ^ (s * N) * Aa b ^ N
          * (Real.exp (2 * N * (s : ℕ) * r) * Real.exp (-((N : ℝ) * (s : ℕ) / 2))) :=
          mul_le_mul_of_nonneg_left expo (mul_nonneg (mul_nonneg (pow_nonneg c0.le _) (pow_nonneg c0.le _)) A0)
      _ = (c ^ (k * k) * c ^ (s * N) * Aa b ^ N * Real.exp (-((N : ℝ) * (s : ℕ) / 2)))
          * Real.exp (2 * N * (s : ℕ) * r) := by ring
      _ = Kf N b * S * (Real.exp (2 * N * (s : ℕ) * r) / (s)! ^ N) := by
          rw [e]; ring

end One

/-! ## The weight of a set of families -/

/-- **The weight of a set of families** is small if the set is small for the uniform law. -/
theorem sum_conf_le (E : Finset (Fam N a)) (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 3 ≤ ∑ i, a ι i) (hN : 0 < N)
    {r : ℝ} (hr : 0 < r) (h : ∀ ι, 640 * ((∑ i, a ι i : ℕ) : ℝ) ^ 3 * r ≤ 1) :
    ∑ π ∈ E, ((confF π).card : ℝ) ≤ (∏ ι, Kf N (a ι)) *
      ((E.card : ℝ) / (∏ ι, ((∑ i, a ι i)! : ℝ) ^ N) * Real.exp (2 * N * (∑ ι, (∑ i, a ι i : ℕ) : ℝ) * r)
        + ∑ j, (∫ y : Mat (m j), Dom N (a j) r y)
            * ∏ ι ∈ univ.erase j, (1 + ∫ y : Mat (m ι), Dom N (a ι) r y)) := by
  set D : Fin t → ℝ := fun ι => ∫ y : Mat (m ι), Dom N (a ι) r y with hD
  have D0 : ∀ ι, 0 ≤ D ι := fun ι => integral_nonneg fun y => Dom_nonneg _ _
  set S : Fin t → ℝ := fun ι => Real.sqrt (2 * Real.pi) ^ (m ι * m ι) with hS
  have S0 : ∀ ι, 0 < S ι := fun ι => pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have KF : ∀ ι, 0 < Kf N (a ι) := fun ι => Kf_pos (ha ι) (by have := hs ι; omega) hN
  set A : (ι : Fin t) → Set (Mat (m ι)) := fun ι => (fun x => (cs N (a ι))⁻¹ • x) ⁻¹' Nr (a ι) r with hA
  have BB := fun ι => block_bounds (N := N) (ha ι) (hs ι) hN hr (h ι)
  have mA : ∀ ι, MeasurableSet (A ι) := fun ι => (BB ι).1
  set V : Fin t → ℝ := fun ι => Vb N (a ι) r with hV
  have V0 : ∀ ι, 0 ≤ V ι := fun ι => mul_nonneg
    (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) _) (pow_nonneg (Aa_pos (ha ι)).le _)
  set g1 : (ι : Fin t) → Mat (m ι) → ℝ := fun ι => (A ι).indicator gw with hg1
  set g2 : (ι : Fin t) → Mat (m ι) → ℝ := fun ι => (A ι)ᶜ.indicator (hab N (a ι)) with hg2
  have gwi : ∀ k, Integrable (gw (k := k)) := fun k => by
    have := BoundedDegree.Blocks.integrable_mono1 (k := k) fun _ => 0
    simpa using this
  have i1 : ∀ ι, Integrable (g1 ι) := fun ι => (gwi _).indicator (mA ι)
  have i2 : ∀ ι, Integrable (g2 ι) := fun ι => integrable_hab.indicator (mA ι).compl
  have hai : ∀ ι, Integrable (hab N (a ι)) := fun ι => integrable_hab
  have g10 : ∀ ι x, 0 ≤ g1 ι x := fun ι x => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) x
  have g20 : ∀ ι x, 0 ≤ g2 ι x := fun ι x => Set.indicator_nonneg (fun _ _ => hab_nonneg _) x
  have prodint : ∀ F : (ι : Fin t) → Mat (m ι) → ℝ, (∀ ι, Integrable (F ι)) →
      Integrable (fun X : (ι : Fin t) → Mat (m ι) => ∏ ι, F ι (X ι)) ∧
        ∫ X : (ι : Fin t) → Mat (m ι), ∏ ι, F ι (X ι) = ∏ ι, ∫ x, F ι x := fun F hF =>
    ⟨Integrable.fintype_prod_dep hF, integral_fintype_prod_volume_eq_prod F⟩
  set mi : Fam N a → (ι : Fin t) → Mat (m ι) → ℝ := fun π ι x => mono (fun p => |x p|) (blk π ι) * gw x with hmi
  have mii : ∀ π ι, Integrable (mi π ι) := fun π ι => integrable_mono_abs _
  have mi0 : ∀ π ι x, 0 ≤ mi π ι x := fun π ι x =>
    mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_nonneg _)
  set hh : Fin t → (ι : Fin t) → Mat (m ι) → ℝ := fun j ι => if ι = j then g2 ι else hab N (a ι) with hhh
  have hhi : ∀ j ι, Integrable (hh j ι) := fun j ι => by
    simp only [hhh]; split_ifs
    exacts [i2 _, hai _]
  have hh0 : ∀ j ι x, 0 ≤ hh j ι x := fun j ι x => by
    simp only [hhh]; split_ifs
    exacts [g20 _ x, hab_nonneg x]
  have pt : ∀ X : (ι : Fin t) → Mat (m ι), ∑ π ∈ E, ∏ ι, mi π ι (X ι)
      ≤ (E.card : ℝ) * (∏ ι, V ι * g1 ι (X ι)) + ∑ j, ∏ ι, hh j ι (X ι) := by
    intro X
    have s0 : 0 ≤ ∑ j, ∏ ι, hh j ι (X ι) := sum_nonneg fun j _ => prod_nonneg fun ι _ => hh0 _ _ _
    have n0 : 0 ≤ (E.card : ℝ) * ∏ ι, V ι * g1 ι (X ι) :=
      mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => mul_nonneg (V0 _) (g10 _ _))
    by_cases hall : ∀ ι, X ι ∈ A ι
    · refine le_add_of_le_of_nonneg ?_ s0
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun π _ => Finset.prod_le_prod₀ (fun ι _ => mi0 _ _ _) fun ι _ => ?_
      rw [hmi, hg1]
      simp only [Set.indicator_of_mem (hall ι)]
      exact mul_le_mul_of_nonneg_right ((BB ι).2.1 _ _ (hall ι)) (Real.exp_nonneg _)
    · obtain ⟨j, hj⟩ := not_forall.1 hall
      refine le_add_of_nonneg_of_le n0 ?_
      refine le_trans ?_ (single_le_sum (f := fun j => ∏ ι, hh j ι (X ι))
        (fun j _ => prod_nonneg fun ι _ => hh0 _ _ _) (mem_univ j))
      have e : ∀ ι, hh j ι (X ι) = hab N (a ι) (X ι) := by
        intro ι
        simp only [hhh]
        split_ifs with h
        · subst h
          rw [hg2]
          exact Set.indicator_of_mem (s := (A ι)ᶜ) hj _
        · rfl
      simp_rw [e]
      have all : ∑ π : Fam N a, ∏ ι, mi π ι (X ι) = ∏ ι, hab N (a ι) (X ι) := by
        have e2 : ∀ ι, hab N (a ι) (X ι) = ∑ ρ : Fin N → Perm (Pl (a ι)), mono (fun p => |X ι p|) ρ * gw (X ι) := by
          intro ι
          unfold hab
          rw [pY_pow, sum_mul]
        simp_rw [e2]
        rw [prod_univ_sum, Fintype.piFinset_univ]
        exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin N) (ι : Fin t) => Perm (Pl (a ι))) _ _
          fun π => rfl
      exact (sum_le_univ_sum_of_nonneg fun π => prod_nonneg fun ι _ => mi0 _ _ _).trans_eq all
  have L : ∑ π ∈ E, ((confF π).card : ℝ)
      ≤ (∏ ι, S ι)⁻¹ * ∫ X : (ι : Fin t) → Mat (m ι), ∑ π ∈ E, ∏ ι, mi π ι (X ι) := by
    rw [integral_finsetSum _ fun π _ => (prodint _ (mii π)).1, mul_sum]
    refine sum_le_sum fun π _ => ?_
    rw [card_confF, (prodint _ (mii π)).2, ← prod_inv_distrib, ← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => w1_nonneg _) fun ι _ => w1_le _
  have v1 : ∀ ι, Integrable fun x => V ι * g1 ι x := fun ι => (i1 ι).const_mul (V ι)
  have R : ∫ X : (ι : Fin t) → Mat (m ι), ∑ π ∈ E, ∏ ι, mi π ι (X ι)
      ≤ (E.card : ℝ) * (∏ ι, V ι * ∫ x, g1 ι x) + ∑ j : Fin t, ∏ ι, ∫ x, hh j ι x := by
    have a1 : Integrable fun X : (ι : Fin t) → Mat (m ι) => (E.card : ℝ) * ∏ ι, V ι * g1 ι (X ι) :=
      ((prodint _ v1).1).const_mul _
    have a2 : Integrable fun X : (ι : Fin t) → Mat (m ι) => ∑ j, ∏ ι, hh j ι (X ι) :=
      integrable_finsetSum _ fun j _ => (prodint _ (hhi j)).1
    refine (integral_mono (integrable_finsetSum _ fun π _ => (prodint _ (mii π)).1) (a1.add a2) pt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add a1 a2, integral_const_mul, (prodint _ v1).2, integral_finsetSum _ fun j _ => (prodint _ (hhi j)).1]
    congr 1
    · exact congrArg₂ _ rfl (prod_congr rfl fun ι _ => integral_const_mul _ _)
    · exact sum_congr rfl fun j _ => (prodint _ (hhi j)).2
  have H : ∀ j : Fin t, ∏ ι, ∫ x, hh j ι x
      ≤ (∏ ι, Kf N (a ι) * S ι) * (D j * ∏ ι ∈ univ.erase j, (1 + D ι)) := by
    intro j
    rw [← mul_prod_erase univ (fun ι => ∫ x, hh j ι x) (mem_univ j),
      ← mul_prod_erase univ (fun ι => Kf N (a ι) * S ι) (mem_univ j)]
    have e1 : ∫ x, hh j j x = ∫ x, g2 j x := by simp [hhh]
    have e2 : ∏ ι ∈ univ.erase j, ∫ x, hh j ι x = ∏ ι ∈ univ.erase j, ∫ x, hab N (a ι) x :=
      prod_congr rfl fun ι hι => by simp [hhh, (mem_erase.1 hι).1]
    rw [e1, e2]
    have le : ∏ ι ∈ univ.erase j, ∫ x, hab N (a ι) x
        ≤ ∏ ι ∈ univ.erase j, Kf N (a ι) * S ι * (1 + D ι) :=
      Finset.prod_le_prod₀ (fun ι _ => integral_nonneg fun x => hab_nonneg x) fun ι _ => (BB ι).2.2.2.1
    refine (mul_le_mul (BB j).2.2.1 le (prod_nonneg fun ι _ => integral_nonneg fun x => hab_nonneg x)
      (mul_nonneg (mul_nonneg (KF j).le (S0 j).le) (D0 j))).trans_eq ?_
    rw [prod_mul_distrib]
    ring
  have N1 : ∏ ι, V ι * ∫ x, g1 ι x
      ≤ (∏ ι, Kf N (a ι) * S ι)
        * (Real.exp (2 * N * (∑ ι, (∑ i, a ι i : ℕ) : ℝ) * r) / ∏ ι, ((∑ i, a ι i)! : ℝ) ^ N) := by
    refine (Finset.prod_le_prod₀ (fun ι _ => mul_nonneg (V0 ι) (integral_nonneg (g10 ι)))
      fun ι _ => (BB ι).2.2.2.2).trans_eq ?_
    rw [prod_mul_distrib, prod_div_distrib, ← Real.exp_sum]
    congr 3
    rw [mul_sum, sum_mul]
  have P0 : 0 < ∏ ι, S ι := prod_pos fun ι _ => S0 ι
  refine L.trans ((mul_le_mul_of_nonneg_left (R.trans (add_le_add
    (mul_le_mul_of_nonneg_left N1 (Nat.cast_nonneg _)) (sum_le_sum fun j _ => H j)))
    (inv_nonneg.2 P0.le)).trans_eq ?_)
  have F : (∏ ι, ((∑ i, a ι i)! : ℝ) ^ N) ≠ 0 :=
    prod_ne_zero_iff.2 fun ι _ => pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [← mul_sum, prod_mul_distrib]
  have := P0.ne'
  simp only [hD]
  field_simp

end

end MixedDegree.Blocks
