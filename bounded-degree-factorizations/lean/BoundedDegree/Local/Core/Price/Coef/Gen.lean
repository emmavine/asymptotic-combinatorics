module

public import BoundedDegree.Local.Cumulants.Formula

@[expose] public section

/-!
# Generic facts: bounds of cumulants, and the cumulant expansion of `log E[exp(∑ wᵢ obsᵢ)]`
for a product of site densities which depend on the site
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
open scoped Real Classical Topology

noncomputable section

/-! ## Bounds -/

/-- A product is Lipschitz in its factors. -/
lemma norm_prod_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (A e : ι → ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A i) (hb : ∀ i ∈ s, ‖b i‖ ≤ A i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ A i * e i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (∏ i ∈ s, A i) * ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    simp only [mem_cons, forall_eq_or_imp] at ha hb he hd
    have h := ih ha.2 hb.2 he.2 hd.2
    have A0 : 0 ≤ A x := le_trans (norm_nonneg _) ha.1
    have P0 : 0 ≤ ∏ i ∈ s, A i := prod_nonneg fun i hi => le_trans (norm_nonneg _) (ha.2 i hi)
    have hbs : ‖∏ i ∈ s, b i‖ ≤ ∏ i ∈ s, A i := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) hb.2
    rw [prod_cons, prod_cons, prod_cons, sum_cons]
    have e1 : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i
        = a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul ha.1 h (norm_nonneg _) A0
    have h2 := mul_le_mul hd.1 hbs (norm_nonneg _) (mul_nonneg A0 he.1)
    refine (add_le_add h1 h2).trans (le_of_eq (by ring))

/-- The bound of a cumulant of order at most `n` from the bound `B` of the moments. -/
def cB (B : ℝ) (n : ℕ) : ℝ := (2 ^ (n + 1) * (B + 1)) ^ n

lemma one_le_cB {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : 1 ≤ cB B n := by
  unfold cB
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by linarith))

lemma cB_mono {B : ℝ} (hB : 0 ≤ B) {m n : ℕ} (h : m ≤ n) : cB B m ≤ cB B n := by
  unfold cB
  have h1 : (2 : ℝ) ^ (m + 1) * (B + 1) ≤ 2 ^ (n + 1) * (B + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by linarith)
  refine (pow_le_pow_left₀ (by positivity) h1 m).trans (pow_le_pow_right₀ ?_ h)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by linarith)

lemma cB_step {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : (B + 1) * (1 + 2 ^ (n + 1) * cB B n) ≤ cB B (n + 1) := by
  have h1 := one_le_cB hB n
  have h2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ one_le_two
  have h3 : cB B (n + 1) = (2 ^ (n + 2) * (B + 1)) ^ n * (2 ^ (n + 2) * (B + 1)) := pow_succ _ _
  have h4 : cB B n ≤ (2 ^ (n + 2) * (B + 1)) ^ n := by
    unfold cB
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (by omega)) (by linarith)) n
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (2 : ℝ) ^ (n + 2) * (B + 1) by positivity)
  refine le_trans ?_ (h3 ▸ h5)
  have h6 : (1 : ℝ) ≤ 2 ^ (n + 1) * cB B n := one_le_mul_of_one_le_of_one_le h2 h1
  have h7 := mul_le_mul_of_nonneg_left (add_le_add_left h6 (2 ^ (n + 1) * cB B n))
    (show 0 ≤ B + 1 by linarith)
  refine le_trans ?_ (le_trans h7 (le_of_eq (by rw [pow_succ 2 (n + 1)]; ring)))
  exact le_of_eq (by ring)

variable {ι : Type*} [DecidableEq ι]

lemma card_pt_erase_le (s : Finset ι) (i : ι) : (((pt s i).erase s).card : ℝ) ≤ 2 ^ s.card := by
  have h : ((pt s i).erase s).card ≤ 2 ^ s.card := by
    rw [← card_powerset]
    exact card_le_card ((erase_subset _ _).trans (filter_subset _ _))
  exact_mod_cast h

lemma norm_cum_le (M : Finset ι → ℂ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∀ s : Finset ι, s.card ≤ n → (∀ t ⊆ s, ‖M t‖ ≤ B) → ‖cum M s‖ ≤ cB B n := by
  induction n with
  | zero =>
    intro s hs _
    rw [card_eq_zero.1 (Nat.le_zero.1 hs), cum_empty, norm_zero]
    exact le_trans zero_le_one (one_le_cB hB 0)
  | succ n ih =>
    intro s hs hM
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [cum_empty, norm_zero]
      exact le_trans zero_le_one (one_le_cB hB _)
    rw [cum_choose M s hne]
    have h1 : ‖∑ C ∈ (pt s hne.choose).erase s, cum M C * M (s \ C)‖ ≤ 2 ^ (n + 1) * cB B n * B := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ C ∈ (pt s hne.choose).erase s, ‖cum M C * M (s \ C)‖ ≤ cB B n * B := by
        intro C hC
        have hC' := mem_erase.1 hC
        have hCs := (mem_pt.1 hC'.2).1
        rw [norm_mul]
        refine mul_le_mul (ih C ?_ fun t ht => hM t (ht.trans hCs)) (hM _ sdiff_subset)
          (norm_nonneg _) (le_trans zero_le_one (one_le_cB hB n))
        have := ssub_of_mem_erase hC
        omega
      refine (sum_le_sum h2).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_right ((card_pt_erase_le s _).trans
        (pow_le_pow_right₀ one_le_two hs)) (mul_nonneg (le_trans zero_le_one (one_le_cB hB n)) hB)
    refine (norm_sub_le _ _).trans ((add_le_add (hM s subset_rfl) h1).trans ?_)
    refine le_trans ?_ (cB_step hB n)
    have h3 : 0 ≤ 2 ^ (n + 1) * cB B n :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_cB hB n))
    have e : (B + 1) * (1 + 2 ^ (n + 1) * cB B n)
        = (B + 2 ^ (n + 1) * cB B n * B) + (1 + 2 ^ (n + 1) * cB B n) := by ring
    rw [e]
    linarith

/-- The difference of two cumulants. -/
def cD (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + 2 ^ (n + 1) * (cD B n * B + cB B n)

lemma cD_nonneg {B : ℝ} (hB : 0 ≤ B) : ∀ n, 0 ≤ cD B n
  | 0 => le_rfl
  | n + 1 => by
    have := cD_nonneg hB n
    have := le_trans zero_le_one (one_le_cB hB n)
    unfold cD; positivity

lemma norm_cum_sub_le (M M' : Finset ι → ℂ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (n : ℕ) :
    ∀ s : Finset ι, s.card ≤ n → (∀ t ⊆ s, ‖M t‖ ≤ B) → (∀ t ⊆ s, ‖M' t‖ ≤ B)
      → (∀ t ⊆ s, ‖M t - M' t‖ ≤ D) → ‖cum M s - cum M' s‖ ≤ cD B n * D := by
  induction n with
  | zero =>
    intro s hs _ _ _
    rw [card_eq_zero.1 (Nat.le_zero.1 hs), cum_empty, cum_empty, sub_zero, norm_zero]
    simp [cD]
  | succ n ih =>
    intro s hs hM hM' hd
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [cum_empty, cum_empty, sub_zero, norm_zero]
      exact mul_nonneg (cD_nonneg hB _) hD
    rw [cum_choose M s hne, cum_choose M' s hne]
    have h1 : ‖(∑ C ∈ (pt s hne.choose).erase s, cum M C * M (s \ C))
        - ∑ C ∈ (pt s hne.choose).erase s, cum M' C * M' (s \ C)‖
          ≤ 2 ^ (n + 1) * ((cD B n * B + cB B n) * D) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ C ∈ (pt s hne.choose).erase s,
          ‖cum M C * M (s \ C) - cum M' C * M' (s \ C)‖ ≤ (cD B n * B + cB B n) * D := by
        intro C hC
        have hC' := mem_erase.1 hC
        have hCs := (mem_pt.1 hC'.2).1
        have hcard : C.card ≤ n := by
          have := ssub_of_mem_erase hC
          omega
        have e : cum M C * M (s \ C) - cum M' C * M' (s \ C)
            = (cum M C - cum M' C) * M (s \ C) + cum M' C * (M (s \ C) - M' (s \ C)) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h3 := ih C hcard (fun t ht => hM t (ht.trans hCs)) (fun t ht => hM' t (ht.trans hCs))
          (fun t ht => hd t (ht.trans hCs))
        have h4 := mul_le_mul h3 (hM _ (sdiff_subset (s := s) (t := C))) (norm_nonneg _)
          (mul_nonneg (cD_nonneg hB n) hD)
        have h5 := mul_le_mul (norm_cum_le M' hB n C hcard fun t ht => hM' t (ht.trans hCs))
          (hd _ (sdiff_subset (s := s) (t := C))) (norm_nonneg _)
          (le_trans zero_le_one (one_le_cB hB n))
        exact (add_le_add h4 h5).trans (le_of_eq (by ring))
      refine (sum_le_sum h2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have := cD_nonneg hB n
      have := le_trans zero_le_one (one_le_cB hB n)
      exact mul_le_mul_of_nonneg_right ((card_pt_erase_le s _).trans
        (pow_le_pow_right₀ one_le_two hs)) (by positivity)
    have e : M s - (∑ C ∈ (pt s hne.choose).erase s, cum M C * M (s \ C))
          - (M' s - ∑ C ∈ (pt s hne.choose).erase s, cum M' C * M' (s \ C))
        = (M s - M' s) - ((∑ C ∈ (pt s hne.choose).erase s, cum M C * M (s \ C))
          - ∑ C ∈ (pt s hne.choose).erase s, cum M' C * M' (s \ C)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (hd s subset_rfl) h1).trans (le_of_eq ?_))
    simp only [cD]
    ring

/-! ## Sites -/

variable {N : ℕ} {α : Type*} [Fintype α]

/-- Site densities, centred observables and the exponents of the items. -/
structure Sys (N : ℕ) (α : Type*) where
  σ : Fin N → ℝ → ℂ
  η : Fin N → ℝ → ℂ
  e : α → Fin N → ℕ
  cσ : ∀ v, Continuous (σ v)
  cη : ∀ v, Continuous (η v)
  one : ∀ v, ∫ y, σ v y ∂arc = 1
  cen : ∀ v, ∫ y, σ v y * η v y ∂arc = 0

variable (s : Sys N α)

def Sys.mu (v : Fin N) (q : ℕ) : ℂ := ∫ y, s.σ v y * s.η v y ^ q ∂arc

def Sys.Mm (Z : Multiset α) : ℂ := ∏ v, s.mu v ((Z.map fun i => s.e i v).sum)

def Sys.obs (i : α) (φ : Fin N → ℝ) : ℂ := ∏ v, s.η v (φ v) ^ s.e i v

def Sys.P (φ : Fin N → ℝ) : ℂ := ∏ v, s.σ v (φ v)

def Sys.EE (w : α → ℂ) (z : ℂ) : ℂ :=
  ∫ φ, s.P φ * cexp (z * ∑ i, w i * s.obs i φ) ∂(Measure.pi fun _ => arc)

lemma Sys.mu_zero (v : Fin N) : s.mu v 0 = 1 := by simp [Sys.mu, s.one]

lemma Sys.mu_one (v : Fin N) : s.mu v 1 = 0 := by simp [Sys.mu, s.cen]

lemma Sys.Mm_zero : s.Mm 0 = 1 := by simp [Sys.Mm, s.mu_zero]

lemma Sys.cP : Continuous s.P :=
  continuous_finsetProd _ fun v _ => (s.cσ v).comp (continuous_apply v)

lemma Sys.cobs (i : α) : Continuous (s.obs i) :=
  continuous_finsetProd _ fun v _ => ((s.cη v).comp (continuous_apply v)).pow _

lemma Sys.integral_mono {n : ℕ} (f : Fin n → α) :
    ∫ φ, s.P φ * ∏ i, s.obs (f i) φ ∂(Measure.pi fun _ => arc) = Mf s.Mm f univ := by
  have h : ∀ φ : Fin N → ℝ, s.P φ * ∏ i, s.obs (f i) φ
      = ∏ v, s.σ v (φ v) * s.η v (φ v) ^ (∑ i, s.e (f i) v) := by
    intro φ
    unfold Sys.P Sys.obs
    rw [prod_comm, ← prod_mul_distrib]
    exact prod_congr rfl fun v _ => by rw [prod_pow_eq_pow_sum]
  simp only [h]
  rw [integral_fintype_prod_eq_prod (fun v (y : ℝ) => s.σ v y * s.η v y ^ (∑ i, s.e (f i) v))]
  unfold Mf Sys.Mm Sys.mu
  refine prod_congr rfl fun v _ => ?_
  rw [Multiset.map_map]
  rfl

/-- The support of the product measure. -/
lemma ae_cube : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc),
    φ ∈ Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have h1 : ∀ᵐ y ∂arc, y ∈ Set.Icc (0 : ℝ) (2 * π) := by
    unfold arc
    exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => Set.Ioc_subset_Icc_self hy
  have h2 : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc), ∀ v, φ v ∈ Set.Icc (0 : ℝ) (2 * π) :=
    ae_all_iff.2 fun v => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => arc) (i := v)).eventually h1
  exact h2.mono fun φ hφ v _ => hφ v

lemma integrable_cube {f : (Fin N → ℝ) → ℂ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin N => arc) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable B (ae_cube.mono fun φ hφ => hB φ hφ)

lemma Sys.hasSum_EE (w : α → ℂ) (z : ℂ) :
    HasSum (fun n => z ^ n / n.factorial * Ecoef s.Mm w n) (s.EE w z) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  set X : (Fin N → ℝ) → ℂ := fun φ => ∑ i, w i * s.obs i φ with hX
  have cX : Continuous X := continuous_finsetSum _ fun i _ => continuous_const.mul (s.cobs i)
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn cX.continuousOn
  obtain ⟨Q, hQ⟩ := hK.exists_bound_of_continuousOn s.cP.continuousOn
  have key : ∀ n : ℕ, ∫ φ, s.P φ * ((z * X φ) ^ n / n.factorial) ∂(Measure.pi fun _ => arc)
      = z ^ n / n.factorial * Ecoef s.Mm w n := by
    intro n
    have e : ∀ φ, s.P φ * ((z * X φ) ^ n / n.factorial)
        = z ^ n / n.factorial * ∑ f : Fin n → α, (∏ i, w (f i)) * (s.P φ * ∏ i, s.obs (f i) φ) := by
      intro φ
      have h1 : X φ ^ n = ∑ f : Fin n → α, ∏ i, (w (f i) * s.obs (f i) φ) := by
        rw [hX]
        exact Fintype.sum_pow _ n
      rw [mul_pow, h1]
      have h2 : ∑ f : Fin n → α, (∏ i, w (f i)) * (s.P φ * ∏ i, s.obs (f i) φ)
          = s.P φ * ∑ f : Fin n → α, ∏ i, (w (f i) * s.obs (f i) φ) := by
        rw [mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [prod_mul_distrib]
        ring
      rw [h2]
      ring
    simp only [e]
    have hi : ∀ f : Fin n → α, Integrable (fun φ => (∏ i, w (f i)) * (s.P φ * ∏ i, s.obs (f i) φ))
        (Measure.pi fun _ => arc) := fun f =>
      integrable_cube (continuous_const.mul
        (s.cP.mul (continuous_finsetProd _ fun i _ => s.cobs (f i))))
    rw [integral_const_mul, integral_finsetSum _ fun f _ => hi f, Ecoef]
    refine congrArg _ (sum_congr rfl fun f _ => ?_)
    rw [integral_const_mul, s.integral_mono]
  have hsum : HasSum (fun n => ∫ φ, s.P φ * ((z * X φ) ^ n / n.factorial) ∂(Measure.pi fun _ => arc))
      (s.EE w z) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n (_ : Fin N → ℝ) => |Q| * ((‖z‖ * |B|) ^ n / n.factorial)) (fun n => ?_) (fun n => ?_)
      ?_ ?_ ?_
    · exact (s.cP.mul (((continuous_const.mul cX).pow n).div_const _)).aestronglyMeasurable
    · refine ae_cube.mono fun φ hφ => ?_
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_natCast]
      refine mul_le_mul ((hQ φ hφ).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((hB φ hφ).trans (le_abs_self _)) (norm_nonneg _)) _)
        (Nat.cast_nonneg _)
    · exact Filter.Eventually.of_forall fun _ => (Real.summable_pow_div_factorial _).mul_left _
    · exact integrable_const _
    · refine Filter.Eventually.of_forall fun φ => ?_
      have := (NormedSpace.expSeries_div_hasSum_exp (z * X φ))
      rw [← Complex.exp_eq_exp_ℂ] at this
      exact this.mul_left (s.P φ)
  exact hsum.congr_fun fun n => (key n).symm

/-- **The cumulant expansion**, valid as soon as `EE` stays near `1` on the disc of radius `2`. -/
lemma Sys.hasSum_log (w : α → ℂ) (h : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖s.EE w z - 1‖ ≤ 1 / 2) :
    HasSum (fun n => Kcoef s.Mm w n / n.factorial) (log (s.EE w 1))
      ∧ ∀ n, ‖Kcoef s.Mm w n / n.factorial‖ ≤ (2 / 3 : ℝ) ^ n := by
  obtain ⟨hE, hc⟩ := deriv_of_hasSum (s.EE w) _ (s.hasSum_EE w)
  have hdiff : ∀ z : ℂ, DifferentiableAt ℂ (s.EE w) z := by
    intro z
    set c : ℕ → ℂ := Ecoef s.Mm w with hcdef
    have hser : ∀ t : ℂ, HasSum (fun n => (c n / n.factorial) * t ^ n) (s.EE w t) := fun t =>
      (s.hasSum_EE w t).congr_fun fun n => by rw [hcdef]; ring
    set p := FormalMultilinearSeries.ofScalars ℂ fun n => c n / n.factorial with hp
    have hr : p.radius = ⊤ := by
      refine p.radius_eq_top_of_summable_norm fun r => ?_
      have := (hser (r : ℂ)).summable.norm
      refine this.congr fun n => ?_
      rw [hp, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg r.coe_nonneg]
    have hf : HasFPowerSeriesOnBall (s.EE w) p 0 ⊤ := by
      refine ⟨by rw [hr], ENNReal.coe_lt_top, fun {y} _ => ?_⟩
      rw [zero_add]
      refine (hser y).congr_fun fun n => ?_
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact (hf.analyticAt_of_mem (by simp)).differentiableAt
  have hslit : ∀ z : ℂ, ‖z‖ ≤ 2 → s.EE w z ∈ slitPlane := by
    intro z hz
    have := Complex.mem_slitPlane_of_norm_lt_one (z := s.EE w z - 1)
      (lt_of_le_of_lt (h z hz) (by norm_num))
    rwa [add_sub_cancel] at this
  have hlogd : DifferentiableOn ℂ (fun z => log (s.EE w z)) (Metric.ball 0 2) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact ((hdiff z).clog (hslit z hz.le)).differentiableWithinAt
  have hE0 : s.EE w 0 = 1 := by
    have := hc 0
    rw [iteratedDeriv_zero] at this
    rw [this]
    simp [Ecoef, Mf, s.Mm_zero]
  have hcoef : ∀ n, iteratedDeriv n (fun z => log (s.EE w z)) 0 = Kcoef s.Mm w n := by
    intro n
    cases n with
    | zero => simp [iteratedDeriv_zero, hE0, Kcoef, cum_empty]
    | succ n => exact iteratedDeriv_log s.Mm_zero w _ hE hc n
  constructor
  · have := Complex.hasSum_taylorSeries_on_ball hlogd (z := 1) (by simp)
    refine this.congr_fun fun n => ?_
    rw [hcoef, sub_zero, one_pow, one_smul, smul_eq_mul, inv_mul_eq_div]
  · intro n
    have hcl : DiffContOnCl ℂ (fun z => log (s.EE w z)) (Metric.ball 0 (3 / 2)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      exact hlogd.mono (Metric.closedBall_subset_ball (by norm_num))
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hcl (C := 1)
      fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        have h1 := h z (by rw [hz]; norm_num)
        have h2 := Complex.norm_log_one_add_half_le_self h1
        rw [add_sub_cancel] at h2
        linarith
    rw [hcoef, mul_one] at this
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    rw [div_pow, div_pow]
    field_simp

end

end BoundedDegree.Local.Core.Coef
