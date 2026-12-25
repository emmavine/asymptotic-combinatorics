module

public import BoundedDegree.Small.Count
public import OneFactorizations.GaussEstimate.Laplace

@[expose] public section

/-!
# Data of `t` blocks of `k` colours of degree `σ`, and their number as a Gaussian moment

`t = 1` for one block, `t = 2` for two blocks. At each vertex, one permutation of the `kσ` places of each block; the cell
of the half-edge `(v, ι, p)` is `(ι, class of p, class of π_{v,ι} p)`. The number of configurations (perfect matchings in
each cell) factorizes over the blocks, and the factor of one block is a Gaussian moment (Proposition XI.1, second half).
-/

namespace BoundedDegree.Blocks

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

/-! ## Configurations of an arbitrary cell map -/

lemma card_conf_gen {H Γ : Type*} [Fintype H] [DecidableEq H] [Fintype Γ] [DecidableEq Γ] (γ : H → Γ) :
    (Small.conf γ).card = ∏ c : Γ, Small.mcount (Fintype.card {h // γ h = c}) := by
  have e1 : ∀ c, Small.mcount (Fintype.card {h // γ h = c})
      = (univ.filter fun σ : Perm {h // γ h = c} => OneFactorizations.IsMatching σ).card :=
    fun c => (Small.card_matching_type).symm
  simp_rw [e1]
  rw [← Fintype.card_piFinset]
  symm
  set E : (Σ c : Γ, {h // γ h = c}) ≃ H := Equiv.sigmaFiberEquiv γ with hE
  let glue : (∀ c, Perm {h // γ h = c}) → Perm H := fun τ => E.permCongr (Equiv.sigmaCongrRight τ)
  have glue_apply : ∀ τ (c : Γ) (x : {h // γ h = c}), glue τ x.1 = (τ c x).1 := by
    intro τ c x
    have h1 : E.symm x.1 = ⟨c, x⟩ := by rw [Equiv.symm_apply_eq]; rfl
    change E (Equiv.sigmaCongrRight τ (E.symm x.1)) = _
    rw [h1]; rfl
  refine card_bij (fun τ _ => glue τ) (fun τ hτ => ?_) (fun τ _ τ' _ h => ?_) (fun σ hσ => ?_)
  · rw [Fintype.mem_piFinset] at hτ
    have hm : ∀ c, OneFactorizations.IsMatching (τ c) := fun c => (mem_filter.1 (hτ c)).2
    refine Small.mem_conf.2 ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have a := glue_apply τ (γ h) ⟨h, rfl⟩
      rw [show glue τ h = (τ (γ h) ⟨h, rfl⟩).1 from a, glue_apply, (hm _).2]
    · rw [show glue τ h = (τ (γ h) ⟨h, rfl⟩).1 from glue_apply τ (γ h) ⟨h, rfl⟩]
      intro e
      exact (hm _).1 ⟨h, rfl⟩ (Subtype.ext e)
    · rw [show glue τ h = (τ (γ h) ⟨h, rfl⟩).1 from glue_apply τ (γ h) ⟨h, rfl⟩]
      exact (τ (γ h) ⟨h, rfl⟩).2
  · funext c
    refine Equiv.ext fun x => Subtype.ext ?_
    rw [← glue_apply, ← glue_apply, h]
  · obtain ⟨s1, s2, s3⟩ := Small.mem_conf.1 hσ
    have hp : ∀ c (h : H), γ (σ h) = c ↔ γ h = c := fun c h => by rw [s3]
    refine ⟨fun c => σ.subtypePerm (hp c), ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun c => mem_filter.2 ⟨mem_univ _, fun x e => ?_, fun x => ?_⟩
      · exact s2 x.1 (congrArg Subtype.val e)
      · exact Subtype.ext (s1 _)
    · refine Equiv.ext fun h => ?_
      exact glue_apply _ (γ h) ⟨h, rfl⟩

lemma mcount_odd {M : ℕ} (h : ¬ Even M) : Small.mcount M = 0 := by
  unfold Small.mcount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro σ hσ
  have hm : OneFactorizations.IsMatching σ := (mem_filter.1 hσ).2
  have h2 : σ ^ 2 = 1 := by
    refine Equiv.ext fun x => ?_
    rw [pow_two, Perm.mul_apply, hm.2, Perm.one_apply]
  have hs : σ.support = univ := eq_univ_of_forall fun x => Perm.mem_support.2 (hm.1 x)
  have := Perm.two_dvd_card_support h2
  rw [hs, card_univ, Fintype.card_fin] at this
  exact h (even_iff_two_dvd.2 this)

lemma mcount_eq_mom (M : ℕ) : (Small.mcount M : ℝ) = mom M := by
  unfold mom
  split_ifs with h
  swap
  · rw [mcount_odd h, Nat.cast_zero]
  obtain ⟨n, hn⟩ := h
  have e : M = 2 * n := by omega
  subst e
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : Small.mcount 0 = 1 := by
      unfold Small.mcount
      have : OneFactorizations.matchings 0 = univ :=
        eq_univ_of_forall fun σ => mem_filter.2 ⟨mem_univ _, fun v => v.elim0, fun v => v.elim0⟩
      rw [this, card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]
    simp [this]
  have h := OneFactorizations.Entropy.card_matchings_mul h0
  change Small.mcount (2 * n) * (2 ^ n * n.factorial) = (2 * n).factorial at h
  have h2 : (2 * n).factorial = (2 * n)‼ * (2 * n - 1)‼ := by
    obtain ⟨j, hj⟩ : ∃ j, 2 * n = j + 1 := ⟨2 * n - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]
    exact Nat.factorial_eq_mul_doubleFactorial j
  rw [h2, Nat.doubleFactorial_two_mul, mul_comm (2 ^ n * n.factorial)] at h
  have h3 : Small.mcount (2 * n) = (2 * n - 1)‼ := by
    have p : 0 < 2 ^ n * n.factorial := Nat.mul_pos (pow_pos two_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right p h
  exact_mod_cast h3

/-! ## The data -/

variable {N t k σ : ℕ}

/-- A family: at each vertex, one permutation of the places of each block. -/
abbrev Fam (N t k σ : ℕ) := Fin N → Fin t → Perm (Fin k × Fin σ)

/-- The half-edges `(v, ι, p)`. -/
abbrev Half (N t k σ : ℕ) := Fin N × (Fin t × (Fin k × Fin σ))

/-- The cell map. -/
def cm (π : Fam N t k σ) (h : Half N t k σ) : Fin t × (Fin k × Fin k) :=
  (h.2.1, (h.2.2.1, (π h.1 h.2.1 h.2.2).1))

/-- The half-edges of one block. -/
abbrev Half1 (N k σ : ℕ) := Fin N × (Fin k × Fin σ)

/-- The cell map of one block. -/
def cm1 (ρ : Fin N → Perm (Fin k × Fin σ)) (h : Half1 N k σ) : Fin k × Fin k := (h.2.1, (ρ h.1 h.2).1)

/-- The size of a cell of one block. -/
def M1 (ρ : Fin N → Perm (Fin k × Fin σ)) (c : Fin k × Fin k) : ℕ := Fintype.card {h // cm1 ρ h = c}

/-- The block `ι` of a family. -/
abbrev blk (π : Fam N t k σ) (ι : Fin t) : Fin N → Perm (Fin k × Fin σ) := fun v => π v ι

lemma card_cell (π : Fam N t k σ) (ι : Fin t) (c : Fin k × Fin k) :
    Fintype.card {h // cm π h = (ι, c)} = M1 (blk π ι) c := by
  refine Fintype.card_congr
    { toFun := fun h => ⟨(h.1.1, h.1.2.2), ?_⟩
      invFun := fun h => ⟨(h.1.1, (ι, h.1.2)), ?_⟩
      left_inv := fun h => ?_
      right_inv := fun h => ?_ }
  · obtain ⟨⟨v, i, p⟩, hp⟩ := h
    simp only [cm, Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have := congrArg Prod.snd hp
    exact this
  · have := h.2
    exact Prod.ext rfl this
  · obtain ⟨⟨v, i, p⟩, hp⟩ := h
    have : i = ι := congrArg Prod.fst hp
    subst this
    rfl
  · rfl

/-- The configurations of a family. -/
abbrev confF (π : Fam N t k σ) := Small.conf (cm π)

/-- The number of matchings of the cells of one block. -/
def w1 (ρ : Fin N → Perm (Fin k × Fin σ)) : ℝ := ∏ c : Fin k × Fin k, (Small.mcount (M1 ρ c) : ℝ)

lemma card_confF (π : Fam N t k σ) : ((confF π).card : ℝ) = ∏ ι : Fin t, w1 (blk π ι) := by
  unfold w1
  rw [card_conf_gen, Fintype.prod_prod_type, Nat.cast_prod]
  refine prod_congr rfl fun ι _ => ?_
  rw [Nat.cast_prod]
  exact prod_congr rfl fun c _ => by rw [card_cell]

lemma w1_nonneg (ρ : Fin N → Perm (Fin k × Fin σ)) : 0 ≤ w1 ρ := prod_nonneg fun _ _ => Nat.cast_nonneg _

/-! ## The Gaussian representation -/

/-- `per Y(x)`, the classes being repeated `σ` times. -/
def pY (σ : ℕ) (x : Mat k) : ℝ := ∑ π : Perm (Fin k × Fin σ), ∏ p, x (p.1, (π p).1)

/-- The monomial of a family of one block. -/
def mono (x : Mat k) (ρ : Fin N → Perm (Fin k × Fin σ)) : ℝ := ∏ v, ∏ p, x (p.1, (ρ v p).1)

lemma pY_pow (x : Mat k) : pY σ x ^ N = ∑ ρ : Fin N → Perm (Fin k × Fin σ), mono x ρ := by
  unfold pY mono
  rw [← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]

lemma mono_eq (x : Mat k) (ρ : Fin N → Perm (Fin k × Fin σ)) : mono x ρ = ∏ c, x c ^ M1 ρ c := by
  have h : mono x ρ = ∏ h : Half1 N k σ, x (cm1 ρ h) := by
    unfold mono
    rw [Fintype.prod_prod_type]
    rfl
  rw [h, ← prod_fiberwise' univ (cm1 ρ) x]
  refine prod_congr rfl fun c _ => ?_
  rw [prod_const]
  congr 1
  unfold M1
  rw [Fintype.card_subtype]

lemma gw_eq_prod (x : Mat k) : gw x = ∏ c, Real.exp (-(1 / 2) * x c ^ 2) := by
  unfold gw OneFactorizations.GaussEstimate.sq
  rw [mul_sum, Real.exp_sum]

lemma integrable_mono1 (M : Fin k × Fin k → ℕ) :
    Integrable fun x : Mat k => (∏ c, x c ^ M c) * gw x := by
  have h := Integrable.fintype_prod (ι := Fin k × Fin k)
    (f := fun c (y : ℝ) => y ^ M c * Real.exp (-(1 / 2) * y ^ 2)) (μ := fun _ => (volume : Measure ℝ))
    (fun c => by
      have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (M c : ℝ))
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
      simpa only [Real.rpow_natCast, neg_div] using this)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gw_eq_prod, prod_mul_distrib]

lemma integral_mono1 (M : Fin k × Fin k → ℕ) :
    ∫ x : Mat k, (∏ c, x c ^ M c) * gw x
      = Real.sqrt (2 * Real.pi) ^ (k * k) * ∏ c, mom (M c) := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin k × Fin k)
    (fun c (y : ℝ) => y ^ M c * Real.exp (-(1 / 2) * y ^ 2))
  simp only [integral_moment, prod_mul_distrib, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin] at h
  rw [← h]
  congr 1
  funext x
  simp only [gw_eq_prod]

/-- **Proposition XI.1, second half**: the number of configurations of one block is a Gaussian moment. -/
theorem sum_w1 (N k σ : ℕ) :
    ∫ x : Mat k, pY σ x ^ N * gw x
      = Real.sqrt (2 * Real.pi) ^ (k * k) * ∑ ρ : Fin N → Perm (Fin k × Fin σ), w1 ρ := by
  simp only [pY_pow, mono_eq, sum_mul]
  rw [integral_finsetSum _ fun ρ _ => integrable_mono1 _, mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [integral_mono1]
  unfold w1
  simp_rw [mcount_eq_mom]

/-- The number of configurations factorizes over the blocks. -/
lemma sum_confF (N t k σ : ℕ) :
    ∑ π : Fam N t k σ, ((confF π).card : ℝ)
      = (∑ ρ : Fin N → Perm (Fin k × Fin σ), w1 ρ) ^ t := by
  simp_rw [card_confF]
  rw [← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin N) (_ : Fin t) => Perm (Fin k × Fin σ)) _ _
    fun π => rfl

/-! ## `per Y(x)` as a permanent of size `kσ` -/

/-- The places numbered from `0` to `kσ - 1`. -/
def pe (k σ : ℕ) : Fin k × Fin σ ≃ Fin (k * σ) := finProdFinEquiv

/-- `Y(x)`, as a square matrix of size `kσ`. -/
def Yx (σ : ℕ) (x : Mat k) : Mat (k * σ) := fun q => x (((pe k σ).symm q.1).1, ((pe k σ).symm q.2).1)

lemma per_Yx (x : Mat k) : per (Yx σ x) = pY σ x := by
  unfold per pY tp Yx
  symm
  refine Fintype.sum_equiv (pe k σ).permCongr _ _ fun π => ?_
  refine Fintype.prod_equiv (pe k σ) _ _ fun p => ?_
  simp [Equiv.permCongr_apply]

lemma sq_Yx (x : Mat k) :
    OneFactorizations.GaussEstimate.sq (Yx σ x) = (σ : ℝ) ^ 2 * OneFactorizations.GaussEstimate.sq x := by
  unfold OneFactorizations.GaussEstimate.sq Yx
  have h : ∀ f : Fin k → ℝ, ∑ a : Fin (k * σ), f ((pe k σ).symm a).1 = σ * ∑ i, f i := by
    intro f
    rw [Equiv.sum_comp (pe k σ).symm (fun p => f p.1), Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun i _ => by simp
  rw [Fintype.sum_prod_type]
  have e : ∀ a : Fin (k * σ), ∑ b : Fin (k * σ), x (((pe k σ).symm a).1, ((pe k σ).symm b).1) ^ 2
      = σ * ∑ j, x (((pe k σ).symm a).1, j) ^ 2 := fun a => h fun j => x (((pe k σ).symm a).1, j) ^ 2
  rw [sum_congr rfl fun a _ => e a, h fun i => σ * ∑ j, x (i, j) ^ 2, Fintype.sum_prod_type, ← mul_sum]
  ring

lemma pY_smul (c : ℝ) (x : Mat k) : pY σ (c • x) = c ^ (k * σ) * pY σ x := by
  unfold pY
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin]

lemma continuous_Yx : Continuous (Yx (k := k) σ) :=
  continuous_pi fun _ => continuous_apply _

lemma abs_pY_le (x : Mat k) : |pY σ x| ≤ pY σ (fun c => |x c|) := by
  unfold pY
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [abs_prod]

end

end BoundedDegree.Blocks
