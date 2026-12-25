module

public import BoundedDegree.Blocks.Laplace

@[expose] public section

/-!
# One block with mixed degrees: Gaussian representation and Laplace's method (XI.1, XI.3(b), XI.4)

The `s = ∑ a i` places are split into classes of sizes `a i`, and `Y x (p, q) = x (i, l) / √(a i a l)`.
`x ↦ Y x` is an isometry, so the estimates of degree one for permanents of size `s` apply unchanged.
-/

namespace MixedDegree.Blocks

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

local notation "sqF" => OneFactorizations.GaussEstimate.sq

variable {N k : ℕ} {a : Fin k → ℕ}

/-! ## Places -/

/-- The places: `a i` places of class `i`. -/
abbrev Pl (a : Fin k → ℕ) := Σ i : Fin k, Fin (a i)

/-- The places numbered from `0` to `s - 1`. -/
def pe (a : Fin k → ℕ) : Pl a ≃ Fin (∑ i, a i) := finSigmaFinEquiv

/-- The class of a numbered place. -/
def cl (a : Fin k → ℕ) (q : Fin (∑ i, a i)) : Fin k := ((pe a).symm q).1

def wa (a : Fin k → ℕ) (i : Fin k) : ℝ := Real.sqrt (a i)

/-- `∏ a i ^ a i`. -/
def Aa (a : Fin k → ℕ) : ℝ := ∏ i, (a i : ℝ) ^ a i

lemma cl_pe (p : Pl a) : cl a (pe a p) = p.1 := by unfold cl; rw [Equiv.symm_apply_apply]

lemma wa_pos (ha : ∀ i, 0 < a i) (i : Fin k) : 0 < wa a i :=
  Real.sqrt_pos.2 (by exact_mod_cast ha i)

lemma one_le_wa (ha : ∀ i, 0 < a i) (i : Fin k) : 1 ≤ wa a i :=
  Real.one_le_sqrt.2 (by exact_mod_cast ha i)

lemma wa_sq (i : Fin k) : wa a i ^ 2 = a i := Real.sq_sqrt (Nat.cast_nonneg _)

lemma wa_mul (i : Fin k) : wa a i * wa a i = a i := Real.mul_self_sqrt (Nat.cast_nonneg _)

lemma Aa_pos (ha : ∀ i, 0 < a i) : 0 < Aa a :=
  prod_pos fun i _ => pow_pos (by exact_mod_cast ha i) _

lemma card_Pl : Fintype.card (Pl a) = ∑ i, a i := by
  rw [Fintype.card_sigma]; simp

lemma prod_Pl (f : Fin k → ℝ) : ∏ p : Pl a, f p.1 = ∏ i, f i ^ a i := by
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun i _ => by simp

lemma sum_cl (f : Fin k → ℝ) : ∑ q : Fin (∑ i, a i), f (cl a q) = ∑ i, (a i : ℝ) * f i := by
  unfold cl
  rw [Equiv.sum_comp (pe a).symm (fun p => f p.1), Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => by simp

/-! ## The block-constant matrix -/

/-- `Y x`, as a square matrix of size `s`. -/
def Yx (a : Fin k → ℕ) : Mat k →ₗ[ℝ] Mat (∑ i, a i) where
  toFun x q := x (cl a q.1, cl a q.2) / (wa a (cl a q.1) * wa a (cl a q.2))
  map_add' x y := by funext q; simp [add_div]
  map_smul' c x := by funext q; simp [mul_div_assoc]

lemma Yx_apply (x : Mat k) (p q : Fin (∑ i, a i)) :
    Yx a x (p, q) = x (cl a p, cl a q) / (wa a (cl a p) * wa a (cl a q)) := rfl

lemma sq_Yx (ha : ∀ i, 0 < a i) (x : Mat k) : sqF (Yx a x) = sqF x := by
  unfold OneFactorizations.GaussEstimate.sq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e : ∀ p : Fin (∑ i, a i), ∑ q, Yx a x (p, q) ^ 2
      = ∑ j, (a j : ℝ) * (x (cl a p, j) / (wa a (cl a p) * wa a j)) ^ 2 := fun p =>
    sum_cl fun j => (x (cl a p, j) / (wa a (cl a p) * wa a j)) ^ 2
  rw [sum_congr rfl fun p _ => e p,
    sum_cl fun i => ∑ j, (a j : ℝ) * (x (i, j) / (wa a i * wa a j)) ^ 2]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have ai : (a i : ℝ) ≠ 0 := by exact_mod_cast (ha i).ne'
  have aj : (a j : ℝ) ≠ 0 := by exact_mod_cast (ha j).ne'
  rw [div_pow, mul_pow, wa_sq, wa_sq]
  field_simp

lemma continuous_Yx : Continuous (Yx a) := LinearMap.continuous_of_finiteDimensional _

/-! ## The sum over the permutations of the places -/

def pY (a : Fin k → ℕ) (x : Mat k) : ℝ := ∑ π : Perm (Pl a), ∏ p, x (p.1, (π p).1)

lemma per_Yx (ha : ∀ i, 0 < a i) (x : Mat k) : per (Yx a x) = pY a x / Aa a := by
  unfold per pY tp
  rw [sum_div]
  symm
  refine Fintype.sum_equiv (pe a).permCongr _ _ fun π => ?_
  have h : ∏ q, Yx a x (q, (pe a).permCongr π q)
      = ∏ p : Pl a, x (p.1, (π p).1) / (wa a p.1 * wa a (π p).1) := by
    refine (Fintype.prod_equiv (pe a) _ _ fun p => ?_).symm
    rw [Yx_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, cl_pe, cl_pe]
  rw [h, prod_div_distrib]
  congr 1
  rw [prod_mul_distrib, Equiv.prod_comp π (fun p => wa a p.1), ← prod_mul_distrib]
  unfold Aa
  rw [← prod_Pl fun i => (a i : ℝ)]
  exact prod_congr rfl fun p _ => (wa_mul _).symm

lemma pY_smul (c : ℝ) (x : Mat k) : pY a (c • x) = c ^ (∑ i, a i) * pY a x := by
  unfold pY
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ, card_Pl]

/-! ## The configurations of one block -/

/-- The half-edges of one block. -/
abbrev Half1 (N : ℕ) (a : Fin k → ℕ) := Fin N × Pl a

/-- The cell map of one block. -/
def cm1 (ρ : Fin N → Perm (Pl a)) (h : Half1 N a) : Fin k × Fin k := (h.2.1, (ρ h.1 h.2).1)

/-- The size of a cell. -/
def M1 (ρ : Fin N → Perm (Pl a)) (c : Fin k × Fin k) : ℕ := Fintype.card {h // cm1 ρ h = c}

/-- The number of matchings of the cells. -/
def w1 (ρ : Fin N → Perm (Pl a)) : ℝ := ∏ c : Fin k × Fin k, (BoundedDegree.Small.mcount (M1 ρ c) : ℝ)

lemma w1_nonneg (ρ : Fin N → Perm (Pl a)) : 0 ≤ w1 ρ := prod_nonneg fun _ _ => Nat.cast_nonneg _

def mono (x : Mat k) (ρ : Fin N → Perm (Pl a)) : ℝ := ∏ v, ∏ p, x (p.1, (ρ v p).1)

lemma pY_pow (x : Mat k) : pY a x ^ N = ∑ ρ : Fin N → Perm (Pl a), mono x ρ := by
  unfold pY mono
  rw [← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]

lemma mono_eq (x : Mat k) (ρ : Fin N → Perm (Pl a)) : mono x ρ = ∏ c, x c ^ M1 ρ c := by
  have h : mono x ρ = ∏ h : Half1 N a, x (cm1 ρ h) := by
    unfold mono
    rw [Fintype.prod_prod_type]
    rfl
  rw [h, ← prod_fiberwise' univ (cm1 ρ) x]
  refine prod_congr rfl fun c _ => ?_
  rw [prod_const]
  congr 1
  unfold M1
  rw [Fintype.card_subtype]

/-- **XI.1**: the number of configurations of one block is a Gaussian moment. -/
theorem sum_w1 (N : ℕ) (a : Fin k → ℕ) :
    ∫ x : Mat k, pY a x ^ N * gw x
      = Real.sqrt (2 * Real.pi) ^ (k * k) * ∑ ρ : Fin N → Perm (Pl a), w1 ρ := by
  simp only [pY_pow, mono_eq, sum_mul]
  rw [integral_finsetSum _ fun ρ _ => BoundedDegree.Blocks.integrable_mono1 _, mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [BoundedDegree.Blocks.integral_mono1]
  unfold w1
  simp_rw [BoundedDegree.Blocks.mcount_eq_mom]

/-! ## The quadratic form -/

/-- The projection of `Mat s` to the sums of a row and a column function, read on `k × k` matrices. -/
def Pa (a : Fin k → ℕ) : Mat k →ₗ[ℝ] Mat k where
  toFun z p := wa a p.2 * (∑ j, wa a j * z (p.1, j)) / (∑ i, a i : ℕ)
    + wa a p.1 * (∑ i, wa a i * z (i, p.2)) / (∑ i, a i : ℕ)
    - wa a p.1 * wa a p.2 * (∑ i, ∑ j, wa a i * wa a j * z (i, j)) / ((∑ i, a i : ℕ) : ℝ) ^ 2
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    funext p
    have e : ∀ (f g : Fin k → ℝ), ∑ i, f i * (c * g i) = c * ∑ i, f i * g i := fun f g => by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, e, ← mul_sum, RingHom.id_apply]
    ring

lemma Yx_rsum (ha : ∀ i, 0 < a i) (z : Mat k) (p : Fin (∑ i, a i)) :
    rsum (Yx a z) p = (∑ j, wa a j * z (cl a p, j)) / wa a (cl a p) := by
  unfold rsum
  refine (sum_cl fun j => z (cl a p, j) / (wa a (cl a p) * wa a j)).trans ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  have h1 := (wa_pos ha j).ne'
  have h2 := (wa_pos ha (cl a p)).ne'
  rw [← wa_mul j]
  field_simp

lemma Yx_csum (ha : ∀ i, 0 < a i) (z : Mat k) (q : Fin (∑ i, a i)) :
    csum (Yx a z) q = (∑ i, wa a i * z (i, cl a q)) / wa a (cl a q) := by
  unfold csum
  refine (sum_cl fun i => z (i, cl a q) / (wa a i * wa a (cl a q))).trans ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h1 := (wa_pos ha i).ne'
  have h2 := (wa_pos ha (cl a q)).ne'
  rw [← wa_mul i]
  field_simp

lemma Yx_tot (ha : ∀ i, 0 < a i) (z : Mat k) :
    tot (Yx a z) = ∑ i, ∑ j, wa a i * wa a j * z (i, j) := by
  rw [tot_eq_rsum, sum_congr rfl fun p _ => Yx_rsum ha z p,
    sum_cl fun i => (∑ j, wa a j * z (i, j)) / wa a i]
  refine sum_congr rfl fun i _ => ?_
  have h1 := (wa_pos ha i).ne'
  rw [← wa_mul i]
  field_simp
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma Yx_Pa (ha : ∀ i, 0 < a i) (z : Mat k) : Yx a (Pa a z) = proj (∑ i, a i) (Yx a z) := by
  funext ⟨p, q⟩
  rw [Yx_apply, proj_apply, Yx_rsum ha, Yx_csum ha, Yx_tot ha]
  have h1 := (wa_pos ha (cl a p)).ne'
  have h2 := (wa_pos ha (cl a q)).ne'
  simp only [Pa, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp

lemma Yx_injective (ha : ∀ i, 0 < a i) : Function.Injective (Yx a) := by
  intro x y h
  funext ⟨i, j⟩
  have e := congrFun h (pe a ⟨i, ⟨0, ha i⟩⟩, pe a ⟨j, ⟨0, ha j⟩⟩)
  rw [Yx_apply, Yx_apply, cl_pe, cl_pe] at e
  exact (div_left_inj' (mul_pos (wa_pos ha i) (wa_pos ha j)).ne').1 e

lemma Pa_idem (ha : ∀ i, 0 < a i) (hs : 0 < ∑ i, a i) (z : Mat k) : Pa a (Pa a z) = Pa a z := by
  refine Yx_injective ha ?_
  rw [Yx_Pa ha, Yx_Pa ha, proj_idem hs]

lemma trace_Pa (ha : ∀ i, 0 < a i) (hs : 0 < ∑ i, a i) :
    LinearMap.trace ℝ (Mat k) (Pa a) = 2 * (k : ℝ) - 1 := by
  set S : ℝ := ((∑ i, a i : ℕ) : ℝ) with hS
  have S0 : S ≠ 0 := by rw [hS]; exact_mod_cast hs.ne'
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin k × Fin k))]
  have diag : ∀ p : Fin k × Fin k,
      (LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (Pa a)) p p
        = (a p.2 : ℝ) / S + (a p.1 : ℝ) / S - (a p.1 : ℝ) * (a p.2) / S ^ 2 := by
    rintro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    have r : ∑ l, wa a l * (Pi.single (i, j) (1 : ℝ) : Mat k) (i, l) = wa a j := by
      rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp
    have c : ∑ l, wa a l * (Pi.single (i, j) (1 : ℝ) : Mat k) (l, j) = wa a i := by
      rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
    have t : ∑ l, ∑ l', wa a l * wa a l' * (Pi.single (i, j) (1 : ℝ) : Mat k) (l, l') = wa a i * wa a j := by
      rw [sum_eq_single i (fun b _ hb => sum_eq_zero fun l' _ => by simp [hb]) (by simp),
        sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp
    simp only [Pa, LinearMap.coe_mk, AddHom.coe_mk]
    rw [r, c, t, ← wa_mul i, ← wa_mul j, ← hS]
    ring
  unfold Matrix.trace Matrix.diag
  rw [sum_congr rfl fun p _ => diag p, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have A : ∑ i, (a i : ℝ) = S := by rw [hS, Nat.cast_sum]
  have h1 : ∑ _i : Fin k, ∑ j, (a j : ℝ) = k * S := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, A]
  have h2 : ∑ i : Fin k, ∑ _j : Fin k, (a i : ℝ) = k * S := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, A]
  have h3 : ∑ i, ∑ j, (a i : ℝ) * (a j) = S * S := by
    rw [← sum_mul_sum, A]
  rw [h1, h2, h3]
  field_simp
  ring

/-- A square root of `z ↦ Qf (Y z)`. -/
def Tb (a : Fin k → ℕ) : Mat k →ₗ[ℝ] Mat k :=
  Real.sqrt (hh (∑ i, a i)) • LinearMap.id
    + (Real.sqrt (2 / (∑ i, a i : ℕ)) - Real.sqrt (hh (∑ i, a i))) • Pa a

lemma Yx_Tb (ha : ∀ i, 0 < a i) (z : Mat k) : Yx a (Tb a z) = Tm (∑ i, a i) (Yx a z) := by
  unfold Tb Tm
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, Yx_Pa ha]

lemma sq_Tb (ha : ∀ i, 0 < a i) (hs : 3 ≤ ∑ i, a i) (z : Mat k) : sqF (Tb a z) = Qf (Yx a z) := by
  rw [← sq_Yx ha, Yx_Tb ha, sq_Tm hs]

/-- The determinant of `α id + β P` for an idempotent `P`. -/
lemma det_id_idem {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (P : E →ₗ[ℝ] E)
    (hP : ∀ x, P (P x) = P x) (r : ℕ) (hr : LinearMap.trace ℝ E P = r) (α β : ℝ) :
    LinearMap.det (α • LinearMap.id + β • P : E →ₗ[ℝ] E) = (α + β) ^ r * α ^ (Module.finrank ℝ E - r) := by
  have hp : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by rw [← hy, hP]⟩
  have r1 : Module.finrank ℝ (LinearMap.range P) = r := by
    have h := hp.trace
    rw [hr] at h
    exact_mod_cast h.symm
  have z : Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ E - r := by
    have h := LinearMap.finrank_range_add_finrank_ker P
    rw [r1] at h
    omega
  set e := (LinearMap.range P).prodEquivOfIsCompl (LinearMap.ker P) hp.isCompl with he
  have T : (α • LinearMap.id + β • P : E →ₗ[ℝ] E)
      = e.conj (LinearMap.prodMap ((α + β) • LinearMap.id) (α • LinearMap.id)) := by
    have Q := hp.eq_conj_prodMap
    rw [← he] at Q
    have : LinearMap.prodMap ((α + β) • (LinearMap.id : LinearMap.range P →ₗ[ℝ] _))
          (α • (LinearMap.id : LinearMap.ker P →ₗ[ℝ] _))
        = α • LinearMap.id + β • LinearMap.prodMap LinearMap.id 0 := by
      refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · simp [add_smul]
      · simp
    rw [this, map_add, map_smul, map_smul, ← Q, LinearEquiv.conj_id]
  rw [T, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, r1, z, mul_one, mul_one]

lemma det_Tb (ha : ∀ i, 0 < a i) (hk : 0 < k) (hs : 0 < ∑ i, a i) : LinearMap.det (Tb a)
    = Real.sqrt (2 / (∑ i, a i : ℕ)) ^ (2 * k - 1) * Real.sqrt (hh (∑ i, a i)) ^ ((k - 1) * (k - 1)) := by
  have tr : LinearMap.trace ℝ (Mat k) (Pa a) = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [trace_Pa ha hs, Nat.cast_sub (by omega)]
    push_cast; ring
  unfold Tb
  rw [det_id_idem (Pa a) (Pa_idem ha hs) _ tr]
  have d : Module.finrank ℝ (Mat k) - (2 * k - 1) = (k - 1) * (k - 1) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    simp only [Nat.add_sub_cancel]
    omega
  rw [d]
  congr 2
  ring

lemma det_Tb_pos (ha : ∀ i, 0 < a i) (hk : 0 < k) (hs : 3 ≤ ∑ i, a i) : 0 < LinearMap.det (Tb a) := by
  have sR : (0 : ℝ) < ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast (show 0 < ∑ i, a i by omega)
  rw [det_Tb ha hk (by omega)]
  have h1 : 0 < Real.sqrt (2 / (∑ i, a i : ℕ)) := Real.sqrt_pos.2 (div_pos two_pos sR)
  have h2 : 0 < Real.sqrt (hh (∑ i, a i)) := Real.sqrt_pos.2 (hh_pos hs)
  positivity

lemma det_Tb_le (ha : ∀ i, 0 < a i) (hk : 0 < k) (hs : 3 ≤ ∑ i, a i) : LinearMap.det (Tb a) ≤ 1 := by
  have sR : (3 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hs
  have h1 : Real.sqrt (2 / (∑ i, a i : ℕ)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  have h2 : Real.sqrt (hh (∑ i, a i)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hh_le_one hs
  rw [det_Tb ha hk (by omega)]
  exact mul_le_one₀ (pow_le_one₀ (Real.sqrt_nonneg _) h1) (pow_nonneg (Real.sqrt_nonneg _) _)
    (pow_le_one₀ (Real.sqrt_nonneg _) h2)

/-- The main term of `∫ exp (N F)` for one sign pattern. -/
def Gb (N : ℕ) (a : Fin k → ℕ) : ℝ := (LinearMap.det (Tb a))⁻¹ * Real.sqrt (2 * Real.pi / N) ^ (k * k)

lemma integral_Tb (ha : ∀ i, 0 < a i) (hk : 0 < k) (hs : 3 ≤ ∑ i, a i) (hN : 0 < N) :
    Integrable (fun z : Mat k => Real.exp (-(N / 2 : ℝ) * sqF (Tb a z))) ∧
      ∫ z : Mat k, Real.exp (-(N / 2 : ℝ) * sqF (Tb a z)) = Gb N a := by
  have d0 := det_Tb_pos ha hk hs
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi d0.ne'
  have m : Measurable (Tb a) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have c2 : Continuous fun x : Mat k => Real.exp (-(N / 2 : ℝ) * sqF x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_sq)
  have e := integral_map (μ := volume) m.aemeasurable
    (f := fun x : Mat k => Real.exp (-(N / 2 : ℝ) * sqF x)) c2.aestronglyMeasurable
  rw [h, integral_smul_measure, integral_exp_sq,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 d0), smul_eq_mul] at e
  have e2 : Real.pi / (N / 2) = 2 * Real.pi / N := by ring
  rw [e2] at e
  refine ⟨?_, e.symm⟩
  by_contra hni
  have : ∫ z : Mat k, Real.exp (-(N / 2 : ℝ) * sqF (Tb a z)) = 0 := integral_undef hni
  rw [this] at e
  have p : 0 < (LinearMap.det (Tb a))⁻¹ * Real.sqrt (2 * Real.pi / N) ^ (k * k) :=
    mul_pos (inv_pos.2 d0) (pow_pos (Real.sqrt_pos.2 (div_pos (by positivity) NR)) _)
  exact p.ne' e

/-! ## The function to integrate -/

/-- `exp (N F)` of the block. -/
def Ws (N : ℕ) (a : Fin k → ℕ) (x : Mat k) : ℝ := wt N (Yx a x)

lemma continuous_Ws : Continuous (Ws N a) := continuous_wt.comp continuous_Yx

/-- The dominating function far from the sign patterns. -/
def Dom (N : ℕ) (a : Fin k → ℕ) (ρ : ℝ) (x : Mat k) : ℝ := restDom N (∑ i, a i) ρ (Yx a x)

lemma Dom_eq (ha : ∀ i, 0 < a i) (ρ : ℝ) (x : Mat k) : Dom N a ρ x
    = Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * (∑ i, a i : ℕ))) + (∑ i, a i : ℕ) / 2)
      * Real.exp (-(1 / (4 * (∑ i, a i : ℕ))) * sqF x) := by
  unfold Dom restDom
  rw [sq_Yx ha]

lemma integrable_Dom (ha : ∀ i, 0 < a i) (hs : 0 < ∑ i, a i) (ρ : ℝ) : Integrable (Dom N a ρ) := by
  have sR : (0 : ℝ) < ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hs
  have e : Dom N a ρ = _ := funext fun x => Dom_eq ha ρ x
  rw [e]
  exact (integrable_exp_sq (k := k) (b := 1 / (4 * (∑ i, a i : ℕ))) (by positivity)).const_mul _

lemma integral_Dom (ha : ∀ i, 0 < a i) (ρ : ℝ) : ∫ x : Mat k, Dom N a ρ x
    = Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * (∑ i, a i : ℕ))) + (∑ i, a i : ℕ) / 2)
      * Real.sqrt (Real.pi / (1 / (4 * (∑ i, a i : ℕ)))) ^ (k * k) := by
  have e : Dom N a ρ = _ := funext fun x => Dom_eq ha ρ x
  rw [e, integral_const_mul, integral_exp_sq]

lemma Dom_nonneg (ρ : ℝ) (x : Mat k) : 0 ≤ Dom N a ρ x := by
  unfold Dom restDom; positivity

/-- Far from all sign patterns for `Y x`, `exp (N F)` is dominated. -/
lemma abs_Ws_le (hs : 3 ≤ ∑ i, a i) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * ((∑ i, a i : ℕ) : ℝ) ^ 3 * ρ ≤ 1) {x : Mat k}
    (hx : ∀ e d : Fin (∑ i, a i) → Bool, Yx a x ∉ box ρ (pat e d)) : |Ws N a x| ≤ Dom N a ρ x := by
  refine BoundedDegree.Blocks.abs_wt_le_restDom hs hN0 (rest_per hs hρ h hx) ?_
  have q := per_le_quarter (k := ∑ i, a i) hs (x := fun p => |Yx a x p|) (fun p => abs_nonneg _)
  rw [sq_abs'] at q
  exact (abs_per_le _).trans q

/-! ## The sign patterns -/

/-- The matrix `√(a i a l)`, with `Y W = J`. -/
def Wm (a : Fin k → ℕ) : Mat k := fun p => wa a p.1 * wa a p.2

lemma Yx_Wm (ha : ∀ i, 0 < a i) : Yx a (Wm a) = 1 := by
  funext ⟨p, q⟩
  rw [Yx_apply, Pi.one_apply]
  exact div_self (mul_pos (wa_pos ha _) (wa_pos ha _)).ne'

/-- The ball around the signed centre. -/
def cbox (a : Fin k → ℕ) (ρ : ℝ) (τ : Fin k × Fin k → Bool) : Set (Mat k) :=
  {x | sqF (x - sg τ * Wm a) < ρ ^ 2}

/-- The ball around the positive centre. -/
def cbox1 (a : Fin k → ℕ) (ρ : ℝ) : Set (Mat k) := {x | sqF (x - Wm a) < ρ ^ 2}

lemma sq_flip2 (τ : Fin k × Fin k → Bool) (x y : Mat k) : sqF (sg τ * x - sg τ * y) = sqF (x - y) := by
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  have := sg_sq τ p
  linear_combination (x p - y p) ^ 2 * this

lemma sg_mul_sg (τ : Fin k × Fin k → Bool) (x : Mat k) : sg τ * (sg τ * x) = x := (flipE τ).left_inv x

lemma preimage_cbox1 (ρ : ℝ) (τ : Fin k × Fin k → Bool) :
    (fun x : Mat k => sg τ * x) ⁻¹' cbox1 a ρ = cbox a ρ τ := by
  ext x
  change sqF (sg τ * x - Wm a) < ρ ^ 2 ↔ sqF (x - sg τ * Wm a) < ρ ^ 2
  have := sq_flip2 τ x (sg τ * Wm a)
  rw [sg_mul_sg] at this
  rw [this]

lemma measurableSet_cbox (ρ : ℝ) (τ : Fin k × Fin k → Bool) : MeasurableSet (cbox a ρ τ) :=
  (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

lemma measurableSet_cbox1 (ρ : ℝ) : MeasurableSet (cbox1 a ρ) :=
  (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

lemma coord_lt {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : Mat k} (h : sqF (x - y) < ρ ^ 2) (p) : |x p - y p| < ρ := by
  have h1 : (x p - y p) ^ 2 < ρ ^ 2 :=
    lt_of_le_of_lt (single_le_sum (f := fun p => (x - y) p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)) h
  exact abs_lt_of_sq_lt_sq h1 hρ

lemma one_le_Wm (ha : ∀ i, 0 < a i) (p) : 1 ≤ Wm a p :=
  one_le_mul_of_one_le_of_one_le (one_le_wa ha _) (one_le_wa ha _)

lemma pos_of_cbox1 (ha : ∀ i, 0 < a i) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) {x : Mat k} (hx : x ∈ cbox1 a ρ)
    (p) : 0 < x p := by
  have := (abs_lt.1 (coord_lt hρ hx p)).1
  have := one_le_Wm ha p
  linarith

lemma cbox_disjoint (ha : ∀ i, 0 < a i) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) {σ τ : Fin k × Fin k → Bool}
    (h : σ ≠ τ) : Disjoint (cbox a ρ σ) (cbox a ρ τ) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  have c1 := abs_lt.1 (coord_lt hρ hx p)
  have c2 := abs_lt.1 (coord_lt hρ hy p)
  have w := one_le_Wm ha p
  simp only [Pi.mul_apply] at c1 c2
  unfold sg at c1 c2
  cases hs : σ p <;> cases ht : τ p <;> simp [hs, ht] at c1 c2 hp <;> linarith [c1.1, c1.2, c2.1, c2.2]

def Good (a : Fin k → ℕ) (ρ : ℝ) (m : ℕ) (hm : k = m + 1) : Set (Mat k) :=
  ⋃ τ ∈ (hm ▸ good m : Finset (Fin k × Fin k → Bool)), cbox a ρ τ

lemma sg_pat_cl (ha : ∀ i, 0 < a i) (e d : Fin k → Bool) :
    sg (pat (fun q => e (cl a q)) (fun q => d (cl a q))) = Yx a (sg (pat e d) * Wm a) := by
  funext ⟨p, q⟩
  rw [Yx_apply, Pi.mul_apply]
  unfold Wm
  rw [mul_div_cancel_right₀ _ (mul_pos (wa_pos ha _) (wa_pos ha _)).ne']
  rfl

/-- If `Y x` is near an arbitrary rank one pattern, then `x` is near a pattern of the classes. -/
lemma not_box_Yx (ha : ∀ i, 0 < a i) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {x : Mat k}
    (hx : ∀ e d : Fin k → Bool, x ∉ cbox a ρ (pat e d)) (e d : Fin (∑ i, a i) → Bool) :
    Yx a x ∉ box ρ (pat e d) := by
  intro hc
  set rep : Fin k → Fin (∑ i, a i) := fun i => pe a ⟨i, ⟨0, ha i⟩⟩ with hrep
  set e' : Fin k → Bool := fun i => e (rep i) with he'
  set d' : Fin k → Bool := fun i => d (rep i) with hd'
  apply hx e' d'
  have cl_rep : ∀ i, cl a (rep i) = i := fun i => by simp [hrep, cl_pe]
  have near : ∀ p q, |Yx a x (p, q) - sg (pat e d) (p, q)| < 1 := fun p q =>
    (coord_lt hρ.le hc (p, q)).trans_le hρ1
  have key : ∀ p q, sg (pat e d) (p, q) = sg (pat e' d') (cl a p, cl a q) := by
    intro p q
    have n1 := near p q
    have n2 := near (rep (cl a p)) (rep (cl a q))
    have ex : Yx a x (rep (cl a p), rep (cl a q)) = Yx a x (p, q) := by
      rw [Yx_apply, Yx_apply, cl_rep, cl_rep]
    rw [ex] at n2
    have v : sg (pat e' d') (cl a p, cl a q) = sg (pat e d) (rep (cl a p), rep (cl a q)) := rfl
    rw [v]
    have pm : ∀ r, sg (pat e d) r = 1 ∨ sg (pat e d) r = -1 := fun r => by
      unfold sg; split_ifs <;> simp
    rcases pm (p, q) with u | u <;> rcases pm (rep (cl a p), rep (cl a q)) with w | w <;>
      rw [u] at n1 <;> rw [w] at n2 <;> rw [u, w] <;>
      rw [abs_lt] at n1 n2 <;> linarith [n1.1, n1.2, n2.1, n2.2]
  have e1 : sg (pat e d) = Yx a (sg (pat e' d') * Wm a) := by
    rw [← sg_pat_cl ha]
    funext ⟨p, q⟩
    exact key p q
  change sqF (x - sg (pat e' d') * Wm a) < ρ ^ 2
  have h : sqF (Yx a x - sg (pat e d)) < ρ ^ 2 := hc
  rwa [e1, ← map_sub, sq_Yx ha] at h

/-- On a good ball `Ws` only depends on the absolute values. -/
lemma Ws_abs (ha : ∀ i, 0 < a i) (hN : ∀ i, Even (N * a i)) {r : ℝ} (hr1 : r ≤ 1) (hr : 0 ≤ r)
    (e d : Fin k → Bool) {x : Mat k} (hx : x ∈ cbox a r (pat e d)) : Ws N a x = Ws N a (fun p => |x p|) := by
  have h1 : sg (pat e d) * x ∈ cbox1 a r := by rw [← preimage_cbox1] at hx; exact hx
  have e2 : (fun p => |x p|) = sg (pat e d) * x := by
    funext p
    have := pos_of_cbox1 ha hr1 hr h1 p
    rw [← abs_of_pos this, Pi.mul_apply, abs_mul, abs_sg, one_mul]
  set f : (Fin k → Bool) → Fin k → ℝ := fun b i => if b i = true then (1 : ℝ) else -1 with hf
  set ε : ℝ := (∏ i, f e i ^ a i) * (∏ j, f d j ^ a j) with hε
  have hper : pY a (sg (pat e d) * x) = ε * pY a x := by
    unfold pY
    rw [mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have s : ∀ u v : Bool, (if (u == v) = true then (1 : ℝ) else -1)
        = (if u = true then 1 else -1) * (if v = true then 1 else -1) := by
      intro u v; cases u <;> cases v <;> norm_num
    have t : ∀ p : Pl a, (sg (pat e d) * x) (p.1, (π p).1) = f e p.1 * f d (π p).1 * x (p.1, (π p).1) := fun p => by
      rw [Pi.mul_apply, hf]
      simp only
      rw [← s]; rfl
    rw [prod_congr rfl fun p _ => t p, prod_mul_distrib, prod_mul_distrib,
      Equiv.prod_comp π (fun p => f d p.1), prod_Pl (f e), prod_Pl (f d), hε]
  have hεN : ε ^ N = 1 := by
    have one : ∀ b : Fin k → Bool, (∏ i, f b i ^ a i) ^ N = 1 := by
      intro b
      rw [← prod_pow]
      refine prod_eq_one fun i _ => ?_
      rw [← pow_mul, mul_comm, hf]
      simp only
      split_ifs
      · rw [one_pow]
      · exact (hN i).neg_one_pow
    rw [hε, mul_pow, one, one, one_mul]
  have hsq : sqF (Yx a (fun p => |x p|)) = sqF (Yx a x) := by
    rw [sq_Yx ha, sq_Yx ha, sq_abs']
  unfold Ws wt
  rw [hsq, per_Yx ha, per_Yx ha, e2, hper]
  simp only [div_pow, mul_pow]
  rw [hεN, one_mul]

/-- **Upper bound of Laplace's method**, with explicit errors. -/
lemma integral_Ws_le {m : ℕ} {a : Fin (m + 1) → ℕ} (ha : ∀ i, 0 < a i) (hs : 3 ≤ ∑ i, a i)
    (hN : ∀ i, Even (N * a i)) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (h : 640 * ((∑ i, a i : ℕ) : ℝ) ^ 3 * ρ ≤ 1) :
    Integrable (Ws N a) ∧
      ∫ x : Mat (m + 1), Ws N a x
        ≤ 2 ^ (2 * m + 1) * (Real.exp (N * (40 * (Real.sqrt (∑ i, a i : ℕ) * ρ) ^ 3)) * Gb N a)
          + ∫ x : Mat (m + 1), Dom N a ρ x := by
  have ρ1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * ((∑ i, a i : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) ^ 3 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ ∑ i, a i by omega))
      linarith
    exact (le_mul_of_one_le_left hρ.le h1).trans h
  have ms : MeasurableSet (cbox1 a ρ) := measurableSet_cbox1 ρ
  set G : Set (Mat (m + 1)) := ⋃ τ ∈ good m, cbox a ρ τ with hG
  have mg : MeasurableSet G :=
    Finset.measurableSet_biUnion _ fun τ _ => measurableSet_cbox ρ τ
  have di := integrable_Dom (N := N) ha (by omega) ρ
  -- far from the patterns
  have far : ∀ x : Mat (m + 1), x ∉ G → |Ws N a x| ≤ Dom N a ρ x := fun x hx =>
    abs_Ws_le hs hN0 hρ h fun e d => not_box_Yx ha hρ ρ1 (fun e' d' hc =>
      hx (Set.mem_iUnion₂.2 ⟨pat e' d', BoundedDegree.Blocks.pat_mem_good _ _, hc⟩)) e d
  -- near the centre
  obtain ⟨ti, tv⟩ := integral_Tb (N := N) ha (Nat.succ_pos m) hs hN0
  set g : Mat (m + 1) → ℝ := fun z => Real.exp (-(N / 2 : ℝ) * sqF (Tb a z)) with hg
  set η : ℝ := N * (40 * (Real.sqrt (∑ i, a i : ℕ) * ρ) ^ 3) with hη
  have pt : ∀ x ∈ cbox1 a ρ, 0 ≤ Ws N a x ∧ Ws N a x ≤ Real.exp η * g (x - Wm a) := by
    intro x hx
    have e1 : Yx a x - 1 = Yx a (x - Wm a) := by rw [map_sub, Yx_Wm ha]
    have hsq : sqF (Yx a x - 1) ≤ ρ ^ 2 := by
      rw [e1, sq_Yx ha]
      exact le_of_lt hx
    obtain ⟨p, e⟩ := near_one hs hρ.le h hsq
    have F0 : (0 : ℝ) < (∑ i, a i)! := by exact_mod_cast Nat.factorial_pos _
    have q0 := div_pos p F0
    have w : Ws N a x = Real.exp (N * Real.log (per (Yx a x) / (∑ i, a i)!)
        + -(N : ℝ) * ((sqF (Yx a x) - (∑ i, a i : ℕ) ^ 2) / (2 * (∑ i, a i : ℕ)))) := by
      unfold Ws wt
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log q0]
    refine ⟨by rw [w]; exact Real.exp_nonneg _, ?_⟩
    have e2 := mul_le_mul_of_nonneg_left (abs_le.1 e).2 (Nat.cast_nonneg (α := ℝ) N)
    rw [e1, ← sq_Tb ha hs] at e2
    rw [w, hg, hη]
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have gi' : Integrable fun x : Mat (m + 1) => Real.exp η * g (x - Wm a) := (ti.comp_sub_right (Wm a)).const_mul _
  have wbox : IntegrableOn (Ws N a) (cbox1 a ρ) := by
    refine Integrable.mono' gi'.integrableOn continuous_Ws.aestronglyMeasurable ?_
    refine (ae_restrict_iff' ms).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pt x hx).1]
    exact (pt x hx).2
  have box_le : ∫ x in cbox1 a ρ, Ws N a x ≤ Real.exp η * Gb N a := by
    refine (setIntegral_mono_on wbox gi'.integrableOn ms fun x hx => (pt x hx).2).trans ?_
    refine (setIntegral_le_integral gi' (Filter.Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self g (Wm a), tv]
  -- integrability on the good balls
  have onbox : ∀ e d : Fin (m + 1) → Bool,
      IntegrableOn (Ws N a) (cbox a ρ (pat e d)) ∧
        ∫ x in cbox a ρ (pat e d), Ws N a x = ∫ x in cbox1 a ρ, Ws N a x := by
    intro e d
    have mp := measurePreserving_flip (pat e d)
    have pre := preimage_cbox1 (a := a) ρ (pat e d)
    have eqon : Set.EqOn (fun x => Ws N a (sg (pat e d) * x)) (Ws N a) (cbox a ρ (pat e d)) := by
      intro x hx
      have hx1 : sg (pat e d) * x ∈ cbox1 a ρ := by rw [← pre] at hx; exact hx
      have e3 : (fun p => |x p|) = sg (pat e d) * x := by
        funext p
        have := pos_of_cbox1 ha ρ1 hρ.le hx1 p
        rw [← abs_of_pos this, Pi.mul_apply, abs_mul, abs_sg, one_mul]
      simp only
      rw [Ws_abs ha hN ρ1 hρ.le e d hx, e3]
    refine ⟨?_, ?_⟩
    · have h1 := (mp.integrableOn_comp_preimage (flipE (pat e d)).measurableEmbedding
        (f := Ws N a) (s := cbox1 a ρ)).2 wbox
      rw [pre] at h1
      exact h1.congr_fun eqon (measurableSet_cbox _ _)
    · have h2 := mp.setIntegral_preimage_emb (flipE (pat e d)).measurableEmbedding (Ws N a) (cbox1 a ρ)
      rw [pre] at h2
      rw [← h2]
      exact (setIntegral_congr_fun (measurableSet_cbox _ _) eqon).symm
  have gint : IntegrableOn (Ws N a) G := by
    refine integrableOn_finset_iUnion.2 fun τ hτ => ?_
    obtain ⟨q, -, rfl⟩ := mem_image.1 hτ
    exact (onbox _ _).1
  have gval : ∫ x in G, Ws N a x = 2 ^ (2 * m + 1) * ∫ x in cbox1 a ρ, Ws N a x := by
    rw [hG, integral_biUnion_finset (good m) (fun τ _ => measurableSet_cbox ρ τ)
      (fun σ _ τ _ hab => cbox_disjoint ha ρ1 hρ.le hab) (fun τ hτ => by
        obtain ⟨q, -, rfl⟩ := mem_image.1 hτ
        exact (onbox _ _).1)]
    have : ∀ τ ∈ good m, ∫ x in cbox a ρ τ, Ws N a x = ∫ x in cbox1 a ρ, Ws N a x := by
      intro τ hτ
      obtain ⟨q, -, rfl⟩ := mem_image.1 hτ
      exact (onbox _ _).2
    rw [sum_congr rfl this, sum_const, card_good, nsmul_eq_mul]
    push_cast
    ring
  have cint : IntegrableOn (Ws N a) Gᶜ := by
    refine Integrable.mono' di.integrableOn continuous_Ws.aestronglyMeasurable ?_
    refine (ae_restrict_iff' mg.compl).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact far x hx
  have wi : Integrable (Ws N a) := by
    have := gint.union cint
    rwa [Set.union_compl_self, integrableOn_univ] at this
  refine ⟨wi, ?_⟩
  rw [← integral_add_compl mg wi, gval]
  refine add_le_add (mul_le_mul_of_nonneg_left box_le (by positivity)) ?_
  refine (setIntegral_mono_on cint di.integrableOn mg.compl fun x hx =>
    (le_abs_self _).trans (far x hx)).trans ?_
  exact setIntegral_le_integral di (Filter.Eventually.of_forall fun x => Dom_nonneg _ _)

/-! ## Scaling -/

/-- The factor between the Gaussian moment and `∫ exp (N F)`. -/
def Kf (N : ℕ) (a : Fin k → ℕ) : ℝ :=
  Real.sqrt (N / (∑ i, a i : ℕ)) ^ (k * k + (∑ i, a i) * N) / Real.sqrt (2 * Real.pi) ^ (k * k)
    * Aa a ^ N * (∑ i, a i)! ^ N * Real.exp (-((N : ℝ) * (∑ i, a i : ℕ) / 2))

lemma Kf_pos (ha : ∀ i, 0 < a i) (hs : 0 < ∑ i, a i) (hN : 0 < N) : 0 < Kf N a := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hs
  have h1 : 0 < Real.sqrt (N / (∑ i, a i : ℕ)) := Real.sqrt_pos.2 (div_pos NR sR)
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h3 : (0 : ℝ) < (∑ i, a i)! := by exact_mod_cast Nat.factorial_pos _
  have h4 := Aa_pos ha
  unfold Kf
  positivity

lemma scale (ha : ∀ i, 0 < a i) (hs : 0 < ∑ i, a i) (hN : 0 < N) :
    ∫ x : Mat k, pY a x ^ N * gw x = Real.sqrt (2 * Real.pi) ^ (k * k) * (Kf N a * ∫ x : Mat k, Ws N a x) := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hs
  set c : ℝ := Real.sqrt (N / (∑ i, a i : ℕ)) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (div_pos NR sR)
  have c2 : c ^ 2 = N / (∑ i, a i : ℕ) := Real.sq_sqrt (div_pos NR sR).le
  have h := Measure.integral_comp_smul (volume : Measure (Mat k)) (fun x => pY a x ^ N * gw x) c
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    abs_of_pos (inv_pos.2 (pow_pos c0 _)), smul_eq_mul] at h
  have h' : ∫ x : Mat k, pY a x ^ N * gw x = c ^ (k * k) * ∫ x : Mat k, pY a (c • x) ^ N * gw (c • x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]
  have p : ∀ x : Mat k, pY a (c • x) ^ N * gw (c • x)
      = c ^ ((∑ i, a i) * N) * Aa a ^ N * (∑ i, a i)! ^ N * Real.exp (-((N : ℝ) * (∑ i, a i : ℕ) / 2))
        * Ws N a x := by
    intro x
    have F0 : (((∑ i, a i)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have A0 := (Aa_pos ha).ne'
    have ex : gw (c • x) = Real.exp (-((N : ℝ) * (∑ i, a i : ℕ) / 2))
        * Real.exp (-(N : ℝ) * ((sqF (Yx a x) - (∑ i, a i : ℕ) ^ 2) / (2 * (∑ i, a i : ℕ)))) := by
      unfold gw
      rw [sq_smul, c2, sq_Yx ha, ← Real.exp_add]
      congr 1
      have : ((∑ i, a i : ℕ) : ℝ) ≠ 0 := sR.ne'
      field_simp
      ring
    have ep : pY a x = per (Yx a x) * Aa a := by rw [per_Yx ha, div_mul_cancel₀ _ A0]
    unfold Ws wt
    rw [pY_smul, mul_pow, ← pow_mul, ex, div_pow, ep, mul_pow]
    field_simp
  rw [h', funext p, integral_const_mul]
  unfold Kf
  rw [← hc, pow_add]
  have s2 : Real.sqrt (2 * Real.pi) ^ (k * k) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- The number of configurations of one block in terms of `∫ exp (N F)`. -/
lemma sum_w1_eq (ha : ∀ i, 0 < a i) (hs : 0 < ∑ i, a i) (hN : 0 < N) :
    ∑ ρ : Fin N → Perm (Pl a), w1 ρ = Kf N a * ∫ x : Mat k, Ws N a x := by
  have h := sum_w1 N a
  rw [scale ha hs hN] at h
  have s2 : Real.sqrt (2 * Real.pi) ^ (k * k) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  exact (mul_left_cancel₀ s2 h).symm

end

end MixedDegree.Blocks
