module

public import BoundedDegree.Integral

@[expose] public section

/-!
# The local measure and the exact integral representation (Lemma XIV.1 of the article)
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory
open scoped Real Classical

noncomputable section

variable {n : ℕ}

/-- The point of the unit circle. -/
def circ (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * I)

/-- `q + p z`. -/
def denom (p : ℝ) (z : ℂ) : ℂ := (1 - p : ℝ) + (p : ℂ) * z

/-- `ξ(z) = σ (z - 1) / (q + p z)`, `σ² = j p q`. -/
def xi (p : ℝ) (j : ℕ) (z : ℂ) : ℂ := (Real.sqrt (j * p * (1 - p)) : ℂ) * (z - 1) / denom p z

/-- `P(Bin(d, p) = h)`. -/
def theta (p : ℝ) (d h : ℕ) : ℝ := (d.choose h : ℝ) * p ^ h * (1 - p) ^ (d - h)

/-- The density of the local measure `Λ_v` with `d` neighbours and demand `h`. -/
def dens (p : ℝ) (d h : ℕ) (φ : ℝ) : ℂ :=
  denom p (circ φ) ^ d * (circ φ)⁻¹ ^ h / ((2 * π * theta p d h : ℝ) : ℂ)

/-- Lebesgue measure on one period. -/
def arc : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

instance : IsFiniteMeasure arc := by
  unfold arc
  exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

lemma circ_ne_zero (φ : ℝ) : circ φ ≠ 0 := Complex.exp_ne_zero _

lemma norm_circ (φ : ℝ) : ‖circ φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_circ : Continuous circ := by unfold circ; fun_prop

lemma denom_ne_zero {p : ℝ} (hp : 0 ≤ p) (hp2 : p < 1 / 2) (φ : ℝ) : denom p (circ φ) ≠ 0 := by
  intro h
  unfold denom at h
  have h1 : (p : ℂ) * circ φ = -((1 - p : ℝ) : ℂ) := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, Complex.norm_of_nonneg hp, Complex.norm_of_nonneg (by linarith),
    norm_circ, mul_one] at h2
  linarith

/-- The key identity: `(q + p z)(q + p w)(1 + ξ(z) ξ(w) / j) = q + p z w`. -/
lemma key_identity {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {j : ℕ} (hj : j ≠ 0) {z w : ℂ}
    (hz : denom p z ≠ 0) (hw : denom p w ≠ 0) :
    denom p z * denom p w * (1 + xi p j z * xi p j w / j) = (1 - p : ℝ) + (p : ℂ) * (z * w) := by
  have hs : (Real.sqrt (j * p * (1 - p)) : ℂ) * (Real.sqrt (j * p * (1 - p)) : ℂ)
      = (j : ℂ) * p * (1 - p : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (by linarith))]
    push_cast; ring
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  have e : denom p z * denom p w * (1 + xi p j z * xi p j w / j)
      = denom p z * denom p w + p * (1 - p : ℝ) * ((z - 1) * (w - 1)) := by
    have : xi p j z * xi p j w / j = p * (1 - p : ℝ) * ((z - 1) * (w - 1)) / (denom p z * denom p w) := by
      unfold xi
      rw [div_mul_div_comm, mul_mul_mul_comm, hs]
      field_simp
    rw [this]
    field_simp
  rw [e]
  unfold denom
  push_cast
  ring

lemma edgeW_mk (f : Fin n → ℂ) {u w : Fin n} (h : u ≠ w) : edgeW f s(u, w) = f u * f w := by
  unfold edgeW
  rw [← prod_subset (subset_univ {u, w}) (fun v _ hv => by
    rw [if_neg]
    rwa [Sym2.mem_iff, ← mem_singleton (a := w), ← mem_insert]), prod_pair h,
    if_pos (Sym2.mem_mk_left _ _), if_pos (Sym2.mem_mk_right _ _)]

/-- The integrand, expanded over the spanning subgraphs. -/
lemma integrand_eq (H : SimpleGraph (Fin n)) {p : ℝ} (hp : 0 ≤ p) (hp2 : p < 1 / 2) {j : ℕ}
    (hj : j ≠ 0) (φ : Fin n → ℝ) :
    (∏ v, denom p (circ (φ v)) ^ H.degree v)
        * ∏ e ∈ H.edgeFinset, (1 + edgeW (fun v => xi p j (circ (φ v))) e / j)
      = ∑ K ∈ univ.filter (fun K : SimpleGraph (Fin n) => K ≤ H),
          (p : ℂ) ^ K.edgeFinset.card * ((1 - p : ℝ) : ℂ) ^ (H.edgeFinset.card - K.edgeFinset.card)
            * ∏ v, circ (φ v) ^ K.degree v := by
  have hq : ((1 - p : ℝ) : ℂ) ≠ 0 := by
    have : (1 - p : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  rw [← prod_edgeW, ← prod_mul_distrib]
  have h1 : ∀ e ∈ H.edgeFinset,
      edgeW (fun v => denom p (circ (φ v))) e * (1 + edgeW (fun v => xi p j (circ (φ v))) e / j)
        = ((1 - p : ℝ) : ℂ) * (1 + (p : ℂ) / ((1 - p : ℝ) : ℂ) * edgeW (fun v => circ (φ v)) e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [edgeW_mk _ he.ne, edgeW_mk _ he.ne, edgeW_mk _ he.ne,
        key_identity hp (by linarith) hj (denom_ne_zero hp hp2 _) (denom_ne_zero hp hp2 _)]
      field_simp
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, prod_one_add_edges, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  have hKH : K.edgeFinset ⊆ H.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr (mem_filter.1 hK).2
  have hc := card_le_card hKH
  rw [prod_mul_distrib, prod_const, prod_edgeW, div_pow]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  rw [hd, Nat.add_sub_cancel_left, pow_add]
  field_simp

lemma integral_character (k h : ℕ) :
    ∫ φ, circ φ ^ k * (circ φ)⁻¹ ^ h ∂arc = if k = h then ((2 * π : ℝ) : ℂ) else 0 := by
  have e : ∀ φ : ℝ, circ φ ^ k * (circ φ)⁻¹ ^ h = Complex.exp ((((k : ℤ) - h : ℤ) : ℂ) * I * φ) := by
    intro φ
    unfold circ
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [e, arc]
  rw [← intervalIntegral.integral_of_le h2]
  split_ifs with hkh
  · subst hkh
    simp
  · have hc : (((k : ℤ) - h : ℤ) : ℂ) * I ≠ 0 := by
      refine mul_ne_zero ?_ I_ne_zero
      have : (k : ℤ) - h ≠ 0 := by omega
      exact_mod_cast this
    rw [integral_exp_mul_complex hc]
    have : (((k : ℤ) - h : ℤ) : ℂ) * I * ((2 * π : ℝ) : ℂ) = ((k : ℤ) - h : ℤ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- The spanning subgraphs of `H` with prescribed degrees `h`. -/
def sub (H : SimpleGraph (Fin n)) (h : Fin n → ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter fun K => K ≤ H ∧ ∀ v, K.degree v = h v

/-- **Lemma XIV.1 (b)**: the general representation. -/
theorem integral_local (H : SimpleGraph (Fin n)) {p : ℝ} (hp : 0 ≤ p)
    (hp2 : p < 1 / 2) {j : ℕ} (hj : j ≠ 0) (h : Fin n → ℕ) :
    ∫ φ : Fin n → ℝ, (∏ v, dens p (H.degree v) (h v) (φ v))
        * ∏ e ∈ H.edgeFinset, (1 + edgeW (fun v => xi p j (circ (φ v))) e / j)
        ∂(Measure.pi fun _ => arc)
      = (∑ K ∈ sub H h, (p : ℂ) ^ K.edgeFinset.card
            * ((1 - p : ℝ) : ℂ) ^ (H.edgeFinset.card - K.edgeFinset.card))
          / ∏ v, (theta p (H.degree v) (h v) : ℂ) := by
  classical
  set c : (SimpleGraph (Fin n)) → ℂ := fun K =>
    (p : ℂ) ^ K.edgeFinset.card * ((1 - p : ℝ) : ℂ) ^ (H.edgeFinset.card - K.edgeFinset.card)
    with hc
  set D : ℂ := ∏ v, ((2 * π * theta p (H.degree v) (h v) : ℝ) : ℂ) with hD
  have e : ∀ φ : Fin n → ℝ, (∏ v, dens p (H.degree v) (h v) (φ v))
        * ∏ e ∈ H.edgeFinset, (1 + edgeW (fun v => xi p j (circ (φ v))) e / j)
      = ∑ K ∈ univ.filter (fun K : SimpleGraph (Fin n) => K ≤ H),
          c K / D * ∏ v, (circ (φ v) ^ K.degree v * (circ (φ v))⁻¹ ^ h v) := by
    intro φ
    have h0 := integrand_eq H hp hp2 hj φ
    have h1 : (∏ v, dens p (H.degree v) (h v) (φ v))
        = (∏ v, denom p (circ (φ v)) ^ H.degree v) * (∏ v, (circ (φ v))⁻¹ ^ h v) / D := by
      unfold dens
      rw [hD, prod_div_distrib, prod_mul_distrib]
    rw [h1, div_mul_eq_mul_div, mul_right_comm, h0, sum_mul, sum_div]
    refine sum_congr (by congr) fun K _ => ?_
    rw [prod_mul_distrib, hc]
    ring
  simp only [e]
  have hint : ∀ (K : SimpleGraph (Fin n)), Integrable (fun φ : Fin n → ℝ =>
      c K / D * ∏ v, (circ (φ v) ^ K.degree v * (circ (φ v))⁻¹ ^ h v)) (Measure.pi fun _ => arc) := by
    intro K
    refine Integrable.const_mul (Integrable.fintype_prod (f := fun v x =>
      circ x ^ K.degree v * (circ x)⁻¹ ^ h v) fun v => ?_) _
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · exact ((continuous_circ.pow _).mul ((continuous_circ.inv₀ circ_ne_zero).pow _)).aestronglyMeasurable
    · simp [norm_circ]
  rw [integral_finsetSum _ fun K _ => hint K]
  have hK : ∀ K : SimpleGraph (Fin n), ∫ φ : Fin n → ℝ,
      c K / D * ∏ v, (circ (φ v) ^ K.degree v * (circ (φ v))⁻¹ ^ h v) ∂(Measure.pi fun _ => arc)
        = if ∀ v, K.degree v = h v then c K / D * ((2 * π : ℝ) : ℂ) ^ n else 0 := by
    intro K
    rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun v x => circ x ^ K.degree v * (circ x)⁻¹ ^ h v)]
    simp only [integral_character]
    split_ifs with hd
    · rw [prod_congr rfl fun v _ => if_pos (hd v), prod_const, card_univ, Fintype.card_fin]
    · push Not at hd
      obtain ⟨v, hv⟩ := hd
      rw [prod_eq_zero (mem_univ v) (if_neg hv), mul_zero]
  simp only [hK]
  rw [← sum_filter, filter_filter, sum_div]
  refine sum_congr (by ext K; simp [sub]) fun K _ => ?_
  have hD' : D = ((2 * π : ℝ) : ℂ) ^ n * ∏ v, (theta p (H.degree v) (h v) : ℂ) := by
    rw [hD]
    simp only [Complex.ofReal_mul]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hpi : ((2 * π : ℝ) : ℂ) ^ n ≠ 0 := by
    refine pow_ne_zero _ ?_
    exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  rw [hD', hc]
  field_simp

end

end BoundedDegree.Local
