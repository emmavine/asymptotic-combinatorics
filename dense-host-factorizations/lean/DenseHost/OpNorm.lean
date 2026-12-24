module

public import DenseHost.Statement

@[expose] public section

/-!
# The operator norm of the statement

* `opNorm_le_iff`: `‖M‖ ≤ c` is the inequality `∑ (M x)_u² ≤ c² ∑ x_u²` for all `x`;
* triangle inequality, products, powers, entries, traces;
* `summable_gamma`: the series of `gammaStar` converges as soon as `‖R‖ + 1/(N-1) < 1`.
-/

namespace DenseHost

open Finset Matrix
open scoped Classical

noncomputable section

variable {N : ℕ}

theorem opNorm_nonneg (M : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ opNorm M := norm_nonneg _

theorem opNorm_le_iff (M : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    opNorm M ≤ c ↔ ∀ x : Fin N → ℝ, ∑ u, (∑ v, M u v * x v) ^ 2 ≤ c ^ 2 * ∑ u, x u ^ 2 := by
  unfold opNorm
  rw [ContinuousLinearMap.opNorm_le_iff hc]
  have key : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M x‖ ≤ c * ‖x‖ ↔
        ∑ u, (∑ v, M u v * x v) ^ 2 ≤ c ^ 2 * ∑ u, x u ^ 2 := by
    intro x
    have h1 : ‖toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M x‖ ^ 2 = ∑ u, (∑ v, M u v * x v) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    have h2 : ‖x‖ ^ 2 = ∑ u, x u ^ 2 := EuclideanSpace.real_norm_sq_eq x
    rw [← h1, ← h2, ← mul_pow]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).symm
  constructor
  · intro h x
    exact (key (WithLp.toLp 2 x)).1 (h _)
  · intro h x
    exact (key x).2 (h x)

theorem opNorm_add_le (A B : Matrix (Fin N) (Fin N) ℝ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_add]; exact norm_add_le _ _

theorem opNorm_neg (A : Matrix (Fin N) (Fin N) ℝ) : opNorm (-A) = opNorm A := by
  unfold opNorm; rw [map_neg, norm_neg]

theorem opNorm_smul (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : opNorm (c • A) = |c| * opNorm A := by
  unfold opNorm; rw [map_smul, norm_smul, Real.norm_eq_abs]

theorem opNorm_mul_le (A B : Matrix (Fin N) (Fin N) ℝ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

theorem opNorm_pow_le (A : Matrix (Fin N) (Fin N) ℝ) {l : ℕ} (hl : 0 < l) :
    opNorm (A ^ l) ≤ opNorm A ^ l := by
  unfold opNorm; rw [map_pow]; exact norm_pow_le' _ hl

theorem abs_entry_le (A : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N) : |A u v| ≤ opNorm A := by
  have h := (opNorm_le_iff A (opNorm_nonneg A)).1 le_rfl (fun w => if w = v then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, ite_pow, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  have h2 : A u v ^ 2 ≤ opNorm A ^ 2 :=
    (single_le_sum (f := fun u => A u v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)).trans h
  exact abs_le_of_sq_le_sq h2 (opNorm_nonneg A)

theorem abs_trace_le (A : Matrix (Fin N) (Fin N) ℝ) : |trace A| ≤ N * opNorm A := by
  unfold trace
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun u _ => abs_entry_le A u u).trans ?_
  simp

/-- The projection `I - J/N`. -/
def proj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := of fun u v => (if u = v then 1 else 0) - 1 / N

/-- `‖I - J/N‖ ≤ 1`. -/
theorem opNorm_proj_le :
    opNorm (proj N) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine (opNorm_le_iff _ zero_le_one).2 fun x => ?_
    simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (opNorm_le_iff _ zero_le_one).2 fun x => ?_
  have e : ∀ u, ∑ v, proj N u v * x v =
      x u - (∑ v, x v) / N := by
    intro u
    simp only [proj, of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      if_true, ← mul_sum]
    ring
  simp only [e]
  have h : ∑ u, (x u - (∑ v, x v) / N) ^ 2 = ∑ u, x u ^ 2 - (∑ v, x v) ^ 2 / N := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    field_simp
    ring
  rw [h, one_pow, one_mul]
  have : 0 ≤ (∑ v, x v) ^ 2 / N := by positivity
  linarith

/-- `M = -R - (I - J/N)/(N-1)`. -/
theorem Mstar_eq (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) (g : ℕ) :
    Mstar G g = -centred G g +
      (-((N : ℝ) - 1)⁻¹) • proj N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (N : ℝ) ≠ 0 := by linarith
  ext u v
  simp only [Mstar, centred, proj, of_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp; ring
  · field_simp; ring

theorem opNorm_Mstar_le (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) (g : ℕ) :
    opNorm (Mstar G g) ≤ opNorm (centred G g) + 1 / ((N : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < (N : ℝ) - 1 := by linarith
  rw [Mstar_eq hN]
  refine (opNorm_add_le _ _).trans ?_
  rw [opNorm_neg, opNorm_smul, abs_neg, abs_of_pos (inv_pos.2 h1)]
  have := mul_le_mul_of_nonneg_left (opNorm_proj_le (N := N)) (inv_pos.2 h1).le
  rw [one_div ((N : ℝ) - 1)]
  linarith

/-- A matrix of norm `< 1` has a convergent series of traces. -/
theorem summable_traces (A : Matrix (Fin N) (Fin N) ℝ) (hA : opNorm A < 1) (s : ℕ → ℝ) (hs : ∀ l, |s l| ≤ 1) :
    Summable fun l : ℕ => s l * trace (A ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) := by
  have hg : Summable fun l : ℕ => (N : ℝ) * opNorm A ^ (l + 3) := by
    have := (summable_geometric_of_lt_one (opNorm_nonneg A) hA).mul_left (N * opNorm A ^ 3)
    refine this.congr fun l => ?_
    rw [pow_add]; ring
  refine Summable.of_norm_bounded hg fun l => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul]
  have h1 : |trace (A ^ (l + 3))| ≤ N * opNorm A ^ (l + 3) :=
    (abs_trace_le _).trans (mul_le_mul_of_nonneg_left (opNorm_pow_le A (by omega)) (Nat.cast_nonneg _))
  have h2 : (1 : ℝ) ≤ |2 * ((l + 3 : ℕ) : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) l]
  have h3 : |s l| * |trace (A ^ (l + 3))| ≤ N * opNorm A ^ (l + 3) := by
    have := mul_le_mul (hs l) h1 (abs_nonneg _) zero_le_one
    linarith
  exact (div_le_self (by positivity) h2).trans h3

/-- The series in `gammaStar` converges when `‖R‖ + 1/(N-1) < 1`. -/
theorem summable_gamma (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) (g : ℕ)
    (h : opNorm (centred G g) + 1 / ((N : ℝ) - 1) < 1) :
    Summable fun l : ℕ => trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) := by
  have := summable_traces (Mstar G g) ((opNorm_Mstar_le hN G g).trans_lt h) (fun _ => 1) (fun _ => by simp)
  simpa using this

/-- For all hosts with `N` large, the two series of the statement converge. -/
theorem summable_of_host {c₀ δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (G : SimpleGraph (Fin N)) (g : ℕ), IsHost c₀ δ G g →
      (Summable fun l : ℕ => trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) ∧
      Summable fun l : ℕ => (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) := by
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ) + 1 / ((N : ℝ) - 1)) Filter.atTop (nhds (0 + 0)) := by
    refine Filter.Tendsto.add ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop) ?_
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h1.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  refine ⟨max N₀ 2, fun N hN G g hG => ?_⟩
  have h2 : 2 ≤ N := (le_max_right _ _).trans hN
  have h3 := hN₀ N ((le_max_left _ _).trans hN)
  have h4 : 0 ≤ 1 / ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast h2
    have : 0 < (N : ℝ) - 1 := by linarith
    positivity
  refine ⟨summable_gamma h2 G g ?_, ?_⟩
  · linarith [hG.norm_le]
  · exact summable_traces (centred G g) (by linarith [hG.norm_le]) (fun l => (-1) ^ (l + 3))
      (fun l => by simp)

end

end DenseHost
