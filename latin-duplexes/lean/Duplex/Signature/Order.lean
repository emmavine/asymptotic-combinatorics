module

public import Duplex.Signature.Basis

@[expose] public section

/-!
# The boxes of a layer, and their number

At the layer `i`, the angle of the generator `j` is divided into `steps i j` equal arcs, of length at most the unit `t j` times the
allowed error. The number of boxes is at most `n ^ (1 + 201 b)`.
-/

namespace Duplex.Signature
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Patch Scales

noncomputable section

variable {n : ℕ} {E : Exps} {η Q c v : ℝ} {J : ℕ} {s : ℝ}

namespace Basis

variable {W : Layer n E η Q c v J s} (b : Basis W)

/-- The number of arcs of an angle. -/
def steps (i : ℕ) (j : Fin b.d) : ℕ := ⌈(b.t j * err E n i)⁻¹⌉₊

theorem err_pos (W : Layer n E η Q c v J s) (i : ℕ) : 0 < err E n i := W.stage.large.pos _

theorem unit_pos (i : ℕ) (j : Fin b.d) : 0 < b.t j * err E n i := mul_pos (b.t_pos j) (err_pos W i)

instance (i : ℕ) (j : Fin b.d) : NeZero (b.steps i j) := ⟨(Nat.ceil_pos.mpr (inv_pos.mpr (b.unit_pos i j))).ne'⟩

theorem one_div_steps (i : ℕ) (j : Fin b.d) : 1 / (b.steps i j : ℝ) ≤ b.t j * err E n i := by
  rw [one_div]
  exact inv_le_of_inv_le₀ (b.unit_pos i j) (Nat.le_ceil _)

/-- The lengths of the arcs are small. -/
theorem unit_le (i : ℕ) (j : Fin b.d) : b.t j * err E n i ≤ 1 / 4 := by
  have hL := W.stage.large
  have hη := W.stage.margin
  have h1 := E.le_s i
  have h2 : b.t j * err E n i ≤ 2 * n ^ᵣ (E.γ - E.s i - 100 * E.b) := by
    refine (mul_le_mul_of_nonneg_right (b.t_le j) (err_pos W i).le).trans_eq ?_
    rw [err, mul_assoc, hL.mul]
    congr 2
    ring
  have h3 : n ^ᵣ (E.γ - E.s i - 100 * E.b) ≤ (8 : ℝ)⁻¹ :=
    hL.le_inv_const (by linarith [W.stage.Q_large]) (by norm_num) (by expo E)
  linarith

theorem steps_lt (i : ℕ) (j : Fin b.d) : 2 * (b.steps i j * (b.t j * err E n i)) < 3 := by
  have h0 := b.unit_pos i j
  have h1 := Nat.ceil_lt_add_one (inv_pos.mpr h0).le
  have h2 := mul_lt_mul_of_pos_right h1 h0
  rw [add_mul, inv_mul_cancel₀ h0.ne'] at h2
  have h3 := b.unit_le i j
  change (b.steps i j : ℝ) * _ < _ at h2
  linarith

theorem steps_le (i : ℕ) (j : Fin b.d) : (b.steps i j : ℝ) ≤ 2 * (b.t j * err E n i)⁻¹ := by
  have h0 := b.unit_pos i j
  have h1 := b.steps_lt i j
  rw [← div_eq_mul_inv, le_div_iff₀ h0]
  linarith

/-- The boxes of the layer `i`. -/
abbrev Box (i : ℕ) : Type := Boxes (b.Γ →+ UnitAddCircle) (b.steps i)

instance (i : ℕ) : Finite (b.Box i) := inferInstanceAs (Finite (_ × _))

/-- **The number of boxes.** -/
theorem card_box {i : ℕ} (hi : E.s i ≤ s) : (Nat.card (b.Box i) : ℝ) ≤ n ^ᵣ (1 + 200 * E.b + 4 * E.γ + 4 * η) := by
  have hL := W.stage.large
  have hη := W.stage.margin
  have hQ := W.stage.Q_large
  have hη0 := hL.eta
  have h0 := b.d_le
  have h1 : (Nat.card (b.Box i) : ℝ) ≤ Nat.card b.Γ * ∏ j, (b.steps i j : ℝ) := by
    rw [Nat.card_prod, Nat.card_pi]
    simp only [Nat.card_zmod]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_dual (A := b.Γ)) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have h2 (j : Fin b.d) : (b.steps i j : ℝ) ≤ n ^ᵣ (1 + s - 2 * E.γ) / b.t j * n ^ᵣ (100 * E.b + 2 * E.γ + η) := by
    have h3 := b.t_pos j
    have h4 : (err E n i)⁻¹ ≤ n ^ᵣ (1 + s - 2 * E.γ) * n ^ᵣ (100 * E.b + 2 * E.γ) := by
      rw [err, hL.inv, hL.mul]
      exact hL.mono (by linarith)
    have h5 := hL.pos (1 + s - 2 * E.γ)
    have h6 := hL.pos (100 * E.b + 2 * E.γ)
    calc _ ≤ 2 * (b.t j * err E n i)⁻¹ := b.steps_le i j
      _ = (b.t j)⁻¹ * (2 * (err E n i)⁻¹) := by rw [mul_inv]; ring
      _ ≤ (b.t j)⁻¹ * (2 * (n ^ᵣ (1 + s - 2 * E.γ) * n ^ᵣ (100 * E.b + 2 * E.γ))) := by gcongr
      _ = n ^ᵣ (1 + s - 2 * E.γ) / b.t j * (2 * n ^ᵣ (100 * E.b + 2 * E.γ)) := by ring
      _ ≤ _ := by
        gcongr
        exact hL.absorb (by linarith) le_rfl
  have h3 : ∏ j, (b.steps i j : ℝ) ≤ (∏ j, n ^ᵣ (1 + s - 2 * E.γ) / b.t j) * n ^ᵣ (200 * E.b + 4 * E.γ + 2 * η) := by
    refine (Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => h2 j).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => div_nonneg (hL.pos _).le (b.t_pos j).le)
    have h4 : (1 : ℝ) ≤ n ^ᵣ (100 * E.b + 2 * E.γ + η) := hL.one_le_pow (by expo E)
    refine (pow_le_pow_right₀ h4 h0).trans_eq ?_
    rw [hL.pow]
    congr 1
    push_cast
    ring
  have h4 := W.stage.signatures W.before W.test ((E.le_s i).trans hi) W.kept W.holds h0 b.a b.indep (fun j => (b.size j).2)
    b.hx b.hy b.hxy
  calc _ ≤ Nat.card b.Γ * ∏ j, (b.steps i j : ℝ) := h1
    _ ≤ Nat.card b.Γ * ((∏ j, n ^ᵣ (1 + s - 2 * E.γ) / b.t j) * n ^ᵣ (200 * E.b + 4 * E.γ + 2 * η)) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (Nat.card b.Γ * ∏ j, n ^ᵣ (1 + s - 2 * E.γ) / b.t j) * n ^ᵣ (200 * E.b + 4 * E.γ + 2 * η) := by ring
    _ ≤ n ^ᵣ (1 + 2 * η) * n ^ᵣ (200 * E.b + 4 * E.γ + 2 * η) := mul_le_mul_of_nonneg_right h4 (hL.pos _).le
    _ = _ := by rw [hL.mul]; congr 1; ring

end Basis

end

end Duplex.Signature
