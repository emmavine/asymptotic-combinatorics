module

public import Duplex.Signature.Data
public import Duplex.Signature.Arcs
public import Duplex.Signature.Characters

@[expose] public section

/-!
# Signatures and charges

A `Basis` of a layer contains generators of the space of small lifts, and two letters for the normalisation of the exact phases.
The signature of a letter is its evaluation on the group of exact phases, together with the values of the phases of the generators.
The phase of every small lift is read on the signatures by an additive map to the circle, up to a gauge.
-/

namespace Duplex.Signature
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {E : Exps} {η Q c v : ℝ} {J : ℕ} {s : ℝ}

/-- Generators of the space of a layer, of dimension at most two. -/
structure Basis (W : Layer n E η Q c v J s) where
  d : ℕ
  d_le : d ≤ 2
  a : Fin d → Fin W.p → ℤ
  indep : LinearIndependent ℝ fun j => W.F.sect (icomb W.δ W.p (a j))
  span : Submodule.span ℝ (Set.range fun j => W.F.sect (icomb W.δ W.p (a j))) = W.space
  size : ∀ j, 1 / n ^ 2 < qnorm W.F.L W.F.C (icomb W.δ W.p (a j)) ∧
    qnorm W.F.L W.F.C (icomb W.δ W.p (a j)) ≤ 2 * n ^ᵣ (1 + E.γ)
  coef : ∀ (h : Fin d → ℝ) (j), |h j| * qnorm W.F.L W.F.C (icomb W.δ W.p (a j)) ≤
    3 * qnorm W.F.L W.F.C (∑ i, h i • W.F.sect (icomb W.δ W.p (a i)))
  int : ∀ b : Fin W.p → ℤ, W.F.sect (icomb W.δ W.p b) ∈ W.space →
    ∃ h : Fin d → ℤ, W.F.sect (icomb W.δ W.p b) = ∑ i, (h i : ℝ) • W.F.sect (icomb W.δ W.p (a i))
  x : Letter n
  y : Letter n
  hx : x ∈ W.F.act ∪ W.F.sup
  hy : y ∈ W.F.act ∪ W.F.sup
  hxy : x.1 ≠ y.1

theorem Layer.exists_basis (W : Layer n E η Q c v J s) (hd : Module.finrank ℝ W.space ≤ 2) : Nonempty (Basis W) := by
  obtain ⟨d, h1, a, h2, h3, h4, h5, h6⟩ := W.stage.generators hd
  obtain ⟨x, hx, y, hy, hxy⟩ := W.stage.valid.exists_pair
  exact ⟨⟨d, h1, a, h2, h3, h4, h5, h6, x, y, hx, hy, hxy⟩⟩

namespace Basis

variable {W : Layer n E η Q c v J s} (b : Basis W)

/-- The norm of a generator: the unit of length of its angle. -/
def t (j : Fin b.d) : ℝ := qnorm W.F.L W.F.C (icomb W.δ W.p (b.a j))

/-- The small lift of a generator. -/
def z (j : Fin b.d) : Cell n → ℝ := W.F.sect (icomb W.δ W.p (b.a j))

/-- The phase of a generator, which has the lift `z j`. -/
def θ (j : Fin b.d) : Phase n := W.F.corr (Frame.iword W.φ W.p (b.a j)) (icomb W.δ W.p (b.a j))

/-- The exact phases. -/
abbrev Γ : AddSubgroup (Phase n) := exactGroup W.F.L (W.F.act ∪ W.F.sup) W.F.C b.x b.y

/-- The group of signatures. -/
abbrev G : Type := (b.Γ →+ UnitAddCircle) × (Fin b.d → UnitAddCircle)

/-- **The signature of a letter.** -/
def sig (x : Letter n) : b.G := ((Pi.evalAddMonoidHom _ x).comp b.Γ.subtype, fun j => b.θ j x)

/-- **The charge of a letter.** -/
def charge (x : Letter n) : ℝ := ∑ j, (b.t j)⁻¹ * ∑ e ∈ W.F.C with x ∈ latin W.F.L e, |b.z j e|

theorem sig_fst (x : Letter n) (χ : b.Γ) : (b.sig x).1 χ = (χ : Phase n) x := rfl

theorem sig_snd (x : Letter n) (j : Fin b.d) : (b.sig x).2 j = b.θ j x := rfl

/-- The signature is zero at the letters whose star was removed. -/
theorem sig_off {x : Letter n} (hx : x ∉ W.F.act ∪ W.F.sup) : b.sig x = 0 := by
  refine Prod.ext (AddMonoidHom.ext fun χ => ?_) (funext fun j => ?_)
  · rw [sig_fst]
    exact χ.2.1 x hx
  · rw [sig_snd]
    exact Frame.corr_off hx _ _

theorem t_pos (j : Fin b.d) : 0 < b.t j :=
  lt_trans (by have := W.stage.large.n_pos; positivity) (b.size j).1

theorem t_le (j : Fin b.d) : b.t j ≤ 2 * n ^ᵣ (1 + E.γ) := (b.size j).2

/-- The lift of the phase of a generator. -/
theorem θ_lift (j : Fin b.d) : IsLift W.F.L W.F.C (b.θ j) (b.z j) :=
  W.stage.valid.corr_lift (Frame.icomb_lift W.stage.isLift _)

instance : Finite b.Γ :=
  (exactGroup_card W.stage.valid.dense W.stage.valid.reach W.stage.hot b.hx b.hy b.hxy W.stage.J_pos W.stage.count_ok).1

/-- **Integer coordinates** of a small member of the lattice. -/
theorem exists_coord (a : Fin W.p → ℤ) (ha : qnorm W.F.L W.F.C (icomb W.δ W.p a) ≤ n ^ᵣ (1 + E.γ)) :
    ∃ h : Fin b.d → ℤ, W.F.sect (icomb W.δ W.p a) = ∑ j, (h j : ℝ) • b.z j ∧
      ∀ j, |(h j : ℝ)| * b.t j ≤ 3 * qnorm W.F.L W.F.C (icomb W.δ W.p a) := by
  obtain ⟨h, hh⟩ := b.int a (Frame.sect_mem_plane ha)
  refine ⟨h, hh, fun j => (b.coef (fun j => h j) j).trans_eq ?_⟩
  rw [← hh, Frame.qnorm_sect]

/-! ## Reading a phase on the signatures -/

/-- An additive map on the group of signatures: an exact phase, and a frequency for each angle. -/
def chr (χ : b.Γ) (h : Fin b.d → ℤ) : b.G →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun g => g.1 χ + ∑ j, h j • g.2 j) fun g g' => by
    simp only [Prod.fst_add, Prod.snd_add, AddMonoidHom.add_apply, Pi.add_apply, smul_add, sum_add_distrib]
    abel

theorem chr_apply (χ : b.Γ) (h : Fin b.d → ℤ) (g : b.G) : b.chr χ h g = g.1 χ + ∑ j, h j • g.2 j := rfl

/-- **Every phase with a lift in the lattice of the generators is read on the signatures**, up to a gauge. -/
theorem exists_read {ψ : Phase n} {y : Cell n → ℝ} (hψ : IsLift W.F.L W.F.C ψ y) (h : Fin b.d → ℤ)
    (hh : W.F.sect y = ∑ j, (h j : ℝ) • b.z j) : ∃ (χ : b.Γ) (γ : Fin 3 → UnitAddCircle), ∑ i, γ i = 0 ∧
      ∀ x ∈ W.F.act ∪ W.F.sup, W.F.corr ψ y x = b.chr χ h (b.sig x) + γ x.1 := by
  have h1 := W.stage.valid.corr_comb_exact univ (θ' := fun j => Frame.iword W.φ W.p (b.a j))
    (z' := fun j => icomb W.δ W.p (b.a j)) hψ (fun j _ => Frame.icomb_lift W.stage.isLift _) h hh
  obtain ⟨χ, ⟨h2, γ, h3, h4⟩, -⟩ := exists_normal b.hxy W.stage.valid.letters b.hx b.hy h1
  refine ⟨⟨χ, h2⟩, γ, h3, fun x hx => ?_⟩
  have h5 := h4 x hx
  rw [Pi.sub_apply, Finset.sum_apply, sub_eq_iff_eq_add] at h5
  rw [h5, chr_apply, sig_fst]
  change χ x + γ x.1 + ∑ j, h j • b.θ j x = χ x + ∑ j, h j • b.θ j x + γ x.1
  abel

/-- The phase itself, up to the size of the lift. -/
theorem exists_read_near {ψ : Phase n} {y : Cell n → ℝ} (hψ : IsLift W.F.L W.F.C ψ y) (h : Fin b.d → ℤ)
    (hh : W.F.sect y = ∑ j, (h j : ℝ) • b.z j) {M : ℝ} (hM : 0 ≤ M) (hy : ∀ e ∈ W.F.C, |y e| ≤ M) :
    ∃ (χ : b.Γ) (γ : Fin 3 → UnitAddCircle), ∑ i, γ i = 0 ∧
      ∀ x ∈ W.F.act ∪ W.F.sup, ‖ψ x - b.chr χ h (b.sig x) - γ x.1‖ ≤ boundP W.g * M := by
  obtain ⟨χ, γ, h1, h2⟩ := b.exists_read hψ h hh
  refine ⟨χ, γ, h1, fun x hx => ?_⟩
  have h3 := W.stage.valid.corr_near hM hy hx ψ
  rw [h2 x hx, ← norm_neg] at h3
  convert h3 using 2
  abel

/-! ## Charges -/

theorem charge_nonneg (x : Letter n) : 0 ≤ b.charge x :=
  sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (b.t_pos j).le) (sum_nonneg fun _ _ => abs_nonneg _)

theorem charge_off {x : Letter n} (hx : ∀ e ∈ W.F.C, x ∉ latin W.F.L e) : b.charge x = 0 :=
  sum_eq_zero fun j _ => by rw [filter_false_of_mem hx, sum_empty, mul_zero]

/-- **The sum of the charges.** -/
theorem charge_sum : ∑ x, b.charge x ≤ 6 * n ^ᵣ (v + η) := by
  have h1 (j : Fin b.d) : ∑ x, (b.t j)⁻¹ * ∑ e ∈ W.F.C with x ∈ latin W.F.L e, |b.z j e| ≤ 3 * n ^ᵣ (v + η) := by
    rw [← mul_sum, ← swap W.F.C fun e _ => |b.z j e|]
    have h2 : ∑ e ∈ W.F.C, ∑ _x ∈ latin W.F.L e, |b.z j e| = 3 * norm₁ W.F.C (b.z j) := by
      rw [norm₁, mul_sum]
      exact sum_congr rfl fun e _ => by rw [sum_const, three, nsmul_eq_mul]; norm_num
    rw [h2, inv_mul_le_iff₀ (b.t_pos j)]
    have h3 := W.stage.sect_one (icomb W.δ W.p (b.a j))
    change norm₁ W.F.C (b.z j) ≤ _ * b.t j at h3
    linarith
  simp only [charge]
  rw [sum_comm]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (b.d : ℝ) ≤ 2 := by exact_mod_cast b.d_le
  nlinarith [W.stage.large.pos (v + η)]

/-- The maximum of a lift. -/
theorem z_le (j : Fin b.d) (e : Cell n) : |b.z j e| ≤ n ^ᵣ (-1 - s + 3 * η) * b.t j :=
  W.stage.sup W.before W.test W.kept W.holds _ e

/-- **The maximum of the charges.** -/
theorem charge_le (x : Letter n) : b.charge x ≤ 2 * n ^ᵣ (-s + 3 * η) := by
  have hL := W.stage.large
  have h1 (j : Fin b.d) : (b.t j)⁻¹ * ∑ e ∈ W.F.C with x ∈ latin W.F.L e, |b.z j e| ≤ n ^ᵣ (-s + 3 * η) := by
    rw [inv_mul_le_iff₀ (b.t_pos j)]
    have h2 : (#{e ∈ W.F.C | x ∈ latin W.F.L e} : ℝ) ≤ n := by
      have h3 : #{e ∈ W.F.C | x ∈ latin W.F.L e} ≤ #{e | x ∈ latin W.F.L e} :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      rw [card_star W.stage.valid.dense.square] at h3
      exact_mod_cast h3
    have h4 := b.t_pos j
    have h5 := hL.pos (-1 - s + 3 * η)
    calc _ ≤ ∑ e ∈ W.F.C with x ∈ latin W.F.L e, n ^ᵣ (-1 - s + 3 * η) * b.t j := sum_le_sum fun e _ => b.z_le j e
      _ ≤ n * (n ^ᵣ (-1 - s + 3 * η) * b.t j) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = n ^ᵣ 1 * n ^ᵣ (-1 - s + 3 * η) * b.t j := by rw [← hL.self]; ring
      _ = _ := by rw [hL.mul, mul_comm]; congr 2; ring
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (b.d : ℝ) ≤ 2 := by exact_mod_cast b.d_le
  nlinarith [hL.pos (-s + 3 * η)]

end Basis

end

end Duplex.Signature
