module

public import Mathlib

/-!
# An equivariant kernel is small on the complement of the invariant functions

`Perm U` acts on the finite sets `Y` and `Z`, `k : Y → Z → ℝ` is invariant. Suppose that every `z : Z` is fixed by a
transposition whose two points avoid any two given points. If `f` is orthogonal to the invariant functions, then
`(h - 1) ∑_y (∑_z k y z f z)² ≤ (∑ k²) (∑ f²)` for `2h ≤ |U|`. No representation theory: an extremal function is made
antisymmetric for one transposition and symmetric for another one, and is then moved around by permutations.
-/

@[expose] public section

namespace CircularSchedules.Mult
open Finset Equiv

variable {U Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype Y] [Fintype Z] [MulAction (Perm U) Y] [MulAction (Perm U) Z]

/-- Scalar product. -/
def ip (f g : Z → ℝ) : ℝ := ∑ z, f z * g z

/-- The quadratic form of the kernel. -/
def q (k : Y → Z → ℝ) (f : Z → ℝ) : ℝ := ∑ y, (∑ z, k y z * f z) ^ 2

/-- Translation of a function. -/
def act (g : Perm U) (f : Z → ℝ) : Z → ℝ := fun z => f (g⁻¹ • z)

variable (U) in
/-- Orthogonal to the invariant functions. -/
def Orth (f : Z → ℝ) : Prop := ∀ φ : Z → ℝ, (∀ (g : Perm U) z, φ (g • z) = φ z) → ip φ f = 0

lemma act_mul (g h : Perm U) (f : Z → ℝ) : act (g * h) f = act g (act h f) := by
  funext z; simp [act, mul_smul]

lemma act_one (f : Z → ℝ) : act (1 : Perm U) f = f := by funext z; simp [act]

lemma act_add (g : Perm U) (f f' : Z → ℝ) : act g (f + f') = act g f + act g f' := rfl
lemma act_sub (g : Perm U) (f f' : Z → ℝ) : act g (f - f') = act g f - act g f' := rfl
lemma act_smul (g : Perm U) (r : ℝ) (f : Z → ℝ) : act g (r • f) = r • act g f := rfl

lemma ip_act (g : Perm U) (f f' : Z → ℝ) : ip (act g f) (act g f') = ip f f' :=
  Equiv.sum_comp (MulAction.toPerm g⁻¹) fun z => f z * f' z

lemma ip_comm (f g : Z → ℝ) : ip f g = ip g f := sum_congr rfl fun _ _ => mul_comm _ _
lemma ip_add (f g h : Z → ℝ) : ip f (g + h) = ip f g + ip f h := by simp [ip, mul_add, sum_add_distrib]
lemma ip_sub (f g h : Z → ℝ) : ip f (g - h) = ip f g - ip f h := by simp [ip, mul_sub, sum_sub_distrib]
lemma ip_smul (r : ℝ) (f g : Z → ℝ) : ip f (r • g) = r * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma ip_self_nonneg (f : Z → ℝ) : 0 ≤ ip f f := sum_nonneg fun _ _ => mul_self_nonneg _
lemma ip_self_pos {f : Z → ℝ} (h : f ≠ 0) : 0 < ip f f := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨z, mem_univ _, mul_self_pos.2 hz⟩

variable {k : Y → Z → ℝ}

lemma q_act (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z) (g : Perm U) (f : Z → ℝ) : q k (act g f) = q k f := by
  unfold q
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  exact sum_congr rfl fun z _ => by simp [act, hk]

lemma q_par (f g : Z → ℝ) : q k (f + g) + q k (f - g) = 2 * q k f + 2 * q k g := by
  unfold q
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have h1 : ∑ z, k y z * (f + g) z = (∑ z, k y z * f z) + ∑ z, k y z * g z := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp [mul_add]
  have h2 : ∑ z, k y z * (f - g) z = (∑ z, k y z * f z) - ∑ z, k y z * g z := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by simp [mul_sub]
  rw [h1, h2]; ring

lemma ip_par (f g : Z → ℝ) : ip (f + g) (f + g) + ip (f - g) (f - g) = 2 * ip f f + 2 * ip g g := by
  unfold ip
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma orth_add {f g : Z → ℝ} (hf : Orth U f) (hg : Orth U g) : Orth U (f + g) := fun φ h => by
  rw [ip_add, hf φ h, hg φ h, add_zero]
lemma orth_sub {f g : Z → ℝ} (hf : Orth U f) (hg : Orth U g) : Orth U (f - g) := fun φ h => by
  rw [ip_sub, hf φ h, hg φ h, sub_zero]
lemma orth_act {f : Z → ℝ} (hf : Orth U f) (g : Perm U) : Orth U (act g f) := fun φ h => by
  have : φ = act g φ := by funext z; simp [act, h]
  rw [this, ip_act]; exact hf φ h

/-- Extremal functions. -/
structure Good (k : Y → Z → ℝ) (m : ℝ) (f : Z → ℝ) : Prop where
  orth : Orth U f
  eq : q k f = m * ip f f

variable {m : ℝ}

lemma good_pair (hm : ∀ f, Orth U f → q k f ≤ m * ip f f) {f g : Z → ℝ} (hf : Good (U := U) k m f) (hg : Good (U := U) k m g) :
    Good (U := U) k m (f + g) ∧ Good (U := U) k m (f - g) := by
  have h1 := hm _ (orth_add hf.orth hg.orth)
  have h2 := hm _ (orth_sub hf.orth hg.orth)
  have h3 := q_par (k := k) f g
  have h4 := ip_par f g
  have h5 : m * ip (f + g) (f + g) + m * ip (f - g) (f - g) = 2 * (m * ip f f) + 2 * (m * ip g g) := by
    rw [← mul_add, h4]; ring
  rw [hf.eq, hg.eq] at h3
  exact ⟨⟨orth_add hf.orth hg.orth, by linarith⟩, ⟨orth_sub hf.orth hg.orth, by linarith⟩⟩

lemma good_act (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z) {f : Z → ℝ} (hf : Good (U := U) k m f) (g : Perm U) :
    Good (U := U) k m (act g f) := ⟨orth_act hf.orth g, by rw [q_act hk, ip_act, hf.eq]⟩

/-- An extremal function exists. -/
lemma exists_extremal {f : Z → ℝ} (hf : Orth U f) (h0 : f ≠ 0) :
    ∃ m : ℝ, (∀ g : Z → ℝ, Orth U g → q k g ≤ m * ip g g) ∧ ∃ g : Z → ℝ, g ≠ 0 ∧ Good (U := U) k m g := by
  let K : Set (Z → ℝ) := {g | ip g g = 1 ∧ Orth U g}
  have cip : ∀ φ : Z → ℝ, Continuous fun g : Z → ℝ => ip φ g := fun φ => by unfold ip; fun_prop
  have cips : Continuous fun g : Z → ℝ => ip g g := by unfold ip; fun_prop
  have hcl : IsClosed K := by
    refine IsClosed.inter (s₁ := {g : Z → ℝ | ip g g = 1}) (s₂ := {g : Z → ℝ | Orth U g}) (isClosed_eq cips continuous_const) ?_
    have : {g : Z → ℝ | Orth U g} = ⋂ φ : {φ : Z → ℝ // ∀ (g : Perm U) z, φ (g • z) = φ z}, {g | ip φ.1 g = 0} := by
      ext g; simp [Orth]
    change IsClosed {g : Z → ℝ | Orth U g}
    rw [this]
    exact isClosed_iInter fun φ => isClosed_eq (cip _) continuous_const
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun _ : Z => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hcl ?_
    rintro g ⟨h1, -⟩ z -
    have : g z * g z ≤ 1 := by
      rw [← h1]; exact single_le_sum (f := fun z => g z * g z) (fun z _ => mul_self_nonneg (g z)) (mem_univ z)
    exact abs_le.1 (by nlinarith [abs_mul_abs_self (g z), abs_nonneg (g z)])
  have scale : ∀ g : Z → ℝ, Orth U g → g ≠ 0 → (Real.sqrt (ip g g))⁻¹ • g ∈ K := by
    intro g hg h
    have p := ip_self_pos h
    refine ⟨?_, fun φ hφ => by rw [ip_smul, hg φ hφ, mul_zero]⟩
    rw [ip_smul, ip_comm (_ • g) g, ip_smul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
  have qs : ∀ (r : ℝ) (g : Z → ℝ), q k (r • g) = r ^ 2 * q k g := by
    intro r g
    unfold q
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_pow, mul_sum]
    congr 1
    exact sum_congr rfl fun z _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have cq : Continuous fun g : Z → ℝ => q k g := by unfold q; fun_prop
  obtain ⟨g, hg, hmax⟩ := hK.exists_isMaxOn ⟨_, scale f hf h0⟩ cq.continuousOn
  refine ⟨q k g, fun g' hg' => ?_, g, ?_, ⟨hg.2, by rw [hg.1, mul_one]⟩⟩
  · by_cases h : g' = 0
    · subst h; simp [q, ip]
    · have p := ip_self_pos h
      have := hmax (scale g' hg' h)
      simp only [Set.mem_setOf_eq] at this
      rw [qs, inv_pow, Real.sq_sqrt p.le, inv_mul_le_iff₀ p] at this
      linarith
  · rintro rfl
    have := hg.1
    simp [ip] at this

/-- Bessel's inequality for an orthogonal family of functions of the same norm. -/
lemma bessel {A : Type*} (s : Finset A) (φ : A → Z → ℝ) {ν : ℝ} (hν : 0 < ν) (h1 : ∀ a ∈ s, ip (φ a) (φ a) = ν)
    (h2 : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ip (φ a) (φ b) = 0) : ∑ a ∈ s, q k (φ a) ≤ ν * ∑ y, ∑ z, k y z ^ 2 := by
  classical
  unfold q
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  set r : Z → ℝ := k y
  change ∑ a ∈ s, ip r (φ a) ^ 2 ≤ _
  set w : Z → ℝ := ∑ a ∈ s, (ip r (φ a) / ν) • φ a with hw
  have ipsum : ∀ u : Z → ℝ, ip u w = ∑ a ∈ s, ip r (φ a) / ν * ip u (φ a) := by
    intro u
    unfold ip
    simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by unfold ip; ring
  have hrw : ip r w = (∑ a ∈ s, ip r (φ a) ^ 2) / ν := by
    rw [ipsum, sum_div]; exact sum_congr rfl fun a _ => by ring
  have hww : ip w w = (∑ a ∈ s, ip r (φ a) ^ 2) / ν := by
    rw [ipsum, sum_div]
    refine sum_congr rfl fun a ha => ?_
    have : ip w (φ a) = ip r (φ a) := by
      rw [ip_comm, ipsum, sum_eq_single a]
      · rw [h1 a ha]; field_simp
      · intro b hb hba; rw [h2 a ha b hb hba.symm, mul_zero]
      · exact fun h => absurd ha h
    rw [this]; ring
  have h3 := ip_self_nonneg (r - w)
  rw [ip_sub, ip_comm (r - w) r, ip_sub, ip_comm (r - w) w, ip_sub, ip_comm w r, hrw, hww] at h3
  have h4 : (∑ a ∈ s, ip r (φ a) ^ 2) / ν ≤ ip r r := by linarith
  rw [div_le_iff₀ hν] at h4
  calc _ ≤ ip r r * ν := h4
    _ = ν * ∑ z, k y z ^ 2 := by rw [mul_comm]; congr 1; exact sum_congr rfl fun _ _ => by ring

end CircularSchedules.Mult
