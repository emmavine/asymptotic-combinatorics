module

public import Mathlib

/-!
# The representations of a finite group, from the Wedderburn-Artin theorem

`ℂ[G] ≃ Π i, M_{d i}(ℂ)`; `ρ i g` is the matrix of `g`. Schur's relations, the regular character, the bound of the characters, and the
number of representations of dimension one. No unitary structure is used.
-/

@[expose] public section

namespace Groups.PG

open Finset Matrix

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- The matrix algebras of the group algebra. -/
structure Wed where
  N : ℕ
  d : Fin N → ℕ
  pos : ∀ i, 0 < d i
  φ : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) ℂ)

theorem exists_wed : Nonempty (Wed G) := by
  obtain ⟨N, d, h1, ⟨φ⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  exact ⟨⟨N, d, fun i => Nat.pos_of_ne_zero (h1 i).out, φ⟩⟩

namespace Wed

variable {G} (W : Wed G)

/-- The representation number `i`. -/
noncomputable def ρ (i : Fin W.N) (g : G) : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ := W.φ (MonoidAlgebra.single g 1) i

lemma ρ_mul (i : Fin W.N) (g h : G) : W.ρ i (g * h) = W.ρ i g * W.ρ i h := by
  unfold ρ
  rw [← Pi.mul_apply, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

lemma ρ_one (i : Fin W.N) : W.ρ i 1 = 1 := by
  unfold ρ
  rw [← MonoidAlgebra.one_def, map_one, Pi.one_apply]

/-- The matrices of the group elements span everything, simultaneously for all `i`. -/
lemma span (A : (i : Fin W.N) → Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) : ∃ c : G → ℂ, ∀ i, A i = ∑ g, c g • W.ρ i g := by
  refine ⟨fun g => (W.φ.symm A).coeff g, fun i => ?_⟩
  have h : W.φ.symm A = ∑ g, (W.φ.symm A).coeff g • MonoidAlgebra.single g (1 : ℂ) := by
    ext x
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have h2 := congrArg W.φ h
  rw [AlgEquiv.apply_symm_apply, map_sum] at h2
  have h3 := congrFun h2 i
  rw [Finset.sum_apply] at h3
  rw [h3]
  exact sum_congr rfl fun g _ => by rw [map_smul]; rfl

/-- An intertwining matrix. -/
lemma intertwine {i j : Fin W.N} {S : Matrix (Fin (W.d i)) (Fin (W.d j)) ℂ} (h : ∀ g, W.ρ i g * S = S * W.ρ j g)
    (A : (i : Fin W.N) → Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) : A i * S = S * A j := by
  obtain ⟨c, hc⟩ := W.span A
  rw [hc, hc, Matrix.sum_mul, Matrix.mul_sum]
  exact sum_congr rfl fun g _ => by rw [Matrix.smul_mul, Matrix.mul_smul, h]

lemma schur_ne {i j : Fin W.N} (hij : i ≠ j) {S : Matrix (Fin (W.d i)) (Fin (W.d j)) ℂ} (h : ∀ g, W.ρ i g * S = S * W.ρ j g) :
    S = 0 := by
  have := W.intertwine h (Pi.single i 1)
  rwa [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Matrix.one_mul, Matrix.mul_zero] at this

lemma schur_eq {i : Fin W.N} {S : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ} (h : ∀ g, W.ρ i g * S = S * W.ρ i g) :
    S = (S.trace / W.d i) • (1 : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) := by
  have h1 : ∀ M : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ, M * S = S * M := fun M => by
    have := W.intertwine h (Function.update 0 i M)
    rwa [Function.update_self] at this
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := S) fun a b _ => h1 _
  have d0 : (W.d i : ℂ) ≠ 0 := by exact_mod_cast (W.pos i).ne'
  rw [← hc]
  simp only [Matrix.scalar_apply, Matrix.trace_diagonal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ d0, Matrix.smul_one_eq_diagonal]

/-- The mean over the group. -/
lemma mean_inter (i j : Fin W.N) (M : Matrix (Fin (W.d i)) (Fin (W.d j)) ℂ) (g : G) :
    W.ρ i g * ∑ z, W.ρ i z * M * W.ρ j z⁻¹ = (∑ z, W.ρ i z * M * W.ρ j z⁻¹) * W.ρ j g := by
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft g) fun z => W.ρ i z * M * W.ρ j z⁻¹ * W.ρ j g]
  refine sum_congr rfl fun z _ => ?_
  rw [Equiv.coe_mulLeft, W.ρ_mul, _root_.mul_inv_rev, Matrix.mul_assoc _ _ (W.ρ j g), ← W.ρ_mul j (z⁻¹ * g⁻¹), inv_mul_cancel_right]
  simp only [Matrix.mul_assoc]

lemma mean_ne {i j : Fin W.N} (hij : i ≠ j) (M : Matrix (Fin (W.d i)) (Fin (W.d j)) ℂ) :
    ∑ z, W.ρ i z * M * W.ρ j z⁻¹ = 0 := W.schur_ne hij (W.mean_inter i j M)

lemma mean_eq (i : Fin W.N) (M : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) :
    ∑ z, W.ρ i z * M * W.ρ i z⁻¹ = (Fintype.card G / W.d i * M.trace) • (1 : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) := by
  rw [W.schur_eq (W.mean_inter i i M), Matrix.trace_sum]
  have : ∀ z, (W.ρ i z * M * W.ρ i z⁻¹).trace = M.trace := fun z => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← W.ρ_mul, inv_mul_cancel, W.ρ_one, Matrix.one_mul]
  rw [sum_congr rfl fun z _ => this z, sum_const, card_univ, nsmul_eq_mul]
  congr 1; ring

/-- A product of two traces as a sum of entries. -/
lemma trace_mul_trace {a b : ℕ} (X P : Matrix (Fin a) (Fin a) ℂ) (Y Q : Matrix (Fin b) (Fin b) ℂ) :
    (X * P).trace * (Y * Q).trace =
    ∑ s : Fin a, ∑ t : Fin b, (X * (P * (Matrix.single s t 1 : Matrix (Fin a) (Fin b) ℂ)) * Y * Q) s t := by
  rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have : X * (P * (Matrix.single s t 1 : Matrix (Fin a) (Fin b) ℂ)) * Y * Q = (X * P) * (Matrix.single s t 1 : Matrix (Fin a) (Fin b) ℂ) * (Y * Q) := by
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_apply, sum_eq_single t]
  · simp [Matrix.diag]
  · intro r _ hr
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hr, zero_mul]
  · exact fun h => absurd (mem_univ _) h

lemma sum_traces (i j : Fin W.N) (P : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (Q : Matrix (Fin (W.d j)) (Fin (W.d j)) ℂ) :
    ∑ z, (W.ρ i z * P).trace * (W.ρ j z⁻¹ * Q).trace =
      ∑ s : Fin (W.d i), ∑ t : Fin (W.d j),
        ((∑ z, W.ρ i z * (P * (Matrix.single s t 1 : Matrix (Fin (W.d i)) (Fin (W.d j)) ℂ)) * W.ρ j z⁻¹) * Q) s t := by
  rw [sum_congr rfl fun z _ => trace_mul_trace _ _ _ _, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Matrix.sum_mul, Matrix.sum_apply]

/-- **Schur's relations** for traces. -/
lemma traces_ne {i j : Fin W.N} (hij : i ≠ j) (P : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (Q : Matrix (Fin (W.d j)) (Fin (W.d j)) ℂ) :
    ∑ z, (W.ρ i z * P).trace * (W.ρ j z⁻¹ * Q).trace = 0 := by
  rw [W.sum_traces]
  exact sum_eq_zero fun s _ => sum_eq_zero fun t _ => by rw [W.mean_ne hij, Matrix.zero_mul, Matrix.zero_apply]

lemma traces_eq (i : Fin W.N) (P Q : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) :
    ∑ z, (W.ρ i z * P).trace * (W.ρ i z⁻¹ * Q).trace = Fintype.card G / W.d i * (P * Q).trace := by
  rw [W.sum_traces, sum_comm, Matrix.trace, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [W.mean_eq, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  have : (P * Matrix.single s t (1 : ℂ)).trace = P t s := by
    rw [Matrix.trace, sum_eq_single t]
    · simp [Matrix.diag]
    · intro r _ hr
      rw [Matrix.diag_apply, Matrix.mul_single_apply_of_ne _ _ _ _ _ hr]
    · exact fun h => absurd (mem_univ _) h
  rw [this]; ring

/-! ## The regular character -/

/-- The trace of the multiplication by `A` on the product of the matrix algebras. -/
lemma trace_pi (A : (i : Fin W.N) → Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ A) = ∑ i, W.d i * (A i).trace := by
  classical
  let B := Pi.basis fun i : Fin W.N => Matrix.stdBasis ℂ (Fin (W.d i)) (Fin (W.d i))
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  have : ∀ q p, (LinearMap.toMatrix B B (LinearMap.mulLeft ℂ A)).diag ⟨i, (p, q)⟩ = A i p p := by
    intro q p
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
      Pi.single_eq_same, Matrix.stdBasis_eq_single]
    simp [Matrix.stdBasis]
  rw [sum_congr rfl fun q _ => sum_congr rfl fun p _ => this q p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem regular (g : G) : ∑ i, (W.d i : ℂ) * (W.ρ i g).trace = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  have h1 := W.trace_pi (W.φ (MonoidAlgebra.single g 1))
  change _ = ∑ i, (W.d i : ℂ) * (W.ρ i g).trace at h1
  rw [← h1]
  have h2 : LinearMap.mulLeft ℂ (W.φ (MonoidAlgebra.single g 1)) =
      W.φ.toLinearEquiv.conj (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) := by
    refine LinearMap.ext fun A => ?_
    simp [LinearEquiv.conj_apply]
  rw [h2, LinearMap.trace_conj']
  let B : Module.Basis G ℂ (MonoidAlgebra ℂ G) := Module.Basis.ofRepr (MonoidAlgebra.coeffLinearEquiv ℂ)
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  have : ∀ h, (LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ)))).diag h = if g = 1 then 1 else 0 := by
    intro h
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hB : B h = MonoidAlgebra.single h 1 := rfl
    rw [hB]
    change ((MonoidAlgebra.single g (1 : ℂ)) * MonoidAlgebra.single h 1).coeff h = _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp
  rw [sum_congr rfl fun h _ => this h, sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> simp

/-- The sum of the squares of the dimensions. -/
lemma sum_sq : ∑ i, (W.d i : ℝ) ^ 2 = Fintype.card G := by
  have h := W.regular 1
  rw [if_pos rfl] at h
  have : ∀ i, (W.d i : ℂ) * (W.ρ i 1).trace = ((W.d i : ℝ) ^ 2 : ℝ) := fun i => by
    rw [W.ρ_one, Matrix.trace_one, Fintype.card_fin]; push_cast; ring
  rw [sum_congr rfl fun i _ => this i] at h
  exact_mod_cast h

/-! ## The bound of the characters -/

lemma norm_char (i : Fin W.N) (g : G) : ‖(W.ρ i g).trace‖ ≤ W.d i := by
  have hp : W.ρ i g ^ Fintype.card G = 1 := by
    have : ∀ k : ℕ, W.ρ i g ^ k = W.ρ i (g ^ k) := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, W.ρ_one]
      | succ k ih => rw [pow_succ, pow_succ, W.ρ_mul, ih]
    rw [this, pow_card_eq_one, W.ρ_one]
  have : Nonempty (Fin (W.d i)) := ⟨⟨0, W.pos i⟩⟩
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have h1 : ∀ x ∈ (W.ρ i g).charpoly.roots, ‖x‖ = 1 := by
    intro x hx
    have h2 : x ∈ spectrum ℂ (W.ρ i g) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx)
    have h3 := spectrum.pow_mem_pow (W.ρ i g) (Fintype.card G) h2
    rw [hp, spectrum.one_eq, Set.mem_singleton_iff] at h3
    exact Complex.norm_eq_one_of_pow_eq_one h3 Fintype.card_ne_zero
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  have := Polynomial.card_roots' (W.ρ i g).charpoly
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  exact_mod_cast this

/-! ## The representations of dimension one -/

lemma trace_mul_one {i : Fin W.N} (h : W.d i = 1) (A B : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) :
    (A * B).trace = A.trace * B.trace := by
  have : Unique (Fin (W.d i)) := by rw [h]; infer_instance
  simp [Matrix.trace, Matrix.mul_apply]

/-- A character of degree one is trivial on the commutator subgroup. -/
lemma char_one {i : Fin W.N} (h : W.d i = 1) {g : G} (hg : g ∈ commutator G) : (W.ρ i g).trace = 1 := by
  let f : G →* ℂ := ⟨⟨fun g => (W.ρ i g).trace, by rw [W.ρ_one, Matrix.trace_one, Fintype.card_fin, h, Nat.cast_one]⟩,
    fun a b => by dsimp only; rw [W.ρ_mul, W.trace_mul_one h]⟩
  have h1 : f.toHomUnits g = 1 := MonoidHom.mem_ker.1 (Group.Abelianization.commutator_le_ker f.toHomUnits hg)
  have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
  exact h2

open scoped Classical in
/-- The mean of a representation of dimension at least two on the commutator subgroup. -/
lemma char_derived {i : Fin W.N} (h : W.d i ≠ 1) : ∑ g ∈ univ.filter (fun g : G => g ∈ commutator G), (W.ρ i g).trace = 0 := by
  set D := univ.filter fun g : G => g ∈ commutator G with hD
  set S := ∑ g ∈ D, W.ρ i g with hS
  have hc : ∀ g, W.ρ i g * S = S * W.ρ i g := by
    intro g
    rw [hS, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_nbij' (fun x => g * x * g⁻¹) (fun x => g⁻¹ * x * g) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := (mem_filter.1 hx).2
      exact mem_filter.2 ⟨mem_univ _, (inferInstance : (commutator G).Normal).conj_mem x this g⟩
    · intro x hx
      have := (mem_filter.1 hx).2
      exact mem_filter.2 ⟨mem_univ _, by simpa using (inferInstance : (commutator G).Normal).conj_mem x this g⁻¹⟩
    · intro x _; group
    · intro x _; group
    · intro x _
      rw [← W.ρ_mul, ← W.ρ_mul, inv_mul_cancel_right]
  have hs := W.schur_eq hc
  rw [← Matrix.trace_sum, ← hS]
  by_contra h0
  have d0 : (W.d i : ℂ) ≠ 0 := by exact_mod_cast (W.pos i).ne'
  -- the commutator subgroup acts trivially
  have triv : ∀ x : G, x ∈ commutator G → W.ρ i x = 1 := by
    intro x hx
    have h1 : S * W.ρ i x = S := by
      rw [hS, Matrix.sum_mul]
      refine sum_nbij' (fun y => y * x) (fun y => y * x⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        have := (mem_filter.1 hy).2
        exact mem_filter.2 ⟨mem_univ _, mul_mem this hx⟩
      · intro y hy
        have := (mem_filter.1 hy).2
        exact mem_filter.2 ⟨mem_univ _, mul_mem this (inv_mem hx)⟩
      · intro y _; group
      · intro y _; group
      · intro y _; rw [W.ρ_mul]
    rw [hs, Matrix.smul_mul, Matrix.one_mul] at h1
    exact smul_right_injective _ (div_ne_zero h0 d0) h1
  have com : ∀ a b, W.ρ i a * W.ρ i b = W.ρ i b * W.ρ i a := by
    intro a b
    have h1 := triv (a * b * (b * a)⁻¹) (by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
        mul_comm (Group.Abelianization.of b), mul_inv_cancel])
    have h2 : W.ρ i (a * b) = W.ρ i (a * b * (b * a)⁻¹) * W.ρ i (b * a) := by rw [← W.ρ_mul, inv_mul_cancel_right]
    rw [← W.ρ_mul, ← W.ρ_mul, h2, h1, Matrix.one_mul]
  have com2 : ∀ (g : G) (M : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ), M * W.ρ i g = W.ρ i g * M := by
    intro g M
    have := W.intertwine (fun a => com a g) (Function.update 0 i M)
    rwa [Function.update_self] at this
  have com3 : ∀ A M : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ, A * M = M * A := by
    intro A M
    have := W.intertwine (S := M) (fun a => (com2 a M).symm) (Function.update 0 i A)
    rwa [Function.update_self] at this
  have d2 : 1 < W.d i := by have := W.pos i; omega
  have := com3 (Matrix.single ⟨0, W.pos i⟩ ⟨1, d2⟩ 1) (Matrix.single ⟨1, d2⟩ ⟨0, W.pos i⟩ 1)
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at this
  have h1 := congrFun (congrFun this ⟨0, W.pos i⟩) ⟨0, W.pos i⟩
  simp [Matrix.single_apply] at h1

open scoped Classical in
/-- The number of representations of dimension one. -/
theorem card_one : (univ.filter fun i => W.d i = 1).card * (univ.filter fun g : G => g ∈ commutator G).card = Fintype.card G := by
  set D := univ.filter fun g : G => g ∈ commutator G with hD
  have h1 : ∑ g ∈ D, ∑ i, (W.d i : ℂ) * (W.ρ i g).trace = Fintype.card G := by
    rw [sum_congr rfl fun g _ => W.regular g, sum_ite_eq' D 1, if_pos (mem_filter.2 ⟨mem_univ _, one_mem _⟩)]
  rw [sum_comm] at h1
  have h2 : ∀ i, ∑ g ∈ D, (W.d i : ℂ) * (W.ρ i g).trace = if W.d i = 1 then (D.card : ℂ) else 0 := by
    intro i
    rw [← Finset.mul_sum]
    split_ifs with h
    · rw [sum_congr rfl fun g hg => W.char_one h (mem_filter.1 hg).2, h, sum_const, nsmul_eq_mul, mul_one, Nat.cast_one, one_mul]
    · rw [W.char_derived h, mul_zero]
  rw [sum_congr rfl fun i _ => h2 i, ← sum_filter, sum_const, nsmul_eq_mul] at h1
  exact_mod_cast h1

end Wed

end Groups.PG
