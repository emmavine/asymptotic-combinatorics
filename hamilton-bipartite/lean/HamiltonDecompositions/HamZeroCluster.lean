module

public import OneFactorizations.ClusterExpansion.Cluster

/-!
# The cluster estimate with a determinant

Two sites `s0 v`, `s1 v` for every vertex `v`. `F_W(T, k) = Σ_{S ⊆ T} det K_S · G_W(T, S, k)`, where the vertex
functions are `u ⊗ u` on `T ∖ S`, `u ⊗ u - h ⊗ h` on `S`, and monomials `ξ^{k}` outside `T`. The determinant is
expanded along the vertex under study (bordered determinants), which gives a recursion on open paths. Only the
covariance of the sites is interpolated.
-/

@[expose] public section

namespace HamiltonDecompositions.HamZero

open Finset Matrix
open OneFactorizations.ClusterExpansion (haf E Adm der der2 Adm_der2 Adm_single Bd Ws Bd_Ws Ws_symm
  Ws_one E_split E_summable E_deriv Good Setup wt beta beta_nonneg beta_succ beta_zero haf_bound haf_factor
  haf_congr haf_zero rst norm_term_le summable_pi_prod)
open scoped Classical

noncomputable section

/-! ## Bordered determinants -/

/-- The expansion of a bordered determinant. -/
theorem det_bordered {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (c r : ι → ℂ) (d : ℂ)
    (M : Matrix (Option ι) (Option ι) ℂ) (h00 : M none none = d) (h0 : ∀ j, M none (some j) = r j)
    (h1 : ∀ i, M (some i) none = c i) (h2 : ∀ i j, M (some i) (some j) = A i j) :
    M.det = d * A.det - ∑ x, r x * (A.updateCol x c).det := by
  -- a matrix whose first row is a unit vector
  have key : ∀ (N : Matrix (Option ι) (Option ι) ℂ) (B : Matrix ι ι ℂ), N none none = 1 →
      (∀ j, N none (some j) = 0) → (∀ i j, N (some i) (some j) = B i j) → N.det = B.det := by
    intro N B n0 n1 n2
    set e : Unit ⊕ ι ≃ Option ι :=
      (Equiv.sumComm Unit ι).trans (Equiv.optionEquivSumPUnit ι).symm with he
    have hl : ∀ u : Unit, e (Sum.inl u) = none := fun _ => rfl
    have hr : ∀ i : ι, e (Sum.inr i) = some i := fun _ => rfl
    have hb : N.submatrix e e =
        fromBlocks (1 : Matrix Unit Unit ℂ) 0 (Matrix.of fun i _ => N (some i) none) B := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [hl, n0]
      · simp [hl, hr, n1]
      · simp [hl, hr]
      · simp [hr, n2]
    rw [← det_submatrix_equiv_self e N, hb, det_fromBlocks_zero₁₂, det_one, one_mul]
  have hrow : M none = d • (Pi.single none 1 : Option ι → ℂ) + ∑ x, r x • Pi.single (some x) 1 := by
    funext j
    rcases j with _ | j
    · simp [h00]
    · simp [h0, Finset.sum_apply, Pi.single_apply]
  have hM : M = M.updateRow none (d • (Pi.single none 1 : Option ι → ℂ) + ∑ x, r x • Pi.single (some x) 1) := by
    rw [← hrow, updateRow_eq_self]
  have hsum : ∀ (s : Finset ι),
      (M.updateRow none (d • (Pi.single none 1 : Option ι → ℂ) + ∑ x ∈ s, r x • Pi.single (some x) 1)).det =
        d * (M.updateRow none (Pi.single none 1)).det +
          ∑ x ∈ s, r x * (M.updateRow none (Pi.single (some x) 1)).det := by
    intro s
    induction s using Finset.induction with
    | empty => rw [sum_empty, sum_empty, add_zero, add_zero, det_updateRow_smul]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, add_left_comm, det_updateRow_add, det_updateRow_smul, ih]
      ring
  have e1 : (M.updateRow none (Pi.single none 1)).det = A.det := by
    refine key _ A ?_ (fun j => ?_) fun i j => ?_
    · simp
    · simp
    · rw [updateRow_ne (by simp), h2]
  have e2 : ∀ x, (M.updateRow none (Pi.single (some x) 1)).det = -(A.updateCol x c).det := by
    intro x
    set N := M.updateRow none (Pi.single (some x) 1) with hN
    have hswap := det_permute' (Equiv.swap none (some x)) N
    rw [Equiv.Perm.sign_swap (by simp)] at hswap
    have : (N.submatrix id (Equiv.swap none (some x))).det = (A.updateCol x c).det := by
      refine key _ _ ?_ (fun j => ?_) fun i j => ?_
      · simp [hN]
      · rw [submatrix_apply, id, hN, updateRow_self]
        by_cases hj : j = x
        · subst hj; rw [Equiv.swap_apply_right]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hj),
            Pi.single_eq_of_ne (by simpa using hj)]
      · rw [submatrix_apply, id, hN, updateRow_ne (by simp)]
        by_cases hj : j = x
        · subst hj; rw [Equiv.swap_apply_right, h1, updateCol_self]
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hj), h2, updateCol_ne hj]
    rw [this] at hswap
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hswap
    rw [hswap, neg_neg]
  conv_lhs => rw [hM]
  rw [hsum, e1]
  simp only [e2, mul_neg, sum_neg_distrib, ← sub_eq_add_neg]

variable {N : ℕ}

/-- `det K_S`. -/
def dK (K : Fin N → Fin N → ℂ) (S : Finset (Fin N)) : ℂ := (Matrix.of fun i j : S => K i.1 j.1).det

/-- `det K_S` with the column `w` replaced by `c`. -/
def Cw (K : Fin N → Fin N → ℂ) (S : Finset (Fin N)) (w : Fin N) (c : Fin N → ℂ) : ℂ :=
  (Matrix.of fun i j : S => if j.1 = w then c i.1 else K i.1 j.1).det

lemma dK_empty (K : Fin N → Fin N → ℂ) : dK K ∅ = 1 := det_isEmpty

lemma dK_eq_Cw (K : Fin N → Fin N → ℂ) (S : Finset (Fin N)) (a : Fin N) :
    dK K S = Cw K S a fun i => K i a := by
  unfold dK Cw
  congr 1
  ext i j
  simp only [of_apply]
  split_ifs with h
  · rw [h]
  · rfl

lemma Cw_rec (K : Fin N → Fin N → ℂ) {S : Finset (Fin N)} {w : Fin N} (hw : w ∉ S) (c : Fin N → ℂ) :
    Cw K (insert w S) w c = c w * dK K S - ∑ x ∈ S, K w x * Cw K S x c := by
  set e : Option S ≃ (insert w S : Finset (Fin N)) := (subtypeInsertEquivOption hw).symm with he
  have h0 : (e none).1 = w := rfl
  have h1 : ∀ i : S, (e (some i)).1 = i.1 := fun _ => rfl
  have hne : ∀ i : S, i.1 ≠ w := fun i h => hw (h ▸ i.2)
  unfold Cw
  rw [← det_submatrix_equiv_self e]
  rw [det_bordered (Matrix.of fun i j : S => K i.1 j.1) (fun i => c i.1) (fun j => K w j.1) (c w)]
  · change c w * dK K S - _ = _
    congr 1
    rw [← sum_coe_sort S]
    refine sum_congr rfl fun x _ => ?_
    congr 2
    ext i j
    rw [updateCol_apply]
    simp only [of_apply, Subtype.ext_iff]
  · simp [h0]
  · intro j
    simp [h0, h1, hne]
  · intro i
    simp [h0, h1]
  · intro i j
    simp [h1, hne]

/-- The sum over the sets which contain `w`, expanded along `w`. -/
lemma sum_Cw_insert (K : Fin N → Fin N → ℂ) {T : Finset (Fin N)} {w : Fin N} (hw : w ∉ T) (c : Fin N → ℂ)
    (g : Finset (Fin N) → ℂ) :
    ∑ S ∈ T.powerset, Cw K (insert w S) w c * g S =
      c w * (∑ S ∈ T.powerset, dK K S * g S) -
        ∑ x ∈ T, K w x * ∑ S ∈ T.powerset.filter (fun S => x ∈ S), Cw K S x c * g S := by
  have h : ∀ S ∈ T.powerset, Cw K (insert w S) w c * g S =
      c w * (dK K S * g S) - ∑ x ∈ T, if x ∈ S then K w x * (Cw K S x c * g S) else 0 := by
    intro S hS
    have hS' := mem_powerset.1 hS
    rw [Cw_rec K (fun h => hw (hS' h)), sub_mul, sum_mul, sum_ite_mem, inter_eq_right.2 hS', mul_assoc]
    congr 1
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, sum_filter]

/-! ## The sites -/

def s0 (v : Fin N) : Fin (N + N) := Fin.castAdd N v
def s1 (v : Fin N) : Fin (N + N) := Fin.natAdd N v
def vtx : Fin (N + N) → Fin N := Fin.addCases id id

@[simp] lemma vtx_s0 (v : Fin N) : vtx (s0 v) = v := by simp [vtx, s0]
@[simp] lemma vtx_s1 (v : Fin N) : vtx (s1 v) = v := by
  unfold vtx s1
  rw [Fin.addCases_right]
  rfl

lemma s0_ne_s1 (v w : Fin N) : s0 v ≠ s1 w := by
  intro h
  have := congrArg Fin.val h
  simp [s0, s1] at this
  omega

lemma s1_ne_s0 (v w : Fin N) : s1 v ≠ s0 w := fun h => s0_ne_s1 w v h.symm

lemma s0_inj : Function.Injective (s0 : Fin N → Fin (N + N)) := Fin.castAdd_injective _ _
lemma s1_inj : Function.Injective (s1 : Fin N → Fin (N + N)) := Fin.natAdd_injective _ _

lemma site_cases (a : Fin (N + N)) : a = s0 (vtx a) ∨ a = s1 (vtx a) := by
  refine Fin.addCases (fun i => Or.inl ?_) (fun i => Or.inr ?_) a
  · change s0 i = s0 (vtx (s0 i)); rw [vtx_s0]
  · change s1 i = s1 (vtx (s1 i)); rw [vtx_s1]

/-- The sites of the vertices of `T`. -/
def Ts (T : Finset (Fin N)) : Finset (Fin (N + N)) := univ.filter fun a => vtx a ∈ T

lemma mem_Ts {T : Finset (Fin N)} {a : Fin (N + N)} : a ∈ Ts T ↔ vtx a ∈ T := by simp [Ts]

/-- The values `p` at the two sites of `v`. -/
def mark {α : Type*} (k : Fin (N + N) → α) (v : Fin N) (p0 p1 : α) : Fin (N + N) → α :=
  Function.update (Function.update k (s0 v) p0) (s1 v) p1

section mk

variable {α : Type*} (k : Fin (N + N) → α) (v : Fin N) (p0 p1 : α)

lemma mark_s0 : mark k v p0 p1 (s0 v) = p0 := by
  rw [mark, Function.update_of_ne (s0_ne_s1 _ _), Function.update_self]

lemma mark_s1 : mark k v p0 p1 (s1 v) = p1 := by rw [mark, Function.update_self]

lemma mark_of_ne {a : Fin (N + N)} (h : vtx a ≠ v) : mark k v p0 p1 a = k a := by
  rw [mark, Function.update_of_ne, Function.update_of_ne]
  · rintro rfl; exact h (vtx_s0 v)
  · rintro rfl; exact h (vtx_s1 v)

lemma mark_self : mark k v (k (s0 v)) (k (s1 v)) = k := by
  rw [mark, Function.update_eq_self, Function.update_eq_self]

end mk

/-- The site functions: `h` on the sites of `R`, `u` on the other sites of `T`, monomials outside. -/
def phiH (u h : ℕ → ℂ) (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) : Fin (N + N) → ℕ → ℂ :=
  fun a => if vtx a ∈ R then h else if vtx a ∈ T then u else Pi.single (k a) 1

/-- Removing the vertex `v` from `T`, its two sites become marked. -/
lemma phiH_erase (u h : ℕ → ℂ) (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) {v : Fin N} (hv : v ∉ R)
    (p0 p1 : ℕ) :
    mark (phiH u h T R k) v (Pi.single p0 1) (Pi.single p1 1) = phiH u h (T.erase v) R (mark k v p0 p1) := by
  funext a
  by_cases ha : vtx a = v
  · rcases site_cases a with h' | h'
    · have e : a = s0 v := by rw [h', ha]
      subst e
      rw [mark_s0]; simp [phiH, hv, mark_s0]
    · have e : a = s1 v := by rw [h', ha]
      subst e
      rw [mark_s1]; simp [phiH, hv, mark_s1]
  · rw [mark_of_ne _ _ _ _ ha]
    simp only [phiH, mem_erase, mark_of_ne _ _ _ _ ha, ha, ne_eq, not_false_eq_true, true_and]

lemma mark_phiH_insert (u h : ℕ → ℂ) (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) (v : Fin N)
    (a0 a1 : ℕ → ℂ) :
    mark (phiH u h T (insert v R) k) v a0 a1 = mark (phiH u h T R k) v a0 a1 := by
  funext a
  by_cases ha : vtx a = v
  · rcases site_cases a with h' | h'
    · have e : a = s0 v := by rw [h', ha]
      subst e
      rw [mark_s0, mark_s0]
    · have e : a = s1 v := by rw [h', ha]
      subst e
      rw [mark_s1, mark_s1]
  · simp only [mark_of_ne _ _ _ _ ha, phiH, mem_insert, ha, false_or]

lemma mark_phiH_self (u h : ℕ → ℂ) (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) {v : Fin N} (hv : v ∈ T)
    (f : ℕ → ℂ) (hf : f = if v ∈ R then h else u) : mark (phiH u h T R k) v f f = phiH u h T R k := by
  funext a
  by_cases ha : vtx a = v
  · have e : phiH u h T R k a = f := by
      rw [hf]; unfold phiH; rw [ha, if_pos hv]
    rw [e]
    rcases site_cases a with h' | h'
    · have e' : a = s0 v := by rw [h', ha]
      rw [e', mark_s0]
    · have e' : a = s1 v := by rw [h', ha]
      rw [e', mark_s1]
  · rw [mark_of_ne _ _ _ _ ha]

/-! ## The expansion at two sites -/

section Sites

variable {M : ℕ} {W : Fin M → Fin M → ℂ} {δ ρ : ℝ}

lemma norm_E_le (hδ : 0 < δ) (hW : Bd W δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (ψ : Fin M → ℕ → ℂ)
    (hψ : ∀ a, Adm ρ (ψ a)) : ‖E W ψ‖ ≤ ∏ x, ∑' m, ‖ψ x m‖ * beta ρ m := by
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  have h1 := summable_pi_prod (fun x i => ‖ψ x i‖ * beta ρ i)
    (fun _ _ => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) hψ
  refine (tsum_of_norm_bounded h1.hasSum fun n => norm_term_le hδ hW hρ _ n).trans ?_
  refine Real.tsum_le_of_sum_le (fun n => prod_nonneg fun x _ => mul_nonneg (norm_nonneg _)
    (beta_nonneg hρ0 _)) fun s => ?_
  set g : Fin M → ℕ → ℝ := fun x i => ‖ψ x i‖ * beta ρ i with hg
  have hg0 : ∀ x i, 0 ≤ g x i := fun x i => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)
  set t : Fin M → Finset ℕ := fun x => s.image fun n => n x with ht
  have hsub : s ⊆ Fintype.piFinset t := fun n hn =>
    Fintype.mem_piFinset.2 fun x => mem_image_of_mem _ hn
  refine (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => prod_nonneg fun x _ => hg0 x _).trans ?_
  rw [← prod_univ_sum t g]
  exact prod_le_prod₀ (fun x _ => sum_nonneg fun i _ => hg0 x i) fun x _ =>
    (hψ x).sum_le_tsum _ fun i _ => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)

/-- The expansion at two sites. -/
lemma split2 (hδ : 0 < δ) (hW : Bd W δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (φ : Fin M → ℕ → ℂ)
    {a b : Fin M} (hab : a ≠ b) (hφ : ∀ x, Adm ρ (φ x)) (f g : ℕ → ℂ) (hf : Adm ρ f) (hg : Adm ρ g) :
    E W (Function.update (Function.update φ a f) b g) =
        ∑' p : ℕ × ℕ, f p.1 * g p.2 *
          E W (Function.update (Function.update φ a (Pi.single p.1 1)) b (Pi.single p.2 1)) ∧
      Summable fun p : ℕ × ℕ => f p.1 * g p.2 *
          E W (Function.update (Function.update φ a (Pi.single p.1 1)) b (Pi.single p.2 1)) := by
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  set Φ : ℕ → ℕ → ℂ := fun i j =>
    E W (Function.update (Function.update φ a (Pi.single i 1)) b (Pi.single j 1)) with hΦ
  -- the bound for the monomials
  set C : ℝ := ∏ x ∈ (univ.erase a).erase b, ∑' m, ‖φ x m‖ * beta ρ m with hC
  have hsingle : ∀ i, ∑' m, ‖(Pi.single i 1 : ℕ → ℂ) m‖ * beta ρ m = beta ρ i := by
    intro i
    rw [tsum_eq_single i fun m hm => by simp [Pi.single_eq_of_ne hm]]
    simp
  have hbound : ∀ i j, ‖Φ i j‖ ≤ beta ρ i * beta ρ j * C := by
    intro i j
    refine (norm_E_le hδ hW hρ _ fun x => ?_).trans_eq ?_
    · rw [Function.update_apply, Function.update_apply]
      split_ifs
      exacts [Adm_single _ _, Adm_single _ _, hφ x]
    rw [← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩), mul_assoc]
    congr 1
    · rw [Function.update_of_ne hab, Function.update_self]; exact hsingle i
    congr 1
    · rw [Function.update_self]; exact hsingle j
    refine prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hx),
      Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hx))]
  have hsum : Summable fun p : ℕ × ℕ => f p.1 * g p.2 * Φ p.1 p.2 := by
    have h := Summable.mul_of_nonneg hf hg
      (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _))
      (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _))
    refine Summable.of_norm_bounded (h.mul_right C) fun p => ?_
    rw [norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hbound p.1 p.2) (by positivity)).trans_eq (by ring)
  refine ⟨?_, hsum⟩
  have h1 : E W (Function.update (Function.update φ a f) b g) =
      ∑' i, f i * E W (Function.update (Function.update φ a (Pi.single i 1)) b g) := by
    rw [Function.update_comm hab, E_split hδ hW hρ _ a f
      (fun x _ => by rw [Function.update_apply]; split_ifs; exacts [hg, hφ x]) hf]
    exact tsum_congr fun i => by rw [Function.update_comm hab]
  have h2 : ∀ i, E W (Function.update (Function.update φ a (Pi.single i 1)) b g) =
      ∑' j, g j * Φ i j := by
    intro i
    rw [E_split hδ hW hρ _ b g (fun x _ => by
      rw [Function.update_apply]; split_ifs; exacts [Adm_single _ _, hφ x]) hg]
  rw [h1, hsum.tsum_prod]
  refine tsum_congr fun i => ?_
  rw [h2, ← tsum_mul_left]
  exact tsum_congr fun j => (mul_assoc _ _ _).symm

end Sites

/-! ## Norms of coefficient sequences -/

/-- The two-variable series `a ⊗ a'`. -/
def pr (a a' : ℕ → ℂ) : ℕ × ℕ → ℂ := fun p => a p.1 * a' p.2

/-- The term of the norm at twice the weight. -/
def tm (ρ : ℝ) (f : ℕ → ℂ) (m : ℕ) : ℝ := ‖f m‖ * beta ρ m * 2 ^ m

lemma tm_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℕ → ℂ) (m : ℕ) : 0 ≤ tm ρ f m :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) (by positivity)

/-- `f` has norm at most `A`. -/
def Nb (ρ : ℝ) (f : ℕ → ℂ) (A : ℝ) : Prop := Summable (tm ρ f) ∧ ∑' m, tm ρ f m ≤ A

/-- A two-variable series of norm at most `A`. -/
def Nb2 (ρ : ℝ) (α : ℕ × ℕ → ℂ) (A : ℝ) : Prop :=
  Summable (fun p => ‖α p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2)) ∧
    ∑' p : ℕ × ℕ, ‖α p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) ≤ A

section Norms

variable {ρ A B : ℝ} {f g : ℕ → ℂ} {α β : ℕ × ℕ → ℂ}

lemma Nb.nonneg (hρ : 0 ≤ ρ) (h : Nb ρ f A) : 0 ≤ A := (tsum_nonneg fun _ => tm_nonneg hρ _ _).trans h.2

lemma Nb.adm (hρ : 0 ≤ ρ) (h : Nb ρ f A) : Adm ρ f :=
  h.1.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) fun m =>
    le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) (one_le_pow₀ one_le_two)

lemma Nb2.nonneg (hρ : 0 ≤ ρ) (h : Nb2 ρ α A) : 0 ≤ A :=
  (tsum_nonneg fun p => mul_nonneg (mul_nonneg (norm_nonneg _)
    (mul_nonneg (beta_nonneg hρ _) (by positivity))) (mul_nonneg (beta_nonneg hρ _) (by positivity))).trans h.2

lemma Nb2.mul (hρ : 0 ≤ ρ) (hf : Nb ρ f A) (hg : Nb ρ g B) : Nb2 ρ (pr f g) (A * B) := by
  have h := Summable.mul_of_nonneg hf.1 hg.1 (tm_nonneg hρ f) (tm_nonneg hρ g)
  have e : ∀ p : ℕ × ℕ, ‖f p.1 * g p.2‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) =
      tm ρ f p.1 * tm ρ g p.2 := fun p => by
    unfold tm; rw [norm_mul]; ring
  unfold Nb2 pr
  simp only [e]
  refine ⟨h, ?_⟩
  rw [← hf.1.tsum_mul_tsum hg.1 h]
  exact mul_le_mul hf.2 hg.2 (tsum_nonneg (tm_nonneg hρ g)) (hf.nonneg hρ)

lemma Nb2.sub (hρ : 0 ≤ ρ) (hα : Nb2 ρ α A) (hβ : Nb2 ρ β B) : Nb2 ρ (fun p => α p - β p) (A + B) := by
  have h0 : ∀ (γ : ℕ × ℕ → ℂ) (p : ℕ × ℕ),
      0 ≤ ‖γ p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) := fun γ p =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (beta_nonneg hρ _) (by positivity)))
      (mul_nonneg (beta_nonneg hρ _) (by positivity))
  have hle : ∀ p : ℕ × ℕ, ‖α p - β p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) ≤
      ‖α p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) +
        ‖β p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) := fun p => by
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (mul_nonneg (beta_nonneg hρ _) (by positivity))) (mul_nonneg (beta_nonneg hρ _) (by positivity))
  have hs := (hα.1.add hβ.1).of_nonneg_of_le (h0 _) hle
  refine ⟨hs, (hs.tsum_le_tsum hle (hα.1.add hβ.1)).trans ?_⟩
  rw [hα.1.tsum_add hβ.1]
  exact add_le_add hα.2 hβ.2

/-- Summing a bounded family against a two-variable series. -/
lemma Nb2.tsum_le (hρ : 0 ≤ ρ) (h : Nb2 ρ α A) (x : ℕ × ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ p, ‖x p‖ ≤ (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) * C) :
    (Summable fun p => α p * x p) ∧ ‖∑' p, α p * x p‖ ≤ A * C := by
  have hb : ∀ p, ‖α p * x p‖ ≤ ‖α p‖ * (beta ρ p.1 * 2 ^ p.1) * (beta ρ p.2 * 2 ^ p.2) * C := by
    intro p
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx p) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨Summable.of_norm_bounded (h.1.mul_right C) hb, ?_⟩
  refine (tsum_of_norm_bounded (h.1.hasSum.mul_right C) hb).trans ?_
  exact mul_le_mul_of_nonneg_right h.2 hC

end Norms

/-! ## The data -/

/-- The data of the vertices and the smallness conditions. The covariance `Γ` of the sites and the sizes `L`, `B`,
`θ` are those of `Setup`. -/
structure HSetup (N : ℕ) extends Setup (N + N) where
  h : ℕ → ℂ
  K : Fin N → Fin N → ℂ
  κ : ℝ
  LK : ℝ
  U : ℝ
  Hh : ℝ
  Dh : ℝ
  V : ℝ
  H : ℝ
  u_nb : Nb ρ u U
  h_nb : Nb ρ h Hh
  du_nb : Nb ρ (der u) B
  dh_nb : Nb ρ (der h) Dh
  dh_adm : Adm ρ (der (der h))
  v_nb : Nb ρ (fun m => u m - h m) V
  one_nb : Nb ρ (fun m => u m - (Pi.single 0 1 : ℕ → ℂ) m) θ
  K_sup : ∀ a b, ‖K a b‖ ≤ κ
  K_row : ∀ a, ∑ b, ‖K a b‖ ≤ LK
  κ_nonneg : 0 ≤ κ
  LK_nonneg : 0 ≤ LK
  H_eq : H = V * U + Hh * V
  small_H : 4 * LK * H ≤ 1
  small : θ * U + θ + 2 * H * κ ≤ 1 / 2
  small' : 2 * L * (B * U + 2 * (B * U + Dh * Hh) * κ) ≤ ρ

namespace HSetup

variable (S : HSetup N)

lemma ρ0 : 0 ≤ S.ρ := S.ρ_pos.le

lemma U_nonneg : 0 ≤ S.U := S.u_nb.nonneg S.ρ0
lemma Hh_nonneg : 0 ≤ S.Hh := S.h_nb.nonneg S.ρ0
lemma Dh_nonneg : 0 ≤ S.Dh := S.dh_nb.nonneg S.ρ0
lemma V_nonneg : 0 ≤ S.V := S.v_nb.nonneg S.ρ0
lemma B_nonneg : 0 ≤ S.B := S.du_nb.nonneg S.ρ0
lemma θ_nonneg : 0 ≤ S.θ := S.one_nb.nonneg S.ρ0

lemma H_nonneg : 0 ≤ S.H := by
  rw [S.H_eq]
  exact add_nonneg (mul_nonneg S.V_nonneg S.U_nonneg) (mul_nonneg S.Hh_nonneg S.V_nonneg)

lemma adm_u' : Adm S.ρ S.u := S.u_nb.adm S.ρ0
lemma adm_h : Adm S.ρ S.h := S.h_nb.adm S.ρ0
lemma adm_du : Adm S.ρ (der S.u) := S.du_nb.adm S.ρ0
lemma adm_dh : Adm S.ρ (der S.h) := S.dh_nb.adm S.ρ0

lemma adm_phiH (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) (a) : Adm S.ρ (phiH S.u S.h T R k a) := by
  unfold phiH
  split_ifs
  exacts [S.adm_h, S.adm_u', Adm_single _ _]

lemma adm_der_phiH (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) (a) :
    Adm S.ρ (der (phiH S.u S.h T R k a)) := by
  unfold phiH
  split_ifs
  exacts [S.adm_dh, S.adm_du, S.toSetup.adm_der_single _]

/-- The series of a vertex of `S`. -/
def γ : ℕ × ℕ → ℂ := fun p => pr S.u S.u p - pr S.h S.h p

lemma γ_nb : Nb2 S.ρ S.γ S.H := by
  have e : S.γ = fun p => pr (fun m => S.u m - S.h m) S.u p - pr S.h (fun m => S.h m - S.u m) p := by
    funext p
    unfold γ pr
    ring
  have h1 : Nb S.ρ (fun m => S.h m - S.u m) S.V := by
    have : tm S.ρ (fun m => S.h m - S.u m) = tm S.ρ (fun m => S.u m - S.h m) := by
      funext m; unfold tm; rw [norm_sub_rev]
    unfold Nb
    rw [this]
    exact S.v_nb
  rw [e, S.H_eq]
  exact Nb2.sub (α := pr (fun m => S.u m - S.h m) S.u) (β := pr S.h (fun m => S.h m - S.u m)) S.ρ0
    (Nb2.mul S.ρ0 S.v_nb S.u_nb) (Nb2.mul S.ρ0 S.h_nb h1)

/-- `G_W(T, S, k)`. -/
def G (W : Fin (N + N) → Fin (N + N) → ℂ) (T S' : Finset (Fin N)) (k : Fin (N + N) → ℕ) : ℂ :=
  ∑ R ∈ S'.powerset, (-1) ^ R.card * E W (phiH S.u S.h T R k)

/-- `F_W(T, k)`. -/
def F (W : Fin (N + N) → Fin (N + N) → ℂ) (T : Finset (Fin N)) (k : Fin (N + N) → ℕ) : ℂ :=
  ∑ S' ∈ T.powerset, dK S.K S' * S.G W T S' k

/-- The open paths which start at `w`. -/
def Y (W : Fin (N + N) → Fin (N + N) → ℂ) (T : Finset (Fin N)) (w : Fin N) (c : Fin N → ℂ)
    (k : Fin (N + N) → ℕ) : ℂ :=
  ∑ S' ∈ T.powerset.filter (fun S' => w ∈ S'), Cw S.K S' w c * S.G W T S' k

/-- The expansion of the open paths at their first vertex, with the series `β` there. -/
def Yg (W : Fin (N + N) → Fin (N + N) → ℂ) (T : Finset (Fin N)) (w : Fin N) (c : Fin N → ℂ)
    (k : Fin (N + N) → ℕ) (β : ℕ × ℕ → ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, β p * (c w * S.F W (T.erase w) (mark k w p.1 p.2) -
    ∑ x ∈ T.erase w, S.K w x * S.Y W (T.erase w) x c (mark k w p.1 p.2))

/-- `F_W(T, k)` with the functions `a0 ⊗ a1` (outside `S`) and `b0 ⊗ b1` (the paired part) at the vertex `v`. -/
def Fo (W : Fin (N + N) → Fin (N + N) → ℂ) (T : Finset (Fin N)) (k : Fin (N + N) → ℕ) (v : Fin N)
    (a0 a1 b0 b1 : ℕ → ℂ) : ℂ :=
  ∑ S' ∈ T.powerset, dK S.K S' * ∑ R ∈ S'.powerset, (-1) ^ R.card *
    E W (mark (phiH S.u S.h T R k) v (if v ∈ R then b0 else a0) (if v ∈ R then b1 else a1))

lemma Fo_self (W : Fin (N + N) → Fin (N + N) → ℂ) {T : Finset (Fin N)} (k : Fin (N + N) → ℕ) {v : Fin N}
    (hv : v ∈ T) : S.Fo W T k v S.u S.u S.h S.h = S.F W T k := by
  have h : ∀ R : Finset (Fin N),
      E W (mark (phiH S.u S.h T R k) v (if v ∈ R then S.h else S.u) (if v ∈ R then S.h else S.u)) =
        E W (phiH S.u S.h T R k) := fun R =>
    congrArg (E W) (mark_phiH_self S.u S.h T R k hv _ rfl)
  simp only [HSetup.Fo, HSetup.F, HSetup.G, h]

section Split

variable {W : Fin (N + N) → Fin (N + N) → ℂ} (hW : Bd W S.δ)

include hW

lemma E_vertex (T R : Finset (Fin N)) (k : Fin (N + N) → ℕ) {v : Fin N} (hv : v ∉ R) (f g : ℕ → ℂ)
    (hf : Adm S.ρ f) (hg : Adm S.ρ g) :
    E W (mark (phiH S.u S.h T R k) v f g) =
        ∑' p : ℕ × ℕ, pr f g p * E W (phiH S.u S.h (T.erase v) R (mark k v p.1 p.2)) ∧
      Summable fun p : ℕ × ℕ => pr f g p * E W (phiH S.u S.h (T.erase v) R (mark k v p.1 p.2)) := by
  have h := split2 S.δ_pos hW S.ρ_ge (phiH S.u S.h T R k) (s0_ne_s1 v v) (S.adm_phiH T R k) f g hf hg
  have e : ∀ p0 p1, Function.update (Function.update (phiH S.u S.h T R k) (s0 v) (Pi.single p0 1)) (s1 v)
      (Pi.single p1 1) = phiH S.u S.h (T.erase v) R (mark k v p0 p1) := fun p0 p1 =>
    phiH_erase S.u S.h T R k hv p0 p1
  simp only [e] at h
  exact h

/-- The sum over `R` when `v` is not in the set. -/
lemma G_out (T S' : Finset (Fin N)) (k : Fin (N + N) → ℕ) {v : Fin N} (hv : v ∉ S') (a0 a1 b0 b1 : ℕ → ℂ)
    (h0 : Adm S.ρ a0) (h1 : Adm S.ρ a1) :
    (∑ R ∈ S'.powerset, (-1) ^ R.card *
        E W (mark (phiH S.u S.h T R k) v (if v ∈ R then b0 else a0) (if v ∈ R then b1 else a1)) =
      ∑' p : ℕ × ℕ, pr a0 a1 p * S.G W (T.erase v) S' (mark k v p.1 p.2)) ∧
    Summable fun p : ℕ × ℕ => pr a0 a1 p * S.G W (T.erase v) S' (mark k v p.1 p.2) := by
  have hR : ∀ R ∈ S'.powerset, v ∉ R := fun R hR h => hv (mem_powerset.1 hR h)
  have hs : ∀ R ∈ S'.powerset, Summable fun p : ℕ × ℕ =>
      (-1) ^ R.card * (pr a0 a1 p * E W (phiH S.u S.h (T.erase v) R (mark k v p.1 p.2))) := fun R h =>
    ((S.E_vertex hW T R k (hR R h) a0 a1 h0 h1).2).mul_left _
  have e : ∀ p : ℕ × ℕ, pr a0 a1 p * S.G W (T.erase v) S' (mark k v p.1 p.2) =
      ∑ R ∈ S'.powerset, (-1) ^ R.card *
        (pr a0 a1 p * E W (phiH S.u S.h (T.erase v) R (mark k v p.1 p.2))) := by
    intro p
    unfold G
    rw [mul_sum]
    exact sum_congr rfl fun R _ => by ring
  simp only [e]
  refine ⟨?_, summable_sum hs⟩
  rw [Summable.tsum_finsetSum hs]
  refine sum_congr rfl fun R h => ?_
  rw [if_neg (hR R h), if_neg (hR R h), (S.E_vertex hW T R k (hR R h) a0 a1 h0 h1).1, tsum_mul_left]

/-- The sum over `R` when `v` is in the set. -/
lemma G_in (T S' : Finset (Fin N)) (k : Fin (N + N) → ℕ) {v : Fin N} (hv : v ∉ S') (a0 a1 b0 b1 : ℕ → ℂ)
    (h0 : Adm S.ρ a0) (h1 : Adm S.ρ a1) (h2 : Adm S.ρ b0) (h3 : Adm S.ρ b1) :
    (∑ R ∈ (insert v S').powerset, (-1) ^ R.card *
        E W (mark (phiH S.u S.h T R k) v (if v ∈ R then b0 else a0) (if v ∈ R then b1 else a1)) =
      ∑' p : ℕ × ℕ, (pr a0 a1 p - pr b0 b1 p) * S.G W (T.erase v) S' (mark k v p.1 p.2)) ∧
    Summable fun p : ℕ × ℕ => (pr a0 a1 p - pr b0 b1 p) * S.G W (T.erase v) S' (mark k v p.1 p.2) := by
  obtain ⟨ea, sa⟩ := S.G_out hW T S' k hv a0 a1 b0 b1 h0 h1
  obtain ⟨eb, sb⟩ := S.G_out hW T S' k hv b0 b1 a0 a1 h2 h3
  have hR : ∀ R ∈ S'.powerset, v ∉ R := fun R hR h => hv (mem_powerset.1 hR h)
  have e : ∑ R ∈ S'.powerset, (-1) ^ (insert v R).card *
        E W (mark (phiH S.u S.h T (insert v R) k) v (if v ∈ insert v R then b0 else a0)
          (if v ∈ insert v R then b1 else a1)) =
      -∑ R ∈ S'.powerset, (-1) ^ R.card *
        E W (mark (phiH S.u S.h T R k) v (if v ∈ R then a0 else b0) (if v ∈ R then a1 else b1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun R h => ?_
    rw [if_pos (mem_insert_self _ _), if_pos (mem_insert_self _ _), if_neg (hR R h), if_neg (hR R h),
      mark_phiH_insert, card_insert_of_notMem (hR R h), pow_succ]
    ring
  have e2 : ∀ p : ℕ × ℕ, (pr a0 a1 p - pr b0 b1 p) * S.G W (T.erase v) S' (mark k v p.1 p.2) =
      pr a0 a1 p * S.G W (T.erase v) S' (mark k v p.1 p.2) -
        pr b0 b1 p * S.G W (T.erase v) S' (mark k v p.1 p.2) := fun p => sub_mul _ _ _
  simp only [e2]
  refine ⟨?_, sa.sub sb⟩
  rw [sum_powerset_insert hv, e, ea, eb, sa.tsum_sub sb, sub_eq_add_neg]

/-- **The expansion at the vertex `v`.** -/
lemma Fo_split {T : Finset (Fin N)} (k : Fin (N + N) → ℕ) {v : Fin N} (hv : v ∈ T) (a0 a1 b0 b1 : ℕ → ℂ)
    (h0 : Adm S.ρ a0) (h1 : Adm S.ρ a1) (h2 : Adm S.ρ b0) (h3 : Adm S.ρ b1) :
    S.Fo W T k v a0 a1 b0 b1 = (∑' p : ℕ × ℕ, pr a0 a1 p * S.F W (T.erase v) (mark k v p.1 p.2)) +
      S.Yg W T v (fun i => S.K i v) k (fun p => pr a0 a1 p - pr b0 b1 p) := by
  set T' := T.erase v with hT'
  have hvT' : v ∉ T' := notMem_erase _ _
  have hTi : T = insert v T' := (insert_erase hv).symm
  have hsub : ∀ S' ∈ T'.powerset, v ∉ S' := fun S' h h' => hvT' (mem_powerset.1 h h')
  unfold Fo
  rw [show T.powerset = (insert v T').powerset by rw [← hTi], sum_powerset_insert hvT']
  congr 1
  · have hs : ∀ S' ∈ T'.powerset, Summable fun p : ℕ × ℕ =>
        dK S.K S' * (pr a0 a1 p * S.G W T' S' (mark k v p.1 p.2)) := fun S' h =>
      (S.G_out hW T S' k (hsub S' h) a0 a1 b0 b1 h0 h1).2.mul_left _
    have e : ∀ p : ℕ × ℕ, pr a0 a1 p * S.F W T' (mark k v p.1 p.2) =
        ∑ S' ∈ T'.powerset, dK S.K S' * (pr a0 a1 p * S.G W T' S' (mark k v p.1 p.2)) := by
      intro p
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Summable.tsum_finsetSum hs]
    refine sum_congr rfl fun S' h => ?_
    rw [(S.G_out hW T S' k (hsub S' h) a0 a1 b0 b1 h0 h1).1, tsum_mul_left]
  · set β : ℕ × ℕ → ℂ := fun p => pr a0 a1 p - pr b0 b1 p with hβ
    have hs : ∀ S' ∈ T'.powerset, Summable fun p : ℕ × ℕ =>
        dK S.K (insert v S') * (β p * S.G W T' S' (mark k v p.1 p.2)) := fun S' h =>
      (S.G_in hW T S' k (hsub S' h) a0 a1 b0 b1 h0 h1 h2 h3).2.mul_left _
    have e : ∀ p : ℕ × ℕ, β p * (S.K v v * S.F W T' (mark k v p.1 p.2) -
          ∑ x ∈ T', S.K v x * S.Y W T' x (fun i => S.K i v) (mark k v p.1 p.2)) =
        ∑ S' ∈ T'.powerset, dK S.K (insert v S') * (β p * S.G W T' S' (mark k v p.1 p.2)) := by
      intro p
      have h := sum_Cw_insert S.K hvT' (fun i => S.K i v) (fun S' => S.G W T' S' (mark k v p.1 p.2))
      unfold F Y
      rw [← h, mul_sum]
      refine sum_congr rfl fun S' _ => ?_
      rw [dK_eq_Cw S.K (insert v S') v]
      ring
    unfold Yg
    rw [← hT']
    simp only [e]
    rw [Summable.tsum_finsetSum hs]
    refine sum_congr rfl fun S' h => ?_
    rw [(S.G_in hW T S' k (hsub S' h) a0 a1 b0 b1 h0 h1 h2 h3).1, tsum_mul_left]

lemma Y_eq {T : Finset (Fin N)} {w : Fin N} (hw : w ∈ T) (c : Fin N → ℂ) (k : Fin (N + N) → ℕ) :
    S.Y W T w c k = S.Yg W T w c k S.γ := by
  set T' := T.erase w with hT'
  have hwT' : w ∉ T' := notMem_erase _ _
  have hTi : T = insert w T' := (insert_erase hw).symm
  have hsub : ∀ S' ∈ T'.powerset, w ∉ S' := fun S' h h' => hwT' (mem_powerset.1 h h')
  -- `G` at a set which contains `w`
  have hG : ∀ S' ∈ T'.powerset, S.G W T (insert w S') k =
        ∑' p : ℕ × ℕ, S.γ p * S.G W T' S' (mark k w p.1 p.2) ∧
      Summable fun p : ℕ × ℕ => S.γ p * S.G W T' S' (mark k w p.1 p.2) := by
    intro S' h
    have h1 := S.G_in hW T S' k (hsub S' h) S.u S.u S.h S.h S.adm_u' S.adm_u' S.adm_h S.adm_h
    refine ⟨?_, h1.2⟩
    refine Eq.trans ?_ h1.1
    unfold G
    refine sum_congr rfl fun R _ => ?_
    rw [mark_phiH_self S.u S.h T R k hw _ rfl]
  have hfil : T.powerset.filter (fun S' => w ∈ S') = T'.powerset.image (insert w) := by
    ext A
    rw [mem_filter, mem_image, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨A.erase w, mem_powerset.2 (erase_subset_erase _ h1), insert_erase h2⟩
    · rintro ⟨B, hB, rfl⟩
      refine ⟨?_, mem_insert_self _ _⟩
      rw [hTi]
      exact insert_subset_insert _ (mem_powerset.1 hB)
  have hinj : Set.InjOn (insert w) (T'.powerset : Set (Finset (Fin N))) := by
    intro A hA B hB h
    have := congrArg (fun X => Finset.erase X w) h
    simpa only [erase_insert (hsub A hA), erase_insert (hsub B hB)] using this
  have hs : ∀ S' ∈ T'.powerset, Summable fun p : ℕ × ℕ =>
      Cw S.K (insert w S') w c * (S.γ p * S.G W T' S' (mark k w p.1 p.2)) := fun S' h =>
    (hG S' h).2.mul_left _
  have e : ∀ p : ℕ × ℕ, S.γ p * (c w * S.F W T' (mark k w p.1 p.2) -
        ∑ x ∈ T', S.K w x * S.Y W T' x c (mark k w p.1 p.2)) =
      ∑ S' ∈ T'.powerset, Cw S.K (insert w S') w c * (S.γ p * S.G W T' S' (mark k w p.1 p.2)) := by
    intro p
    have h := sum_Cw_insert S.K hwT' c (fun S' => S.G W T' S' (mark k w p.1 p.2))
    unfold F Y
    rw [← h, mul_sum]
    exact sum_congr rfl fun S' _ => by ring
  conv_lhs => unfold Y
  unfold Yg
  rw [← hT', hfil, sum_image hinj]
  simp only [e]
  rw [Summable.tsum_finsetSum hs]
  refine sum_congr rfl fun S' h => ?_
  rw [(hG S' h).1, tsum_mul_left]

end Split

/-! ## The induction -/

/-- `X(T) = F_Γ(T, 0)`. -/
def X (T : Finset (Fin N)) : ℂ := S.F S.Γ T 0

def Bound (T : Finset (Fin N)) : Prop :=
  ∀ (W : Fin (N + N) → Fin (N + N) → ℂ) (k : Fin (N + N) → ℕ) (l : Fin (N + N) → ℝ),
    Good S.Γ S.δ W (Ts T) → (∀ a, 0 ≤ l a) → (∀ c ∉ Ts T, ∀ d ∈ Ts T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) →
    ‖S.F W T k‖ ≤ ‖S.X T‖ * wt S.ρ (Ts T) k l

/-- The statements proved together by induction. -/
def Step (T : Finset (Fin N)) : Prop :=
  S.X T ≠ 0 ∧ S.Bound T ∧ ∀ v ∈ T, ‖S.X (T.erase v)‖ ≤ 2 * ‖S.X T‖

lemma wt_nonneg (T : Finset (Fin (N + N))) (k : Fin (N + N) → ℕ) (l : Fin (N + N) → ℝ)
    (hl : ∀ a, 0 ≤ l a) : 0 ≤ wt S.ρ T k l := prod_nonneg fun a _ =>
  mul_nonneg (beta_nonneg S.ρ0 _) (pow_nonneg (by have := hl a; linarith) _)

lemma compl_Ts_erase {T : Finset (Fin N)} {v : Fin N} (hv : v ∈ T) :
    (Ts (T.erase v))ᶜ = insert (s0 v) (insert (s1 v) (Ts T)ᶜ) := by
  ext a
  simp only [mem_compl, mem_Ts, mem_erase, mem_insert]
  constructor
  · intro h
    by_cases ha : vtx a = v
    · rcases site_cases a with h' | h'
      · exact Or.inl (by rw [h', ha])
      · exact Or.inr (Or.inl (by rw [h', ha]))
    · exact Or.inr (Or.inr fun h' => h ⟨ha, h'⟩)
  · rintro (rfl | rfl | h) ⟨h1, h2⟩
    · exact h1 (vtx_s0 v)
    · exact h1 (vtx_s1 v)
    · exact h h2

/-- Marking one more vertex. -/
lemma wt_mark (T : Finset (Fin N)) (k : Fin (N + N) → ℕ) (l : Fin (N + N) → ℝ) {v : Fin N} (hv : v ∈ T)
    (p0 p1 : ℕ) :
    wt S.ρ (Ts (T.erase v)) (mark k v p0 p1) (mark l v 1 1) =
      (beta S.ρ p0 * 2 ^ p0) * (beta S.ρ p1 * 2 ^ p1) * wt S.ρ (Ts T) k l := by
  have h1 : s1 v ∉ (Ts T)ᶜ := by simp [mem_Ts, hv]
  have h0 : s0 v ∉ insert (s1 v) (Ts T)ᶜ := by
    rw [mem_insert, not_or]
    exact ⟨s0_ne_s1 _ _, by simp [mem_Ts, hv]⟩
  unfold wt
  rw [compl_Ts_erase hv, prod_insert h0, prod_insert h1, mark_s0, mark_s0, mark_s1, mark_s1, one_add_one_eq_two,
    ← mul_assoc]
  congr 1
  refine prod_congr rfl fun a ha => ?_
  have : vtx a ≠ v := fun e => (mem_compl.1 ha) (mem_Ts.2 (e ▸ hv))
  rw [mark_of_ne _ _ _ _ this, mark_of_ne _ _ _ _ this]

/-- The data passed to a smaller set. -/
lemma down {T : Finset (Fin N)} {W : Fin (N + N) → Fin (N + N) → ℂ} {l : Fin (N + N) → ℝ}
    (hW : Good S.Γ S.δ W (Ts T)) (hl : ∀ a, 0 ≤ l a)
    (hc : ∀ c ∉ Ts T, ∀ d ∈ Ts T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) {v : Fin N} :
    Good S.Γ S.δ W (Ts (T.erase v)) ∧ (∀ a, 0 ≤ mark l v 1 1 a) ∧
      ∀ c ∉ Ts (T.erase v), ∀ d ∈ Ts (T.erase v), ‖W c d‖ ≤ mark l v 1 1 c * ‖S.Γ c d‖ := by
  have hsub : Ts (T.erase v) ⊆ Ts T := fun a ha => mem_Ts.2 (mem_of_mem_erase (mem_Ts.1 ha))
  have h1 : ∀ c, vtx c = v → mark l v 1 1 c = 1 := by
    intro c hcv
    rcases site_cases c with h | h
    · have e : c = s0 v := by rw [h, hcv]
      rw [e, mark_s0]
    · have e : c = s1 v := by rw [h, hcv]
      rw [e, mark_s1]
  refine ⟨⟨hW.symm, hW.bd, hW.le, fun x hx y hy => hW.eq x (hsub hx) y (hsub hy)⟩, fun a => ?_,
    fun c hc' d hd => ?_⟩
  · by_cases ha : vtx a = v
    · rw [h1 a ha]; exact zero_le_one
    · rw [mark_of_ne _ _ _ _ ha]; exact hl a
  · by_cases hcv : vtx c = v
    · rw [h1 c hcv, one_mul]; exact hW.le _ _
    · rw [mark_of_ne _ _ _ _ hcv]
      refine hc c (fun h => hc' ?_) d (hsub hd)
      exact mem_Ts.2 (mem_erase.2 ⟨hcv, mem_Ts.1 h⟩)

/-- The bound for `Yg`, from bounds for the smaller sets. -/
lemma Yg_bound (T : Finset (Fin N)) (IH : ∀ T', T' ⊂ T → S.Step T')
    (W : Fin (N + N) → Fin (N + N) → ℂ) (k : Fin (N + N) → ℕ) (l : Fin (N + N) → ℝ)
    (hW : Good S.Γ S.δ W (Ts T)) (hl : ∀ a, 0 ≤ l a)
    (hc : ∀ c ∉ Ts T, ∀ d ∈ Ts T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) {w : Fin N} (hw : w ∈ T)
    (c : Fin N → ℂ) (hcc : ∀ i, ‖c i‖ ≤ S.κ) (β : ℕ × ℕ → ℂ) (A : ℝ) (hβ : Nb2 S.ρ β A)
    (hY : ∀ (k' : Fin (N + N) → ℕ), ∀ x ∈ T.erase w,
      ‖S.Y W (T.erase w) x c k'‖ ≤ 2 * S.H * S.κ * ‖S.X ((T.erase w).erase x)‖ *
        wt S.ρ (Ts (T.erase w)) k' (mark l w 1 1)) :
    ‖S.Yg W T w c k β‖ ≤ A * (2 * S.κ * ‖S.X (T.erase w)‖ * wt S.ρ (Ts T) k l) := by
  have hρ0 := S.ρ0
  set R := wt S.ρ (Ts T) k l with hR
  have hR0 : 0 ≤ R := S.wt_nonneg _ k l hl
  have hsub : T.erase w ⊂ T := erase_ssubset hw
  obtain ⟨g1, g2, g3⟩ := S.down hW hl hc (v := w)
  refine (Nb2.tsum_le hρ0 hβ _ (C := 2 * S.κ * ‖S.X (T.erase w)‖ * R)
    (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le S.κ_nonneg) (norm_nonneg _)) hR0) fun p => ?_).2
  set k' := mark k w p.1 p.2 with hk'
  set E2 : ℝ := (beta S.ρ p.1 * 2 ^ p.1) * (beta S.ρ p.2 * 2 ^ p.2) with hE2
  have hE0 : 0 ≤ E2 := mul_nonneg (mul_nonneg (beta_nonneg hρ0 _) (by positivity))
    (mul_nonneg (beta_nonneg hρ0 _) (by positivity))
  have hwt : wt S.ρ (Ts (T.erase w)) k' (mark l w 1 1) = E2 * R := by
    rw [hk', S.wt_mark T k l hw]
  have hF : ‖S.F W (T.erase w) k'‖ ≤ ‖S.X (T.erase w)‖ * (E2 * R) := by
    rw [← hwt]
    exact (IH _ hsub).2.1 W k' _ g1 g2 g3
  have hsum : ‖∑ x ∈ T.erase w, S.K w x * S.Y W (T.erase w) x c k'‖ ≤
      S.LK * (4 * S.H * S.κ * ‖S.X (T.erase w)‖ * (E2 * R)) := by
    have hC : 0 ≤ 4 * S.H * S.κ * ‖S.X (T.erase w)‖ * (E2 * R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.H_nonneg) S.κ_nonneg) (norm_nonneg _))
        (mul_nonneg hE0 hR0)
    have hterm : ∀ x ∈ T.erase w, ‖S.K w x * S.Y W (T.erase w) x c k'‖ ≤
        ‖S.K w x‖ * (4 * S.H * S.κ * ‖S.X (T.erase w)‖ * (E2 * R)) := by
      intro x hx
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((hY k' x hx).trans ?_) (norm_nonneg _)
      rw [hwt]
      have h2 := (IH _ hsub).2.2 x hx
      have h3 : 0 ≤ 2 * S.H * S.κ := mul_nonneg (mul_nonneg two_pos.le S.H_nonneg) S.κ_nonneg
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h3) (mul_nonneg hE0 hR0)).trans_eq ?_
      ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _).trans (S.K_row w)) hC
  have h1 : ‖c w * S.F W (T.erase w) k'‖ ≤ S.κ * (‖S.X (T.erase w)‖ * (E2 * R)) := by
    rw [norm_mul]
    exact mul_le_mul (hcc w) hF (norm_nonneg _) S.κ_nonneg
  refine (norm_sub_le _ _).trans ((add_le_add h1 hsum).trans ?_)
  have h4 : 0 ≤ S.κ * ‖S.X (T.erase w)‖ * (E2 * R) :=
    mul_nonneg (mul_nonneg S.κ_nonneg (norm_nonneg _)) (mul_nonneg hE0 hR0)
  have h5 := mul_le_mul_of_nonneg_right S.small_H h4
  linear_combination h5

/-- The bound for the open paths. -/
lemma Y_bound (W : Fin (N + N) → Fin (N + N) → ℂ) (c : Fin N → ℂ) (hcc : ∀ i, ‖c i‖ ≤ S.κ)
    (T : Finset (Fin N)) (IH : ∀ T', T' ⊂ T → S.Step T') :
    ∀ (k : Fin (N + N) → ℕ) (l : Fin (N + N) → ℝ), Good S.Γ S.δ W (Ts T) → (∀ a, 0 ≤ l a) →
      (∀ a ∉ Ts T, ∀ d ∈ Ts T, ‖W a d‖ ≤ l a * ‖S.Γ a d‖) → ∀ w ∈ T,
      ‖S.Y W T w c k‖ ≤ 2 * S.H * S.κ * ‖S.X (T.erase w)‖ * wt S.ρ (Ts T) k l := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    intro k l hW hl hc w hw
    have hsub : T.erase w ⊂ T := erase_ssubset hw
    obtain ⟨g1, g2, g3⟩ := S.down hW hl hc (v := w)
    rw [S.Y_eq hW.bd hw]
    refine (S.Yg_bound T IH W k l hW hl hc hw c hcc S.γ S.H S.γ_nb fun k' x hx => ?_).trans_eq (by ring)
    exact ih _ hsub (fun T' h => IH T' (h.trans hsub)) k' _ g1 g2 g3 x hx

/-- The bound for the expansion at `v`, with arbitrary functions. -/
lemma Fo_bound (T : Finset (Fin N)) (IH : ∀ T', T' ⊂ T → S.Step T')
    (W : Fin (N + N) → Fin (N + N) → ℂ) (k : Fin (N + N) → ℕ) (l : Fin (N + N) → ℝ)
    (hW : Good S.Γ S.δ W (Ts T)) (hl : ∀ a, 0 ≤ l a)
    (hc : ∀ c ∉ Ts T, ∀ d ∈ Ts T, ‖W c d‖ ≤ l c * ‖S.Γ c d‖) {v : Fin N} (hv : v ∈ T)
    (a0 a1 b0 b1 : ℕ → ℂ) (h0 : Adm S.ρ a0) (h1 : Adm S.ρ a1) (h2 : Adm S.ρ b0) (h3 : Adm S.ρ b1)
    (A A' : ℝ) (hα : Nb2 S.ρ (pr a0 a1) A) (hβ : Nb2 S.ρ (fun p => pr a0 a1 p - pr b0 b1 p) A') :
    ‖S.Fo W T k v a0 a1 b0 b1‖ ≤ (A + 2 * A' * S.κ) * ‖S.X (T.erase v)‖ * wt S.ρ (Ts T) k l := by
  have hρ0 := S.ρ0
  set R := wt S.ρ (Ts T) k l with hR
  have hR0 : 0 ≤ R := S.wt_nonneg _ k l hl
  have hsub : T.erase v ⊂ T := erase_ssubset hv
  obtain ⟨g1, g2, g3⟩ := S.down hW hl hc (v := v)
  have hA : ‖∑' p : ℕ × ℕ, pr a0 a1 p * S.F W (T.erase v) (mark k v p.1 p.2)‖ ≤
      A * (‖S.X (T.erase v)‖ * R) := by
    refine (Nb2.tsum_le hρ0 hα _ (mul_nonneg (norm_nonneg _) hR0) fun p => ?_).2
    have h := (IH _ hsub).2.1 W (mark k v p.1 p.2) _ g1 g2 g3
    rw [S.wt_mark T k l hv] at h
    exact h.trans_eq (by ring)
  have hB := S.Yg_bound T IH W k l hW hl hc hv (fun i => S.K i v) (fun i => S.K_sup i v) _ A' hβ
    fun k' x hx => S.Y_bound W _ (fun i => S.K_sup i v) (T.erase v) (fun T' h => IH T' (h.trans hsub)) k' _
      g1 g2 g3 x hx
  rw [S.Fo_split hW.bd k hv a0 a1 b0 b1 h0 h1 h2 h3]
  exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

/-! ## The ratio -/

lemma good_self' (T : Finset (Fin (N + N))) : Good S.Γ S.δ S.Γ T := S.toSetup.good_self T

lemma ratio (T : Finset (Fin N)) (v : Fin N) (hv : v ∈ T) (ih : ∀ T', T' ⊂ T → S.Step T') :
    ‖S.X T - S.X (T.erase v)‖ ≤ (S.θ * S.U + S.θ + 2 * S.H * S.κ) * ‖S.X (T.erase v)‖ := by
  have hρ0 := S.ρ0
  have hbd : Bd S.Γ S.δ := S.bd
  set d0 : ℕ → ℂ := Pi.single 0 1 with hd0
  have hsub : T.erase v ⊂ T := erase_ssubset hv
  have hone : wt S.ρ (Ts T) (0 : Fin (N + N) → ℕ) (fun _ => 1) = 1 :=
    prod_eq_one fun x _ => by simp [beta_zero]
  have hgood := S.good_self' (Ts T)
  have hl : ∀ a : Fin (N + N), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) a := fun _ => zero_le_one
  have hc : ∀ c ∉ Ts T, ∀ d ∈ Ts T, ‖S.Γ c d‖ ≤ (fun _ : Fin (N + N) => (1 : ℝ)) c * ‖S.Γ c d‖ :=
    fun c _ d _ => by rw [one_mul]
  obtain ⟨g1, g2, g3⟩ := S.down hgood hl hc (v := v)
  -- the values at the marked sites
  set x : ℕ × ℕ → ℂ := fun p => S.F S.Γ (T.erase v) (mark 0 v p.1 p.2) with hx
  have hxb : ∀ p : ℕ × ℕ, ‖x p‖ ≤
      (beta S.ρ p.1 * 2 ^ p.1) * (beta S.ρ p.2 * 2 ^ p.2) * ‖S.X (T.erase v)‖ := by
    intro p
    have h := (ih _ hsub).2.1 S.Γ (mark 0 v p.1 p.2) _ g1 g2 g3
    rw [S.wt_mark T 0 (fun _ => 1) hv, hone, mul_one] at h
    exact h.trans_eq (by ring)
  have hsingle : Nb S.ρ d0 1 := by
    have h : ∀ m ∉ ({0} : Finset ℕ), tm S.ρ d0 m = 0 := by
      intro m hm
      rw [mem_singleton] at hm
      simp [tm, hd0, Pi.single_eq_of_ne hm]
    refine ⟨summable_of_ne_finset_zero h, ?_⟩
    rw [tsum_eq_sum h, sum_singleton]
    simp [tm, hd0, beta_zero]
  have hα : Nb2 S.ρ (pr S.u S.u) (S.U * S.U) := Nb2.mul hρ0 S.u_nb S.u_nb
  have hβ : Nb2 S.ρ (pr d0 d0) (1 * 1) := Nb2.mul hρ0 hsingle hsingle
  have hdiff : Nb2 S.ρ (fun p => pr S.u S.u p - pr d0 d0 p) (S.θ * S.U + 1 * S.θ) := by
    have e : (fun p => pr S.u S.u p - pr d0 d0 p) =
        fun p => pr (fun m => S.u m - d0 m) S.u p - pr d0 (fun m => d0 m - S.u m) p := by
      funext p; unfold pr; ring
    have h1 : Nb S.ρ (fun m => d0 m - S.u m) S.θ := by
      have : tm S.ρ (fun m => d0 m - S.u m) = tm S.ρ (fun m => S.u m - d0 m) := by
        funext m; unfold tm; rw [norm_sub_rev]
      unfold Nb
      rw [this]
      exact S.one_nb
    rw [e]
    exact Nb2.sub hρ0 (Nb2.mul hρ0 S.one_nb S.u_nb) (Nb2.mul hρ0 hsingle h1)
  have h0 : S.X (T.erase v) = ∑' p, pr d0 d0 p * x p := by
    rw [tsum_eq_single (0, 0)]
    · have e : mark (0 : Fin (N + N) → ℕ) v 0 0 = 0 := mark_self (0 : Fin (N + N) → ℕ) v
      simp only [hx, pr, hd0, e, Pi.single_eq_same, one_mul]
      rfl
    · intro p hp
      have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hp (Prod.ext h.1 h.2)
      rcases this with h | h <;> simp [pr, hd0, Pi.single_eq_of_ne h]
  have h1 : S.X T = (∑' p, pr S.u S.u p * x p) + S.Yg S.Γ T v (fun i => S.K i v) 0 S.γ := by
    change S.F S.Γ T 0 = _
    rw [← S.Fo_self S.Γ 0 hv, S.Fo_split hbd 0 hv _ _ _ _ S.adm_u' S.adm_u' S.adm_h S.adm_h]
    rfl
  have h2 : S.X T - S.X (T.erase v) = (∑' p, (pr S.u S.u p - pr d0 d0 p) * x p) +
      S.Yg S.Γ T v (fun i => S.K i v) 0 S.γ := by
    have s1 := (Nb2.tsum_le hρ0 hα x (norm_nonneg _) hxb).1
    have s2 := (Nb2.tsum_le hρ0 hβ x (norm_nonneg _) hxb).1
    rw [h1, h0]
    simp only [sub_mul]
    rw [s1.tsum_sub s2]
    ring
  have hA := (Nb2.tsum_le hρ0 hdiff x (norm_nonneg _) hxb).2
  have hB := S.Yg_bound T ih S.Γ 0 (fun _ => 1) hgood hl hc hv (fun i => S.K i v) (fun i => S.K_sup i v)
    S.γ S.H S.γ_nb fun k' y hy => S.Y_bound S.Γ _ (fun i => S.K_sup i v) (T.erase v)
      (fun T' h => ih T' (h.trans hsub)) k' _ g1 g2 g3 y hy
  rw [hone, mul_one] at hB
  rw [h2]
  exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

/-! ## The factorisation at `s = 0` -/

/-- At `s = 0` the marked sites outside `T` are independent of `T`. -/
lemma E_block (T : Finset (Fin (N + N))) (W : Fin (N + N) → Fin (N + N) → ℂ) (hW : Good S.Γ S.δ W T)
    (k : Fin (N + N) → ℕ) (ψ ψ0 : Fin (N + N) → ℕ → ℂ) (hin : ∀ a ∈ T, ψ a = ψ0 a)
    (hk : ∀ a ∉ T, ψ a = Pi.single (k a) 1) (h00 : ∀ a ∉ T, ψ0 a = Pi.single 0 1) :
    E (Ws W T 0) ψ = E S.Γ ψ0 * haf (Ws W T 0) (rst Tᶜ k) := by
  have hsym0 := Ws_symm hW.symm T 0
  have hblock : ∀ a b, ¬(a ∈ T ↔ b ∈ T) → Ws W T 0 a b = 0 := fun a b h => by simp [Ws, h]
  have hsupp : ∀ (ψ' : Fin (N + N) → ℕ → ℂ) (j : Fin (N + N) → ℕ), (∀ a ∉ T, ψ' a = Pi.single (j a) 1) →
      ∀ n : Fin (N + N) → ℕ, ∏ a, ψ' a (n a) ≠ 0 → rst Tᶜ n = rst Tᶜ j := by
    intro ψ' j hψ' n h
    funext a
    unfold rst
    split_ifs with ha
    · have h1 := prod_ne_zero_iff.1 h a (mem_univ a)
      rw [hψ' a (Finset.mem_compl.1 ha)] at h1
      by_contra h2
      exact h1 (Pi.single_eq_of_ne h2 _)
    · rfl
  have h00' : ∀ a ∉ T, ψ0 a = Pi.single ((0 : Fin (N + N) → ℕ) a) 1 := h00
  have hXi : E S.Γ ψ0 = E (Ws W T 0) ψ0 := by
    have e : ∀ n : Fin (N + N) → ℕ, (∏ a, ψ0 a (n a)) * haf S.Γ n = (∏ a, ψ0 a (n a)) * haf (Ws W T 0) n := by
      intro n
      by_cases h : ∏ a, ψ0 a (n a) = 0
      · rw [h, zero_mul, zero_mul]
      have hn : ∀ a ∉ T, n a = 0 := fun a ha => by
        have h2 := congrFun (hsupp ψ0 0 h00' n h) a
        rw [rst, rst, if_pos (Finset.mem_compl.2 ha), if_pos (Finset.mem_compl.2 ha)] at h2
        exact h2
      have hag : ∀ a ∈ T, ∀ b ∈ T, S.Γ a b = Ws W T 0 a b := fun a ha b hb => by
        rw [Ws, if_pos (iff_of_true ha hb), one_mul, hW.eq a ha b hb]
      rw [haf_congr S.Γ (Ws W T 0) S.symm hsym0 T hag n hn]
    exact tsum_congr e
  set v : Fin (N + N) → ℕ := rst Tᶜ k with hv
  have hvT : ∀ a ∈ T, v a = 0 := fun a ha => by simp [hv, rst, ha]
  have hsub : ∀ n : Fin (N + N) → ℕ, (∀ a ∉ T, n a = 0) →
      rst T (n + v) = n ∧ rst Tᶜ (n + v) = v ∧ ∏ a, ψ a ((n + v) a) = ∏ a, ψ0 a (n a) := by
    intro n hn
    refine ⟨?_, ?_, prod_congr rfl fun a _ => ?_⟩
    · funext a
      by_cases ha : a ∈ T
      · simp [rst, ha, hvT a ha]
      · simp [rst, ha, hn a ha]
    · funext a
      by_cases ha : a ∈ T
      · simp [rst, ha, hvT a ha]
      · simp [rst, ha, hn a ha, hv]
    · by_cases ha : a ∈ T
      · rw [Pi.add_apply, hvT a ha, add_zero, hin a ha]
      · have e1' : v a = k a := by simp [hv, rst, ha]
        rw [Pi.add_apply, hn a ha, zero_add, e1', hk a ha, h00 a ha, Pi.single_eq_same, Pi.single_eq_same]
  have hn0 : ∀ n : Fin (N + N) → ℕ, (∏ a, ψ0 a (n a)) * haf (Ws W T 0) n ≠ 0 → ∀ a ∉ T, n a = 0 := by
    intro n h a ha
    have := congrFun (hsupp ψ0 0 h00' n (left_ne_zero_of_mul h)) a
    simpa [rst, ha] using this
  rw [hXi]
  unfold E
  rw [← tsum_mul_right]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => (x : Fin (N + N) → ℕ) + v) ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (add_right_cancel h)
  · intro n hn
    rw [Function.mem_support] at hn
    have h1 := hsupp ψ k hk n (left_ne_zero_of_mul hn)
    have h2 : ∀ a ∉ T, rst T n a = 0 := fun a ha => by simp [rst, ha]
    have h3 : rst T n + v = n := by
      funext a
      by_cases ha : a ∈ T
      · simp [rst, ha, hvT a ha]
      · have := congrFun h1 a
        simp only [rst, Finset.mem_compl, ha, not_false_eq_true, if_true] at this
        simp [rst, ha, hv, this]
    obtain ⟨-, -, hp⟩ := hsub _ h2
    rw [h3] at hp
    have hf1 : haf (Ws W T 0) n = haf (Ws W T 0) (rst T n) * haf (Ws W T 0) v := by
      have := haf_factor _ hsym0 T hblock n
      rwa [h1] at this
    refine ⟨⟨rst T n, ?_⟩, h3⟩
    rw [Function.mem_support]
    intro hz
    apply hn
    rw [hp, hf1, ← mul_assoc, hz]
  · rintro ⟨n, hn⟩
    rw [Function.mem_support] at hn
    have h1 := hn0 n (left_ne_zero_of_mul hn)
    obtain ⟨e1', e2, e3⟩ := hsub n h1
    have hf1 : haf (Ws W T 0) (n + v) = haf (Ws W T 0) n * haf (Ws W T 0) v := by
      have := haf_factor _ hsym0 T hblock (n + v)
      rwa [e1', e2] at this
    simp only
    rw [e3, hf1, mul_assoc]

lemma F_zero (T : Finset (Fin N)) (W : Fin (N + N) → Fin (N + N) → ℂ) (hW : Good S.Γ S.δ W (Ts T))
    (k : Fin (N + N) → ℕ) :
    S.F (Ws W (Ts T) 0) T k = S.X T * haf (Ws W (Ts T) 0) (rst (Ts T)ᶜ k) := by
  unfold X F G
  rw [sum_mul]
  refine sum_congr rfl fun S' hS' => ?_
  rw [mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun R hR => ?_
  have hRT : R ⊆ T := (mem_powerset.1 hR).trans (mem_powerset.1 hS')
  have hout : ∀ a ∉ Ts T, vtx a ∉ R := fun a ha h => ha (mem_Ts.2 (hRT h))
  rw [mul_assoc, S.E_block (Ts T) W hW k (phiH S.u S.h T R k) (phiH S.u S.h T R 0)]
  · intro a ha
    simp only [phiH, if_pos (mem_Ts.1 ha)]
  · intro a ha
    simp only [phiH, if_neg (hout a ha), if_neg fun h => ha (mem_Ts.2 h)]
  · intro a ha
    simp only [phiH, if_neg (hout a ha), if_neg fun h => ha (mem_Ts.2 h), Pi.zero_apply]

/-! ## The derivative step -/

lemma E_update_smul (W : Fin (N + N) → Fin (N + N) → ℂ) (φ : Fin (N + N) → ℕ → ℂ) (c : Fin (N + N)) (t : ℂ)
    (v : ℕ → ℂ) : E W (Function.update φ c (fun m => t * v m)) = t * E W (Function.update φ c v) := by
  unfold E
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h : ∀ x, Function.update φ c (fun m => t * v m) x (n x) =
      (if x = c then t else 1) * Function.update φ c v x (n x) := by
    intro x
    by_cases hx : x = c
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne hx, if_neg hx, one_mul]
  simp only [h, prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ c), mul_assoc]

/-- The derivative in the direction `(c, d)` of one term. -/
lemma E_der2 (W : Fin (N + N) → Fin (N + N) → ℂ) (T R : Finset (Fin N)) (hR : R ⊆ T)
    (k : Fin (N + N) → ℕ) {c d : Fin (N + N)} (hc : c ∉ Ts T) (hd : d ∈ Ts T) :
    E W (der2 (phiH S.u S.h T R k) c d) =
      (k c : ℂ) * E W (Function.update (phiH S.u S.h T R (Function.update k c (k c - 1))) d
        (if vtx d ∈ R then der S.h else der S.u)) := by
  have hcR : vtx c ∉ R := fun h => hc (mem_Ts.2 (hR h))
  have hcT : vtx c ∉ T := fun h => hc (mem_Ts.2 h)
  have hcd : c ≠ d := fun e => hc (e ▸ hd)
  set φ := phiH S.u S.h T R k with hφ
  set v : ℕ → ℂ := if vtx d ∈ R then der S.h else der S.u with hv
  have hdv : der (φ d) = v := by
    rw [hv, hφ]; unfold phiH
    rw [if_pos (mem_Ts.1 hd)]
    split_ifs <;> rfl
  have hdc : der (φ c) = fun m => (k c : ℂ) * (Pi.single (k c - 1) 1 : ℕ → ℂ) m := by
    have : φ c = Pi.single (k c) 1 := by rw [hφ]; simp [phiH, hcR, hcT]
    rw [this]
    funext m
    unfold der
    by_cases hm : m + 1 = k c
    · have e : m = k c - 1 := by omega
      rw [hm, Pi.single_eq_same, e, Pi.single_eq_same]
      congr 1
      exact_mod_cast (show k c - 1 + 1 = k c by omega)
    · rw [Pi.single_eq_of_ne hm, mul_zero]
      by_cases h0 : k c = 0
      · simp [h0]
      · rw [Pi.single_eq_of_ne (by omega), mul_zero]
  have e2 : der2 φ c d = Function.update (Function.update φ c (der (φ c))) d (der (φ d)) := rfl
  have e3 : Function.update φ c (Pi.single (k c - 1) 1) = phiH S.u S.h T R (Function.update k c (k c - 1)) := by
    funext x
    by_cases hx : x = c
    · subst hx; simp [phiH, hcR, hcT]
    · rw [Function.update_of_ne hx, hφ]
      simp [phiH, Function.update_of_ne hx]
  rw [e2, hdv, hdc, Function.update_comm hcd, E_update_smul, Function.update_comm hcd.symm, e3]

lemma der_sum (W : Fin (N + N) → Fin (N + N) → ℂ) (T : Finset (Fin N)) (k : Fin (N + N) → ℕ)
    {c d : Fin (N + N)} (hc : c ∉ Ts T) (hd : d ∈ Ts T) (a0 a1 b0 b1 : ℕ → ℂ)
    (h : ∀ R : Finset (Fin N), ∀ k' : Fin (N + N) → ℕ,
      Function.update (phiH S.u S.h T R k') d (if vtx d ∈ R then der S.h else der S.u) =
        mark (phiH S.u S.h T R k') (vtx d) (if vtx d ∈ R then b0 else a0) (if vtx d ∈ R then b1 else a1)) :
    ∑ S' ∈ T.powerset, dK S.K S' * ∑ R ∈ S'.powerset, (-1) ^ R.card *
        E W (der2 (phiH S.u S.h T R k) c d) =
      (k c : ℂ) * S.Fo W T (Function.update k c (k c - 1)) (vtx d) a0 a1 b0 b1 := by
  unfold Fo
  rw [mul_sum]
  refine sum_congr rfl fun S' hS' => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun R hR => ?_
  have hRT : R ⊆ T := (mem_powerset.1 hR).trans (mem_powerset.1 hS')
  rw [S.E_der2 W T R hRT k hc hd, h]
  ring

/-- The functions of the derivative in the site `d`. -/
lemma der_funs (T : Finset (Fin N)) {d : Fin (N + N)} (hd : d ∈ Ts T) :
    ∃ a0 a1 b0 b1 : ℕ → ℂ, (∀ R : Finset (Fin N), ∀ k' : Fin (N + N) → ℕ,
        Function.update (phiH S.u S.h T R k') d (if vtx d ∈ R then der S.h else der S.u) =
          mark (phiH S.u S.h T R k') (vtx d) (if vtx d ∈ R then b0 else a0)
            (if vtx d ∈ R then b1 else a1)) ∧
      Adm S.ρ a0 ∧ Adm S.ρ a1 ∧ Adm S.ρ b0 ∧ Adm S.ρ b1 ∧ Nb2 S.ρ (pr a0 a1) (S.B * S.U) ∧
      Nb2 S.ρ (fun p => pr a0 a1 p - pr b0 b1 p) (S.B * S.U + S.Dh * S.Hh) := by
  have hρ0 := S.ρ0
  have hdT := mem_Ts.1 hd
  rcases site_cases d with e | e
  · refine ⟨der S.u, S.u, der S.h, S.h, fun R k' => ?_, S.adm_du, S.adm_u', S.adm_dh, S.adm_h,
      Nb2.mul hρ0 S.du_nb S.u_nb, Nb2.sub hρ0 (Nb2.mul hρ0 S.du_nb S.u_nb) (Nb2.mul hρ0 S.dh_nb S.h_nb)⟩
    set φ := phiH S.u S.h T R k' with hφ
    have h1 : (if vtx d ∈ R then S.h else S.u) = φ (s1 (vtx d)) := by
      simp [hφ, phiH, hdT]
    have h2 : (if vtx d ∈ R then der S.h else der S.u) = if vtx d ∈ R then der S.h else der S.u := rfl
    unfold mark
    rw [h1, ← e]
    have h3 : Function.update (Function.update φ d (if vtx d ∈ R then der S.h else der S.u))
        (s1 (vtx d)) (φ (s1 (vtx d))) =
        Function.update φ d (if vtx d ∈ R then der S.h else der S.u) := by
      have hne : s1 (vtx d) ≠ d := fun h => s1_ne_s0 _ _ (h.trans e)
      conv_lhs => rw [show φ (s1 (vtx d)) =
        Function.update φ d (if vtx d ∈ R then der S.h else der S.u) (s1 (vtx d)) from
          (Function.update_of_ne hne _ _).symm]
      exact Function.update_eq_self _ _
    rw [h3]
  · refine ⟨S.u, der S.u, S.h, der S.h, fun R k' => ?_, S.adm_u', S.adm_du, S.adm_h, S.adm_dh, ?_, ?_⟩
    · set φ := phiH S.u S.h T R k' with hφ
      have h1 : (if vtx d ∈ R then S.h else S.u) = φ (s0 (vtx d)) := by
        simp [hφ, phiH, hdT]
      unfold mark
      rw [h1, Function.update_eq_self, ← e]
    · rw [mul_comm]; exact Nb2.mul hρ0 S.u_nb S.du_nb
    · rw [mul_comm S.B, mul_comm S.Dh]
      exact Nb2.sub hρ0 (Nb2.mul hρ0 S.u_nb S.du_nb) (Nb2.mul hρ0 S.h_nb S.dh_nb)

set_option maxHeartbeats 1000000 in
lemma bound_step (T : Finset (Fin N)) (ih : ∀ T', T' ⊂ T → S.Step T')
    (hX : ∀ d ∈ T, ‖S.X (T.erase d)‖ ≤ 2 * ‖S.X T‖) : S.Bound T := by
  intro W k l hW hl hc
  have hρ0 := S.ρ_pos
  set A := Ts T with hA
  set X := ‖S.X T‖ with hXd
  set B' := S.B * S.U + 2 * (S.B * S.U + S.Dh * S.Hh) * S.κ with hB'
  set F : ℝ → ℝ := fun s => wt S.ρ A k fun a => s * l a with hF
  have hFnn : ∀ s, 0 ≤ s → 0 ≤ F s := fun s hs => S.wt_nonneg A k _ fun a => mul_nonneg hs (hl a)
  set g : ℝ → ℂ := fun s => S.F (Ws W A s) T k with hg
  set f : ℝ → ℂ := fun s => g s - g 0 with hf
  have hder0 := fun R : Finset (Fin N) => E_deriv hW.symm S.δ_pos hW.bd S.ρ_ge A (phiH S.u S.h T R k)
    (S.adm_phiH T R k) (S.adm_der_phiH T R k)
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_finsetSum _ fun S' _ => continuousOn_const.mul ?_
    exact continuousOn_finsetSum _ fun R _ => continuousOn_const.mul (hder0 R).1
  set D : Fin (N + N) → Fin (N + N) → ℝ → ℂ := fun c d s =>
    ∑ S' ∈ T.powerset, dK S.K S' * ∑ R ∈ S'.powerset, (-1) ^ R.card *
      E (Ws W A s) (der2 (phiH S.u S.h T R k) c d) with hD
  set g' : ℝ → ℂ := fun s => ∑ c ∈ Aᶜ, ∑ d ∈ A, W c d * D c d s with hg'
  have hder : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have h := HasDerivAt.fun_sum (u := T.powerset) fun S' _ =>
      (HasDerivAt.fun_sum (u := S'.powerset) fun R _ =>
        ((hder0 R).2 s hs).const_mul ((-1 : ℂ) ^ R.card)).const_mul (dK S.K S')
    refine h.congr_deriv ?_
    simp only [hg', hD, mul_sum]
    have swap : ∀ φ : Finset (Fin N) → Finset (Fin N) → Fin (N + N) → Fin (N + N) → ℂ,
        ∑ S' ∈ T.powerset, ∑ R ∈ S'.powerset, ∑ c ∈ Aᶜ, ∑ d ∈ A, φ S' R c d =
          ∑ c ∈ Aᶜ, ∑ d ∈ A, ∑ S' ∈ T.powerset, ∑ R ∈ S'.powerset, φ S' R c d := by
      intro φ
      have h1 : ∀ S' ∈ T.powerset, ∑ R ∈ S'.powerset, ∑ c ∈ Aᶜ, ∑ d ∈ A, φ S' R c d =
          ∑ c ∈ Aᶜ, ∑ d ∈ A, ∑ R ∈ S'.powerset, φ S' R c d := by
        intro S' _
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun c _ => sum_comm
    rw [swap]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun S' _ =>
      sum_congr rfl fun R _ => by ring
  have hB0 : 0 ≤ B' := by
    have h1 := S.B_nonneg
    have h2 := S.U_nonneg
    have h3 := S.Dh_nonneg
    have h4 := S.Hh_nonneg
    have h5 := S.κ_nonneg
    rw [hB']
    positivity
  have hterm : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ c ∈ Aᶜ, ∀ d ∈ A,
      ‖D c d s‖ ≤ 2 * X * B' / S.ρ * (F s * (k c / (1 + s * l c))) := by
    intro s hs c hcA d hd
    have hcA' : c ∉ A := Finset.mem_compl.1 hcA
    have hs1 : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hpos : 0 < 1 + s * l c := by have := mul_nonneg hs.1 (hl c); linarith
    have hFs := hFnn s hs.1
    obtain ⟨a0, a1, b0, b1, hfun, h0, h1, h2, h3, hα, hβ⟩ := S.der_funs T hd
    have hD' : D c d s = (k c : ℂ) * S.Fo (Ws W A s) T (Function.update k c (k c - 1)) (vtx d) a0 a1 b0 b1 :=
      S.der_sum (Ws W A s) T k hcA' hd a0 a1 b0 b1 hfun
    rw [hD']
    rcases Nat.eq_zero_or_pos (k c) with hk0 | hk0
    · rw [hk0, Nat.cast_zero, zero_mul, norm_zero, Nat.cast_zero, zero_div, mul_zero, mul_zero]
    obtain ⟨j, hj⟩ : ∃ j, k c = j + 1 := ⟨k c - 1, by omega⟩
    have hgood : Good S.Γ S.δ (Ws W A s) A := by
      refine ⟨Ws_symm hW.symm _ _, Bd_Ws hW.bd A hs1, fun a b => ?_, fun a ha b hb => ?_⟩
      · refine le_trans ?_ (hW.le a b)
        unfold Ws
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        split_ifs
        · simp
        · rwa [Complex.norm_real, Real.norm_eq_abs]
      · rw [Ws, if_pos (iff_of_true ha hb), one_mul, hW.eq a ha b hb]
    have hcp : ∀ a ∉ A, ∀ b ∈ A, ‖Ws W A s a b‖ ≤ s * l a * ‖S.Γ a b‖ := by
      intro a ha b hb
      rw [Ws, if_neg (by simp [ha, hb]), norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc a ha b hb) hs.1
    have hv : vtx d ∈ T := mem_Ts.1 hd
    set k' := Function.update k c (k c - 1) with hk'
    have h4 := S.Fo_bound T ih (Ws W A s) k' (fun a => s * l a) hgood (fun a => mul_nonneg hs.1 (hl a)) hcp hv
      a0 a1 b0 b1 h0 h1 h2 h3 _ _ hα hβ
    rw [← hA] at h4
    have hW' : 0 ≤ wt S.ρ A k' (fun a => s * l a) := S.wt_nonneg _ _ _ fun a => mul_nonneg hs.1 (hl a)
    have h5 : ‖S.Fo (Ws W A s) T k' (vtx d) a0 a1 b0 b1‖ ≤ 2 * X * B' * wt S.ρ A k' (fun a => s * l a) := by
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hW')
      rw [← hB']
      exact (mul_le_mul_of_nonneg_left (hX _ hv) hB0).trans_eq (by ring)
    have hwt : (k c : ℝ) * wt S.ρ A k' (fun a => s * l a) ≤ F s * (k c / (1 + s * l c)) / S.ρ := by
      set R := ∏ a ∈ Aᶜ.erase c, beta S.ρ (k a) * (1 + s * l a) ^ k a with hR
      have hR0 : 0 ≤ R := prod_nonneg fun a _ => mul_nonneg (beta_nonneg hρ0.le _)
        (pow_nonneg (by have := mul_nonneg hs.1 (hl a); linarith) _)
      have e1 : wt S.ρ A k' (fun a => s * l a) = beta S.ρ j * (1 + s * l c) ^ j * R := by
        unfold wt
        rw [← mul_prod_erase _ _ hcA]
        have e3 : k' c = j := by rw [hk', Function.update_self, hj]; rfl
        rw [e3, hR]
        congr 1
        refine prod_congr rfl fun a ha => ?_
        rw [hk', Function.update_of_ne (ne_of_mem_erase ha)]
      have e2 : F s = beta S.ρ (j + 1) * (1 + s * l c) ^ (j + 1) * R := by
        simp only [hF, wt]
        rw [← mul_prod_erase _ _ hcA, hj]
      have hsq : (1 : ℝ) ≤ Real.sqrt (j + 1) := Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have e3 : F s * (k c / (1 + s * l c)) =
          (beta S.ρ j * (1 + s * l c) ^ j * R) * (S.ρ * Real.sqrt (j + 1) * k c) := by
        rw [e2, beta_succ, pow_succ]
        field_simp
      rw [e1, e3, le_div_iff₀ hρ0]
      set Q := beta S.ρ j * (1 + s * l c) ^ j * R with hQ
      have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (beta_nonneg hρ0.le _) (pow_nonneg hpos.le _)) hR0
      have h6 : 0 ≤ Q * (S.ρ * k c) := mul_nonneg hQ0 (mul_nonneg hρ0.le (Nat.cast_nonneg _))
      have h7 := mul_le_mul_of_nonneg_left hsq h6
      linear_combination h7
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans ?_
    have h6 : 0 ≤ 2 * X * B' := mul_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) hB0
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hwt h6).trans_eq (by ring))
  -- the derivative of `f` is bounded by that of the weight
  have key : ‖f 1‖ ≤ X * (F 1 - F 0) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
      (f := f) (f' := g') (B := fun s => X * (F s - F 0))
      (B' := fun s => X * ∑ c ∈ Aᶜ, F s * (k c * l c / (1 + s * l c)))
      (hcont.sub continuousOn_const) (fun s hs => ?_) (by simp [hf]) ?_ (fun s hs => ?_)
      (fun s hs => ?_) (Set.right_mem_Icc.2 zero_le_one)
    · exact ((hder s ⟨by linarith [hs.1], hs.2⟩).sub_const _).hasDerivWithinAt
    · exact fun s hs => (((S.toSetup.hasDerivAt_wt A k l hl s hs.1).sub_const _).const_mul
        X).continuousAt.continuousWithinAt
    · exact (((S.toSetup.hasDerivAt_wt A k l hl s hs.1).sub_const _).const_mul X).hasDerivWithinAt
    · rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun c hcA => ?_)
      have hcA' : c ∉ A := Finset.mem_compl.1 hcA
      have hpos : 0 < 1 + s * l c := by have := mul_nonneg hs.1 (hl c); linarith
      set V := F s * (k c / (1 + s * l c)) with hV
      have hV0 : 0 ≤ V := mul_nonneg (hFnn s hs.1) (div_nonneg (Nat.cast_nonneg _) hpos.le)
      have h1 : ‖∑ d ∈ A, W c d * D c d s‖ ≤ (∑ d ∈ A, ‖S.Γ c d‖) * (l c * (2 * X * B' / S.ρ * V)) := by
        rw [sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        rw [norm_mul]
        refine (mul_le_mul (hc c hcA' d hd) (hterm s hs c hcA d hd) (norm_nonneg _)
          (mul_nonneg (hl c) (norm_nonneg _))).trans_eq ?_
        ring
      have h2 : ∑ d ∈ A, ‖S.Γ c d‖ ≤ S.L :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => norm_nonneg _).trans (S.row c)
      have h3 : 0 ≤ l c * (2 * X * B' / S.ρ * V) :=
        mul_nonneg (hl c) (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) hB0)
          hρ0.le) hV0)
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 h3).trans ?_)
      have h4 : 2 * S.L * B' / S.ρ ≤ 1 := (div_le_one hρ0).2 S.small'
      have h5 : 0 ≤ X * (l c * V) := mul_nonneg (norm_nonneg _) (mul_nonneg (hl c) hV0)
      calc S.L * (l c * (2 * X * B' / S.ρ * V))
          = (2 * S.L * B' / S.ρ) * (X * (l c * V)) := by ring
        _ ≤ 1 * (X * (l c * V)) := mul_le_mul_of_nonneg_right h4 h5
        _ = X * (F s * (k c * l c / (1 + s * l c))) := by rw [hV]; ring
  -- at `s = 0`
  have h0 : g 0 = S.X T * haf (Ws W A 0) (rst Aᶜ k) := S.F_zero T W hW k
  have hF0 : F 0 = ∏ a ∈ Aᶜ, beta S.ρ (k a) := by
    simp [hF, wt]
  have hhaf : ‖haf (Ws W A 0) (rst Aᶜ k)‖ ≤ F 0 := by
    refine (haf_bound S.δ_pos (Bd_Ws hW.bd A (by simp)) S.ρ_ge _).trans_eq ?_
    rw [hF0, ← prod_mul_prod_compl A]
    rw [prod_eq_one, one_mul]
    · exact prod_congr rfl fun a ha => by
        have := Finset.mem_compl.1 ha
        simp [rst, this]
    · intro a ha
      simp [rst, ha, beta_zero]
  have hF1 : F 1 = wt S.ρ A k l := by simp [hF]
  have h1 : S.F W T k = f 1 + g 0 := by
    simp [hf, hg, Ws_one]
  have h2 : ‖g 0‖ ≤ X * F 0 := by
    rw [h0, norm_mul]
    exact mul_le_mul_of_nonneg_left hhaf (norm_nonneg _)
  rw [h1, ← hF1]
  refine (norm_add_le _ _).trans ((add_le_add key h2).trans_eq ?_)
  ring

/-- The main induction. -/
lemma main (T : Finset (Fin N)) : S.Step T := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    have hr : ∀ v ∈ T, ‖S.X T - S.X (T.erase v)‖ ≤ 1 / 2 * ‖S.X (T.erase v)‖ := fun v hv =>
      (S.ratio T v hv ih).trans (mul_le_mul_of_nonneg_right S.small (norm_nonneg _))
    have hX : ∀ v ∈ T, ‖S.X (T.erase v)‖ ≤ 2 * ‖S.X T‖ := by
      intro v hv
      have h1 := hr v hv
      have h2 := norm_sub_norm_le (S.X (T.erase v)) (S.X T)
      rw [norm_sub_rev] at h2
      linarith
    refine ⟨?_, S.bound_step T ih hX, hX⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have h1 : E S.Γ (phiH S.u S.h ∅ ∅ 0) = 1 := by
        unfold E
        rw [tsum_eq_single 0]
        · simp [phiH, haf_zero]
        · intro n hn
          obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
          have : phiH S.u S.h ∅ ∅ 0 a (n a) = 0 := by
            simp only [phiH, Finset.notMem_empty, if_false]
            exact Pi.single_eq_of_ne ha _
          rw [prod_eq_zero (mem_univ a) this, zero_mul]
      have : S.X ∅ = 1 := by
        unfold X F G
        simp only [powerset_empty, sum_singleton, dK_empty, h1, card_empty, pow_zero, one_mul]
      rw [this]; exact one_ne_zero
    · intro h0
      have h1 := hX a ha
      rw [h0, norm_zero, mul_zero] at h1
      exact (ih _ (erase_ssubset ha)).1 (norm_le_zero_iff.1 h1)

lemma X_ne_zero (T : Finset (Fin N)) : S.X T ≠ 0 := (S.main T).1

lemma X_ratio (T : Finset (Fin N)) (v : Fin N) (hv : v ∈ T) :
    ‖S.X T - S.X (T.erase v)‖ ≤ (S.θ * S.U + S.θ + 2 * S.H * S.κ) * ‖S.X (T.erase v)‖ :=
  S.ratio T v hv fun T' _ => S.main T'

end HSetup

end

end HamiltonDecompositions.HamZero
