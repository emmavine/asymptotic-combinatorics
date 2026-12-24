module

public import TwoFactorizations.Steps
public import OneFactorizations.GaussEstimate.Tail

/-!
# The polynomial `Φ₂` as a permanent, and the integral representation of `Ik`

`Φ₂(x) = ∑_A ∏ x^A / A! = 4^(-k) per (x ⊗ J₂)`: the permutations of `2k` indices are counted by their type, the matrix
of the numbers of indices going from the block `i` to the block `j`.
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Nat Classical

noncomputable section

export OneFactorizations.GaussEstimate (sq)

variable {k N : ℕ}

/-! ## Doubling -/

/-- The block of an index of the doubled matrix. -/
def hb (r : Fin (k * 2)) : Fin k := (finProdFinEquiv.symm r).1

/-- `x ⊗ J₂`. -/
def dbl (x : Mat k) : Mat (k * 2) := fun p => x (hb p.1, hb p.2)

lemma sum_hb (f : Fin k → ℝ) : ∑ r : Fin (k * 2), f (hb r) = 2 * ∑ i, f i := by
  unfold hb
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin k × Fin 2 => f q.1), Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun i _ => by simp

lemma prod_hb (f : Fin k → ℝ) : ∏ r : Fin (k * 2), f (hb r) = (∏ i, f i) ^ 2 := by
  unfold hb
  rw [Equiv.prod_comp finProdFinEquiv.symm (fun q : Fin k × Fin 2 => f q.1), Fintype.prod_prod_type, ← prod_pow]
  exact prod_congr rfl fun i _ => by simp

lemma sum_dbl (g : ℝ → ℝ) (x : Mat k) : ∑ p, g (dbl x p) = 4 * ∑ p, g (x p) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h : ∀ r : Fin (k * 2), ∑ s : Fin (k * 2), g (dbl x (r, s)) = 2 * ∑ j, g (x (hb r, j)) := fun r =>
    sum_hb fun j => g (x (hb r, j))
  rw [sum_congr rfl fun r _ => h r, sum_hb fun i => 2 * ∑ j, g (x (i, j)), ← mul_sum]
  ring

lemma sq_dbl (x : Mat k) : sq (dbl x) = 4 * sq x := sum_dbl (fun a => a ^ 2) x

lemma sq_dbl_sub (x y : Mat k) : sq (dbl x - dbl y) = 4 * sq (x - y) := sum_dbl (fun a => a ^ 2) (x - y)

lemma dbl_one : dbl (1 : Mat k) = 1 := rfl

lemma dbl_smul (c : ℝ) (x : Mat k) : dbl (c • x) = c • dbl x := rfl

lemma continuous_dbl : Continuous (dbl (k := k)) := continuous_pi fun _ => continuous_apply _

/-! ## Equivalences over a base -/

lemma natCard_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {a // p a} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_equiv_over {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] (f : α → ι) (g : β → ι) (n : ι → ℕ)
    (hf : ∀ i, Nat.card {a // f a = i} = n i) (hg : ∀ i, Nat.card {b // g b = i} = n i) :
    Nat.card {e : α ≃ β // ∀ a, g (e a) = f a} = ∏ i, (n i)! := by
  have h : ∀ i, Fintype.card {a // f a = i} = Fintype.card {b // g b = i} := fun i => by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hf, hg]
  set e0 : α ≃ β := Equiv.ofFiberEquiv fun i => Fintype.equivOfCardEq (h i) with he0
  have h0 : ∀ a, g (e0 a) = f a := fun a => Equiv.ofFiberEquiv_map _ a
  have key : Nat.card {e : α ≃ β // ∀ a, g (e a) = f a} = Nat.card {s : Perm α // f ∘ s = f} := by
    refine Nat.card_congr (Equiv.subtypeEquiv ⟨fun e => e.trans e0.symm, fun s => s.trans e0, fun e => by ext; simp,
      fun s => by ext; simp⟩ fun e => ?_)
    simp only [coe_fn_mk]
    constructor
    · intro he
      funext a
      have := h0 (e0.symm (e a))
      rw [apply_symm_apply, he] at this
      exact this.symm
    · intro he a
      have h1 := congrFun he a
      have h2 := h0 (e0.symm (e a))
      rw [apply_symm_apply] at h2
      exact h2.trans h1
  rw [key, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card f]
  exact prod_congr rfl fun i _ => by rw [← hf i, Nat.card_eq_fintype_card]

/-! ## The type of a permutation -/

/-- The number of indices of the block `i` sent to the block `j`. -/
def cnt (σ : Perm (Fin (k * 2))) (i j : Fin k) : ℕ := (univ.filter fun r => hb r = i ∧ hb (σ r) = j).card

lemma card_hb (i : Fin k) : (univ.filter fun r : Fin (k * 2) => hb r = i).card = 2 := by
  have h := sum_hb (k := k) fun i' => if i' = i then (1 : ℝ) else 0
  rw [sum_boole, sum_ite_eq' univ i, if_pos (mem_univ _), mul_one] at h
  exact_mod_cast h

lemma cnt_le (σ : Perm (Fin (k * 2))) (i j : Fin k) : cnt σ i j < 3 :=
  Nat.lt_succ_of_le ((card_le_card fun r hr => by
    simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.1).trans_eq (card_hb i))

/-- The type of a permutation. -/
def ty (σ : Perm (Fin (k * 2))) : Fin k → Fin k → Fin 3 := fun i j => ⟨cnt σ i j, cnt_le σ i j⟩

lemma ty_val (σ : Perm (Fin (k * 2))) (i j : Fin k) : (ty σ i j).val = cnt σ i j := rfl

lemma ty_mem (σ : Perm (Fin (k * 2))) : ty σ ∈ degMats k := by
  unfold degMats
  rw [mem_filter]
  refine ⟨mem_univ _, fun i => ?_, fun j => ?_⟩
  · simp only [ty_val, cnt]
    have e := card_hb i
    rw [card_eq_sum_card_fiberwise (t := univ) (f := fun r => hb (σ r)) fun _ _ => mem_univ _] at e
    exact (sum_congr rfl fun j _ => by rw [filter_filter]).trans e
  · simp only [ty_val, cnt]
    have e : (univ.filter fun r : Fin (k * 2) => hb (σ r) = j).card = 2 :=
      (card_equiv σ fun r => by simp).trans (card_hb j)
    rw [card_eq_sum_card_fiberwise (t := univ) (f := fun r => hb r) fun _ _ => mem_univ _] at e
    refine (sum_congr rfl fun i _ => ?_).trans e
    rw [filter_filter]
    exact congrArg card (filter_congr fun r _ => and_comm)

/-- The number of permutations of a given type. -/
lemma card_ty {A : Fin k → Fin k → Fin 3} (hA : A ∈ degMats k) :
    (univ.filter fun σ : Perm (Fin (k * 2)) => ty σ = A).card * ∏ p : Fin k × Fin k, (A p.1 p.2).val ! = 4 ^ k := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hA
  let S := Σ p : Fin k × Fin k, Fin (A p.1 p.2).val
  have cS : ∀ (P : Fin k × Fin k → Prop), Nat.card {s : S // P s.1} = ∑ p, if P p then (A p.1 p.2).val else 0 := by
    intro P
    rw [natCard_filter, card_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : P p <;> simp [h]
  have c1 : ∀ i, Nat.card {s : S // s.1.1 = i} = 2 := by
    intro i
    rw [cS fun p => p.1 = i, Fintype.sum_prod_type, sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simpa using h1 i
  have c2 : ∀ j, Nat.card {s : S // s.1.2 = j} = 2 := by
    intro j
    rw [cS fun p => p.2 = j, Fintype.sum_prod_type_right, sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simpa using h2 j
  have c0 : ∀ p, Nat.card {s : S // s.1 = p} = (A p.1 p.2).val := by
    intro p
    rw [cS fun q => q = p, sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
    exact ite_eq_left rfl
  have cb : ∀ i : Fin k, Nat.card {r : Fin (k * 2) // hb r = i} = 2 := fun i => by
    rw [natCard_filter, card_hb]
  set E1 := univ.filter fun e : S ≃ Fin (k * 2) => ∀ s, hb (e s) = s.1.1 with hE1
  set E2 := univ.filter fun e : S ≃ Fin (k * 2) => ∀ s, hb (e s) = s.1.2 with hE2
  have n1 : E1.card = 2 ^ k := by
    rw [hE1, ← natCard_filter, card_equiv_over (fun s : S => s.1.1) hb (fun _ => 2) c1 cb]
    simp
  have n2 : E2.card = 2 ^ k := by
    rw [hE2, ← natCard_filter, card_equiv_over (fun s : S => s.1.2) hb (fun _ => 2) c2 cb]
    simp
  have tot : (E1 ×ˢ E2).card = 4 ^ k := by
    rw [card_product, n1, n2, ← mul_pow]
    norm_num
  have maps : ∀ q ∈ E1 ×ˢ E2, q.1.symm.trans q.2 ∈ univ.filter fun σ : Perm (Fin (k * 2)) => ty σ = A := by
    rintro ⟨e1, e2⟩ hq
    obtain ⟨q1, q2⟩ := mem_product.1 hq
    replace q1 : ∀ s, hb (e1 s) = s.1.1 := (mem_filter.1 q1).2
    replace q2 : ∀ s, hb (e2 s) = s.1.2 := (mem_filter.1 q2).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    funext i j
    refine Fin.ext ?_
    rw [ty_val, ← c0 (i, j), natCard_filter]
    unfold cnt
    symm
    refine card_equiv e1 fun s => ?_
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, trans_apply, symm_apply_apply, q1, q2, Prod.ext_iff]
  rw [← tot, card_eq_sum_card_fiberwise maps, sum_const_nat]
  intro σ hσ
  have hσ' := (mem_filter.1 hσ).2
  have cc : ∀ p : Fin k × Fin k, Nat.card {r : Fin (k * 2) // (hb r, hb (σ r)) = p} = (A p.1 p.2).val := by
    intro p
    rw [natCard_filter, ← hσ', ty_val]
    unfold cnt
    exact congrArg card (filter_congr fun r _ => by rw [Prod.ext_iff])
  rw [← card_equiv_over (fun s : S => s.1) (fun r => (hb r, hb (σ r))) (fun p => (A p.1 p.2).val) c0 cc, natCard_filter]
  refine card_bij' (fun q _ => q.1) (fun e _ => (e, e.trans σ)) ?_ ?_ ?_ ?_
  · rintro ⟨e1, e2⟩ hq
    obtain ⟨q0, q3⟩ := mem_filter.1 hq
    obtain ⟨q1, q2⟩ := mem_product.1 q0
    replace q1 := (mem_filter.1 q1).2
    replace q2 := (mem_filter.1 q2).2
    refine mem_filter.2 ⟨mem_univ _, fun s => ?_⟩
    have : σ (e1 s) = e2 s := by rw [← q3]; simp
    exact Prod.ext (q1 s) (by rw [this]; exact q2 s)
  · intro e he
    replace he := (mem_filter.1 he).2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun s => ?_⟩,
      mem_filter.2 ⟨mem_univ _, fun s => ?_⟩⟩, ?_⟩
    · exact congrArg Prod.fst (he s)
    · exact congrArg Prod.snd (he s)
    · ext r; simp
  · rintro ⟨e1, e2⟩ hq
    have q3 := (mem_filter.1 hq).2
    refine Prod.ext rfl ?_
    change e1.trans σ = e2
    rw [← q3]
    ext s; simp
  · intro e _
    rfl

/-! ## The monomials -/

/-- `∏ x^A / A!`. -/
def tm (x : Mat k) (A : Fin k → Fin k → Fin 3) : ℝ :=
  ∏ p : Fin k × Fin k, (((A p.1 p.2).val ! : ℝ))⁻¹ * x p ^ (A p.1 p.2).val

lemma tp_dbl (x : Mat k) (σ : Perm (Fin (k * 2))) :
    tp (dbl x) σ = ∏ p : Fin k × Fin k, x p ^ (ty σ p.1 p.2).val := by
  unfold tp dbl
  rw [← prod_fiberwise' univ (fun r => (hb r, hb (σ r))) x]
  refine prod_congr rfl fun p _ => ?_
  rw [prod_const, ty_val]
  unfold cnt
  congr 2

lemma tm_eq (x : Mat k) {A : Fin k → Fin k → Fin 3} (hA : A ∈ degMats k) :
    tm x A = ((4 : ℝ) ^ k)⁻¹ * ∑ σ ∈ univ.filter (fun σ : Perm (Fin (k * 2)) => ty σ = A), tp (dbl x) σ := by
  have h : ∀ σ ∈ univ.filter (fun σ : Perm (Fin (k * 2)) => ty σ = A), tp (dbl x) σ =
      ∏ p : Fin k × Fin k, x p ^ (A p.1 p.2).val := by
    intro σ hσ
    rw [tp_dbl, (mem_filter.1 hσ).2]
  have c := card_ty hA
  have c' : ((univ.filter fun σ : Perm (Fin (k * 2)) => ty σ = A).card : ℝ) *
      ∏ p : Fin k × Fin k, ((A p.1 p.2).val ! : ℝ) = 4 ^ k := by exact_mod_cast c
  have F0 : ∏ p : Fin k × Fin k, ((A p.1 p.2).val ! : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun p _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have C0 : ((univ.filter fun σ : Perm (Fin (k * 2)) => ty σ = A).card : ℝ) ≠ 0 := by
    intro e
    rw [e, zero_mul] at c'
    exact (pow_pos (by norm_num : (0:ℝ) < 4) k).ne c'
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, ← c']
  unfold tm
  rw [prod_mul_distrib, prod_inv_distrib]
  field_simp

/-- Sums over degree profiles are sums over tuples of permutations of `2k` indices. -/
lemma sum_profiles (x : Mat k) (Q : (Fin N → Fin k → Fin k → Fin 3) → Prop) :
    ∑ A ∈ (profiles N k).filter Q, ∏ v, tm x (A v) =
      (((4 : ℝ) ^ k)⁻¹) ^ N * ∑ P ∈ univ.filter (fun P : Fin N → Perm (Fin (k * 2)) => Q fun v => ty (P v)),
        ∏ v, tp (dbl x) (P v) := by
  have maps : ∀ P ∈ univ.filter (fun P : Fin N → Perm (Fin (k * 2)) => Q fun v => ty (P v)),
      (fun v => ty (P v)) ∈ (profiles N k).filter Q := fun P hP =>
    mem_filter.2 ⟨Fintype.mem_piFinset.2 fun v => ty_mem _, (mem_filter.1 hP).2⟩
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hA
  have h3 := Fintype.mem_piFinset.1 h1
  rw [prod_congr rfl fun v _ => tm_eq x (h3 v), prod_mul_distrib, Fin.prod_const, prod_univ_sum]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext P
  simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have e : (fun v => ty (P v)) = A := funext h
    exact ⟨e ▸ h2, e⟩
  · rintro ⟨-, h⟩ v
    exact congrFun h v

lemma sum_profiles_all (x : Mat k) :
    ∑ A ∈ profiles N k, ∏ v, tm x (A v) = (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N := by
  have h := sum_profiles (N := N) x fun _ => True
  simp only [filter_true] at h
  rw [h, ← per_pow, mul_pow]

/-! ## Integral representation -/

lemma prod_tm (x : Mat k) (A : Fin N → Fin k → Fin k → Fin 3) :
    (∏ v, tm x (A v)) * gw x = (∏ v, ∏ i, ∏ j, (((A v i j).val ! : ℝ))⁻¹) *
      ∏ p : Fin k × Fin k, (x p ^ cellM A p.1 p.2 * Real.exp (-(1 / 2) * x p ^ 2)) := by
  unfold tm
  simp only [prod_mul_distrib]
  rw [mul_assoc]
  congr 1
  · exact prod_congr rfl fun v _ => Fintype.prod_prod_type _
  · rw [gw, sq, mul_sum, Real.exp_sum]
    congr 1
    rw [prod_comm]
    exact prod_congr rfl fun p _ => by unfold cellM; rw [prod_pow_eq_pow_sum]

lemma gaussW_eq (A : Fin N → Fin k → Fin k → Fin 3) :
    gaussW A = (∏ v, ∏ i, ∏ j, (((A v i j).val ! : ℝ))⁻¹) * ∏ p : Fin k × Fin k, mom (cellM A p.1 p.2) := by
  unfold gaussW mom
  rw [Fintype.prod_prod_type]

lemma gaussW_nonneg (A : Fin N → Fin k → Fin k → Fin 3) : 0 ≤ gaussW A := by
  rw [gaussW_eq]
  refine mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
    (prod_nonneg fun _ _ => ?_)
  unfold mom
  split_ifs
  · positivity
  · exact le_rfl

lemma integrable_prod_tm (A : Fin N → Fin k → Fin k → Fin 3) :
    Integrable fun x : Mat k => (∏ v, tm x (A v)) * gw x := by
  simp only [prod_tm]
  exact (Integrable.fintype_prod (ι := Fin k × Fin k)
    (f := fun p y => y ^ cellM A p.1 p.2 * Real.exp (-(1 / 2) * y ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_moment _)).const_mul _

lemma integral_prod_tm (A : Fin N → Fin k → Fin k → Fin 3) :
    ∫ x : Mat k, (∏ v, tm x (A v)) * gw x = Real.sqrt (2 * Real.pi) ^ (k * k) * gaussW A := by
  simp only [prod_tm]
  rw [integral_const_mul]
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin k × Fin k)
    (fun p y => y ^ cellM A p.1 p.2 * Real.exp (-(1 / 2) * y ^ 2))
  simp only [integral_moment] at h
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [h, gaussW_eq]
  ring

/-- `I_k = E Φ₂(X)^N`. -/
theorem integral_phi_pow (N : ℕ) :
    ∫ x : Mat k, (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N * gw x = Real.sqrt (2 * Real.pi) ^ (k * k) * Ik N k := by
  simp only [← sum_profiles_all, sum_mul]
  rw [integral_finsetSum _ fun A _ => integrable_prod_tm A, Ik, mul_sum]
  exact sum_congr rfl fun A _ => integral_prod_tm A

lemma integrable_phi_pow (N : ℕ) :
    Integrable fun x : Mat k => (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N * gw x := by
  simp only [← sum_profiles_all, sum_mul]
  exact integrable_finsetSum _ fun A _ => integrable_prod_tm A

end

end TwoFactorizations.Gauss
