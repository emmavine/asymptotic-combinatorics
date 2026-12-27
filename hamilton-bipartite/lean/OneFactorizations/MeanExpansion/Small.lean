module

public import Mathlib

@[expose] public section

/-!
# The sums over `k ≤ 4` disjoint edges of a symmetric weight with zero row sums

`y` is a symmetric matrix with zero diagonal and zero row sums such that `y² = a + (a-1) y` off the
diagonal (the centred adjacency matrix of a regular graph). All identities are exact.
-/

namespace OneFactorizations.MeanExpansion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Weight (V : Type*) [Fintype V] [DecidableEq V] where
  y : V → V → ℝ
  a : ℝ
  symm : ∀ u v, y u v = y v u
  diag : ∀ u, y u u = 0
  row : ∀ u, ∑ v, y u v = 0
  sq : ∀ u v, u ≠ v → y u v ^ 2 = a + (a - 1) * y u v

variable (Y : Weight V) {k : ℕ}

/-- Sum over the injective placements of `k` edges avoiding `T`. -/
def Sk (k : ℕ) (T : Finset V) (W : (Fin k × Fin 2 → V) → ℝ) : ℝ :=
  ∑ x : Fin k × Fin 2 → V, if Function.Injective x ∧ ∀ s, x s ∉ T then W x else 0

def pr (x : Fin k × Fin 2 → V) : ℝ := ∏ e, Y.y (x (e, 0)) (x (e, 1))

/-- The sum over `k` disjoint ordered edges avoiding `T`. -/
def Fk (k : ℕ) (T : Finset V) : ℝ := Sk k T (pr Y)

def cons (u v : V) (x : Fin k × Fin 2 → V) : Fin (k + 1) × Fin 2 → V :=
  fun s => Fin.cases (if s.2 = 0 then u else v) (fun e => x (e, s.2)) s.1

@[simp] lemma cons_zero (u v : V) (x : Fin k × Fin 2 → V) (i : Fin 2) :
    cons u v x (0, i) = if i = 0 then u else v := rfl

@[simp] lemma cons_succ (u v : V) (x : Fin k × Fin 2 → V) (e : Fin k) (i : Fin 2) :
    cons u v x (e.succ, i) = x (e, i) := rfl

def consEquiv (k : ℕ) : (V × V) × (Fin k × Fin 2 → V) ≃ (Fin (k + 1) × Fin 2 → V) where
  toFun p := cons p.1.1 p.1.2 p.2
  invFun x := ((x (0, 0), x (0, 1)), fun s => x (s.1.succ, s.2))
  left_inv p := by
    obtain ⟨⟨u, v⟩, x⟩ := p
    rfl
  right_inv x := by
    funext ⟨e, i⟩
    refine Fin.cases ?_ (fun e => ?_) e
    · fin_cases i <;> rfl
    · rfl

lemma cons_valid (u v : V) (x : Fin k × Fin 2 → V) (T : Finset V) :
    (Function.Injective (cons u v x) ∧ ∀ s, cons u v x s ∉ T) ↔
      (u ∉ T ∧ v ∉ T ∧ u ≠ v) ∧
        (Function.Injective x ∧ ∀ s, x s ∉ insert u (insert v T)) := by
  constructor
  · rintro ⟨hi, hT⟩
    have hu : u ∉ T := hT (0, 0)
    have hv : v ∉ T := hT (0, 1)
    have huv : u ≠ v := fun h => by
      have := @hi (0, 0) (0, 1) h
      simp at this
    refine ⟨⟨hu, hv, huv⟩, fun s t h => ?_, fun s => ?_⟩
    · have := @hi (s.1.succ, s.2) (t.1.succ, t.2) h
      simp only [Prod.mk.injEq, Fin.succ_inj] at this
      exact Prod.ext this.1 this.2
    · rw [mem_insert, mem_insert, not_or, not_or]
      refine ⟨fun h => ?_, fun h => ?_, hT (s.1.succ, s.2)⟩
      · have := @hi (s.1.succ, s.2) (0, 0) h
        simp [Fin.succ_ne_zero] at this
      · have := @hi (s.1.succ, s.2) (0, 1) h
        simp [Fin.succ_ne_zero] at this
  · rintro ⟨⟨hu, hv, huv⟩, hi, hT⟩
    have hx : ∀ s, x s ≠ u ∧ x s ≠ v ∧ x s ∉ T := fun s => by
      have := hT s
      rw [mem_insert, mem_insert, not_or, not_or] at this
      exact this
    constructor
    · rintro ⟨e, i⟩ ⟨f, j⟩ h
      induction e using Fin.cases with
      | zero =>
        induction f using Fin.cases with
        | zero =>
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd (show u = v from h) huv
          · exact absurd (show v = u from h) huv.symm
          · rfl
        | succ f =>
          fin_cases i
          · exact absurd (show u = x (f, j) from h).symm (hx _).1
          · exact absurd (show v = x (f, j) from h).symm (hx _).2.1
      | succ e =>
        induction f using Fin.cases with
        | zero =>
          fin_cases j
          · exact absurd (show x (e, i) = u from h) (hx _).1
          · exact absurd (show x (e, i) = v from h) (hx _).2.1
        | succ f =>
          have := @hi (e, i) (f, j) h
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
    · rintro ⟨e, i⟩
      induction e using Fin.cases with
      | zero => fin_cases i; exacts [hu, hv]
      | succ e => exact (hx _).2.2

/-- Peel off the first edge. -/
lemma Sk_succ (T : Finset V) (W : (Fin (k + 1) × Fin 2 → V) → ℝ) :
    Sk (k + 1) T W = ∑ u, ∑ v, if u ∉ T ∧ v ∉ T ∧ u ≠ v then
      Sk k (insert u (insert v T)) (fun x => W (cons u v x)) else 0 := by
  unfold Sk
  rw [← (consEquiv k).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [consEquiv, Equiv.coe_fn_mk, cons_valid]
  split_ifs with h
  · simp only [h, not_false_eq_true, true_and, ne_eq]
  · simp only [h, false_and, if_false, sum_const_zero]

lemma Sk_zero (T : Finset V) (W : (Fin 0 × Fin 2 → V) → ℝ) : Sk 0 T W = W (fun s => s.1.elim0) := by
  unfold Sk
  rw [Fintype.sum_unique, if_pos ⟨fun s => s.1.elim0, fun s => s.1.elim0⟩]
  exact congrArg W (Subsingleton.elim _ _)

lemma pr_cons (u v : V) (x : Fin k × Fin 2 → V) : pr Y (cons u v x) = Y.y u v * pr Y x := by
  unfold pr
  rw [Fin.prod_univ_succ]
  rfl

lemma Sk_const_mul (T : Finset V) (c : ℝ) (W : (Fin k × Fin 2 → V) → ℝ) :
    Sk k T (fun x => c * W x) = c * Sk k T W := by
  unfold Sk
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_ite, mul_zero]

/-- The recursion, with a weight depending on the first edge. The distinctness of its two ends is
automatic. -/
lemma Sk_succ_pr (T : Finset V) (g : V → V → ℝ) :
    Sk (k + 1) T (fun x => pr Y x * g (x (0, 0)) (x (0, 1))) =
      ∑ u ∈ Tᶜ, ∑ v ∈ Tᶜ, Y.y u v * g u v * Fk Y k (insert u (insert v T)) := by
  rw [Sk_succ, ← sum_subset (subset_univ (Tᶜ))]
  swap
  · intro u _ hu
    refine sum_eq_zero fun v _ => if_neg fun h => hu (mem_compl.2 h.1)
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_subset (subset_univ (Tᶜ))]
  swap
  · intro v _ hv
    exact if_neg fun h => hv (mem_compl.2 h.2.1)
  refine sum_congr rfl fun v hv => ?_
  rw [mem_compl] at hu hv
  split_ifs with h
  · unfold Fk
    rw [← Sk_const_mul]
    congr 1
    funext x
    rw [pr_cons]
    simp only [cons_zero, if_true, one_ne_zero, if_false]
    ring
  · have : u = v := by
      by_contra hne
      exact h ⟨hu, hv, hne⟩
    rw [this, Y.diag, zero_mul, zero_mul]

lemma Fk_succ (T : Finset V) :
    Fk Y (k + 1) T = ∑ u ∈ Tᶜ, ∑ v ∈ Tᶜ, Y.y u v * Fk Y k (insert u (insert v T)) := by
  have h := Sk_succ_pr Y (k := k) T (fun _ _ => 1)
  simp only [mul_one] at h
  exact h

lemma Fk_zero (T : Finset V) : Fk Y 0 T = 1 := by
  unfold Fk
  rw [Sk_zero]
  simp [pr]

/-! ## Row sums -/

/-- `∑_u ∑_v y_uv² = N (N-1) a`. -/
def Q : ℝ := Fintype.card V * (Fintype.card V - 1) * Y.a

lemma row_compl (T : Finset V) (u : V) : ∑ v ∈ Tᶜ, Y.y u v = -∑ v ∈ T, Y.y u v := by
  have h := sum_compl_add_sum T (Y.y u)
  rw [Y.row] at h
  linarith

lemma sum_compl_eq (T : Finset V) (f : V → ℝ) : ∑ v ∈ Tᶜ, f v = ∑ v, f v - ∑ v ∈ T, f v := by
  have h := sum_compl_add_sum T f
  linarith

lemma sum_sq (u : V) : ∑ v, Y.y u v ^ 2 = (Fintype.card V - 1) * Y.a := by
  have h : ∀ v, Y.y u v ^ 2 = (Y.a + (Y.a - 1) * Y.y u v) - (if u = v then Y.a else 0) := by
    intro v
    split_ifs with h
    · subst h; rw [Y.diag]; ring
    · rw [Y.sq u v h, sub_zero]
  simp only [h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, Y.row, sum_const, sum_ite_eq, if_pos (mem_univ _),
    card_univ, nsmul_eq_mul]
  ring

lemma sum_sum_sq : ∑ u, ∑ v, Y.y u v ^ 2 = Q Y := by
  simp only [sum_sq]
  rw [sum_const, card_univ, nsmul_eq_mul, Q]
  ring

lemma sum_sum_y : ∑ u, ∑ v, Y.y u v = 0 := sum_eq_zero fun u _ => Y.row u

lemma F1_eq (T : Finset V) : Fk Y 1 T = ∑ u ∈ T, ∑ v ∈ T, Y.y u v := by
  rw [Fk_succ]
  simp only [Fk_zero, mul_one]
  rw [sum_congr rfl fun u _ => row_compl Y T u, sum_neg_distrib, sum_comm,
    sum_congr rfl fun v _ => sum_congr rfl fun u _ => Y.symm u v,
    sum_congr rfl fun v _ => row_compl Y T v, sum_neg_distrib, neg_neg]

/-- `C_uv = ∑_w y_uw y_vw`. -/
def Cw (u v : V) : ℝ := ∑ w, Y.y u w * Y.y v w

def T3 : ℝ := ∑ u, ∑ v, ∑ w, Y.y u v * Y.y v w * Y.y w u

def S4 : ℝ := ∑ u, ∑ v, Y.y u v ^ 4

def Hw : ℝ := ∑ u, ∑ v, Y.y u v ^ 2 * Cw Y u v

lemma F2_pair {u v : V} (huv : u ≠ v) :
    Fk Y 2 {u, v} = 2 * Q Y - 16 * ((Fintype.card V - 1) * Y.a) + 16 * Y.y u v ^ 2
      - 8 * Cw Y u v := by
  set T : Finset V := {u, v} with hT
  set e := Y.y u v with he
  have hTs : ∀ f : V → ℝ, ∑ w ∈ T, f w = f u + f v := fun f => sum_pair huv
  have hrow : ∀ w, ∑ z ∈ Tᶜ, Y.y w z = -(Y.y w u + Y.y w v) := by
    intro w
    rw [row_compl, hTs]
  have h1 : ∀ w ∈ Tᶜ, ∀ z ∈ Tᶜ, Y.y w z * Fk Y 1 (insert w (insert z T)) =
      Y.y w z * (2 * e + 2 * Y.y w z + 2 * (Y.y u w + Y.y v w) + 2 * (Y.y u z + Y.y v z)) := by
    intro w hw z hz
    rcases eq_or_ne w z with rfl | hwz
    · rw [Y.diag, zero_mul, zero_mul]
    rw [mem_compl] at hw hz
    have hz' : z ∉ T := hz
    have hw' : w ∉ insert z T := by
      rw [mem_insert, not_or]; exact ⟨hwz, hw⟩
    rw [F1_eq]
    simp only [sum_insert hw', sum_insert hz', hTs, Y.diag]
    rw [Y.symm z w, Y.symm w u, Y.symm w v, Y.symm z u, Y.symm z v, Y.symm v u, ← he]
    ring
  have a1 : ∑ w ∈ Tᶜ, ∑ z ∈ Tᶜ, Y.y w z = 2 * e := by
    have := F1_eq Y T
    rw [Fk_succ] at this
    simp only [Fk_zero, mul_one] at this
    rw [this]
    simp only [hTs, Y.diag]
    rw [Y.symm v u, ← he]
    ring
  have hR : ∀ w, ∑ z ∈ Tᶜ, Y.y w z ^ 2
      = (Fintype.card V - 1) * Y.a - (Y.y u w ^ 2 + Y.y v w ^ 2) := by
    intro w
    rw [sum_compl_eq, sum_sq, hTs, Y.symm w u, Y.symm w v]
  have a2 : ∑ w ∈ Tᶜ, ∑ z ∈ Tᶜ, Y.y w z ^ 2
      = Q Y - 4 * ((Fintype.card V - 1) * Y.a) + 2 * e ^ 2 := by
    simp only [hR]
    rw [sum_compl_eq]
    simp only [sum_sub_distrib, sum_add_distrib, sum_sq, sum_const, card_univ, nsmul_eq_mul, hTs,
      Y.diag]
    rw [Y.symm v u, ← he, Q]
    ring
  have a3 : ∑ w ∈ Tᶜ, (Y.y u w + Y.y v w) ^ 2
      = 2 * ((Fintype.card V - 1) * Y.a) + 2 * Cw Y u v - 2 * e ^ 2 := by
    have h : ∀ w, (Y.y u w + Y.y v w) ^ 2 = Y.y u w ^ 2 + Y.y v w ^ 2 + 2 * (Y.y u w * Y.y v w) :=
      fun w => by ring
    rw [sum_compl_eq, hTs]
    simp only [h, sum_add_distrib, sum_sq, ← mul_sum, Y.diag]
    rw [Y.symm v u, ← he, Cw]
    ring
  have a4 : ∑ w ∈ Tᶜ, ∑ z ∈ Tᶜ, Y.y w z * (Y.y u w + Y.y v w)
      = -∑ w ∈ Tᶜ, (Y.y u w + Y.y v w) ^ 2 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_mul, hrow, Y.symm w u, Y.symm w v]
    ring
  have a5 : ∑ w ∈ Tᶜ, ∑ z ∈ Tᶜ, Y.y w z * (Y.y u z + Y.y v z)
      = -∑ w ∈ Tᶜ, (Y.y u w + Y.y v w) ^ 2 := by
    rw [sum_comm, ← a4]
    exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [Y.symm z w]
  have h2 : ∀ w z, Y.y w z * (2 * e + 2 * Y.y w z + 2 * (Y.y u w + Y.y v w) + 2 * (Y.y u z + Y.y v z))
      = 2 * e * Y.y w z + 2 * Y.y w z ^ 2 + 2 * (Y.y w z * (Y.y u w + Y.y v w))
        + 2 * (Y.y w z * (Y.y u z + Y.y v z)) := fun w z => by ring
  rw [Fk_succ, sum_congr rfl fun w hw => sum_congr rfl fun z hz => h1 w hw z hz]
  simp only [h2, sum_add_distrib, ← mul_sum]
  rw [a1]
  simp only [mul_sum (s := Tᶜ)] at a2 a4 a5 ⊢
  simp only [← mul_sum]
  rw [a2, a4, a5, a3]
  ring

/-! ## The sums over one to four edges -/

lemma F1_empty : Fk Y 1 ∅ = 0 := by rw [F1_eq]; simp

lemma F2_empty : Fk Y 2 ∅ = 2 * Q Y := by
  rw [Fk_succ, compl_empty]
  have h : ∀ u v, Y.y u v * Fk Y 1 (insert u (insert v ∅)) = 2 * Y.y u v ^ 2 := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · rw [Y.diag]; ring
    have e : (insert u (insert v ∅) : Finset V) = {u, v} := rfl
    rw [e, F1_eq]
    simp only [sum_pair huv, Y.diag]
    rw [Y.symm v u]; ring
  simp only [h, ← mul_sum, sum_sum_sq]

lemma sum_y_cube : ∑ u, ∑ v, Y.y u v ^ 3 = (Y.a - 1) * Q Y := by
  have h : ∀ u v, Y.y u v ^ 3 = Y.a * Y.y u v + (Y.a - 1) * Y.y u v ^ 2 := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · rw [Y.diag]; ring
    have := Y.sq u v huv
    linear_combination (Y.y u v) * this
  simp only [h, sum_add_distrib, ← mul_sum, sum_sum_y, sum_sum_sq]
  ring

lemma sum_y_Cw : ∑ u, ∑ v, Y.y u v * Cw Y u v = T3 Y := by
  unfold Cw T3
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Y.symm w u]; ring

lemma pair_insert (u v : V) : (insert u (insert v ∅) : Finset V) = {u, v} := rfl

lemma F3_empty : Fk Y 3 ∅ = 16 * ((Y.a - 1) * Q Y) - 8 * T3 Y := by
  rw [Fk_succ, compl_empty]
  set c : ℝ := 2 * Q Y - 16 * ((Fintype.card V - 1) * Y.a) with hc
  have h : ∀ u v, Y.y u v * Fk Y 2 (insert u (insert v ∅))
      = c * Y.y u v + 16 * Y.y u v ^ 3 - 8 * (Y.y u v * Cw Y u v) := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · rw [Y.diag]; ring
    rw [pair_insert, F2_pair Y huv, hc]; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sum_y, sum_y_cube, sum_y_Cw]
  ring

lemma Hw_eq : Hw Y = -(Y.a * Q Y) + (Y.a - 1) * T3 Y := by
  have h : ∀ u v, Y.y u v ^ 2 * Cw Y u v
      = Y.a * Cw Y u v + (Y.a - 1) * (Y.y u v * Cw Y u v) - (if u = v then Y.a * Cw Y u u else 0) := by
    intro u v
    split_ifs with h
    · subst h; rw [Y.diag]; ring
    · rw [Y.sq u v h]; ring
  have h0 : ∑ u, ∑ v, Cw Y u v = 0 := by
    refine sum_eq_zero fun u _ => ?_
    unfold Cw
    rw [sum_comm]
    refine sum_eq_zero fun w _ => ?_
    rw [← mul_sum]
    have : ∑ v, Y.y v w = 0 := by
      rw [sum_congr rfl fun v _ => Y.symm v w, Y.row]
    rw [this, mul_zero]
  have h1 : ∑ u, Cw Y u u = Q Y := by
    rw [← sum_sum_sq]
    unfold Cw
    simp only [sq]
  unfold Hw
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true,
    sum_y_Cw, h0, h1]
  ring

/-! ## Four edges -/

/-- The slot permutations which permute the edges and flip some of them. -/
def slot (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Fin 2) : Fin 3 × Fin 2 ≃ Fin 3 × Fin 2 where
  toFun s := (σ s.1, s.2 + f s.1)
  invFun s := (σ.symm s.1, s.2 - f (σ.symm s.1))
  left_inv s := by simp
  right_inv s := by simp

def gq (p q : Fin 3 × Fin 2) : ℝ := Sk 3 ∅ fun x => pr Y x * Y.y (x p) (x q)

lemma gq_slot (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Fin 2) (p q : Fin 3 × Fin 2) :
    gq Y (slot σ f p) (slot σ f q) = gq Y p q := by
  unfold gq Sk
  refine Fintype.sum_equiv ((slot σ f).symm.arrowCongr (Equiv.refl V)) _ _ fun x => ?_
  have hx : ((slot σ f).symm.arrowCongr (Equiv.refl V)) x = x ∘ slot σ f := by
    funext s; simp [Equiv.arrowCongr]
  rw [hx]
  have hinj : Function.Injective (x ∘ slot σ f) ↔ Function.Injective x :=
    (slot σ f).injective_comp x
  have hpr : pr Y (x ∘ slot σ f) = pr Y x := by
    have h : ∀ e, Y.y (x (slot σ f (e, 0))) (x (slot σ f (e, 1)))
        = Y.y (x (σ e, 0)) (x (σ e, 1)) := by
      intro e
      have h2 : ∀ c : Fin 2, Y.y (x (σ e, 0 + c)) (x (σ e, 1 + c)) = Y.y (x (σ e, 0)) (x (σ e, 1)) := by
        intro c
        fin_cases c
        · rfl
        · exact Y.symm _ _
      exact h2 (f e)
    unfold pr
    simp only [Function.comp_apply, h]
    exact Equiv.prod_comp σ fun e => Y.y (x (e, 0)) (x (e, 1))
  simp only [hinj, hpr, Function.comp_apply, notMem_empty, not_false_eq_true, implies_true]

lemma slot_cross : ∀ p q : Fin 3 × Fin 2, p.1 ≠ q.1 →
    ∃ σ : Equiv.Perm (Fin 3), ∃ f : Fin 3 → Fin 2, slot σ f (0, 1) = p ∧ slot σ f (1, 0) = q := by
  unfold slot
  decide

lemma slot_same : ∀ p q : Fin 3 × Fin 2, p.1 = q.1 → p ≠ q →
    ∃ σ : Equiv.Perm (Fin 3), ∃ f : Fin 3 → Fin 2, slot σ f (0, 0) = p ∧ slot σ f (0, 1) = q := by
  unfold slot
  decide

lemma F4_slots : Fk Y 4 ∅ = ∑ p, ∑ q, gq Y p q := by
  have key : ∀ (k : ℕ) (T : Finset V), Fk Y (k + 1) T
      = Sk k T (fun x => pr Y x * Fk Y 1 (T ∪ univ.image x)) := by
    intro k
    induction k with
    | zero =>
      intro T
      rw [Sk_zero]
      simp [pr]
    | succ k ih =>
      intro T
      rw [Fk_succ, Sk_succ]
      rw [← sum_subset (subset_univ (Tᶜ))]
      swap
      · intro u _ hu
        refine sum_eq_zero fun v _ => if_neg fun h => hu (mem_compl.2 h.1)
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_subset (subset_univ (Tᶜ))]
      swap
      · intro v _ hv
        exact if_neg fun h => hv (mem_compl.2 h.2.1)
      refine sum_congr rfl fun v hv => ?_
      rw [mem_compl] at hu hv
      split_ifs with h
      · rw [ih, ← Sk_const_mul]
        congr 1
        funext x
        have e : T ∪ univ.image (cons u v x) = insert u (insert v T) ∪ univ.image x := by
          ext w
          simp only [mem_union, mem_image, mem_univ, true_and, mem_insert]
          constructor
          · rintro (hw | ⟨⟨e, i⟩, rfl⟩)
            · exact Or.inl (Or.inr (Or.inr hw))
            · induction e using Fin.cases with
              | zero =>
                fin_cases i
                exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl rfl))]
              | succ e => exact Or.inr ⟨(e, i), rfl⟩
          · rintro ((rfl | rfl | hw) | ⟨⟨e, i⟩, rfl⟩)
            · exact Or.inr ⟨(0, 0), rfl⟩
            · exact Or.inr ⟨(0, 1), rfl⟩
            · exact Or.inl hw
            · exact Or.inr ⟨(e.succ, i), rfl⟩
        rw [pr_cons, e, mul_assoc]
      · have : u = v := by
          by_contra hne
          exact h ⟨hu, hv, hne⟩
        rw [this, Y.diag, zero_mul]
  rw [key 3 ∅]
  unfold gq Sk
  have e : ∀ x : Fin 3 × Fin 2 → V,
      (if Function.Injective x ∧ ∀ s, x s ∉ (∅ : Finset V) then pr Y x * Fk Y 1 (∅ ∪ univ.image x)
        else 0) = ∑ p, ∑ q, if Function.Injective x ∧ ∀ s, x s ∉ (∅ : Finset V)
          then pr Y x * Y.y (x p) (x q) else 0 := by
    intro x
    split_ifs with h
    swap
    · simp
    rw [empty_union, F1_eq, sum_image fun a _ b _ hab => h.1 hab]
    simp only [sum_image fun a _ b _ hab => h.1 hab, mul_sum]
  rw [sum_congr rfl fun x _ => e x, sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

lemma F4_AB : Fk Y 4 ∅ = 6 * gq Y (0, 0) (0, 1) + 24 * gq Y (0, 1) (1, 0) := by
  have h : ∀ p q, gq Y p q = if p = q then 0 else
      if p.1 = q.1 then gq Y (0, 0) (0, 1) else gq Y (0, 1) (1, 0) := by
    intro p q
    split_ifs with h1 h2
    · subst h1
      simp [gq, Sk, Y.diag]
    · obtain ⟨σ, f, a, b⟩ := slot_same p q h2 h1
      rw [← a, ← b, gq_slot]
    · obtain ⟨σ, f, a, b⟩ := slot_cross p q h2
      rw [← a, ← b, gq_slot]
  rw [F4_slots, sum_congr rfl fun p _ => sum_congr rfl fun q _ => h p q]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Prod.mk.injEq,
    Fin.reduceEq, and_true, and_false, if_true, if_false]
  ring

lemma A_eq : gq Y (0, 0) (0, 1) = 2 * Q Y ^ 2 - 16 * ((Fintype.card V - 1) * Y.a) * Q Y
    + 16 * S4 Y - 8 * Hw Y := by
  unfold gq
  rw [Sk_succ_pr Y ∅ Y.y, compl_empty]
  set c : ℝ := 2 * Q Y - 16 * ((Fintype.card V - 1) * Y.a) with hc
  have h : ∀ u v, Y.y u v * Y.y u v * Fk Y 2 (insert u (insert v ∅))
      = c * Y.y u v ^ 2 + 16 * Y.y u v ^ 4 - 8 * (Y.y u v ^ 2 * Cw Y u v) := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · rw [Y.diag]; ring
    rw [pair_insert, F2_pair Y huv, hc]; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sum_sq]
  unfold S4 Hw
  rw [hc]; ring

/-! ## The paths of three edges -/

/-- The sum over the `4`-cycles with distinct vertices. -/
def C4 : ℝ := ∑ a, ∑ b, ∑ c, ∑ d,
  if c ≠ a ∧ d ≠ a ∧ d ≠ b then Y.y a b * Y.y b c * Y.y c d * Y.y d a else 0

/-- The paths `a b c d` with distinct vertices, weighted by `h`. -/
def Pt (h : V → V → V → V → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d,
  if c ≠ a ∧ d ≠ a ∧ d ≠ b then Y.y a b * Y.y b c * Y.y c d * h a b c d else 0

lemma Pt_add (h h' : V → V → V → V → ℝ) :
    Pt Y (fun a b c d => h a b c d + h' a b c d) = Pt Y h + Pt Y h' := by
  unfold Pt
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

/-- Summing over the last vertex. -/
lemma sum_last (a b c : V) :
    Y.y a b * Y.y b c * (∑ d, if c ≠ a ∧ d ≠ a ∧ d ≠ b then Y.y c d else 0)
      = Y.y a b * Y.y b c * (if c ≠ a then -(Y.y c a + Y.y c b) else 0) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [Y.diag]; ring
  congr 1
  split_ifs with hca
  swap
  · exact sum_eq_zero fun d _ => if_neg fun h => hca h.1
  have h : ∀ d, (if c ≠ a ∧ d ≠ a ∧ d ≠ b then Y.y c d else 0)
      = Y.y c d - (if d = a then Y.y c a else 0) - (if d = b then Y.y c b else 0) := by
    intro d
    by_cases h1 : d = a
    · subst h1; simp [hab]
    by_cases h2 : d = b
    · subst h2; simp [hab.symm]
    simp [hca, h1, h2]
  simp only [h, sum_sub_distrib, Y.row, sum_ite_eq', mem_univ, if_true]
  ring

/-- `P` with a weight not depending on the last vertex. -/
lemma Pt_three (g : V → V → V → ℝ) :
    Pt Y (fun a b c _ => g a b c)
      = ∑ a, ∑ b, ∑ c, Y.y a b * Y.y b c * (if c ≠ a then -(Y.y c a + Y.y c b) else 0) * g a b c := by
  unfold Pt
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← sum_last, mul_sum, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

lemma Hw_sum : ∑ a, ∑ b, ∑ c, Y.y a b ^ 2 * Y.y b c * Y.y c a = Hw Y := by
  unfold Hw Cw
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Y.symm c a]; ring

lemma sum_cycle (f : V → V → V → ℝ) : ∑ a, ∑ b, ∑ c, f b c a = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

lemma P_ab : Pt Y (fun a b _ _ => Y.y a b)
    = -Hw Y - Fintype.card V * ((Fintype.card V - 1) * Y.a) ^ 2 + S4 Y := by
  have h : ∀ a b c, Y.y a b * Y.y b c * (if c ≠ a then -(Y.y c a + Y.y c b) else 0) * Y.y a b
      = -(Y.y a b ^ 2 * Y.y b c * Y.y c a) - (Y.y b a ^ 2 * Y.y b c ^ 2)
        + (if c = a then Y.y a b ^ 4 else 0) := by
    intro a b c
    rcases eq_or_ne c a with rfl | hca
    · rw [if_neg (not_not.2 rfl), if_pos rfl, Y.diag, Y.symm b c]; ring
    rw [if_pos hca, if_neg hca, Y.symm c b, Y.symm b a]; ring
  rw [Pt_three]
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, Hw_sum, sum_ite_eq', mem_univ,
    if_true]
  have h2 : ∑ a, ∑ b, ∑ c, Y.y b a ^ 2 * Y.y b c ^ 2
      = Fintype.card V * ((Fintype.card V - 1) * Y.a) ^ 2 := by
    rw [sum_comm]
    have : ∀ b, ∑ a, ∑ c, Y.y b a ^ 2 * Y.y b c ^ 2 = ((Fintype.card V - 1) * Y.a) ^ 2 := by
      intro b
      rw [← sum_mul_sum, sum_sq, sq]
    simp only [this]
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  rfl

lemma P_bc : Pt Y (fun _ b c _ => Y.y b c) = -Hw Y + S4 Y := by
  have h : ∀ a b c, Y.y a b * Y.y b c * (if c ≠ a then -(Y.y c a + Y.y c b) else 0) * Y.y b c
      = -(Y.y b c ^ 2 * Y.y c a * Y.y a b) - Y.y b c ^ 3 * Y.y b a
        + (if c = a then Y.y b a ^ 4 else 0) := by
    intro a b c
    rcases eq_or_ne c a with rfl | hca
    · rw [if_neg (not_not.2 rfl), if_pos rfl, Y.diag, Y.symm c b]; ring
    rw [if_pos hca, if_neg hca, Y.symm c b, Y.symm a b]; ring
  rw [Pt_three]
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, if_true]
  have h1 : ∑ a, ∑ b, ∑ c, Y.y b c ^ 2 * Y.y c a * Y.y a b = Hw Y := by
    rw [← Hw_sum]
    exact sum_cycle fun b c a => Y.y b c ^ 2 * Y.y c a * Y.y a b
  have h2 : ∑ a, ∑ b, ∑ c, Y.y b c ^ 3 * Y.y b a = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    rw [← mul_sum, Y.row, mul_zero]
  have h3 : ∑ a, ∑ b, Y.y b a ^ 4 = S4 Y := by
    rw [sum_comm]; rfl
  rw [h1, h2, h3]
  ring

lemma P_ac : Pt Y (fun a _ c _ => Y.y a c) = -2 * Hw Y := by
  have h : ∀ a b c, Y.y a b * Y.y b c * (if c ≠ a then -(Y.y c a + Y.y c b) else 0) * Y.y a c
      = -(Y.y c a ^ 2 * Y.y a b * Y.y b c) - Y.y b c ^ 2 * Y.y c a * Y.y a b := by
    intro a b c
    rcases eq_or_ne c a with rfl | hca
    · rw [if_neg (not_not.2 rfl), Y.diag]; ring
    rw [if_pos hca, Y.symm c b, Y.symm a c]; ring
  rw [Pt_three]
  simp only [h, sum_sub_distrib, sum_neg_distrib]
  have h1 : ∑ a, ∑ b, ∑ c, Y.y b c ^ 2 * Y.y c a * Y.y a b = Hw Y := by
    rw [← Hw_sum]
    exact sum_cycle fun b c a => Y.y b c ^ 2 * Y.y c a * Y.y a b
  have h2 : ∑ a, ∑ b, ∑ c, Y.y c a ^ 2 * Y.y a b * Y.y b c = Hw Y := by
    rw [← Hw_sum]
    exact (sum_cycle fun a b c => Y.y c a ^ 2 * Y.y a b * Y.y b c).symm
  rw [h1, h2]
  ring

/-- Reversal of the path. -/
lemma Pt_rev (h : V → V → V → V → ℝ) : Pt Y h = Pt Y fun a b c d => h d c b a := by
  unfold Pt
  set f : V → V → V → V → ℝ := fun a b c d =>
    if c ≠ a ∧ d ≠ a ∧ d ≠ b then Y.y a b * Y.y b c * Y.y c d * h a b c d else 0 with hf
  have e : ∀ a b c d, (if c ≠ a ∧ d ≠ a ∧ d ≠ b then Y.y a b * Y.y b c * Y.y c d * h d c b a else 0)
      = f d c b a := by
    intro a b c d
    simp only [hf]
    refine ite_congr (propext ⟨fun ⟨x, y, z⟩ => ⟨z.symm, y.symm, x.symm⟩,
      fun ⟨x, y, z⟩ => ⟨z.symm, y.symm, x.symm⟩⟩) (fun _ => ?_) (fun _ => rfl)
    rw [Y.symm d c, Y.symm c b, Y.symm b a]; ring
  simp only [e]
  have key : ∑ p : V × V × V × V, f p.1 p.2.1 p.2.2.1 p.2.2.2
      = ∑ p : V × V × V × V, f p.2.2.2 p.2.2.1 p.2.1 p.1 := by
    refine (Fintype.sum_bijective (fun p : V × V × V × V => (p.2.2.2, p.2.2.1, p.2.1, p.1))
      (Function.Involutive.bijective fun p => rfl) _ _ fun p => rfl).symm
  simpa only [Fintype.sum_prod_type] using key

lemma B_eq : gq Y (0, 1) (1, 0) = -14 * Hw Y
    - 4 * (Fintype.card V * ((Fintype.card V - 1) * Y.a) ^ 2) + 6 * S4 Y + 2 * C4 Y := by
  have h1 : gq Y (0, 1) (1, 0) = Pt Y fun a b c d =>
      2 * (Y.y a b + Y.y b c + Y.y c d + Y.y a c + Y.y b d + Y.y a d) := by
    unfold gq
    rw [Sk_succ]
    unfold Pt
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have e : ∀ x : Fin 2 × Fin 2 → V,
        pr Y (cons u v x) * Y.y (cons u v x (0, 1)) (cons u v x (1, 0))
          = Y.y u v * (pr Y x * Y.y v (x (0, 0))) := by
      intro x
      have h10 : cons u v x (1, 0) = x (0, 0) := rfl
      have h01 : cons u v x (0, 1) = v := rfl
      rw [pr_cons, h10, h01]; ring
    split_ifs with h
    swap
    · symm
      refine sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
      have : u = v := by
        by_contra hne
        exact h ⟨notMem_empty _, notMem_empty _, hne⟩
      rw [this, Y.diag]
      simp
    have huv : u ≠ v := h.2.2
    simp only [e]
    rw [Sk_const_mul, Sk_succ_pr Y _ (fun c _ => Y.y v c), pair_insert, mul_sum,
      ← sum_subset (subset_univ ({u, v}ᶜ : Finset V))]
    swap
    · intro c _ hc
      rw [mem_compl, not_not, mem_insert, mem_singleton] at hc
      refine sum_eq_zero fun d _ => ?_
      split_ifs with h'
      swap
      · rfl
      rcases hc with rfl | rfl
      · exact absurd rfl h'.1
      · rw [Y.diag]; ring
    refine sum_congr rfl fun c hc => ?_
    rw [mem_compl, mem_insert, mem_singleton, not_or] at hc
    rw [mul_sum, ← sum_subset (subset_univ ({u, v}ᶜ : Finset V))]
    swap
    · intro d _ hd
      rw [mem_compl, not_not, mem_insert, mem_singleton] at hd
      refine if_neg fun h' => ?_
      rcases hd with rfl | rfl
      · exact h'.2.1 rfl
      · exact h'.2.2 rfl
    refine sum_congr rfl fun d hd => ?_
    rw [mem_compl, mem_insert, mem_singleton, not_or] at hd
    rw [if_pos ⟨hc.1, hd.1, hd.2⟩]
    rcases eq_or_ne c d with rfl | hcd
    · rw [Y.diag]; ring
    have hc' : c ∉ insert d ({u, v} : Finset V) := by
      rw [mem_insert, mem_insert, mem_singleton, not_or, not_or]
      exact ⟨hcd, hc⟩
    have hd' : d ∉ ({u, v} : Finset V) := by
      rw [mem_insert, mem_singleton, not_or]; exact hd
    rw [F1_eq]
    simp only [sum_insert hc', sum_insert hd', sum_pair huv, Y.diag]
    rw [Y.symm v u, Y.symm c u, Y.symm c v, Y.symm d u, Y.symm d v, Y.symm d c]
    ring
  have h2 : Pt Y (fun a b c d =>
        2 * (Y.y a b + Y.y b c + Y.y c d + Y.y a c + Y.y b d + Y.y a d))
      = 2 * (Pt Y (fun a b _ _ => Y.y a b) + Pt Y (fun _ b c _ => Y.y b c)
        + Pt Y (fun _ _ c d => Y.y c d) + Pt Y (fun a _ c _ => Y.y a c)
        + Pt Y (fun _ b _ d => Y.y b d) + Pt Y (fun a _ _ d => Y.y a d)) := by
    simp only [← Pt_add]
    unfold Pt
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  have h3 : Pt Y (fun _ _ c d => Y.y c d) = Pt Y (fun a b _ _ => Y.y a b) := by
    rw [Pt_rev]
    congr 1; funext a b c d; exact Y.symm _ _
  have h4 : Pt Y (fun _ b _ d => Y.y b d) = Pt Y (fun a _ c _ => Y.y a c) := by
    rw [Pt_rev]
    congr 1; funext a b c d; exact Y.symm _ _
  have h5 : Pt Y (fun a _ _ d => Y.y a d) = C4 Y := by
    unfold Pt C4
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    simp only [Y.symm a d]
  rw [h1, h2, h3, h4, h5, P_ab, P_bc, P_ac]
  ring

lemma F4_empty : Fk Y 4 ∅ = 12 * Q Y ^ 2
    - 192 * (Fintype.card V * ((Fintype.card V - 1) * Y.a) ^ 2)
    + 240 * S4 Y - 384 * Hw Y + 48 * C4 Y := by
  rw [F4_AB, A_eq, B_eq]
  unfold Q
  ring

end OneFactorizations.MeanExpansion
