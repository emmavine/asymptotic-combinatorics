module

public import Jackson.OrdLaw
public import Jackson.Potential
public import Jackson.Game

/-! # One round of the random phase

The potential of the unspent graph does not increase (after normalization), for a suitable deterministic reply. -/

@[expose] public section

namespace Jackson
open Finset Real Function Module
open scoped InnerProductSpace

/-- The boards: complete graphs on `D` points, and complete bipartite graphs with `D` points on each side. -/
def IsKind {V : Type} [Fintype V] (K : SimpleGraph V) (D : ℕ) : Prop :=
  (K = ⊤ ∧ Fintype.card V = D) ∨
    ∃ s : V → Bool, K = bip s ∧ (univ.filter fun x => s x = true).card = D ∧ (univ.filter fun x => s x = false).card = D

section Kind
variable {V : Type} [Fintype V] {K : SimpleGraph V} {D : ℕ}

lemma IsKind.card_le (h : IsKind K D) : D ≤ Fintype.card V := by
  rcases h with ⟨-, h⟩ | ⟨s, -, h, -⟩
  · exact h.ge
  · rw [← h]; exact card_le_univ _

lemma IsKind.le_card (h : IsKind K D) : Fintype.card V ≤ 2 * D := by
  rcases h with ⟨-, h⟩ | ⟨s, -, h1, h2⟩
  · omega
  · have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => s x = true)
    simp only [Bool.not_eq_true] at this
    rw [card_univ] at this; omega

open Classical in
lemma IsKind.deg (h : IsKind K D) (x : V) : (univ.filter fun y => K.Adj x y).card ≤ D := by
  rcases h with ⟨rfl, h⟩ | ⟨s, rfl, h1, h2⟩
  · rw [← h]; exact card_le_univ _
  · cases hx : s x
    · rw [← h1]; refine card_le_card fun y hy => ?_
      simp only [mem_filter, mem_univ, true_and, bip, hx] at hy ⊢; simpa using hy.symm
    · rw [← h2]; refine card_le_card fun y hy => ?_
      simp only [mem_filter, mem_univ, true_and, bip, hx] at hy ⊢; simpa using hy.symm

lemma IsKind.isBoard (h : IsKind K D) : IsBoard K := by
  rcases h with ⟨rfl, -⟩ | ⟨s, rfl, -⟩
  · exact isBoard_top
  · exact isBoard_bip s

end Kind

open Classical in
/-- The random reply on both boards. -/
theorem kindLaw {ε₀ : ℝ} (hε : 0 < ε₀) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (D : ℕ) (F : V → V) (H Z : SimpleGraph V) (d : ℝ), IsKind K D → Involutive F →
    (∀ x, F x ≠ x → K.Adj x (F x)) → (∀ x y, H.Adj x y → K.Adj x y) →
    log (Fintype.card V) ≤ 4 * log n ^ 2 → 2 ≤ d → ε₀ * log n ^ 2 ≤ log (d / 2) →
    d ≤ D → Fintype.card V ≤ 2 * (univ.filter fun x => F x ≠ x).card →
    3 * log (Fintype.card V) ≤ d / (1024 * n ^ 2) → (n : ℝ) ≤ Fintype.card V →
    (∀ x, F x ≠ x → |((univ.filter fun y => Usable F H Z x y).card : ℝ) - d| ≤ d / (4 * n)) →
    (∀ A B : Finset V, Disjoint A B → (eb H A B : ℝ) ≤ d * (A.card * B.card / D + (A.card + B.card) / 200)) →
    ∃ ν, ReplyLaw F H Z ν ∧ ∀ x y, Usable F H Z x y → |pr ν x y - 1 / d| ≤ 2 / (√n * d) := by
  obtain ⟨n₁, h1⟩ := ordLaw hε
  obtain ⟨n₂, h2⟩ := pairLaw hε
  refine ⟨max n₁ (max n₂ 1), fun n hn V _ _ K D F H Z d hK hF bF hH hu hd hd1 hdD hfr hn1 hn2 hdeg hexp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have N1 : (1:ℝ) ≤ n := by exact_mod_cast hn.2.2
  have d0 : 0 < d := by linarith
  have hfr' : (Fintype.card V : ℝ) ≤ 2 * (univ.filter fun x => F x ≠ x).card := by exact_mod_cast hfr
  rcases hK with ⟨rfl, hD⟩ | ⟨s, rfl, hs1, hs2⟩
  · refine h1 n hn.1 V F H Z d hF hu d0 hd1 ?_ hn1 hn2 hdeg (by rw [hD]; exact hexp)
    exact hdD.trans (by rw [← hD]; exact hfr')
  · have cross : ∀ x, F x ≠ x → s (F x) ≠ s x := fun x hx => (bF x hx).symm
    have hKD : IsKind (bip s) D := Or.inr ⟨s, rfl, hs1, hs2⟩
    have ent : 2 * Fintype.card (Ent F s) = (univ.filter fun x => F x ≠ x).card := by
      rw [Fintype.card_subtype, two_mul]
      have e2 : (univ.filter fun x => F x ≠ x ∧ s x = true).card = (univ.filter fun x => F x ≠ x ∧ ¬ s x = true).card := by
        refine card_bij (fun x _ => F x) (fun x hx => ?_) (fun a _ b _ h => hF.injective h) (fun y hy => ⟨F y, ?_, hF y⟩)
        · simp only [mem_filter, mem_univ, true_and] at hx ⊢
          have := cross x hx.1; rw [hx.2] at this
          exact ⟨by rw [hF]; exact hx.1.symm, this⟩
        · simp only [mem_filter, mem_univ, true_and] at hy ⊢
          have := cross y hy.1
          refine ⟨by rw [hF]; exact hy.1.symm, ?_⟩
          by_contra h'; exact this (by rw [Bool.eq_false_iff.2 h', Bool.eq_false_iff.2 hy.2])
      have e3 := card_filter_add_card_filter_not (s := univ.filter fun x => F x ≠ x) (fun x => s x = true)
      rw [filter_filter, filter_filter, ← e2] at e3
      exact e3
    have ent' : 2 * (Fintype.card (Ent F s) : ℝ) = (univ.filter fun x => F x ≠ x).card := by exact_mod_cast ent
    have c1 : (Fintype.card (Ent F s) : ℝ) ≤ D := by
      rw [Fintype.card_subtype, ← hs1]
      exact Nat.cast_le.2 (card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)
    have c2 : (D : ℝ) ≤ Fintype.card V := Nat.cast_le.2 hKD.card_le
    have c3 : (Fintype.card V : ℝ) = 2 * D := by
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => s x = true)
      simp only [Bool.not_eq_true] at this
      rw [card_univ, hs1, hs2] at this
      have h' : Fintype.card V = 2 * D := by omega
      exact_mod_cast h'
    obtain ⟨ν, v1, v2⟩ := h2 n hn.2.1 V F s H Z d D hF cross
      (le_trans (log_le_log (by linarith) (c1.trans c2)) hu) d0
      (hd1.trans (log_le_log (by linarith) (by linarith))) (by linarith) c1 (fun x hx => by
        have := hdeg x hx
        have e : (univ.filter fun y => s y ≠ s x ∧ Usable F H Z x y) = univ.filter fun y => Usable F H Z x y := by
          ext y; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨(hH x y h.2.2.1).symm, h⟩⟩
        rw [e]
        refine this.trans (div_le_div_of_nonneg_left d0.le (by linarith) (by linarith)))
      (fun A B hAB => (hexp A B hAB).trans (mul_le_mul_of_nonneg_left (by
        have : (0:ℝ) ≤ A.card + B.card := by positivity
        linarith) d0.le))
    refine ⟨ν, v1, fun x y hxy => ((v2 x y hxy).2 (hH x y hxy.2.2.1)).trans ?_⟩
    refine div_le_div_of_nonneg_right (by norm_num) (by positivity)

section Kernel
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The operator with matrix `k`. -/
noncomputable def op (k : V → V → ℝ) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (Matrix.of k)

lemma op_apply (k : V → V → ℝ) (x : EuclideanSpace ℝ V) (i : V) : op k x i = ∑ j, k i j * x j := by
  change (Matrix.of k).mulVec x i = _
  simp [Matrix.mulVec, dotProduct]

lemma op_inner (k : V → V → ℝ) (x y : EuclideanSpace ℝ V) : ⟪x, op k y⟫_ℝ = ∑ i, ∑ j, k i j * (x i * y j) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [op_apply]
  simp only [RCLike.inner_apply, conj_trivial, sum_mul]
  exact sum_congr rfl fun j _ => by ring

lemma op_symm {k : V → V → ℝ} (h : ∀ i j, k i j = k j i) : (op k).IsSymmetric := fun x y => by
  rw [real_inner_comm, op_inner, op_inner, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]; ring

lemma op_sub (k k' : V → V → ℝ) (x : EuclideanSpace ℝ V) : op k x - op k' x = op (fun i j => k i j - k' i j) x := by
  ext i; simp only [PiLp.sub_apply, op_apply, ← sum_sub_distrib, sub_mul]

lemma normsq (x : EuclideanSpace ℝ V) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma op_norm {k : V → V → ℝ} (h : ∀ i j, k i j = k j i) {r : ℝ} (hr : ∀ i, ∑ j, |k i j| ≤ r) (x : EuclideanSpace ℝ V) :
    ‖op k x‖ ^ 2 ≤ r ^ 2 * ‖x‖ ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨i₀⟩⟩
  · simp [normsq]
  have r0 : 0 ≤ r := (sum_nonneg fun _ _ => abs_nonneg _).trans (hr i₀)
  rw [normsq, normsq]
  have h1 : ∀ i, op k x i ^ 2 ≤ r * ∑ j, |k i j| * x j ^ 2 := fun i => by
    rw [op_apply]
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun j => √|k i j|) (fun j => √|k i j| * |x j|)
    simp only [mul_pow, sq_abs, sq_sqrt (abs_nonneg _)] at this
    refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun _ _ => by positivity)))
    rw [← sq_abs (∑ j, k i j * x j)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))) 2
    rw [abs_mul, ← mul_assoc, mul_self_sqrt (abs_nonneg _)]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ r0
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (le_of_eq (sum_congr rfl fun i _ => by rw [h])).trans (hr j)

lemma quad_row {k : V → V → ℝ} (h : ∀ i j, k i j = k j i) {r : ℝ} (hr : ∀ i, ∑ j, |k i j| ≤ r) (x : EuclideanSpace ℝ V) :
    |⟪x, op k x⟫_ℝ| ≤ r * ‖x‖ ^ 2 := by
  rw [op_inner, normsq]
  have s1 : ∑ i, ∑ j, |k i j| * x i ^ 2 ≤ r * ∑ i, x i ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have s2 : ∑ i, ∑ j, |k i j| * x j ^ 2 ≤ r * ∑ i, x i ^ 2 := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h])) s1
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_)
  have : ∑ i, ∑ j, |k i j * (x i * x j)| ≤ ∑ i, ∑ j, (|k i j| * x i ^ 2 / 2 + |k i j| * x j ^ 2 / 2) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by
      rw [abs_mul, abs_mul, ← sq_abs (x i), ← sq_abs (x j)]
      nlinarith [abs_nonneg (k i j), mul_nonneg (abs_nonneg (k i j)) (sq_nonneg (|x i| - |x j|))]
  refine this.trans ?_
  simp only [sum_add_distrib, ← sum_div]
  linarith

lemma quad_frob {k : V → V → ℝ} {r : ℝ} (r0 : 0 ≤ r) (hr : ∑ i, ∑ j, k i j ^ 2 ≤ r ^ 2) (x : EuclideanSpace ℝ V) :
    |⟪x, op k x⟫_ℝ| ≤ r * ‖x‖ ^ 2 := by
  rw [op_inner]
  have := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) (fun z => k z.1 z.2) (fun z => x z.1 * x z.2)
  simp only [Fintype.sum_prod_type] at this
  have e : ∑ i, ∑ j, (x i * x j) ^ 2 = (‖x‖ ^ 2) ^ 2 := by
    rw [normsq, sq (∑ i, x i ^ 2), sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e] at this
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact this.trans (mul_le_mul_of_nonneg_right hr (by positivity))

end Kernel

section Graph
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- Adjacency matrix. -/
noncomputable def adj (H : SimpleGraph V) (x y : V) : ℝ := if H.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma adj_symm (H : SimpleGraph V) (x y : V) : adj H x y = adj H y x := by
  by_cases h : H.Adj x y
  · simp [adj, h, h.symm]
  · have : ¬ H.Adj y x := fun h' => h h'.symm
    simp [adj, h, this]

open Classical in
/-- Degree. -/
noncomputable def dg (H : SimpleGraph V) (x : V) : ℕ := (univ.filter fun y => H.Adj x y).card

omit [DecidableEq V] in
lemma sum_adj (H : SimpleGraph V) (x : V) : ∑ y, adj H x y = dg H x := by simp [adj, dg]

/-- Normalized deviation of the unspent graph. -/
noncomputable def dev (K : SimpleGraph V) (D : ℕ) (θ d : ℝ) (H : SimpleGraph V) (x y : V) : ℝ :=
  θ * (adj H x y / d - adj K x y / D)

omit [Fintype V] [DecidableEq V] in
lemma dev_symm (K : SimpleGraph V) (D : ℕ) (θ d : ℝ) (H : SimpleGraph V) (x y : V) : dev K D θ d H x y = dev K D θ d H y x := by
  simp only [dev, adj_symm _ x y]

/-- The invariant. -/
def PotOK (K : SimpleGraph V) (D : ℕ) (θ : ℝ) (d : ℕ) (H : SimpleGraph V) : Prop :=
  d * pot2 (op (dev K D θ d H)) (op_symm (dev_symm K D θ d H)) ≤ 6 * (Fintype.card V : ℝ) ^ 2

/-- Few edges between two sets, from the potential. -/
lemma edges_of_pot {K : SimpleGraph V} {D : ℕ} {θ ρ : ℝ} {d : ℕ} {H : SimpleGraph V} (hd : 1 ≤ d) (hθ : 0 < θ) (hD : 0 < D)
    (hP : PotOK K D θ d H) (hρ : log (6 * (Fintype.card V : ℝ) ^ 2) ≤ θ * ρ) (hV : 0 < Fintype.card V) (A B : Finset V)
    (hAB : Disjoint A B) : (eb H A B : ℝ) ≤ d * (A.card * B.card / D + ρ * (A.card + B.card) / 2) := by
  classical
  have d0 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set T := op (dev K D θ d H) with hT
  have hTs := op_symm (dev_symm K D θ d H)
  have v0 : (0:ℝ) < Fintype.card V := by exact_mod_cast hV
  have fr : 0 < finrank ℝ (EuclideanSpace ℝ V) := by simpa using hV
  have pp : 0 < pot2 T hTs := by
    have := pot_nonneg (negs hTs)
    have h2 : 0 < pot T hTs := sum_pos (fun _ _ => exp_pos _) ⟨⟨0, fr⟩, mem_univ _⟩
    rw [pot2]; linarith
  have pb : pot2 T hTs ≤ 6 * (Fintype.card V : ℝ) ^ 2 := by
    refine le_trans ?_ hP
    exact le_mul_of_one_le_left pp.le d0
  have q : ∀ x, |⟪x, T x⟫_ℝ| ≤ θ * ρ * ‖x‖ ^ 2 := fun x =>
    (le_pot2 hTs x fr).trans (mul_le_mul_of_nonneg_right ((log_le_log pp pb).trans hρ) (sq_nonneg _))
  let f : ℝ → EuclideanSpace ℝ V := fun c => WithLp.toLp 2 fun x => (if x ∈ A then 1 else 0) + c * (if x ∈ B then 1 else 0)
  have fa : ∀ c x, f c x = (if x ∈ A then 1 else 0) + c * (if x ∈ B then 1 else 0) := fun c x => rfl
  have nf : ∀ c, c ^ 2 = 1 → ‖f c‖ ^ 2 = A.card + B.card := fun c hc => by
    rw [normsq]
    have : ∀ x, f c x ^ 2 = (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) := fun x => by
      rw [fa]
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B
      · exact absurd h2 (disjoint_left.1 hAB h1)
      · simp [h1, h2]
      · simp [h1, h2, hc]
      · simp [h1, h2]
    simp [this, sum_add_distrib]
  have pol : ⟪f 1, T (f 1)⟫_ℝ - ⟪f (-1), T (f (-1))⟫_ℝ = 4 * ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y := by
    rw [hT, op_inner, op_inner, ← sum_sub_distrib]
    have e1 : ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y = ∑ x, ∑ y, dev K D θ d H x y * ((if x ∈ A then 1 else 0) * if y ∈ B then 1 else 0) := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ A), show univ.filter (· ∈ A) = A by ext; simp]
      rw [sum_eq_zero (s := univ.filter fun x => x ∉ A) fun x hx => by simp [(mem_filter.1 hx).2], add_zero]
      refine sum_congr rfl fun x hx => ?_
      simp [hx]
    have e2 : ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y = ∑ x, ∑ y, dev K D θ d H x y * ((if x ∈ B then 1 else 0) * if y ∈ A then 1 else 0) := by
      rw [e1, sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [dev_symm]; ring
    have : 4 * ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y = 2 * ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y + 2 * ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y := by ring
    rw [this]; nth_rw 1 [e1]; rw [e2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [fa]; ring
  have b1 := (abs_le.1 (q (f 1))).2
  have b2 := (abs_le.1 (q (f (-1)))).1
  rw [nf 1 (by norm_num)] at b1
  rw [nf (-1) (by norm_num)] at b2
  have b3 : ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y ≤ θ * (ρ * (A.card + B.card) / 2) := by linarith
  have e3 : ∑ x ∈ A, ∑ y ∈ B, dev K D θ d H x y = θ * ((eb H A B : ℝ) / d - (∑ x ∈ A, ∑ y ∈ B, adj K x y) / D) := by
    simp only [dev, ← mul_sum, sum_sub_distrib, ← sum_div]
    congr 3
    rw [eb, card_filter, Nat.cast_sum, sum_product]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj]
  rw [e3] at b3
  have b4 := le_of_mul_le_mul_left b3 hθ
  have b5 : ∑ x ∈ A, ∑ y ∈ B, adj K x y ≤ A.card * B.card := by
    have : ∑ x ∈ A, ∑ y ∈ B, adj K x y ≤ ∑ x ∈ A, ∑ y ∈ B, (1:ℝ) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => by unfold adj; split_ifs <;> norm_num
    simpa using this
  have b6 : (∑ x ∈ A, ∑ y ∈ B, adj K x y) / D ≤ A.card * B.card / D := div_le_div_of_nonneg_right b5 (Nat.cast_nonneg _)
  have b7 : (eb H A B : ℝ) / d ≤ A.card * B.card / D + ρ * (A.card + B.card) / 2 := by linarith
  rw [div_le_iff₀ (by linarith)] at b7
  linarith

end Graph
end Jackson
