module

public import Mathlib

@[expose] public section

/-!
# General lemmas taken from earlier formalizations

Pinsker's inequality for finite sums, and a few lemmas on finite sums, walks and permutations. They were written for
one-factorizations of the complete graph and keep their names; nothing here is about Latin squares.
-/

namespace Sequential

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

lemma pinsker {α : Type*} (s : Finset α) (p q : α → ℝ) (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (h1 : ∑ a ∈ s, p a = 1) (h2 : ∑ a ∈ s, q a ≤ 1) (hac : ∀ a ∈ s, 0 < p a → 0 < q a) :
    ∑ a ∈ s, |p a - q a| ≤ 2 * Real.sqrt (∑ a ∈ s, p a * Real.log (p a / q a)) := by
  set K := ∑ a ∈ s, p a * Real.log (p a / q a) with hK
  have pt : ∀ a ∈ s, 2 * p a - 2 * (Real.sqrt (p a) * Real.sqrt (q a)) ≤ p a * Real.log (p a / q a) := by
    intro a ha
    rcases (hp a ha).lt_or_eq with h | h
    swap
    · rw [← h]; simp
    have hqa := hac a ha h
    have x0 : 0 < Real.sqrt (p a) := Real.sqrt_pos.2 h
    have y0 : 0 < Real.sqrt (q a) := Real.sqrt_pos.2 hqa
    have l := Real.log_le_sub_one_of_pos (div_pos y0 x0)
    have e : Real.log (p a / q a) = -(2 * Real.log (Real.sqrt (q a) / Real.sqrt (p a))) := by
      rw [Real.log_div y0.ne' x0.ne', Real.log_sqrt h.le, Real.log_sqrt hqa.le, Real.log_div h.ne' hqa.ne']
      ring
    have ex : p a * (Real.sqrt (q a) / Real.sqrt (p a)) = Real.sqrt (p a) * Real.sqrt (q a) := by
      conv_lhs => arg 1; rw [← Real.mul_self_sqrt h.le]
      field_simp
    have := mul_le_mul_of_nonneg_left l h.le
    rw [mul_sub, mul_one, ex] at this
    rw [e]; linarith
  have hsum := sum_le_sum pt
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, ← hK] at hsum
  have sq : ∀ a ∈ s, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2
      = p a + q a - 2 * (Real.sqrt (p a) * Real.sqrt (q a)) := fun a ha => by
    rw [sub_sq, Real.sq_sqrt (hp a ha), Real.sq_sqrt (hq a ha)]; ring
  have sq' : ∀ a ∈ s, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2
      = p a + q a + 2 * (Real.sqrt (p a) * Real.sqrt (q a)) := fun a ha => by
    rw [add_sq, Real.sq_sqrt (hp a ha), Real.sq_sqrt (hq a ha)]; ring
  have A : ∑ a ∈ s, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 ≤ K := by
    rw [sum_congr rfl sq, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1]
    linarith
  have B : ∑ a ∈ s, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2 ≤ 4 := by
    rw [sum_congr rfl sq', sum_add_distrib, sum_add_distrib, ← mul_sum, h1]
    have c : ∑ a ∈ s, Real.sqrt (p a) * Real.sqrt (q a) ≤ ∑ a ∈ s, (p a + q a) / 2 := by
      refine sum_le_sum fun a ha => ?_
      have := sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a))
      rw [sq a ha] at this; linarith
    rw [← sum_div, sum_add_distrib, h1] at c
    linarith
  have K0 : 0 ≤ K := le_trans (sum_nonneg fun _ _ => sq_nonneg _) A
  have cs := sum_mul_sq_le_sq_mul_sq s (fun a => |Real.sqrt (p a) - Real.sqrt (q a)|)
    (fun a => Real.sqrt (p a) + Real.sqrt (q a))
  simp only [sq_abs] at cs
  have e : ∑ a ∈ s, |p a - q a|
      = ∑ a ∈ s, |Real.sqrt (p a) - Real.sqrt (q a)| * (Real.sqrt (p a) + Real.sqrt (q a)) := by
    refine sum_congr rfl fun a ha => ?_
    have e : p a - q a = (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) := by
      linear_combination -(Real.mul_self_sqrt (hp a ha)) + Real.mul_self_sqrt (hq a ha)
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [← e] at cs
  have h := cs.trans (mul_le_mul A B (sum_nonneg fun _ _ => sq_nonneg _) K0)
  refine le_of_sq_le_sq (h.trans (le_of_eq ?_)) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt K0]; ring

end

end Sequential

namespace OneFactorizations.Variance

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

variable {v M : ℕ}

/-- The number of vertices of `ψ` which lie in the image of `φ`. -/
def ov (φ ψ : Fin v ↪ Fin M) : ℕ := (univ.filter fun x => ψ x ∈ Set.range φ).card

lemma card_fixed (φ : Fin v ↪ Fin M) (S : Finset (Fin v)) (hM : 0 < M) :
    ((univ.filter fun ψ : Fin v ↪ Fin M => ∀ x ∈ S, ψ x ∈ Set.range φ).card : ℝ) ≤
      (v : ℝ) ^ S.card * (M : ℝ) ^ (v - S.card) := by
  let A : Fin v → Finset (Fin M) := fun x => if x ∈ S then univ.image φ else univ
  have h : (univ.filter fun ψ : Fin v ↪ Fin M => ∀ x ∈ S, ψ x ∈ Set.range φ).card ≤
      (Fintype.piFinset A).card := by
    refine card_le_card_of_injOn (fun ψ => (ψ : Fin v → Fin M)) (fun ψ hψ => ?_)
      (fun a _ b _ h => DFunLike.coe_injective h)
    rw [mem_coe, Fintype.mem_piFinset]
    intro x
    simp only [A]
    split
    · rename_i hx
      obtain ⟨y, hy⟩ := (mem_filter.1 hψ).2 x hx
      exact mem_image.2 ⟨y, mem_univ _, hy⟩
    · exact mem_univ _
  rw [Fintype.card_piFinset] at h
  have h2 : ∏ x, (A x).card ≤ v ^ S.card * M ^ (v - S.card) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun x => x ∈ S)]
    refine Nat.mul_le_mul ?_ ?_
    · rw [filter_univ_mem]
      refine prod_le_pow_card _ _ _ fun x hx => ?_
      simp only [A, if_pos hx]
      exact card_image_le.trans_eq (card_fin v)
    · refine (prod_le_pow_card _ _ M fun x hx => ?_).trans_eq ?_
      · simp only [A, if_neg (mem_filter.1 hx).2, card_univ, Fintype.card_fin, le_refl]
      · congr 1
        rw [filter_not, filter_univ_mem, card_sdiff_of_subset (subset_univ S), card_univ,
          Fintype.card_fin]
  exact_mod_cast h.trans h2

lemma card_ov (φ : Fin v ↪ Fin M) (k : ℕ) (hM : 0 < M) :
    ((univ.filter fun ψ : Fin v ↪ Fin M => k ≤ ov φ ψ).card : ℝ) ≤
      (v.choose k : ℝ) * ((v : ℝ) ^ k * (M : ℝ) ^ (v - k)) := by
  have h : (univ.filter fun ψ : Fin v ↪ Fin M => k ≤ ov φ ψ) ⊆
      (powersetCard k (univ : Finset (Fin v))).biUnion fun S =>
        univ.filter fun ψ : Fin v ↪ Fin M => ∀ x ∈ S, ψ x ∈ Set.range φ := by
    intro ψ hψ
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (mem_filter.1 hψ).2
    exact mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hc⟩,
      mem_filter.2 ⟨mem_univ _, fun x hx => (mem_filter.1 (hS hx)).2⟩⟩
  refine (Nat.cast_le.2 ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ ((v : ℝ) ^ k * (M : ℝ) ^ (v - k)) fun S hS => ?_).trans_eq ?_
  · have := card_fixed φ S hM
    rwa [(mem_powersetCard.1 hS).2] at this
  · rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end OneFactorizations.Variance

namespace OneFactorizations.CentredMoments

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

/-- The sum over the pairs of embeddings of `N^(number of common vertices)`. -/
lemma sum_pow_ov (v M : ℕ) (hM : 0 < M) (ψ : Fin v ↪ Fin M) :
    ∑ φ : Fin v ↪ Fin M, (M : ℝ) ^ Variance.ov ψ φ ≤
      (∑ k ∈ range (v + 1), (v.choose k : ℝ) * (v : ℝ) ^ k) * (M : ℝ) ^ v := by
  have hle : ∀ φ : Fin v ↪ Fin M, Variance.ov ψ φ ≤ v :=
    fun φ => (card_filter_le _ _).trans_eq (by simp)
  have e : ∀ φ : Fin v ↪ Fin M, (M : ℝ) ^ Variance.ov ψ φ ≤
      ∑ k ∈ range (v + 1), if k ≤ Variance.ov ψ φ then (M : ℝ) ^ k else 0 := by
    intro φ
    refine le_trans (by rw [if_pos le_rfl])
      (single_le_sum (f := fun k => if k ≤ Variance.ov ψ φ then (M : ℝ) ^ k else 0)
        (fun k _ => ?_) (mem_range.2 (Nat.lt_succ_of_le (hle φ))))
    split
    exacts [by positivity, le_rfl]
  refine (sum_le_sum fun φ _ => e φ).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Variance.card_ov ψ k hM) (by positivity)).trans_eq ?_
  have : (M : ℝ) ^ (v - k) * (M : ℝ) ^ k = (M : ℝ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← this]; ring

end

end OneFactorizations.CentredMoments

namespace OneFactorizations.Entropy

open Finset Filter Equiv
open scoped Classical Topology Nat

noncomputable section

variable {N n m l k : ℕ}

theorem prod_sub_lower {n e : ℕ} (he : e ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ e ≤ ∏ j ∈ range e, ((n : ℝ) - j) := by
  rcases Nat.eq_zero_or_pos e with h | h
  · simp [h]
  have he' : (0 : ℝ) < e := by exact_mod_cast h
  have hen : (e : ℝ) ≤ n := by exact_mod_cast he
  have hfac : ∏ j ∈ range e, ((e : ℝ) - j) = e.factorial := by
    have : ∀ j ∈ range e, ((e : ℝ) - j) = ((e - j : ℕ) : ℝ) := fun j hj => by
      rw [Nat.cast_sub (mem_range.1 hj).le]
    rw [prod_congr rfl this, ← Nat.cast_prod]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have h1 : ∏ j ∈ range e, ((n : ℝ) / e * ((e : ℝ) - j)) ≤ ∏ j ∈ range e, ((n : ℝ) - j) := by
    refine prod_le_prod₀ (fun j hj => ?_) (fun j _ => ?_)
    · have : (j : ℝ) ≤ e := by exact_mod_cast (mem_range.1 hj).le
      exact mul_nonneg (by positivity) (by linarith)
    · have hx : (1 : ℝ) ≤ n / e := by rw [le_div_iff₀ he']; linarith
      have e1 : (n : ℝ) / e * ((e : ℝ) - j) = n - (n / e) * j := by
        have := he'.ne'
        field_simp
      rw [e1]
      have := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) j)
      linarith
  rw [prod_mul_distrib, prod_const, card_range, hfac] at h1
  refine le_trans ?_ h1
  have h2 := Real.pow_div_factorial_le_exp (e : ℝ) he'.le e
  have h3 : Real.exp (e : ℝ) = Real.exp 1 ^ e := by
    rw [← Real.exp_nat_mul, mul_one]
  have hf : (0 : ℝ) < e.factorial := by exact_mod_cast Nat.factorial_pos e
  rw [h3, div_le_iff₀ hf] at h2
  rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) e)
  nlinarith [this]

theorem finRotate_reach (hm : 0 < m) (s t : Fin m) : ∃ j, (finRotate m)^[j] s = t := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h : ∀ j : ℕ, ((finRotate (m' + 1))^[j] s).val = (s.val + j) % (m' + 1) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt s.isLt]
    | succ j ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one',
        ← Nat.add_mod, add_assoc]
  refine ⟨m' + 1 - s.val + t.val, Fin.ext ?_⟩
  have hs := s.isLt
  rw [h, show s.val + (m' + 1 - s.val + t.val) = t.val + (m' + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

end

end OneFactorizations.Entropy

namespace OneFactorizations.MeanBound

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

variable {N j : ℕ}

/-- `‖B x‖^{2·2^m} ≤ ‖x‖^{2(2^m - 1)} ‖B^{2^m} x‖^2` for symmetric `B`. -/
lemma norm_pow_le {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ)
    (hB : B.transpose = B) (x : α → ℝ) (hx : ∑ u, x u ^ 2 = 1) (m : ℕ) :
    (∑ u, (B.mulVec x) u ^ 2) ^ 2 ^ m ≤ ∑ u, ((B ^ 2 ^ m).mulVec x) u ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    set C := B ^ 2 ^ m with hC
    have hCs : C.transpose = C := by rw [hC, Matrix.transpose_pow, hB]
    have e : B ^ 2 ^ (m + 1) = C * C := by rw [hC, ← pow_add, pow_succ, mul_two]
    have h1 : ∑ u, (C.mulVec x) u ^ 2 = ∑ u, x u * ((C * C).mulVec x) u := by
      have : dotProduct (C.mulVec x) (C.mulVec x) = dotProduct x ((C * C).mulVec x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x C, ← Matrix.mulVec_transpose, hCs]
      simpa [dotProduct, sq] using this
    have h2 := sum_mul_sq_le_sq_mul_sq univ x ((C * C).mulVec x)
    rw [← h1, hx, one_mul] at h2
    rw [e, pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _) ih 2).trans h2

/-- `‖B x‖^{2k} ≤ tr B^{2k} ‖x‖^{2k}`, `k = 2^m`. -/
lemma norm_pow_le_frob {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ)
    (hB : B.transpose = B) (x : α → ℝ) (hx : ∑ u, x u ^ 2 = 1) (m : ℕ) :
    (∑ u, (B.mulVec x) u ^ 2) ^ 2 ^ m ≤ (B ^ (2 ^ m + 2 ^ m)).trace := by
  refine (norm_pow_le B hB x hx m).trans ?_
  set C := B ^ 2 ^ m with hC
  have hCs : C.transpose = C := by rw [hC, Matrix.transpose_pow, hB]
  have h : ∀ u, (C.mulVec x) u ^ 2 ≤ ∑ v, C u v ^ 2 := by
    intro u
    have := sum_mul_sq_le_sq_mul_sq univ (fun v => C u v) x
    rw [hx, mul_one] at this
    exact this
  refine (sum_le_sum fun u _ => h u).trans_eq ?_
  rw [pow_add, ← hC, Matrix.trace]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun v _ => ?_
  have : C v u = C u v := by
    have := congrFun (congrFun hCs u) v
    exact this
  rw [this, sq]

/-- Powers as sums over walks. -/
lemma pow_apply_walk {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (m : ℕ) :
    ∀ u v : α, (B ^ (m + 1)) u v =
      ∑ w : Fin m → α, ∏ t : Fin (m + 1),
        B (Fin.cons (α := fun _ => α) u w t) (Fin.snoc (α := fun _ => α) w v t) := by
  induction m with
  | zero =>
    intro u v
    rw [show B ^ (0 + 1) = B from pow_one B, Fintype.sum_unique, Fin.prod_univ_one]
    rfl
  | succ m ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [ih x v, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Fin.prod_univ_succ (n := m + 1)]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    have e : (Fin.consEquiv fun _ : Fin (m + 1) => α) (x, w) = Fin.cons x w := rfl
    rw [e, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, Fin.cons_succ]

/-- A walk visits at most one more vertex than it uses edges. -/
lemma card_walk_le {α : Type*} [DecidableEq α] (m : ℕ) (z : Fin (m + 1) → α) :
    (univ.image z).card ≤ (univ.image fun t : Fin m => s(z t.castSucc, z t.succ)).card + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih fun t : Fin (m + 1) => z t.castSucc
    have ev : univ.image z = insert (z (Fin.last _)) (univ.image fun t : Fin (m + 1) => z t.castSucc) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨t, rfl⟩
        induction t using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast t => exact Or.inr ⟨t, rfl⟩
      · rintro (rfl | ⟨t, rfl⟩) <;> exact ⟨_, rfl⟩
    have ee : (univ.image fun t : Fin (m + 1) => s(z t.castSucc, z t.succ)) =
        insert s(z (Fin.last m).castSucc, z (Fin.last _))
          (univ.image fun t : Fin m => s(z t.castSucc.castSucc, z t.succ.castSucc)) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨t, rfl⟩
        induction t using Fin.lastCases with
        | last => exact Or.inl (by rw [Fin.succ_last])
        | cast t => exact Or.inr ⟨t, by rw [Fin.succ_castSucc]⟩
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨Fin.last m, by rw [Fin.succ_last]⟩
        · exact ⟨t.castSucc, by rw [Fin.succ_castSucc]⟩
    rw [ev, ee]
    by_cases hz : z (Fin.last _) ∈ univ.image fun t : Fin (m + 1) => z t.castSucc
    · rw [insert_eq_of_mem hz]
      exact h.trans (Nat.add_le_add_right (card_le_card (subset_insert _ _)) 1)
    · have hne : s(z (Fin.last m).castSucc, z (Fin.last _)) ∉
          univ.image fun t : Fin m => s(z t.castSucc.castSucc, z t.succ.castSucc) := by
        intro hm
        obtain ⟨t, _, ht⟩ := mem_image.1 hm
        have : z (Fin.last _) ∈ s(z t.castSucc.castSucc, z t.succ.castSucc) := by
          rw [ht]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.1 this with h' | h' <;>
          exact hz (mem_image.2 ⟨_, mem_univ _, h'.symm⟩)
      rw [card_insert_of_notMem hz, card_insert_of_notMem hne]
      exact Nat.add_le_add_right h 1

/-- `∑_z N^{-|image z|}` is bounded. -/
lemma sum_image_weight (hN : 0 < N) (m : ℕ) :
    ∑ z : Fin m → Fin N, ((N : ℝ) ^ (univ.image z).card)⁻¹ ≤ (m.factorial : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin N).sum_comp, Fintype.sum_prod_type_right]
    have key : ∀ z : Fin m → Fin N,
        ∑ x : Fin N, ((N : ℝ) ^ (univ.image (Fin.cons (α := fun _ => Fin N) x z)).card)⁻¹ ≤
          (m + 1) * ((N : ℝ) ^ (univ.image z).card)⁻¹ := by
      intro z
      set S := univ.image z with hS
      have im : ∀ x : Fin N, univ.image (Fin.cons (α := fun _ => Fin N) x z) = insert x S := by
        intro x
        ext y
        simp only [mem_image, mem_univ, true_and, mem_insert, hS]
        constructor
        · rintro ⟨t, rfl⟩
          cases t using Fin.cases with
          | zero => exact Or.inl rfl
          | succ t => exact Or.inr ⟨t, by rw [Fin.cons_succ]⟩
        · rintro (rfl | ⟨t, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t.succ, by rw [Fin.cons_succ]⟩
      simp only [im]
      have hSm : S.card ≤ m := card_image_le.trans (by simp)
      rw [← sum_add_sum_compl S]
      have a : ∑ x ∈ S, ((N : ℝ) ^ (insert x S).card)⁻¹ = S.card * ((N : ℝ) ^ S.card)⁻¹ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx => by rw [insert_eq_of_mem hx]
      have b : ∑ x ∈ Sᶜ, ((N : ℝ) ^ (insert x S).card)⁻¹ ≤ ((N : ℝ) ^ S.card)⁻¹ := by
        have e : ∀ x ∈ Sᶜ, ((N : ℝ) ^ (insert x S).card)⁻¹ =
            ((N : ℝ) ^ S.card)⁻¹ * (N : ℝ)⁻¹ := fun x hx => by
          rw [card_insert_of_notMem (mem_compl.1 hx), pow_succ, mul_inv]
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
        have hc : ((Sᶜ.card : ℕ) : ℝ) ≤ N := by
          have h := card_le_univ Sᶜ
          rw [Fintype.card_fin] at h
          exact_mod_cast h
        refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
        rw [mul_left_comm, mul_inv_cancel₀ hN0.ne', mul_one]
      rw [a]
      refine (add_le_add le_rfl b).trans ?_
      rw [add_one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hSm) (by positivity)) le_rfl
    refine (sum_le_sum fun z _ => key z).trans ?_
    rw [← mul_sum, Nat.factorial_succ]
    push_cast
    exact mul_le_mul_of_nonneg_left ih (by positivity)

end

end OneFactorizations.MeanBound

namespace OneFactorizations.SmallBlocks

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

variable {n k K : ℕ}

/-- Ordered pairs of compatible cells, counted once per unordered pair. -/
lemma card_compat (k : ℕ) :
    2 * (((univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card)
      = (k * k - k) ^ 2 := by
  set P := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2 with hP
  have h1 : P.card = (k * k - k) ^ 2 := by
    have e : (k * k - k) ^ 2 = ((univ : Finset (Fin k)).offDiag ×ˢ
        (univ : Finset (Fin k)).offDiag).card := by
      rw [card_product, offDiag_card, card_univ, Fintype.card_fin, sq]
    rw [e]
    refine card_bij' (fun p _ => (((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)))
      (fun q _ => (toLex (q.1.1, q.2.1), toLex (q.1.2, q.2.2)))
      (fun p hp => ?_) (fun q hq => ?_) (fun p _ => rfl) (fun q _ => rfl)
    · rw [hP, mem_filter] at hp
      simpa [mem_offDiag] using hp.2
    · rw [hP, mem_filter]
      simpa [mem_offDiag] using hq
  set Q := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2 with hQ
  have e1 : P.filter (fun p => p.1 < p.2) = Q := by
    rw [hP, hQ, filter_filter]
    exact filter_congr fun p _ => and_comm
  have e2 : (P.filter fun p => ¬ p.1 < p.2).card = Q.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => rfl) (fun p _ => rfl)
    · rw [hP, mem_filter, mem_filter] at hp
      rw [hQ, mem_filter]
      refine ⟨mem_univ _, lt_of_le_of_ne (le_of_not_gt hp.2) fun h => hp.1.2.1 ?_,
        hp.1.2.1.symm, hp.1.2.2.symm⟩
      change p.2 = p.1 at h
      rw [h]
    · rw [hQ, mem_filter] at hp
      rw [hP, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, hp.2.2.1.symm, hp.2.2.2.symm⟩, not_lt.2 hp.2.1.le⟩
  have h2 := card_filter_add_card_filter_not (s := P) (fun p => p.1 < p.2)
  rw [e1, e2, h1] at h2
  omega

end

end OneFactorizations.SmallBlocks

namespace OneFactorizations.SparseUpper

open Finset Filter Equiv
open scoped Classical Topology

noncomputable section

lemma ratio_chain (c : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (L : ℕ)
    (h : ∀ l < L, c l * a ≤ ((l : ℝ) + 1) * c (l + 1)) :
    ∀ l ≤ L, c 0 * (a ^ l / l.factorial) ≤ c l := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have h1 := ih (by omega)
    have h2 := h l (by omega)
    have l0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have e : c 0 * (a ^ (l + 1) / (l + 1).factorial)
        = (c 0 * (a ^ l / l.factorial)) * a / ((l : ℝ) + 1) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have : (l.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, div_le_iff₀ l0, mul_comm (c (l + 1))]
    exact (mul_le_mul_of_nonneg_right h1 ha).trans h2

lemma exp_partial {μ : ℝ} (hμ : 0 ≤ μ) (L T : ℕ) (h : 2 * μ + T ≤ L) :
    Real.exp μ * (1 - (1 / 2) ^ T) ≤ ∑ i ∈ range (L + 1), μ ^ i / i.factorial := by
  have ex : ∀ x : ℝ, Real.exp x = ∑' i, x ^ i / i.factorial := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have s1 := Real.summable_pow_div_factorial μ
  have s2 := Real.summable_pow_div_factorial (2 * μ)
  have split := s1.sum_add_tsum_nat_add (L + 1)
  rw [← ex] at split
  have tail : ∑' i, μ ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)
      ≤ (1 / 2) ^ (L + 1) * Real.exp (2 * μ) := by
    have t : ∀ i, μ ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)
        ≤ (1 / 2) ^ (L + 1) * ((2 * μ) ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)) := by
      intro i
      have e : (2 * μ) ^ (i + (L + 1)) = 2 ^ i * 2 ^ (L + 1) * μ ^ (i + (L + 1)) := by
        rw [mul_pow, ← pow_add]
      have e2 : (1 / 2 : ℝ) ^ (L + 1) * ((2 * μ) ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ))
          = 2 ^ i * (μ ^ (i + (L + 1)) / ((i + (L + 1)).factorial : ℝ)) := by
        rw [e, div_pow, one_pow]; field_simp
      rw [e2]
      exact le_mul_of_one_le_left (div_nonneg (pow_nonneg hμ _) (Nat.cast_nonneg _))
        (one_le_pow₀ one_le_two)
    have s3 := (summable_nat_add_iff (L + 1)).2 s2
    have s4 := (summable_nat_add_iff (L + 1)).2 s1
    refine (Summable.tsum_le_tsum t s4 (s3.mul_left _)).trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [ex (2 * μ), ← s2.sum_add_tsum_nat_add (L + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
      div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
  have small : (1 / 2 : ℝ) ^ (L + 1) * Real.exp μ ≤ (1 / 2) ^ T := by
    have h1 : Real.exp μ ≤ (2 : ℝ) ^ (2 * μ) := by
      rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
      have := Real.log_two_gt_d9
      nlinarith
    have h2 : (2 : ℝ) ^ (2 * μ) ≤ (2 : ℝ) ^ ((L : ℝ) - T) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h3 : (2 : ℝ) ^ ((L : ℝ) - T) = 2 ^ L / 2 ^ T := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    have h4 := (h1.trans h2).trans_eq h3
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    have : (1 / 2 : ℝ) ^ (L + 1) * (2 ^ L / 2 ^ T) = (1 / 2) ^ T * (1 / 2) := by
      rw [div_pow, div_pow, one_pow, one_pow, pow_succ 2 L]; field_simp
    rw [this]
    have : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    linarith
  have : (1 / 2 : ℝ) ^ (L + 1) * Real.exp (2 * μ) ≤ Real.exp μ * (1 / 2) ^ T := by
    have e : Real.exp (2 * μ) = Real.exp μ * Real.exp μ := by rw [two_mul, Real.exp_add]
    rw [e, mul_left_comm]
    exact mul_le_mul_of_nonneg_left small (Real.exp_pos _).le
  nlinarith

end

end OneFactorizations.SparseUpper
