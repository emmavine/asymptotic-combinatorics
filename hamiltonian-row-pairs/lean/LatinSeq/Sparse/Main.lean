module

public import LatinSeq.Sparse.Switch
public import LatinSeq.Common

@[expose] public section

/-!
# `SparseUpper`
-/

namespace LatinSeq.Sparse

open Finset Equiv Filter
open OneFactorizations.SparseUpper (ratio_chain exp_partial)
open scoped Classical Topology

noncomputable section

variable {n k m : ℕ}

/-! ## Simple configurations from labelled regular graphs -/

/-- The edges, seen from the columns and from the symbols. -/
def flipE (G : Bip n) : (Σ x, {y // G x y}) ≃ (Σ y, {x // G x y}) where
  toFun e := ⟨e.2.1, e.1, e.2.2⟩
  invFun e := ⟨e.2.1, e.1, e.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma regs_mul_le (n k : ℕ) : (regs n k).card * k.factorial ^ (2 * n) ≤ (cls n k 0).card := by
  have en : ∀ (G : regs n k) (x : Fin n), Nonempty (Fin k ≃ {y // G.1 x y}) := by
    intro G x
    refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    rw [Fintype.card_subtype]
    exact (mem_filter.1 G.2).2.1 x
  have en' : ∀ (G : regs n k) (y : Fin n), Nonempty (Fin k ≃ {x // G.1 x y}) := by
    intro G y
    refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    rw [Fintype.card_subtype]
    exact (mem_filter.1 G.2).2.2 y
  let ε : ∀ (G : regs n k) (x : Fin n), Fin k ≃ {y // G.1 x y} := fun G x => Classical.choice (en G x)
  let ε' : ∀ (G : regs n k) (y : Fin n), Fin k ≃ {x // G.1 x y} := fun G y => Classical.choice (en' G y)
  let A : ∀ (G : regs n k) (_ : Fin n → Perm (Fin k)), HE n k ≃ Σ x, {y // G.1 x y} := fun G π =>
    (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm.trans (Equiv.sigmaCongrRight fun x => (π x).trans (ε G x))
  let B : ∀ (G : regs n k) (_ : Fin n → Perm (Fin k)), HE n k ≃ Σ y, {x // G.1 x y} := fun G ρ =>
    (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm.trans (Equiv.sigmaCongrRight fun y => (ρ y).trans (ε' G y))
  let F : regs n k × (Fin n → Perm (Fin k)) × (Fin n → Perm (Fin k)) → Perm (HE n k) := fun p =>
    ((A p.1 p.2.1).trans (flipE p.1.1)).trans (B p.1 p.2.2).symm
  have hA : ∀ G π x i, A G π (x, i) = ⟨x, ε G x (π x i)⟩ := fun _ _ _ _ => rfl
  have hB : ∀ G ρ y j, B G ρ (y, j) = ⟨y, ε' G y (ρ y j)⟩ := fun _ _ _ _ => rfl
  have FB : ∀ p h, B p.1 p.2.2 (F p h) = flipE p.1.1 (A p.1 p.2.1 h) := fun p h =>
    Equiv.apply_symm_apply _ _
  have fst : ∀ p x i, (F p (x, i)).1 = (ε p.1 x (p.2.1 x i)).1 := by
    intro p x i
    have h := congrArg Sigma.fst (FB p (x, i))
    exact h
  have mem : ∀ p, F p ∈ cls n k 0 := by
    intro p
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Nat.mul_zero, card_eq_zero, dts, filter_eq_empty_iff]
    rintro ⟨⟨x, i⟩, ⟨x', j⟩⟩ - ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h2
    rw [fst, fst] at h3
    have := (p.2.1 x).injective ((ε p.1 x).injective (Subtype.ext h3))
    exact h1 (by rw [this])
  have adj : ∀ p x y, p.1.1 x y ↔ ∃ i, (F p (x, i)).1 = y := by
    intro p x y
    constructor
    · intro h
      refine ⟨(p.2.1 x).symm ((ε p.1 x).symm ⟨y, h⟩), ?_⟩
      rw [fst]
      simp
    · rintro ⟨i, rfl⟩
      rw [fst]
      exact (ε p.1 x (p.2.1 x i)).2
  have inj : Function.Injective fun p => (⟨F p, mem p⟩ : cls n k 0) := by
    rintro ⟨G, π, ρ⟩ ⟨G', π', ρ'⟩ h
    have h : F (G, π, ρ) = F (G', π', ρ') := congrArg Subtype.val h
    have hG : G = G' := by
      refine Subtype.ext ?_
      funext x y
      exact propext (by rw [adj (G, π, ρ), adj (G', π', ρ'), h])
    subst hG
    have hπ : π = π' := by
      funext x
      refine Equiv.ext fun i => ?_
      have h1 := congrArg (fun σ : Perm (HE n k) => (σ (x, i)).1) h
      simp only [fst] at h1
      exact (ε G x).injective (Subtype.ext h1)
    subst hπ
    have hρ : ρ = ρ' := by
      funext y
      refine Equiv.ext fun j => ?_
      obtain ⟨g, hg⟩ := (F (G, π, ρ)).surjective (y, j)
      have h1 := FB (G, π, ρ) g
      have h2 := FB (G, π, ρ') g
      rw [← h, hg] at h2
      rw [hg] at h1
      have h3 := h1.trans h2.symm
      dsimp only at h3
      rw [hB, hB] at h3
      exact (ε' G y).injective (eq_of_heq (Sigma.mk.inj h3).2)
    rw [hρ]
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, ← pow_add, ← two_mul] at this
  exact this

/-! ## The ratio -/

lemma dbl_ratio (hn : 0 < n) (hk : 1 ≤ k) {ρ : ℝ} (hρ : ((8 * m + 3 * k ^ 2 : ℕ) : ℝ) ≤ ρ) :
    ((cls n k m).card : ℝ) * (((k : ℝ) - 1) ^ 2 / 2 * (1 - ρ / (n * k : ℕ))) ≤
      ((m : ℝ) + 1) * (cls n k (m + 1)).card := by
  have h := dbl_step (n := n) (k := k) (m := m)
  set c : ℝ := ((cls n k m).card : ℝ) with hc
  set c' : ℝ := ((cls n k (m + 1)).card : ℝ) with hc'
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  set R : ℝ := ((8 * m + 3 * k ^ 2 : ℕ) : ℝ) with hR
  set M : ℝ := ((n * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos hn hk
  have h' : c * (M ^ 2 * ((k : ℝ) - 1) ^ 2) ≤ c' * (2 * ((m : ℝ) + 1)) * M ^ 2 +
      c * (M * ((k : ℝ) - 1) ^ 2 * R) := by
    have t := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hk] at t
    rw [hc, hc', hM, hR]
    push_cast
    refine le_trans (le_of_eq ?_) (t.trans (le_of_eq ?_)) <;> ring
  have mono : c * (M * ((k : ℝ) - 1) ^ 2 * R) ≤ c * (M * ((k : ℝ) - 1) ^ 2 * ρ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (mul_nonneg M0.le (sq_nonneg _))) c0
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * M ^ 2 by positivity)
  have e : c * (((k : ℝ) - 1) ^ 2 / 2 * (1 - ρ / M)) * (2 * M ^ 2) =
      c * (M ^ 2 * ((k : ℝ) - 1) ^ 2) - c * (M * ((k : ℝ) - 1) ^ 2 * ρ) := by
    field_simp
  rw [e]
  nlinarith

lemma sum_cls_le (n k L : ℕ) : ∑ m ∈ range (L + 1), (cls n k m).card ≤ (n * k).factorial := by
  have c : (univ : Finset (Perm (HE n k))).card = (n * k).factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← card_biUnion, ← c]
  · exact card_le_card (subset_univ _)
  · rintro l - l' - hne
    refine disjoint_left.2 fun σ h h' => hne ?_
    have a := (mem_filter.1 h).2
    have b := (mem_filter.1 h').2
    omega

/-! ## The bound -/

def Asc (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 200)

lemma tendsto_Asc : Tendsto Asc atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop

lemma Asc_pow (n : ℕ) : Asc n ^ 200 = n := by
  unfold Asc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem sparseUpper : SparseUpper := by
  intro τ hτ
  set δ : ℝ := Real.log (1 + τ) / 2 with hδ
  have δ0 : 0 < δ := by
    have := Real.log_pos (show 1 < 1 + τ by linarith)
    positivity
  have e1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - Real.exp (-δ) by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set q : ℝ := (1 / 2) ^ T with hq
  have q0 : 0 ≤ q := by positivity
  set K : ℝ := 228 + 8 * T with hK
  have K0 : 0 < K := by positivity
  have ev : ∀ᶠ n in atTop, 2 * K / Asc n ≤ min δ 1 :=
    (tendsto_Asc.const_div_atTop (2 * K)).eventually_le_const (lt_min δ0 one_pos)
  filter_upwards [ev, tendsto_Asc.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hA hn1 k hk1 hk2
  set A := Asc n with hAdef
  have A0 : 0 < A := by linarith
  have kA : (k : ℝ) ≤ 2 * A := by
    have h1 : (bsize n : ℝ) ≤ A := Nat.floor_le A0.le
    have h2 : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hk2
    linarith
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set L : ℕ := 2 * k ^ 2 + T with hL
  have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
  set ρ : ℝ := 8 * (L : ℝ) + 3 * (k : ℝ) ^ 2 with hρ
  set M : ℝ := ((n * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos hn1 hk1
  have NM : (n : ℝ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_mul_of_pos_right n hk1
  have ρ0 : 0 ≤ ρ := by positivity
  have k2 : (k : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k) kA 2
    nlinarith
  have A2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have ρA : ρ ≤ K * A ^ 2 := by
    have h2 : 8 * (T : ℝ) ≤ 8 * T * A ^ 2 := le_mul_of_one_le_right (by positivity) A2
    rw [hρ, eL, hK]
    nlinarith
  have main : 2 * K * A ^ 4 / M ≤ 2 * K / A := by
    have h1 : A ^ 5 ≤ M := by
      refine le_trans ?_ NM
      rw [← Asc_pow n]
      exact pow_le_pow_right₀ hA (by norm_num)
    rw [div_le_div_iff₀ M0 A0, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set ε : ℝ := ρ / M with hε
  have ε0 : 0 ≤ ε := div_nonneg ρ0 M0.le
  have εle : 2 * A ^ 2 * ε ≤ min δ 1 := by
    refine le_trans ?_ (main.trans hn)
    rw [hε, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ M0.le
    have := mul_le_mul_of_nonneg_left ρA (sq_nonneg A)
    nlinarith
  have ε1 : ε ≤ 1 := by
    have : ε ≤ 2 * A ^ 2 * ε := le_mul_of_one_le_left ε0 (by linarith)
    exact this.trans (εle.trans (min_le_right _ _))
  set Λ : ℝ := ((k : ℝ) - 1) ^ 2 / 2 with hΛ
  have Λ0 : 0 ≤ Λ := by positivity
  have Λk : 2 * Λ ≤ (k : ℝ) ^ 2 := by rw [hΛ]; nlinarith
  set a : ℝ := Λ * (1 - ε) with ha
  have a0 : 0 ≤ a := mul_nonneg Λ0 (by linarith)
  have aΛ : a ≤ Λ := mul_le_of_le_one_right Λ0 (by linarith)
  have aL : 2 * a + T ≤ L := by rw [eL]; nlinarith
  set c : ℝ := ((cls n k 0).card : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have chain := ratio_chain (fun m => ((cls n k m).card : ℝ)) a a0 L fun m hm => by
    refine dbl_ratio hn1 hk1 (ρ := ρ) ?_
    have hm' : (m : ℝ) ≤ L := by exact_mod_cast hm.le
    rw [hρ]; push_cast; linarith
  have S : c * ∑ m ∈ range (L + 1), a ^ m / m.factorial ≤ ((n * k).factorial : ℝ) := by
    rw [mul_sum]
    refine (sum_le_sum fun m hm => chain m (by have := mem_range.1 hm; omega)).trans ?_
    exact_mod_cast sum_cls_le n k L
  have Ta := exp_partial a0 L T aL
  have q1 : Real.exp (-δ) ≤ 1 - q := by linarith
  have expo : Λ - δ ≤ a := by
    have e : a = Λ - Λ * ε := by rw [ha]; ring
    have h1 : Λ * ε ≤ 2 * A ^ 2 * ε := mul_le_mul_of_nonneg_right (by linarith) ε0
    have := h1.trans (εle.trans (min_le_left _ _))
    linarith
  have low : Real.exp (Λ - 2 * δ) ≤ ∑ m ∈ range (L + 1), a ^ m / m.factorial := by
    refine le_trans ?_ Ta
    have e : Real.exp (Λ - 2 * δ) = Real.exp (Λ - δ) * Real.exp (-δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul (Real.exp_le_exp.2 expo) q1 (Real.exp_pos _).le (Real.exp_pos _).le
  have c1 : c * Real.exp (Λ - 2 * δ) ≤ ((n * k).factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left low c0).trans S
  have c2 : c ≤ (1 + τ) * ((n * k).factorial : ℝ) * Real.exp (-Λ) := by
    have e2 : Real.exp (2 * δ) = 1 + τ := by
      rw [hδ, show 2 * (Real.log (1 + τ) / 2) = Real.log (1 + τ) by ring, Real.exp_log (by linarith)]
    have e : (1 + τ) * ((n * k).factorial : ℝ) * Real.exp (-Λ) =
        ((n * k).factorial : ℝ) / Real.exp (Λ - 2 * δ) := by
      rw [← e2, Real.exp_sub, Real.exp_neg]
      field_simp
    rw [e, le_div_iff₀ (Real.exp_pos _)]
    exact c1
  have f0 : (0 : ℝ) < (k.factorial : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have r : ((regs n k).card : ℝ) * (k.factorial : ℝ) ^ (2 * n) ≤ c := by
    rw [hc]; exact_mod_cast regs_mul_le n k
  have := r.trans c2
  rw [← le_div_iff₀ f0] at this
  refine this.trans_eq ?_
  ring

end

end LatinSeq.Sparse
