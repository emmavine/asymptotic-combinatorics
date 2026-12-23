module

public import RuskeySavage.Circuits.WalkEstimates
public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# Circuits: the masses, and reversibility
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Circuits

open Finset Matrix SimpleGraph RuskeySavage Filter Topology Combined.Proofs

/-! ## Walk side: the two bounds on the mass of the circuits -/

section Walks

variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}

lemma gen_eq_tsum_term (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {S : Finset α}
    {v : α} (hv : v ∈ S) {c : List α} (hc : c ∈ paths S v) :
    Summable (fun n => z ^ n * term A u S n c) ∧ gen A u z c S = ∑' n, z ^ n * term A u S n c := by
  have e : ∀ t, z ^ (t + c.length) * term A u S (t + c.length) c =
      z ^ (t + c.length) * coef A u c S t := fun t => by
    rw [term, if_pos (by omega), Nat.add_sub_cancel]
  have hs : Summable fun n => z ^ n * term A u S n c := by
    rw [← summable_nat_add_iff c.length]
    exact (summable_gen h u hz0 hz1 hv hc).congr fun t => (e t).symm
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add c.length, sum_eq_zero, zero_add]
  · exact (tsum_congr e).symm
  · intro n hn
    have := mem_range.1 hn
    rw [term, if_neg (by omega), mul_zero]

/-- Mass of the long paths. -/
lemma sum_gen_le (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {S : Finset α} {v : α}
    (hv : v ∈ S) (lo : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ n, lo ≤ n → hit A S u v n ≤ b) :
    ∑ c ∈ (paths S v).filter (fun c => lo ≤ c.length), gen A u z c S ≤ b * (1 - z)⁻¹ := by
  set F := (paths S v).filter (fun c => lo ≤ c.length) with hF
  have hm : ∀ c ∈ F, c ∈ paths S v := fun c hc => (mem_filter.1 hc).1
  rw [sum_congr rfl fun c hc => (gen_eq_tsum_term h u hz0 hz1 hv (hm c hc)).2,
    ← Summable.tsum_finsetSum fun c hc => (gen_eq_tsum_term h u hz0 hz1 hv (hm c hc)).1,
    ← tsum_geometric_of_lt_one hz0 hz1, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_)
    (summable_sum fun c hc => (gen_eq_tsum_term h u hz0 hz1 hv (hm c hc)).1)
    ((summable_geometric_of_lt_one hz0 hz1).mul_left b)
  rw [← mul_sum, mul_comm b]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 _)
  have h0 : ∀ c, 0 ≤ term A u S n c := fun c => by
    unfold term
    split_ifs <;> [exact coef_nonneg h _ _ _ _; exact le_rfl]
  by_cases hn : lo ≤ n
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => h0 c).trans ?_
    rw [sum_term u S v hv]
    exact hb n hn
  · refine (sum_eq_zero fun c hc => ?_).trans_le hb0
    have := (mem_filter.1 hc).2
    rw [term, if_neg (by omega)]

lemma sum_term_le_gen (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {S : Finset α}
    {v : α} (hv : v ∈ S) {c : List α} (hc : c ∈ paths S v) (W : Finset ℕ) :
    ∑ b ∈ W, z ^ b * term A u S b c ≤ gen A u z c S := by
  obtain ⟨hs, e⟩ := gen_eq_tsum_term h u hz0 hz1 hv hc
  rw [e]
  refine hs.sum_le_tsum W fun n _ => mul_nonneg (pow_nonneg hz0 _) ?_
  unfold term
  split_ifs <;> [exact coef_nonneg h _ _ _ _; exact le_rfl]

/-- A walk either stays in `S` or visits the complement at some intermediate time. -/
lemma pow_le_hit_add (h : Sub A) (S : Finset α) (u : α) (n : ℕ) (hn : 1 ≤ n) (x : α) (hx : x ∈ S) :
    (A ^ n) x u ≤ hit A S u x n + ∑ j ∈ Ico 1 n, ∑ v ∈ Sᶜ, (A ^ j) x v * (A ^ (n - j)) v u := by
  have hA := h.nonneg
  induction n, hn using Nat.le_induction generalizing x with
  | base => simp [hit, Matrix.one_apply, hx]
  | succ n hn ih =>
    have h1 : hit A S u x (n + 1) = ∑ y ∈ S, A x y * hit A S u y n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [hit]
      have : ∀ w, (res A S ^ (k + 1)) x w = ∑ y ∈ S, A x y * (res A S ^ k) y w := by
        intro w
        rw [pow_succ_apply, ← sum_subset (subset_univ S)]
        · exact sum_congr rfl fun y hy => by rw [res_apply, if_pos ⟨hx, hy⟩]
        · intro y _ hy
          rw [res_apply, if_neg (fun h => hy h.2), zero_mul]
      simp only [this, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun w _ => by ring
    have h2 : ∑ j ∈ Ico 1 (n + 1), ∑ v ∈ Sᶜ, (A ^ j) x v * (A ^ (n + 1 - j)) v u =
        (∑ v ∈ Sᶜ, A x v * (A ^ n) v u) +
          ∑ j ∈ Ico 1 n, ∑ v ∈ Sᶜ, (A ^ (j + 1)) x v * (A ^ (n - j)) v u := by
      rw [sum_eq_sum_Ico_succ_bot (by omega), pow_one, Nat.add_sub_cancel, ← sum_Ico_add' _ 1 n 1]
      simp only [Nat.succ_sub_succ]
    have h3 : ∑ y ∈ S, A x y * ∑ j ∈ Ico 1 n, ∑ v ∈ Sᶜ, (A ^ j) y v * (A ^ (n - j)) v u ≤
        ∑ j ∈ Ico 1 n, ∑ v ∈ Sᶜ, (A ^ (j + 1)) x v * (A ^ (n - j)) v u := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [pow_succ_apply, sum_mul]
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ =>
        mul_nonneg (mul_nonneg (hA _ _) (pow_nonneg' hA _ _ _)) (pow_nonneg' hA _ _ _)).trans' ?_
      exact sum_le_sum fun y _ => le_of_eq (by ring)
    rw [pow_succ_apply, ← sum_add_sum_compl S, h1, h2]
    have h4 : ∑ y ∈ S, A x y * (A ^ n) y u ≤ ∑ y ∈ S, A x y * hit A S u y n +
        ∑ y ∈ S, A x y * ∑ j ∈ Ico 1 n, ∑ v ∈ Sᶜ, (A ^ j) y v * (A ^ (n - j)) v u := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ih y hy) (hA _ _)
    linarith

end Walks

/-! ## The weights -/

section Weights

variable {ρ χ : Type} [Fintype ρ] [DecidableEq ρ]

/-- The matrix `D_{uv} = W_{u, h v}`. -/
def Dm (W : ρ → χ → ℝ) (h : ρ ≃ χ) : Matrix ρ ρ ℝ := Matrix.of fun u v => W u (h v)

def Supp (W : ρ → χ → ℝ) (h : ρ ≃ χ) : Prop := ∀ u, W u (h u) ≠ 0

noncomputable def Tr (J : ℕ) (z : ℝ) (X : Matrix ρ ρ ℝ) : ℝ :=
  ∑ i ∈ Icc 1 J, z ^ i * (X ^ i).trace / i

noncomputable instance : Fintype (Circuit ρ) := by
  classical
  exact Fintype.ofInjective (fun c => (c.σ, c.rows)) fun a b h => by
    obtain ⟨σ, r, _⟩ := a
    obtain ⟨σ', r', _⟩ := b
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

lemma Circuit.fix {c : Circuit ρ} {u : ρ} (hu : u ∉ c.rows) : c.σ u = u := by
  rcases c.valid with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Equiv.Perm.notMem_support.1 (h2 ▸ hu)
  · rw [h1]; rfl

lemma Circuit.rev_rev (c : Circuit ρ) : c.rev.rev = c := by
  obtain ⟨σ, r, h⟩ := c
  simp [Circuit.rev]

lemma Circuit.rev_fix_inv {c : Circuit ρ} {u : ρ} : c.σ (c.σ⁻¹ u) = u := by simp

open Classical in
noncomputable def Kw (W : ρ → χ → ℝ) (J L : ℕ) (z : ℝ) (h : ρ ≃ χ) (c : Circuit ρ) : ℝ :=
  if Supp W h then
    if c.rows.card = 1 then ∏ u ∈ c.rows, Dm W h u (c.σ u)
    else if L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L then
      (Fintype.card ρ : ℝ) / L * (∏ u ∈ c.rows, z * Dm W h u (c.σ u)) *
        Real.exp (Tr J z (Dm W h) - Tr J z (res (Dm W h) c.rowsᶜ))
    else 0
  else 0

open Classical in
noncomputable def muw (W : ρ → χ → ℝ) (J : ℕ) (z : ℝ) (h : ρ ≃ χ) : ℝ :=
  if Supp W h then (∏ u, Dm W h u u) * Real.exp (-Tr J z (Dm W h)) else 1

variable {W : ρ → χ → ℝ} {J L : ℕ} {z : ℝ}

lemma Kw_ne {h : ρ ≃ χ} {c : Circuit ρ} (hK : Kw W J L z h c ≠ 0) :
    Supp W h ∧ (c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)) ∧
      ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0 := by
  unfold Kw at hK
  by_cases hs : Supp W h
  swap
  · rw [if_neg hs] at hK; exact absurd rfl hK
  rw [if_pos hs] at hK
  refine ⟨hs, ?_⟩
  by_cases h1 : c.rows.card = 1
  · rw [if_pos h1] at hK
    exact ⟨Or.inl h1, fun u hu => (prod_ne_zero_iff.1 hK) u hu⟩
  rw [if_neg h1] at hK
  by_cases h2 : L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L
  swap
  · rw [if_neg h2] at hK; exact absurd rfl hK
  rw [if_pos h2] at hK
  refine ⟨Or.inr h2, fun u hu => ?_⟩
  have := (prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hK))) u hu
  exact right_ne_zero_of_mul this

lemma supp_act {h : ρ ≃ χ} {c : Circuit ρ} (hK : Kw W J L z h c ≠ 0) : Supp W (c.act h) := by
  obtain ⟨hs, -, hst⟩ := Kw_ne hK
  intro u
  show W u (h (c.σ u)) ≠ 0
  by_cases hu : u ∈ c.rows
  · exact hst u hu
  · rw [Circuit.fix hu]; exact hs u

lemma reversible_of_ne {h : ρ ≃ χ} {c : Circuit ρ} (hK : Kw W J L z h c ≠ 0) :
    muw W J z h * Kw W J L z h c = muw W J z (c.act h) * Kw W J L z (c.act h) c.rev := by
  have hs := (Kw_ne hK).1
  have hs' := supp_act hK
  have hrows : c.rev.rows = c.rows := rfl
  have hD : ∀ u v, Dm W (c.act h) u v = Dm W h u (c.σ v) := fun _ _ => rfl
  have hstep : ∀ u, Dm W (c.act h) u (c.rev.σ u) = Dm W h u u := fun u => by
    rw [hD]; exact congrArg _ Circuit.rev_fix_inv
  have hres : res (Dm W (c.act h)) c.rowsᶜ = res (Dm W h) c.rowsᶜ := by
    ext u v
    simp only [res_apply, hD]
    split_ifs with huv
    · rw [Circuit.fix (mem_compl.1 huv.2)]
    · rfl
  have hprod : (∏ u, Dm W h u u) * ∏ u ∈ c.rows, Dm W h u (c.σ u) =
      (∏ u, Dm W (c.act h) u u) * ∏ u ∈ c.rows, Dm W h u u := by
    simp only [hD]
    rw [← prod_mul_prod_compl c.rows (fun u => Dm W h u u),
      ← prod_mul_prod_compl c.rows (fun u => Dm W h u (c.σ u))]
    have : ∏ u ∈ c.rowsᶜ, Dm W h u (c.σ u) = ∏ u ∈ c.rowsᶜ, Dm W h u u :=
      prod_congr rfl fun u hu => by rw [Circuit.fix (mem_compl.1 hu)]
    rw [this]; ring
  unfold Kw muw
  simp only [if_pos hs, if_pos hs', hrows]
  split_ifs with h1 h2
  · obtain ⟨u, hu⟩ := card_eq_one.1 h1
    have hσ : c.σ = 1 := by
      rcases c.valid with ⟨hc, hr⟩ | ⟨h1', _⟩
      · have := hc.two_le_card_support
        rw [← hr, h1] at this
        omega
      · exact h1'
    have e1 : c.act h = h := by ext v; simp [Circuit.act, hσ]
    have e2 : ∀ v, c.rev.σ v = c.σ v := fun v => by simp [Circuit.rev, hσ]
    simp only [e1, e2]
  · simp only [hstep, hres, prod_mul_distrib]
    have e : ∀ X : ℝ, Real.exp (-X) * Real.exp (X - Tr J z (res (Dm W h) c.rowsᶜ)) =
        Real.exp (-Tr J z (res (Dm W h) c.rowsᶜ)) := fun X => by
      rw [← Real.exp_add]; congr 1; ring
    have e1 := e (Tr J z (Dm W h))
    have e2 := e (Tr J z (Dm W (c.act h)))
    linear_combination
      ((Fintype.card ρ : ℝ) / L * (∏ _u ∈ c.rows, z) * (∏ u, Dm W h u u) *
          ∏ u ∈ c.rows, Dm W h u (c.σ u)) * e1 -
      ((Fintype.card ρ : ℝ) / L * (∏ _u ∈ c.rows, z) * (∏ u, Dm W (c.act h) u u) *
          ∏ u ∈ c.rows, Dm W h u u) * e2 +
      ((Fintype.card ρ : ℝ) / L * (∏ _u ∈ c.rows, z) *
          Real.exp (-Tr J z (res (Dm W h) c.rowsᶜ))) * hprod
  · simp

lemma reversible {h : ρ ≃ χ} (hs : Supp W h) (c : Circuit ρ) :
    muw W J z h * Kw W J L z h c = muw W J z (c.act h) * Kw W J L z (c.act h) c.rev := by
  by_cases hK : Kw W J L z h c = 0
  swap
  · exact reversible_of_ne hK
  by_cases hK' : Kw W J L z (c.act h) c.rev = 0
  · rw [hK, hK', mul_zero, mul_zero]
  have := reversible_of_ne hK'
  rw [Circuit.act_rev, Circuit.rev_rev] at this
  exact this.symm

/-! ## The circuit of a list -/

lemma circ_valid {l : List ρ} (hl : l.Nodup) (h2 : 2 ≤ l.length) :
    (l.formPerm.IsCycle ∧ l.toFinset = l.formPerm.support) := by
  refine ⟨List.isCycle_formPerm hl h2, ?_⟩
  rw [List.support_formPerm_of_nodup l hl]
  rintro x rfl
  simp at h2

/-- The weight of a list is the product of the steps of its circuit. -/
lemma wl_eq (A : Matrix ρ ρ ℝ) (u : ρ) (z : ℝ) (l : List ρ) (hc : l ≠ []) :
    wl A u z l = ∏ i : Fin l.length, z * A l[i] (if h : (i : ℕ) + 1 < l.length then l[(i : ℕ) + 1] else u) := by
  induction l with
  | nil => exact absurd rfl hc
  | cons v l ih =>
    cases l with
    | nil => simp [wl]
    | cons y l =>
      rw [wl, ih (by simp)]
      symm
      refine (Fin.prod_univ_succ _).trans ?_
      congr 1
      refine prod_congr rfl fun i _ => ?_
      simp [Nat.add_lt_add_iff_right]

lemma wl_formPerm (A : Matrix ρ ρ ℝ) (u : ρ) (z : ℝ) (cr : List ρ) (hl : (u :: cr).Nodup) :
    wl A u z (u :: cr) = ∏ x ∈ (u :: cr).toFinset, z * A x ((u :: cr).formPerm x) := by
  set l := u :: cr with hL
  rw [wl_eq A u z l (by simp [hL]), List.prod_toFinset _ hl, ← Fin.prod_univ_fun_getElem]
  refine prod_congr rfl fun i _ => ?_
  congr 2
  rw [List.formPerm_apply_getElem _ hl]
  split_ifs with h
  · simp only [Nat.mod_eq_of_lt h]
  · have : (i : ℕ) + 1 = l.length := by have := i.isLt; omega
    simp only [this, Nat.mod_self]
    rfl

end Weights

end Combined.Circuits
