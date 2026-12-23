module

public import Mathlib

/-!
# A deterministic local rule for near-optimal fractional matchings

On a graph with degrees at most `b` and gains in `[0, lam]`, prices are computed by `κ`
rounds of projected gradient descent on the smoothed dual; the fractional matching is the
average over the rounds of the renormalised primal points. No priorities, no augmenting
paths: the rule commutes with local isomorphisms by construction.
-/

@[expose] public section

open Finset Real

namespace RandomAssignment.LocalRule

/-- Parameters of the rule. -/
structure Par where
  lam : ℝ
  eps : ℝ
  b : ℕ
  κ : ℕ
  lam0 : 0 ≤ lam
  eps0 : 0 < eps
  eps1 : eps ≤ 1
  b1 : 1 ≤ b
  κ0 : 0 < κ

namespace Par

variable (P : Par)

/-- Upper bound for the prices. -/
def Y : ℝ := P.lam + P.eps * P.b

/-- Smoothness constant of the dual. -/
noncomputable def L : ℝ := 2 * P.b * rexp (P.lam / P.eps) / P.eps

lemma Y_nonneg : 0 ≤ P.Y := add_nonneg P.lam0 (mul_nonneg P.eps0.le (Nat.cast_nonneg _))

lemma two_le_L : 2 ≤ P.L := by
  unfold L
  rw [le_div_iff₀ P.eps0]
  have h1 : (1:ℝ) ≤ P.b := by exact_mod_cast P.b1
  have h2 : (1:ℝ) ≤ rexp (P.lam / P.eps) := Real.one_le_exp (div_nonneg P.lam0 P.eps0.le)
  have h3 : (1:ℝ) ≤ P.b * rexp (P.lam / P.eps) := one_le_mul_of_one_le_of_one_le h1 h2
  have := P.eps1
  linarith

lemma L_pos : 0 < P.L := lt_of_lt_of_le two_pos P.two_le_L

end Par

variable {W : Type*} (P : Par) (N : W → Finset W) (g : W → W → ℝ)

/-- The primal point associated with prices `y`. -/
noncomputable def mu (y : W → ℝ) (v u : W) : ℝ := rexp ((g v u - y v - y u) / P.eps)

noncomputable def load (y : W → ℝ) (v : W) : ℝ := ∑ u ∈ N v, mu P g y v u

/-- One step of projected gradient descent. -/
noncomputable def step (y : W → ℝ) (v : W) : ℝ :=
  max 0 (min P.Y (y v - (1 - load P N g y v) / P.L))

noncomputable def price (t : ℕ) : W → ℝ := (step P N g)^[t] fun _ => P.Y

lemma price_zero (v : W) : price P N g 0 v = P.Y := by
  simp only [price, Function.iterate_zero, id_eq]

lemma price_succ (t : ℕ) : price P N g (t+1) = step P N g (price P N g t) :=
  Function.iterate_succ_apply' _ _ _

lemma price_mem (t : ℕ) (v : W) : 0 ≤ price P N g t v ∧ price P N g t v ≤ P.Y := by
  cases t with
  | zero => exact ⟨P.Y_nonneg, le_rfl⟩
  | succ t =>
    rw [price_succ]
    exact ⟨le_max_left _ _, max_le P.Y_nonneg (min_le_left _ _)⟩

/-- The renormalised primal point of round `t`. -/
noncomputable def mt [DecidableEq W] (t : ℕ) (v u : W) : ℝ :=
  if u ∈ N v then
    mu P g (price P N g t) v u /
      max 1 (max (load P N g (price P N g t) v) (load P N g (price P N g t) u))
  else 0

/-- The fractional matching produced by the rule. -/
noncomputable def mbar [DecidableEq W] (v u : W) : ℝ :=
  (∑ t ∈ range P.κ, mt P N g t v u) / P.κ

/-! ## It is a fractional matching -/

section Matching

variable [DecidableEq W]

lemma mt_nonneg (t : ℕ) (v u : W) : 0 ≤ mt P N g t v u := by
  unfold mt
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
  · exact le_rfl

lemma mbar_nonneg (v u : W) : 0 ≤ mbar P N g v u :=
  div_nonneg (sum_nonneg fun t _ => mt_nonneg P N g t v u) (Nat.cast_nonneg _)

lemma mbar_of_not_mem {v u : W} (h : u ∉ N v) : mbar P N g v u = 0 := by
  unfold mbar mt
  simp [h]

lemma sum_mt_le (t : ℕ) (v : W) : ∑ u ∈ N v, mt P N g t v u ≤ 1 := by
  set y := price P N g t
  have hl : 0 ≤ load P N g y v := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h1 : ∀ u ∈ N v, mt P N g t v u ≤ mu P g y v u / max 1 (load P N g y v) := by
    intro u hu
    rw [mt, if_pos hu]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (lt_max_of_lt_left one_pos)
      (max_le_max le_rfl (le_max_left _ _))
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div, div_le_one (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

lemma sum_mbar_le (v : W) : ∑ u ∈ N v, mbar P N g v u ≤ 1 := by
  unfold mbar
  rw [← sum_div, sum_comm, div_le_one (by exact_mod_cast P.κ0)]
  refine (sum_le_sum fun t _ => sum_mt_le P N g t v).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]

lemma sum_mbar_le_univ [Fintype W] (v : W) : ∑ u, mbar P N g v u ≤ 1 := by
  refine le_of_eq_of_le ?_ (sum_mbar_le P N g v)
  exact (sum_subset (subset_univ _) fun u _ hu => mbar_of_not_mem P N g hu).symm

lemma mbar_le_one (v u : W) : mbar P N g v u ≤ 1 := by
  by_cases h : u ∈ N v
  · exact (single_le_sum (fun a _ => mbar_nonneg P N g v a) h).trans (sum_mbar_le P N g v)
  · rw [mbar_of_not_mem P N g h]; exact zero_le_one

end Matching

/-! ## Near-optimality -/

lemma exp_le_quad (t : ℝ) : rexp t ≤ 1 + t + t ^ 2 / 2 * rexp (max t 0) := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, Real.exp_zero, mul_one]
    have hmono : AntitoneOn (fun s => 1 + s + s ^ 2 / 2 - rexp s) (Set.Iic 0) := by
      have hd : ∀ s : ℝ, HasDerivAt (fun s => 1 + s + s ^ 2 / 2 - rexp s) (1 + s - rexp s) s := by
        intro s
        have := (((hasDerivAt_id s).const_add 1).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub (Real.hasDerivAt_exp s)
        refine this.congr_deriv ?_
        simp
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s _ => ?_
      rw [(hd s).deriv]
      linarith [Real.add_one_le_exp s]
    have h := hmono (show t ∈ Set.Iic (0:ℝ) from ht) Set.self_mem_Iic ht
    simp at h
    linarith
  · rw [max_eq_left ht]
    have hmono : MonotoneOn (fun s => (1 + s) * rexp (-s) + s ^ 2 / 2) (Set.Ici 0) := by
      have hd : ∀ s : ℝ, HasDerivAt (fun s => (1 + s) * rexp (-s) + s ^ 2 / 2)
          (s * (1 - rexp (-s))) s := by
        intro s
        have := (((hasDerivAt_id s).const_add 1).mul (hasDerivAt_neg s).exp).add
          ((hasDerivAt_pow 2 s).div_const 2)
        refine this.congr_deriv ?_
        simp
        ring
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [(hd s).deriv]
      rw [interior_Ici] at hs
      refine mul_nonneg (le_of_lt hs) (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
      exact neg_nonpos.2 (le_of_lt hs)
    have h := hmono Set.self_mem_Ici (show t ∈ Set.Ici (0:ℝ) from ht) ht
    simp at h
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
    rw [add_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      one_mul] at h2
    linarith

lemma exp_le_taylor {x x0 M : ℝ} (hx : x ≤ M) (hx0 : x0 ≤ M) :
    rexp x ≤ rexp x0 + rexp x0 * (x - x0) + rexp M * (x - x0) ^ 2 / 2 := by
  have h := mul_le_mul_of_nonneg_left (exp_le_quad (x - x0)) (Real.exp_pos x0).le
  rw [← Real.exp_add, add_sub_cancel] at h
  have h2 : rexp x0 * rexp (max (x - x0) 0) ≤ rexp M := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rcases le_total (x - x0) 0 with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h']; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (x - x0) ^ 2 / 2 by positivity)
  nlinarith

variable [Fintype W] [DecidableEq W]

section Opt

variable (hsymm : ∀ v u, u ∈ N v ↔ v ∈ N u) (hdeg : ∀ v, (N v).card ≤ P.b)
  (hgs : ∀ v u, g v u = g u v) (hg0 : ∀ v u, u ∈ N v → 0 ≤ g v u)
  (hg1 : ∀ v u, u ∈ N v → g v u ≤ P.lam)

include hsymm in
lemma sum_swap_edges (f : W → W → ℝ) :
    ∑ v, ∑ u ∈ N v, f v u = ∑ v, ∑ u ∈ N v, f u v := by
  rw [sum_comm' (t' := univ) (s' := fun u => N u)]
  intro v u
  simp [hsymm v u]

/-- The smoothed dual objective. -/
noncomputable def dual (y : W → ℝ) : ℝ :=
  ∑ v, y v + P.eps / 2 * ∑ v, ∑ u ∈ N v, mu P g y v u

include hsymm hgs in
lemma sum_mu_shift (y h : W → ℝ) :
    ∑ v, ∑ u ∈ N v, mu P g y v u * (h v + h u) = 2 * ∑ v, h v * load P N g y v := by
  have h1 : ∑ v, ∑ u ∈ N v, mu P g y v u * h u = ∑ v, ∑ u ∈ N v, mu P g y v u * h v := by
    rw [sum_swap_edges N hsymm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    have : mu P g y u v = mu P g y v u := by
      unfold mu; rw [hgs]; ring_nf
    rw [this]
  simp_rw [mul_add, sum_add_distrib]
  rw [h1, two_mul]
  have : ∑ v, ∑ u ∈ N v, mu P g y v u * h v = ∑ v, h v * load P N g y v :=
    sum_congr rfl fun v _ => by rw [← sum_mul, mul_comm]; rfl
  rw [this]

include hsymm hdeg in
lemma sum_sq_edges (h : W → ℝ) :
    ∑ v, ∑ u ∈ N v, (h v + h u) ^ 2 ≤ 4 * P.b * ∑ v, h v ^ 2 := by
  have h1 : ∀ v u, (h v + h u) ^ 2 ≤ 2 * h v ^ 2 + 2 * h u ^ 2 := fun v u => by
    nlinarith [sq_nonneg (h v - h u)]
  refine (sum_le_sum fun v _ => sum_le_sum fun u _ => h1 v u).trans ?_
  have h2 : ∑ v, ∑ u ∈ N v, 2 * h u ^ 2 = ∑ v, ∑ u ∈ N v, 2 * h v ^ 2 :=
    sum_swap_edges N hsymm fun _ u => 2 * h u ^ 2
  simp_rw [sum_add_distrib]
  rw [h2, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_const, nsmul_eq_mul]
  have h3 : ((N v).card : ℝ) ≤ P.b := by exact_mod_cast hdeg v
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (h v))
  linarith

include hsymm hdeg hgs hg1 in
lemma dual_taylor (y y' : W → ℝ) (hy : ∀ v, 0 ≤ y v) (hy' : ∀ v, 0 ≤ y' v) :
    dual P N g y' ≤ dual P N g y + ∑ v, (1 - load P N g y v) * (y' v - y v)
      + P.L / 2 * ∑ v, (y' v - y v) ^ 2 := by
  have he := P.eps0
  set h : W → ℝ := fun v => y' v - y v with hh
  set M := P.lam / P.eps
  have hpt : ∀ v, ∀ u ∈ N v, mu P g y' v u ≤ mu P g y v u
      - mu P g y v u * (h v + h u) / P.eps + rexp M * (h v + h u) ^ 2 / (2 * P.eps ^ 2) := by
    intro v u hu
    have hb : ∀ z : W → ℝ, (∀ v, 0 ≤ z v) → (g v u - z v - z u) / P.eps ≤ M := by
      intro z hz
      exact div_le_div_of_nonneg_right (by linarith [hz v, hz u, hg1 v u hu]) he.le
    have h1 := exp_le_taylor (hb y' hy') (hb y hy)
    have h2 : (g v u - y' v - y' u) / P.eps - (g v u - y v - y u) / P.eps
        = -((h v + h u) / P.eps) := by
      simp only [hh]; ring
    rw [h2] at h1
    unfold mu
    refine h1.trans_eq ?_
    field_simp
    ring
  have hsum := sum_le_sum (s := univ) fun v _ => sum_le_sum (hpt v)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div] at hsum
  have h5 := sum_mu_shift P N g hsymm hgs y h
  have h6 : ∑ v, ∑ u ∈ N v, rexp M * (h v + h u) ^ 2
      ≤ rexp M * (4 * P.b * ∑ v, h v ^ 2) := by
    simp_rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sq_edges P N hsymm hdeg h) (Real.exp_pos _).le
  have h7 := div_le_div_of_nonneg_right h6 (show 0 ≤ 2 * P.eps ^ 2 by positivity)
  rw [h5] at hsum
  have h8 := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add le_rfl h7))
    (show 0 ≤ P.eps / 2 by positivity)
  have h9 : ∑ v, y' v = ∑ v, y v + ∑ v, h v := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by simp [hh]
  have h10 : ∑ v, (1 - load P N g y v) * (y' v - y v)
      = ∑ v, h v - ∑ v, h v * load P N g y v := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by simp only [hh]; ring
  have h11 : P.eps / 2 * (∑ v, ∑ u ∈ N v, mu P g y v u
        - 2 * (∑ v, h v * load P N g y v) / P.eps
        + rexp M * (4 * P.b * ∑ v, h v ^ 2) / (2 * P.eps ^ 2))
      = P.eps / 2 * (∑ v, ∑ u ∈ N v, mu P g y v u) - ∑ v, h v * load P N g y v
        + P.L / 2 * ∑ v, h v ^ 2 := by
    unfold Par.L
    field_simp
    ring
  rw [h11] at h8
  unfold dual
  rw [h9, h10]
  change _ ≤ _ + P.L / 2 * ∑ v, h v ^ 2
  linarith

include hsymm hdeg hgs hg1 in
/-- The descent lemma. -/
lemma dual_step (t : ℕ) :
    dual P N g (price P N g (t+1)) ≤ dual P N g (price P N g t)
      - P.L / 2 * ∑ v, (price P N g t v - price P N g (t+1) v) ^ 2 := by
  have hL := P.L_pos
  set y := price P N g t with hy
  set y' := price P N g (t+1) with hy'
  have h1 := dual_taylor P N g hsymm hdeg hgs hg1 y y'
    (fun v => (price_mem P N g t v).1) (fun v => (price_mem P N g (t+1) v).1)
  have h2 : ∀ v, (1 - load P N g y v) * (y' v - y v) ≤ -(P.L * (y v - y' v) ^ 2) := by
    intro v
    set G := 1 - load P N g y v with hG
    have hv : y' v = max 0 (min P.Y (y v - G / P.L)) := by
      rw [hy', price_succ, ← hy]; rfl
    have hmem := price_mem P N g t v
    rw [← hy] at hmem
    have h3 : 0 ≤ (y' v - (y v - G / P.L)) * (y v - y' v) := by
      rcases le_total (y v - G / P.L) 0 with h | h
      · have : y' v = 0 := by
          rw [hv]; exact max_eq_left ((min_le_right _ _).trans h)
        rw [this]
        exact mul_nonneg (by linarith) (by linarith [hmem.1])
      · rcases le_total (y v - G / P.L) P.Y with h' | h'
        · have : y' v = y v - G / P.L := by
            rw [hv, min_eq_right h', max_eq_right h]
          rw [this, sub_self, zero_mul]
        · have : y' v = P.Y := by
            rw [hv, min_eq_left h', max_eq_right P.Y_nonneg]
          rw [this]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hmem.2])
    have h4 := mul_nonneg hL.le h3
    have h5 : P.L * ((y' v - (y v - G / P.L)) * (y v - y' v))
        = -(P.L * (y v - y' v) ^ 2) - G * (y' v - y v) := by
      field_simp
      ring
    linarith
  have h6 := sum_le_sum (s := univ) fun v _ => h2 v
  rw [sum_neg_distrib, ← mul_sum] at h6
  have h7 : ∑ v, (y' v - y v) ^ 2 = ∑ v, (y v - y' v) ^ 2 :=
    sum_congr rfl fun v _ => by ring
  rw [h7] at h1
  linarith

include hsymm hdeg hg0 hg1 in
omit hsymm in
lemma dual_start : dual P N g (price P N g 0) ≤ Fintype.card W * (P.Y + P.eps * P.b) := by
  have he := P.eps0
  have h1 : ∑ v, ∑ u ∈ N v, mu P g (price P N g 0) v u ≤ Fintype.card W * P.b := by
    have h2 : ∀ v, ∑ u ∈ N v, mu P g (price P N g 0) v u ≤ (P.b : ℝ) := by
      intro v
      have h3 : ∀ u ∈ N v, mu P g (price P N g 0) v u ≤ 1 := by
        intro u hu
        refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ he.le)
        change g v u - P.Y - P.Y ≤ 0
        have h4 := hg1 v u hu
        have h5 : P.lam ≤ P.Y :=
          le_add_of_nonneg_right (mul_nonneg he.le (Nat.cast_nonneg _))
        linarith [P.Y_nonneg]
      refine (sum_le_sum h3).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hdeg v
    refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h6 : ∑ v, price P N g 0 v = Fintype.card W * P.Y := by
    change ∑ _v : W, P.Y = _
    rw [sum_const, card_univ, nsmul_eq_mul]
  unfold dual
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ P.eps / 2 by positivity)
  have h8 : 0 ≤ (Fintype.card W : ℝ) * (P.eps * P.b) := by
    have := P.eps0
    positivity
  nlinarith

include hsymm hdeg hgs hg1 hg0 in
/-- The squared gradients are summable. -/
lemma sum_grad_sq :
    ∑ t ∈ range P.κ, ∑ v, (P.L * (price P N g t v - price P N g (t+1) v)) ^ 2
      ≤ 2 * P.L * (Fintype.card W * (P.Y + P.eps * P.b)) := by
  have hL := P.L_pos
  have h1 : ∀ t, ∑ v, (P.L * (price P N g t v - price P N g (t+1) v)) ^ 2
      ≤ 2 * P.L * (dual P N g (price P N g t) - dual P N g (price P N g (t+1))) := by
    intro t
    have h2 := dual_step P N g hsymm hdeg hgs hg1 t
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * P.L by positivity)
    simp_rw [mul_pow]
    rw [← mul_sum]
    nlinarith
  refine (sum_le_sum fun t _ => h1 t).trans ?_
  rw [← mul_sum, sum_range_sub' fun t => dual P N g (price P N g t)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : 0 ≤ dual P N g (price P N g P.κ) :=
    add_nonneg (sum_nonneg fun v _ => (price_mem P N g _ v).1)
      (mul_nonneg (div_nonneg P.eps0.le two_pos.le)
        (sum_nonneg fun v _ => sum_nonneg fun u _ => (Real.exp_pos _).le))
  linarith [dual_start P N g hdeg hg0 hg1]

include hsymm in
/-- Weak duality: a matching gains at most the dual value. -/
lemma gain_le_dual (M : Finset (W × W)) (hM : ∀ a ∈ M, a.2 ∈ N a.1)
    (hfst : Set.InjOn Prod.fst (M : Set (W × W))) (hsnd : Set.InjOn Prod.snd (M : Set (W × W)))
    (hdisj : ∀ a ∈ M, ∀ a' ∈ M, a.1 ≠ a'.2) (y : W → ℝ) (hy : ∀ v, 0 ≤ y v)
    (hgs : ∀ v u, g v u = g u v) :
    ∑ a ∈ M, g a.1 a.2 ≤ dual P N g y := by
  have he := P.eps0
  have h1 : ∀ a ∈ M, g a.1 a.2 ≤ (y a.1 + y a.2) + P.eps * mu P g y a.1 a.2 := by
    intro a _
    unfold mu
    have h2 := Real.add_one_le_exp ((g a.1 a.2 - y a.1 - y a.2) / P.eps)
    have h3 := mul_le_mul_of_nonneg_left h2 he.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ he.ne'] at h3
    linarith
  have h4 : ∑ a ∈ M, (y a.1 + y a.2) ≤ ∑ v, y v := by
    rw [sum_add_distrib, ← sum_image (f := y) hfst, ← sum_image (f := y) hsnd,
      ← sum_union]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hy v
    · rw [disjoint_left]
      intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      obtain ⟨a', ha', h⟩ := mem_image.1 hv'
      exact hdisj a ha a' ha' h.symm
  have h5 : 2 * ∑ a ∈ M, mu P g y a.1 a.2 ≤ ∑ v, ∑ u ∈ N v, mu P g y v u := by
    set E : Finset (W × W) := {a | a.2 ∈ N a.1} with hE
    have h6 : ∑ v, ∑ u ∈ N v, mu P g y v u = ∑ a ∈ E, mu P g y a.1 a.2 := by
      rw [hE, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]
      simp
    have hsw : Set.InjOn Prod.swap (M : Set (W × W)) := Prod.swap_injective.injOn
    have h7 : ∑ a ∈ M.image Prod.swap, mu P g y a.1 a.2 = ∑ a ∈ M, mu P g y a.1 a.2 := by
      rw [sum_image hsw]
      refine sum_congr rfl fun a _ => ?_
      unfold mu
      rw [Prod.fst_swap, Prod.snd_swap, hgs]; ring_nf
    have h8 : Disjoint M (M.image Prod.swap) := by
      rw [disjoint_left]
      intro a ha ha'
      obtain ⟨c, hc, rfl⟩ := mem_image.1 ha'
      exact hdisj _ ha c hc rfl
    have h9 : M ∪ M.image Prod.swap ⊆ E := by
      intro a ha
      rcases mem_union.1 ha with h | h
      · exact mem_filter.2 ⟨mem_univ _, hM a h⟩
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
        exact mem_filter.2 ⟨mem_univ _, (hsymm _ _).1 (hM c hc)⟩
    have h10 := sum_le_sum_of_subset_of_nonneg (f := fun a => mu P g y a.1 a.2) h9
      fun a _ _ => (Real.exp_pos _).le
    rw [sum_union h8, h7] at h10
    rw [h6, two_mul]
    exact h10
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  unfold dual
  have h11 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ P.eps / 2 by positivity)
  nlinarith

/-- Total gain of a symmetric weighting. -/
noncomputable def total (f : W → W → ℝ) : ℝ := (∑ v, ∑ u ∈ N v, g v u * f v u) / 2

include hsymm hdeg hgs hg0 hg1 in
/-- The value of round `t`. -/
lemma round_bound (t : ℕ) :
    dual P N g (price P N g t) ≤ total N g (mt P N g t)
      + (P.Y + 1 + P.lam) * ∑ v, |P.L * (price P N g t v - price P N g (t+1) v)|
      + P.eps * P.b * Fintype.card W / 2 := by
  have he := P.eps0
  have hL := P.L_pos
  set y := price P N g t with hy
  set ℓ := load P N g y with hℓ
  set G : W → ℝ := fun v => P.L * (y v - price P N g (t+1) v) with hG
  have hℓ0 : ∀ v, 0 ≤ ℓ v := fun v => sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hy0 : ∀ v, 0 ≤ y v ∧ y v ≤ P.Y := fun v => price_mem P N g t v
  have hstep : ∀ v, price P N g (t+1) v = max 0 (min P.Y (y v - (1 - ℓ v) / P.L)) := by
    intro v; rw [price_succ, ← hy]; rfl
  -- the two consequences of a small gradient
  have key : ∀ v, max (ℓ v - 1) 0 ≤ |G v| ∧ y v * (1 - ℓ v) ≤ (P.Y + 1) * |G v| := by
    intro v
    rcases lt_or_ge 1 (ℓ v) with h | h
    · have hload : ℓ v ≤ P.b * rexp ((P.lam - y v) / P.eps) := by
        have h1 : ∀ u ∈ N v, mu P g y v u ≤ rexp ((P.lam - y v) / P.eps) := by
          intro u hu
          refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ he.le)
          linarith [hg1 v u hu, (hy0 u).1]
        refine (sum_le_sum h1).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v) (Real.exp_pos _).le
      have hb : (0:ℝ) < P.b := by exact_mod_cast P.b1
      have hmargin : y v < P.lam + P.eps * (P.b - 1) := by
        have h1 := h.trans_le hload
        have h2 : rexp ((y v - P.lam) / P.eps) < P.b := by
          have h3 : rexp ((P.lam - y v) / P.eps) = (rexp ((y v - P.lam) / P.eps))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [h3, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)] at h1
          exact h1
        have h4 := (Real.lt_log_iff_exp_lt hb).2 h2
        have h5 := Real.log_le_sub_one_of_pos hb
        have h6 := h4.trans_le h5
        rw [div_lt_iff₀ he] at h6
        linarith
      have hsmall : (ℓ v - 1) / P.L ≤ P.eps / 2 := by
        rw [div_le_iff₀ hL]
        have h1 : ℓ v ≤ P.b * rexp (P.lam / P.eps) := by
          refine hload.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (div_le_div_of_nonneg_right (by linarith [(hy0 v).1]) he.le)) hb.le)
        have h2 : P.eps / 2 * P.L = P.b * rexp (P.lam / P.eps) := by
          unfold Par.L; field_simp
        linarith
      have hY : y v - (1 - ℓ v) / P.L ≤ P.Y := by
        have h1 : y v - (1 - ℓ v) / P.L = y v + (ℓ v - 1) / P.L := by ring
        have h2 : P.Y = P.lam + P.eps * (P.b - 1) + P.eps := by unfold Par.Y; ring
        linarith
      have h0 : 0 ≤ y v - (1 - ℓ v) / P.L := by
        have : (1 - ℓ v) / P.L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
        linarith [(hy0 v).1]
      have hGv : G v = 1 - ℓ v := by
        simp only [hG]
        rw [hstep, min_eq_right hY, max_eq_right h0]
        field_simp
        ring
      rw [hGv, abs_of_neg (by linarith : 1 - ℓ v < 0), max_eq_left (by linarith : 0 ≤ ℓ v - 1)]
      refine ⟨by linarith, ?_⟩
      have h1 : y v * (1 - ℓ v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hy0 v).1 (by linarith)
      have h2 : 0 ≤ (P.Y + 1) * -(1 - ℓ v) :=
        mul_nonneg (by linarith [P.Y_nonneg]) (by linarith)
      linarith
    · refine ⟨by rw [max_eq_right (by linarith : ℓ v - 1 ≤ 0)]; exact abs_nonneg _, ?_⟩
      have hD : 0 ≤ 1 - ℓ v := by linarith
      have hle : y v - (1 - ℓ v) / P.L ≤ P.Y := by
        have : 0 ≤ (1 - ℓ v) / P.L := div_nonneg hD hL.le
        linarith [(hy0 v).2]
      rcases le_total 0 (y v - (1 - ℓ v) / P.L) with h0 | h0
      · have hGv : G v = 1 - ℓ v := by
          simp only [hG]
          rw [hstep, min_eq_right hle, max_eq_right h0]
          field_simp
          ring
        rw [hGv, abs_of_nonneg hD]
        exact mul_le_mul_of_nonneg_right (by linarith [(hy0 v).2]) hD
      · have hGv : G v = P.L * y v := by
          simp only [hG]
          rw [hstep, max_eq_left ((min_le_right _ _).trans h0), sub_zero]
        have h1 : y v ≤ (1 - ℓ v) / P.L := by linarith
        have h2 : (1 - ℓ v) ≤ 1 := by linarith [hℓ0 v]
        rw [hGv, abs_of_nonneg (mul_nonneg hL.le (hy0 v).1)]
        have h3 : y v * (1 - ℓ v) ≤ y v * 1 := mul_le_mul_of_nonneg_left h2 (hy0 v).1
        have h4 : y v * 1 ≤ P.L * y v := by
          rw [mul_one]
          exact le_mul_of_one_le_left (hy0 v).1 (le_trans one_le_two P.two_le_L)
        have h5 : P.L * y v ≤ (P.Y + 1) * (P.L * y v) :=
          le_mul_of_one_le_left (mul_nonneg hL.le (hy0 v).1) (by linarith [P.Y_nonneg])
        linarith
  -- identity between the dual value and the gain of `mu`
  have hmusymm : ∀ v u, mu P g y u v = mu P g y v u := by
    intro v u; unfold mu; rw [hgs]; ring_nf
  have hid : total N g (mu P g y) = ∑ v, y v * ℓ v
      + P.eps / 2 * ∑ v, ∑ u ∈ N v, mu P g y v u * Real.log (mu P g y v u) := by
    have h1 : ∀ v u, g v u * mu P g y v u = mu P g y v u * (y v + y u)
        + P.eps * (mu P g y v u * Real.log (mu P g y v u)) := by
      intro v u
      have : Real.log (mu P g y v u) = (g v u - y v - y u) / P.eps := Real.log_exp _
      rw [this]; field_simp; ring
    unfold total
    simp_rw [h1, sum_add_distrib, ← mul_sum]
    rw [sum_mu_shift P N g hsymm hgs y y]
    ring
  have hdual : dual P N g y ≤ total N g (mu P g y) + ∑ v, y v * (1 - ℓ v)
      + P.eps * P.b * Fintype.card W / 2 := by
    have h1 : ∑ v, ∑ u ∈ N v, mu P g y v u
        - ∑ v, ∑ u ∈ N v, mu P g y v u * Real.log (mu P g y v u) ≤ Fintype.card W * P.b := by
      rw [← sum_sub_distrib]
      have h2 : ∀ v, ∑ u ∈ N v, mu P g y v u
          - ∑ u ∈ N v, mu P g y v u * Real.log (mu P g y v u) ≤ (P.b : ℝ) := by
        intro v
        rw [← sum_sub_distrib]
        have h3 : ∀ u ∈ N v, mu P g y v u - mu P g y v u * Real.log (mu P g y v u) ≤ 1 := by
          intro u _
          have hm : 0 < mu P g y v u := Real.exp_pos _
          have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 hm)
          rw [Real.log_inv] at h4
          have h5 := mul_le_mul_of_nonneg_left h4 hm.le
          rw [mul_sub, mul_one, mul_inv_cancel₀ hm.ne', mul_neg] at h5
          linarith
        refine (sum_le_sum h3).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hdeg v
      refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ P.eps / 2 by positivity)
    have h7 : ∑ v, y v * (1 - ℓ v) = ∑ v, y v - ∑ v, y v * ℓ v := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [hid, h7]
    unfold dual
    linarith
  -- renormalisation
  have hloss : total N g (mu P g y) ≤ total N g (mt P N g t) + P.lam * ∑ v, max (ℓ v - 1) 0 := by
    set r : W → ℝ := fun v => max (ℓ v - 1) 0 / max 1 (ℓ v) with hr
    have hr0 : ∀ v, 0 ≤ r v := fun v =>
      div_nonneg (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
    have h1 : ∀ v, ∀ u ∈ N v, g v u * mu P g y v u
        ≤ g v u * mt P N g t v u + P.lam * (mu P g y v u * r v + mu P g y v u * r u) := by
      intro v u hu
      have hm : 0 < mu P g y v u := Real.exp_pos _
      have h2 : mt P N g t v u = mu P g y v u / max 1 (max (ℓ v) (ℓ u)) := by
        rw [mt, if_pos hu]
      have h3 : mu P g y v u - mt P N g t v u ≤ mu P g y v u * r v + mu P g y v u * r u := by
        have hrdef : ∀ w, r w = 1 - 1 / max 1 (ℓ w) := by
          intro w
          simp only [hr]
          have hpos : (0:ℝ) < max 1 (ℓ w) := lt_max_of_lt_left one_pos
          rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
          rcases le_total (ℓ w) 1 with h | h
          · rw [max_eq_right (by linarith : ℓ w - 1 ≤ 0), max_eq_left h, zero_add]
          · rw [max_eq_left (by linarith : 0 ≤ ℓ w - 1), max_eq_right h]; ring
        have h4 : 1 - 1 / max 1 (max (ℓ v) (ℓ u)) ≤ r v + r u := by
          rcases le_total (ℓ v) (ℓ u) with h | h
          · rw [max_eq_right h, ← hrdef]; exact le_add_of_nonneg_left (hr0 v)
          · rw [max_eq_left h, ← hrdef]; exact le_add_of_nonneg_right (hr0 u)
        have h5 := mul_le_mul_of_nonneg_left h4 hm.le
        rw [h2]
        have h6 : mu P g y v u * (1 - 1 / max 1 (max (ℓ v) (ℓ u)))
            = mu P g y v u - mu P g y v u / max 1 (max (ℓ v) (ℓ u)) := by ring
        linarith
      have h7 : 0 ≤ mu P g y v u - mt P N g t v u := by
        rw [h2, sub_nonneg]
        exact div_le_self hm.le (le_max_left _ _)
      have h8 := mul_le_mul (hg1 v u hu) h3 h7 P.lam0
      nlinarith
    have h9 := sum_le_sum (s := univ) fun v _ => sum_le_sum (h1 v)
    simp only [sum_add_distrib, ← mul_sum] at h9
    have h10 : ∑ v, ∑ u ∈ N v, mu P g y v u * r v = ∑ v, max (ℓ v - 1) 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_mul]
      change ℓ v * r v = _
      simp only [hr]
      rcases le_total (ℓ v) 1 with h | h
      · rw [max_eq_right (by linarith : ℓ v - 1 ≤ 0), zero_div, mul_zero]
      · rw [max_eq_right h, mul_div_cancel₀]
        linarith
    have h11 : ∑ v, ∑ u ∈ N v, mu P g y v u * r u = ∑ v, ∑ u ∈ N v, mu P g y v u * r v := by
      rw [sum_swap_edges N hsymm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [hmusymm]
    rw [h11, h10] at h9
    unfold total
    linarith
  have hsum1 : ∑ v, max (ℓ v - 1) 0 ≤ ∑ v, |G v| := sum_le_sum fun v _ => (key v).1
  have hsum2 : ∑ v, y v * (1 - ℓ v) ≤ (P.Y + 1) * ∑ v, |G v| := by
    rw [mul_sum]; exact sum_le_sum fun v _ => (key v).2
  have h12 := mul_le_mul_of_nonneg_left hsum1 P.lam0
  change dual P N g y ≤ total N g (mt P N g t) + (P.Y + 1 + P.lam) * ∑ v, |G v| + _
  nlinarith

/-- The error of the rule, per vertex. -/
noncomputable def err : ℝ :=
  (P.Y + 1 + P.lam) * √(2 * P.L * (P.Y + P.eps * P.b) / P.κ) + P.eps * P.b / 2

include hsymm hdeg hgs hg0 hg1 in
/-- The rule is nearly optimal. -/
theorem gain_le_rule (M : Finset (W × W)) (hM : ∀ a ∈ M, a.2 ∈ N a.1)
    (hfst : Set.InjOn Prod.fst (M : Set (W × W))) (hsnd : Set.InjOn Prod.snd (M : Set (W × W)))
    (hdisj : ∀ a ∈ M, ∀ a' ∈ M, a.1 ≠ a'.2) :
    ∑ a ∈ M, g a.1 a.2 ≤ total N g (mbar P N g) + Fintype.card W * err P := by
  have hκ : (0:ℝ) < P.κ := by exact_mod_cast P.κ0
  have hL := P.L_pos
  set n : ℝ := (Fintype.card W : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set G : ℕ → W → ℝ := fun t v => P.L * (price P N g t v - price P N g (t+1) v) with hG
  have h1 : ∀ t ∈ range P.κ, ∑ a ∈ M, g a.1 a.2 ≤ total N g (mt P N g t)
      + (P.Y + 1 + P.lam) * ∑ v, |G t v| + P.eps * P.b * n / 2 := fun t _ =>
    (gain_le_dual P N g hsymm M hM hfst hsnd hdisj _ (fun v => (price_mem P N g t v).1) hgs).trans
      (round_bound P N g hsymm hdeg hgs hg0 hg1 t)
  have h2 := sum_le_sum h1
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : ∑ t ∈ range P.κ, total N g (mt P N g t) = P.κ * total N g (mbar P N g) := by
    have h4 : ∀ v u, (P.κ:ℝ) * mbar P N g v u = ∑ t ∈ range P.κ, mt P N g t v u := fun v u => by
      unfold mbar; rw [mul_div_cancel₀ _ hκ.ne']
    unfold total
    rw [← sum_div, ← mul_div_assoc, sum_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum, ← h4]
    ring
  have h5 : ∑ t ∈ range P.κ, ∑ v, |G t v|
      ≤ P.κ * n * √(2 * P.L * (P.Y + P.eps * P.b) / P.κ) := by
    have h6 : (∑ a ∈ range P.κ ×ˢ (univ : Finset W), |G a.1 a.2|) ^ 2
        ≤ (P.κ * n) * ∑ a ∈ range P.κ ×ˢ (univ : Finset W), |G a.1 a.2| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := range P.κ ×ˢ (univ : Finset W))
        (f := fun a => |G a.1 a.2|)
      rwa [card_product, card_range, card_univ, Nat.cast_mul] at this
    rw [sum_product, sum_product] at h6
    simp only [sq_abs] at h6
    have h7 := sum_grad_sq P N g hsymm hdeg hgs hg0 hg1
    have h8 := h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    have hC : 0 ≤ 2 * P.L * (P.Y + P.eps * P.b) / P.κ := by
      have := P.Y_nonneg
      have := P.eps0
      positivity
    have h9 : (P.κ * n) * (2 * P.L * (n * (P.Y + P.eps * P.b)))
        = (P.κ * n * √(2 * P.L * (P.Y + P.eps * P.b) / P.κ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC]; field_simp
    rw [← hn, h9] at h8
    exact (abs_le_of_sq_le_sq' h8 (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).2
  have h10 := mul_le_mul_of_nonneg_left h5
    (show 0 ≤ P.Y + 1 + P.lam by linarith [P.Y_nonneg, P.lam0])
  rw [h3] at h2
  have h11 : (P.κ:ℝ) * ∑ a ∈ M, g a.1 a.2
      ≤ P.κ * (total N g (mbar P N g) + n * err P) := by
    unfold err
    nlinarith
  exact le_of_mul_le_mul_left h11 hκ

end Opt

/-! ## Locality -/

section Local

variable (N' : W → Finset W) (g' : W → W → ℝ) (D : Finset W)

/-- Vertices within distance `t` of `D`, in the union of the two graphs. -/
def ball : ℕ → Finset W
  | 0 => D
  | t+1 => ball t ∪ (ball t).biUnion fun v => N v ∪ N' v

lemma card_ball {b : ℕ} (hdeg : ∀ v, (N v).card ≤ b) (hdeg' : ∀ v, (N' v).card ≤ b) (t : ℕ) :
    (ball N N' D t).card ≤ D.card * (2*b+1) ^ t := by
  induction t with
  | zero => simp [ball]
  | succ t ih =>
    have h1 : ((ball N N' D t).biUnion fun v => N v ∪ N' v).card
        ≤ (ball N N' D t).card * (2*b) := by
      refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
      refine (card_union_le _ _).trans ?_
      have := hdeg v
      have := hdeg' v
      omega
    have h2 := card_union_le (ball N N' D t) ((ball N N' D t).biUnion fun v => N v ∪ N' v)
    change (ball N N' D t ∪ (ball N N' D t).biUnion fun v => N v ∪ N' v).card ≤ _
    refine h2.trans ?_
    refine le_trans (Nat.add_le_add le_rfl h1) ?_
    rw [pow_succ]
    calc (ball N N' D t).card + (ball N N' D t).card * (2*b)
        = (ball N N' D t).card * (2*b+1) := by ring
      _ ≤ D.card * (2*b+1)^t * (2*b+1) := Nat.mul_le_mul ih le_rfl
      _ = _ := by ring

variable (hsymm : ∀ v u, u ∈ N v ↔ v ∈ N u) (hsymm' : ∀ v u, u ∈ N' v ↔ v ∈ N' u)
  (hN : ∀ v, v ∉ D → N v = N' v) (hg : ∀ v, v ∉ D → ∀ u ∈ N v, g v u = g' v u)

lemma ball_mono (t : ℕ) : ball N N' D t ⊆ ball N N' D (t+1) := subset_union_left

lemma not_mem_D {t : ℕ} {v : W} (h : v ∉ ball N N' D t) : v ∉ D := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih fun h' => h (ball_mono N N' D t h')

include hsymm in
lemma nbr_not_mem {t : ℕ} {v u : W} (h : v ∉ ball N N' D (t+1)) (hu : u ∈ N v) :
    u ∉ ball N N' D t := fun h' =>
  h (mem_union_right _ (mem_biUnion.2 ⟨u, h', mem_union_left _ ((hsymm v u).1 hu)⟩))

include hsymm hN hg in
lemma local_price (t : ℕ) : ∀ v, v ∉ ball N N' D t → price P N g t v = price P N' g' t v := by
  induction t with
  | zero => intro v _; rw [price_zero, price_zero]
  | succ t ih =>
    intro v hv
    have hvD := not_mem_D N N' D hv
    have h1 : v ∉ ball N N' D t := fun h => hv (ball_mono N N' D t h)
    have h2 : load P N g (price P N g t) v = load P N' g' (price P N' g' t) v := by
      unfold load
      rw [← hN v hvD]
      refine sum_congr rfl fun u hu => ?_
      unfold mu
      rw [ih v h1, ih u (nbr_not_mem N N' D hsymm hv hu), hg v hvD u hu]
    rw [price_succ, price_succ]
    unfold step
    rw [h2, ih v h1]

include hsymm hN hg in
lemma local_mbar {v : W} (hv : v ∉ ball N N' D (P.κ+1)) (u : W) :
    mbar P N g v u = mbar P N' g' v u := by
  have hvD := not_mem_D N N' D hv
  by_cases hu : u ∈ N v
  swap
  · rw [mbar_of_not_mem P N g hu, mbar_of_not_mem P N' g' (hN v hvD ▸ hu)]
  have huB : u ∉ ball N N' D P.κ := nbr_not_mem N N' D hsymm hv hu
  have huD := not_mem_D N N' D huB
  have mono : ∀ a b, a ≤ b → ball N N' D a ⊆ ball N N' D b := fun a b h =>
    monotone_nat_of_le_succ (f := ball N N' D) (fun t => ball_mono N N' D t) h
  unfold mbar
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.1 ht
  have hv1 : v ∉ ball N N' D (t+1) := fun h => hv (mono _ _ (by omega) h)
  have hvt : v ∉ ball N N' D t := fun h => hv1 (ball_mono N N' D t h)
  have hut : u ∉ ball N N' D t := fun h => huB (mono _ _ ht'.le h)
  have hload : ∀ w, w ∉ D → (∀ x ∈ N w, x ∉ ball N N' D t) → w ∉ ball N N' D t →
      load P N g (price P N g t) w = load P N' g' (price P N' g' t) w := by
    intro w hwD hnb hw
    unfold load
    rw [← hN w hwD]
    refine sum_congr rfl fun x hx => ?_
    unfold mu
    rw [local_price P N g N' g' D hsymm hN hg t w hw,
      local_price P N g N' g' D hsymm hN hg t x (hnb x hx), hg w hwD x hx]
  have hnv : ∀ x ∈ N v, x ∉ ball N N' D t := fun x hx =>
    nbr_not_mem N N' D hsymm hv1 hx
  have hnu : ∀ x ∈ N u, x ∉ ball N N' D t := fun x hx => by
    have : u ∉ ball N N' D (t+1) := fun h => huB (mono _ _ (by omega) h)
    exact nbr_not_mem N N' D hsymm this hx
  unfold mt
  rw [if_pos hu, if_pos (hN v hvD ▸ hu), hload v hvD hnv hvt, hload u huD hnu hut]
  unfold mu
  rw [local_price P N g N' g' D hsymm hN hg t v hvt,
    local_price P N g N' g' D hsymm hN hg t u hut, hg v hvD u hu]

include hsymm hN hg in
/-- Changing the graph near `D` changes the rule by at most twice the size of the ball. -/
theorem sum_abs_mbar_sub :
    ∑ v, ∑ u, |mbar P N g v u - mbar P N' g' v u| ≤ 2 * (ball N N' D (P.κ+1)).card := by
  set B := ball N N' D (P.κ+1)
  have h1 : ∑ v, ∑ u, |mbar P N g v u - mbar P N' g' v u|
      = ∑ v ∈ B, ∑ u, |mbar P N g v u - mbar P N' g' v u| := by
    refine (sum_subset (subset_univ B) fun v _ hv => ?_).symm
    refine sum_eq_zero fun u _ => ?_
    rw [local_mbar P N g N' g' D hsymm hN hg hv u, sub_self, abs_zero]
  have h2 : ∀ v ∈ B, ∑ u, |mbar P N g v u - mbar P N' g' v u| ≤ 2 := by
    intro v _
    have h3 : ∀ u, |mbar P N g v u - mbar P N' g' v u| ≤ mbar P N g v u + mbar P N' g' v u := by
      intro u
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (mbar_nonneg _ _ _ _ _), abs_of_nonneg (mbar_nonneg _ _ _ _ _)]
    refine (sum_le_sum fun u _ => h3 u).trans ?_
    rw [sum_add_distrib]
    linarith [sum_mbar_le_univ P N g v, sum_mbar_le_univ P N' g' v]
  rw [h1]
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

end Local

/-! ## Invariance under local isomorphisms -/

section Cover

variable {W' : Type*} [DecidableEq W'] (N' : W' → Finset W') (g' : W' → W' → ℝ) (φ : W → W')
  (S : ℕ → Set W) (hmono : ∀ k, S (k+1) ⊆ S k)
  (hnb : ∀ k v, v ∈ S (k+1) → ∀ u ∈ N v, u ∈ S k)
  (hiso : ∀ k v, v ∈ S (k+1) → N' (φ v) = (N v).image φ ∧ Set.InjOn φ (N v) ∧
    ∀ u ∈ N v, g' (φ v) (φ u) = g v u)

include hiso in
omit [Fintype W] [DecidableEq W] in
lemma cover_load {k : ℕ} {v : W} (hv : v ∈ S (k+1)) (y : W → ℝ) (y' : W' → ℝ)
    (h0 : y' (φ v) = y v) (h1 : ∀ u ∈ N v, y' (φ u) = y u) :
    load P N' g' y' (φ v) = load P N g y v := by
  obtain ⟨hN, hinj, hg⟩ := hiso k v hv
  unfold load
  rw [hN, sum_image hinj]
  refine sum_congr rfl fun u hu => ?_
  unfold mu
  rw [hg u hu, h0, h1 u hu]

include hmono hnb hiso in
omit [Fintype W] [DecidableEq W] in
lemma cover_price (t : ℕ) : ∀ v ∈ S t, price P N' g' t (φ v) = price P N g t v := by
  induction t with
  | zero => intro v _; rw [price_zero, price_zero]
  | succ t ih =>
    intro v hv
    have h0 := ih v (hmono t hv)
    have h1 : ∀ u ∈ N v, price P N' g' t (φ u) = price P N g t u := fun u hu =>
      ih u (hnb t v hv u hu)
    rw [price_succ, price_succ]
    unfold step
    rw [cover_load P N g N' g' φ S hiso hv _ _ h0 h1, h0]

include hmono hnb hiso in
omit [Fintype W] in
theorem cover_mbar {v u : W} (hv : v ∈ S (P.κ+1)) (hu : u ∈ N v) :
    mbar P N' g' (φ v) (φ u) = mbar P N g v u := by
  have mono : ∀ a b, a ≤ b → S b ⊆ S a := fun a b h =>
    antitone_nat_of_succ_le (f := S) hmono h
  unfold mbar
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.1 ht
  have hv2 : v ∈ S (t+2) := mono _ _ (by omega) hv
  have hv1 : v ∈ S (t+1) := hmono _ hv2
  have hu1 : u ∈ S (t+1) := hnb _ v hv2 u hu
  have hload : ∀ w ∈ S (t+1), load P N' g' (price P N' g' t) (φ w)
      = load P N g (price P N g t) w := fun w hw =>
    cover_load P N g N' g' φ S hiso hw _ _
      (cover_price P N g N' g' φ S hmono hnb hiso t w (hmono t hw))
      (fun x hx => cover_price P N g N' g' φ S hmono hnb hiso t x (hnb t w hw x hx))
  obtain ⟨hN, _, hg⟩ := hiso _ v hv1
  have hmem : φ u ∈ N' (φ v) := by rw [hN]; exact mem_image_of_mem _ hu
  unfold mt
  rw [if_pos hu, if_pos hmem, hload v hv1, hload u hu1]
  unfold mu
  rw [hg u hu, cover_price P N g N' g' φ S hmono hnb hiso t v (hmono t hv1),
    cover_price P N g N' g' φ S hmono hnb hiso t u (hmono t hu1)]

end Cover

end RandomAssignment.LocalRule
