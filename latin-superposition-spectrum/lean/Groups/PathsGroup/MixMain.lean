module

public import Groups.PathsGroup.Defs
public import Groups.PathsGroup.Mix

/-!
# `WalkMix`

`F i j A B (x, y) = tr (ρ i x A) tr (ρ j y⁻¹ B)`. Two steps of the walk multiply `F i i` by `(n / d i)²` and send `F i j` to `0` for
`i ≠ j`. The indicator of a pair is a combination of the `F i j` (regular character).
-/

@[expose] public section

namespace Groups.PG

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

lemma walks_zero (z : Fin 0 → G) (p : G × G) : walks z p = p := by simp [walks]

lemma walks_cons {m : ℕ} (a : G) (z : Fin m → G) (p : G × G) : walks (Fin.cons a z : Fin (m + 1) → G) p = walks z (walk p a) := by
  unfold walks
  rw [List.ofFn_succ, List.foldl_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma sum_walks (m : ℕ) (f : G × G → ℂ) (p : G × G) :
    ∑ z : Fin (m + 1) → G, f (walks z p) = ∑ a, ∑ z : Fin m → G, f (walks z (walk p a)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => G)]
  exact sum_congr rfl fun q _ => by rw [← walks_cons]; rfl

namespace Wed

variable (W : Wed G)

/-- The functions on pairs. -/
noncomputable def F (i j : Fin W.N) (A : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (B : Matrix (Fin (W.d j)) (Fin (W.d j)) ℂ)
    (p : G × G) : ℂ := (W.ρ i p.1 * A).trace * (W.ρ j p.2⁻¹ * B).trace

lemma step_form (i j : Fin W.N) (A : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (B : Matrix (Fin (W.d j)) (Fin (W.d j)) ℂ) (p : G × G)
    (z : G) : W.F i j A B (walk p z) = (W.ρ i z * (W.ρ i p.2⁻¹ * A)).trace * (W.ρ j z⁻¹ * (W.ρ j p.1 * B)).trace := by
  unfold F walk
  dsimp only
  rw [W.ρ_mul, mul_inv_rev, inv_inv, W.ρ_mul, Matrix.mul_assoc, Matrix.mul_assoc]

lemma one_step_ne {i j : Fin W.N} (hij : i ≠ j) (A : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (B : Matrix (Fin (W.d j)) (Fin (W.d j)) ℂ)
    (p : G × G) : ∑ z, W.F i j A B (walk p z) = 0 := by
  rw [sum_congr rfl fun z _ => W.step_form i j A B p z]
  exact W.traces_ne hij _ _

lemma two_steps (i : Fin W.N) (A B : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (p : G × G) :
    ∑ z, ∑ z', W.F i i A B (walk (walk p z) z') = ((Fintype.card G : ℂ) / W.d i) ^ 2 * W.F i i A B p := by
  have h1 : ∀ z, ∑ z', W.F i i A B (walk (walk p z) z') = (Fintype.card G : ℂ) / W.d i *
      ((W.ρ i z * (W.ρ i p.2⁻¹ * B) * W.ρ i z⁻¹) * (W.ρ i p.1 * A)).trace := by
    intro z
    rw [sum_congr rfl fun z' _ => W.step_form i i A B (walk p z) z', W.traces_eq]
    congr 1
    unfold walk
    dsimp only
    rw [mul_inv_rev, inv_inv, W.ρ_mul, W.ρ_mul, Matrix.trace_mul_comm]
    have e1 : W.ρ i z * W.ρ i p.2⁻¹ * B * (W.ρ i z⁻¹ * W.ρ i p.1 * A) =
        (W.ρ i z * (W.ρ i p.2⁻¹ * B) * W.ρ i z⁻¹) * (W.ρ i p.1 * A) := by simp only [Matrix.mul_assoc]
    rw [e1]
  rw [sum_congr rfl fun z _ => h1 z, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, W.mean_eq, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  unfold F
  ring

lemma many_ne {i j : Fin W.N} (hij : i ≠ j) (A : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (B : Matrix (Fin (W.d j)) (Fin (W.d j)) ℂ)
    (m : ℕ) : ∀ p : G × G, ∑ z : Fin (m + 1) → G, W.F i j A B (walks z p) = 0 := by
  induction m with
  | zero =>
    intro p
    rw [sum_walks]
    have : ∀ a, ∑ z : Fin 0 → G, W.F i j A B (walks z (walk p a)) = W.F i j A B (walk p a) := fun a => by
      rw [Fintype.sum_unique, walks_zero]
    rw [sum_congr rfl fun a _ => this a, W.one_step_ne hij]
  | succ m ih =>
    intro p
    rw [sum_walks]
    exact sum_eq_zero fun a _ => ih _

lemma many_eq (i : Fin W.N) (A B : Matrix (Fin (W.d i)) (Fin (W.d i)) ℂ) (k : ℕ) : ∀ p : G × G,
    ∑ z : Fin (2 * k) → G, W.F i i A B (walks z p) = ((Fintype.card G : ℂ) / W.d i) ^ (2 * k) * W.F i i A B p := by
  induction k with
  | zero =>
    intro p
    change ∑ z : Fin 0 → G, W.F i i A B (walks z p) = _
    rw [Fintype.sum_unique, walks_zero]; simp
  | succ k ih =>
    intro p
    change ∑ z : Fin (2 * k + 1 + 1) → G, W.F i i A B (walks z p) = _
    rw [sum_walks, sum_congr rfl fun a _ => sum_walks (2 * k) _ _, sum_congr rfl fun a _ => sum_congr rfl fun b _ => ih _]
    simp_rw [← Finset.mul_sum]
    rw [W.two_steps]; ring

/-- The number of words, exactly. -/
theorem count_eq (k : ℕ) (x y x' y' : G) :
    (Fintype.card G : ℂ) ^ 2 * ((univ.filter fun z : Fin (2 * k + 2) → G => walks z (x, y) = (x', y')).card : ℂ) =
      ∑ i, (W.d i : ℂ) ^ 2 * (((Fintype.card G : ℂ) / W.d i) ^ (2 * k + 2) *
        ((W.ρ i (x * x'⁻¹)).trace * (W.ρ i (y⁻¹ * y')).trace)) := by
  have ind : ∀ p : G × G, ∑ i, ∑ j, (W.d i : ℂ) * W.d j * W.F i j (W.ρ i x'⁻¹) (W.ρ j y') p =
      if p = (x', y') then (Fintype.card G : ℂ) ^ 2 else 0 := by
    intro p
    have h1 := W.regular (p.1 * x'⁻¹)
    have h2 := W.regular (p.2⁻¹ * y')
    have e : ∑ i, ∑ j, (W.d i : ℂ) * W.d j * W.F i j (W.ρ i x'⁻¹) (W.ρ j y') p =
        (∑ i, (W.d i : ℂ) * (W.ρ i (p.1 * x'⁻¹)).trace) * ∑ j, (W.d j : ℂ) * (W.ρ j (p.2⁻¹ * y')).trace := by
      rw [Finset.sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [W.ρ_mul, W.ρ_mul]; unfold F; ring
    rw [e, h1, h2]
    by_cases h3 : p.1 = x' <;> by_cases h4 : p.2 = y'
    · rw [if_pos (by rw [h3, mul_inv_cancel]), if_pos (by rw [h4, inv_mul_cancel]), if_pos (Prod.ext h3 h4)]; ring
    · rw [if_neg (show ¬p.2⁻¹ * y' = 1 from fun h => h4 (inv_mul_eq_one.1 h)), if_neg fun h => h4 (congrArg Prod.snd h), mul_zero]
    · rw [if_neg (show ¬p.1 * x'⁻¹ = 1 from fun h => h3 (mul_inv_eq_one.1 h)), if_neg fun h => h3 (congrArg Prod.fst h), zero_mul]
    · rw [if_neg (show ¬p.1 * x'⁻¹ = 1 from fun h => h3 (mul_inv_eq_one.1 h)), if_neg fun h => h3 (congrArg Prod.fst h), zero_mul]
  have h1 : (Fintype.card G : ℂ) ^ 2 * ((univ.filter fun z : Fin (2 * k + 2) → G => walks z (x, y) = (x', y')).card : ℂ) =
      ∑ z : Fin (2 * k + 2) → G, ∑ i, ∑ j, (W.d i : ℂ) * W.d j * W.F i j (W.ρ i x'⁻¹) (W.ρ j y') (walks z (x, y)) := by
    rw [sum_congr rfl fun z _ => ind (walks z (x, y)), ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · rw [← Finset.mul_sum]
    have := W.many_eq i (W.ρ i x'⁻¹) (W.ρ i y') (k + 1) (x, y)
    change ∑ z : Fin (2 * k + 2) → G, _ = _ at this
    rw [this]
    unfold F
    rw [W.ρ_mul, W.ρ_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  · intro j _ hj
    rw [← Finset.mul_sum]
    have := W.many_ne hj.symm (W.ρ i x'⁻¹) (W.ρ j y') (2 * k + 1) (x, y)
    change ∑ z : Fin (2 * k + 2) → G, _ = _ at this
    rw [this, mul_zero]
  · exact fun h => absurd (mem_univ _) h

end Wed

theorem walkMix : WalkMix := by
  classical
  intro G _ _ _ m hm hm2 x y x' y' hab
  obtain ⟨W⟩ := exists_wed G
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := by
    obtain ⟨r, hr⟩ := hm
    exact ⟨r - 1, by omega⟩
  set M := 2 * k + 2 with hM
  set c := (univ.filter fun z : Fin M → G => walks z (x, y) = (x', y')).card with hc
  have n0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card G : ℝ) with hn
  -- the commutator subgroup
  have hb : bord G = (univ.filter fun g : G => g ∈ commutator G).card :=
    Nat.subtype_card _ fun g => by simp
  have hK := W.card_one
  rw [← hb] at hK
  set K := (univ.filter fun i => W.d i = 1).card with hKd
  have hK' : (K : ℝ) * bord G = n := by rw [hn, ← hK]; push_cast; ring
  have b0 : (bord G : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at hK'; exact n0.ne hK'
  -- the terms
  let t : Fin W.N → ℂ := fun i => (W.ρ i (x * x'⁻¹)).trace * (W.ρ i (y⁻¹ * y')).trace
  have t1 : ∀ i, W.d i = 1 → t i = 1 := by
    intro i hi
    have h1 : t i = (W.ρ i (x * x'⁻¹ * (y⁻¹ * y'))).trace := by rw [W.ρ_mul i (x * x'⁻¹), W.trace_mul_one hi]
    rw [h1]
    refine W.char_one hi ?_
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    have h2 : Group.Abelianization.of x / Group.Abelianization.of y = Group.Abelianization.of x' / Group.Abelianization.of y' := hab
    rw [div_eq_div_iff_mul_eq_mul] at h2
    calc _ = (Group.Abelianization.of x * Group.Abelianization.of y') *
          (Group.Abelianization.of x' * Group.Abelianization.of y)⁻¹ := by rw [mul_inv]; ac_rfl
      _ = 1 := by rw [h2, mul_inv_cancel]
  have t2 : ∀ i, ‖t i‖ ≤ (W.d i : ℝ) ^ 2 := by
    intro i
    rw [norm_mul, pow_two]
    exact mul_le_mul (W.norm_char i _) (W.norm_char i _) (norm_nonneg _) (Nat.cast_nonneg _)
  have key : ((n ^ 2 * ((c : ℝ) - n ^ M / (n * bord G)) : ℝ) : ℂ) =
      ∑ i, ((W.d i : ℂ) ^ 2 * (((n : ℂ) / W.d i) ^ M * t i) - if W.d i = 1 then (n : ℂ) ^ M else 0) := by
    have h1 := W.count_eq k x y x' y'
    have h2 : n ^ 2 * (n ^ M / (n * bord G)) = K * n ^ M := by
      rw [← hK'] at n0 ⊢
      have : (K : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at n0; exact lt_irrefl _ n0
      field_simp
    rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_sub, h2]
    push_cast
    rw [hn]
    push_cast
    rw [h1]
  have small : ∀ i, ‖(W.d i : ℂ) ^ 2 * (((n : ℂ) / W.d i) ^ M * t i) - if W.d i = 1 then (n : ℂ) ^ M else 0‖ ≤
      n ^ M * (1 / 2) ^ M * ((W.d i : ℝ) ^ 2 * (W.d i : ℝ) ^ 2) := by
    intro i
    split_ifs with h
    · rw [t1 i h, h]
      simp only [Nat.cast_one, one_pow, div_one, mul_one, one_mul, sub_self, norm_zero]
      positivity
    · have d2 : (2 : ℝ) ≤ W.d i := by have := W.pos i; exact_mod_cast (by omega : 2 ≤ W.d i)
      rw [sub_zero, norm_mul, norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg n0.le]
      have h1 : (n / W.d i) ^ M ≤ n ^ M * (1 / 2) ^ M := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) d2) n0.le
      calc (W.d i : ℝ) ^ 2 * ((n / W.d i) ^ M * ‖t i‖) ≤ (W.d i : ℝ) ^ 2 * (n ^ M * (1 / 2) ^ M * (W.d i : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul h1 (t2 i) (norm_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
  have sq4 : ∑ i, (W.d i : ℝ) ^ 2 * (W.d i : ℝ) ^ 2 ≤ n ^ 2 := by
    have h1 := W.sum_sq
    rw [← hn] at h1
    rw [pow_two, ← h1, Finset.sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact single_le_sum (f := fun i => (W.d i : ℝ) ^ 2) (fun i _ => by positivity) (mem_univ i)
  have total : ‖((n ^ 2 * ((c : ℝ) - n ^ M / (n * bord G)) : ℝ) : ℂ)‖ ≤ n ^ M * (1 / 2) ^ M * n ^ 2 := by
    rw [key]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => small i).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left sq4 (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2), mul_comm (n ^ 2)] at total
  have h1 := le_of_mul_le_mul_right total (by positivity : (0 : ℝ) < n ^ 2)
  refine h1.trans ?_
  have : 0 ≤ n ^ M * (1 / 2) ^ M := by positivity
  linarith

end Groups.PG
