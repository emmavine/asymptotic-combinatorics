module

public import BoundedDegree.Local.Bregman
public import BoundedDegree.Hypotheses

@[expose] public section

/-!
# The crude bound, valid for every regular graph

`log X_{j,a}(G) ≤ N (4a² + 1 + log (a j)) / (2 j) + 1/4`.

This replaces Proposition IX.4(b) of the article: an `a`-factor with its edges at each vertex numbered is a perfect
matching of the blow-up of `G` by `a`, which is `a j`-regular, so the bound of Kahn–Lovász applies.
-/

namespace BoundedDegree.Local

open Finset Equiv OneFactorizations BoundedDegree
open scoped Classical

noncomputable section

variable {N a j : ℕ}

/-- The blow-up of `G` by `a`, on `Fin M`. -/
def blow {M : ℕ} (G : SimpleGraph (Fin N)) (e : Fin M ≃ Fin N × Fin a) : SimpleGraph (Fin M) :=
  G.comap fun x => (e x).1

lemma blow_degree {M : ℕ} (G : SimpleGraph (Fin N)) (e : Fin M ≃ Fin N × Fin a) (hG : IsRegular G j)
    (x : Fin M) : (univ.filter ((blow G e).Adj x)).card = a * j := by
  have h : (univ.filter ((blow G e).Adj x)).card = ((univ.filter (G.Adj (e x).1)) ×ˢ (univ : Finset (Fin a))).card := by
    refine card_equiv e fun y => ?_
    rw [mem_filter, mem_product, mem_filter]
    simp [blow]
  have hd : (univ.filter (G.Adj (e x).1)).card = j := by
    rw [← hG (e x).1, Set.ncard_eq_toFinset_card']
    congr 1; ext w; simp
  rw [h, card_product, hd, card_univ, Fintype.card_fin, mul_comm]

/-- `Z_a(G) (a!)^N` is at most the number of perfect matchings of the blow-up. -/
lemma Zf_mul_le {M : ℕ} (G : SimpleGraph (Fin N)) (e : Fin M ≃ Fin N × Fin a) :
    Zf G a * a.factorial ^ N ≤ Z (blow G e) := by
  have nb : ∀ F ∈ factorsOf G a, ∀ v, Nonempty (Fin a ≃ {w // F.Adj v w}) := by
    intro F hF v
    have h : (F.neighborSet v).ncard = a := (mem_filter.1 hF).2.2 v
    have c : Fintype.card {w // F.Adj v w} = a := by
      rw [← h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    exact ⟨(Fintype.equivFinOfCardEq c).symm⟩
  set T := (factorsOf G a).sigma fun F =>
    (univ : Finset (∀ v, Fin a → Fin N)).filter fun f => ∀ v, Function.Injective (f v) ∧ ∀ w, (∃ i, f v i = w) ↔ F.Adj v w
    with hT
  have low : Zf G a * a.factorial ^ N ≤ T.card := by
    rw [hT, card_sigma]
    unfold Zf
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun F hF => ?_
    have g := fun v => (nb F hF v).some
    have : ((univ : Finset (∀ _ : Fin N, Perm (Fin a)))).card = a.factorial ^ N := by
      rw [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    rw [← this]
    refine card_le_card_of_injOn (fun p v i => ((g v) (p v i)).1) (fun p _ => ?_) fun p _ q _ h => ?_
    · rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, fun v => ⟨fun i k h => (p v).injective ((g v).injective (Subtype.ext h)), fun w => ?_⟩⟩
      constructor
      · rintro ⟨i, rfl⟩
        exact ((g v) (p v i)).2
      · intro h
        refine ⟨(p v).symm ((g v).symm ⟨w, h⟩), ?_⟩
        simp
    · funext v
      refine Equiv.ext fun i => ?_
      have := congrFun (congrFun h v) i
      exact (g v).injective (Subtype.ext this)
  refine low.trans ?_
  -- the matching of a numbered factor
  have mate : ∀ x ∈ T, ∀ p : Fin N × Fin a, ∃ k : Fin a, x.2 (x.2 p.1 p.2) k = p.1 := by
    intro x hx p
    rw [hT, mem_sigma, mem_filter] at hx
    obtain ⟨-, -, h⟩ := hx
    have h1 : x.1.Adj p.1 (x.2 p.1 p.2) := ((h p.1).2 _).1 ⟨_, rfl⟩
    exact ((h _).2 _).2 h1.symm
  set τ : (x : Σ _ : SimpleGraph (Fin N), ∀ _ : Fin N, Fin a → Fin N) → x ∈ T → Fin N × Fin a → Fin N × Fin a :=
    fun x hx p => (x.2 p.1 p.2, (mate x hx p).choose) with hτ
  have τs : ∀ (x : Σ _ : SimpleGraph (Fin N), ∀ _ : Fin N, Fin a → Fin N) (hx : x ∈ T) (p : Fin N × Fin a),
      x.2 (τ x hx p).1 (τ x hx p).2 = p.1 := fun x hx p => (mate x hx p).choose_spec
  have inv : ∀ x hx, Function.Involutive (τ x hx) := by
    intro x hx p
    have hx' := hx
    rw [hT, mem_sigma, mem_filter] at hx'
    have h1 : (τ x hx (τ x hx p)).1 = p.1 := τs x hx p
    have h2 : (τ x hx (τ x hx p)).2 = p.2 := by
      have h3 := τs x hx (τ x hx p)
      rw [h1] at h3
      exact (hx'.2.2 p.1).1 h3
    exact Prod.ext h1 h2
  set σ : (x : Σ _ : SimpleGraph (Fin N), ∀ _ : Fin N, Fin a → Fin N) → Perm (Fin M) := fun x =>
    if hx : x ∈ T then permCongr e.symm (Function.Involutive.toPerm _ (inv x hx)) else 1 with hσ
  have σa : ∀ x (hx : x ∈ T) p, σ x (e.symm p) = e.symm (τ x hx p) := by
    intro x hx p
    simp only [hσ, dif_pos hx, permCongr_apply, symm_symm, apply_symm_apply]
    rfl
  have adjF : ∀ x ∈ T, ∀ v w, x.1.Adj v w ↔ ∃ i, x.2 v i = w := by
    intro x hx v w
    rw [hT, mem_sigma, mem_filter] at hx
    exact ((hx.2.2 v).2 w).symm
  refine card_le_card_of_injOn σ (fun x hx => ?_) fun x hx y hy h => ?_
  · rw [mem_coe] at hx
    have hle : x.1 ≤ G := by
      rw [hT, mem_sigma] at hx
      exact (mem_filter.1 hx.1).2.1
    have key : ∀ p, x.1.Adj p.1 (τ x hx p).1 := fun p => (adjF x hx _ _).2 ⟨p.2, rfl⟩
    have each : ∀ z, σ x z = e.symm (τ x hx (e z)) := fun z => by
      conv_lhs => rw [← e.symm_apply_apply z]
      exact σa x hx _
    rw [mem_coe, mem_filter]
    refine ⟨?_, fun z => ?_⟩
    · simp only [matchings, mem_filter, mem_univ, true_and, IsMatching]
      refine ⟨fun z h => ?_, fun z => ?_⟩
      · rw [each] at h
        have h1 : τ x hx (e z) = e z := by
          have := congrArg e h
          rwa [e.apply_symm_apply] at this
        have := key (e z)
        rw [h1] at this
        exact this.ne rfl
      · rw [each z, σa x hx, inv x hx, e.symm_apply_apply]
    · rw [each]
      show G.Adj (e z).1 (e (e.symm (τ x hx (e z)))).1
      rw [e.apply_symm_apply]
      exact hle (key (e z))
  · rw [mem_coe] at hx hy
    have ht : ∀ p, τ x hx p = τ y hy p := by
      intro p
      have := congrArg (fun s : Perm (Fin M) => s (e.symm p)) h
      simp only [σa x hx, σa y hy] at this
      exact e.symm.injective this
    have hf : x.2 = y.2 := by
      funext v i
      exact congrArg Prod.fst (ht (v, i))
    have hF : x.1 = y.1 := by
      ext v w
      rw [adjF x hx, adjF y hy, hf]
    exact Sigma.ext hF (heq_of_eq hf)

/-- **The crude bound.** -/
lemma log_Zf_le (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (ha : 1 ≤ a) (hj : 1 ≤ j) (hNa : Even (N * a))
    (hZ : 0 < Zf G a) :
    Real.log (Zf G a) ≤ (N : ℝ) / (2 * j) * Real.log ((a * j).factorial) - N * Real.log a.factorial := by
  obtain ⟨n, hn⟩ := hNa
  have hn' : N * a = 2 * n := by omega
  let e : Fin (2 * n) ≃ Fin N × Fin a := (finCongr hn'.symm).trans finProdFinEquiv.symm
  have h1 := Zf_mul_le G e
  have f0 : 0 < a.factorial ^ N := pow_pos (Nat.factorial_pos _) _
  have Z0 : 0 < Z (blow G e) := lt_of_lt_of_le (Nat.mul_pos hZ f0) h1
  have h2 := log_Z_le (j := a * j) (blow G e) (fun x => blow_degree G e hG x) Z0
  have h3 : Real.log (Zf G a) + N * Real.log a.factorial ≤ Real.log (Z (blow G e)) := by
    have h4 : ((Zf G a : ℝ) * (a.factorial : ℝ) ^ N) ≤ (Z (blow G e) : ℝ) := by exact_mod_cast h1
    have z0 : (0 : ℝ) < Zf G a := by exact_mod_cast hZ
    have fa : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have := Real.log_le_log (mul_pos z0 (pow_pos fa N)) h4
    rwa [Real.log_mul z0.ne' (pow_pos fa N).ne', Real.log_pow] at this
  have e2 : (n : ℝ) / ((a * j : ℕ) : ℝ) = (N : ℝ) / (2 * j) := by
    have h5 : (N : ℝ) * a = 2 * n := by exact_mod_cast hn'
    have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have j0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
    linear_combination -h5
  rw [e2] at h2
  linarith

/-- `log n! ≤ n log n - n + log n + 1`. -/
lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log n.factorial ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    -- `n log (1 + 1/n) ≥ 1 - 1/(n+1)`
    have h1 : 1 - (n : ℝ) / (n + 1) ≤ Real.log (n + 1) - Real.log n := by
      have := Real.one_sub_inv_le_log_of_pos (x := (n + 1 : ℝ) / n) (by positivity)
      rw [inv_div, Real.log_div (by positivity) n0.ne'] at this
      exact this
    have h2 : (1 : ℝ) ≤ (n + 1) * (Real.log (n + 1) - Real.log n) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ n + 1 by positivity)
      have e : ((n : ℝ) + 1) * (1 - n / (n + 1)) = 1 := by field_simp; ring
      rwa [e] at h3
    nlinarith

lemma log_W (N s : ℕ) : Real.log (W N s) = N * (Real.log s.factorial - (s : ℝ) / 2 * Real.log s) := by
  unfold W
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp
  have s0 : (0 : ℝ) < s := by exact_mod_cast h
  have f0 : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [Real.log_pow, Real.log_div f0.ne' (Real.rpow_pos_of_pos s0 _).ne', Real.log_rpow s0]

lemma W_pos (N s : ℕ) : 0 < W N s := by
  unfold W
  refine pow_pos (div_pos (by exact_mod_cast Nat.factorial_pos _) ?_) _
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp
  exact Real.rpow_pos_of_pos (by exact_mod_cast h) _

lemma cc_pos : 0 < cc := mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)

lemma Bf_pos (N j a : ℕ) : 0 < Bf N j a := div_pos (mul_pos cc_pos (W_pos _ _)) (mul_pos (W_pos _ _) (W_pos _ _))

lemma Xv_nonneg (j a : ℕ) (G : SimpleGraph (Fin N)) : 0 ≤ Xv j a G :=
  div_nonneg (Nat.cast_nonneg _) (mul_pos (Bf_pos _ _ _) (Real.exp_pos _)).le

/-- **The crude bound for `X`.** -/
lemma log_Xv_le (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (ha : 1 ≤ a) (haj : 2 * a ≤ j)
    (hNa : Even (N * a)) (hX : 0 < Xv j a G) :
    Real.log (Xv j a G) ≤ (N : ℝ) * (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / (2 * j) + 1 / 4 := by
  have hj : 1 ≤ j := by omega
  have hZ : 0 < Zf G a := by
    by_contra h
    have : Zf G a = 0 := by omega
    rw [Xv, this, Nat.cast_zero, zero_div] at hX
    exact lt_irrefl _ hX
  have z0 : (0 : ℝ) < Zf G a := by exact_mod_cast hZ
  have h1 := log_Zf_le G hG ha hj hNa hZ
  have h2 := log_factorial_le (a * j) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  set k := j - a with hk
  have jk : j = k + a := by omega
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have ak : (a : ℝ) ≤ k := by exact_mod_cast (by omega : a ≤ k)
  have jr : (j : ℝ) = k + a := by exact_mod_cast jk
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 : (a : ℝ) * Real.log k ≤ Real.log j.factorial - Real.log k.factorial := by
    have h4 : (k.factorial : ℝ) * (k : ℝ) ^ a ≤ j.factorial := by
      have h5 : k.factorial * k ^ a ≤ j.factorial := by
        rw [jk]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) a)).trans Nat.factorial_mul_pow_le_factorial
      exact_mod_cast h5
    have f0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
    have := Real.log_le_log (mul_pos f0 (pow_pos k0 a)) h4
    rw [Real.log_mul f0.ne' (pow_pos k0 a).ne', Real.log_pow] at this
    linarith
  have lj : Real.log j - Real.log k ≤ (a : ℝ) / k := by
    have := Real.log_le_sub_one_of_pos (div_pos j0 k0)
    rw [Real.log_div j0.ne' k0.ne'] at this
    refine this.trans (le_of_eq ?_)
    rw [jr]; field_simp; ring
  have lX : Real.log (Xv j a G) = Real.log (Zf G a) - (Real.log cc + Real.log (W N j) - Real.log (W N a) -
      Real.log (W N k)) - uu a / N := by
    unfold Xv Bf
    rw [← hk, Real.log_div z0.ne' (mul_pos (div_pos (mul_pos cc_pos (W_pos _ _)) (mul_pos (W_pos _ _)
      (W_pos _ _))) (Real.exp_pos _)).ne', Real.log_mul (div_pos (mul_pos cc_pos (W_pos _ _)) (mul_pos (W_pos _ _)
      (W_pos _ _))).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div (mul_pos cc_pos (W_pos _ _)).ne'
      (mul_pos (W_pos _ _) (W_pos _ _)).ne', Real.log_mul cc_pos.ne' (W_pos _ _).ne',
      Real.log_mul (W_pos _ _).ne' (W_pos _ _).ne']
    ring
  have lc : 0 ≤ Real.log cc := by
    refine Real.log_nonneg ?_
    have h4 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have h5 : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h4 h5
  have lu : -(uu a / N) ≤ 1 / 4 := by
    have h4 : -(uu a) ≤ 1 / 4 := by
      unfold uu
      have : (0 : ℝ) ≤ 1 / (12 * a) := by positivity
      linarith
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; norm_num
    have N1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    rw [← neg_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the main inequality, per vertex
  have per : Real.log ((a * j).factorial) / (2 * j) - (Real.log j.factorial - Real.log k.factorial) +
      (j : ℝ) / 2 * Real.log j - (a : ℝ) / 2 * Real.log a - (k : ℝ) / 2 * Real.log k ≤
      (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / (2 * j) := by
    have e1 : Real.log ((a * j : ℕ) : ℝ) = Real.log a + Real.log j := by
      push_cast; exact Real.log_mul a0.ne' j0.ne'
    rw [e1] at h2
    push_cast at h2
    have e2 : Real.log ((a : ℝ) * j) = Real.log a + Real.log j := Real.log_mul a0.ne' j0.ne'
    rw [e2]
    have h4 : Real.log ((a * j).factorial) / (2 * j) ≤
        (a : ℝ) / 2 * (Real.log a + Real.log j) - a / 2 + (Real.log a + Real.log j + 1) / (2 * j) := by
      rw [div_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq ?_)
      field_simp
      ring
    have h5 : (a : ℝ) / 2 * (Real.log j - Real.log k) ≤ a / 2 * (a / k) :=
      mul_le_mul_of_nonneg_left lj (by positivity)
    have h6 : (k : ℝ) / 2 * (Real.log j - Real.log k) ≤ a / 2 := by
      refine (mul_le_mul_of_nonneg_left lj (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h7 : (a : ℝ) / 2 * (a / k) ≤ a ^ 2 / j := by
      have e : (a : ℝ) / 2 * (a / k) = a ^ 2 / (2 * k) := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) j0]
      have h8 : (j : ℝ) ≤ 2 * k := by rw [jr]; linarith
      have := mul_le_mul_of_nonneg_left h8 (sq_nonneg (a : ℝ))
      linarith
    have e3 : (j : ℝ) / 2 * Real.log j = (k : ℝ) / 2 * Real.log j + a / 2 * Real.log j := by rw [jr]; ring
    have e4 : (4 * (a : ℝ) ^ 2 + 1 + (Real.log a + Real.log j)) / (2 * j) =
        a ^ 2 / j + a ^ 2 / j + (Real.log a + Real.log j + 1) / (2 * j) := by
      field_simp; ring
    rw [e4, e3]
    have h3' := h3
    nlinarith
  rw [lX, log_W, log_W, log_W]
  have m := mul_le_mul_of_nonneg_left per N0
  have e5 : (N : ℝ) * ((4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / (2 * j)) =
      (N : ℝ) * (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / (2 * j) := by ring
  have e6 : (N : ℝ) / (2 * j) * Real.log ((a * j).factorial) =
      (N : ℝ) * (Real.log ((a * j).factorial) / (2 * j)) := by ring
  rw [e6] at h1
  rw [e5] at m
  nlinarith

end

end BoundedDegree.Local
