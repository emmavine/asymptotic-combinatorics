module

public import Mathlib

/-!
# Mixed differences of a function of a sum
-/

@[expose] public section

namespace HamBip.Diff

open Finset Filter Real

variable {ι : Type*} [DecidableEq ι]

/-- The mixed difference of `f` along the steps `w s`, `s ∈ U`. -/
noncomputable def D (U : Finset ι) (w : ι → ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ V ∈ U.powerset, (-1) ^ (U.card - V.card) * f (x + ∑ s ∈ V, w s)

theorem D_empty (w : ι → ℕ) (f : ℕ → ℝ) (x : ℕ) : D ∅ w f x = f x := by simp [D]

theorem D_insert {U : Finset ι} {s : ι} (hs : s ∉ U) (w : ι → ℕ) (f : ℕ → ℝ) (x : ℕ) :
    D (insert s U) w f x = D U w (fun y => f (y + w s) - f y) x := by
  unfold D
  rw [sum_powerset_insert hs, ← sum_add_distrib]
  refine sum_congr rfl fun V hV => ?_
  have hV := mem_powerset.1 hV
  have sV : s ∉ V := fun q => hs (hV q)
  have le := card_le_card hV
  rw [card_insert_of_notMem hs, card_insert_of_notMem sV, sum_insert sV]
  have e1 : U.card + 1 - V.card = (U.card - V.card) + 1 := by omega
  have e2 : U.card + 1 - (V.card + 1) = U.card - V.card := by omega
  rw [e1, e2, pow_succ, show x + (w s + ∑ s ∈ V, w s) = x + ∑ s ∈ V, w s + w s by omega]
  ring

/-- Möbius inversion. -/
theorem sum_D (W : Finset ι) (w : ι → ℕ) (f : ℕ → ℝ) (x : ℕ) :
    ∑ U ∈ W.powerset, D U w f x = f (x + ∑ s ∈ W, w s) := by
  induction W using Finset.induction generalizing f with
  | empty => simp [D_empty]
  | insert s W hs ih =>
    rw [sum_powerset_insert hs]
    have e : ∑ U ∈ W.powerset, D (insert s U) w f x =
        ∑ U ∈ W.powerset, D U w (fun y => f (y + w s)) x - ∑ U ∈ W.powerset, D U w f x := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun U hU => ?_
      rw [D_insert fun q => hs (mem_powerset.1 hU q)]
      unfold D
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun V _ => mul_sub _ _ _
    rw [e, ih, ih, sum_insert hs, show x + (w s + ∑ s ∈ W, w s) = x + ∑ s ∈ W, w s + w s by omega]
    ring

theorem D_zero {U : Finset ι} {w : ι → ℕ} {s : ι} (hs : s ∈ U) (h : w s = 0) (f : ℕ → ℝ) (x : ℕ) : D U w f x = 0 := by
  rw [← insert_erase hs, D_insert (notMem_erase _ _), h]
  simp [D]

theorem D_congr {U : Finset ι} {w w' : ι → ℕ} (h : ∀ s ∈ U, w s = w' s) (f : ℕ → ℝ) (x : ℕ) : D U w f x = D U w' f x := by
  refine sum_congr rfl fun V hV => ?_
  rw [sum_congr rfl fun s hs => h s (mem_powerset.1 hV hs)]

theorem D_add (U : Finset ι) (w : ι → ℕ) (f g : ℕ → ℝ) (x : ℕ) : D U w (fun y => f y + g y) x = D U w f x + D U w g x := by
  unfold D
  rw [← sum_add_distrib]
  exact sum_congr rfl fun V _ => mul_add _ _ _

theorem D_sum {κ : Type*} (K : Finset κ) (U : Finset ι) (w : ι → ℕ) (f : κ → ℕ → ℝ) (x : ℕ) :
    D U w (fun y => ∑ k ∈ K, f k y) x = ∑ k ∈ K, D U w (f k) x := by
  unfold D
  rw [sum_comm]
  exact sum_congr rfl fun V _ => mul_sum _ _ _

theorem D_shift (U : Finset ι) (w : ι → ℕ) (f : ℕ → ℝ) (a x : ℕ) : D U w (fun y => f (y + a)) x = D U w f (x + a) := by
  refine sum_congr rfl fun V _ => ?_
  dsimp only
  rw [show x + ∑ s ∈ V, w s + a = x + a + ∑ s ∈ V, w s by omega]

theorem D_le {U : Finset ι} {w : ι → ℕ} {f : ℕ → ℝ} {x : ℕ} {B : ℝ} (h : ∀ y ≤ x + ∑ s ∈ U, w s, |f y| ≤ B) :
    |D U w f x| ≤ 2 ^ U.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ V ∈ U.powerset, |(-1) ^ (U.card - V.card) * f (x + ∑ s ∈ V, w s)| ≤ B := by
    intro V hV
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h _ (Nat.add_le_add_left (sum_le_sum_of_subset (mem_powerset.1 hV)) _)
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- A difference of order larger than the degree vanishes. -/
theorem D_poly (U : Finset ι) (w : ι → ℕ) : ∀ p : Polynomial ℝ, p.natDegree < U.card →
    ∀ x, D U w (fun y => p.eval (y : ℝ)) x = 0 := by
  induction U using Finset.induction with
  | empty => intro p h; simp at h
  | insert s U hs ih =>
    intro p hp x
    rw [card_insert_of_notMem hs] at hp
    rw [D_insert hs]
    set q := Polynomial.taylor (w s : ℝ) p - p with hq
    have e : (fun y : ℕ => p.eval ((y + w s : ℕ) : ℝ) - p.eval (y : ℝ)) = fun y : ℕ => q.eval (y : ℝ) := by
      funext y
      rw [hq, Polynomial.eval_sub, Polynomial.taylor_eval, Nat.cast_add]
    rw [e]
    by_cases q0 : q = 0
    · simp [D, q0]
    have deg : q.natDegree < p.natDegree := by
      have p0 : p ≠ 0 := fun h => q0 (by rw [hq, h, map_zero, sub_zero])
      have d : q.degree < p.degree := by
        have h := Polynomial.degree_sub_lt (p := Polynomial.taylor (w s : ℝ) p) (q := p)
          (Polynomial.degree_taylor p _) (fun h => p0 (by rwa [Polynomial.taylor_eq_zero] at h))
          (Polynomial.leadingCoeff_taylor _ _)
        rwa [Polynomial.degree_taylor] at h
      exact Polynomial.natDegree_lt_natDegree q0 d
    exact ih q (by omega) x

/-- `- log (1 - (c + d y) / n)`. -/
noncomputable def lg (c d : ℝ) (n y : ℕ) : ℝ := -log (1 - (c + d * y) / n)

theorem lg_bound (c d : ℝ) (M m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (U : Finset ι) (w : ι → ℕ) (x : ℕ),
    U.card = m → (∀ s, w s ≤ M) → x ≤ M → |D U w (lg c d n) x| ≤ C * ((n : ℝ)⁻¹) ^ max 1 m := by
  set K : ℝ := |c| + |d| * ((M : ℝ) + m * M) + 1 with hK
  have K1 : 1 ≤ K := by
    have h1 := abs_nonneg c
    have h2 : 0 ≤ |d| * ((M : ℝ) + m * M) := by positivity
    linarith
  have K0 : 0 < K := lt_of_lt_of_le one_pos K1
  refine ⟨2 ^ m * (K ^ max 1 m + 2 * K ^ (max 1 m + 1)), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * K)] with n hn U w x hU hw hx
  have n0 : (0 : ℝ) < n := by linarith
  set z : ℝ := K / n with hz
  have z0 : 0 ≤ z := by positivity
  have z2 : z ≤ 1 / 2 := by
    rw [hz, div_le_iff₀ n0]; linarith
  have t : ∀ y ≤ x + ∑ s ∈ U, w s, |(c + d * y) / n| ≤ z := by
    intro y hy
    have ys : y ≤ M + m * M := by
      have : ∑ s ∈ U, w s ≤ m * M := by
        refine (sum_le_sum fun s _ => hw s).trans (le_of_eq ?_)
        rw [sum_const, smul_eq_mul, hU]
      omega
    have yR : (y : ℝ) ≤ M + m * M := by exact_mod_cast ys
    rw [abs_div, abs_of_pos n0, hz]
    refine div_le_div_of_nonneg_right ?_ n0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left yR (abs_nonneg d)
    linarith
  set r := max 1 m with hr
  -- the polynomial part and the error
  set P : ℕ → ℝ := fun y => ∑ ν ∈ range r, ((c + d * y) / n) ^ (ν + 1) / (ν + 1) with hP
  set E : ℕ → ℝ := fun y => lg c d n y - P y with hE
  have split : D U w (lg c d n) x = D U w P x + D U w E x := by
    rw [← D_add]
    congr 1
    funext y
    simp only [hE]; ring
  have err : ∀ y ≤ x + ∑ s ∈ U, w s, |E y| ≤ 2 * z ^ (r + 1) := by
    intro y hy
    have ty := t y hy
    have lt : |(c + d * y) / n| < 1 := lt_of_le_of_lt (ty.trans z2) (by norm_num)
    have h := abs_log_sub_add_sum_range_le lt r
    have e : E y = -(∑ i ∈ range r, ((c + d * y) / n) ^ (i + 1) / (i + 1) + log (1 - (c + d * y) / n)) := by
      simp only [hE, hP, lg]; ring
    rw [e, abs_neg]
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have a := pow_le_pow_left₀ (abs_nonneg _) ty (r + 1)
    have b : (1 : ℝ) / 2 ≤ 1 - |(c + d * y) / n| := by linarith
    have c' := mul_le_mul_of_nonneg_left b (show 0 ≤ 2 * z ^ (r + 1) by positivity)
    linarith
  have main : |D U w P x| ≤ 2 ^ m * z ^ r := by
    simp only [hP]
    rw [D_sum]
    have r1 : 1 ≤ r := le_max_left _ _
    rw [show range r = range (r - 1 + 1) by rw [Nat.sub_add_cancel r1], sum_range_succ]
    have van : ∑ ν ∈ range (r - 1), D U w (fun y => ((c + d * y) / n) ^ (ν + 1) / (ν + 1)) x = 0 := by
      refine sum_eq_zero fun ν hν => ?_
      have hν := mem_range.1 hν
      set p : Polynomial ℝ := Polynomial.C ((ν + 1 : ℝ)⁻¹) *
        (Polynomial.C (c / n) + Polynomial.C (d / n) * Polynomial.X) ^ (ν + 1) with hp
      have e : (fun y : ℕ => ((c + d * y) / n) ^ (ν + 1) / (ν + 1)) = fun y : ℕ => p.eval (y : ℝ) := by
        funext y
        simp only [hp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X]
        rw [div_eq_inv_mul]
        congr 2
        ring
      rw [e]
      refine D_poly U w p ?_ x
      have dg : p.natDegree ≤ ν + 1 := by
        rw [hp]
        refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
        refine le_trans (Nat.mul_le_mul_left _ ?_) (by rw [mul_one])
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
        · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have : r = m := by
        rcases le_total m 1 with h | h
        · have : r = 1 := max_eq_left h
          omega
        · exact max_eq_right h
      omega
    rw [van, zero_add, Nat.sub_add_cancel r1, ← hU]
    refine D_le fun y hy => ?_
    have c1 : ((r - 1 : ℕ) : ℝ) + 1 = r := by
      exact_mod_cast Nat.sub_add_cancel r1
    rw [abs_div, abs_pow, c1, Nat.abs_cast]
    refine (div_le_self (pow_nonneg (abs_nonneg _) _) (by exact_mod_cast r1)).trans ?_
    exact pow_le_pow_left₀ (abs_nonneg _) (t y hy) r
  have errD : |D U w E x| ≤ 2 ^ m * (2 * z ^ (r + 1)) := hU ▸ D_le err
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add main errD).trans (le_of_eq_of_le
    (b := 2 ^ m * (z ^ r + 2 * z ^ (r + 1))) (by ring) ?_))
  have e : 2 ^ m * (K ^ r + 2 * K ^ (r + 1)) * ((n : ℝ)⁻¹) ^ r =
      2 ^ m * (z ^ r + 2 * (K ^ (r + 1) * ((n : ℝ)⁻¹) ^ r)) := by
    rw [hz, div_pow, inv_pow]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity)
  rw [hz, div_pow, inv_pow, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have n1 : (1 : ℝ) ≤ n := by linarith
  exact inv_anti₀ (pow_pos n0 _) (pow_le_pow_right₀ n1 (Nat.le_succ _))

/-- The sum of the first `k` values. -/
noncomputable def Lg (c d : ℝ) (n k : ℕ) : ℝ := ∑ a ∈ range k, lg c d n a

theorem Lg_bound (c d : ℝ) (M m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (U : Finset ι) (w : ι → ℕ),
    U.Nonempty → U.card ≤ m → (∀ s, w s ≤ M) → |D U w (Lg c d n) 0| ≤ C * ((n : ℝ)⁻¹) ^ max 1 (U.card - 1) := by
  choose C C0 h using fun k => lg_bound (ι := ι) c d M k
  set S : ℝ := ∑ k ∈ range m, C k with hS
  have S0 : 0 ≤ S := sum_nonneg fun k _ => C0 k
  refine ⟨M * S, by positivity, ?_⟩
  have all := (range m).eventually_all.2 fun k _ => h k
  filter_upwards [all, eventually_ge_atTop 1] with n hn n1 U w ne hm hw
  obtain ⟨s, hs⟩ := ne
  set V := U.erase s with hV
  have sV : s ∉ V := notMem_erase _ _
  have UV : U = insert s V := (insert_erase hs).symm
  have card : U.card = V.card + 1 := by rw [UV, card_insert_of_notMem sV]
  have inner : D U w (Lg c d n) 0 = ∑ a ∈ range (w s), D V w (lg c d n) a := by
    rw [UV, D_insert sV]
    have e : (fun y => Lg c d n (y + w s) - Lg c d n y) = fun y => ∑ a ∈ range (w s), lg c d n (y + a) := by
      funext y
      unfold Lg
      rw [sum_range_add]; ring
    rw [e, D_sum]
    exact sum_congr rfl fun a _ => by rw [D_shift, zero_add]
  have Vm : V.card ∈ range m := mem_range.2 (by omega)
  have i0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have each : ∀ a ∈ range (w s), |D V w (lg c d n) a| ≤ S * ((n : ℝ)⁻¹) ^ max 1 V.card := by
    intro a ha
    have a' := mem_range.1 ha
    refine (hn _ Vm V w a rfl hw (le_trans a'.le (hw s))).trans ?_
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun k _ => C0 k) Vm) (pow_nonneg i0 _)
  rw [inner, show U.card - 1 = V.card by omega]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw s) (mul_nonneg S0 (pow_nonneg i0 _))

end HamBip.Diff
