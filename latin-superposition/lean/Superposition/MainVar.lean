module

public import Superposition.Steps

/-!
# The variance from its steps
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## The probability of no fixed point -/

theorem dr_close : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, |dr n - Real.exp (-1)| ≤ C / (n : ℝ) ^ 4 := by
  refine ⟨120, by norm_num, 4, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : dr n = ∑ m ∈ range (n + 1), (-1 : ℝ) ^ m / m.factorial := by
    unfold dr
    have h := numDerangements_sum n
    have h' : (numDerangements n : ℝ) = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (Nat.ascFactorial (k + 1) (n - k) : ℝ) := by
      exact_mod_cast h
    rw [h', sum_div]
    refine sum_congr rfl fun k hk => ?_
    have kn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have a := Nat.factorial_mul_ascFactorial k (n - k)
    rw [Nat.add_sub_cancel' kn] at a
    have a' : (k.factorial : ℝ) * (Nat.ascFactorial (k + 1) (n - k) : ℝ) = n.factorial := by exact_mod_cast a
    rw [div_eq_div_iff (fact_pos n).ne' (fact_pos k).ne', ← a']
    ring
  have b := Real.exp_bound (x := -1) (by norm_num) (show 0 < n + 1 by omega)
  rw [← e, abs_sub_comm] at b
  refine b.trans ?_
  rw [abs_neg, abs_one, one_pow, one_mul]
  have f1 : n ^ 4 ≤ 60 * (n + 1).factorial := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have p : 0 < m.factorial := m.factorial_pos
    have q : (m + 4 + 1).factorial = (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := by
      simp only [Nat.factorial_succ]; ring
    rw [q]
    have r : (m + 4) ^ 4 ≤ 60 * ((m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) := by
      have e : 60 * ((m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) = (m + 4) ^ 4 +
          (60 * m ^ 5 + 899 * m ^ 4 + 5084 * m ^ 3 + 13404 * m ^ 2 + 16184 * m + 6944) := by ring
      rw [e]; exact Nat.le_add_right _ _
    exact r.trans (Nat.mul_le_mul_left 60 (Nat.le_mul_of_pos_right _ p))
  have f1' : (n : ℝ) ^ 4 ≤ 60 * ((n + 1).factorial : ℝ) := by exact_mod_cast f1
  have F := fact_pos (n + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have s : ((n : ℝ) + 1 + 1) ≤ 2 * (n + 1) := by linarith
  calc ((n : ℝ) + 1 + 1) * n ^ 4 ≤ (2 * (n + 1)) * (60 * ((n + 1).factorial : ℝ)) :=
        mul_le_mul s f1' (by positivity) (by positivity)
    _ = 120 * (((n + 1).factorial : ℝ) * (n + 1)) := by ring

/-! ## Agreements between targets -/

theorem tg_fibre {b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (a : Fin n → Perm (Fin n))
    (U : Perm (Fin n)) (y v : Fin n) : (univ.filter fun q : Fin n × Fin n => v = tg a b U q y).card = n := by
  have : (univ.filter fun q : Fin n × Fin n => v = tg a b U q y).card = (univ : Finset (Fin n)).card := by
    refine card_bij (fun q _ => q.1) (fun _ _ => mem_univ _) (fun q hq q' hq' e => ?_) fun d _ => ?_
    · have h1 := (mem_filter.1 hq).2
      have h2 := (mem_filter.1 hq').2
      refine Prod.ext e ?_
      by_contra ne
      unfold tg at h1 h2
      rw [Perm.mul_apply, Perm.mul_apply] at h1 h2
      rw [← e] at h2
      exact latin_ne hb ne _ (h1.symm.trans h2)
    · obtain ⟨j, hj, _⟩ := hb (U ((a d)⁻¹ y)) v
      exact ⟨(d, j), mem_filter.2 ⟨mem_univ _, hj.symm⟩, rfl⟩
  rw [this, card_univ, Fintype.card_fin]

theorem sum_co {b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (a : Fin n → Perm (Fin n))
    (U : Perm (Fin n)) (P : Perm (Fin n)) : ∑ q, (co P (tg a b U q) : ℝ) = (n : ℝ) ^ 2 := by
  have h : ∑ q, co P (tg a b U q) = n ^ 2 := by
    unfold co
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, tg_fibre hb a U, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq]
  exact_mod_cast h

theorem co_self (P : Perm (Fin n)) : co P P = n := by unfold co; simp

theorem co_eq_tie (a b : Fin n → Perm (Fin n)) (p q : Fin n × Fin n) (U : Perm (Fin n)) :
    co (tg a b U p) (tg a b U q) = tie ((a q.1)⁻¹ * a p.1) ((b q.2)⁻¹ * b p.2) U := by
  unfold co tie
  refine card_bij (fun y _ => (a p.1)⁻¹ y) (fun y hy => ?_) (fun y _ y' _ e => (a p.1)⁻¹.injective e) fun x hx => ?_
  · have h := (mem_filter.1 hy).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    unfold tg at h
    simp only [Perm.mul_apply] at h ⊢
    rw [eq_comm, Perm.inv_eq_iff_eq, h]
    congr 3
    exact (apply_symm_apply (a p.1) y).symm
  · refine ⟨a p.1 x, mem_filter.2 ⟨mem_univ _, ?_⟩, symm_apply_apply (a p.1) x⟩
    have h := (mem_filter.1 hx).2
    unfold tg
    simp only [Perm.mul_apply] at h ⊢
    rw [eq_comm, Perm.inv_eq_iff_eq] at h
    have e : (a p.1)⁻¹ (a p.1 x) = x := symm_apply_apply (a p.1) x
    rw [e, h]

theorem shift_ne {c : Fin n → Perm (Fin n)} (hc : LatinSeq.IsLatinSquare c) {i j : Fin n} (ij : i ≠ j) (x : Fin n) :
    ((c j)⁻¹ * c i) x ≠ x := by
  intro h
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at h
  exact latin_ne hc ij x h

/-- Two pairs with a common symbol have targets without agreement. -/
theorem co_tg {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    {p q : Fin n × Fin n} (pq : p ≠ q) : (p.1 = q.1 ∨ p.2 = q.2 → ∀ U, co (tg a b U p) (tg a b U q) = 0) ∧
      (p.1 ≠ q.1 → p.2 ≠ q.2 → ∃ g f : Perm (Fin n), (∀ x, g x ≠ x) ∧ (∀ x, f x ≠ x) ∧
        ∀ U, co (tg a b U p) (tg a b U q) = tie g f U) := by
  constructor
  · intro h U
    rw [co_eq_tie]
    unfold tie
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ e
    rcases h with h | h
    · have h2 : p.2 ≠ q.2 := fun h2 => pq (Prod.ext h h2)
      rw [h, inv_mul_cancel, Perm.one_apply] at e
      exact shift_ne hb h2 _ e.symm
    · have h1 : p.1 ≠ q.1 := fun h1 => pq (Prod.ext h1 h)
      rw [h, inv_mul_cancel, Perm.one_apply] at e
      exact shift_ne ha h1 _ (U.injective e)
  · intro h1 h2
    exact ⟨_, _, shift_ne ha h1, shift_ne hb h2, co_eq_tie a b p q⟩

theorem quad_le {a : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) : quad a ≤ n ^ 3 := by
  unfold quad
  have : (univ : Finset (Fin n × Fin n × Fin n)).card = n ^ 3 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
  rw [← this]
  refine card_le_card_of_injOn (fun t => (t.1.1, t.2.1, t.2.2)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  rintro ⟨⟨x, x'⟩, c, d⟩ h ⟨⟨z, z'⟩, c', d'⟩ h' e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have h1 := (mem_filter.1 (mem_coe.1 h)).2.2.2.1
  have h2 := (mem_filter.1 (mem_coe.1 h')).2.2.2.1
  simp only at h1 h2
  have : x' = z' := (a d).injective (h1.symm.trans h2)
  rw [this]

/-! ## The variance for a fixed `U` -/

/-- The error term. -/
noncomputable def errL (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℝ :=
  ∑ p, ∑ q, if p = q then 0 else (1 + (co (tg a b U p) (tg a b U q) : ℝ)) ^ 3

theorem av_errL (M : TieMoment) : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n),
    LatinSeq.IsLatinSquare a → LatinSeq.IsLatinSquare b → av (errL a b) ≤ C * (n : ℝ) ^ 4 := by
  obtain ⟨C, C0, n₀, h⟩ := M 3
  refine ⟨4 + 4 * C, by positivity, n₀, fun n hn a b ha hb => ?_⟩
  unfold errL
  rw [av_sum]
  have each : ∀ p q : Fin n × Fin n, av (fun U => if p = q then 0 else (1 + (co (tg a b U p) (tg a b U q) : ℝ)) ^ 3) ≤
      4 + 4 * C := by
    intro p q
    by_cases pq : p = q
    · simp only [if_pos pq, av_const]; positivity
    simp only [if_neg pq]
    by_cases s : p.1 = q.1 ∨ p.2 = q.2
    · simp only [(co_tg ha hb pq).1 s, Nat.cast_zero, add_zero, one_pow, av_const]; linarith
    push Not at s
    obtain ⟨g, f, hg, hf, e⟩ := (co_tg ha hb pq).2 s.1 s.2
    simp only [e]
    refine (av_mono (g := fun U => 4 + 4 * (tie g f U : ℝ) ^ 3) fun U => ?_).trans ?_
    · have t : (0 : ℝ) ≤ tie g f U := Nat.cast_nonneg _
      nlinarith [mul_nonneg (add_nonneg zero_le_one t) (sq_nonneg ((tie g f U : ℝ) - 1))]
    · rw [av_add, av_const, av_mul]
      have := h n hn g f hg hf
      linarith
  refine (sum_le_sum fun p _ => (av_sum _ _).trans_le (sum_le_sum fun q _ => each p q)).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The variance of the number of missing pairs for a fixed `U`. -/
noncomputable def varV (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℝ :=
  av fun V => ((missing a b U V : ℝ) - (n : ℝ) ^ 2 * dr n) ^ 2

theorem varV_eq (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) :
    varV a b U = ∑ p, ∑ q, (avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2) := by
  set I : Fin n × Fin n → Perm (Fin n) → ℝ := fun p V => if ∀ y, V y ≠ tg a b U p y then (1 : ℝ) else 0 with hI
  have e : ∀ V, (missing a b U V : ℝ) - (n : ℝ) ^ 2 * dr n = ∑ p, (I p V - dr n) := by
    intro V
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    simp only [hI]
    rw [sum_boole]
    unfold missing
    push_cast; ring
  unfold varV
  simp only [e, sq (∑ p, (I p _ - dr n)), sum_mul_sum]
  rw [av_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [av_sum]
  refine sum_congr rfl fun q _ => ?_
  have m : ∀ p, av (I p) = dr n := fun p => av_avoid _
  have x : (fun V => (I p V - dr n) * (I q V - dr n)) =
      fun V => I p V * I q V - dr n * I p V - dr n * I q V + dr n ^ 2 := by funext V; ring
  rw [x, av_add, av_sub, av_sub, av_mul, av_mul, m, m, av_const]
  have t : av (fun V => I p V * I q V) = avoid2 (tg a b U p) (tg a b U q) := by
    unfold avoid2
    congr 1
    funext V
    simp only [hI]
    rw [ite_zero_mul_ite_zero, one_mul]
  rw [t]; ring

theorem avoid2_self (P : Perm (Fin n)) : avoid2 P P = dr n := by
  unfold avoid2
  rw [← av_avoid P]
  congr 1
  funext V
  exact if_congr and_self_iff rfl rfl

/-- Lemma 3. -/
theorem varV_close (A : PairFormula) : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n),
    LatinSeq.IsLatinSquare b → ∀ U, |varV a b U - ((n : ℝ) ^ 2 * (Real.exp (-1) - 5 / 2 * Real.exp (-2)) +
      Real.exp (-2) / (2 * n ^ 2) * pairsH a b U)| ≤ C * (n + errL a b U / (n : ℝ) ^ 3) := by
  obtain ⟨C, C0, n₁, A⟩ := A
  obtain ⟨D, D0, n₂, d⟩ := dr_close
  refine ⟨C + 6 * D + 3, by positivity, max (max n₁ n₂) (max 1 ⌈D⌉₊), fun n hn a b hb U => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : D ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have n0 : (0 : ℝ) < n := by linarith
  have dc := d n h2
  set e1 := Real.exp (-1) with he1
  set e2 := Real.exp (-2) with he2
  have e12 : e1 ^ 2 = e2 := by rw [he1, he2, ← Real.exp_nat_mul]; norm_num
  have e1p : 0 < e1 := Real.exp_pos _
  have e1l : e1 ≤ 1 := by rw [he1]; exact Real.exp_le_one_iff.2 (by norm_num)
  have e2p : 0 < e2 := Real.exp_pos _
  have e2l : e2 ≤ 1 := by rw [he2]; exact Real.exp_le_one_iff.2 (by norm_num)
  set W : Fin n × Fin n → Fin n × Fin n → ℝ := fun p q => (co (tg a b U p) (tg a b U q) : ℝ) with hW
  -- the main term of an off-diagonal pair
  set main : Fin n × Fin n → Fin n × Fin n → ℝ := fun p q =>
    e2 * ((W p q - 1) / n + (W p q * (W p q - 1) - 1) / (2 * n ^ 2)) with hmain
  have cardP : ((univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have E0 : 0 ≤ errL a b U := sum_nonneg fun p _ => sum_nonneg fun q _ => by split_ifs <;> positivity
  have dsq : |dr n ^ 2 - e2| ≤ 3 * D / (n : ℝ) ^ 4 := by
    have f : dr n ^ 2 - e2 = (dr n - e1) * (dr n - e1 + 2 * e1) := by rw [← e12]; ring
    have small : D / (n : ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h4.trans (le_self_pow₀ n1 (by norm_num))
    rw [f, abs_mul]
    have g : |dr n - e1 + 2 * e1| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_of_pos (show 0 < 2 * e1 by linarith)]; linarith)
    calc |dr n - e1| * |dr n - e1 + 2 * e1| ≤ D / (n : ℝ) ^ 4 * 3 :=
          mul_le_mul dc g (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- term by term
  have off : ∀ p q, p ≠ q → |avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2 - main p q| ≤
      C * (1 + W p q) ^ 3 / (n : ℝ) ^ 3 + 3 * D / (n : ℝ) ^ 4 := by
    intro p q _
    have h := A n h1 (tg a b U p) (tg a b U q)
    have x : avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2 - main p q =
        (avoid2 (tg a b U p) (tg a b U q) - e2 * (1 + (W p q - 1) / n + (W p q * (W p q - 1) - 1) / (2 * n ^ 2))) -
          (dr n ^ 2 - e2) := by simp only [hmain]; ring
    rw [x]
    exact (abs_sub _ _).trans (add_le_add h dsq)
  have mainsum : ∑ p, ∑ q, (if p = q then 0 else main p q) =
      e2 * (-(3 / 2) * (n : ℝ) ^ 2 + n + 1 / 2) + e2 / (2 * n ^ 2) * pairsH a b U := by
    have s1 : ∀ p, ∑ q, (if p = q then (0 : ℝ) else W p q) = (n : ℝ) ^ 2 - n := by
      intro p
      have t := sum_co hb a U (tg a b U p)
      have u : ∑ q, (if p = q then (0 : ℝ) else W p q) = ∑ q, W p q - W p p := by
        rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ p), if_pos rfl, add_zero, ← sum_erase_add _ _ (mem_univ p)]
        congr 1
        exact sum_congr rfl fun q hq => if_neg (ne_of_mem_erase hq).symm
      rw [u]
      simp only [hW]
      rw [t, co_self]
    have s2 : ∀ p : Fin n × Fin n, ∑ q, (if p = q then (0 : ℝ) else 1) = (n : ℝ) ^ 2 - 1 := by
      intro p
      rw [← sum_erase_add _ _ (mem_univ p), if_pos rfl, add_zero,
        sum_congr rfl fun q hq => if_neg (ne_of_mem_erase hq).symm, sum_const, nsmul_eq_mul, mul_one,
        card_erase_of_mem (mem_univ p), Nat.cast_sub (card_pos.2 ⟨p, mem_univ p⟩), cardP, Nat.cast_one]
    have split : ∀ p q, (if p = q then 0 else main p q) = e2 / n * (if p = q then (0 : ℝ) else W p q) +
        (-(e2 / n) - e2 / (2 * n ^ 2)) * (if p = q then (0 : ℝ) else 1) +
        e2 / (2 * n ^ 2) * (if p = q then 0 else W p q * (W p q - 1)) := by
      intro p q
      split_ifs
      · ring
      · simp only [hmain]; ring
    simp only [split, sum_add_distrib, ← mul_sum, s1, s2, sum_const, nsmul_eq_mul, cardP]
    change e2 / n * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - n)) + (-(e2 / n) - e2 / (2 * n ^ 2)) *
      ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) + e2 / (2 * n ^ 2) * pairsH a b U = _
    field_simp
    ring
  have total : varV a b U = (n : ℝ) ^ 2 * (dr n - dr n ^ 2) +
      ∑ p, ∑ q, (if p = q then 0 else avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2) := by
    have t : (n : ℝ) ^ 2 * (dr n - dr n ^ 2) = ∑ _p : Fin n × Fin n, (dr n - dr n ^ 2) := by
      rw [sum_const, nsmul_eq_mul, cardP]
    rw [varV_eq, t, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_erase_add _ _ (mem_univ p), avoid2_self, add_comm]
    congr 1
    rw [← sum_erase_add (univ : Finset (Fin n × Fin n))
      (fun q => if p = q then (0 : ℝ) else avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2) (mem_univ p), if_pos rfl,
      add_zero]
    exact sum_congr rfl fun q hq => (if_neg (ne_of_mem_erase hq).symm).symm
  have err : |∑ p, ∑ q, (if p = q then 0 else avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2) -
      ∑ p, ∑ q, (if p = q then 0 else main p q)| ≤ C * (errL a b U / (n : ℝ) ^ 3) + 3 * D := by
    rw [← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_sum_le_sum_abs _ _).trans ?_)
    have each : ∀ p q, |(if p = q then 0 else avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2) -
        (if p = q then 0 else main p q)| ≤ C / (n : ℝ) ^ 3 * (if p = q then 0 else (1 + W p q) ^ 3) +
          3 * D / (n : ℝ) ^ 4 := by
      intro p q
      split_ifs with pq
      · rw [sub_zero, abs_zero]; positivity
      · refine (off p q pq).trans (le_of_eq ?_); ring
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => each p q).trans (le_of_eq ?_)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, cardP]
    change C / (n : ℝ) ^ 3 * errL a b U + (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (3 * D / (n : ℝ) ^ 4)) = _
    field_simp
  have first : |(n : ℝ) ^ 2 * (dr n - dr n ^ 2) - (n : ℝ) ^ 2 * (e1 - e2)| ≤ 4 * D := by
    have x : (n : ℝ) ^ 2 * (dr n - dr n ^ 2) - (n : ℝ) ^ 2 * (e1 - e2) =
        (n : ℝ) ^ 2 * ((dr n - e1) - (dr n ^ 2 - e2)) := by ring
    rw [x, abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)]
    have y := (abs_sub (dr n - e1) (dr n ^ 2 - e2)).trans (add_le_add dc dsq)
    refine (mul_le_mul_of_nonneg_left y (by positivity)).trans ?_
    have z : (n : ℝ) ^ 2 * (D / (n : ℝ) ^ 4 + 3 * D / (n : ℝ) ^ 4) = 4 * D / (n : ℝ) ^ 2 := by field_simp; ring
    rw [z]
    exact div_le_self (by positivity) (one_le_pow₀ n1)
  rw [mainsum] at err
  set X := ∑ p, ∑ q, (if p = q then 0 else avoid2 (tg a b U p) (tg a b U q) - dr n ^ 2) with hX
  have x : varV a b U - ((n : ℝ) ^ 2 * (e1 - 5 / 2 * e2) + e2 / (2 * n ^ 2) * pairsH a b U) =
      ((n : ℝ) ^ 2 * (dr n - dr n ^ 2) - (n : ℝ) ^ 2 * (e1 - e2)) +
      (X - (e2 * (-(3 / 2) * (n : ℝ) ^ 2 + n + 1 / 2) + e2 / (2 * n ^ 2) * pairsH a b U)) + e2 * (n + 1 / 2) := by
    rw [total]; ring
  rw [x]
  have last : |e2 * ((n : ℝ) + 1 / 2)| ≤ 2 * n := by
    rw [abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_right e2l (show (0 : ℝ) ≤ n + 1 / 2 by positivity)
    linarith
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add first err) last).trans ?_)
  have q0 : 0 ≤ errL a b U / (n : ℝ) ^ 3 := by positivity
  have u1 : 7 * D ≤ 7 * D * n := le_mul_of_one_le_right (by positivity) n1
  nlinarith [mul_nonneg D0 q0, mul_nonneg C0 n0.le, mul_nonneg D0 (sub_nonneg.2 n1)]

end Superposition
