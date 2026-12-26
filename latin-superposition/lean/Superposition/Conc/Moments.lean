module

public import Superposition.Conc.Dc

/-!
# Moments, in mean over `U`, for fixed `σ` and `τ`
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## The mean of the load depends only on the time -/

theorem wgtP_tau (σ τ τ' : Perm (Fin n)) (t : ℕ) (P : Perm (Fin n)) :
    wgtP σ τ' t (τ' * τ⁻¹ * P) = wgtP σ τ t P := by
  have u : ∀ x, (τ' * τ⁻¹) x ∈ unused τ' t ↔ x ∈ unused τ t := by
    intro x
    have : τ'.symm ((τ' * τ⁻¹) x) = τ.symm x := by rw [Perm.mul_apply, symm_apply_apply]; rfl
    rw [mem_unused, mem_unused, this]
  unfold wgtP
  have c : ((unused σ t).filter fun y => (τ' * τ⁻¹ * P) y ∈ unused τ' t) =
      (unused σ t).filter fun y => P y ∈ unused τ t := filter_congr fun y _ => by rw [Perm.mul_apply]; exact u _
  rw [c]
  refine if_congr (forall_congr' fun j => forall_congr' fun _ => not_congr ?_) rfl rfl
  have h : (τ' * τ⁻¹) (τ j) = τ' j := by rw [Perm.mul_apply, show τ⁻¹ (τ j) = j from symm_apply_apply _ _]
  rw [Perm.mul_apply, ← h]
  exact (τ' * τ⁻¹).injective.eq_iff

theorem av_load_tau (a b : Fin n → Perm (Fin n)) (σ τ τ' : Perm (Fin n)) (t : ℕ) {y y' v v' : Fin n}
    (hy : y ∈ unused σ t) (hy' : y' ∈ unused σ t) (hv : v ∈ unused τ t) (hv' : v' ∈ unused τ' t) :
    av (fun U => load a b U σ τ t y v) = av fun U => load a b U σ τ' t y' v' := by
  have hw : (τ' * τ⁻¹) v ∈ unused τ' t := by
    rw [mem_unused, Perm.mul_apply, symm_apply_apply]; exact mem_unused.1 hv
  rw [← av_load_const a b σ τ' t hy hy' hw hv', av_load, av_load,
    ← av_comp (τ' * τ⁻¹) 1 fun P => if P y = (τ' * τ⁻¹) v then wgtP σ τ' t P else 0]
  congr 2; funext P
  rw [mul_one, wgtP_tau]
  refine if_congr ?_ rfl rfl
  rw [Perm.mul_apply (τ' * τ⁻¹)]
  exact ((τ' * τ⁻¹).injective.eq_iff).symm

/-- The fourth moment of the load, with a centring which does not depend on `τ`. -/
theorem load_moment' : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ (σ : Perm (Fin n)) (t : ℕ), t < n → ∃ μ : ℝ, ∀ τ : Perm (Fin n), ∀ y ∈ unused σ t,
      ∀ v ∈ unused τ t, av (fun U => (load a b U σ τ t y v - μ) ^ 4) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨D, D0, n₀, h⟩ := load_step
  refine ⟨2 * (((1 + D) / 2) ^ 2 + 8 * D), by positivity, max n₀ 1, fun n hn a b ha hb σ t ht => ?_⟩
  have h1 : n₀ ≤ n := (le_max_left _ _).trans hn
  set z : Fin n := ⟨t, ht⟩ with hz
  have r : σ z ∈ unused σ t := mem_unused.2 (by rw [symm_apply_apply])
  have s : (1 : Perm (Fin n)) z ∈ unused (1 : Perm (Fin n)) t := mem_unused.2 (by rw [symm_apply_apply])
  refine ⟨av fun U => load a b U σ 1 t (σ z) ((1 : Perm (Fin n)) z), fun τ y hy v hv => ?_⟩
  rw [← av_load_tau a b σ τ 1 t hy r hv s]
  exact fourth_of_moves (f := fun U => load a b U σ τ t y v) ((le_max_right _ _).trans hn)
    fun x₁ x₂ => h n h1 a b ha hb σ τ t ht y v x₁ x₂

/-! ## The energy -/

theorem en_sq_le (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (μ : ℝ) :
    en a b U σ τ t ^ 2 ≤ 256 * ((n - t : ℕ) : ℝ) ^ 2 *
      ∑ y ∈ unused σ t, ∑ v ∈ unused τ t, (load a b U σ τ t y v - μ) ^ 4 := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  set R := unused σ t with hR
  set S := unused τ t with hS
  set N : ℝ := ((n - t : ℕ) : ℝ) with hN
  set d : Fin n → Fin n → ℝ := fun y v =>
    load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t with hd
  have e : en a b U σ τ t = ∑ y ∈ R, ∑ v ∈ S, d y v ^ 2 := by
    unfold en; exact sum_dcl a b U σ τ t (fun x => x ^ 2) (by norm_num)
  have cS : (S.card : ℝ) = N := by rw [hS, card_unused]
  have cR : (R.card : ℝ) = N := by rw [hR, card_unused]
  have cs : (∑ y ∈ R, ∑ v ∈ S, d y v ^ 2) ^ 2 ≤ N ^ 2 * ∑ y ∈ R, ∑ v ∈ S, d y v ^ 4 := by
    rw [← sum_product', ← sum_product']
    refine (sq_sum_le_card_mul_sum_sq (s := R ×ˢ S) (f := fun x => d x.1 x.2 ^ 2)).trans (le_of_eq ?_)
    rw [card_product, Nat.cast_mul, cS, cR, sq N]
    congr 1; exact sum_congr rfl fun x _ => by ring
  have r : ∑ y ∈ R, rowm a b U σ τ t y = N * totm a b U σ τ t := by
    unfold rowm totm; simp only [← hN, ← hR, ← hS]; rw [← sum_div]; field_simp
  have c : ∑ v ∈ S, colm a b U σ τ t v = N * totm a b U σ τ t := by
    unfold colm totm; simp only [← hN, ← hR, ← hS]; rw [← sum_div, sum_comm]; field_simp
  have z1 : ∀ v ∈ S, ∑ y ∈ R, d y v = 0 := by
    intro v _
    have : ∑ y ∈ R, load a b U σ τ t y v = N * colm a b U σ τ t v := by unfold colm; simp only [← hN, ← hR]; field_simp
    simp only [hd, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, cR, this, r]; ring
  have z2 : ∀ y ∈ R, ∑ v ∈ S, d y v = 0 := by
    intro y _
    have : ∑ v ∈ S, load a b U σ τ t y v = N * rowm a b U σ τ t y := by unfold rowm; simp only [← hN, ← hS]; field_simp
    simp only [hd, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, cS, this, c]; ring
  have dc := dc_four (card_unused σ t) (card_unused τ t) (Nat.sub_pos_of_lt ht) (f := d)
    (g := fun y v => load a b U σ τ t y v) (A0 := totm a b U σ τ t) (A1 := fun y => -rowm a b U σ τ t y)
    (A2 := fun v => -colm a b U σ τ t v) (fun y _ v _ => by simp only [hd]; ring) z1 z2 μ
  rw [e]
  refine cs.trans ((mul_le_mul_of_nonneg_left dc (by positivity)).trans (le_of_eq ?_))
  ring

/-! ## The other terms -/

theorem dbl_moment' : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ y v y' v' : Fin n, y ≠ y' → av (fun U => (dbl a b U y v y' v' : ℝ) ^ 4) ≤ C := by
  obtain ⟨C, C0, n₀, h⟩ := dbl_moment
  refine ⟨C, C0, n₀, fun n hn a b ha hb y v y' v' hy => ?_⟩
  by_cases hv : v = v'
  · have z : ∀ U : Perm (Fin n), (dbl a b U y v y' v' : ℝ) ^ 4 = 0 := by
      intro U
      have : dbl a b U y v y' v' = 0 := by
        unfold dbl
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ q => hy ?_)
        exact (tg a b U p).injective (q.1.trans (hv.trans q.2.symm))
      rw [this]; norm_num
    simp only [z, av_const]; exact C0
  · exact h n hn a b ha hb y v y' v' hy hv

/-- The change of the load in a free cell. -/
theorem load_diff_le {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U σ τ : Perm (Fin n)) {t : ℕ}
    (ht : t < n) (i j y v : Fin n) : |load a b U σ (τ * swap i j) t y v - load a b U σ τ t y v| ≤
      24 * n / ((n - t : ℕ) : ℝ) + 6 * ∑ k ∈ (({i, j} : Finset (Fin n)).filter fun k => k.val < t),
        ((dbl a b U y v (σ k) (τ k) : ℝ) + dbl a b U y v (σ k) ((τ * swap i j) k)) := by
  classical
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  set K := ({i, j} : Finset (Fin n)).filter fun k => k.val < t with hK
  set A := univ.filter fun p => tg a b U p y = v with hA
  have cA : (A.card : ℝ) = n := by
    have := tg_fibre hb a U y v
    refine (congrArg (Nat.cast : ℕ → ℝ) ?_).trans (congrArg (Nat.cast : ℕ → ℝ) this)
    rw [hA]; congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; exact eq_comm
  have ld : load a b U σ (τ * swap i j) t y v - load a b U σ τ t y v = ∑ p ∈ A, dlt a b U σ τ t i j p := by
    unfold load
    rw [← sum_sub_distrib, hA, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : tg a b U p y = v
    · rw [if_pos h, if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, if_neg h, sub_zero]
  rw [ld]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => dlt_le a b U σ τ ht i j p).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, cA]
  have few : ((A.filter fun p => Flip a b U σ τ t i j p).card : ℝ) ≤
      ∑ k ∈ K, ((dbl a b U y v (σ k) (τ k) : ℝ) + dbl a b U y v (σ k) ((τ * swap i j) k)) := by
    have sub : (A.filter fun p => Flip a b U σ τ t i j p) ⊆ K.biUnion fun k =>
        (univ.filter fun p => tg a b U p y = v ∧ tg a b U p (σ k) = τ k) ∪
          univ.filter fun p => tg a b U p y = v ∧ tg a b U p (σ k) = (τ * swap i j) k := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h1 := (mem_filter.1 h1).2
      obtain ⟨k, k1, k2, e⟩ := flip_cell h2
      refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨?_, k1⟩, ?_⟩
      · rcases k2 with h | h
        · rw [h]; exact mem_insert_self _ _
        · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
      · rcases e with e | e
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, e⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, e⟩)
    have := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun k _ => card_union_le _ _))
    unfold dbl
    exact_mod_cast this
  have e : (n : ℝ) * (24 / ((n - t : ℕ) : ℝ)) = 24 * n / ((n - t : ℕ) : ℝ) := by ring
  rw [e]
  linarith

theorem load_diff_moment : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n),
    LatinSeq.IsLatinSquare a → LatinSeq.IsLatinSquare b → ∀ (σ τ : Perm (Fin n)) (t : ℕ), t < n → ∀ i j : Fin n,
      ∀ y ∈ unused σ t, ∀ v : Fin n, av (fun U => (load a b U σ (τ * swap i j) t y v - load a b U σ τ t y v) ^ 4) ≤
        C * ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ 4 := by
  classical
  obtain ⟨C, C0, n₀, h⟩ := dbl_moment'
  refine ⟨8 * (24 ^ 4 + 6 ^ 4 * (2 ^ 3 * (2 * (8 * (C + C))))), by positivity, n₀,
    fun n hn a b ha hb σ τ t ht i j y hy v => ?_⟩
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  set ρ : ℝ := (n : ℝ) / ((n - t : ℕ) : ℝ) with hρ
  have ρ1 : 1 ≤ ρ ^ 4 := one_le_pow₀ (by
    rw [hρ, one_le_div N0]; exact_mod_cast Nat.sub_le n t)
  set K := ({i, j} : Finset (Fin n)).filter fun k => k.val < t with hK
  have cK : (K.card : ℝ) ≤ 2 := by exact_mod_cast (card_filter_le _ _).trans card_le_two
  have pt : ∀ U : Perm (Fin n), (load a b U σ (τ * swap i j) t y v - load a b U σ τ t y v) ^ 4 ≤
      8 * (24 ^ 4 * ρ ^ 4 + 6 ^ 4 * (2 ^ 3 * ∑ k ∈ K, 8 * ((dbl a b U y v (σ k) (τ k) : ℝ) ^ 4 +
        (dbl a b U y v (σ k) ((τ * swap i j) k) : ℝ) ^ 4))) := by
    intro U
    have e : ∀ z : ℝ, |z| ^ 4 = z ^ 4 := fun z => by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    have q := pow_le_pow_left₀ (abs_nonneg _) (load_diff_le (a := a) hb U σ τ ht i j y v) 4
    rw [e] at q
    refine q.trans ((add_four _ _).trans ?_)
    rw [mul_pow, show (24 * (n : ℝ) / ((n - t : ℕ) : ℝ)) ^ 4 = 24 ^ 4 * ρ ^ 4 by rw [hρ, mul_div_assoc, mul_pow]]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by norm_num)
    refine (sum_four K _).trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) cK 3) ?_
      (sum_nonneg fun _ _ => by positivity) (by positivity))
    exact sum_le_sum fun k _ => add_four _ _
  refine (av_mono pt).trans ?_
  simp only [av_mul, av_add, av_const, av_sum]
  have s : ∑ k ∈ K, 8 * (av (fun U => (dbl a b U y v (σ k) (τ k) : ℝ) ^ 4) +
      av fun U => (dbl a b U y v (σ k) ((τ * swap i j) k) : ℝ) ^ 4) ≤ 2 * (8 * (C + C)) := by
    have each : ∀ k ∈ K, 8 * (av (fun U => (dbl a b U y v (σ k) (τ k) : ℝ) ^ 4) +
        av fun U => (dbl a b U y v (σ k) ((τ * swap i j) k) : ℝ) ^ 4) ≤ 8 * (C + C) := by
      intro k hk
      have ne : y ≠ σ k := (used_ne hy (mem_filter.1 hk).2).symm
      have := h n hn a b ha hb y v (σ k) (τ k) ne
      have := h n hn a b ha hb y v (σ k) ((τ * swap i j) k) ne
      linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cK (by positivity)
  have big : 6 ^ 4 * (2 ^ 3 * (2 * (8 * (C + C)))) ≤ 6 ^ 4 * (2 ^ 3 * (2 * (8 * (C + C)))) * ρ ^ 4 :=
    le_mul_of_one_le_right (by positivity) ρ1
  linarith

/-- **The remaining terms** of the change of the energy. -/
theorem extra_moment : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ (σ τ : Perm (Fin n)) (t : ℕ), t < n → ∀ i j : Fin n,
      av (fun U => extra a b U σ τ t i j ^ 2) ≤ C * ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ 4 * (n : ℝ) ^ 4 := by
  obtain ⟨C, C0, n₁, h⟩ := load_diff_moment
  obtain ⟨D, D0, n₂, g⟩ := load_moment'
  refine ⟨2 * C + 32 * D, by positivity, max n₁ n₂, fun n hn a b ha hb σ τ t ht i j => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have h2 : n₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨μ, hμ⟩ := g n h2 a b ha hb σ t ht
  set τ' := τ * swap i j with hτ'
  set N : ℝ := ((n - t : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Nat.sub_pos_of_lt ht
  have Nn : N ≤ n := by rw [hN]; exact_mod_cast Nat.sub_le n t
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le N0 Nn
  set ρ : ℝ := (n : ℝ) / N with hρ
  have ρ1 : 1 ≤ ρ ^ 4 := one_le_pow₀ (by rw [hρ, one_le_div N0]; exact Nn)
  set R := unused σ t with hR
  set S := unused τ t with hS
  have cS : (S.card : ℝ) = N := by rw [hS, card_unused]
  have cR : (R.card : ℝ) = N := by rw [hR, card_unused]
  have pt : ∀ U : Perm (Fin n), extra a b U σ τ t i j ^ 2 ≤
      2 * (N ^ 2 * ∑ y ∈ R, ∑ v ∈ S, (load a b U σ τ' t y v - load a b U σ τ t y v) ^ 4) +
        2 * (if t ≤ j.val then N * ∑ y ∈ R, 8 * ((load a b U σ τ' t y (τ i) - μ) ^ 4 +
          1 / N * ∑ v ∈ S, (load a b U σ τ t y v - μ) ^ 4) else 0) := by
    intro U
    unfold extra
    set A := ∑ y ∈ R, ∑ v ∈ S, (load a b U σ τ' t y v - load a b U σ τ t y v) ^ 2 with hA
    set B := if t ≤ j.val then ∑ y ∈ R, (load a b U σ τ' t y (τ i) - rowm a b U σ τ t y) ^ 2 else 0 with hB
    have s : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    refine s.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    · rw [hA, ← sum_product', ← sum_product']
      refine (sq_sum_le_card_mul_sum_sq (s := R ×ˢ S)
        (f := fun x => (load a b U σ τ' t x.1 x.2 - load a b U σ τ t x.1 x.2) ^ 2)).trans (le_of_eq ?_)
      rw [card_product, Nat.cast_mul, cS, cR, sq N]
      congr 1; exact sum_congr rfl fun x _ => by ring
    · rw [hB]
      split_ifs
      · refine (sq_sum_le_card_mul_sum_sq (s := R)
          (f := fun y => (load a b U σ τ' t y (τ i) - rowm a b U σ τ t y) ^ 2)).trans ?_
        rw [cR]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) N0.le
        have e : ((load a b U σ τ' t y (τ i) - rowm a b U σ τ t y) ^ 2) ^ 2 =
            ((load a b U σ τ' t y (τ i) - μ) + -(rowm a b U σ τ t y - μ)) ^ 4 := by ring
        rw [e]
        refine (add_four _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
        have r : rowm a b U σ τ t y - μ = (∑ v ∈ S, (load a b U σ τ t y v - μ)) / N := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cS]; unfold rowm; simp only [← hN, ← hS]; field_simp
        rw [show (-(rowm a b U σ τ t y - μ)) ^ 4 = (rowm a b U σ τ t y - μ) ^ 4 by ring, r, div_pow,
          div_le_iff₀ (by positivity)]
        have := sum_four S fun v => load a b U σ τ t y v - μ
        rw [cS] at this
        refine this.trans (le_of_eq ?_)
        field_simp
      · norm_num
  refine (av_mono pt).trans ?_
  rw [av_add, av_mul, av_mul, av_mul, av_sum]
  simp only [av_sum]
  have s1 : ∑ y ∈ R, ∑ v ∈ S, av (fun U => (load a b U σ τ' t y v - load a b U σ τ t y v) ^ 4) ≤ N * (N * (C * ρ ^ 4)) := by
    refine (sum_le_sum fun y hy => sum_le_sum fun v _ => h n h1 a b ha hb σ τ t ht i j y hy v).trans (le_of_eq ?_)
    simp only [sum_const, nsmul_eq_mul, card_unused, hρ, hN, hR, hS]
  have s2 : av (fun U => if t ≤ j.val then N * ∑ y ∈ R, 8 * ((load a b U σ τ' t y (τ i) - μ) ^ 4 +
      1 / N * ∑ v ∈ S, (load a b U σ τ t y v - μ) ^ 4) else 0) ≤ N * (N * (8 * (D * (n : ℝ) ^ 2 + D * (n : ℝ) ^ 2))) := by
    by_cases hj : t ≤ j.val
    swap
    · simp only [if_neg hj, av_const]; positivity
    simp only [if_pos hj]
    have iS : τ i ∈ unused τ' t := by
      have : τ i = τ' j := by rw [hτ', Perm.mul_apply, swap_apply_right]
      rw [this, mem_unused, symm_apply_apply]; exact hj
    rw [av_mul, av_sum]
    refine mul_le_mul_of_nonneg_left ?_ N0.le
    have each : ∀ y ∈ R, av (fun U => 8 * ((load a b U σ τ' t y (τ i) - μ) ^ 4 +
        1 / N * ∑ v ∈ S, (load a b U σ τ t y v - μ) ^ 4)) ≤ 8 * (D * (n : ℝ) ^ 2 + D * (n : ℝ) ^ 2) := by
      intro y hy
      rw [av_mul, av_add, av_mul, av_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add (hμ τ' y hy _ iS) ?_) (by norm_num)
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v hv => hμ τ y hy v hv) (by positivity)).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, cS]; field_simp
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, cR]
  have N4 : N ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ N0.le Nn 4
  have N2 : N ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ N0.le Nn 2
  have t1 : 2 * (N ^ 2 * (N * (N * (C * ρ ^ 4)))) ≤ 2 * C * ρ ^ 4 * (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left N4 (show 0 ≤ 2 * C * ρ ^ 4 by positivity)
    linarith [show 2 * (N ^ 2 * (N * (N * (C * ρ ^ 4)))) = 2 * C * ρ ^ 4 * N ^ 4 by ring]
  have t2 : 2 * (N * (N * (8 * (D * (n : ℝ) ^ 2 + D * (n : ℝ) ^ 2)))) ≤ 32 * D * ρ ^ 4 * (n : ℝ) ^ 4 := by
    have x := mul_le_mul_of_nonneg_left N2 (show 0 ≤ 32 * D * (n : ℝ) ^ 2 by positivity)
    have y := mul_le_mul_of_nonneg_left ρ1 (show 0 ≤ 32 * D * (n : ℝ) ^ 4 by positivity)
    linarith [show 2 * (N * (N * (8 * (D * (n : ℝ) ^ 2 + D * (n : ℝ) ^ 2)))) = 32 * D * (n : ℝ) ^ 2 * N ^ 2 by ring,
      show 32 * D * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 32 * D * (n : ℝ) ^ 4 * 1 by ring]
  have u1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (sq_nonneg N)) (show (0 : ℝ) ≤ 2 by norm_num)
  have u2 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

end Superposition
