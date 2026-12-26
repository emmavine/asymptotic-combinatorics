module

public import Superposition.Fourth.Main

/-!
# The load, and the fourth moment of the increments
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

theorem load_move {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
    (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (y v x₁ x₂ : Fin n) :
    |load a b (U * swap x₁ x₂) σ τ t y v - load a b U σ τ t y v| ≤ 48 +
      6 * ∑ x ∈ ({x₁, x₂} : Finset (Fin n)), ∑ x' ∈ ({x₁, x₂} : Finset (Fin n)),
        ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) := by
  classical
  set X : Finset (Fin n) := {x₁, x₂} with hX
  set U' := U * swap x₁ x₂ with hU'
  have cX : X.card ≤ 2 := card_le_two
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  rw [load_eq ha hb, load_eq ha hb, ← sum_sub_distrib]
  set H : Fin n → ℝ := fun c => ∑ x ∈ X, ∑ x' ∈ X, if c ∈ follow a b (τ * σ⁻¹) U y v x x' then (1 : ℝ) else 0 with hH
  set C : Fin n → ℝ := fun c => ∑ x ∈ X, if a c x ∈ unused σ t then (1 : ℝ) else 0 with hC
  have H0 : ∀ c, 0 ≤ H c := fun c => sum_nonneg fun x _ => sum_nonneg fun x' _ => by split_ifs <;> norm_num
  have C0 : ∀ c, 0 ≤ C c := fun c => sum_nonneg fun x _ => by split_ifs <;> norm_num
  have pt : ∀ c, |wgt a b U' σ τ t (c, mate a b U' y v c) - wgt a b U σ τ t (c, mate a b U y v c)| ≤
      12 * (if par a y c ∈ X then (1 : ℝ) else 0) + 6 * H c + 12 / ((n - t : ℕ) : ℝ) * C c := by
    intro c
    have q0 : 0 ≤ 12 / ((n - t : ℕ) : ℝ) * C c := mul_nonneg (by positivity) (C0 c)
    by_cases m : par a y c ∈ X
    · rw [if_pos m]
      refine (abs_sub _ _).trans ?_
      have := wgt_le a b U' σ τ ht (c, mate a b U' y v c)
      have := wgt_le a b U σ τ ht (c, mate a b U y v c)
      linarith [H0 c]
    · rw [if_neg m, mul_zero, zero_add]
      have em : mate a b U' y v c = mate a b U y v c := by
        unfold mate
        simp only [hX, mem_insert, mem_singleton, not_or] at m
        rw [hU', Perm.mul_apply, swap_apply_of_ne_of_ne m.1 m.2]
      rw [em]
      refine (wgt_move a b U σ τ ht x₁ x₂ (c, mate a b U y v c)).trans (le_of_eq ?_)
      congr 2
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' hx' => ?_
      refine if_congr ?_ rfl rfl
      unfold follow
      rw [mem_filter]
      exact ⟨fun h => ⟨mem_univ _, fun e => m (e ▸ hx'), h⟩, fun h => h.2.2⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => pt c).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have s1 : ∑ c, (if par a y c ∈ X then (1 : ℝ) else 0) ≤ 2 := by
    rw [sum_boole]
    have : (univ.filter fun c => par a y c ∈ X).card ≤ X.card :=
      card_le_card_of_injOn (fun c => par a y c) (fun c hc => (mem_filter.1 (mem_coe.1 hc)).2)
        fun c _ d _ e => (par a y).injective e
    exact_mod_cast this.trans cX
  have s2 : ∑ c, H c = ∑ x ∈ X, ∑ x' ∈ X, ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) := by
    simp only [hH]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [sum_boole, filter_univ_mem]
  have s3 : ∑ c, C c ≤ 2 * ((n - t : ℕ) : ℝ) := by
    simp only [hC]
    rw [sum_comm]
    have : ∀ x ∈ X, ∑ c, (if a c x ∈ unused σ t then (1 : ℝ) else 0) ≤ ((n - t : ℕ) : ℝ) := by
      intro x _
      rw [sum_boole, ← card_unused σ t]
      have : (univ.filter fun c => a c x ∈ unused σ t).card ≤ (unused σ t).card :=
        card_le_card_of_injOn (fun c => a c x) (fun c hc => (mem_filter.1 (mem_coe.1 hc)).2)
          fun c _ d _ e => by by_contra ne; exact latin_ne ha ne x e
      exact_mod_cast this
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cX) N0.le
  have s4 : 12 / ((n - t : ℕ) : ℝ) * ∑ c, C c ≤ 24 := by
    refine (mul_le_mul_of_nonneg_left s3 (by positivity)).trans (le_of_eq ?_)
    field_simp; norm_num
  rw [s2]
  linarith

theorem follow_card {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (V U : Perm (Fin n))
    (y v x x' : Fin n) : follow a b V U y v x x' ⊆ univ.filter fun c => par a y c ≠ x' ∧
      U (par a y c) = (fun c u => par b v ((par b (V (a c x)))⁻¹ u)) c (U x') := by
  intro c hc
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
  refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
  simp only
  have e : par b (V (a c x)) (mate a b U y v c) = U x' := (par_eq_iff hb _ _ _).2 h2.symm
  rw [← e, show (par b (V (a c x)))⁻¹ (par b (V (a c x)) (mate a b U y v c)) = mate a b U y v c from
    symm_apply_apply _ _]
  exact (apply_symm_apply (par b v) _).symm

/-- One exchange of rows moves the load by a bounded amount in `L⁴`. -/
theorem load_step : ∃ D : ℝ, 0 ≤ D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ (σ τ : Perm (Fin n)) (t : ℕ), t < n → ∀ y v x₁ x₂ : Fin n,
      av (fun U => (load a b (U * swap x₁ x₂) σ τ t y v - load a b U σ τ t y v) ^ 4) ≤ D := by
  obtain ⟨C, C0, F⟩ := follow_moment 4
  refine ⟨8 * (48 ^ 4 + 6 ^ 4 * (2 ^ 3 * (2 * (2 ^ 3 * (2 * C))))), by positivity, 10,
    fun n hn a b ha hb σ τ t ht y v x₁ x₂ => ?_⟩
  set X : Finset (Fin n) := {x₁, x₂} with hX
  have cX : (X.card : ℝ) ≤ 2 := by exact_mod_cast (card_le_two : X.card ≤ 2)
  set S : Perm (Fin n) → ℝ := fun U => ∑ x ∈ X, ∑ x' ∈ X, ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) with hS
  have pt : ∀ U : Perm (Fin n), (load a b (U * swap x₁ x₂) σ τ t y v - load a b U σ τ t y v) ^ 4 ≤
      8 * (48 ^ 4 + 6 ^ 4 * (2 ^ 3 * ∑ x ∈ X, 2 ^ 3 * ∑ x' ∈ X, ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) ^ 4)) := by
    intro U
    have h := pow_le_pow_left₀ (abs_nonneg _) (load_move ha hb U σ τ ht y v x₁ x₂) 4
    have e : ∀ z : ℝ, |z| ^ 4 = z ^ 4 := fun z => by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [e] at h
    refine h.trans ((add_four 48 _).trans ?_)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by norm_num)
    have k : ∀ f : Fin n → ℝ, (∑ x ∈ X, f x) ^ 4 ≤ 2 ^ 3 * ∑ x ∈ X, f x ^ 4 := fun f =>
      (sum_four X f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) cX 3)
        (sum_nonneg fun _ _ => by positivity))
    refine (k _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => k _) (by positivity))
  refine (av_mono pt).trans ?_
  simp only [av_mul, av_add, av_const, av_sum]
  have f : ∀ x x' : Fin n, av (fun U => ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) ^ 4) ≤ C := by
    intro x x'
    refine (av_mono fun U => ?_).trans (F n (by omega) x' (fun c => par a y c) (par a y).injective
      fun c u => par b v ((par b ((τ * σ⁻¹) (a c x)))⁻¹ u))
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4
    exact_mod_cast card_le_card (follow_card hb (τ * σ⁻¹) U y v x x')
  have g : ∀ x ∈ X, 2 ^ 3 * ∑ x' ∈ X, av (fun U => ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) ^ 4) ≤
      2 ^ 3 * (2 * C) := by
    intro x _
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x' _ => f x x').trans ?_) (by norm_num)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cX C0
  have k : ∑ x ∈ X, 2 ^ 3 * ∑ x' ∈ X, av (fun U => ((follow a b (τ * σ⁻¹) U y v x x').card : ℝ) ^ 4) ≤
      2 * (2 ^ 3 * (2 * C)) := by
    refine (sum_le_sum g).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cX (by positivity)
  linarith

/-! ## The mean of the load does not depend on the free cell -/

/-- The weight as a function of the target. -/
noncomputable def wgtP (σ τ : Perm (Fin n)) (t : ℕ) (P : Perm (Fin n)) : ℝ :=
  if ∀ j : Fin n, j.val < t → P (σ j) ≠ τ j then
    psi (n - t) ((unused σ t).filter fun y => P y ∈ unused τ t).card else 0

theorem av_load (a b : Fin n → Perm (Fin n)) (σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) :
    av (fun U => load a b U σ τ t y v) = (n : ℝ) ^ 2 * av fun P => if P y = v then wgtP σ τ t P else 0 := by
  unfold load
  rw [av_sum]
  have : ∀ p : Fin n × Fin n, av (fun U => if tg a b U p y = v then
      (if Alive a b U σ τ t p then psi (n - t) (cells a b U σ τ t p) else 0) else 0) =
      av fun P => if P y = v then wgtP σ τ t P else 0 := fun p =>
    av_comp (b p.2) (a p.1)⁻¹ fun P => if P y = v then wgtP σ τ t P else 0
  rw [sum_congr rfl fun p _ => this p, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem swap_unused {σ : Perm (Fin n)} {t : ℕ} {y y' : Fin n} (hy : y ∈ unused σ t) (hy' : y' ∈ unused σ t) (z : Fin n) :
    swap y y' z ∈ unused σ t ↔ z ∈ unused σ t := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact ⟨fun _ => hy, fun _ => hy'⟩
  · rw [h2]; exact ⟨fun _ => hy', fun _ => hy⟩
  · rfl

theorem used_ne {σ : Perm (Fin n)} {t : ℕ} {y : Fin n} (hy : y ∈ unused σ t) {j : Fin n} (hj : j.val < t) : σ j ≠ y := by
  rintro rfl
  have := mem_unused.1 hy
  rw [symm_apply_apply] at this; omega

theorem wgtP_swap (σ τ : Perm (Fin n)) (t : ℕ) {y y' v v' : Fin n} (hy : y ∈ unused σ t) (hy' : y' ∈ unused σ t)
    (hv : v ∈ unused τ t) (hv' : v' ∈ unused τ t) (P : Perm (Fin n)) :
    wgtP σ τ t (swap v v' * P * swap y y') = wgtP σ τ t P := by
  have c : ((unused σ t).filter fun z => (swap v v' * P * swap y y') z ∈ unused τ t).card =
      ((unused σ t).filter fun z => P z ∈ unused τ t).card := by
    refine card_bij' (fun z _ => swap y y' z) (fun z _ => swap y y' z) ?_ ?_ (fun _ _ => swap_apply_self _ _ _)
      fun _ _ => swap_apply_self _ _ _
    · intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      rw [Perm.mul_apply, Perm.mul_apply, swap_unused hv hv'] at h2
      exact mem_filter.2 ⟨(swap_unused hy hy' z).2 h1, h2⟩
    · intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨(swap_unused hy hy' z).2 h1, ?_⟩
      rw [Perm.mul_apply, Perm.mul_apply, swap_unused hv hv', swap_apply_self]; exact h2
  unfold wgtP
  rw [c]
  refine if_congr (forall_congr' fun j => forall_congr' fun hj => not_congr ?_) rfl rfl
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne (used_ne hy hj) (used_ne hy' hj)]
  constructor
  · intro h
    have := congrArg (swap v v') h
    rwa [swap_apply_self, swap_apply_of_ne_of_ne (used_ne hv hj) (used_ne hv' hj)] at this
  · intro h
    rw [h, swap_apply_of_ne_of_ne (used_ne hv hj) (used_ne hv' hj)]

theorem av_load_const (a b : Fin n → Perm (Fin n)) (σ τ : Perm (Fin n)) (t : ℕ) {y y' v v' : Fin n}
    (hy : y ∈ unused σ t) (hy' : y' ∈ unused σ t) (hv : v ∈ unused τ t) (hv' : v' ∈ unused τ t) :
    av (fun U => load a b U σ τ t y v) = av fun U => load a b U σ τ t y' v' := by
  rw [av_load, av_load, ← av_comp (swap v v') (swap y y') fun P => if P y = v then wgtP σ τ t P else 0]
  congr 2; funext P
  rw [wgtP_swap σ τ t hy hy' hv hv']
  refine if_congr ?_ rfl rfl
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]
  constructor
  · intro h
    have := congrArg (swap v v') h
    rwa [swap_apply_self, swap_apply_left] at this
  · intro h; rw [h, swap_apply_right]

/-- **The fourth moment of the load.** -/
theorem load_moment : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ (σ τ : Perm (Fin n)) (t : ℕ), t < n → ∃ μ : ℝ, ∀ y ∈ unused σ t, ∀ v ∈ unused τ t,
      av (fun U => (load a b U σ τ t y v - μ) ^ 4) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨D, D0, n₀, h⟩ := load_step
  refine ⟨2 * (((1 + D) / 2) ^ 2 + 8 * D), by positivity, max n₀ 1, fun n hn a b ha hb σ τ t ht => ?_⟩
  have h1 : n₀ ≤ n := (le_max_left _ _).trans hn
  set z : Fin n := ⟨t, ht⟩ with hz
  have r : σ z ∈ unused σ t := mem_unused.2 (by rw [symm_apply_apply])
  have s : τ z ∈ unused τ t := mem_unused.2 (by rw [symm_apply_apply])
  refine ⟨av fun U => load a b U σ τ t (σ z) (τ z), fun y hy v hv => ?_⟩
  rw [av_load_const a b σ τ t r hy s hv]
  exact fourth_of_moves (f := fun U => load a b U σ τ t y v) ((le_max_right _ _).trans hn)
    fun x₁ x₂ => h n h1 a b ha hb σ τ t ht y v x₁ x₂

/-- Exchange of two means. -/
theorem av_comm {m : ℕ} (F : Perm (Fin m) → Perm (Fin m) → ℝ) :
    av (fun U => av fun σ => F U σ) = av fun σ => av fun U => F U σ := by
  have h : ∀ G : Perm (Fin m) → Perm (Fin m) → ℝ, av (fun U => av fun σ => G U σ) =
      (∑ U, ∑ σ, G U σ) / m.factorial / m.factorial := by
    intro G
    unfold av
    rw [← sum_div]
  rw [h F, h fun σ U => F U σ]
  congr 2
  exact sum_comm

theorem av_av2 {m : ℕ} (F : Perm (Fin m) → Perm (Fin m) → Perm (Fin m) → ℝ) :
    av (fun U => av2 fun σ τ => F U σ τ) = av2 fun σ τ => av fun U => F U σ τ := by
  have h1 := av_comm fun U σ => av fun τ => F U σ τ
  have h2 : ∀ σ, av (fun U => av fun τ => F U σ τ) = av fun τ => av fun U => F U σ τ := fun σ => av_comm _
  exact h1.trans (congrArg av (funext h2))

theorem fourthMoment : FourthMoment := by
  obtain ⟨C, C0, n₁, R⟩ := rest_moment
  obtain ⟨D, D0, n₂, L⟩ := load_moment
  refine ⟨2048 * (C + D), by positivity, max (max n₁ n₂) 1, fun n hn a b ha hb t ht => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have n1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [av_av2]
  refine (av2_mono (g := fun _ _ => 2048 * (C + D) * (n : ℝ) ^ 2) fun σ τ => ?_).trans (le_of_eq (av2_const _))
  obtain ⟨μ, hμ⟩ := L n h2 a b ha hb σ τ t ht
  refine (av_mono fun U => incr_four a b U σ τ ht μ).trans ?_
  have fm : ∀ (F : Perm (Fin n) → Fin n → Fin n → ℝ) (K : ℝ), (∀ y ∈ unused σ t, ∀ v ∈ unused τ t,
      av (fun U => F U y v) ≤ K) → av (fun U => freeMean σ τ t fun y v => F U y v) ≤ K := by
    intro F K hK
    have e : av (fun U => freeMean σ τ t fun y v => F U y v) = freeMean σ τ t fun y v => av fun U => F U y v := by
      unfold freeMean; simp only [div_eq_inv_mul, av_mul, av_sum]
    rw [e, ← freeMean_const σ τ ht K]
    unfold freeMean
    exact div_le_div_of_nonneg_right (sum_le_sum fun y hy => sum_le_sum fun v hv => hK y hy v hv) (by positivity)
  rw [av_mul, av_add]
  have b1 := fm (fun U y v => rest a b U σ τ t y v ^ 4) C fun y hy v hv => R n h1 a b ha hb σ τ t ht y hy v hv
  have b2 := fm (fun U y v => (load a b U σ τ t y v - μ) ^ 4) (D * (n : ℝ) ^ 2) hμ
  have : C ≤ C * (n : ℝ) ^ 2 := le_mul_of_one_le_right C0 n1
  linarith

end Superposition
