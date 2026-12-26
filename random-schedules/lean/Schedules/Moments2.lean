module

public import Schedules.Moments

/-!
# Lemma 3 with multiplicities, and lemma 4 (variance of a linear statistic of the matching)
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → Perm (Fin N) → ℝ) :
    ex G (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, ex G (f i) := by
  unfold ex; rw [sum_comm, sum_div]

theorem ex_const_mul (c : ℝ) (f : Perm (Fin N) → ℝ) : ex G (fun σ => c * f σ) = c * ex G f := by
  unfold ex; rw [← mul_sum, mul_div_assoc]

theorem ex_add (f g : Perm (Fin N) → ℝ) : ex G (fun σ => f σ + g σ) = ex G f + ex G g := by
  unfold ex; rw [sum_add_distrib, add_div]

theorem ex_const (ne : (pm G univ).Nonempty) (c : ℝ) : ex G (fun _ => c) = c := by
  unfold ex
  rw [sum_const, nsmul_eq_mul, mul_div_assoc, mul_comm, div_mul_cancel₀]
  exact_mod_cast (card_pos.2 ne).ne'

theorem ex_congr {f g : Perm (Fin N) → ℝ} (h : ∀ σ ∈ pm G univ, f σ = g σ) : ex G f = ex G g := by
  unfold ex; rw [sum_congr rfl h]

theorem ex_nonneg {f : Perm (Fin N) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ ex G f :=
  div_nonneg (sum_nonneg fun σ _ => h σ) (Nat.cast_nonneg _)

/-- The variance is at most the second moment about any point. -/
theorem ex_var_le (ne : (pm G univ).Nonempty) (f : Perm (Fin N) → ℝ) (a : ℝ) :
    ex G (fun σ => (f σ - ex G f) ^ 2) ≤ ex G (fun σ => (f σ - a) ^ 2) := by
  set μ := ex G f with hμ
  have e : ∀ σ : Perm (Fin N), (f σ - a) ^ 2 = (f σ - μ) ^ 2 + ((2 * (μ - a)) * f σ + (a ^ 2 - μ ^ 2)) :=
    fun σ => by ring
  rw [ex_congr (g := fun σ => (f σ - μ) ^ 2 + ((2 * (μ - a)) * f σ + (a ^ 2 - μ ^ 2))) (fun σ _ => e σ),
    ex_add, ex_add, ex_const_mul, ex_const ne, ← hμ]
  have : (0 : ℝ) ≤ (μ - a) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Multiplicities -/

/-- `x^k = a x + b` for a centred indicator `x`. -/
theorem me_pow (j : ℝ) (e : Fin N × Fin N) (σ : Perm (Fin N)) (k : ℕ) :
    me j e σ ^ k = ((1 - 1 / j) ^ k - (-(1 / j)) ^ k) * me j e σ +
      ((1 / j) * (1 - 1 / j) ^ k + (1 - 1 / j) * (-(1 / j)) ^ k) := by
  unfold me
  split_ifs
  · ring
  · rw [zero_sub]; ring

theorem abs_ex_prod_pow_le (h : IsHost G N t) (s : Sizes N t) (hev : Even N) {H I : Finset (Fin N × Fin N)}
    (hH : H ⊆ edges G) (h8 : H.card ≤ 8) (hI : Isolated H I) (k : Fin N × Fin N → ℕ) (hk : ∀ e ∈ H, 1 ≤ k e)
    (hkI : ∀ e ∈ I, k e = 1) :
    |ex G (fun σ => ∏ e ∈ H, me ((N : ℝ) - 1 - t) e σ ^ k e)| ≤ 10 ^ 13 / (N : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((N : ℝ) - 1 - t) e σ ^ k e)| ≤
        10 ^ 16 / (N : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, Reg G N t R → 0 ≤ R → R ≤ N →
        |ex G (fun σ => ∏ e ∈ H, me ((N : ℝ) - 1 - t) e σ ^ k e)| ≤
          10 ^ 19 * (R + 1) / (N : ℝ) ^ (H.card + 2)) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  set p := 1 / j with hp
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 / 2 := by rw [hp, div_le_div_iff₀ j0 (by norm_num)]; linarith
  have pN : p ≤ 3 / 2 / N := by rw [hp, div_le_div_iff₀ j0 hN0]; linarith
  set a : Fin N × Fin N → ℝ := fun e => (1 - p) ^ k e - (-p) ^ k e with ha
  set b : Fin N × Fin N → ℝ := fun e => p * (1 - p) ^ k e + (1 - p) * (-p) ^ k e with hb
  have q0 : 0 ≤ 1 - p := by linarith
  have q1 : 1 - p ≤ 1 := by linarith
  have pk : ∀ e ∈ H, p ^ k e ≤ p := fun e he => by
    have := pow_le_pow_of_le_one p0 (p1.trans (by norm_num)) (hk e he)
    rwa [pow_one] at this
  have abound : ∀ e ∈ H, |a e| ≤ 2 := by
    intro e he
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, abs_neg, abs_of_nonneg q0, abs_of_nonneg p0]
    have := pow_le_one₀ (n := k e) q0 q1
    have := pk e he
    linarith
  have bbound : ∀ e ∈ H, |b e| ≤ 3 / N := by
    intro e he
    have h1 : |b e| ≤ p + p := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow, abs_of_nonneg q0, abs_of_nonneg p0]
        exact mul_le_of_le_one_right p0 (pow_le_one₀ q0 q1)
      · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg q0, abs_of_nonneg p0]
        exact (mul_le_of_le_one_left (pow_nonneg p0 _) q1).trans (pk e he)
    have e2 : (3 : ℝ) / N = 3 / 2 / N + 3 / 2 / N := by ring
    rw [e2]; linarith
  have bzero : ∀ e ∈ I, b e = 0 := by
    intro e he
    simp only [hb, hkI e he, pow_one]; ring
  have expand : ex G (fun σ => ∏ e ∈ H, me j e σ ^ k e) =
      ∑ T ∈ H.powerset, (∏ e ∈ T, a e) * (∏ e ∈ H \ T, b e) * ex G (fun σ => ∏ e ∈ T, me j e σ) := by
    have e1 : ∀ σ : Perm (Fin N), ∏ e ∈ H, me j e σ ^ k e =
        ∑ T ∈ H.powerset, ((∏ e ∈ T, a e) * (∏ e ∈ H \ T, b e)) * ∏ e ∈ T, me j e σ := by
      intro σ
      have : ∀ e ∈ H, me j e σ ^ k e = a e * me j e σ + b e := fun e _ => me_pow j e σ (k e)
      rw [prod_congr rfl this, prod_add]
      refine sum_congr rfl fun T _ => ?_
      rw [prod_mul_distrib]; ring
    rw [ex_congr (fun σ _ => e1 σ), ex_sum]
    exact sum_congr rfl fun T _ => ex_const_mul _ _
  -- only the sets `T` containing `I` contribute
  have key : ∀ (β : ℕ) (K : ℝ), 0 ≤ K → (∀ T ⊆ H, I ⊆ T →
      |ex G (fun σ => ∏ e ∈ T, me j e σ)| ≤ K / (N : ℝ) ^ (T.card + β)) →
      |ex G (fun σ => ∏ e ∈ H, me j e σ ^ k e)| ≤ 500000000 * K / (N : ℝ) ^ (H.card + β) := by
    intro β K K0 hT
    have each : ∀ T ∈ H.powerset, |(∏ e ∈ T, a e) * (∏ e ∈ H \ T, b e) * ex G (fun σ => ∏ e ∈ T, me j e σ)| ≤
        1679616 * K / (N : ℝ) ^ (H.card + β) := by
      intro T hT'
      have sub := mem_powerset.1 hT'
      by_cases IT : I ⊆ T
      swap
      · obtain ⟨i, hi, ni⟩ := not_subset.1 IT
        rw [prod_eq_zero (mem_sdiff.2 ⟨hI.1 hi, ni⟩) (bzero i hi), mul_zero, zero_mul, abs_zero]
        positivity
      have c : (H \ T).card + T.card = H.card := card_sdiff_add_card_eq_card sub
      have A : |∏ e ∈ T, a e| ≤ 2 ^ T.card := by
        rw [abs_prod]
        exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he => abound e (sub he)).trans
          (le_of_eq (prod_const 2))
      have B : |∏ e ∈ H \ T, b e| ≤ (3 / N) ^ (H \ T).card := by
        rw [abs_prod]
        exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he => bbound e (mem_sdiff.1 he).1).trans
          (le_of_eq (prod_const _))
      rw [abs_mul, abs_mul]
      refine (mul_le_mul (mul_le_mul A B (abs_nonneg _) (by positivity)) (hT T sub IT) (abs_nonneg _)
        (by positivity)).trans ?_
      have e : (2 : ℝ) ^ T.card * (3 / N) ^ (H \ T).card * (K / (N : ℝ) ^ (T.card + β)) =
          (2 ^ T.card * 3 ^ (H \ T).card) * K / (N : ℝ) ^ (H.card + β) := by
        rw [← c, div_pow, show (H \ T).card + T.card + β = (H \ T).card + (T.card + β) by ring,
          pow_add (N : ℝ) (H \ T).card]
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ K0) (by positivity)
      have t1 : (2 : ℝ) ^ T.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) ((card_le_card sub).trans h8)
      have t2 : (3 : ℝ) ^ (H \ T).card ≤ 3 ^ 8 :=
        pow_le_pow_right₀ (by norm_num) ((card_le_card sdiff_subset).trans h8)
      exact (mul_le_mul t1 t2 (by positivity) (by positivity)).trans (by norm_num)
    rw [expand]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul, card_powerset]
    have c : ((2 ^ H.card : ℕ) : ℝ) ≤ 256 := by
      have : (2 : ℕ) ^ H.card ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
      exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have iso : ∀ T ⊆ H, I ⊆ T → Isolated T I := fun T sub IT =>
    ⟨IT, fun i hi e he ne => hI.2 i hi e (sub he) ne⟩
  have core := fun T (sub : T ⊆ H) (IT : I ⊆ T) =>
    abs_ex_prod_me_le h s hev (sub.trans hH) ((card_le_card sub).trans h8) (iso T sub IT)
  refine ⟨?_, fun ne => ?_, fun h3 R hR hR0 hRN => ?_⟩
  · have := key 0 10000 (by norm_num) fun T sub IT => by rw [add_zero]; exact (core T sub IT).1
    rw [add_zero] at this
    exact this.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · have := key 1 10000000 (by norm_num) fun T sub IT => (core T sub IT).2.1 ne
    exact this.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · have := key 2 (10000000000 * (R + 1)) (by positivity) fun T sub IT => (core T sub IT).2.2 h3 R hR hR0 hRN
    refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : (0 : ℝ) ≤ R + 1 := by linarith
    linarith

/-! ## Lemma 4 -/

theorem card_sum_edges {σ : Perm (Fin N)} (hσ : σ ∈ pm G univ) :
    2 * ((edges G).filter fun e => σ e.1 = e.2).card = N := by
  obtain ⟨inv, -, adj⟩ := mem_pm.1 hσ
  have e : ((edges G).filter fun e => σ e.1 = e.2) = (univ.filter fun v => v < σ v).image fun v => (v, σ v) := by
    ext ⟨u, v⟩
    simp only [edges, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨lt, -⟩, rfl⟩
      exact ⟨u, lt, rfl, rfl⟩
    · rintro ⟨w, lt, rfl, rfl⟩
      exact ⟨⟨lt, adj w (mem_univ _)⟩, rfl⟩
  rw [e, card_image_of_injective _ (fun a b q => (Prod.mk.injEq _ _ _ _ ▸ q).1)]
  have img : (univ.filter fun v => v < σ v).image σ = univ.filter fun v => ¬v < σ v := by
    ext w
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, lt, rfl⟩
      rw [inv]; exact lt_asymm lt
    · intro q
      have ne : σ w ≠ w := (adj w (mem_univ _)).ne'
      exact ⟨σ w, by rw [inv]; exact lt_of_le_of_ne (not_lt.1 q) ne, inv w⟩
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun v => v < σ v)
  rw [← img, card_image_of_injective _ σ.injective, card_univ, Fintype.card_fin] at c
  omega

/-- **Lemma 4.** -/
theorem lemma4 (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (w : Fin N × Fin N → ℝ) (c : ℝ) :
    ex G (fun σ => ((∑ e ∈ edges G, w e * if σ e.1 = e.2 then 1 else 0) -
        ex G (fun σ => ∑ e ∈ edges G, w e * if σ e.1 = e.2 then 1 else 0)) ^ 2) ≤
      20000000 / N * ∑ e ∈ edges G, (w e - c) ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have ne : (pm G univ).Nonempty := host_nonempty (m := 0) h s hev (by simp [h.card]) (by simp)
  set X : Perm (Fin N) → ℝ := fun σ => ∑ e ∈ edges G, w e * if σ e.1 = e.2 then 1 else 0 with hX
  set v : Fin N × Fin N → ℝ := fun e => w e - c with hv
  set a := c * ((N : ℝ) / 2) + ∑ e ∈ edges G, v e * (1 / j) with ha
  have centred : ∀ σ ∈ pm G univ, (X σ - a) ^ 2 = ∑ e ∈ edges G, ∑ f ∈ edges G, (v e * v f) * (me j e σ * me j f σ) := by
    intro σ hσ
    have count : ∑ e ∈ edges G, (if σ e.1 = e.2 then (1 : ℝ) else 0) = (N : ℝ) / 2 := by
      rw [sum_boole]
      have := card_sum_edges hσ
      have : (2 : ℝ) * ((edges G).filter fun e => σ e.1 = e.2).card = N := by exact_mod_cast this
      linarith
    have : X σ - a = ∑ e ∈ edges G, v e * me j e σ := by
      have e1 : X σ = ∑ e ∈ edges G, v e * (if σ e.1 = e.2 then 1 else 0) +
          c * ∑ e ∈ edges G, (if σ e.1 = e.2 then (1 : ℝ) else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by simp only [hv]; ring
      have e2 : ∑ e ∈ edges G, v e * me j e σ =
          ∑ e ∈ edges G, v e * (if σ e.1 = e.2 then 1 else 0) - ∑ e ∈ edges G, v e * (1 / j) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun e _ => by unfold me; ring
      rw [e1, e2, count, ha]; ring
    rw [this, sq, sum_mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
  have second : ex G (fun σ => (X σ - a) ^ 2) =
      ∑ e ∈ edges G, ∑ f ∈ edges G, (v e * v f) * ex G (fun σ => me j e σ * me j f σ) := by
    rw [ex_congr centred, ex_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [ex_sum]
    exact sum_congr rfl fun f _ => ex_const_mul _ _
  set M : Fin N × Fin N → Fin N × Fin N → ℝ := fun e f => |ex G (fun σ => me j e σ * me j f σ)| with hM
  have Msymm : ∀ e f, M e f = M f e := fun e f => by
    simp only [hM]; congr 1; exact ex_congr fun σ _ => mul_comm _ _
  have pair : ∀ e ∈ edges G, ∀ f ∈ edges G, e ≠ f → M e f ≤ 10000 / (N : ℝ) ^ 2 ∧
      (Apart2 e f → M e f ≤ 10000000 / (N : ℝ) ^ 3) := by
    intro e he f hf ef
    have sub : {e, f} ⊆ edges G := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact he
      · rw [mem_singleton] at hx; exact hx ▸ hf
    have c2 : ({e, f} : Finset (Fin N × Fin N)).card = 2 := card_pair ef
    have pr : (fun σ => ∏ x ∈ ({e, f} : Finset (Fin N × Fin N)), me j x σ) = fun σ => me j e σ * me j f σ := by
      funext σ; rw [prod_pair ef]
    constructor
    · have := (abs_ex_prod_me_le h s hev sub (by omega) (I := ∅) ⟨empty_subset _, by simp⟩).1
      rwa [← hj, pr, c2] at this
    · intro ap
      have iso : Isolated ({e, f} : Finset (Fin N × Fin N)) {e, f} := by
        refine ⟨Subset.rfl, fun i hi x hx q => ?_⟩
        rcases mem_insert.1 hi with r | r
        · rcases mem_insert.1 hx with p | p
          · exact absurd (p.trans r.symm) q
          · rw [mem_singleton] at p; rw [r, p]; exact ap
        · rw [mem_singleton] at r
          rcases mem_insert.1 hx with p | p
          · rw [r, p]; exact apart2_symm ap
          · rw [mem_singleton] at p; exact absurd (p.trans r.symm) q
      have := (abs_ex_prod_me_le h s hev sub (by omega) iso).2.1 ⟨e, mem_insert_self _ _⟩
      rwa [← hj, pr, c2] at this
  have diag : ∀ e ∈ edges G, M e e ≤ 10004 / N := by
    intro e he
    have sub : {e} ⊆ edges G := singleton_subset_iff.2 he
    have one := (abs_ex_prod_me_le h s hev sub (by simp) (I := ∅) ⟨empty_subset _, by simp⟩).1
    rw [← hj, card_singleton, pow_one] at one
    simp only [prod_singleton] at one
    have p0 : (0 : ℝ) ≤ 1 / j := by positivity
    have p1 : 1 / j ≤ 2 / N := by rw [div_le_div_iff₀ j0 hN0]; linarith
    set P := ex G (fun σ => if σ e.1 = e.2 then (1 : ℝ) else 0) with hP
    have m1 : ex G (fun σ => me j e σ) = P - 1 / j := by
      unfold me
      rw [ex_congr (g := fun σ => (if σ e.1 = e.2 then (1 : ℝ) else 0) + -(1 / j)) (fun σ _ => by ring), ex_add,
        ex_const ne, ← hP, ← sub_eq_add_neg]
    have m2 : ex G (fun σ => me j e σ * me j e σ) = (1 - 2 * (1 / j)) * P + (1 / j) ^ 2 := by
      rw [ex_congr (g := fun σ => (1 - 2 * (1 / j)) * (if σ e.1 = e.2 then (1 : ℝ) else 0) + (1 / j) ^ 2)
        (fun σ _ => by unfold me; split_ifs <;> ring), ex_add, ex_const_mul, ex_const ne, ← hP]
    have P0 : 0 ≤ P := ex_nonneg fun σ => by split_ifs <;> norm_num
    have P1 : P ≤ 10002 / N := by
      rw [m1] at one
      have := (abs_le.1 one).2
      have e2 : (10002 : ℝ) / N = 10000 / N + 2 / N := by ring
      rw [e2]; linarith
    have h2 : 2 * (1 / j) ≤ 1 := by
      have : (2 : ℝ) / N ≤ 1 / 2 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
      linarith
    have sq : (1 / j) ^ 2 ≤ 2 / N := by
      rw [sq]
      exact (mul_le_of_le_one_left p0 (by linarith)).trans p1
    simp only [hM]
    rw [m2, abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) P0) (sq_nonneg _))]
    have : (1 - 2 * (1 / j)) * P ≤ P := mul_le_of_le_one_left P0 (by linarith)
    have e2 : (10004 : ℝ) / N = 10002 / N + 2 / N := by ring
    rw [e2]; linarith
  have row : ∀ e ∈ edges G, ∑ f ∈ edges G, M e f ≤ 20000000 / N := by
    intro e he
    have each : ∀ f ∈ edges G, M e f ≤ (if f = e then 10004 / (N : ℝ) else 0) +
        (if ¬Apart2 e f then 10000 / (N : ℝ) ^ 2 else 0) + 10000000 / (N : ℝ) ^ 3 := by
      intro f hf
      have z1 : (0 : ℝ) ≤ 10000000 / (N : ℝ) ^ 3 := by positivity
      have z2 : (0 : ℝ) ≤ 10000 / (N : ℝ) ^ 2 := by positivity
      by_cases q : f = e
      · rw [if_pos q, q]
        have := diag e he
        have : (0 : ℝ) ≤ if ¬Apart2 e e then 10000 / (N : ℝ) ^ 2 else 0 := by split_ifs <;> [rfl; exact z2]
        linarith
      rw [if_neg q]
      by_cases ap : Apart2 e f
      · rw [if_neg (not_not.2 ap)]
        have := (pair e he f hf (Ne.symm q)).2 ap
        linarith
      · rw [if_pos ap]
        have := (pair e he f hf (Ne.symm q)).1
        linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' (edges G) e (fun _ => 10004 / (N : ℝ)), if_pos he,
      ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have big : ((edges G).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (edges G).card ≤ N * N := (card_le_univ _).trans (by simp)
      rw [sq]; exact_mod_cast this
    have adj : (((edges G).filter fun f => ¬Apart2 e f).card : ℝ) ≤ 4 * N := by
      have sub : (edges G).filter (fun f => ¬Apart2 e f) ⊆
          (({e.1, e.2} : Finset (Fin N)) ×ˢ univ) ∪ (univ ×ˢ ({e.1, e.2} : Finset (Fin N))) := by
        intro f hf
        have q := (mem_filter.1 hf).2
        unfold Apart2 at q
        simp only [mem_union, mem_product, mem_insert, mem_singleton, mem_univ, and_true, true_and]
        by_contra c
        simp only [not_or] at c
        exact q ⟨Ne.symm c.1.1, Ne.symm c.2.1, Ne.symm c.1.2, Ne.symm c.2.2⟩
      have := (card_le_card sub).trans (card_union_le _ _)
      rw [card_product, card_product, card_univ, Fintype.card_fin] at this
      have c2 : ({e.1, e.2} : Finset (Fin N)).card ≤ 2 := card_le_two
      have : ((edges G).filter fun f => ¬Apart2 e f).card ≤ 4 * N := by
        refine this.trans ?_
        have a1 := Nat.mul_le_mul_right N c2
        have a2 := Nat.mul_le_mul_left N c2
        omega
      exact_mod_cast this
    have t1 : (((edges G).filter fun f => ¬Apart2 e f).card : ℝ) * (10000 / (N : ℝ) ^ 2) ≤ 40000 / N := by
      refine (mul_le_mul_of_nonneg_right adj (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have t2 : ((edges G).card : ℝ) * (10000000 / (N : ℝ) ^ 3) ≤ 10000000 / N := by
      refine (mul_le_mul_of_nonneg_right big (by positivity)).trans (le_of_eq ?_)
      field_simp
    have e2 : (20000000 : ℝ) / N = 10004 / N + 40000 / N + 10000000 / N + 9949996 / N := by ring
    have z : (0 : ℝ) ≤ 9949996 / N := by positivity
    rw [e2]; linarith
  refine (ex_var_le ne X a).trans ?_
  rw [second]
  have bound : ∑ e ∈ edges G, ∑ f ∈ edges G, v e * v f * ex G (fun σ => me j e σ * me j f σ) ≤
      ∑ e ∈ edges G, ∑ f ∈ edges G, (v e ^ 2 * M e f / 2 + v f ^ 2 * M e f / 2) := by
    refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have q : |v e| * |v f| ≤ v e ^ 2 / 2 + v f ^ 2 / 2 := by
      have := sq_nonneg (|v e| - |v f|)
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    have := mul_le_mul_of_nonneg_right q (show 0 ≤ M e f from abs_nonneg _)
    refine this.trans (le_of_eq (by ring))
  have swap : ∑ e ∈ edges G, ∑ f ∈ edges G, v f ^ 2 * M e f / 2 =
      ∑ e ∈ edges G, ∑ f ∈ edges G, v e ^ 2 * M e f / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by rw [Msymm]
  refine bound.trans ?_
  simp only [sum_add_distrib]
  rw [swap, mul_sum]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have e1 : ∑ f ∈ edges G, (v e ^ 2 * M e f / 2 + v e ^ 2 * M e f / 2) = v e ^ 2 * ∑ f ∈ edges G, M e f := by
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  rw [e1, mul_comm]
  exact mul_le_mul_of_nonneg_right (row e he) (sq_nonneg _)

end Schedules
