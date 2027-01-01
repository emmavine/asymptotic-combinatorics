module

public import Splitting.Exact

@[expose] public section

/-! # Absorbing the truncated cells in the available room -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {X : Finset V} {G : Finset E}

/-- A truncation g of the jumps with the right total. A cell whose negative jump is truncated
keeps at least the lengths k of its three letters, and few cells of a letter exceed k. -/
structure Truncated (A : E → Finset V) (n r ρ w : ℕ) (j : E → ℤ) (J : ℤ) (g : E → ℤ)
    (k : V → ℕ) : Prop where
  pos : ∀ e, 0 ≤ j e → 0 ≤ g e ∧ g e ≤ j e
  neg : ∀ e, j e < 0 → j e ≤ g e ∧ g e ≤ 0
  run : ∀ e, j e < 0 → g e ≠ j e → g e ≤ -∑ v ∈ A e, (k v : ℤ)
  few : ∀ v, r ^ 5 * ((star A v).filter fun e => j e < -(k v : ℤ)).card ≤ n
  short : ∀ v, k v ≤ r ^ 60
  bounded : ∀ e, |g e| ≤ (r : ℤ) ^ 120
  total : |(∑ e, (g e : ℝ)) - (3 * ρ / w : ℝ) * J| * (r : ℝ) ^ 16 ≤ n

theorem clear_active (hg : Geometry A n ρ q w) {x : V} {e : E} (he : e ∈ clear A X x) :
    e ∈ active A X := by
  obtain ⟨h₁, h₂⟩ := mem_filter.mp he
  refine mem_active.mpr fun hsub => ?_
  have : A e ⊆ {x} := fun v hv => mem_singleton.mpr (h₂ v hv (hsub hv))
  have := card_le_card this
  rw [hg.three e, card_singleton] at this
  omega

theorem clear_large (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G) (x : V) :
    n ≤ 4 * (clear A X x).card := by
  have h₁ := crossed_card hg X x
  have h₂ := card_sdiff_add_card_eq_card (show clear A X x ⊆ star A x from filter_subset _ _)
  rw [hg.reg x] at h₂
  have h₃ : X.card * 1000 ≤ n := by
    calc
      _ ≤ r ^ 24 * r := Nat.mul_le_mul hc.letters hs.large
      _ = r ^ 25 := by ring
      _ ≤ _ := hs.pow_le (by decide)
  have h₄ := hg.degree_lo
  have h₅ : 1000 ≤ n := hs.large.trans hs.r_le
  omega

/-- Double counting with a bound on the degrees of a set of cells. -/
theorem incident_sum (T : Finset E) (P : V → ℝ) (hP : ∀ v, 0 ≤ P v) {B : ℝ}
    (hB : ∀ v, ((T.filter fun e => v ∈ A e).card : ℝ) ≤ B) :
    ∑ e ∈ T, ∑ v ∈ A e, P v ≤ B * ∑ v, P v := by
  rw [swap_incidence A T (fun _ v => P v), mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hB v) (hP v)

theorem absorb (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hG : G ⊆ active A X) {j : E → ℤ} {J : ℤ} (hj : ∀ e ∈ G, j e = 0) {g : E → ℤ} {k : V → ℕ}
    (hT : Truncated A n r ρ w j J g k) (b : V → ℝ)
    (hroom : (n : ℝ) < room A X G j b * (r : ℝ) ^ 12) :
    (3 * ρ / w : ℝ) * J - ρ * ∑ v, b v ≤
      (∑ e ∈ G, -cellSum A b e) +
        (∑ e ∈ active A X \ G, max ((j e : ℝ) - cellSum A b e) 0) +
        1 / (2 * (r : ℝ) ^ 3) * room A X G j b := by
  classical
  set D := active A X
  set Y := room A X G j b
  have hr : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have r0 : (0 : ℝ) < r := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hs.n_pos
  obtain ⟨hρ, hρq, hnq, hw⟩ := ratio_bounds hs hg
  have hρ0 : 0 < ρ := hg.degree_pos hs.n_pos
  have hnρ : (n : ℝ) ≤ 3 * ρ := by exact_mod_cast hg.degree_lo
  let pl (e : E) : ℝ := max ((j e : ℝ) - cellSum A b e) 0
  have pl0 (e : E) : 0 ≤ pl e := le_max_right _ _
  have sG : 0 ≤ ∑ e ∈ G, |cellSum A b e| := sum_nonneg fun _ _ => abs_nonneg _
  have sD : 0 ≤ ∑ e ∈ D \ G, pl e := sum_nonneg fun _ _ => pl0 _
  have hYe : Y = (∑ e ∈ G, |cellSum A b e|) + ∑ e ∈ D \ G, pl e := rfl
  have Y0 : 0 ≤ Y := by linarith
  obtain ⟨β, hβ, hβsum⟩ := normalize hs hg hc b
  set S := ∑ e, |cellSum A β e| with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hSY : S ≤ 2 * Y := by linarith
  let u (x : V) : ℝ := if x ∈ X then max (-(b x - β x) - k x) 0 else 0
  have u0 (x : V) : 0 ≤ u x := by
    simp only [u]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  -- lower bound for the potential on any cell
  have below (e : E) : -cellSum A b e ≤
      |cellSum A β e| + (∑ x ∈ A e, (k x : ℝ)) + ∑ x ∈ A e, u x := by
    rw [normalize_cell (A := A) hβ e, neg_add, ← sum_neg_distrib, add_assoc, ← sum_add_distrib]
    refine add_le_add (neg_le_abs _) (sum_le_sum fun x _ => ?_)
    by_cases hx : x ∈ X
    · simp only [u, hx, if_true]
      linarith [le_max_left (-(b x - β x) - k x) 0]
    · simp only [u, hx, if_false, neg_zero, add_zero]
      exact Nat.cast_nonneg _
  have r5 : (1000 : ℝ) ^ 5 ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hr 5
  have fewR (v : V) : (((star A v).filter fun e => j e < -(k v : ℤ)).card : ℝ) ≤
      n / (r : ℝ) ^ 5 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hT.few v
  -- size of the corrections at the reserved letters
  have each (x : V) (hx : x ∈ X) : (n : ℝ) * u x ≤
      5 * ((∑ e ∈ star A x, if e ∈ D \ G then pl e else 0) + absStar A β x) := by
    let N := (clear A X x).filter fun e => ¬ j e < -(k x : ℤ)
    have hN : (n : ℝ) ≤ 5 * N.card := by
      have h₁ := card_filter_add_card_filter_not (s := clear A X x)
        (fun e => j e < -(k x : ℤ))
      have h₂ : ((clear A X x).filter fun e => j e < -(k x : ℤ)).card ≤
          ((star A x).filter fun e => j e < -(k x : ℤ)).card :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      have h₃ := hT.few x
      have h₄ : 1000 * ((star A x).filter fun e => j e < -(k x : ℤ)).card ≤ n :=
        (Nat.mul_le_mul_right _ (hs.large.trans (Nat.le_self_pow (by decide) r))).trans h₃
      have h₅ := clear_large hs hg hc x
      have h₆ : N.card = ((clear A X x).filter fun e => ¬ j e < -(k x : ℤ)).card := rfl
      exact_mod_cast (show n ≤ 5 * N.card by omega)
    have point (e : E) (he : e ∈ N) : u x ≤ pl e + |cellSum A β e| := by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp he
      obtain ⟨h₃, h₄⟩ := mem_filter.mp h₁
      have hb := normalize_cell (A := A) hβ e
      rw [sum_eq_single_of_mem x (mem_star.mp h₃) (fun v hv hne =>
        if_neg fun hvX => hne (h₄ v hv hvX)), if_pos hx] at hb
      have hjR : -(k x : ℝ) ≤ j e := by exact_mod_cast not_lt.mp h₂
      simp only [u, hx, if_true]
      refine max_le ?_ (add_nonneg (pl0 e) (abs_nonneg _))
      have h₅ := le_max_left ((j e : ℝ) - cellSum A b e) 0
      have h₆ := le_abs_self (cellSum A β e)
      change _ ≤ pl e at h₅
      linarith
    have total : (N.card : ℝ) * u x ≤
        (∑ e ∈ star A x, if e ∈ D \ G then pl e else 0) + absStar A β x := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum point).trans ?_
      rw [sum_add_distrib]
      have hsub : N ⊆ star A x := (filter_subset _ _).trans (filter_subset _ _)
      refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
      refine le_trans (le_of_eq (sum_congr rfl fun e he => ?_))
        (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by split_ifs <;> simp [pl0])
      have h₁ := (mem_filter.mp he).1
      have h₂ : e ∈ D := clear_active hg h₁
      have h₃ : e ∉ G := fun h => disjoint_left.mp (hc.avoid e h)
        (mem_star.mp (mem_filter.mp h₁).1) hx
      rw [if_pos (mem_sdiff.mpr ⟨h₂, h₃⟩)]
    have := mul_le_mul_of_nonneg_right hN (u0 x)
    linarith
  have usum : (n : ℝ) * ∑ x, u x ≤ 45 * Y := by
    have h₁ : ∑ v, starSum A (fun e => if e ∈ D \ G then pl e else 0) v =
        3 * ∑ e ∈ D \ G, pl e := by
      rw [hg.three.sum_stars, nsmul_eq_mul, Nat.cast_ofNat, ← sum_filter,
        filter_mem_eq_of_subset (subset_univ _)]
    have h₂ := absStar_sum hg β
    rw [mul_sum]
    have h₃ : ∑ x, (n : ℝ) * u x ≤
        5 * ∑ x, (starSum A (fun e => if e ∈ D \ G then pl e else 0) x + absStar A β x) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ X
      · exact each x hx
      · simp only [u, hx, if_false, mul_zero]
        have h₄ := absStar_nonneg (A := A) β x
        have h₅ : 0 ≤ starSum A (fun e => if e ∈ D \ G then pl e else 0) x :=
          sum_nonneg fun e _ => by split_ifs <;> simp [pl0]
        positivity
    rw [sum_add_distrib, h₁, h₂] at h₃
    linarith
  have usum0 : 0 ≤ ∑ x, u x := sum_nonneg fun x _ => u0 x
  -- truncated cells
  let T := univ.filter fun e => j e < 0 ∧ g e ≠ j e
  have degT (v : V) : ((T.filter fun e => v ∈ A e).card : ℝ) ≤ n / (r : ℝ) ^ 5 := by
    refine le_trans ?_ (fewR v)
    have : T.filter (fun e => v ∈ A e) ⊆ (star A v).filter fun e => j e < -(k v : ℤ) := by
      intro e he
      obtain ⟨h₁, hv⟩ := mem_filter.mp he
      obtain ⟨_, h₂, h₃⟩ := mem_filter.mp h₁
      refine mem_filter.mpr ⟨mem_star.mpr hv, ?_⟩
      have h₄ := hT.run e h₂ h₃
      have h₅ := lt_of_le_of_ne (hT.neg e h₂).1 (Ne.symm h₃)
      have h₆ := single_le_sum (f := fun v => (k v : ℤ)) (fun _ _ => Int.natCast_nonneg _) hv
      omega
    exact_mod_cast card_le_card this
  have cardT : (T.card : ℝ) ≤ 3 * n * (n / (r : ℝ) ^ 5) := by
    have h₁ := incident_sum (A := A) T (fun _ => (1 : ℝ)) (fun _ => zero_le_one) degT
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h₁
    rw [sum_congr rfl fun e _ => congrArg (Nat.cast : ℕ → ℝ) (hg.three e), sum_const,
      nsmul_eq_mul, Nat.cast_ofNat] at h₁
    have h₂ : Fintype.card V * ρ = 3 * Fintype.card E := by
      have := hg.three.sum_stars (fun _ => (1 : ℕ))
      simpa [starSum, hg.reg _] using this
    have h₃ : (Fintype.card V : ℝ) ≤ 9 * n := by
      have h₄ : Fintype.card V * ρ ≤ 9 * n * ρ := by
        have h₅ := hg.size_hi
        have h₆ := Nat.mul_le_mul_left (3 * n) hg.degree_lo
        nlinarith
      exact_mod_cast Nat.le_of_mul_le_mul_right h₄ hρ0
    have h₇ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (n : ℝ) / (r : ℝ) ^ 5 by positivity)
    have h₈ := h₁.trans h₇
    have h₉ : (n : ℝ) / (r : ℝ) ^ 5 * (9 * n) = 3 * (3 * n * (n / (r : ℝ) ^ 5)) := by ring
    rw [h₉] at h₈
    linarith
  have βT : ∑ e ∈ T, |cellSum A β e| ≤ 300 * Y / (r : ℝ) ^ 5 := by
    have q0 : (0 : ℝ) < q := by linarith
    have h₁ : (q : ℝ) * ∑ e ∈ T, |cellSum A β e| ≤
        n / (r : ℝ) ^ 5 * (3 * S) + T.card * (w / ρ * S) := by
      rw [mul_sum]
      refine (sum_le_sum fun e _ => cell_le hg hρ0 β e).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← absStar_sum hg β]
      exact add_le_add_left (incident_sum T _ (absStar_nonneg β) degT) _
    have h₂ : (T.card : ℝ) * (w / ρ * S) ≤ 27 * (n / (r : ℝ) ^ 5) * S := by
      calc
        _ ≤ 3 * n * (n / (r : ℝ) ^ 5) * (3 / ρ * S) := by gcongr
        _ = (n / ρ) * (9 * (n / (r : ℝ) ^ 5) * S) := by ring
        _ ≤ 3 * (9 * (n / (r : ℝ) ^ 5) * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by linarith)]
          exact hnρ
        _ = _ := by ring
    have h₃ : (q : ℝ) * ∑ e ∈ T, |cellSum A β e| ≤ q * (300 * Y / (r : ℝ) ^ 5) := by
      calc
        _ ≤ 30 * (n / (r : ℝ) ^ 5) * S := by linarith
        _ ≤ 30 * (4 * q / (r : ℝ) ^ 5) * (2 * Y) := by gcongr
        _ = q * (240 * Y / (r : ℝ) ^ 5) := by ring
        _ ≤ _ := by gcongr; norm_num
    exact le_of_mul_le_mul_left h₃ q0
  have uT : ∑ e ∈ T, ∑ x ∈ A e, u x ≤ 45 * Y / (r : ℝ) ^ 5 := by
    refine (incident_sum T u u0 degT).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right usum (by positivity)
  -- cells outside the active set
  let O := univ \ D
  have cardO : (O.card : ℝ) ≤ (r : ℝ) ^ 48 := by exact_mod_cast reserved_few hs hg hc
  have big : (r : ℝ) ^ 1000 ≤ n := by exact_mod_cast hs.lower
  have tiny : (r : ℝ) ^ 48 * 1000 ≤ n / (r : ℝ) ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (r : ℝ) ^ 48 * r * (r : ℝ) ^ 5 := by gcongr
      _ = (r : ℝ) ^ 54 := by ring
      _ ≤ (r : ℝ) ^ 1000 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ n := big
  have βO : ∑ e ∈ O, |cellSum A β e| ≤ Y / (r : ℝ) ^ 5 := by
    have h₁ (e : E) : |cellSum A β e| ≤ 48 * Y / n := by
      have h₂ := cell_le hg hρ0 β e
      have h₃ : (∑ v ∈ A e, absStar A β v) ≤ 3 * S := by
        refine (sum_le_sum fun v _ => absStar_le β v).trans_eq ?_
        rw [sum_const, hg.three e, nsmul_eq_mul, Nat.cast_ofNat]
      have h₄ : (w : ℝ) / ρ * S ≤ 3 * S := by
        refine mul_le_mul_of_nonneg_right ?_ S0
        rw [div_le_iff₀ (by linarith)]
        linarith
      rw [le_div_iff₀ n0]
      have h₅ := mul_le_mul_of_nonneg_right hnq (abs_nonneg (cellSum A β e))
      linarith
    calc
      _ ≤ ∑ _e ∈ O, 48 * Y / n := sum_le_sum fun e _ => h₁ e
      _ = O.card * (48 * Y / n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) ^ 48 * (48 * Y / n) := by gcongr
      _ = ((r : ℝ) ^ 48 * 48) * (Y / n) := by ring
      _ ≤ (n / (r : ℝ) ^ 5) * (Y / n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ (r : ℝ) ^ 48 := by positivity
        linarith
      _ = _ := by field_simp
  have uO : ∑ e ∈ O, ∑ x ∈ A e, u x ≤ Y / (r : ℝ) ^ 5 := by
    have h₁ := incident_sum (A := A) O u u0 (B := (r : ℝ) ^ 48) (fun v =>
      le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) cardO)
    refine h₁.trans ?_
    have h₂ : (∑ x, u x) ≤ 45 * Y / n := by
      rw [le_div_iff₀ n0, mul_comm]
      exact usum
    calc
      _ ≤ (r : ℝ) ^ 48 * (45 * Y / n) := by gcongr
      _ = ((r : ℝ) ^ 48 * 45) * (Y / n) := by ring
      _ ≤ (n / (r : ℝ) ^ 5) * (Y / n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ (r : ℝ) ^ 48 := by positivity
        linarith
      _ = _ := by field_simp
  have constO : (O.card : ℝ) * ((r : ℝ) ^ 120 + 3 * (r : ℝ) ^ 60) ≤ Y / (r : ℝ) ^ 4 := by
    have h₁ : (r : ℝ) ^ 48 * ((r : ℝ) ^ 120 + 3 * (r : ℝ) ^ 60) ≤ (r : ℝ) ^ 169 := by
      have h₂ : (r : ℝ) ^ 60 ≤ (r : ℝ) ^ 120 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        _ ≤ (r : ℝ) ^ 48 * (4 * (r : ℝ) ^ 120) := by gcongr; linarith
        _ = 4 * (r : ℝ) ^ 168 := by ring
        _ ≤ r * (r : ℝ) ^ 168 := by gcongr; linarith
        _ = _ := by ring
    rw [le_div_iff₀ (by positivity)]
    have h₃ : (r : ℝ) ^ 169 * (r : ℝ) ^ 4 * (r : ℝ) ^ 12 ≤ Y * (r : ℝ) ^ 12 := by
      calc
        _ = (r : ℝ) ^ 185 := by ring
        _ ≤ (r : ℝ) ^ 1000 := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ n := big
        _ ≤ _ := hroom.le
    have h₄ := le_of_mul_le_mul_right h₃ (by positivity)
    refine le_trans ?_ h₄
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right cardO (by positivity)).trans h₁
  have totalerr : (3 * ρ / w : ℝ) * J - ∑ e, (g e : ℝ) ≤ Y / (r : ℝ) ^ 4 := by
    have h₁ := hT.total
    rw [abs_sub_comm] at h₁
    have h₂ := (mul_le_mul_of_nonneg_right (le_abs_self ((3 * ρ / w : ℝ) * J - ∑ e, (g e : ℝ)))
      (show 0 ≤ (r : ℝ) ^ 16 by positivity)).trans h₁
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := (r : ℝ) ^ 12) ?_ (by positivity)
    calc
      _ = ((3 * ρ / w : ℝ) * J - ∑ e, (g e : ℝ)) * (r : ℝ) ^ 16 := by ring
      _ ≤ n := h₂
      _ ≤ _ := hroom.le
  -- comparison cell by cell
  let ex (e : E) : ℝ := |cellSum A β e| + ∑ x ∈ A e, u x
  have ex0 (e : E) : 0 ≤ ex e := add_nonneg (abs_nonneg _) (sum_nonneg fun x _ => u0 x)
  have cells (e : E) : (g e : ℝ) - cellSum A b e ≤ (if e ∈ G then -cellSum A b e else 0) +
      (if e ∈ D \ G then pl e else 0) + (if e ∈ T then ex e else 0) +
      if e ∈ O then ((r : ℝ) ^ 120 + 3 * (r : ℝ) ^ 60 + ex e) else 0 := by
    have exT : 0 ≤ (if e ∈ T then ex e else 0) := by split_ifs <;> simp [ex0]
    by_cases heG : e ∈ G
    · have hz : g e = 0 := by
        have := hT.pos e (hj e heG).ge
        rw [hj e heG] at this
        omega
      have h₁ : e ∉ D \ G := fun h => (mem_sdiff.mp h).2 heG
      have h₂ : e ∉ O := fun h => (mem_sdiff.mp h).2 (hG heG)
      simp only [heG, h₁, h₂, if_true, if_false, hz, Int.cast_zero]
      linarith
    · by_cases heD : e ∈ D
      · have h₁ : e ∈ D \ G := mem_sdiff.mpr ⟨heD, heG⟩
        have h₂ : e ∉ O := fun h => (mem_sdiff.mp h).2 heD
        simp only [heG, h₁, h₂, if_true, if_false, zero_add, add_zero]
        have h₃ := le_max_left ((j e : ℝ) - cellSum A b e) 0
        change _ ≤ pl e at h₃
        by_cases heT : e ∈ T
        · rw [if_pos heT]
          obtain ⟨_, h₄, h₅⟩ := mem_filter.mp heT
          have h₆ : (g e : ℝ) ≤ -∑ v ∈ A e, (k v : ℝ) := by exact_mod_cast hT.run e h₄ h₅
          have h₇ := below e
          have h₈ := pl0 e
          simp only [ex]
          linarith
        · rw [if_neg heT, add_zero]
          have h₄ : g e ≤ j e := by
            rcases le_or_gt 0 (j e) with h | h
            · exact (hT.pos e h).2
            · have : g e = j e := by
                by_contra hne
                exact heT (mem_filter.mpr ⟨mem_univ _, h, hne⟩)
              exact this.le
          have h₅ : (g e : ℝ) ≤ j e := by exact_mod_cast h₄
          linarith
      · have h₁ : e ∉ D \ G := fun h => heD (mem_sdiff.mp h).1
        have h₂ : e ∈ O := mem_sdiff.mpr ⟨mem_univ _, heD⟩
        simp only [heG, h₁, h₂, if_true, if_false, zero_add]
        have h₃ : (g e : ℝ) ≤ (r : ℝ) ^ 120 := by
          exact_mod_cast (le_abs_self _).trans (hT.bounded e)
        have h₄ := below e
        have h₅ : ∑ x ∈ A e, (k x : ℝ) ≤ 3 * (r : ℝ) ^ 60 := by
          refine (sum_le_sum (g := fun _ => (r : ℝ) ^ 60) fun x _ => by
            exact_mod_cast hT.short x).trans_eq ?_
          rw [sum_const, hg.three e, nsmul_eq_mul, Nat.cast_ofNat]
        simp only [ex]
        linarith
  have main := sum_le_sum fun e (_ : e ∈ (univ : Finset E)) => cells e
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_filter,
    filter_mem_eq_of_subset (subset_univ _), sum_const, nsmul_eq_mul] at main
  rw [potential_total hg b] at main
  simp only [ex, sum_add_distrib] at main
  have e₁ : (O.card : ℝ) * (r : ℝ) ^ 120 + O.card * (3 * (r : ℝ) ^ 60) =
      O.card * ((r : ℝ) ^ 120 + 3 * (r : ℝ) ^ 60) := by ring
  have final : 2 * (Y / (r : ℝ) ^ 4) + 347 * (Y / (r : ℝ) ^ 5) ≤
      1 / (2 * (r : ℝ) ^ 3) * Y := by
    have h₁ : Y / (r : ℝ) ^ 4 ≤ Y / (r : ℝ) ^ 3 / 1000 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left Y0 (by positivity) ?_
      calc
        _ ≤ (r : ℝ) ^ 3 * r := by gcongr
        _ = _ := by ring
    have h₂ : Y / (r : ℝ) ^ 5 ≤ Y / (r : ℝ) ^ 4 / 1000 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left Y0 (by positivity) ?_
      calc
        _ ≤ (r : ℝ) ^ 4 * r := by gcongr
        _ = _ := by ring
    have h₃ : 1 / (2 * (r : ℝ) ^ 3) * Y = Y / (r : ℝ) ^ 3 / 2 := by field_simp
    have h₄ : 0 ≤ Y / (r : ℝ) ^ 3 := by positivity
    rw [h₃]
    linarith
  have e₂ : 300 * Y / (r : ℝ) ^ 5 = 300 * (Y / (r : ℝ) ^ 5) := by ring
  have e₃ : 45 * Y / (r : ℝ) ^ 5 = 45 * (Y / (r : ℝ) ^ 5) := by ring
  rw [e₂] at βT
  rw [e₃] at uT
  linarith

end Splitting

end
