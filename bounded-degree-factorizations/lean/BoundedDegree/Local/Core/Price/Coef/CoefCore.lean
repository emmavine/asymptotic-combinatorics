module

public import BoundedDegree.Local.Core.Price.Coef.Final

@[expose] public section

/-!
# `CoefCore`
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open scoped Real Classical Topology

noncomputable section

variable {N L Δ j a n : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}

/-- The shape counting factor. -/
def Kf (L : ℕ) : ℝ := ∑ n ∈ range (L + 3), (Fintype.card (TT L) : ℝ) ^ n * Pn n

lemma Pn_nn (n : ℕ) : 0 ≤ Pn n := by unfold Pn; positivity

lemma Kf_nn (L : ℕ) : 0 ≤ Kf L :=
  sum_nonneg fun n _ => mul_nonneg (by positivity) (Pn_nn n)

lemma Kf_le (L n : ℕ) (hn : n ≤ L + 2) : (Fintype.card (TT L) : ℝ) ^ n * Pn n ≤ Kf L :=
  single_le_sum (f := fun n => (Fintype.card (TT L) : ℝ) ^ n * Pn n)
    (fun n _ => mul_nonneg (by positivity) (Pn_nn n)) (mem_range.2 (by omega))

variable (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) (hjN : j ≤ N)

include b x1 hx hjN

lemma j_pos : 0 < j := by
  have h1 := b.a1; have h2 := b.aj
  omega

lemma Af_diff {l : Fin N → ℕ} (hl : Adm S a l) (q n : ℕ) (q0 : 0 < q) (hn : n ≤ L + 1) :
    ‖Af (sys G S j a b x1 hx (fB hl) L) (c1 G S j a (mV S j a x (dB G S j a l))) n q
        - Af (sys G S j a b x1 hx f0 L) (c1 G S j a (mV S j a x (d0 S j a))) n q‖
      ≤ K0 L Δ * Kf L * (∑ w, dlt G S a j l w) / j := by
  have jp := j_pos b x1 hx hjN
  have jr : (0 : ℝ) < j := b.j0
  have dn : ∀ w, 0 ≤ dlt G S a j l w := fun w => dlt_nn (G := G) (j := j) hl w
  have Sd : 0 ≤ ∑ w, dlt G S a j l w := sum_nonneg fun w _ => dn w
  have zero : ∀ (s0 : Sys N (Al N L)) (m0 : Fin N → ℂ), q < n → Af s0 (c1 G S j a m0) n q = 0 := by
    intro s0 m0 hqn
    unfold Af
    refine sum_eq_zero fun f _ => ?_
    split_ifs with h
    · rw [prod_c_zero univ m0 f (by rw [h, card_univ, Fintype.card_fin]; exact hqn), zero_mul]
    · rfl
  by_cases hnq : n ≤ q
  swap
  · rw [zero _ _ (by omega), zero _ _ (by omega), sub_zero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (K0_nn L Δ) (Kf_nn L)) Sd) jr.le
  have links : ∀ (s0 : Sys N (Al N L)) (m0 : Fin N → ℂ),
      Af s0 (c1 G S j a m0) n q = ∑ τ : Fin n → TT L, ∑ g : Fin n × Fin 2 → Fin N,
        if ∑ k, tk (τ k) = q then (∏ k, cf G S j m0 (itm τ g k))
          * cum (Cum.Mf s0.Mm fun k => Sum.inl (itm τ g k)) univ else 0 := by
    intro s0 m0
    unfold Af
    rw [sum_links]
    · refine sum_congr rfl fun τ _ => sum_congr rfl fun g _ => ?_
      simp only [c1_inl]
      rfl
    · rintro f ⟨i, v, h⟩
      split_ifs
      swap
      · rfl
      rw [prod_eq_zero (mem_univ i) (by rw [h, c1_inr]), zero_mul]
  rw [links, links, ← sum_sub_distrib]
  have step : ∀ τ : Fin n → TT L, ‖(∑ g : Fin n × Fin 2 → Fin N,
        if ∑ k, tk (τ k) = q then (∏ k, cf G S j (mV S j a x (dB G S j a l)) (itm τ g k))
          * cum (Cum.Mf (sys G S j a b x1 hx (fB hl) L).Mm fun k => Sum.inl (itm τ g k)) univ else 0)
      - ∑ g : Fin n × Fin 2 → Fin N,
        if ∑ k, tk (τ k) = q then (∏ k, cf G S j (mV S j a x (d0 S j a)) (itm τ g k))
          * cum (Cum.Mf (sys G S j a b x1 hx f0 L).Mm fun k => Sum.inl (itm τ g k)) univ else 0‖
      ≤ K0 L Δ * (Pn n * (∑ w, dlt G S a j l w) / j) := by
    intro τ
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun g _ => free_term b x1 hx hl τ g hn q q0).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (K0_nn L Δ)
    rw [← sum_mul, sum_comm, sum_mul]
    have e : Pn n * (∑ w, dlt G S a j l w) / j = ∑ w, dlt G S a j l w * (Pn n / j) := by
      rw [← sum_mul]; ring
    rw [e]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (dn w)
    exact count_step b.reg jp hjN _ w q hnq q0
  refine (norm_sum_le _ _).trans ((sum_le_sum fun τ _ => step τ).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have h := Kf_le L n (by omega)
  have e : (Fintype.card (TT L) : ℝ) ^ n * (K0 L Δ * (Pn n * (∑ w, dlt G S a j l w) / j))
      = K0 L Δ * ((Fintype.card (TT L) : ℝ) ^ n * Pn n) * (∑ w, dlt G S a j l w) / j := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (K0_nn L Δ)) Sd) jr.le

lemma Bf_bound {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d) (u : Fin N) (q n : ℕ) (q0 : 0 < q)
    (hn : n ≤ L + 2) :
    ‖Bf (sys G S j a b x1 hx hd L) (c1 G S j a (mV S j a x d)) u n q‖
      ≤ (L + 2) * (Cc L Δ ^ (L + 2) * cB (AQ L Δ) (L + 2) * Kf L) / j := by
  have jp := j_pos b x1 hx hjN
  have jr : (0 : ℝ) < j := b.j0
  have C0 : 0 ≤ Cc L Δ := le_trans zero_le_one (Cc_one L Δ)
  have B0 : 0 ≤ cB (AQ L Δ) (L + 2) :=
    le_trans zero_le_one (one_le_cB (le_trans zero_le_one (AQ_one L Δ)) _)
  set K : ℝ := Cc L Δ ^ (L + 2) * cB (AQ L Δ) (L + 2) with hK
  have K0' : 0 ≤ K := mul_nonneg (pow_nonneg C0 _) B0
  have rhs : 0 ≤ (L + 2) * (K * Kf L) / j :=
    div_nonneg (mul_nonneg (by positivity) (mul_nonneg K0' (Kf_nn L))) jr.le
  rcases n with _ | n
  · simp only [Bf, univ_eq_empty (α := Fin 0), sum_empty, sum_const_zero, norm_zero]
    exact rhs
  unfold Bf
  rw [sum_comm]
  have one : ∀ i0 : Fin (n + 1), ‖∑ f : Fin (n + 1) → Al N L,
        if f i0 = Sum.inr u ∧ ∑ i ∈ univ.erase i0, Kd (f i) = q
          then (∏ i ∈ univ.erase i0, c1 G S j a (mV S j a x d) (f i))
            * cum (Cum.Mf (sys G S j a b x1 hx hd L).Mm f) univ else 0‖
      ≤ K * Kf L / j := by
    intro i0
    set F : Al N L → (Fin n → Al N L) → ℂ := fun y h =>
      if y = Sum.inr u ∧ ∑ k, Kd (h k) = q
        then (∏ k, c1 G S j a (mV S j a x d) (h k))
          * cum (Cum.Mf (sys G S j a b x1 hx hd L).Mm (i0.insertNth (α := fun _ => Al N L) y h)) univ
        else 0 with hF
    have e1 : (∑ f : Fin (n + 1) → Al N L,
        if f i0 = Sum.inr u ∧ ∑ i ∈ univ.erase i0, Kd (f i) = q
          then (∏ i ∈ univ.erase i0, c1 G S j a (mV S j a x d) (f i))
            * cum (Cum.Mf (sys G S j a b x1 hx hd L).Mm f) univ else 0)
        = ∑ h : Fin n → Al N L, F (Sum.inr u) h := by
      rw [← (Fin.insertNthEquiv (fun _ => Al N L) i0).sum_comp, Fintype.sum_prod_type]
      rw [sum_eq_single (Sum.inr u : Al N L)]
      · refine sum_congr rfl fun h _ => ?_
        simp only [hF, Fin.insertNthEquiv_apply, prod_erase_succAbove, sum_erase_succAbove,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      · intro y _ hy
        refine sum_eq_zero fun h _ => ?_
        rw [if_neg]
        rintro ⟨h1, -⟩
        simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same] at h1
        exact hy h1
      · simp
    rw [e1]
    by_cases hnq : n ≤ q
    swap
    · rw [sum_eq_zero, norm_zero]
      · exact div_nonneg (mul_nonneg K0' (Kf_nn L)) jr.le
      intro h _
      simp only [hF]
      split_ifs with h1
      · rw [prod_c_zero univ (mV S j a x d) h (by rw [h1.2, card_univ, Fintype.card_fin]; omega),
          zero_mul]
      · rfl
    rw [sum_links]
    swap
    · rintro h ⟨i, v, hv⟩
      simp only [hF]
      split_ifs
      swap
      · rfl
      rw [prod_eq_zero (mem_univ i) (by rw [hv, c1_inr]), zero_mul]
    have step : ∀ τ : Fin n → TT L, ‖∑ g : Fin n × Fin 2 → Fin N,
          F (Sum.inr u) fun k => Sum.inl (itm τ g k)‖ ≤ K * (Pn n / j) := by
      intro τ
      refine (norm_sum_le _ _).trans ?_
      have t : ∀ g : Fin n × Fin 2 → Fin N, ‖F (Sum.inr u) fun k => Sum.inl (itm τ g k)‖
          ≤ K * ((if Cd j g (if q = n then n else n + 1) u then lw G j (fun i => (τ i).1) g else 0)
            * (1 / (j : ℝ)) ^ (q - n)) := by
        intro g
        have h := mark_term b x1 hx hd τ g i0 u (by omega) q
        dsimp only at h
        simp only [hF, c1_inl, true_and]
        exact h
      refine (sum_le_sum fun g _ => t g).trans ?_
      rw [← mul_sum, ← sum_mul]
      exact mul_le_mul_of_nonneg_left (count_step b.reg jp hjN _ u q hnq q0) K0'
    refine (norm_sum_le _ _).trans ((sum_le_sum fun τ _ => step τ).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have h := Kf_le L n (by omega)
    have e : (Fintype.card (TT L) : ℝ) ^ n * (K * (Pn n / j))
        = K * ((Fintype.card (TT L) : ℝ) ^ n * Pn n) / j := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h K0') jr.le
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i0 _ => one i0).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n + 1 : ℕ) : ℝ) ≤ L + 2 := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right this
    (div_nonneg (mul_nonneg K0' (Kf_nn L)) jr.le)).trans_eq (by ring)

omit b x1 hx hjN in
lemma sum_div_fact (T : ℕ → ℂ) (m : ℕ) (B : ℝ) (B0 : 0 ≤ B) (h : ∀ n < m, ‖T n‖ ≤ B) :
    ‖∑ n ∈ range m, T n / n.factorial‖ ≤ m * B := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ range m, ‖T n / (n.factorial : ℂ)‖ ≤ B := by
    intro n hn
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))).trans (h n (mem_range.1 hn))
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- The constant. -/
def CC (L Δ : ℕ) : ℝ :=
  L * (L + 2) * (K0 L Δ * Kf L + (L + 2) * (Cc L Δ ^ (L + 2) * cB (AQ L Δ) (L + 2) * Kf L))

omit b x1 hx hjN in
theorem coefCore (L Δ : ℕ) : BoundedDegree.Local.Core.Price.CoefCore L Δ := by
  have P0 : 0 ≤ KZones.PS Δ := le_trans zero_le_one (KZones.one_le_PS Δ)
  have E00 := E0_nonneg Δ
  have PE := mul_nonneg P0 E00
  set e1 : ℝ := 1 / (2 * (KZones.PS Δ * E0 Δ + 1)) with he1
  have e10 : 0 < e1 := by positivity
  have C0 : 0 ≤ Cc L Δ := le_trans zero_le_one (Cc_one L Δ)
  have B0 : 0 ≤ cB (AQ L Δ) (L + 2) :=
    le_trans zero_le_one (one_le_cB (le_trans zero_le_one (AQ_one L Δ)) _)
  set X : ℝ := K0 L Δ * Kf L with hX
  set Y : ℝ := (L + 2) * (Cc L Δ ^ (L + 2) * cB (AQ L Δ) (L + 2) * Kf L) with hY
  have X0 : 0 ≤ X := mul_nonneg (K0_nn L Δ) (Kf_nn L)
  have Y0 : 0 ≤ Y := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg C0 _) B0) (Kf_nn L))
  have CC0 : 0 ≤ CC L Δ := by
    unfold CC
    rw [← hX, ← hY]
    exact mul_nonneg (by positivity) (add_nonneg X0 Y0)
  refine ⟨min e1 1, lt_min e10 one_pos, fun c0 _ hc => ⟨CC L Δ, CC0, ?_⟩⟩
  simp only [le_min_iff] at hc
  obtain ⟨h4, h6⟩ := hc
  obtain ⟨Nb, hNb⟩ := bN_large (max (4 * Δ + 4) (2 ^ 200))
  have rb : ∀ᶠ j : ℕ in atTop, 2 * ((j:ℝ) ^ (1 - 6 * rho0)) ≤ j := by
    have ev := ev_le 2 (c := 6 * rho0) (ε := 1) (by norm_num [rho0]) one_pos
    refine (ev.and (eventually_ge_atTop 1)).mono fun j hj => ?_
    have j0 : (0:ℝ) < j := by exact_mod_cast hj.2
    have e : (j:ℝ) ^ (1 - 6 * rho0) = (j:ℝ) ^ (-(6 * rho0)) * j := by
      conv_rhs => arg 2; rw [← Real.rpow_one (j:ℝ)]
      rw [← Real.rpow_add j0]; congr 1; ring
    have := mul_le_mul_of_nonneg_right hj.1 j0.le
    rw [e]; linarith
  obtain ⟨J1, hJ1⟩ := eventually_atTop.1 rb
  obtain ⟨Nr, hNr⟩ := bN_large J1
  refine ⟨max Nb Nr, fun N hN j a hr G hG S hcl x hx => ?_⟩
  have hbj := hr.1
  have hjN : j ≤ N := le_trans hr.2.1 (Nat.sub_le _ _)
  have ha1 := hr.2.2.1
  have haΔ := hr.2.2.2.1
  have hj4 : 4 * Δ + 4 ≤ j := by
    have h := hNb N (le_trans (le_max_left _ _) hN) j hbj
    have : ((4 * Δ + 4 : ℕ) : ℝ) ≤ j := by
      push_cast
      exact le_trans (le_max_left _ _) h
    exact_mod_cast this
  have rbj := hJ1 j (by exact_mod_cast hNr N (le_trans (le_max_right _ _) hN) j hbj)
  have base : Base Δ G S j a :=
    { a1 := ha1
      aΔ := haΔ
      aj := by omega
      Δj := by omega
      reg := (mem_filter.1 hG).2
      r2 := fun v hv => by
        have h1 := hcl.deg v hv
        have : (2:ℝ) * rdeg G S v ≤ j := by linarith
        exact_mod_cast this }
  have jr : (0 : ℝ) < j := base.j0
  have x1 : |x| ≤ 1 := hx.trans h6
  have hxs : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (KZones.PS Δ * E0 Δ + 1))).1 (hx.trans h4)
    have := abs_nonneg x
    nlinarith
  have fac : ∀ (z : ℂ) (q : ℕ), ‖(q.factorial : ℂ) * z‖ / (q.factorial : ℝ) = ‖z‖ := by
    intro z q
    have : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
    rw [norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ this]
  constructor
  · intro l hl
    have Sd : 0 ≤ ∑ v, dlt G S a j l v := sum_nonneg fun w _ => dlt_nn (G := G) (j := j) hl w
    set Sd' : ℝ := ∑ v, dlt G S a j l v with hSd
    have term : ∀ n ∈ range L, ‖iteratedDeriv (n + 1) (fun t => log (Hc G S j a x (dB G S j a l) t 0)) 0
            - iteratedDeriv (n + 1) (fun t => log (Hc G S j a x (d0 S j a) t 0)) 0‖
              / ((n + 1).factorial : ℝ) ≤ (L + 2) * (X * Sd' / j) := by
      intro m hm
      rw [mem_range] at hm
      rw [coef_free base x1 hxs (fB hl) (L := L) (by omega) (m + 1) (by omega),
        coef_free base x1 hxs f0 (L := L) (by omega) (m + 1) (by omega),
        ← mul_sub, fac, ← sum_sub_distrib]
      simp only [← sub_div]
      have B1 : 0 ≤ X * Sd' / j := div_nonneg (mul_nonneg X0 Sd) jr.le
      refine (sum_div_fact _ _ _ B1 fun n hn => ?_).trans ?_
      · exact Af_diff base x1 hxs hjN hl (m + 1) n (by omega) (by omega)
      · refine mul_le_mul_of_nonneg_right ?_ B1
        exact_mod_cast (show m + 1 + 1 ≤ L + 2 by omega)
    refine (sum_le_sum term).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have e : (L : ℝ) * ((L + 2) * (X * Sd' / j)) = L * (L + 2) * X * Sd' / j := by ring
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Sd) jr.le
    unfold CC
    rw [← hX, ← hY]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Y0) (by positivity)
  · intro d hd u
    have term : ∀ n ∈ range L, ‖iteratedDeriv (n + 1) (fun t =>
            deriv (fun s : ℂ => Hc G S j a x d t (Pi.single u s)) 0 / Hc G S j a x d t 0) 0‖
              / ((n + 1).factorial : ℝ) ≤ (L + 2) * (Y / j) := by
      intro m hm
      rw [mem_range] at hm
      rw [coef_mark base x1 hxs hd (L := L) (by omega) u (m + 1) (by omega), fac]
      have B1 : 0 ≤ Y / j := div_nonneg Y0 jr.le
      refine (sum_div_fact _ _ _ B1 fun n hn => ?_).trans ?_
      · refine (Bf_bound base x1 hxs hjN hd u (m + 1) n (by omega) (by omega)).trans_eq ?_
        rw [hY]
      · refine mul_le_mul_of_nonneg_right ?_ B1
        have : m + 1 + 2 ≤ L + 2 := by omega
        exact_mod_cast this
    refine (sum_le_sum term).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have e : (L : ℝ) * ((L + 2) * (Y / j)) = L * (L + 2) * Y / j := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ jr.le
    unfold CC
    rw [← hX, ← hY]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left X0) (by positivity)

end

end BoundedDegree.Local.Core.Coef
