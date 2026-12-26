module

public import SpectreKN.Round
public import Spectre.Heavy.Main

/-!
# The heavy triples

The levels of `Spectre/Heavy/` are reused with `n = N`. Only the exponential moment changes: an edge gives two
ordered pairs, which are separated by the orientation `v < w` or `w < v`; hence the factor `1 / 2`.
-/

@[expose] public section


namespace SpectreKN

open Finset Equiv DiscrepancyKN Sequential OneFactorizations
open Spectre (along)
open Spectre.Heavy
open scoped Classical

variable {N T : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G] {d : ℕ}

/-- One matching, one orientation of the edges. -/
theorem oriented (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (even : Even N) {W : Fin N → Fin N → ℝ}
    (W0 : ∀ u v, 0 ≤ W u v) {Y : Finset (Fin N)} (hY : 4 * Y.card ≤ N) (supp : ∀ u ∉ Y, ∀ v, W u v = 0)
    (o : Fin N → Fin N → Prop) [DecidableRel o] (irr : ∀ a, ¬o a a) (asym : ∀ a b, o a b → ¬o b a) :
    av G univ (fun σ => Real.exp (∑ u, if o u (σ u) then W u (σ u) else 0)) ≤
      Real.exp (4 / N * ∑ u, ∑ v, (Real.exp (W u v) - 1)) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have cu : (univ : Finset (Fin N)).card = N := by rw [card_univ, Fintype.card_fin]
  set g : Fin N × Fin N → ℝ := fun p => Real.exp (W p.1 p.2) - 1 with hg
  have g0 : ∀ p, 0 ≤ g p := fun p => by
    simp only [hg]; linarith [Real.add_one_le_exp (W p.1 p.2), W0 p.1 p.2]
  set P := (Y ×ˢ (univ : Finset (Fin N))).filter fun p => o p.1 p.2 with hP
  have expand : ∀ σ : Perm (Fin N), Real.exp (∑ u, if o u (σ u) then W u (σ u) else 0) =
      ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * (if ∀ p ∈ S, σ p.1 = p.2 then 1 else 0) := by
    intro σ
    have e1 : ∏ p ∈ P, (1 + if σ p.1 = p.2 then g p else 0) =
        Real.exp (∑ u, if o u (σ u) then W u (σ u) else 0) := by
      have inner : ∀ u ∈ Y, (∏ v, if o u v then 1 + (if σ u = v then g (u, v) else 0) else 1) =
          Real.exp (if o u (σ u) then W u (σ u) else 0) := by
        intro u _
        rw [prod_eq_single (σ u)]
        · rw [if_pos rfl]
          split_ifs
          · simp only [hg]; ring
          · rw [Real.exp_zero]
        · intro v _ ne
          rw [if_neg (Ne.symm ne), add_zero, ite_self]
        · exact fun h => absurd (mem_univ _) h
      rw [hP, prod_filter, prod_product, prod_congr rfl inner, ← Real.exp_sum]
      congr 1
      refine sum_subset (subset_univ Y) fun u _ hu => ?_
      rw [supp u hu, ite_self]
    rw [← e1, prod_one_add]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with q
    · rw [mul_one]; exact prod_congr rfl fun p hp => if_pos (q p hp)
    · rw [mul_zero]
      simp only [not_forall] at q
      obtain ⟨p, hp, ne⟩ := q
      exact prod_eq_zero hp (if_neg ne)
  have each : ∀ S ∈ P.powerset, av G univ (fun σ => if ∀ p ∈ S, σ p.1 = p.2 then 1 else 0) ≤
      (4 / N : ℝ) ^ S.card := by
    intro S hS
    rw [mem_powerset] at hS
    by_cases col : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q
    swap
    · have z : ∀ σ : Perm (Fin N), ¬∀ p ∈ S, σ p.1 = p.2 := by
        intro σ h
        refine col fun p hp q hq e => Prod.ext e ?_
        rw [← h p hp, ← h q hq, e]
      unfold av
      rw [sum_eq_zero fun σ _ => if_neg (z σ), zero_div]
      positivity
    have size : S.card ≤ Y.card := by
      refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq e => col p hp q hq e
      exact (mem_product.1 (mem_filter.1 (hS hp)).1).1
    refine spread_round D hN hd S.card S univ rfl (cu.symm ▸ even) (by rw [cu]; omega) (fun p hp e => ?_)
      fun p hp q hq e => ?_
    · exact irr p.2 (e ▸ (mem_filter.1 (hS hp)).2)
    · rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
      · exact Prod.ext a b
      · exact absurd (a ▸ b ▸ (mem_filter.1 (hS hq)).2 : o p.2 p.1) (asym _ _ (mem_filter.1 (hS hp)).2)
  have lin : av G univ (fun σ => Real.exp (∑ u, if o u (σ u) then W u (σ u) else 0)) =
      ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * av G univ (fun σ => if ∀ p ∈ S, σ p.1 = p.2 then 1 else 0) := by
    unfold av
    rw [sum_congr rfl fun σ _ => expand σ, sum_comm, sum_div]
    exact sum_congr rfl fun S _ => by rw [← mul_sum, mul_div_assoc]
  rw [lin]
  refine (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (each S hS) (prod_nonneg fun p _ => g0 p)).trans ?_
  have e2 : ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * (4 / N : ℝ) ^ S.card = ∏ p ∈ P, (1 + 4 / N * g p) := by
    rw [prod_one_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, mul_comm]
  rw [e2]
  have le : ∏ p ∈ P, (1 + 4 / (N : ℝ) * g p) ≤ ∏ p ∈ P, Real.exp (4 / N * g p) := by
    refine prod_le_prod₀ (fun p _ => ?_) fun p _ => ?_
    · have := g0 p; positivity
    · rw [add_comm]; exact Real.add_one_le_exp _
  refine le.trans ?_
  rw [← Real.exp_sum, ← mul_sum]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Fintype.sum_prod_type' (f := fun u v => Real.exp (W u v) - 1)]
  exact sum_le_univ_sum_of_nonneg fun p => g0 p

/-- One matching: both orientations. -/
theorem half_moment (D : Graph G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (even : Even N) {W : Fin N → Fin N → ℝ}
    (W0 : ∀ u v, 0 ≤ W u v) {Y : Finset (Fin N)} (hY : 4 * Y.card ≤ N) (supp : ∀ u ∉ Y, ∀ v, W u v = 0) :
    av G univ (fun σ => Real.exp (along W σ / 2)) ≤ Real.exp (4 / N * ∑ u, ∑ v, (Real.exp (W u v) - 1)) := by
  have a := oriented D hN hd even W0 hY supp (fun a b => a < b) (fun a => lt_irrefl a) fun a b h => lt_asymm h
  have b := oriented D hN hd even W0 hY supp (fun a b => b < a) (fun a => lt_irrefl a) fun a b h => lt_asymm h
  set B := Real.exp (4 / N * ∑ u, ∑ v, (Real.exp (W u v) - 1)) with hB
  have pt : ∀ σ ∈ pms G univ, Real.exp (along W σ / 2) ≤
      (Real.exp (∑ u, if u < σ u then W u (σ u) else 0) +
        Real.exp (∑ u, if σ u < u then W u (σ u) else 0)) / 2 := by
    intro σ hσ
    set p := ∑ u, if u < σ u then W u (σ u) else 0 with hp
    set q := ∑ u, if σ u < u then W u (σ u) else 0 with hq
    have s : along W σ = p + q := by
      rw [hp, hq, ← sum_add_distrib]
      unfold along
      refine sum_congr rfl fun u _ => ?_
      have ne : σ u ≠ u := fun e => by
        have := ((mem_pms.1 hσ).2 u (mem_univ _)).2.2
        rw [e] at this
        exact D.loop u this
      rcases lt_or_gt_of_ne ne with h | h
      · rw [if_neg (lt_asymm h), if_pos h, zero_add]
      · rw [if_pos h, if_neg (lt_asymm h), add_zero]
    have e1 : Real.exp p = Real.exp (p / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have e2 : Real.exp q = Real.exp (q / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (along W σ / 2) = Real.exp (p / 2) * Real.exp (q / 2) := by
      rw [s, ← Real.exp_add, add_div]
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (Real.exp (p / 2) - Real.exp (q / 2))]
  unfold av at a b ⊢
  refine (div_le_div_of_nonneg_right (sum_le_sum pt) (Nat.cast_nonneg _)).trans ?_
  rw [← sum_div, sum_add_distrib, div_right_comm, add_div]
  linarith

/-- All the first rounds. -/
theorem moment (hN : 1000 ≤ N) (even : Even N) (hT : 1000 * T ≤ N) {W : ℕ → Fin N → Fin N → ℝ}
    (W0 : ∀ r u v, 0 ≤ W r u v) {Y : Finset (Fin N)} (hY : 4 * Y.card ≤ N) (supp : ∀ r, ∀ u ∉ Y, ∀ v, W r u v = 0) :
    ∑ σ : Fin T → Perm (Fin N), qW σ * Real.exp (∑ j : Fin T, along (W j) (σ j) / 2) ≤
      Real.exp (4 / N * ∑ r ∈ range T, ∑ u, ∑ v, (Real.exp (W r u v) - 1)) := by
  have t := tower (N := N) (fun j _ x => Real.exp (along (W j) x / 2)) (fun _ _ _ => (Real.exp_pos _).le)
    (fun r => Real.exp (4 / N * ∑ u, ∑ v, (Real.exp (W r u v) - 1))) (fun _ => (Real.exp_pos _).le) T
    (fun j hj τ hτ => half_moment (graphHost hτ) hN (by omega) even (W0 j) hY (supp j))
  rw [← Real.exp_sum, ← mul_sum] at t
  refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) t
  rw [Real.exp_sum]

/-- Half of the sum of the weights over the triples of the first rounds. -/
noncomputable def htot (i : ℕ) (a b c : Fin N → ℕ) (σ : Fin T → Perm (Fin N)) : ℝ :=
  ∑ j : Fin T, if h : j.val < N then (∑ v, wt i a b c ⟨j.val, h⟩ v (σ j v)) / 2 else 0

theorem E_exp_tot_le (hN : 1000 ≤ N) (even : Even N) (hT : 1000 * T ≤ N) {i : ℕ} (hi : 2 ≤ i) {a b c : Fin N → ℕ}
    (ha : Adm a) (hb : Adm b) (hc : Adm c) :
    ∑ σ : Fin T → Perm (Fin N), qW σ * Real.exp (htot i a b c σ) ≤
      Real.exp (64 * (1 + i) * (num i a + num i b + num i c)) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set W : ℕ → Fin N → Fin N → ℝ := fun r u v => if hr : r < N then wt i a b c ⟨r, hr⟩ u v else 0 with hW
  have W0 : ∀ r u v, 0 ≤ W r u v := fun r u v => by
    simp only [hW]; split_ifs
    · exact wt_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  have Wr : ∀ (r : Fin N) u v, W r.val u v = wt i a b c r u v := fun r u v => by
    simp only [hW]; rw [dif_pos r.isLt]
  have supp : ∀ r, ∀ u ∉ univ.filter (fun u => i ≤ b u), ∀ v, W r u v = 0 := by
    intro r u hu v
    simp only [hW]
    split_ifs with hr
    · exact if_neg fun h => hu (mem_filter.2 ⟨mem_univ _, h.2.1⟩)
    · rfl
  have few : 4 * (univ.filter fun u => i ≤ b u).card ≤ N := by
    have h : ((univ.filter fun u => i ≤ b u).card : ℝ) * 16 ≤ 4 * N := by
      refine le_trans ?_ hb
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun u hu => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun u _ _ => sz_nonneg _)
      have hu := (mem_filter.1 hu).2
      unfold sz
      rw [if_neg (by omega)]
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hi.trans hu)
    have h' : (univ.filter fun u => i ≤ b u).card * 16 ≤ 4 * N := by exact_mod_cast h
    omega
  have m := moment (T := T) hN even hT W0 few supp
  have e : ∀ σ : Fin T → Perm (Fin N), ∑ j : Fin T, along (W j) (σ j) / 2 = htot i a b c σ := by
    intro σ
    unfold htot along
    refine sum_congr rfl fun j _ => ?_
    have jN : j.val < N := by have := j.isLt; omega
    rw [dif_pos jN]
    congr 1
    exact sum_congr rfl fun v _ => Wr ⟨j.val, jN⟩ v (σ j v)
  simp only [e] at m
  refine m.trans (Real.exp_le_exp.2 ?_)
  have nn : ∀ r u v, 0 ≤ Real.exp (wt i a b c r u v) - 1 := fun r u v => by
    linarith [Real.add_one_le_exp (wt i a b c r u v), wt_nonneg i a b c r u v]
  have le : ∑ r ∈ range T, ∑ u, ∑ v, (Real.exp (W r u v) - 1) ≤
      ∑ r, ∑ u, ∑ v, (Real.exp (wt i a b c r u v) - 1) := by
    have e1 : ∑ r : Fin N, ∑ u, ∑ v, (Real.exp (wt i a b c r u v) - 1) =
        ∑ r ∈ range N, ∑ u, ∑ v, (Real.exp (W r u v) - 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ u, ∑ v, (Real.exp (W r u v) - 1))]
      simp only [Wr]
    rw [e1]
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun r _ _ =>
      sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    linarith [Real.add_one_le_exp (W r u v), W0 r u v]
  refine (mul_le_mul_of_nonneg_left (le.trans (sum_exp_wt_le (by omega) (by omega) ha hb hc)) (by positivity)).trans
    (le_of_eq ?_)
  field_simp
  ring

/-- The bad event of the level `i`. -/
def HBad (i I : ℕ) (σ : Fin T → Perm (Fin N)) : Prop :=
  ∃ a ∈ Fam N i I, ∃ b ∈ Fam N i I, ∃ c ∈ Fam N i I, lim i a b c < htot i a b c σ

theorem E_bad_le (hN : 1000 ≤ N) (even : Even N) (hT : 1000 * T ≤ N) {i I : ℕ} (hi : 2 ≤ i) :
    ∑ σ : Fin T → Perm (Fin N), qW σ * (if HBad i I σ then (1 : ℝ) else 0) ≤ 1 / (N : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set F := Fam N i I with hF
  have pt : ∀ σ : Fin T → Perm (Fin N), (if HBad i I σ then (1 : ℝ) else 0) ≤
      ∑ p ∈ F ×ˢ F ×ˢ F, Real.exp (-lim i p.1 p.2.1 p.2.2) * Real.exp (htot i p.1 p.2.1 p.2.2 σ) := by
    intro σ
    have nn : ∀ p ∈ F ×ˢ F ×ˢ F, 0 ≤ Real.exp (-lim i p.1 p.2.1 p.2.2) * Real.exp (htot i p.1 p.2.1 p.2.2 σ) :=
      fun p _ => by positivity
    split_ifs with b
    · obtain ⟨a, ha, b, hb, c, hc, lt⟩ := b
      refine le_trans ?_ (single_le_sum nn (mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc⟩⟩ : (a, b, c) ∈ F ×ˢ F ×ˢ F))
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    · exact sum_nonneg nn
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (pt σ) (qW_nonneg σ)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have each : ∀ p ∈ F ×ˢ F ×ˢ F, ∑ σ : Fin T → Perm (Fin N),
      qW σ * (Real.exp (-lim i p.1 p.2.1 p.2.2) * Real.exp (htot i p.1 p.2.1 p.2.2 σ)) ≤
      (Real.exp (-cost p.1) * (Real.exp (-cost p.2.1) * Real.exp (-cost p.2.2))) *
        Real.exp (-(3 * (N * (1 / 8) ^ i) + 2 * Real.log N)) := by
    intro p hp
    obtain ⟨a, b⟩ := mem_product.1 hp
    obtain ⟨b, c⟩ := mem_product.1 b
    have e : ∑ σ : Fin T → Perm (Fin N), qW σ * (Real.exp (-lim i p.1 p.2.1 p.2.2) *
        Real.exp (htot i p.1 p.2.1 p.2.2 σ)) = Real.exp (-lim i p.1 p.2.1 p.2.2) *
        ∑ σ : Fin T → Perm (Fin N), qW σ * Real.exp (htot i p.1 p.2.1 p.2.2 σ) := by
      rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left
      (E_exp_tot_le hN even hT hi (mem_filter.1 a).2 (mem_filter.1 b).2 (mem_filter.1 c).2)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [← Real.exp_add]
    congr 1
    unfold lim
    ring
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul]
  have S := sum_cost (n := N) (I := I) (show 1 ≤ i by omega)
  rw [← hF] at S
  have S0 : 0 ≤ ∑ a ∈ F, Real.exp (-cost a) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have cube : (∑ a ∈ F, Real.exp (-cost a)) * ((∑ a ∈ F, Real.exp (-cost a)) * ∑ a ∈ F, Real.exp (-cost a)) ≤
      Real.exp (3 * (N * (1 / 8) ^ i)) := by
    refine (mul_le_mul S (mul_le_mul S S S0 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_right cube (Real.exp_pos _).le).trans (le_of_eq ?_)
  have r : 1 / (N : ℝ) ^ 2 = Real.exp (-(2 * Real.log N)) := by
    rw [Real.exp_neg, ← Real.log_rpow n0, Real.exp_log (by positivity), one_div]
    norm_num
  rw [r, ← Real.exp_add]
  congr 1
  ring

/-- The sum of `|x_r y_v z_{σ_r v}|` over the heavy triples of the first rounds. -/
noncomputable def heavySum (σ : Fin T → Perm (Fin N)) (x y z : Fin N → ℝ) : ℝ :=
  ∑ j : Fin T, if h : j.val < N then ∑ v, (if 16 / (N : ℝ) < |x ⟨j.val, h⟩ * y v * z (σ j v)|
    then |x ⟨j.val, h⟩ * y v * z (σ j v)| else 0) else 0

theorem heavySum_le (hn : 0 < N) (TN : T ≤ N) {σ : Fin T → Perm (Fin N)} (hσ : IsPartial σ)
    (good : ∀ i ∈ Icc 4 (top N), ¬HBad i (top N) σ) {x y z : Fin N → ℝ}
    (hx : ∑ i, x i ^ 2 ≤ 1) (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1) : heavySum σ x y z ≤ 3524 := by
  obtain ⟨a, ea⟩ : ∃ a : Fin N → ℕ, a = fun r => lev N (x r) := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b : Fin N → ℕ, b = fun r => lev N (y r) := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c : Fin N → ℕ, c = fun r => lev N (z r) := ⟨_, rfl⟩
  have ha : Adm a := ea ▸ adm_lev hx
  have hb : Adm b := eb ▸ adm_lev hy
  have hc : Adm c := ec ▸ adm_lev hz
  have X0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have Y0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have Z0 : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set r : Fin T → Fin N := fun j => Fin.castLE TN j with hr
  have rinj : ∑ j : Fin T, x (r j) ^ 2 ≤ ∑ i, x i ^ 2 := by
    rw [← sum_image (s := univ) (g := r) (f := fun i => x i ^ 2)]
    · exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    intro i _ j _ q
    exact Fin.castLE_injective TN q
  have x1 : ∑ j : Fin T, x (r j) ^ 2 ≤ 1 := rinj.trans hx
  have col : ∀ v, ∑ j : Fin T, z (σ j v) ^ 2 ≤ ∑ s, z s ^ 2 := by
    intro v
    rw [← sum_image (s := univ) (g := fun j => σ j v) (f := fun s => z s ^ 2)]
    · exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    intro i _ j _ q
    by_contra ne
    exact hσ.2 ne v q
  have s1 : ∑ j : Fin T, ∑ v, y v ^ 2 * z (σ j v) ^ 2 ≤ 1 := by
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (col v) (sq_nonneg _)).trans ?_
    rw [← sum_mul]
    exact mul_le_one₀ hy Z0 hz
  have s2 : ∑ j : Fin T, ∑ v, x (r j) ^ 2 * z (σ j v) ^ 2 ≤ 1 := by
    have each : ∀ j : Fin T, ∑ v, x (r j) ^ 2 * z (σ j v) ^ 2 = x (r j) ^ 2 * ∑ s, z s ^ 2 := by
      intro j
      rw [← mul_sum, Equiv.sum_comp (σ j) fun s => z s ^ 2]
    rw [sum_congr rfl fun j _ => each j, ← sum_mul]
    exact mul_le_one₀ x1 Z0 hz
  have s3 : ∑ j : Fin T, ∑ v, x (r j) ^ 2 * y v ^ 2 ≤ 1 := by
    simp only [← mul_sum]
    rw [← sum_mul]
    exact mul_le_one₀ x1 Y0 hy
  have Tt : ∑ j : Fin T, ∑ v, ∑ i ∈ Icc 4 (top N),
      kap N i * wt i (tr i a) (tr i b) (tr i c) (r j) v (σ j v) ≤ 3512 := by
    have e : ∑ j : Fin T, ∑ v, ∑ i ∈ Icc 4 (top N), kap N i * wt i (tr i a) (tr i b) (tr i c) (r j) v (σ j v) =
        ∑ i ∈ Icc 4 (top N), kap N i * (2 * htot i (tr i a) (tr i b) (tr i c) σ) := by
      rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold htot
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have jN : j.val < N := lt_of_lt_of_le j.isLt TN
      have er : (⟨j.val, jN⟩ : Fin N) = r j := rfl
      rw [dif_pos jN, ← mul_sum, er]
      ring
    rw [e]
    have le : ∀ i ∈ Icc 4 (top N), kap N i * (2 * htot i (tr i a) (tr i b) (tr i c) σ) ≤
        2 * (kap N i * lim i (tr i a) (tr i b) (tr i c)) := by
      intro i hi
      have h : htot i (tr i a) (tr i b) (tr i c) σ ≤ lim i (tr i a) (tr i b) (tr i c) :=
        le_of_not_gt fun q => good i hi ⟨_, tr_mem ha i, _, tr_mem hb i, _, tr_mem hc i, q⟩
      have := mul_le_mul_of_nonneg_left h (kap_nonneg N i)
      linarith
    refine (sum_le_sum le).trans ?_
    rw [← mul_sum]
    have := sum_lim hn ha hb hc
    linarith
  have h0 : heavySum σ x y z = ∑ j : Fin T, ∑ v, (if 16 / (N : ℝ) < |x (r j) * y v * z (σ j v)|
      then |x (r j) * y v * z (σ j v)| else 0) := by
    unfold heavySum
    refine sum_congr rfl fun j _ => ?_
    have jN : j.val < N := lt_of_lt_of_le j.isLt TN
    rw [dif_pos jN]; rfl
  have each : ∀ j : Fin T, ∑ v, (if 16 / (N : ℝ) < |x (r j) * y v * z (σ j v)|
      then |x (r j) * y v * z (σ j v)| else 0) ≤
      4 * ((∑ v, y v ^ 2 * z (σ j v) ^ 2) + (∑ v, x (r j) ^ 2 * z (σ j v) ^ 2) + ∑ v, x (r j) ^ 2 * y v ^ 2) +
      ∑ v, ∑ i ∈ Icc 4 (top N), kap N i * wt i (tr i a) (tr i b) (tr i c) (r j) v (σ j v) := by
    intro j
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => triple_le hn ea eb ec ha (r j) v _
  rw [h0]
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
  linarith

/-- **Lemma 5** for the first rounds: outside an event of weight `4 / N`, for all vectors at once. -/
theorem heavyBound (hN : 1000 ≤ N) (even : Even N) (hT : 1000 * T ≤ N) :
    ∑ σ : Fin T → Perm (Fin N), qW σ * (if ∃ x y z : Fin N → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ ∑ i, y i ^ 2 ≤ 1 ∧
      ∑ i, z i ^ 2 ≤ 1 ∧ 3524 < heavySum σ x y z then (1 : ℝ) else 0) ≤ 4 / (N : ℝ) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have le : ∀ σ : Fin T → Perm (Fin N), qW σ * (if ∃ x y z : Fin N → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ ∑ i, y i ^ 2 ≤ 1 ∧
      ∑ i, z i ^ 2 ≤ 1 ∧ 3524 < heavySum σ x y z then (1 : ℝ) else 0) ≤
      ∑ i ∈ Icc 4 (top N), qW σ * (if HBad i (top N) σ then (1 : ℝ) else 0) := by
    intro σ
    have q0 := qW_nonneg σ
    have nn : ∀ i ∈ Icc 4 (top N), (0 : ℝ) ≤ if HBad i (top N) σ then (1 : ℝ) else 0 :=
      fun i _ => by split_ifs <;> norm_num
    rw [← mul_sum]
    by_cases hσ : IsPartial σ
    swap
    · rw [show qW σ = 0 by unfold qW; rw [if_neg hσ]]; simp
    refine mul_le_mul_of_nonneg_left ?_ q0
    by_cases g : ∀ i ∈ Icc 4 (top N), ¬HBad i (top N) σ
    · rw [if_neg]
      · exact sum_nonneg nn
      rintro ⟨x, y, z, hx, hy, hz, lt⟩
      exact absurd lt (not_lt.2 (heavySum_le (by omega) (by omega) hσ g hx hy hz))
    · push Not at g
      obtain ⟨i, hi, b⟩ := g
      have := single_le_sum nn hi
      rw [if_pos b] at this
      refine le_trans ?_ this
      split_ifs <;> norm_num
  refine (sum_le_sum fun σ _ => le σ).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun i hi => E_bad_le hN even hT (I := top N) (by have := (mem_Icc.1 hi).1; omega)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have c : ((Icc 4 (top N)).card : ℝ) ≤ 4 * N := by
    have h : (Icc 4 (top N)).card ≤ 4 * N := by
      have : top N ≤ 4 * N := Nat.log_le_self 4 (4 * N)
      rw [Nat.card_Icc]; omega
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
  field_simp

end SpectreKN
