module

public import LatinSeq.Moments.Path

@[expose] public section

/-!
# Centred moments of uniform regular bipartite graphs

`stepMoments : NormTailExp → CentredMoments`.
-/

namespace LatinSeq.Moments

open Finset Equiv Filter
open scoped Classical Topology

noncomputable section

variable {n j : ℕ}

/-- The bound at level `s`, for at most `E` edges and `2 j ≤ n`. -/
def Stage (s E : ℕ) : Prop :=
  ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j → 2 * j ≤ n → ∀ H : Finset (Fin n × Fin n), H.card ≤ E →
    |EL n j (aH j H)| ≤ pdens n j ^ H.card * (C * ((j : ℝ)⁻¹) ^ min ((H.card + 1) / 2) s)

lemma stage_zero (E : ℕ) : Stage 0 E := by
  refine ⟨9 ^ E, 8 * E, by positivity, fun n j hn hj1 hj H hH => ?_⟩
  refine (abs_moment_le hj1 (by omega) H (by omega)).trans ?_
  rw [Nat.min_zero, pow_zero, mul_one, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hH) (pow_nonneg pdens_nonneg _)

/-! ## The long path is small -/

lemma exp_small (C : ℝ) (hC : 0 < C) (D : ℕ) : ∀ᶠ x : ℝ in atTop,
    Real.exp (C * (x ^ 5 * Real.log (x ^ 5)) - (x ^ 3) ^ 2 / C) * x ^ D ≤ 1 := by
  have hε : 0 < (C * (5 * C + D))⁻¹ := by positivity
  filter_upwards [Real.isLittleO_log_id_atTop.bound hε, eventually_ge_atTop 1] with x h hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.norm_of_nonneg hlog, id, Real.norm_of_nonneg hx0.le] at h
  have e1 : x ^ D = Real.exp (D * Real.log x) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [e1, ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
  have h5 : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ hx
  have hD : (D : ℝ) * Real.log x ≤ D * (x ^ 5 * Real.log x) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlog h5) (Nat.cast_nonneg _)
  have key : (5 * C + D) * (x ^ 5 * Real.log x) ≤ x ^ 6 / C := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans_eq ?_
    field_simp
  have e2 : (x ^ 3) ^ 2 = x ^ 6 := by ring
  rw [e2]
  push_cast
  nlinarith

/-- What is needed on `n`, through `x = n^(1/5)`. -/
lemma large (CN : ℝ) (hCN : 0 < CN) (D A : ℕ) : ∃ A' : ℕ, ∀ n : ℕ, A' ≤ n → A ≤ n ∧ ∃ x : ℝ, 1 ≤ x ∧ x ^ 5 = n ∧
    CN ≤ x ^ 3 ∧ Real.exp (CN * (n * Real.log n) - (x ^ 3) ^ 2 / CN) * x ^ D ≤ 1 := by
  have T : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ev := (T.eventually (exp_small CN hCN D)).and ((T.eventually_ge_atTop 1).and
    ((T.eventually_ge_atTop CN).and (eventually_ge_atTop A)))
  obtain ⟨A', hA'⟩ := eventually_atTop.1 ev
  refine ⟨A', fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA' n hn
  have x5 : ((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  refine ⟨h4, _, h2, x5, h3.trans ?_, ?_⟩
  · exact le_self_pow₀ h2 (by norm_num)
  · rwa [x5] at h1

/-- The average of a family of long paths, by the norm. -/
lemma family_small {H : Finset (Fin n × Fin n)} {VL VR : Finset (Fin n)} (h1 : ∀ e ∈ H, e.1 ∈ VL)
    (h2 : ∀ e ∈ H, e.2 ∈ VR) {u v : Fin n} (hu : u ∈ VL) (hv : v ∈ VR) (he : (u, v) ∉ H) (hjn : j ≤ n)
    {Λ : Finset (List (Fin n × Fin n))} (hΛ : ∀ l ∈ Λ, Val VL VR l) {τ : ℝ} (hτ : 0 ≤ τ) {k : ℕ}
    (nΛ : ∀ G : Bip n, (∀ x : Fin n → ℝ, ∑ c, (∑ s, cen j G (c, s) * x s) ^ 2 ≤ τ ^ 2 * ∑ s, x s ^ 2) →
        ∑ x, (∑ l ∈ Λ, cen j G (x, hd v l) * cr j v G l) ^ 2 ≤ (τ ^ 2) ^ (2 * k + 1)) :
    |∑ l ∈ Λ, EL n j (aH j (insert (u, hd v l) (RS H v l)))| ≤
      τ ^ (2 * k + 1) + Λ.card * Emu n j fun G => if OpBound τ n j G then 0 else 1 := by
  rw [← P_sum]
  have cr1 : ∀ (G : Bip n) (l : List (Fin n × Fin n)), |cr j v G l| ≤ 1 := by
    intro G l
    induction l with
    | nil => simp [cr]
    | cons x l ih =>
      rw [cr, abs_mul, abs_mul]
      exact mul_le_one₀ (abs_cen_le hjn _ _) (by positivity) (mul_le_one₀ (abs_cen_le hjn _ _) (abs_nonneg _) ih)
  have pt : ∀ G : Bip n, |∑ l ∈ Λ, aH j (insert (u, hd v l) (RS H v l)) G| ≤
      τ ^ (2 * k + 1) + Λ.card * if OpBound τ n j G then 0 else 1 := by
    intro G
    have e : ∑ l ∈ Λ, aH j (insert (u, hd v l) (RS H v l)) G =
        aH j H G * ∑ l ∈ Λ, cen j G (u, hd v l) * cr j v G l := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [aH_insert (first_notMem h1 h2 hu hv he (hΛ l hl)), aH_RS h1 h2 hv G l (hΛ l hl)]
      ring
    rw [e, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_aH_le hjn H G)).trans ?_
    by_cases hG : OpBound τ n j G
    · rw [if_pos hG, mul_zero, add_zero]
      have h := (single_le_sum (f := fun x => (∑ l ∈ Λ, cen j G (x, hd v l) * cr j v G l) ^ 2)
        (fun z _ => sq_nonneg _) (mem_univ u)).trans (nΛ G hG)
      rw [← pow_mul, mul_comm 2, pow_mul] at h
      exact abs_le_of_sq_le_sq h (pow_nonneg hτ _)
    · rw [if_neg hG, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (pow_nonneg hτ _))
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans_eq (by simp))
      rw [abs_mul]
      exact mul_le_one₀ (abs_cen_le hjn _ _) (abs_nonneg _) (cr1 G l)
  refine (EL_abs _).trans ((EL_mono fun G _ => pt G).trans_eq ?_)
  rw [P_add _ (fun _ => τ ^ (2 * k + 1)), EL_const hjn, P_mul]
  rfl

set_option maxHeartbeats 1000000 in
lemma stage_succ (nt : NormTailExp) (s : ℕ) (ih : ∀ E, Stage s E) (E : ℕ) : Stage (s + 1) E := by
  obtain ⟨CN, hCN, nt⟩ := nt
  set k := 2 * E + 5 with hk
  obtain ⟨C, A, hC, hs⟩ := ih (E + 2 * k + 5)
  obtain ⟨A', hA'⟩ := large CN hCN (6 * E + k) (A + 4 * k + 4 * E + 8)
  set c1 : ℝ := 2 ^ k * (4 * k) ^ (2 * k) + 2 ^ k with hc1
  set c2 : ℝ := 2 ^ k * C with hc2
  set c3 : ℝ := k * (64 * (E + k : ℕ) * C) with hc3
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have c30 : 0 ≤ c3 := by positivity
  refine ⟨C + c1 + c2 + c3, A', by positivity, fun n j hn hj1 hj H hH => ?_⟩
  obtain ⟨hnA, x, hx1, x5, hCx, small⟩ := hA' n hn
  have hjn : j ≤ n := by omega
  have hp := pdens_pos hj1 hjn
  have hp1 := pdens_le_one hjn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hi0 : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have hi1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj1)
  have base := hs n j (by omega) hj1 hj
  by_cases hlow : (H.card + 1) / 2 ≤ s
  · refine (base H (by omega)).trans ?_
    rw [min_eq_left hlow, min_eq_left (by omega : (H.card + 1) / 2 ≤ s + 1)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hi0 _)) (pow_nonneg hp.le _)
    linarith
  push Not at hlow
  rw [min_eq_right (by omega : s + 1 ≤ (H.card + 1) / 2)]
  set r : ℝ := (j : ℝ)⁻¹ with hr
  -- the level
  have L : Lev n j (E + 2 * k + 5) fun m => C * r ^ min ((m + 1) / 2) s := by
    refine ⟨hj1, hjn, fun m => by positivity, fun a b hab => ?_, base⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi0 hi1 (min_le_min_right _ (by omega))) hC
  obtain ⟨⟨u, v⟩, hmem⟩ : H.Nonempty := card_pos.1 (by omega)
  set H0 := H.erase (u, v) with hH0
  have hcard : H0.card + 1 = H.card := card_erase_add_one hmem
  have hins : insert (u, v) H0 = H := insert_erase hmem
  have he : (u, v) ∉ H0 := notMem_erase _ _
  set VL := H.image Prod.fst with hVL
  set VR := H.image Prod.snd with hVR
  have cVL : VL.card ≤ E := card_image_le.trans hH
  have cVR : VR.card ≤ E := card_image_le.trans hH
  have h1 : ∀ e ∈ H0, e.1 ∈ VL := fun e h => mem_image_of_mem _ (mem_of_mem_erase h)
  have h2 : ∀ e ∈ H0, e.2 ∈ VR := fun e h => mem_image_of_mem _ (mem_of_mem_erase h)
  have hu : u ∈ VL := mem_image_of_mem Prod.fst hmem
  have hv : v ∈ VR := mem_image_of_mem Prod.snd hmem
  -- the family of paths
  set t := n / (2 * k) with ht
  have hkt : 2 * k * t ≤ n := Nat.mul_div_le _ _
  have hkt' : k * t ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  have htn : n ≤ 4 * k * t := by
    have a1 := Nat.div_add_mod n (2 * k)
    have a2 := Nat.mod_lt n (by omega : 0 < 2 * k)
    have a3 : 4 * k * t = 2 * (2 * k * t) := by ring
    rw [← ht] at a1
    omega
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h] at htn; omega
  obtain ⟨Λ, UL, UR, -, -, -, -, cΛ, hΛ, nΛ⟩ := exists_family VL VR v t k (by omega) (by omega)
  -- the chain
  set p := pdens n j with hpdef
  set c := p * (1 - p) with hc
  have hp2 : 2 * p ≤ 1 := by
    rw [hpdef, pdens, mul_div_assoc', div_le_one hn0]; exact_mod_cast hj
  have hc0 : p / 2 ≤ c := by rw [hc]; nlinarith
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc0
  have hci : c⁻¹ ≤ 2 / p := by rw [← inv_div]; exact inv_anti₀ (by positivity) hc0
  have cik : |(-c⁻¹) ^ k| ≤ (2 / p) ^ k := by
    rw [abs_pow, abs_neg, abs_of_pos (inv_pos.2 hcpos)]
    exact pow_le_pow_left₀ (inv_pos.2 hcpos).le hci _
  set X := EL n j (aH j H) with hX
  set Y : List (Fin n × Fin n) → ℝ := fun l => EL n j (aH j (insert (u, hd v l) (RS H0 v l))) with hY
  set ER : ℝ := p ^ H.card * (c3 * r ^ (s + 1)) with hER
  have ch : ∀ l ∈ Λ, |X - (-c⁻¹) ^ k * Y l| ≤ ER := by
    intro l hl
    obtain ⟨q1, q2, -⟩ := hΛ l hl
    have h := L.chain hj h1 h2 hu hv he (ν := E + k) (m := H0.card - 1) (by omega) le_rfl l q1 (by omega) (by omega)
      (by omega)
    rw [q2, hins] at h
    refine h.trans_eq ?_
    have e : min ((H0.card - 1 + 1) / 2) s = s := by omega
    rw [e, hER, hc3, ← hcard, pow_succ p, pow_succ r]
    have hpr : p * r = (n : ℝ)⁻¹ := by rw [hpdef, hr, pdens]; field_simp
    calc (k : ℝ) * (64 * (E + k : ℕ) / n * (p ^ H0.card * (C * r ^ s)))
        = k * (64 * (E + k : ℕ) * (n : ℝ)⁻¹ * (p ^ H0.card * (C * r ^ s))) := by rw [div_eq_mul_inv]
      _ = p ^ H0.card * p * (k * (64 * (E + k : ℕ) * C) * (r ^ s * r)) := by rw [← hpr]; ring
  have ER0 : 0 ≤ ER := by positivity
  have R0 : 0 ≤ p ^ H.card * r ^ (s + 1) := by positivity
  -- it suffices to bound the path term
  suffices hsuff : |X| ≤ p ^ H.card * r ^ (s + 1) * (c1 + c2) + ER by
    refine hsuff.trans ?_
    have := mul_nonneg R0 hC
    rw [hER]; nlinarith
  by_cases sp : (n : ℝ) * p ^ 5 ≤ 1
  · -- sparse degrees
    obtain ⟨l, hl⟩ : Λ.Nonempty := card_pos.1 (by rw [cΛ]; positivity)
    obtain ⟨q1, q2, -⟩ := hΛ l hl
    have cY : (insert (u, hd v l) (RS H0 v l)).card = H.card + 2 * k := by
      rw [card_insert_of_notMem (first_notMem h1 h2 hu hv he q1), card_RS h1 h2 hv l q1, q2]; omega
    have bY : |Y l| ≤ p ^ (H.card + 2 * k) * (C * r ^ s) := by
      have := base (insert (u, hd v l) (RS H0 v l)) (by omega)
      rwa [cY, min_eq_right (by omega : s ≤ (H.card + 2 * k + 1) / 2)] at this
    have p5 : p ^ k ≤ r := by
      have a : p ^ k ≤ p ^ 5 := pow_le_pow_of_le_one hp.le hp1 (by omega)
      refine a.trans ?_
      rw [hr, ← one_div, le_div_iff₀ hj0, mul_comm]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) (pow_nonneg hp.le _)).trans sp
    have b : |(-c⁻¹) ^ k * Y l| ≤ p ^ H.card * r ^ (s + 1) * c2 := by
      rw [abs_mul]
      refine (mul_le_mul cik bY (abs_nonneg _) (by positivity)).trans ?_
      have e : (2 / p) ^ k * (p ^ (H.card + 2 * k) * (C * r ^ s)) = p ^ H.card * r ^ s * c2 * p ^ k := by
        have e3 : p ^ (H.card + 2 * k) = p ^ H.card * p ^ k * p ^ k := by
          rw [show H.card + 2 * k = H.card + k + k by ring, pow_add, pow_add]
        rw [e3, div_pow, hc2]; field_simp
      rw [e, pow_succ r]
      refine (mul_le_mul_of_nonneg_left p5 (by positivity)).trans_eq ?_
      ring
    have t1 := abs_add_le (X - (-c⁻¹) ^ k * Y l) ((-c⁻¹) ^ k * Y l)
    rw [sub_add_cancel] at t1
    have := ch l hl
    have := mul_nonneg R0 c10
    linarith
  · -- dense degrees
    push Not at sp
    have hx0 : 0 < x := by linarith
    have px : x⁻¹ ≤ p := by
      have a : x⁻¹ ^ 5 < p ^ 5 := by
        rw [inv_pow, x5, inv_eq_one_div, div_lt_iff₀ hn0, mul_comm]; exact sp
      exact (lt_of_pow_lt_pow_left₀ 5 hp.le a).le
    have rx : x⁻¹ ^ 5 ≤ r := by
      rw [inv_pow, x5, hr]; exact inv_anti₀ hj0 (by exact_mod_cast hjn)
    set M : ℝ := (Λ.card : ℝ) with hM
    have hM' : M = (t : ℝ) ^ (2 * k) := by rw [hM, cΛ, pow_mul, sq]; push_cast; rfl
    have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
    have hM0 : 0 < M := by rw [hM']; positivity
    set bad := Emu n j (fun G => if OpBound (x ^ 3) n j G then 0 else 1) with hbad
    have fam : |∑ l ∈ Λ, Y l| ≤ (x ^ 3) ^ (2 * k + 1) + M * bad :=
      family_small h1 h2 hu hv he hjn (fun l hl => (hΛ l hl).1) (by positivity) fun G hG => nΛ j G _ hG
    -- averaging
    have av : M * |X| ≤ (2 / p) ^ k * ((x ^ 3) ^ (2 * k + 1) + M * bad) + M * ER := by
      have e : M * X = (-c⁻¹) ^ k * ∑ l ∈ Λ, Y l + ∑ l ∈ Λ, (X - (-c⁻¹) ^ k * Y l) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
      have e' : M * |X| = |M * X| := by rw [abs_mul, abs_of_pos hM0]
      rw [e', e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul cik fam (abs_nonneg _) (by positivity)
      · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ ch).trans_eq (nsmul_eq_mul _ _))
    -- the target is at least a power of `x`
    set T : ℝ := p ^ H.card * r ^ (s + 1) with hT
    have tar : x⁻¹ ^ (6 * E) ≤ T := by
      have ix0 : 0 ≤ x⁻¹ := by positivity
      have ix1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      have a1 : x⁻¹ ^ (6 * E) ≤ x⁻¹ ^ (H.card + 5 * (s + 1)) := pow_le_pow_of_le_one ix0 ix1 (by omega)
      refine a1.trans ?_
      rw [pow_add, pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ ix0 px _) (pow_le_pow_left₀ (by positivity) rx _) (by positivity)
        (by positivity)
    have T0 : 0 ≤ T := R0
    have p2x : (2 / p) ^ k ≤ 2 ^ k * x ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ hp]
      have := mul_le_mul_of_nonneg_left px hx0.le
      rw [mul_inv_cancel₀ hx0.ne'] at this
      nlinarith
    -- the norm term
    have xt : x ^ 5 ≤ 4 * k * t := by rw [x5]; exact_mod_cast htn
    have main1 : (2 / p) ^ k * (x ^ 3) ^ (2 * k + 1) ≤ M * (T * (2 ^ k * (4 * k) ^ (2 * k))) := by
      have a1 : (x ^ 5) ^ (2 * k) ≤ (4 * k) ^ (2 * k) * M := by
        rw [hM', ← mul_pow]; exact pow_le_pow_left₀ (by positivity) xt _
      have a2 : x ^ k * (x ^ 3) ^ (2 * k + 1) ≤ (x ^ 5) ^ (2 * k) * x⁻¹ ^ (6 * E) := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hx1 (by omega)
      calc (2 / p) ^ k * (x ^ 3) ^ (2 * k + 1) ≤ 2 ^ k * x ^ k * (x ^ 3) ^ (2 * k + 1) :=
            mul_le_mul_of_nonneg_right p2x (by positivity)
        _ = 2 ^ k * (x ^ k * (x ^ 3) ^ (2 * k + 1)) := by ring
        _ ≤ 2 ^ k * ((4 * k) ^ (2 * k) * M * T) :=
            mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul a1 tar (by positivity) (by positivity))) (by positivity)
        _ = _ := by ring
    -- the bad graphs
    have badle : (2 / p) ^ k * bad ≤ T * 2 ^ k := by
      have b1 : bad ≤ Real.exp (CN * (n * Real.log n) - (x ^ 3) ^ 2 / CN) := nt n j (by omega) hjn _ hCx
      have b2 : x ^ k * bad ≤ x⁻¹ ^ (6 * E) := by
        rw [inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity)]
        refine le_trans ?_ small
        calc x ^ k * bad * x ^ (6 * E) = bad * x ^ (6 * E + k) := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right b1 (by positivity)
      have bad0 : 0 ≤ bad := by
        rw [hbad, Emu]
        exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
      calc (2 / p) ^ k * bad ≤ 2 ^ k * x ^ k * bad := mul_le_mul_of_nonneg_right p2x bad0
        _ = 2 ^ k * (x ^ k * bad) := by ring
        _ ≤ 2 ^ k * T := mul_le_mul_of_nonneg_left (b2.trans tar) (by positivity)
        _ = _ := by ring
    refine le_of_mul_le_mul_left (av.trans ?_) hM0
    have b3 := mul_le_mul_of_nonneg_left badle hM0.le
    have b4 := mul_nonneg hM0.le (mul_nonneg T0 c20)
    calc (2 / p) ^ k * ((x ^ 3) ^ (2 * k + 1) + M * bad) + M * ER
        = (2 / p) ^ k * (x ^ 3) ^ (2 * k + 1) + M * ((2 / p) ^ k * bad) + M * ER := by ring
      _ ≤ M * (T * (2 ^ k * (4 * k) ^ (2 * k))) + M * (T * 2 ^ k) + M * ER := by linarith
      _ ≤ M * (T * (c1 + c2) + ER) := by rw [hc1]; linarith

lemma stage (nt : NormTailExp) (s : ℕ) : ∀ E, Stage s E := by
  induction s with
  | zero => exact stage_zero
  | succ s ih => exact stage_succ nt s ih

/-! ## Complement and conclusion -/

lemma EL_compl (hj : j ≤ n) (H : Finset (Fin n × Fin n)) :
    EL n j (aH j H) = (-1) ^ H.card * EL n (n - j) (aH (n - j) H) := by
  have c0 : ∀ i, i ≤ n → ∀ G ∈ regs n i, Gᶜ ∈ regs n (n - i) := fun i _ G hG => compl_mem_regs hG
  have key : ∀ f : Bip n → ℝ, ∑ G ∈ regs n (n - j), f G = ∑ G ∈ regs n j, f Gᶜ := by
    intro f
    refine sum_nbij' (fun G => Gᶜ) (fun G => Gᶜ) (fun G hG => ?_) (fun G hG => c0 j hj G hG) (fun G _ => compl_compl G)
      (fun G _ => compl_compl G) fun G _ => by rw [compl_compl]
    have := c0 (n - j) (Nat.sub_le _ _) G hG
    rwa [Nat.sub_sub_self hj] at this
  have hc : (regs n (n - j)).card = (regs n j).card := by
    have := key fun _ => 1
    simpa using this
  rw [EL_apply, EL_apply, Emu, Emu, key, hc, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun G _ => ?_
  rw [aH, aH, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos e.1).ne'
  have hd : pdens n (n - j) = 1 - pdens n j := by
    rw [pdens, pdens, Nat.cast_sub hj]; field_simp
  unfold cen
  rw [hd]
  by_cases h : G e.1 e.2 <;> simp [h]

/-- **Centred moments.** -/
theorem stepMoments : StepMoments := by
  intro nt E
  obtain ⟨C, A, hC, h⟩ := stage nt E E
  refine ⟨C, A, hC, fun n j hn hj1 hj H hH => ?_⟩
  have hc : (H.card + 1) / 2 ≤ E := by omega
  change |EL n j (aH j H)| ≤ _
  by_cases h2 : 2 * j ≤ n
  · have := h n j hn hj1 h2 H hH
    rw [min_eq_left hc] at this
    exact this.trans_eq (by ring)
  · have hb := h n (n - j) hn (by omega) (by omega) H hH
    rw [min_eq_left hc] at hb
    rw [EL_compl (by omega), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine hb.trans ?_
    set i := n - j with hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hij : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
    obtain ⟨d, hd⟩ : ∃ d, H.card = d + (H.card + 1) / 2 := ⟨H.card - (H.card + 1) / 2, by omega⟩
    set m := (H.card + 1) / 2 with hm
    have e : ∀ a : ℕ, (0 : ℝ) < a → pdens n a ^ H.card * (C * ((a : ℝ)⁻¹) ^ m) =
        C * ((a : ℝ) ^ d * ((n : ℝ)⁻¹) ^ H.card) := by
      intro a ha
      have h1 : (a : ℝ) ^ m * ((a : ℝ)⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
      have h2 : (a : ℝ) ^ H.card = (a : ℝ) ^ d * (a : ℝ) ^ m := by rw [← pow_add, ← hd]
      rw [pdens, div_eq_mul_inv, mul_pow, h2]
      linear_combination (C * (a : ℝ) ^ d * ((n : ℝ)⁻¹) ^ H.card) * h1
    rw [e i hi0]
    have := e j hj0
    calc C * ((i : ℝ) ^ d * ((n : ℝ)⁻¹) ^ H.card) ≤ C * ((j : ℝ) ^ d * ((n : ℝ)⁻¹) ^ H.card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi0.le hij _) (by positivity)) hC
      _ = C * pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ m := by rw [← this]; ring

end

end LatinSeq.Moments
