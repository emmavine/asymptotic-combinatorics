module

public import DenseHost.Blocks.PermReduce
public import DenseHost.Blocks.One

@[expose] public section

/-!
# `StepPerm`, part 3: `FieldNear → StepPerm`
-/

namespace DenseHost.Blocks

open Finset Equiv MeasureTheory Filter Matrix OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical Matrix.Norms.L2Operator

noncomputable section

variable {N k : ℕ}

/-- The matching sums of `k R` are small. -/
lemma abs_mhr_le (G : SimpleGraph (Fin N)) (g : ℕ) {β : ℝ} (hβ : 0 < β) (hnorm : opNorm (centred G g) ≤ β)
    (hk : 0 < k) (T : Finset (Fin N)) :
    |mhr (fun u v => (k : ℝ) * centred G g u v) T| ≤ Real.sqrt (Real.exp 1 * (k * β)) ^ T.card := by
  set R : Matrix (Fin N) (Fin N) ℝ := centred G g with hR
  set Rc : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofReal with hRc
  have nRc : ‖Rc‖ ≤ β := norm_map_le R hβ.le hnorm
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  set W : Fin N → Fin N → ℂ := fun u v => (((k : ℝ) * R u v : ℝ) : ℂ) with hW
  have Wsym : ∀ a b, W a b = W b a := fun a b => by
    simp only [hW, hR, sym_centred G g a b]
  have bd : Bd W (k * β) := by
    intro t
    have h := bd_of_norm _ nRc t
    have e : ∑ a, ∑ b, W a b * (t a * t b) = (k : ℂ) * ∑ a, ∑ b, Rc a b * (t a * t b) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [hW, hRc, Matrix.map_apply]
      push_cast; ring
    rw [e, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left h kR.le
  set ρ : ℝ := Real.sqrt (Real.exp 1 * (k * β)) with hρ
  have h := haf_bound (W := W) (mul_pos kR hβ) bd le_rfl (ind T)
  have e1 : ∀ a, beta ρ (ind T a) = if a ∈ T then ρ else 1 := fun a => by
    unfold ind
    split_ifs
    · unfold beta; simp
    · exact beta_zero _
  have e2 : ∏ a, beta ρ (ind T a) = ρ ^ T.card := by
    rw [prod_congr rfl fun a _ => e1 a, prod_ite_mem, univ_inter, prod_const]
  rw [← hρ, e2, haf_ind W Wsym, hW, mh_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma integrable_quad {b c : ℝ} (hb : 0 < b) :
    Integrable (fun x : Mat k => c * Real.exp (-(b * GaussEstimate.sq x))) := by
  refine (integrable_exp_sq (k := k) (b := b) hb).const_mul c |>.congr (Eventually.of_forall fun x => ?_)
  show _ = _
  ring_nf

set_option maxHeartbeats 2000000 in
theorem stepPerm_of_field (H : FieldNear) : StepPerm := by
  intro c₀ hc δ hδ hδ1 ε hε
  set t : ℝ := δ / 10 ^ 6 with ht
  have t0 : 0 < t := by positivity
  have tδ : δ = 10 ^ 6 * t := by rw [ht]; ring
  set d : ℝ := 1 / 2 + 2 * t with hd
  set a : ℝ := 1 - δ / 4 - t with ha
  set L : ℝ := |Real.log ε| with hL
  set C : ℝ := 40 + L with hC
  have L0 : 0 ≤ L := abs_nonneg _
  have C0 : 0 < C := by linarith
  obtain ⟨n₁, hn₁⟩ := H c₀ hc δ hδ hδ1 (ε / 2) (by positivity)
  have E := (ev_rpow (e := δ / 8 - 3 * t) (τ := 1 / 1000000) (by linarith) (by norm_num)).and <|
    (ev_rpow (e := 1 - δ / 4 - 3 * t) (τ := 1 / 128) (by linarith) (by norm_num)).and <|
    (ev_rpow (e := δ / 2 - 5 * t) (τ := 1 / 1000000000) (by linarith) (by norm_num)).and <|
    (ev_rpow (e := a - d) (τ := (1 / 4096) / C) (by linarith) (by positivity)).and <|
    eventually_ge_atTop 1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 E
  refine ⟨max n₀ n₁, fun n hn g G hG k hk1 hkT hk3 => ?_⟩
  obtain ⟨E1', E2', E3', E4', hn1⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
  have FN := hn₁ n (le_trans (le_max_right _ _) hn) g G hG k hk1 hkT hk3
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 2 ≤ 2 * n)
  have N0 : 0 < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  have hNnat : 0 < 2 * n := by omega
  set T : ℝ := Tn δ n with hT
  have eT : T = N ^ t := rfl
  have T1 : 1 ≤ T := by rw [eT]; exact Real.one_le_rpow N1 t0.le
  have T0 : 0 < T := by linarith
  have Tp : ∀ j : ℕ, T ^ j = N ^ (t * j) := fun j => by rw [eT, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have k0 : (0 : ℝ) < k := by linarith
  have kpow : ∀ j : ℕ, (k : ℝ) ^ j ≤ 2 ^ j * T ^ j := fun j => by
    rw [← mul_pow]; exact pow_le_pow_left₀ k0.le hkT j
  have gN : c₀ * N ≤ g := hG.dense
  have gR : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) gN
  have hg : 0 < g := by exact_mod_cast gR
  have hp : pp n g = (g : ℝ) / N := rfl
  have p0 : 0 < pp n g := by rw [hp]; exact div_pos gR N0
  set β : ℝ := N ^ (-δ) with hβd
  have β0 : 0 < β := Real.rpow_pos_of_pos N0 _
  set τ : ℝ := Real.sqrt (Real.exp 1 * (k * β)) with hτ
  have τ0 : 0 ≤ τ := Real.sqrt_nonneg _
  set ρ : ℝ := N ^ (-(δ / 8)) with hρd
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos N0 _
  have ρ2 : ρ ^ 2 = N ^ (-(δ / 4)) := by
    rw [hρd, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]; ring_nf
  have h640 : 640 * (k : ℝ) ^ 3 * ρ ≤ 1 := by
    have h1 : (k : ℝ) ^ 3 * ρ ≤ 8 * T ^ 3 * ρ :=
      mul_le_mul_of_nonneg_right ((kpow 3).trans_eq (by norm_num)) ρ0.le
    have h2 : T ^ 3 * ρ ≤ 1 / 1000000 := by
      have e : T ^ 3 * ρ = N ^ (-(δ / 8 - 3 * t)) := by
        rw [Tp, hρd, ← Real.rpow_add N0]; congr 1; push_cast; ring
      rw [e]; exact E1'
    linarith
  set gg : ℝ := ρ ^ 2 / (256 * k) with hgg
  have gg0 : 0 < gg := div_pos (pow_pos ρ0 _) (by positivity)
  have gg2 : gg ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 := by
      rw [hρd]; exact Real.rpow_le_one_of_one_le_of_nonpos N1 (by linarith)
    have h2 : ρ ^ 2 ≤ 1 := pow_le_one₀ ρ0.le h1
    rw [hgg, div_le_iff₀ (by positivity)]
    linarith
  have htg : 4 * Real.exp 1 * (τ * k) ≤ gg := by
    have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    have e0 : 0 < Real.exp 1 := Real.exp_pos _
    have h1 : (1024 * Real.exp 1 * (k : ℝ) ^ 2 * τ) ≤ ρ ^ 2 := by
      refine le_of_sq_le_sq ?_ (sq_nonneg _)
      have τ2 : τ ^ 2 = Real.exp 1 * (k * β) := Real.sq_sqrt (by positivity)
      have h2 : T ^ 5 * β ≤ 1 / 1000000000 * (ρ ^ 2) ^ 2 := by
        have e : T ^ 5 * β = N ^ (-(δ / 2 - 5 * t)) * (ρ ^ 2) ^ 2 := by
          rw [ρ2, ← Real.rpow_natCast (N ^ (-(δ / 4))), ← Real.rpow_mul N0.le, Tp, hβd,
            ← Real.rpow_add N0, ← Real.rpow_add N0]
          congr 1; push_cast; ring
        rw [e]; exact mul_le_mul_of_nonneg_right E3' (sq_nonneg _)
      have h3 : (k : ℝ) ^ 5 * β ≤ 32 * (T ^ 5 * β) := by
        have := mul_le_mul_of_nonneg_right ((kpow 5).trans_eq (show (2 : ℝ) ^ 5 * T ^ 5 = 32 * T ^ 5 by norm_num)) β0.le
        linarith
      have e4 : (1024 * Real.exp 1 * (k : ℝ) ^ 2 * τ) ^ 2 = 1048576 * Real.exp 1 ^ 3 * ((k : ℝ) ^ 5 * β) := by
        rw [mul_pow, τ2]; ring
      have h4 : Real.exp 1 ^ 3 ≤ 27 := by
        have := pow_le_pow_left₀ e0.le e3 3
        norm_num at this ⊢; exact this
      have h5 : (0 : ℝ) ≤ (k : ℝ) ^ 5 * β := by positivity
      rw [e4]
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1048576 by norm_num)) h5
      have h7 : (0 : ℝ) ≤ (ρ ^ 2) ^ 2 := sq_nonneg _
      linarith
    rw [hgg, le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) h1
  have htk : τ * k ≤ 1 := by
    have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * Real.exp 1 by linarith) (mul_nonneg τ0 k0.le)
    linarith
  -- the field
  set W : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v => (k : ℝ) * centred G g u v with hW
  have hmhr : ∀ S : Finset (Fin (2 * n)), |mhr W S| ≤ τ ^ S.card := fun S =>
    abs_mhr_le G g β0 hG.norm_le (by omega) S
  set Ex : ℝ := Real.exp (k / (2 * pp n g)) with hEx
  have Ex1 : 1 ≤ Ex := Real.one_le_exp (div_nonneg k0.le (by linarith))
  have F0 : (0 : ℝ) < (k ! : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    positivity
  set e2 : Mat k → ℝ := fun y => Real.exp (-N * ((GaussEstimate.sq y - k ^ 2) / (2 * k))) with he2
  have ewF : ∀ y : Mat k, wF W y = Phi W y / (k ! : ℝ) ^ (2 * n) * e2 y := fun y => rfl
  have ewt : ∀ y : Mat k, GaussEstimate.wt (2 * n) y = per y ^ (2 * n) / (k ! : ℝ) ^ (2 * n) * e2 y := by
    intro y; unfold GaussEstimate.wt; rw [div_pow]
  have absF : ∀ y : Mat k, |wF W y| ≤ (Bf y τ / k !) ^ (2 * n) * e2 y := by
    intro y
    rw [ewF, abs_mul, abs_of_pos (Real.exp_pos _ : 0 < e2 y), abs_div, abs_of_pos F0, div_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Phi_abs_le W y τ0 hmhr) F0.le)
      (Real.exp_nonneg _)
  have Bf0 : ∀ y : Mat k, 0 ≤ Bf y τ := by
    intro y
    refine add_nonneg (abs_nonneg _) (sub_nonneg.2 (sum_le_sum fun σ _ => ?_))
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => le_add_of_nonneg_right τ0
  have F1 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have Bq : ∀ y : Mat k, Bf y τ / k ! ≤ Real.exp (GaussEstimate.sq y / (3 * k) + 2) := by
    intro y
    rw [div_le_iff₀ F1, mul_comm]
    exact Bf_quarter hk3 y τ0 htk
  have cwF : Continuous (wF (k := k) W) := by
    unfold wF Phi cellK GaussEstimate.sq
    fun_prop
  have wFi : Integrable (wF (k := k) W) := by
    refine (integrable_quad (k := k) (b := N / (6 * k)) (c := Real.exp (N * 2 + N * k / 2))
      (by positivity)).mono' cwF.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    refine (absF y).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Bf0 y) F1.le) (Bq y) _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← hN]
    congr 1
    field_simp
    ring
  have wi := integrable_wt (k := k) (N := 2 * n) (even_two_mul n) hNnat (by omega)
  -- decomposition
  obtain ⟨m, hkm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  subst hkm
  have ρ1 : ρ ≤ 1 := by
    rw [hρd]; exact Real.rpow_le_one_of_one_le_of_nonpos N1 (by linarith)
  have ms := measurableSet_goodSet m ρ
  set J := ∫ x : Mat (m + 1), GaussEstimate.wt (2 * n) x with hJ
  set J1 := ∫ x in box1 (m + 1) ρ, GaussEstimate.wt (2 * n) x with hJ1
  set I1 := ∫ x in box1 (m + 1) ρ, wF W x with hI1
  have Ig : ∫ x in goodSet m ρ, wF W x = 2 ^ (2 * m + 1) * I1 := by
    unfold goodSet
    rw [integral_biUnion_finset (good m) (fun σ _ => measurableSet_box ρ σ)
      (fun σ _ τ' _ h => box_disjoint ρ1 ρ0.le h) (fun σ _ => wFi.integrableOn)]
    have : ∀ σ ∈ good m, ∫ x in GaussEstimate.box ρ σ, wF W x = I1 := by
      intro σ hσ
      obtain ⟨q, _, rfl⟩ := mem_image.1 hσ
      set s := pat q.1 (Fin.cons true q.2 : Fin (m + 1) → Bool) with hs
      rw [hI1, ← setIntegral_box ρ1 ρ0.le s (wF W)]
      refine setIntegral_congr_fun (measurableSet_box ρ s) fun x hx => ?_
      have e : sg s * (fun p => |x p|) = x := by
        funext p
        have h1 : (x p - sg s p) ^ 2 < ρ ^ 2 :=
          lt_of_le_of_lt (single_le_sum (f := fun p => (x - sg s) p ^ 2) (fun _ _ => sq_nonneg _)
            (mem_univ p)) hx
        have h2 := abs_lt.1 ((abs_lt_of_sq_lt_sq h1 ρ0.le).trans_le ρ1)
        rw [Pi.mul_apply]
        unfold sg at h2 ⊢
        split_ifs at h2 ⊢
        · rw [abs_of_pos (by linarith [h2.1]), one_mul]
        · rw [abs_of_neg (by linarith [h2.2])]; ring
      have h := Phi_sign W (even_two_mul n) q.1 (Fin.cons true q.2 : Fin (m + 1) → Bool) (fun p => |x p|)
      rw [← hs, e] at h
      show wF W x = wF W (fun p => |x p|)
      unfold wF
      rw [h, sq_abs']
    rw [sum_congr rfl this, sum_const, card_good, nsmul_eq_mul]
    push_cast
    ring
  have Jg : ∫ x in goodSet m ρ, GaussEstimate.wt (2 * n) x = 2 ^ (2 * m + 1) * J1 :=
    integral_goodSet (even_two_mul n) hNnat ρ1 ρ0.le
  have near : |I1 - Ex * J1| ≤ ε / 2 * Ex * J1 := by
    have h : ∀ y ∈ box1 (m + 1) ρ, |wF W y - Ex * GaussEstimate.wt (2 * n) y| ≤
        ε / 2 * Ex * GaussEstimate.wt (2 * n) y := by
      intro y hy
      have hy1 : ∀ p, |y p - 1| ≤ ρ := by
        intro p
        have h1 : (y p - 1) ^ 2 < ρ ^ 2 :=
          lt_of_le_of_lt (single_le_sum (f := fun p => (y - 1) p ^ 2) (fun _ _ => sq_nonneg _)
            (mem_univ p)) hy
        exact (abs_lt_of_sq_lt_sq h1 ρ0.le).le
      have h := FN y hy1
      rw [ewF, ewt]
      have e : Phi W y / ((m + 1) ! : ℝ) ^ (2 * n) * e2 y -
          Ex * (per y ^ (2 * n) / ((m + 1) ! : ℝ) ^ (2 * n) * e2 y) =
          (Phi W y - Ex * per y ^ (2 * n)) * (e2 y / ((m + 1) ! : ℝ) ^ (2 * n)) := by ring
      have q0 : 0 ≤ e2 y / ((m + 1) ! : ℝ) ^ (2 * n) := div_nonneg (Real.exp_nonneg _) F0.le
      rw [e, abs_mul, abs_of_nonneg q0]
      refine (mul_le_mul_of_nonneg_right h q0).trans_eq ?_
      ring
    have i1 := (wFi.integrableOn (s := box1 (m + 1) ρ))
    have i2 := (wi.const_mul Ex).integrableOn (s := box1 (m + 1) ρ)
    have mb : MeasurableSet (box1 (m + 1) ρ) := by
      have e : box1 (m + 1) ρ = GaussEstimate.box ρ (fun _ => true) := by
        have h1 : sg (k := m + 1) (fun _ => true) = 1 := by
          funext p; simp [sg]
        unfold box1 GaussEstimate.box
        rw [h1]
      rw [e]; exact measurableSet_box _ _
    rw [hI1, hJ1, ← integral_const_mul, ← integral_sub i1 i2, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (wi.const_mul (ε / 2 * Ex)).integrableOn ?_
    refine (ae_restrict_iff' mb).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact h y hy
  -- the far region
  set farB : ℝ := Real.exp (-(N - 1) * (gg / 2) + (m + 1 : ℕ) / 2 + 2) *
    Real.sqrt (6 * Real.pi * (m + 1 : ℕ)) ^ ((m + 1) * (m + 1)) with hfarB
  have farbound : ∀ x ∈ (goodSet m ρ)ᶜ,
      |wF W x| ≤ Real.exp (-(N - 1) * (gg / 2) + (m + 1 : ℕ) / 2 + 2) *
        Real.exp (-(1 / (6 * (m + 1 : ℕ))) * GaussEstimate.sq x) ∧
      GaussEstimate.wt (2 * n) x ≤ restDom (2 * n) (m + 1) ρ x := by
    intro x hx
    have hx' : ∀ e d : Fin (m + 1) → Bool, x ∉ GaussEstimate.box ρ (pat e d) := by
      intro e d c
      refine hx (Set.mem_iUnion₂.2 ⟨pat e d, ?_, c⟩)
      refine mem_image.2 ⟨(fun i => e i == d 0, fun j => d j.succ == d 0), mem_univ _, ?_⟩
      have dd : ∀ j : Fin (m + 1), (Fin.cons true (fun j : Fin m => d j.succ == d 0) :
          Fin (m + 1) → Bool) j = (d j == d 0) := by
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · rw [Fin.cons_succ]
      funext ⟨i, j⟩
      simp only [pat, dd]
      cases e i <;> cases d j <;> cases d 0 <;> rfl
    have rp := rest_per hk3 ρ0 h640 hx'
    rw [← hgg] at rp
    have qp : |per x| ≤ (m + 1) ! * Real.exp (GaussEstimate.sq x / (4 * (m + 1 : ℕ))) := by
      have q := per_le_quarter (k := m + 1) hk3 (x := fun p => |x p|) (fun p => abs_nonneg _)
      rw [sq_abs'] at q
      exact (abs_per_le x).trans q
    refine ⟨?_, wt_le_restDom hk3 (even_two_mul n) hNnat (by rw [← hgg]; exact rp) qp⟩
    have hB := Bf_decay hk3 x τ0 htg gg2 rp
    set A : ℝ := (GaussEstimate.sq x - ((m + 1 : ℕ) : ℝ) ^ 2) / (2 * (m + 1 : ℕ)) with hA
    have hB' : Bf x τ / (m + 1) ! ≤ Real.exp (A - gg / 2) := by
      rw [div_le_iff₀ F1, mul_comm]; exact hB
    refine (absF x).trans ?_
    obtain ⟨M, hM⟩ : ∃ M, 2 * n = M + 1 := ⟨2 * n - 1, by omega⟩
    have hMN : (M : ℝ) = N - 1 := by
      rw [hN, hM]; push_cast; ring
    have h1 : (Bf x τ / (m + 1) !) ^ (2 * n) ≤
        Real.exp (M * (A - gg / 2)) * Real.exp (GaussEstimate.sq x / (3 * (m + 1 : ℕ)) + 2) := by
      conv_lhs => rw [hM, pow_succ]
      rw [Real.exp_nat_mul]
      exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (Bf0 x) F1.le) hB' M) (Bq x)
        (div_nonneg (Bf0 x) F1.le) (pow_nonneg (Real.exp_nonneg _) _)
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hMN]
    congr 1
    rw [hA]
    have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have gi : Integrable (fun x : Mat (m + 1) => Real.exp (-(N - 1) * (gg / 2) + (m + 1 : ℕ) / 2 + 2) *
      Real.exp (-(1 / (6 * (m + 1 : ℕ))) * GaussEstimate.sq x)) := by
    refine (integrable_quad (k := m + 1) (b := 1 / (6 * (m + 1 : ℕ)))
      (c := Real.exp (-(N - 1) * (gg / 2) + (m + 1 : ℕ) / 2 + 2)) (by positivity)).congr
      (Eventually.of_forall fun x => ?_)
    show _ = _
    ring_nf
  have gint : ∫ x : Mat (m + 1), Real.exp (-(N - 1) * (gg / 2) + (m + 1 : ℕ) / 2 + 2) *
      Real.exp (-(1 / (6 * (m + 1 : ℕ))) * GaussEstimate.sq x) = farB := by
    rw [integral_const_mul, hfarB]
    congr 1
    have e : (fun x : Mat (m + 1) => Real.exp (-(1 / (6 * (m + 1 : ℕ))) * GaussEstimate.sq x)) =
        fun x => ∏ p, Real.exp (-(1 / (6 * (m + 1 : ℕ))) * x p ^ 2) := by
      funext x
      unfold GaussEstimate.sq
      rw [mul_sum, Real.exp_sum]
    have h := integral_fintype_prod_volume_eq_prod (ι := Fin (m + 1) × Fin (m + 1))
      (fun _ t => Real.exp (-(1 / (6 * (m + 1 : ℕ))) * t ^ 2))
    rw [e, h, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, integral_gaussian]
    congr 2
    field_simp
  have farI : |∫ x in (goodSet m ρ)ᶜ, wF W x| ≤ farB := by
    rw [← gint, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le gi.integrableOn ?_).trans
      (setIntegral_le_integral gi (Eventually.of_forall fun x => by positivity))
    refine (ae_restrict_iff' ms.compl).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact (farbound y hy).1
  have farJ : ∫ x in (goodSet m ρ)ᶜ, GaussEstimate.wt (2 * n) x ≤ farB := by
    have h := integral_rest (m := m) hm (even_two_mul n) hNnat ρ0 h640
    refine h.trans ?_
    rw [hfarB, ← hN, ← hgg]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt ?_) _) (by positivity) (Real.exp_nonneg _)
    · have := mul_nonneg (show 0 ≤ N - 1 by linarith) gg0.le
      rw [neg_mul, neg_mul]
      linarith
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le)
        (Nat.cast_nonneg _)
  have farJ0 : 0 ≤ ∫ x in (goodSet m ρ)ᶜ, GaussEstimate.wt (2 * n) x :=
    integral_nonneg fun x => wt_nonneg (even_two_mul n) x
  -- lower bound for `J`
  set s : ℝ := Real.sqrt (2 * Real.pi / N) ^ ((m + 1) * (m + 1)) with hs
  have s0 : 0 < s := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have hbig : ((m + 1 : ℕ) : ℝ) ^ 2 + 1 ≤ N * ρ ^ 2 / (8 * (m + 1 : ℕ)) := by
    have e : N * ρ ^ 2 = N ^ (1 - δ / 4) := by
      rw [ρ2, sub_eq_add_neg, Real.rpow_add N0, Real.rpow_one]
    have h1 : 128 * T ^ 3 ≤ N ^ (1 - δ / 4) := by
      have h2 := beat (N := N) (C := 128) (c := 1) (d := t * 3) (a := 1 - δ / 4) N0 (by norm_num)
        (by rw [show 1 - δ / 4 - t * 3 = 1 - δ / 4 - 3 * t by ring]; exact E2')
      rw [one_mul] at h2
      rw [Tp]; exact_mod_cast h2
    rw [le_div_iff₀ (by positivity), e]
    refine le_trans ?_ h1
    have h3 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h4 := kpow 3
    have : (((m + 1 : ℕ) : ℝ) ^ 2 + 1) * (8 * (m + 1 : ℕ)) =
        8 * ((m + 1 : ℕ) : ℝ) ^ 3 + 8 * (m + 1 : ℕ) := by ring
    rw [this]
    norm_num at h4 h3 ⊢
    linarith
  have JB : Real.exp (-etaE (2 * n) (m + 1) ρ) / 2 * s ≤ J := by
    have h := (J_bounds (N := 2 * n) (m := m) hm (even_two_mul n) hNnat ρ0 h640).1
    rw [hJ]
    refine le_trans ?_ h
    have hGc : s ≤ Gc (m + 1) ((2 * n : ℕ) / 2) := by
      have d0 := det_Tm_pos hk3
      have d1 := det_Tm_le_one hk3
      unfold Gc
      rw [← hN, show Real.pi / (N / 2) = 2 * Real.pi / N by field_simp, ← hs]
      exact le_mul_of_one_le_left s0.le ((one_le_inv₀ d0).2 d1)
    have htail : tailE (2 * n) (m + 1) ρ ≤ 1 / 2 := by
      have hh2 : 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤ hh (m + 1) := by
        unfold GaussEstimate.hh
        rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have h2 : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
        rw [Real.exp_half]
        exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (1 : ℝ)])
      unfold tailE
      rw [← hN]
      refine (mul_le_mul (Real.exp_le_exp.2 (show -(N / 2 / 2 * hh (m + 1) * ρ ^ 2) ≤
        -(N * ρ ^ 2 / (8 * (m + 1 : ℕ))) from ?_)) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 ((m + 1) * (m + 1)))
        (by positivity) (Real.exp_nonneg _)).trans ?_
      · have := mul_le_mul_of_nonneg_left hh2 (show (0 : ℝ) ≤ N / 4 * ρ ^ 2 by positivity)
        rw [neg_le_neg_iff]
        calc N * ρ ^ 2 / (8 * (m + 1 : ℕ)) = N / 4 * ρ ^ 2 * (1 / (2 * (m + 1 : ℕ))) := by ring
          _ ≤ N / 4 * ρ ^ 2 * hh (m + 1) := this
          _ = N / 2 / 2 * hh (m + 1) * ρ ^ 2 := by ring
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h3 : -(N * ρ ^ 2 / (8 * (m + 1 : ℕ))) + (((m + 1) * (m + 1) : ℕ) : ℝ) * (1 / 2) ≤ -1 := by
        have e : (((m + 1) * (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
        rw [e]
        have := sq_nonneg (((m + 1 : ℕ) : ℝ))
        linarith
      refine (Real.exp_le_exp.2 h3).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (1 : ℝ) ≤ 2 ^ (2 * m + 1) := one_le_pow₀ one_le_two
    have h5 : s / 2 ≤ (1 - tailE (2 * n) (m + 1) ρ) * Gc (m + 1) ((2 * n : ℕ) / 2) := by
      have := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - tailE (2 * n) (m + 1) ρ by linarith) hGc s0.le (by linarith)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg (-etaE (2 * n) (m + 1) ρ))
    refine le_trans (le_of_eq (by ring)) (h6.trans (le_mul_of_one_le_left ?_ h4))
    exact mul_nonneg (Real.exp_nonneg _) (le_trans (by positivity) h5)
  have J0 : 0 < J := lt_of_lt_of_le (by positivity) JB
  have hfar : farB ≤ ε / 4 * J := by
    set K : ℕ := m + 1 with hK
    have KR : (3 : ℝ) ≤ K := kR
    have K0 : (0 : ℝ) < K := k0
    have hsq : Real.sqrt (6 * Real.pi * K) ^ (K * K) ≤ (3 * K * N : ℝ) ^ (K * K) * s := by
      rw [hs, ← mul_pow]
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _
      have h1 : (1 : ℝ) ≤ 3 * K * N := by
        have := mul_le_mul (show (1 : ℝ) ≤ 3 * K by linarith) N1 zero_le_one (by positivity)
        linarith
      have e : Real.sqrt (6 * Real.pi * K) = Real.sqrt (3 * K * N) * Real.sqrt (2 * Real.pi / N) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ h1 two_ne_zero
    have eta : etaE (2 * n) K ρ ≤ N * ρ ^ 2 / (2048 * K) := by
      unfold etaE
      rw [← hN]
      have h2 : Real.sqrt K ≤ K := by
        rw [Real.sqrt_le_left (by positivity)]; exact le_self_pow₀ (by linarith) two_ne_zero
      have h3 : (Real.sqrt K * ρ) ^ 3 ≤ (K : ℝ) ^ 2 * ρ ^ 3 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ρ0.le _)
        rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _), _root_.sq (K : ℝ)]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      have h81920 : 81920 * (K : ℝ) ^ 3 * ρ ≤ 1 := by
        have h1 : (K : ℝ) ^ 3 * ρ ≤ 8 * T ^ 3 * ρ :=
          mul_le_mul_of_nonneg_right ((kpow 3).trans_eq (by norm_num)) ρ0.le
        have h2 : T ^ 3 * ρ ≤ 1 / 1000000 := by
          have e1 : T ^ 3 * ρ = N ^ (-(δ / 8 - 3 * t)) := by
            rw [Tp, hρd, ← Real.rpow_add N0]; congr 1; push_cast; ring
          rw [e1]; exact E1'
        linarith
      rw [le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ N * 40 * (2048 * K) by positivity)
      have h5 := mul_le_mul_of_nonneg_left h81920 (show (0 : ℝ) ≤ N * ρ ^ 2 by positivity)
      calc N * (40 * (Real.sqrt K * ρ) ^ 3) * (2048 * K)
          = N * 40 * (2048 * K) * (Real.sqrt K * ρ) ^ 3 := by ring
        _ ≤ N * 40 * (2048 * K) * ((K : ℝ) ^ 2 * ρ ^ 3) := h4
        _ = N * ρ ^ 2 * (81920 * (K : ℝ) ^ 3 * ρ) := by ring
        _ ≤ N * ρ ^ 2 * 1 := h5
        _ = N * ρ ^ 2 := mul_one _
    have hdec : N * ρ ^ 2 / (1024 * K) ≤ (N - 1) * (gg / 2) := by
      have := mul_le_mul_of_nonneg_right (show N / 2 ≤ N - 1 by linarith)
        (show (0 : ℝ) ≤ gg / 2 by linarith)
      refine le_trans (le_of_eq ?_) this
      rw [hgg]; ring
    set X : ℝ := Real.log 2 + ((K * K : ℕ) : ℝ) * Real.log (3 * K * N) +
      (K / 2 + 2 - N * ρ ^ 2 / (2048 * K)) with hX
    have step1 : farB ≤ Real.exp X / 2 * (Real.exp (-etaE (2 * n) K ρ) / 2 * s) * 2 := by
      have hexp : Real.exp (-(N - 1) * (gg / 2) + K / 2 + 2) ≤
          Real.exp (K / 2 + 2 - N * ρ ^ 2 / (2048 * K)) * Real.exp (-etaE (2 * n) K ρ) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e1 : N * ρ ^ 2 / (1024 * K) = 2 * (N * ρ ^ 2 / (2048 * K)) := by ring
        rw [neg_mul]
        linarith
      rw [hfarB]
      refine (mul_le_mul hexp hsq (by positivity) (by positivity)).trans_eq ?_
      have e : Real.exp X = 2 * (3 * K * N : ℝ) ^ (K * K) * Real.exp (K / 2 + 2 - N * ρ ^ 2 / (2048 * K)) := by
        rw [hX, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos,
          Real.exp_log (by positivity)]
      rw [e]; ring
    have step2 : Real.exp X ≤ ε / 4 := by
      have Nd1 : 1 ≤ N ^ d := Real.one_le_rpow N1 (by linarith)
      have T2d : T ^ 2 ≤ N ^ d := by
        rw [Tp]; exact Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
      have Td : T ≤ N ^ d := le_trans (le_self_pow₀ T1 two_ne_zero) T2d
      have T2sN : T ^ 2 * Real.sqrt N ≤ N ^ d := by
        rw [Tp, Real.sqrt_eq_rpow, ← Real.rpow_add N0]
        exact Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
      have logN : Real.log N ≤ 2 * Real.sqrt N := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 N0)
        rw [Real.log_sqrt N0.le] at h
        linarith
      have l2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have kk2 : (K : ℝ) ^ 2 ≤ 4 * T ^ 2 := (kpow 2).trans_eq (by norm_num)
      have h1 : ((K * K : ℕ) : ℝ) * Real.log (3 * K * N) ≤ 28 * N ^ d := by
        have hKN : (K : ℝ) ≤ 2 * N := by
          have hTN : T ≤ N := by
            have := Real.rpow_le_rpow_of_exponent_le N1 (show t ≤ 1 by linarith)
            rwa [Real.rpow_one] at this
          linarith
        have hkN : 3 * (K : ℝ) * N ≤ 8 * N ^ 2 := by
          have := mul_le_mul_of_nonneg_right hKN N0.le
          have := mul_nonneg N0.le N0.le
          linarith
        have h2 : Real.log (3 * K * N) ≤ 3 + 4 * Real.sqrt N := by
          refine (Real.log_le_log (by positivity) hkN).trans ?_
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            Real.log_pow]
          push_cast; linarith
        have h3 : 0 ≤ Real.log (3 * K * N) := Real.log_nonneg (by
          have := mul_le_mul (show (1 : ℝ) ≤ 3 * K by linarith) N1 zero_le_one (by positivity)
          linarith)
        rw [Nat.cast_mul, ← _root_.sq]
        have h4 := mul_le_mul kk2 h2 h3 (by positivity)
        linarith
      have h5 : C * N ^ d ≤ N * ρ ^ 2 / (2048 * K) := by
        have h6 := beat (N := N) (C := C) (c := 1 / 4096) (d := d) (a := a) N0 C0 E4'
        refine h6.trans ?_
        have e1 : N ^ a = N * ρ ^ 2 / T := by
          rw [ρ2, eT, ha, Real.rpow_sub N0, sub_eq_add_neg, Real.rpow_add N0, Real.rpow_one]
        rw [e1, show 1 / 4096 * (N * ρ ^ 2 / T) = N * ρ ^ 2 / (2048 * (2 * T)) by field_simp; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hkT (by norm_num))
      have h7 : (K : ℝ) / 2 ≤ N ^ d := by
        have : (K : ℝ) ≤ 2 * T := hkT
        linarith
      have logε : -Real.log ε ≤ L * N ^ d :=
        (neg_le_abs _).trans (le_mul_of_one_le_right L0 Nd1)
      have l4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      have hXle : X ≤ Real.log (ε / 4) := by
        rw [Real.log_div hε.ne' (by norm_num), hX]
        rw [hC] at h5
        linarith
      refine (Real.exp_le_exp.2 hXle).trans_eq (Real.exp_log (by positivity))
    refine step1.trans ?_
    have h := mul_le_mul step2 JB (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h
    ring
  -- conclusion
  have sI := integral_add_compl ms wFi
  have sJ := integral_add_compl ms wi
  rw [Ig] at sI
  rw [Jg, ← hJ] at sJ
  set I := ∫ x : Mat (m + 1), wF W x with hI
  set If := ∫ x in (goodSet m ρ)ᶜ, wF W x with hIf
  set Jf := ∫ x in (goodSet m ρ)ᶜ, GaussEstimate.wt (2 * n) x with hJf
  have main : |I - Ex * J| ≤ ε * (Ex * J) := by
    set c : ℝ := 2 ^ (2 * m + 1) with hcdef
    have c0 : (0 : ℝ) ≤ c := by positivity
    have J1J : c * J1 ≤ J := by linarith
    have e : I - Ex * J = c * (I1 - Ex * J1) + (If - Ex * Jf) := by
      rw [← sI, ← sJ]; ring
    have h1 : |c * (I1 - Ex * J1)| ≤ ε / 2 * (Ex * J) := by
      rw [abs_mul, abs_of_nonneg c0]
      refine (mul_le_mul_of_nonneg_left near c0).trans ?_
      have := mul_le_mul_of_nonneg_left J1J (show 0 ≤ ε / 2 * Ex by positivity)
      linarith
    have h2 : |If - Ex * Jf| ≤ ε / 2 * (Ex * J) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ Ex) farJ0)]
      have h3 : |If| ≤ Ex * (ε / 4 * J) :=
        (farI.trans hfar).trans (le_mul_of_one_le_left (by positivity) Ex1)
      have h4 := mul_le_mul_of_nonneg_left (farJ.trans hfar) (show 0 ≤ Ex by linarith)
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- the sum over the labellings
  have S := sum_pms_integral (k := m + 1) (n := n) G rfl hNnat hg
  rw [integral_Phi_gw (k := m + 1) (fun u v => centred G g u v) hNnat (by omega), ← hW, ← hI] at S
  have Ie := Ik_eq (k := m + 1) (N := 2 * n) (even_two_mul n) hNnat (by omega)
  rw [← hJ] at Ie
  set Q : ℝ := Real.sqrt (((2 * n : ℕ) : ℝ) / (m + 1 : ℕ)) ^ ((m + 1) * (2 * n) + (m + 1) * (m + 1)) *
    Real.exp (-(((2 * n : ℕ) : ℝ) * (m + 1 : ℕ) / 2)) * ((m + 1) ! : ℝ) ^ (2 * n) with hQ
  set c2 : ℝ := Real.sqrt (2 * Real.pi) ^ ((m + 1) * (m + 1)) with hc2
  have c20 : 0 < c2 := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have Q0 : 0 < Q := by
    have h1 : 0 < Real.sqrt (((2 * n : ℕ) : ℝ) / (m + 1 : ℕ)) :=
      Real.sqrt_pos.2 (div_pos (by rw [← hN]; exact N0) k0)
    exact mul_pos (mul_pos (pow_pos h1 _) (Real.exp_pos _)) F0
  have pe : ((g : ℝ) / ((2 * n : ℕ) : ℝ)) = pp n g := rfl
  rw [pe] at S
  have pk : 0 < pp n g ^ (n * (m + 1)) := pow_pos p0 _
  have Ik0 : 0 < Ik (2 * n) (m + 1) := by
    refine pos_of_mul_pos_right (a := c2) ?_ c20.le
    rw [Ie]; exact mul_pos Q0 J0
  have ratio : (∑ σ : Fin (2 * n) → Perm (Fin (m + 1)), ((pms G (labP σ)).card : ℝ)) /
      (Ik (2 * n) (m + 1) * pp n g ^ (n * (m + 1)) * Ex) = I / (Ex * J) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    refine mul_left_cancel₀ c20.ne' ?_
    linear_combination (Ex * J) * S - (I * pp n g ^ (n * (m + 1)) * Ex) * Ie
  rw [ratio, div_sub_one (by positivity), abs_div, abs_of_pos (show 0 < Ex * J by positivity),
    div_le_iff₀ (by positivity)]
  exact main

end

end DenseHost.Blocks
