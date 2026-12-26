module

public import Intercalates.Cov.Config

@[expose] public section

/-!
# `StepMeanConc` (lemma 11 (a))

`Y^A = |cfg| / j^2 + L + Q`. For the mean, `Expansion` gives `B^A = |cfg| (1 - 1/n) / j^2 + O(n^(-2/5))` on a regular
history. For the variance, `E Q^2 = |cfg| / j^2 + O(n^(3/5))` and `E L^2` is small in average. Two different disjoint
sets `A, A'` follow by polarisation from `A ∪ A'`.
-/

namespace Intercalates.Cov

open Finset Equiv Filter
open Intercalates
open Schedules (Kern)
open scoped Topology

variable {n : ℕ} {A : Finset ℕ} {h : List (Perm (Fin n))}

/-! ## Common facts -/

theorem eventually_tail : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 5 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1 := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(h1.comp h2).eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn
  have e : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 100 = (n : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]; norm_num
  simpa only [Function.comp, e] using hn

theorem abs_E_sub_le (K : Kern (Perm (Fin n))) (k : ℕ) (f : List (Perm (Fin n)) → ℝ) (c : ℝ) :
    |K.E k f [] - c| ≤ K.E k (fun h => |f h - c|) [] := by
  have e : K.E k f [] - c = K.E k (fun h => f h - c) [] := by rw [Kern.E_sub, Kern.E_const]
  rw [e, abs_le, ← Kern.E_neg]
  exact ⟨Kern.E_mono K fun h _ => neg_abs_le _, Kern.E_mono K fun h _ => le_abs_self _⟩

structure Sizes (n t : ℕ) : Prop where
  large : (10000000000 : ℝ) ≤ n
  small : 1000 * (t : ℝ) ≤ n

theorem Sizes.j {t : ℕ} (s : Sizes n t) : 0 < (n : ℝ) - t ∧ (n : ℝ) / 2 ≤ (n : ℝ) - t ∧ (n : ℝ) - t ≤ n := by
  have := s.large
  have := s.small
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem inv_j_sq {t : ℕ} (s : Sizes n t) {x : ℝ} (hx : 0 ≤ x) : x / ((n : ℝ) - t) ^ 2 ≤ 4 * x / (n : ℝ) ^ 2 := by
  obtain ⟨j0, j1, -⟩ := s.j
  have n0 : (0 : ℝ) < n := by have := s.large; linarith
  rw [div_le_div_iff₀ (pow_pos j0 2) (pow_pos n0 2)]
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n / 2) j1 2
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * x)
  nlinarith only [this]

theorem sizes_of {t : ℕ} (b : Big n) (ht : t ≤ n / 1000) : Sizes n t := by
  have h1 : 10000000000 ≤ n := b.large
  have h2 : 1000 * t ≤ n := by omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem Y_ind {σ : Perm (Fin n)} (hσ : σ ∈ matchings (hostG h)) : YA A h σ = Qa A h 0 σ := by
  rw [YA_decomp (j := 0) hσ]
  unfold La
  simp

/-- `B^A` as a sum of probabilities. -/
theorem BA_eq : BA A h = ∑ α ∈ cfg A h, PrS (hostG h) {e1 h α, e2 h α} := by
  unfold BA
  rw [ex_congr (g := fun σ => Qa A h 0 σ) fun σ hσ => Y_ind hσ]
  unfold Qa
  rw [ex_sum]
  refine sum_congr rfl fun α _ => ?_
  unfold PrS
  refine ex_congr fun σ _ => ?_
  have e : (∀ e ∈ ({e1 h α, e2 h α} : Finset (Fin n × Fin n)), σ e.1 = e.2) ↔
      σ (e1 h α).1 = (e1 h α).2 ∧ σ (e2 h α).1 = (e2 h α).2 := by simp
  simp only [me, div_zero, sub_zero, e, ite_and]
  split_ifs <;> simp

theorem coef_cfg (q : ℝ) {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) :
    coef (hostG h) q {e1 h α, e2 h α} = q - 1 := by
  have ap := apart_e12 hα
  have ne : e1 h α ≠ e2 h α := fun x => ap.1 (by rw [x])
  have il := cfg_lt hα
  have u12 : ¬hostG h (e1 h α).1 (e2 h α).2 := row_used il α.2.1
  have u21 : ¬hostG h (e2 h α).1 (e1 h α).2 := row_used il α.2.2
  have eF2 : eF (hostG h) {e1 h α, e2 h α} = 2 := by
    unfold eF
    have s : (({e1 h α, e2 h α} : Finset _) ×ˢ ({e1 h α, e2 h α} : Finset _)).filter
        (fun p => p.1 ≠ p.2 ∧ ¬hostG h p.1.1 p.2.2) = {(e1 h α, e2 h α), (e2 h α, e1 h α)} := by
      ext p
      obtain ⟨a, b⟩ := p
      simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne, -⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (ha.trans hb.symm) hne
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb]
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ne, u12⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, ne.symm, u21⟩
    rw [s, card_pair fun x => ne (congrArg Prod.fst x)]
  unfold coef
  rw [eF2, card_pair ne]
  push_cast; ring

theorem matched_cfg {α : ℕ × (Fin n × Fin n)} (hα : α ∈ cfg A h) : Matched ({e1 h α, e2 h α} : Finset _) := by
  have ap := apart_e12 hα
  intro e he f hf ne
  rw [mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  exacts [absurd rfl ne, ap, ⟨ap.1.symm, ap.2.symm⟩, absurd rfl ne]

/-! ## Lemma 11 (a) -/

set_option maxHeartbeats 1600000 in
theorem stepMeanConc : StepMeanConc := by
  intro hExp hReg hOpp _
  obtain ⟨C1₀, n₁, exp⟩ := hExp
  obtain ⟨n₂, big⟩ := bigOf hReg
  obtain ⟨C2₀, n₃, opp⟩ := hOpp
  set C1 := max C1₀ 0 with hC1
  set C2 := max C2₀ 0 with hC2
  have C10 : 0 ≤ C1 := le_max_right _ _
  have C20 : 0 ≤ C2 := le_max_right _ _
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.1 eventually_tail
  obtain ⟨n₅, hn₅⟩ := exists_nat_ge (8 + 16 * C2)
  refine ⟨4 * C1 + 8 * C2 + 6, max (max n₁ n₂) (max n₃ (max n₄ n₅)), fun n hn A => ?_⟩
  have b := big n (by omega)
  obtain ⟨⟨v, hv⟩, hEV⟩ := opp n (by omega) A
  set bt : ℕ → ℝ := fun t => (aA A t * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + v t) / ((n : ℝ) - t) ^ 2 * (1 - 1 / n)
    with hbt
  refine ⟨bt, fun t ht => ?_⟩
  have s := sizes_of b ht
  obtain ⟨j0, j1, j2⟩ := s.j
  have nL := s.large
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have tn := s.small
  set a := aA A t with ha
  have a0 : 0 ≤ a := aA_nonneg _ _
  have at' : a ≤ t := aA_le _ _
  have an : a ≤ n := by linarith
  set j := (n : ℝ) - t with hj
  have inv1 : |1 - 1 / (n : ℝ)| ≤ 1 := by
    have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; exact n1
    have h2 : 0 ≤ 1 / (n : ℝ) := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have p95 : (n : ℝ) ^ ((9 : ℝ) / 5) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub n0]; norm_num
  have P0 : 0 < (n : ℝ) ^ (-(1 : ℝ) / 5) := Real.rpow_pos_of_pos n0 _
  have P1 : (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)
  have P2 : (1 : ℝ) / n ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  set EV := (qKern n).E t (VA A) [] with hEVd
  have vclose : |v t - EV| ≤ C2 * (n : ℝ) ^ ((9 : ℝ) / 5) := by
    rw [abs_sub_comm]
    refine (abs_E_sub_le _ _ _ _).trans ((hv t ht).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have EVclose : |EV - a * (t : ℝ) ^ 2 / 2| ≤ C2 * (a * ((t : ℝ) + 1)) :=
    (hEV t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg a0 (by linarith)))
  set E := a * ((t : ℝ) + 1) / (n : ℝ) ^ 2 with hE
  have E0 : 0 ≤ E := div_nonneg (mul_nonneg a0 (by linarith)) (sq_nonneg _)
  -- the value of the centring
  have val : |bt t - a / 2| ≤ (4 + 4 * C2) * E + 4 * C2 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    have split : bt t - a / 2 = a * (2 * n * t - (t : ℝ) ^ 2 - n) / (2 * n * j ^ 2) +
        (v t - EV) * (1 - 1 / n) / j ^ 2 + (EV - a * (t : ℝ) ^ 2 / 2) * (1 - 1 / n) / j ^ 2 := by
      have j0' : j ≠ 0 := j0.ne'
      simp only [hbt, ← ha, ← hj]
      rw [hj] at j0' ⊢
      field_simp
      ring
    have b1 : |a * (2 * n * t - (t : ℝ) ^ 2 - n) / (2 * n * j ^ 2)| ≤ 4 * E := by
      have num : |2 * (n : ℝ) * t - (t : ℝ) ^ 2 - n| ≤ 2 * n * ((t : ℝ) + 1) := by
        have h1 : (t : ℝ) ^ 2 ≤ n * t := by nlinarith
        have h2 := mul_nonneg n0.le t0
        exact abs_le.2 ⟨by nlinarith only [h1, h2, n0], by nlinarith only [h2, n0, sq_nonneg (t : ℝ)]⟩
      have D0 : 0 < 2 * (n : ℝ) * j ^ 2 := by positivity
      have s1 : |a * (2 * n * t - (t : ℝ) ^ 2 - n) / (2 * n * j ^ 2)| ≤ a * ((t : ℝ) + 1) / j ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg a0, abs_of_pos D0, div_le_div_iff₀ D0 (pow_pos j0 2)]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left num a0) (sq_nonneg j)
        nlinarith only [this]
      refine s1.trans ((inv_j_sq s (mul_nonneg a0 (by linarith))).trans (le_of_eq ?_))
      rw [hE]; ring
    have shrink : ∀ x B : ℝ, |x| ≤ B → |x * (1 - 1 / n) / j ^ 2| ≤ 4 * B / (n : ℝ) ^ 2 := by
      intro x B hx
      have B0 : 0 ≤ B := (abs_nonneg _).trans hx
      rw [abs_div, abs_of_pos (pow_pos j0 2), abs_mul]
      refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (inv_j_sq s B0)
      exact (mul_le_of_le_one_right (abs_nonneg _) inv1).trans hx
    have b2 := shrink _ _ vclose
    have b3 := shrink _ _ EVclose
    have e2 : 4 * (C2 * (n : ℝ) ^ ((9 : ℝ) / 5)) / (n : ℝ) ^ 2 = 4 * C2 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
      rw [← p95]; ring
    have e3 : 4 * (C2 * (a * ((t : ℝ) + 1))) / (n : ℝ) ^ 2 = 4 * C2 * E := by rw [hE]; ring
    rw [split]
    refine (abs_add_three _ _ _).trans ?_
    rw [e2] at b2
    rw [e3] at b3
    linarith
  refine ⟨?_, val.trans ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_right (show 4 + 4 * C2 ≤ 4 * C1 + 8 * C2 + 6 by linarith) E0
    have h2 := mul_le_mul_of_nonneg_right (show 4 * C2 ≤ 4 * C1 + 8 * C2 + 6 by linarith) P0.le
    have e : (4 * C1 + 8 * C2 + 6) * (a * ((t : ℝ) + 1) / (n : ℝ) ^ 2 + (n : ℝ) ^ (-(1 : ℝ) / 5)) =
        (4 * C1 + 8 * C2 + 6) * E + (4 * C1 + 8 * C2 + 6) * (n : ℝ) ^ (-(1 : ℝ) / 5) := by rw [hE]; ring
    rw [e]; linarith
  have E1 : E ≤ 1 := by
    rw [hE, div_le_one (pow_pos n0 2), sq]
    have : (t : ℝ) + 1 ≤ n := by linarith
    exact mul_le_mul an this (by linarith) n0.le
  have btn : |bt t| ≤ n := by
    have h1 := abs_sub_abs_le_abs_sub (bt t) (a / 2)
    rw [abs_of_nonneg (show 0 ≤ a / 2 by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left E1 (show 0 ≤ 4 + 4 * C2 by linarith)
    have h3 := mul_le_mul_of_nonneg_left P1 (show 0 ≤ 4 * C2 by linarith)
    have h4 : 8 + 16 * C2 ≤ n := hn₅.trans (by exact_mod_cast (show n₅ ≤ n by omega))
    linarith
  set g : List (Perm (Fin n)) → ℝ := fun h => 4 * C1 * (n : ℝ) ^ (-(1 : ℝ) / 5) + 4 / (n : ℝ) ^ 2 * |VA A h - v t|
    with hg
  have good : ∀ h : List (Perm (Fin n)), h.length = t → Good n h → |BA A h - bt t| ≤ g h := by
    intro h len gd
    have host := isHost_of_rect gd.1
    have reg := gd.2
    rw [len] at host reg
    obtain ⟨R1, RN, -⟩ := Rn_bounds b
    have tn' : 1000 * t ≤ n := by omega
    set c := ((cfg A h).card : ℝ) with hc
    have cle : c ≤ a * (n : ℝ) ^ 2 := by
      have := card_cfg_le (A := A) (h := h)
      rwa [len] at this
    have each : ∀ α ∈ cfg A h, |PrS (hostG h) {e1 h α, e2 h α} - (1 - 1 / n) / j ^ 2| ≤
        C1 * (Rn n / (n : ℝ) ^ 2) / j ^ 2 := by
      intro α hα
      have ap := apart_e12 hα
      have ne : e1 h α ≠ e2 h α := fun x => ap.1 (by rw [x])
      have sub : ({e1 h α, e2 h α} : Finset _) ⊆ edges (hostG h) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact e1_mem hα; exact e2_mem hα]
      have r := (exp n (by omega) (hostG h) t host tn' _ sub (matched_cfg hα) (by rw [card_pair ne]; norm_num)).2
        (Rn n) R1 RN reg
      rw [card_pair ne, coef_cfg _ hα, ← hj] at r
      have e : j ^ 2 * PrS (hostG h) {e1 h α, e2 h α} - 1 - ((t : ℝ) / n - 1) / j =
          j ^ 2 * (PrS (hostG h) {e1 h α, e2 h α} - (1 - 1 / n) / j ^ 2) := by
        have j0' : j ≠ 0 := j0.ne'
        have q : ((t : ℝ) / n - 1) / j = -(1 / n) := by
          rw [hj] at j0' ⊢; field_simp; ring
        rw [q]; field_simp; ring
      rw [e, abs_mul, abs_of_pos (pow_pos j0 2)] at r
      rw [le_div_iff₀ (pow_pos j0 2), mul_comm]
      exact r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have sumb : |BA A h - c * ((1 - 1 / n) / j ^ 2)| ≤ c * (C1 * (Rn n / (n : ℝ) ^ 2) / j ^ 2) := by
      rw [BA_eq, show c * ((1 - 1 / (n : ℝ)) / j ^ 2) = ∑ α ∈ cfg A h, (1 - 1 / (n : ℝ)) / j ^ 2 by
        rw [sum_const, nsmul_eq_mul], ← sum_sub_distrib,
        show c * (C1 * (Rn n / (n : ℝ) ^ 2) / j ^ 2) = ∑ α ∈ cfg A h, C1 * (Rn n / (n : ℝ) ^ 2) / j ^ 2 by
        rw [sum_const, nsmul_eq_mul]]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
    have small : c * (C1 * (Rn n / (n : ℝ) ^ 2) / j ^ 2) ≤ 4 * C1 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
      have R0 : 0 ≤ Rn n := by linarith
      have h1 : c * (C1 * (Rn n / (n : ℝ) ^ 2) / j ^ 2) = C1 * (Rn n / (n : ℝ) ^ 2) * (c / j ^ 2) := by ring
      have h2 : c / j ^ 2 ≤ 4 * a := by
        refine (inv_j_sq s (Nat.cast_nonneg _)).trans ?_
        rw [div_le_iff₀ (pow_pos n0 2)]; linarith
      have h3 : Rn n / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := by
        have e : Rn n / (n : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 5) := by
          unfold Rn
          rw [show (-(2 : ℝ) / 5) = 3 / 5 - 1 by norm_num, Real.rpow_sub n0, Real.rpow_one]
        rw [e]; exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
      rw [h1]
      refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left an (by norm_num)))
        (mul_nonneg C10 (div_nonneg R0 (sq_nonneg _)))).trans ?_
      have e : C1 * (Rn n / (n : ℝ) ^ 2) * (4 * n) = 4 * C1 * (Rn n / n) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h3 (by linarith)
    have other : |c * ((1 - 1 / n) / j ^ 2) - bt t| ≤ 4 / (n : ℝ) ^ 2 * |VA A h - v t| := by
      have cc : c = a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + VA A h := by
        have := card_cfg (A := A) gd.1
        rwa [len] at this
      have e : c * ((1 - 1 / n) / j ^ 2) - bt t = (VA A h - v t) * (1 - 1 / n) / j ^ 2 := by
        simp only [hbt, ← ha, ← hj, cc]; ring
      rw [e, abs_div, abs_of_pos (pow_pos j0 2), abs_mul]
      refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) inv1) (sq_nonneg _)).trans ?_
      exact (inv_j_sq s (abs_nonneg _)).trans (le_of_eq (by ring))
    refine (abs_sub_le _ (c * ((1 - 1 / n) / j ^ 2)) _).trans ?_
    exact add_le_add (sumb.trans small) other
  have bad : ∀ h : List (Perm (Fin n)), h.length = t → Rect h → |BA A h - bt t| ≤ 2 * (n : ℝ) ^ 3 := by
    intro h len _
    have cle : ((cfg A h).card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := card_cfg_le (A := A) (h := h)
      rw [len] at this
      refine this.trans ?_
      rw [pow_succ (n : ℝ) 2, mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right an (sq_nonneg _)
    have B0 : 0 ≤ BA A h := by rw [BA_eq]; exact sum_nonneg fun _ _ => PrS_nonneg _
    have B1 : BA A h ≤ (cfg A h).card := by
      rw [BA_eq]
      refine (sum_le_sum fun α _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_one]))
      unfold PrS ex
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      refine (sum_le_sum fun σ _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_one]))
      split_ifs <;> norm_num
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg B0]
    have : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ n1 (by norm_num)
    linarith
  have main := E_good_le b ht _ g (2 * (n : ℝ) ^ 3) (by positivity)
    (fun h => add_nonneg (mul_nonneg (by linarith) P0.le) (mul_nonneg (by positivity) (abs_nonneg _))) good bad
  have Eg : (qKern n).E t g [] ≤ 4 * C1 * (n : ℝ) ^ (-(1 : ℝ) / 5) + 4 * C2 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    rw [hg, Kern.E_add, Kern.E_const, Kern.E_mul]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_left ((hv t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C2₀ 0)
      (by positivity))) (by positivity)).trans (le_of_eq ?_)
    rw [← hC2, ← p95]; ring
  have tail : 2 * (n : ℝ) ^ 3 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    have h1 := hn₄ n (by omega)
    set x := Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20))
    have h2 : (n : ℝ) ^ 3 * x ≤ 1 / n := by
      rw [le_div_iff₀ n0]
      have h3 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ n1 (by norm_num)
      have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(n : ℝ) ^ ((1 : ℝ) / 20))).le
      nlinarith only [this, h1]
    nlinarith only [h2, P2]
  have h6 := mul_nonneg C10 P0.le
  have h7 := mul_nonneg C20 P0.le
  nlinarith only [main, Eg, tail, h6, h7, P0]

end Intercalates.Cov
