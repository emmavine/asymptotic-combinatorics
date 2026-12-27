module

public import HamRows.Reveal.Lower
public import HamRows.Reveal.Cycles

/-!
# Proposition 4.1

As long as no cycle is closed and no bound has failed (`Fine`), a step with `M ≤ X = c₀ n` remaining columns multiplies the probability
by at most `1 - (1 - δ / 2) k / M`. The weight is `(X / min (M + 1, X))^((1 - δ) k)`.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates Filter
open Schedules (Kern)
open scoped Classical Topology

noncomputable section

variable {n : ℕ} {G : Fin n → Fin n → Prop} {l : List (Stp n)} {h : List (Perm (Fin n))} {R : Finset ℕ}

/-- No bound has failed so far. -/
def Fine (κ δ X : ℝ) (G : Fin n → Fin n → Prop) (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : Prop :=
  ∀ s ≤ l.length, RegAt κ G (l.take s) ∧ (((n - s : ℕ) : ℝ) ≤ X → ∀ r ∈ R, (forb G (row h r) (l.take s) : ℝ) ≤ δ / 5 * ((n - s : ℕ) : ℝ)) ∧
    (coin h R (l.take s) : ℝ) ≤ δ / 5 * (R.card * ((n - s : ℕ) : ℝ))

theorem Fine.of_append {κ δ X : ℝ} {a : Stp n} (f : Fine κ δ X G h R (l ++ [a])) : Fine κ δ X G h R l := by
  intro s hs
  have := f s (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hs] at this

theorem Fine.at_ {κ δ X : ℝ} (f : Fine κ δ X G h R l) (ok : Ok G l) : RegAt κ G l ∧
    (((st l).1.card : ℝ) ≤ X → ∀ r ∈ R, (forb G (row h r) l : ℝ) ≤ δ / 5 * (st l).1.card) ∧
      (coin h R l : ℝ) ≤ δ / 5 * (R.card * (st l).1.card) := by
  have := f l.length le_rfl
  rw [List.take_length] at this
  have e : n - l.length = (st l).1.card := by have := ok.1; omega
  rwa [e] at this

theorem open_split {a : Stp n} (o : Open_ h R (l ++ [a])) : Open_ h R l ∧ ¬Closes h R l a := by
  constructor
  · intro s b hb
    have hs : s < l.length := by
      by_contra q
      rw [List.getElem?_eq_none (by omega)] at hb
      exact absurd hb (by simp)
    have := o s b (by rw [List.getElem?_append_left hs]; exact hb)
    rwa [List.take_append_of_le_length hs.le] at this
  · have := o l.length a (by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
    rwa [List.take_left] at this

/-! ## The potential -/

/-- `log (min (M + 1, X))`. -/
def lm (X M : ℝ) : ℝ := Real.log (min (M + 1) X)

theorem lm_step {X M : ℝ} (hX : 0 < X) (hM : 1 < M) : lm X M ≤ lm X (M - 1) + if M ≤ X then 1 / M else 0 := by
  unfold lm
  rw [sub_add_cancel]
  split_ifs with q
  · rw [min_eq_left q]
    have a : Real.log (min (M + 1) X) ≤ Real.log (M + 1) := Real.log_le_log (lt_min (by linarith) hX) (min_le_left _ _)
    have b := Real.log_le_sub_one_of_pos (show 0 < (M + 1) / M by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at b
    have e : (M + 1) / M - 1 = 1 / M := by field_simp; ring
    linarith
  · push Not at q
    rw [min_eq_right q.le, min_eq_right (by linarith), add_zero]

def potO (κ δ X p : ℝ) (G : Fin n → Fin n → Prop) (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : ℝ :=
  if Open_ h R l ∧ Fine κ δ X G h R l then Real.exp (p * (Real.log X - lm X (st l).1.card)) else 0

theorem potO_dec {κ δ X : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (hX : 0 < X)
    (ok : Ok G l) (hl : l.length < n) (ag : ∀ r ∈ R, Agr (row h r) l) (hM : (1001 : ℝ) ≤ ((st l).1.card : ℝ)) :
    (rKern G).mean (fun a => potO κ δ X ((1 - δ) * R.card) G h R (l ++ [a])) l ≤ potO κ δ X ((1 - δ) * R.card) G h R l := by
  by_cases good : Open_ h R l ∧ Fine κ δ X G h R l
  swap
  · refine (mean_le_mn (f := fun _ _ => 0) ok hl fun x hx y hy _ => ?_).trans ((mn_const ok hl 0).le.trans ?_)
    · unfold potO; rw [if_neg fun q => good ⟨(open_split q.1).1, q.2.of_append⟩]
    · unfold potO; rw [if_neg good]
  have big : 1000 ≤ (st l).1.card := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ (st l).1.card)
  obtain ⟨reg, fb, co⟩ := good.2.at_ ok
  set M : ℝ := (((st l).1.card : ℕ) : ℝ) with hMd
  set k : ℝ := ((R.card : ℕ) : ℝ) with hk
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  set p := (1 - δ) * k with hp
  have p0 : 0 ≤ p := mul_nonneg (by linarith) k0
  set E := Real.exp (p * (Real.log X - lm X (M - 1))) with hE
  refine (mean_le_mn (f := fun x y => E * (1 + -1 * if ∃ r ∈ R, bet (row h r) l x = y then 1 else 0)) ok hl fun x hx y hy g => ?_).trans ?_
  · unfold potO
    split_ifs with c q q
    · exact absurd (by obtain ⟨r, hr, e⟩ := q; exact ⟨r, hr, x, y, rfl, e⟩) (open_split c.1).2
    · rw [card_next y hx, ← hMd]; linarith
    · linarith
    · have := Real.exp_pos (p * (Real.log X - lm X (M - 1))); linarith
  · rw [mn_mul, mn_add, mn_const ok hl, mn_mul]
    unfold potO
    rw [if_pos good, ← hMd]
    have M0 : 0 < M := by linarith
    have bound : 1 + -1 * mn G l (fun x y => if ∃ r ∈ R, bet (row h r) l x = y then 1 else 0) ≤
        Real.exp (-(p * if M ≤ X then 1 / M else 0)) := by
      split_ifs with q
      · have a := close_ge hδ hδ1 h0 h1 hκδ h R reg big ok ag (fb q) co
        rw [← hMd, ← hk] at a
        refine le_trans ?_ (Real.add_one_le_exp _)
        have b : p * (1 / M) ≤ (1 - δ / 2) * k / M := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) k0) M0.le
        linarith
      · rw [mul_zero, neg_zero, Real.exp_zero]
        have : 0 ≤ mn G l (fun x y => if ∃ r ∈ R, bet (row h r) l x = y then 1 else 0) :=
          div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg prE_nonneg (by dsimp only; split_ifs <;> norm_num)) (Nat.cast_nonneg _)
        linarith
    refine (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (lm_step (M := M) hX (by linarith)) p0
    linarith

/-- The probability that no cycle is closed and that no bound fails. -/
theorem open_fine {κ δ c₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (hc : 0 < c₀)
    (hc1 : c₀ ≤ 1) (hn : 0 < n) (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) {m : ℕ} (hm : 1000 ≤ m) (hmn : m ≤ n) :
    (rKern G).pr (n - m) (fun l => Open_ h R l ∧ Fine κ δ (c₀ * n) G h R l) ≤ (2 / c₀ * m / n) ^ ((1 - δ) * R.card) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  set X := c₀ * n with hXd
  have X0 : 0 < X := mul_pos hc n0
  set p := (1 - δ) * (R.card : ℝ) with hp
  have p0 : 0 ≤ p := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine (tail_le (rKern G) (I := fun l => Ok G l ∧ ∀ r ∈ R, Agr (row h r) l) (φ := potO κ δ X p G h R) (n - m)
    ⟨ok_nil ne, fun r _ => agr_nil⟩ (fun l a hl i q => ⟨ok_step i.1 (by omega) q, fun r hr => (agr_step (Nat.sub_le n m) l a hl ⟨i.1, i.2 r hr⟩ q).2⟩)
    (fun l hl i => potO_dec hδ hδ1 h0 h1 hκδ X0 i.1 (by omega) i.2 ?_) (fun l => ?_)
    (w := Real.exp (-(p * (Real.log X - lm X m)))) (Real.exp_pos _).le fun l hl i q => ?_).trans ?_
  · exact_mod_cast (by have := i.1.1; omega : 1001 ≤ (st l).1.card)
  · unfold potO; split_ifs <;> positivity
  · have e : ((st l).1.card : ℝ) = m := by exact_mod_cast (by have := i.1.1; omega : (st l).1.card = m)
    unfold potO
    rw [if_pos q, e, ← Real.exp_add]; simp
  · have st0 : potO κ δ X p G h R [] ≤ 1 := by
      unfold potO
      split_ifs
      · rw [st_nil, card_univ, Fintype.card_fin]
        have : lm X n = Real.log X := by
          unfold lm; rw [min_eq_right]; rw [hXd]; nlinarith
        rw [this]; simp
      · norm_num
    refine (mul_le_mul_of_nonneg_left st0 (Real.exp_pos _).le).trans ?_
    have a0 : 0 < min ((m : ℝ) + 1) X := lt_min (by linarith) X0
    have e : Real.exp (-(p * (Real.log X - lm X m))) = (min ((m : ℝ) + 1) X / X) ^ p := by
      rw [Real.rpow_def_of_pos (div_pos a0 X0), Real.log_div a0.ne' X0.ne']
      unfold lm; congr 1; ring
    rw [mul_one, e]
    refine Real.rpow_le_rpow (by positivity) ?_ p0
    rw [div_le_iff₀ X0]
    have : 2 / c₀ * m / n * X = 2 * m := by rw [hXd]; field_simp
    rw [this]
    exact (min_le_left _ _).trans (by linarith)

/-! ## The proposition -/

theorem pr_union {α : Type} [Fintype α] (K : Kern α) (T : ℕ) {ι : Type*} (I : Finset ι) (O P1 P3 P4 : List α → Prop) (P2 : ι → List α → Prop)
    (H : ∀ l, l.length = T → O l → P1 l ∨ (∃ r ∈ I, P2 r l) ∨ P3 l ∨ P4 l) :
    K.pr T O ≤ K.pr T P1 + ∑ r ∈ I, K.pr T (P2 r) + K.pr T P3 + K.pr T P4 := by
  unfold Kern.pr
  rw [← Kern.E_sum, ← Kern.E_add, ← Kern.E_add, ← Kern.E_add]
  refine Kern.E_mono _ fun l hl => ?_
  have hl : l.length = T := by simpa using hl
  have z : ∀ P : Prop, (0 : ℝ) ≤ if P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have zs : 0 ≤ ∑ r ∈ I, if P2 r l then (1 : ℝ) else 0 := sum_nonneg fun r _ => z _
  have z1 := z (P1 l)
  have z3 := z (P3 l)
  have z4 := z (P4 l)
  by_cases o : O l
  swap
  · rw [if_neg o]; linarith
  rw [if_pos o]
  rcases H l hl o with q | ⟨r, hr, q⟩ | q | q
  · rw [if_pos q]; linarith
  · have a : (1 : ℝ) ≤ ∑ r ∈ I, if P2 r l then (1 : ℝ) else 0 :=
      le_trans (by rw [if_pos q]) (single_le_sum (f := fun r => if P2 r l then (1 : ℝ) else 0) (fun r _ => z _) hr)
    linarith
  · rw [if_pos q]; linarith
  · rw [if_pos q]; linarith

theorem num_joint {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, 1000 ≤ (n : ℝ) ^ δ ∧ (n : ℝ) ^ 3 * (n + 2) ≤ Real.exp (c * (n : ℝ) ^ δ) := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : ∀ᶠ n : ℕ in atTop, 1000 ≤ (n : ℝ) ^ δ := ((tendsto_rpow_atTop hδ).comp cast).eventually_ge_atTop 1000
  have b : ∀ᶠ n : ℕ in atTop, Real.log n ≤ c / 5 * (n : ℝ) ^ δ := by
    have := (isLittleO_log_rpow_atTop hδ).def (show (0 : ℝ) < c / 5 by positivity)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun N h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  obtain ⟨n₀, H⟩ := eventually_atTop.1 (a.and (b.and (eventually_ge_atTop 4)))
  refine ⟨max n₀ 4, le_max_right _ _, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H n ((le_max_left _ _).trans hn)
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast h3
  refine ⟨h1, ?_⟩
  calc (n : ℝ) ^ 3 * (n + 2) ≤ (n : ℝ) ^ 3 * n ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = Real.exp (5 * Real.log n) := by
        rw [show (5 : ℝ) * Real.log n = ((5 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **Proposition 4.1.** -/
theorem stepJoint : StepJoint := by
  intro H1 H2 H3 H4 δ hδ hδ1 κ hκ h1 hκδ
  obtain ⟨c1, c1p, n1, A1⟩ := H2 κ hκ h1
  obtain ⟨c₀', c₀p, c2, c2p, n2, A2⟩ := H3 δ hδ hδ1 κ hκ h1 hκδ
  obtain ⟨c3, c3p, n3, A3⟩ := H4 δ hδ hδ1 κ hκ h1
  set c := min c1 (min c2 c3) with hc
  have cp : 0 < c := lt_min c1p (lt_min c2p c3p)
  set c₀ := min c₀' 1 with hc₀
  have c₀p' : 0 < c₀ := lt_min c₀p one_pos
  obtain ⟨n4, n44, A4⟩ := num_joint (δ := δ) (c := c / 2) hδ (by positivity)
  refine ⟨min (c / 2) 1, lt_min (by positivity) one_pos, 2 / c₀, by positivity, max (max n1 n2) (max n3 n4),
    fun n hn h hh ht m hm1 hm2 R hR hRn hk => ?_⟩
  have N1 : n1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have N2 : n2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have N3 : n3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have N4 : n4 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨B1, B2⟩ := A4 n N4
  have n0 : 0 < n := by omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  have m1 : 1000 ≤ m := by exact_mod_cast B1.trans hm1
  have mn : m ≤ n := by
    have : (m : ℝ) ≤ n := hm2.trans (by nlinarith [min_le_right (c / 2) 1])
    exact_mod_cast this
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ne := rect_matching hh (two_len h1 n0 ht)
  set G := hostG h with hG
  -- the three kinds of failures
  set E := Real.exp (-(c * m)) with hE
  have E1 : ∀ c' : ℝ, c ≤ c' → (n : ℝ) ^ 3 * Real.exp (-(c' * m)) ≤ (n : ℝ) ^ 3 * E := fun c' hc' =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  set P1 : List (Stp n) → Prop := fun l => ∃ s ≤ n - m, ¬RegAt κ G (l.take s)
  set P2 : ℕ → List (Stp n) → Prop := fun r l => ∃ s ≤ n - m, (∀ s' ≤ s, RegAt κ G (l.take s')) ∧ ((n - s : ℕ) : ℝ) ≤ c₀' * n ∧
    δ / 5 * ((n - s : ℕ) : ℝ) < forb G (row h r) (l.take s)
  set P3 : List (Stp n) → Prop := fun l => ∃ s ≤ n - m, (∀ s' ≤ s, RegAt κ G (l.take s')) ∧
    δ / 5 * (R.card * ((n - s : ℕ) : ℝ)) < coin h R (l.take s)
  have F1 : (rKern G).pr (n - m) P1 ≤ (n : ℝ) ^ 3 * E := (A1 n N1 h hh ht m mn).trans (E1 _ (min_le_left _ _))
  have F2 : ∀ r ∈ R, (rKern G).pr (n - m) (P2 r) ≤ (n : ℝ) ^ 3 * E := fun r hr =>
    (A2 n N2 h hh ht r (mem_range.1 (hR hr)) m mn).trans (E1 _ ((min_le_right _ _).trans (min_le_left _ _)))
  have F3 : (rKern G).pr (n - m) P3 ≤ (n : ℝ) ^ 3 * E :=
    (A3 n N3 h hh ht R hR m mn hk).trans (E1 _ ((min_le_right _ _).trans (min_le_right _ _)))
  have F4 := open_fine (h := h) (R := R) hδ hδ1 hκ.le h1 hκδ c₀p' (min_le_right _ _) n0 ne m1 mn
  have split : (rKern G).pr (n - m) (Open_ h R) ≤ (rKern G).pr (n - m) P1 + ∑ r ∈ R, (rKern G).pr (n - m) (P2 r) +
      (rKern G).pr (n - m) P3 + (rKern G).pr (n - m) (fun l => Open_ h R l ∧ Fine κ δ (c₀ * n) G h R l) := by
    refine pr_union _ _ _ _ _ _ _ _ fun l hl o => ?_
    by_cases q1 : P1 l
    · exact .inl q1
    by_cases q2 : ∃ r ∈ R, P2 r l
    · exact .inr (.inl q2)
    by_cases q3 : P3 l
    · exact .inr (.inr (.inl q3))
    refine .inr (.inr (.inr ⟨o, ?_⟩))
    have reg : ∀ s ≤ n - m, RegAt κ G (l.take s) := fun s hs => by
      by_contra q; exact q1 ⟨s, hs, q⟩
    intro s hs
    rw [hl] at hs
    refine ⟨reg s hs, fun hX r hr => ?_, ?_⟩
    · by_contra q
      refine q2 ⟨r, hr, s, hs, fun s' hs' => reg s' (hs'.trans hs), hX.trans ?_, not_le.1 q⟩
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) n0r.le
    · by_contra q
      exact q3 ⟨s, hs, fun s' hs' => reg s' (hs'.trans hs), not_le.1 q⟩
  refine (H1 n h hh R hR (n - m) (by omega)).trans (split.trans ?_)
  have cardR : (R.card : ℝ) ≤ n := by
    have a : R.card ≤ h.length := by have := card_le_card hR; rwa [card_range] at this
    have b : (h.length : ℝ) ≤ n := ht.trans (by nlinarith)
    exact (Nat.cast_le.2 a).trans b
  have T0 : 0 ≤ (n : ℝ) ^ 3 * E := by positivity
  have total : (n : ℝ) ^ 3 * E + ∑ r ∈ R, (rKern G).pr (n - m) (P2 r) + (n : ℝ) ^ 3 * E ≤ Real.exp (-(min (c / 2) 1 * m)) := by
    have s := sum_le_sum F2
    rw [sum_const, nsmul_eq_mul] at s
    have s' := mul_le_mul_of_nonneg_right cardR T0
    have g : (n : ℝ) ^ 3 * (n + 2) ≤ Real.exp (c / 2 * m) := B2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hm1 (by positivity)))
    have g' := mul_le_mul_of_nonneg_right g (Real.exp_pos (-(c * m))).le
    rw [← Real.exp_add] at g'
    have g'' : Real.exp (c / 2 * m + -(c * m)) ≤ Real.exp (-(min (c / 2) 1 * m)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right (min_le_left (c / 2) 1) m0
      linarith
    rw [← hE] at g'
    linarith
  linarith

end

end HamRows.Reveal
