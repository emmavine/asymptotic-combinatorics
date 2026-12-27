module

public import HamRows.Reveal.Forbidden

/-!
# The coincidences

A step creates at most `2 |S|` coincidences, where `S` is the set of the rows `i` such that the new end of a path of `i` meets the end of
another row (`coin_step`), and each row is in `S` with probability at most `1.02 k / M`. So the exponential of `Ψ / (2 k)` grows by a
factor at most `exp (2.04 k / M)` at each step, in total `(n / m)^(2.04 k)`. The decrease of `Ψ` is not needed.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n : ℕ} {G : Fin n → Fin n → Prop} {l : List (Stp n)} {h : List (Perm (Fin n))} {R : Finset ℕ}

/-- The rows whose new end meets another row. -/
def meet (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) (x y : Fin n) : Finset ℕ :=
  R.filter fun i => ∃ r ∈ R, r ≠ i ∧ bet (row h r) l ((bet (row h i) l).symm y) = bet (row h i) l x

/-- The pairs (column, row) in a coincidence. -/
def Coi (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) (p : Fin n × ℕ) : Prop :=
  ∃ r ∈ R, r ≠ p.2 ∧ bet (row h r) l p.1 = bet (row h p.2) l p.1

theorem coin_eq (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : coin h R l = (((st l).1 ×ˢ R).filter (Coi h R l)).card := by
  unfold coin; exact congrArg card (filter_congr fun p _ => Iff.rfl)

/-- A new coincidence: the row `i` or the other row has a new end. -/
theorem new_cases {x y : Fin n} {p : Fin n × ℕ} (hp : p.2 ∈ R) (cx : p.1 ≠ x) (new : Coi h R (l ++ [some (x, y)]) p) (old : ¬Coi h R l p) :
    (p.1 = (bet (row h p.2) l).symm y ∧ p.2 ∈ meet h R l x y) ∨
      ∃ r ∈ meet h R l x y, p.1 = (bet (row h r) l).symm y ∧ bet (row h p.2) l p.1 = bet (row h r) l x := by
  obtain ⟨c, i⟩ := p
  obtain ⟨r, hr, ne, e⟩ := new
  dsimp only at hp cx ne e ⊢
  rw [bet_some, bet_some] at e
  have old : bet (row h r) l c ≠ bet (row h i) l c := fun q => old ⟨r, hr, ne, q⟩
  by_cases hi : bet (row h i) l c = y
  · have hr' : bet (row h r) l c ≠ y := fun q => old (q.trans hi.symm)
    rw [rep_other cx hr', rep_end hi] at e
    have ci : c = (bet (row h i) l).symm y := by rw [← hi, symm_apply_apply]
    exact .inl ⟨ci, mem_filter.2 ⟨hp, r, hr, ne, by rw [← ci]; exact e⟩⟩
  · by_cases hr' : bet (row h r) l c = y
    · rw [rep_other cx hi, rep_end hr'] at e
      have cr : c = (bet (row h r) l).symm y := by rw [← hr', symm_apply_apply]
      exact .inr ⟨r, mem_filter.2 ⟨hr, i, hp, ne.symm, by rw [← cr]; exact e.symm⟩, cr, e.symm⟩
    · rw [rep_other cx hi, rep_other cx hr'] at e
      exact absurd e old

theorem coin_step (x y : Fin n) : coin h R (l ++ [some (x, y)]) ≤ coin h R l + 2 * (meet h R l x y).card := by
  rw [coin_eq, coin_eq, st_some]
  dsimp only
  set P := (st l).1 ×ˢ R with hP
  set S := meet h R l x y with hS
  set N := (((st l).1.erase x) ×ˢ R).filter fun p => Coi h R (l ++ [some (x, y)]) p ∧ ¬Coi h R l p with hN
  have cover : (((st l).1.erase x) ×ˢ R).filter (Coi h R (l ++ [some (x, y)])) ⊆ P.filter (Coi h R l) ∪ N := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    by_cases o : Coi h R l p
    · obtain ⟨a, b⟩ := mem_product.1 h1
      exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨(mem_erase.1 a).2, b⟩, o⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, o⟩)
  have facts : ∀ p ∈ N, p.2 ∈ R ∧ ¬Coi h R l p ∧ ((p.1 = (bet (row h p.2) l).symm y ∧ p.2 ∈ S) ∨
      ∃ r ∈ S, p.1 = (bet (row h r) l).symm y ∧ bet (row h p.2) l p.1 = bet (row h r) l x) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
    obtain ⟨a, b⟩ := mem_product.1 h1
    exact ⟨b, h3, new_cases b (mem_erase.1 a).1 h2 h3⟩
  have n1 : (N.filter fun p => p.1 = (bet (row h p.2) l).symm y ∧ p.2 ∈ S).card ≤ S.card := by
    refine card_le_card_of_injOn (fun p => p.2) (fun p hp => (mem_filter.1 (mem_coe.1 hp)).2.2) fun p hp q hq e => ?_
    have a := (mem_filter.1 (mem_coe.1 hp)).2.1
    have b := (mem_filter.1 (mem_coe.1 hq)).2.1
    have e : p.2 = q.2 := e
    exact Prod.ext (by rw [a, b, e]) e
  have n2 : (N.filter fun p => ¬(p.1 = (bet (row h p.2) l).symm y ∧ p.2 ∈ S)).card ≤ S.card := by
    refine card_le_card_of_forall_subsingleton
      (fun p r => p.1 = (bet (row h r) l).symm y ∧ bet (row h p.2) l p.1 = bet (row h r) l x) (fun p hp => ?_) fun r _ p hp q hq => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact (facts p h1).2.2.resolve_left h2
    · obtain ⟨p1, p2, p3⟩ := hp
      obtain ⟨q1, q2, q3⟩ := hq
      have fp := facts p (mem_filter.1 p1).1
      have fq := facts q (mem_filter.1 q1).1
      have c : p.1 = q.1 := p2.trans q2.symm
      refine Prod.ext c ?_
      by_contra ne
      exact fp.2.1 ⟨q.2, fq.1, fun e => ne e.symm, by rw [p3, c, q3]⟩
  have tot := card_filter_add_card_filter_not (s := N) (fun p : Fin n × ℕ => p.1 = (bet (row h p.2) l).symm y ∧ p.2 ∈ S)
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

/-- The mean number of the rows which meet another row. -/
theorem meet_mean {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card) (ok : Ok G l) :
    mn G l (fun x y => ((meet h R l x y).card : ℝ)) ≤ 51 / 50 * (R.card : ℝ) ^ 2 / (st l).1.card := by
  have e : ∀ x y, ((meet h R l x y).card : ℝ) =
      ∑ i ∈ R, if (∃ r ∈ R, r ≠ i ∧ bet (row h r) l ((bet (row h i) l).symm y) = bet (row h i) l x) then 1 else 0 := fun x y => by
    unfold meet; rw [sum_boole]
  simp only [e]
  rw [mn_sum]
  have one : ∀ i ∈ R, mn G l (fun x y => if (∃ r ∈ R, r ≠ i ∧ bet (row h r) l ((bet (row h i) l).symm y) = bet (row h i) l x) then 1 else 0) ≤
      51 / 50 * R.card / (st l).1.card := by
    intro i _
    refine mn_ind_le h0 h1 reg big ok _ fun x _ => Nat.cast_le.2 ?_
    refine le_trans (card_le_card (t := R.image fun r => bet (row h i) l ((bet (row h r) l).symm (bet (row h i) l x))) fun y hy => ?_)
      card_image_le
    obtain ⟨r, hr, _, q⟩ := (mem_filter.1 hy).2
    refine mem_image.2 ⟨r, hr, ?_⟩
    rw [← q, symm_apply_apply, apply_symm_apply]
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]; ring

/-! ## The potential -/

def potC (κ m : ℝ) (G : Fin n → Fin n → Prop) (h : List (Perm (Fin n))) (R : Finset ℕ) (l : List (Stp n)) : ℝ :=
  if Good κ G l then Real.exp (coin h R l / (2 * R.card) + 51 / 25 * R.card * (Real.log (st l).1.card - Real.log m)) else 0

theorem potC_dec {κ m : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (hR : R.Nonempty) (ok : Ok G l) (hl : l.length < n)
    (hM : (1001 : ℝ) ≤ ((st l).1.card : ℝ)) : (rKern G).mean (fun a => potC κ m G h R (l ++ [a])) l ≤ potC κ m G h R l := by
  by_cases good : Good κ G l
  swap
  · refine (mean_le_mn (f := fun _ _ => 0) ok hl fun x hx y hy _ => ?_).trans ((mn_const ok hl 0).le.trans ?_)
    · unfold potC; rw [if_neg fun q => good q.of_append]
    · unfold potC; rw [if_neg good]
  have big : 1000 ≤ (st l).1.card := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ (st l).1.card)
  set M : ℝ := (((st l).1.card : ℕ) : ℝ) with hMd
  set k : ℝ := ((R.card : ℕ) : ℝ) with hk
  have k0 : 0 < k := by rw [hk]; exact_mod_cast card_pos.2 hR
  set D := (coin h R l : ℝ) / (2 * k) + 51 / 25 * k * (Real.log (M - 1) - Real.log m) with hD
  refine (mean_le_mn (f := fun x y => Real.exp D * (1 + 2 / k * ((meet h R l x y).card : ℝ))) ok hl fun x hx y hy g => ?_).trans ?_
  · unfold potC
    split_ifs
    · rw [card_next y hx, ← hMd, ← hk]
      have s : (coin h R (l ++ [some (x, y)]) : ℝ) ≤ coin h R l + 2 * (meet h R l x y).card := by exact_mod_cast coin_step x y
      set a : ℝ := (((meet h R l x y).card : ℕ) : ℝ) with ha
      have a0 : 0 ≤ a / k := by positivity
      have a1 : a / k ≤ 1 := by rw [div_le_one k0, ha, hk]; exact Nat.cast_le.2 (card_filter_le _ _)
      have ex : Real.exp (a / k) ≤ 1 + 2 / k * a := by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, a1⟩))).2
        have e : 2 / k * a = 2 * (a / k) := by ring
        rw [e]; nlinarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ex (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (coin h R (l ++ [some (x, y)]) : ℝ) / (2 * k) ≤ (coin h R l : ℝ) / (2 * k) + a / k := by
        rw [show (coin h R l : ℝ) / (2 * k) + a / k = (coin h R l + 2 * a) / (2 * k) by field_simp]
        exact div_le_div_of_nonneg_right s (by positivity)
      rw [hD]; linarith
    · positivity
  · rw [mn_mul, mn_add, mn_const ok hl, mn_mul]
    unfold potC
    rw [if_pos good, ← hMd, ← hk]
    have b : 1 + 2 / k * mn G l (fun x y => ((meet h R l x y).card : ℝ)) ≤ Real.exp (51 / 25 * k * (1 / M)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have := mul_le_mul_of_nonneg_left (meet_mean (h := h) (R := R) h0 h1 good.at_ big ok) (by positivity : 0 ≤ 2 / k)
      rw [← hMd, ← hk] at this
      have e : 2 / k * (51 / 50 * k ^ 2 / M) = 51 / 25 * k * (1 / M) := by field_simp; ring
      rw [e] at this
      linarith
    refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have lg : 1 / M ≤ Real.log M - Real.log (M - 1) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (M - 1) / M from div_pos (by linarith) (by linarith))
      rw [Real.log_div (by linarith) (by linarith)] at this
      have e : (M - 1) / M - 1 = -(1 / M) := by field_simp; ring
      rw [e] at this; linarith
    have := mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ 51 / 25 * k)
    rw [hD]; linarith

/-! ## The tail -/

theorem coin_nil (hh : Rect h) (hR : R ⊆ range h.length) : coin h R [] = 0 := by
  rw [coin_eq, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨c, i⟩ hp ⟨r, hr, ne, e⟩
  have hi := mem_range.1 (hR (mem_product.1 hp).2)
  have hr := mem_range.1 (hR hr)
  dsimp only [bet_nil] at e ne
  have get : ∀ {j} (hj : j < h.length), row h j = h[j] := fun hj => by unfold row; simp [hj]
  rw [get hr, get hi] at e
  have pw := List.pairwise_iff_getElem.1 hh
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact pw r i hr hi lt c e
  · exact pw i r hi hr lt c e.symm

theorem coin_at {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (hh : Rect h) (hR : R ⊆ range h.length)
    (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) {s : ℕ} (hs : s ≤ n) (hm : 1000 ≤ n - s) (hn : 41 / δ ≤ Real.log n)
    (hk : (R.card : ℝ) * Real.log n ^ 2 ≤ ((n - s : ℕ) : ℝ)) :
    (rKern G).pr s (fun l => Good κ G l ∧ δ / 5 * (R.card * ((n - s : ℕ) : ℝ)) < coin h R l) ≤
      Real.exp (-(δ / 20 * ((n - s : ℕ) : ℝ))) := by
  set m : ℝ := ((n - s : ℕ) : ℝ) with hmd
  have m1 : (1000 : ℝ) ≤ m := by rw [hmd]; exact_mod_cast hm
  rcases R.eq_empty_or_nonempty with em | hRn
  · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    unfold Kern.pr
    refine (Kern.E_congr (rKern G) (g := fun _ => (0 : ℝ)) fun l _ => if_neg fun q => ?_).trans ((rKern G).E_const s (0 : ℝ) [])
    have := q.2
    rw [em] at this
    simp [coin] at this
  have k0 : (0 : ℝ) < R.card := by exact_mod_cast card_pos.2 hRn
  set k : ℝ := ((R.card : ℕ) : ℝ) with hkd
  have lg0 : 0 < Real.log n := lt_of_lt_of_le (by positivity) hn
  refine (tail_le (rKern G) (I := Ok G) (φ := potC κ m G h R) s (ok_nil ne)
    (fun l x hl i p => ok_step i (by omega) p) (fun l hl i => potC_dec hκ h1 hRn i (by omega) ?_) (fun l => ?_)
    (w := Real.exp (-(δ / 10 * m))) (Real.exp_pos _).le fun l hl i q => ?_).trans ?_
  · exact_mod_cast (by have := i.1; omega : 1001 ≤ (st l).1.card)
  · unfold potC; split_ifs <;> positivity
  · have e : ((st l).1.card : ℝ) = m := by rw [hmd]; exact_mod_cast (by have := i.1; omega : (st l).1.card = n - s)
    unfold potC
    rw [if_pos q.1, e, sub_self, mul_zero, add_zero, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have : δ / 10 * m ≤ (coin h R l : ℝ) / (2 * k) := by
      rw [le_div_iff₀ (by positivity)]
      have := q.2; linarith
    rw [← hkd]; linarith
  · have st0 : potC κ m G h R [] ≤ Real.exp (δ / 20 * m) := by
      unfold potC
      split_ifs
      · refine Real.exp_le_exp.2 ?_
        rw [coin_nil hh hR, st_nil, card_univ, Fintype.card_fin, Nat.cast_zero, zero_div, zero_add, ← hkd]
        have a : k * Real.log n * (41 / δ) ≤ m := by
          calc k * Real.log n * (41 / δ) ≤ k * Real.log n * Real.log n := mul_le_mul_of_nonneg_left hn (by positivity)
            _ = k * Real.log n ^ 2 := by ring
            _ ≤ m := hk
        have b : k * Real.log n ≤ δ / 41 * m := by
          have e : k * Real.log n = δ / 41 * (k * Real.log n * (41 / δ)) := by field_simp
          rw [e]; exact mul_le_mul_of_nonneg_left a (by positivity)
        have c : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
        have d : 0 ≤ k * Real.log m := mul_nonneg k0.le c
        nlinarith [mul_pos hδ (by linarith : 0 < m)]
      · positivity
    refine (mul_le_mul_of_nonneg_left st0 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring

/-- **Coincidences.** -/
theorem coincideReveal : CoincideReveal := by
  intro δ hδ hδ1 κ hκ h1
  refine ⟨δ / 1000, by positivity, max 4 ⌈Real.exp (41 / δ)⌉₊, fun n hn h hh ht R hR m hm hk => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hlog : 41 / δ ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have n0 : 0 < n := by omega
  rcases Nat.lt_or_ge m 1000 with small | big
  · refine small_m (by omega) ?_ _ _ _
    have : (m : ℝ) ≤ 1000 := by exact_mod_cast small.le
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have ne := rect_matching hh (two_len h1 n0 ht)
  refine le_trans (le_trans (pr_mono _ fun l p => ?_) (pr_exists_time (rKern (hostG h)) (T := n - m)
    (Q := fun s l => Good κ (hostG h) l ∧ δ / 5 * (R.card * ((n - s : ℕ) : ℝ)) < coin h R l) (B := Real.exp (-(δ / 1000 * m)))
      fun s hs => ?_)) (cube_num' hn4 hm (Real.exp_pos _).le)
  · obtain ⟨s, hs, a, b⟩ := p
    exact ⟨s, hs, good_take a, b⟩
  have ms : (m : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ n - s)
  refine (coin_at hδ hκ.le h1 hh hR ne (by omega) (by omega) hlog (hk.trans ms)).trans (Real.exp_le_exp.2 ?_)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

end

end HamRows.Reveal
