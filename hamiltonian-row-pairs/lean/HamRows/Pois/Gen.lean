module

public import HamRows.Pois.Pmf
public import HamRows.First.Main
public import HamRows.All.Few

/-!
# Theorem B (b), the Poisson law for the first rows

`gen_rec`: the generating function of a statistic of the row by row process, if the conditional mean of `x^(increment)` is close to
`exp (-a)`. For the number of Hamiltonian pairs: `0 ≤ x^W - 1 + (1 - x) W ≤ W² - W`, so only the pair probabilities matter.
-/

@[expose] public section

namespace HamRows.Pois

open Finset Equiv Intercalates HamRows.Squares HamRows.First Filter
open Intercalates.Assembly (EU rounds length_rounds norm_EU_sub_le ext_of_lt)
open Schedules (Kern)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ} {q b : ℝ}

theorem gen_rec (S : List (Perm (Fin n)) → ℕ) (S0 : S [] = 0) {x : ℝ} {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (err : List (Perm (Fin n)) → ℝ) (hm : 2 * m ≤ n)
    (H : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
      |(qKern n).mean (fun σ => x ^ S (h ++ [σ])) h - Real.exp (-a h.length) * x ^ S h| ≤ err h) :
    |(qKern n).E m (fun h => x ^ S h) [] - Real.exp (-∑ l ∈ range m, a l)| ≤ ∑ l ∈ range m, (qKern n).E l err [] := by
  suffices T : ∀ j ≤ m, |(qKern n).E j (fun h => x ^ S h) [] - Real.exp (-∑ l ∈ range j, a l)| ≤ ∑ l ∈ range j, (qKern n).E l err [] from T m le_rfl
  intro j
  induction j with
  | zero => intro _; simp [Kern.E, S0]
  | succ j ih =>
    intro hj
    have i := ih (by omega)
    rw [Kern.E_succ_real, sum_range_succ, sum_range_succ, neg_add, Real.exp_add]
    set A := (qKern n).E j (fun h => x ^ S h) []
    set B := Real.exp (-∑ l ∈ range j, a l)
    set c := Real.exp (-a j) with hc
    have c0 : 0 < c := Real.exp_pos _
    have c1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ha j])
    have step : |(qKern n).E j (fun h => (qKern n).mean (fun σ => x ^ S (h ++ [σ])) h) [] - c * A| ≤ (qKern n).E j err [] := by
      rw [← Kern.E_mul, ← Kern.E_sub]
      have up := E_mono_rect (T := j) (by omega) (f := fun h => (qKern n).mean (fun σ => x ^ S (h ++ [σ])) h - c * x ^ S h) (g := err)
        fun h hl hh => by have := (abs_le.1 (H h hh (by omega))).2; rwa [hl] at this
      have lo := E_mono_rect (T := j) (by omega) (g := fun h => (qKern n).mean (fun σ => x ^ S (h ++ [σ])) h - c * x ^ S h)
        (f := fun h => -err h) fun h hl hh => by have := (abs_le.1 (H h hh (by omega))).1; rwa [hl] at this
      rw [Kern.E_neg] at lo
      exact abs_le.2 ⟨lo, up⟩
    have e : (qKern n).E j (fun h => (qKern n).mean (fun σ => x ^ S (h ++ [σ])) h) [] - B * c =
        ((qKern n).E j (fun h => (qKern n).mean (fun σ => x ^ S (h ++ [σ])) h) [] - c * A) + c * (A - B) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos c0]
    have := mul_le_of_le_one_left (abs_nonneg (A - B)) c1
    linarith

/-! ## One increment -/

theorem pow_quad {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (W : ℕ) : 0 ≤ x ^ W - (1 - (1 - x) * W) ∧ x ^ W - (1 - (1 - x) * W) ≤ (W : ℝ) ^ 2 - W := by
  constructor
  · have := one_add_mul_le_pow (a := x - 1) (by linarith) W
    rw [show 1 + (x - 1) = x by ring] at this
    linarith
  · rcases Nat.lt_or_ge W 2 with h | h
    · interval_cases W <;> simp
    · have w2 : (2 : ℝ) ≤ W := by exact_mod_cast h
      have := pow_le_one₀ (n := W) x0 x1
      nlinarith

theorem exp_quad {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : |1 - a - Real.exp (-a)| ≤ a ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := -a) (by rw [abs_neg, abs_of_nonneg a0]; exact a1)
  rw [neg_sq] at this
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

theorem ex_two (H : Hyp n m q b) {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length ≤ m) :
    ex (hostG h) (fun σ => Wh h σ ^ 2 - Wh h σ) ≤ (m : ℝ) ^ 2 * b := by
  have ne := H.next hh hl
  have lm : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl
  simp only [Wh_sq]
  rw [ex_sum]
  simp only [ex_sum]
  have one : ∀ r ∈ range h.length, ∀ r' ∈ range h.length,
      ex (hostG h) (fun σ => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) ≤ b := by
    intro r hr r' hr'
    by_cases c : r = r'
    · have : (fun σ => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) = fun _ => (0 : ℝ) := funext fun σ => if_neg (not_not.2 c)
      rw [this, ex_const ne]; exact H.b0
    · have : (fun σ => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) = fun σ => hamI (row h r) σ * hamI (row h r') σ :=
        funext fun σ => if_pos c
      rw [this]; exact H.two h hh hl r (mem_range.1 hr) r' (mem_range.1 hr') c
  refine (sum_le_sum fun r hr => sum_le_sum (one r hr)).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) lm 2) H.b0

/-- The number of Hamiltonian pairs in a history. -/
def NX (h : List (Perm (Fin n))) : ℕ := ∑ s ∈ range h.length, (Reveal.Hs (h.take s) (row h s)).card

theorem NX_snoc (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : NX (h ++ [σ]) = NX h + (Reveal.Hs h σ).card := by
  unfold NX
  rw [List.length_append, List.length_singleton, sum_range_succ, List.take_left' rfl, row_last]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [List.take_append_of_le_length (mem_range.1 hs).le, row_append _ (mem_range.1 hs)]

theorem NX_step (H : Hyp n m q b) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (hn : 1000 * m ≤ n) (hm : 0 < m) {h : List (Perm (Fin n))} (hh : Rect h)
    (hl : h.length < m) : |(qKern n).mean (fun σ => x ^ NX (h ++ [σ])) h - Real.exp (-((1 - x) * (Real.exp 1 / n * h.length))) * x ^ NX h| ≤
      Gh h + ((m : ℝ) ^ 2 * b + (3 * m / n) ^ 2) := by
  have ne := H.next hh hl.le
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have mr : (1000 : ℝ) * m ≤ n := by exact_mod_cast hn
  have lm : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl.le
  have l0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  set a := (1 - x) * (Real.exp 1 / n * h.length) with ha
  have c0 : 0 ≤ Real.exp 1 / n * h.length := by positivity
  have c1 : Real.exp 1 / n * h.length ≤ 3 * m / n := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul e3 lm l0 (by norm_num)) n0.le
  have a0 : 0 ≤ a := mul_nonneg (by linarith) c0
  have a2 : a ≤ 3 * m / n := (mul_le_of_le_one_left c0 (by linarith)).trans c1
  have a1 : a ≤ 1 := a2.trans (by rw [div_le_one n0]; linarith)
  set y := ex (hostG h) (fun σ => x ^ (Reveal.Hs h σ).card) with hy
  have e : (qKern n).mean (fun σ => x ^ NX (h ++ [σ])) h = x ^ NX h * y := by
    simp only [NX_snoc, pow_add]
    rw [Kern.mean_mul, mean_ex ne]
  set Pp := ∑ r ∈ range h.length, pH h r with hPp
  -- the mean of `x^W`
  have d1 : |y - (1 - (1 - x) * Pp)| ≤ (m : ℝ) ^ 2 * b := by
    have w : ex (hostG h) (fun σ => x ^ (Reveal.Hs h σ).card - (1 - (1 - x) * Wh h σ)) = y - (1 - (1 - x) * Pp) := by
      rw [ex_sub, ex_sub, ex_const ne, ex_const_mul]
      rw [show ex (hostG h) (fun σ => Wh h σ) = Pp from ex_Wh h]
    rw [← w, abs_of_nonneg (ex_nonneg fun σ => by rw [Reveal.Wh_eq]; exact (pow_quad x0 x1 _).1)]
    exact (ex_mono fun σ _ => by rw [Reveal.Wh_eq]; exact (pow_quad x0 x1 _).2).trans (ex_two H hh hl.le)
  have d2 : |(1 - (1 - x) * Pp) - (1 - a)| ≤ Gh h := by
    have : (1 - (1 - x) * Pp) - (1 - a) = -(1 - x) * ∑ r ∈ range h.length, (pH h r - Real.exp 1 / n) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ha, hPp]; ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (abs_sum_le_sum_abs _ _)
  have d3 := (exp_quad a0 a1).trans (pow_le_pow_left₀ a0 a2 2)
  have tot : |y - Real.exp (-a)| ≤ Gh h + ((m : ℝ) ^ 2 * b + (3 * m / n) ^ 2) := by
    have t1 := abs_sub_le y (1 - (1 - x) * Pp) (Real.exp (-a))
    have t2 := abs_sub_le (1 - (1 - x) * Pp) (1 - a) (Real.exp (-a))
    linarith
  rw [e, mul_comm (Real.exp (-a)), ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ x0 x1)).trans tot

/-- The generating function under the row by row law. -/
theorem NX_gen (H : Hyp n m q b) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (hn : 1000 * m ≤ n) (hm : 0 < m) :
    |(qKern n).E m (fun h => x ^ NX h) [] - Real.exp (-((1 - x) * (Real.exp 1 / n * (m * (m - 1) / 2))))| ≤
      (qKern n).E m DeltaL [] + m * ((m : ℝ) ^ 2 * b + (3 * m / n) ^ 2) := by
  have g := gen_rec (n := n) (m := m) NX (by simp [NX]) (x := x) (a := fun l => (1 - x) * (Real.exp 1 / n * l))
    (fun l => mul_nonneg (by linarith) (by positivity)) (fun h => Gh h + ((m : ℝ) ^ 2 * b + (3 * m / n) ^ 2)) (by omega)
    fun h hh hl => NX_step H x0 x1 hn hm hh hl
  have s : ∑ l ∈ range m, (1 - x) * (Real.exp 1 / n * l) = (1 - x) * (Real.exp 1 / n * (m * (m - 1) / 2)) := by
    rw [← mul_sum, ← mul_sum]
    have t : ∀ m : ℕ, ∑ l ∈ range m, (l : ℝ) = m * (m - 1) / 2 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [t]
  rw [s] at g
  refine g.trans (le_of_eq ?_)
  simp only [Kern.E_add, Kern.E_const]
  rw [sum_add_distrib, EDelta, sum_const, card_range, nsmul_eq_mul]

/-! ## The first rows of a Latin square -/

theorem numHamFirst_eq (hm : m ≤ n) (F : Fin n → Perm (Fin n)) : numHamFirst m F = NX (rounds m F) := by
  unfold NX numHamFirst
  rw [length_rounds, ← card_sigma]
  have rw_ : ∀ {r : ℕ} (hr : r < m), row (rounds m F) r = F ⟨r, by omega⟩ := fun hr => All.row_rounds hm F hr
  refine card_bij (fun p _ => ⟨(p.2 : ℕ), (p.1 : ℕ)⟩) (fun p hp => ?_) (fun p _ p' _ e => ?_) fun s hs => ?_
  · obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hp).2
    have h1' : (p.1 : ℕ) < p.2 := h1
    refine mem_sigma.2 ⟨mem_range.2 h2, mem_filter.2 ⟨mem_range.2 ?_, ?_⟩⟩
    · rw [List.length_take, length_rounds]; exact lt_min h1' (h1'.trans h2)
    · dsimp only
      rw [row_take h1', rw_ (h1'.trans h2), rw_ h2]; exact h3
  · have e1 := congrArg Sigma.fst e
    have e2 := eq_of_heq (Sigma.mk.inj e).2
    exact Prod.ext (Fin.ext e2) (Fin.ext e1)
  · obtain ⟨s, r⟩ := s
    obtain ⟨h1, h2⟩ := mem_sigma.1 hs
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    have h1 := mem_range.1 h1
    have h3 := mem_range.1 h3
    dsimp only at h1 h3 h4
    rw [List.length_take, length_rounds] at h3
    have rs : r < s := h3.trans_le (min_le_left _ _)
    rw [row_take rs, rw_ (rs.trans h1), rw_ h1] at h4
    exact ⟨(⟨r, by omega⟩, ⟨s, by omega⟩), mem_filter.2 ⟨mem_univ _, rs, h1, h4⟩, rfl⟩

end

end HamRows.Pois
