module

public import RuskeySavage.Tools.Walk

@[expose] public section

/-!
# The dispersion lemma (i): dispersion in fixed time

Instead of counting the sequences of steps, the proof is an induction on the number `k` of steps: with
`s² = J c₀ n^{-a}`, a state at distance `d` from the target reaches it in `k ≤ J` steps with probability
at most `2^k s^(k+d)`, and probability zero if `d > k`. The explicit `j` and threshold of the article are
those of `dispersion_explicit`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {α : Type*} [Fintype α]

/-- Along an edge the distance to `y` changes by exactly one, and it decreases in the directions in
which `x` and `y` differ. -/
lemma hammingDist_fl_cases (i : Fin n) (x y : V n) :
    (x i ≠ y i ∧ hammingDist (fl i x) y + 1 = hammingDist x y) ∨
      (x i = y i ∧ hammingDist (fl i x) y = hammingDist x y + 1) := by
  by_cases h : x i = y i
  · right
    refine ⟨h, ?_⟩
    have h1 : fl i x i ≠ y i := by rw [fl_same, h]; cases y i <;> simp
    have h2 := hammingDist_flip_of_ne h1
    rw [show RuskeySavage.flip i (fl i x) = x from fl_fl i x] at h2
    exact h2.symm
  · exact Or.inl ⟨h, hammingDist_flip_of_ne h⟩

open Classical in
/-- Probability of getting closer to `y` in one step: at most `d · b`, where `d` is the distance and `b`
bounds the probability of moving to the copies of a given neighbor. -/
lemma sum_closer_le {pos : α → V n} {P : α → α → ℝ} (hP : ∀ u v, 0 ≤ P u v)
    (hadj : ∀ u v, P u v ≠ 0 → (Q n).Adj (pos u) (pos v)) {b : ℝ}
    (hb : ∀ u x, ∑ v ∈ univ.filter (fun v => pos v = x), P u v ≤ b) (u : α) (y : V n) :
    ∑ v, (if hammingDist (pos v) y < hammingDist (pos u) y then P u v else 0) ≤
      hammingDist (pos u) y * b := by
  set D := univ.filter fun i => pos u i ≠ y i with hD
  have hcard : D.card = hammingDist (pos u) y := rfl
  calc ∑ v, (if hammingDist (pos v) y < hammingDist (pos u) y then P u v else 0)
      ≤ ∑ v, ∑ i ∈ D, (if pos v = fl i (pos u) then P u v else 0) := by
        refine sum_le_sum fun v _ => ?_
        have h0 : ∀ i ∈ D, 0 ≤ (if pos v = fl i (pos u) then P u v else 0) := fun i _ => by
          split_ifs <;> [exact hP u v; exact le_rfl]
        split_ifs with h
        · by_cases hz : P u v = 0
          · rw [hz]; simp
          · obtain ⟨i, hi⟩ := adj_iff_flip.1 (hadj u v hz)
            have hi' : pos v = fl i (pos u) := hi
            have hiD : i ∈ D := by
              rw [hD, mem_filter]
              refine ⟨mem_univ _, ?_⟩
              rcases hammingDist_fl_cases i (pos u) y with h1 | h1
              · exact h1.1
              · rw [hi', h1.2] at h; omega
            refine le_trans ?_ (single_le_sum h0 hiD)
            rw [if_pos hi']
        · exact sum_nonneg h0
    _ = ∑ i ∈ D, ∑ v ∈ univ.filter (fun v => pos v = fl i (pos u)), P u v := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [sum_filter]
    _ ≤ ∑ _i ∈ D, b := sum_le_sum fun i _ => hb u _
    _ = hammingDist (pos u) y * b := by rw [sum_const, nsmul_eq_mul, hcard]

/-- The induction. `s² ≥ J b`, `s ≤ 1`. -/
lemma iterP_le_pow [DecidableEq α] {pos : α → V n} {P : α → α → ℝ} (hP : ∀ u v, 0 ≤ P u v)
    (h1 : ∀ u, ∑ v, P u v ≤ 1) (hadj : ∀ u v, P u v ≠ 0 → (Q n).Adj (pos u) (pos v)) {b s : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ u x, ∑ v ∈ univ.filter (fun v => pos v = x), P u v ≤ b) {J : ℕ}
    (hs0 : 0 ≤ s) (hs : J * b ≤ s ^ 2) (w : α) (k : ℕ) (hk : k ≤ J) (u : α) :
    (k < hammingDist (pos u) (pos w) → iterP P k (fun v => if v = w then 1 else 0) u = 0) ∧
      iterP P k (fun v => if v = w then 1 else 0) u ≤
        2 ^ k * s ^ (k + hammingDist (pos u) (pos w)) := by
  classical
  induction k generalizing u with
  | zero =>
    simp only [iterP]
    by_cases huw : u = w
    · subst huw; simp
    · rw [if_neg huw]
      exact ⟨fun _ => rfl, by positivity⟩
  | succ k ih =>
    have ih := ih (by omega)
    set y := pos w
    have hstep : ∀ v, P u v ≠ 0 → hammingDist (pos u) y ≤ hammingDist (pos v) y + 1 ∧
        (¬ hammingDist (pos v) y < hammingDist (pos u) y →
          hammingDist (pos v) y = hammingDist (pos u) y + 1) := fun v hv => by
      obtain ⟨i, hi⟩ := adj_iff_flip.1 (hadj u v hv)
      have hi' : pos v = fl i (pos u) := hi
      rcases hammingDist_fl_cases i (pos u) y with h | h <;> rw [hi'] <;> omega
    have hzero : k + 1 < hammingDist (pos u) y →
        iterP P (k + 1) (fun v => if v = w then 1 else 0) u = 0 := fun h => by
      refine sum_eq_zero fun v _ => ?_
      by_cases hv : P u v = 0
      · rw [hv, zero_mul]
      · rw [(ih v).1 (by have := (hstep v hv).1; omega), mul_zero]
    refine ⟨hzero, ?_⟩
    by_cases hd : k + 1 < hammingDist (pos u) y
    · rw [hzero hd]; positivity
    · set d := hammingDist (pos u) y with hdd
      -- split the step into closer and farther
      have hterm : ∀ v, P u v * iterP P k (fun v => if v = w then 1 else 0) v ≤
          (if hammingDist (pos v) y < d then P u v else 0) * (2 ^ k * s ^ (k + d - 1)) +
            P u v * (2 ^ k * s ^ (k + d + 1)) := by
        intro v
        by_cases hv : P u v = 0
        · rw [hv]; simp
        · have hI := (ih v).2
          have hPv := hP u v
          have hp1 : 0 ≤ 2 ^ k * s ^ (k + d - 1) := by positivity
          have hp2 : 0 ≤ 2 ^ k * s ^ (k + d + 1) := by positivity
          split_ifs with h
          · have e : hammingDist (pos v) y + 1 = d := by have := (hstep v hv).1; omega
            have e' : k + d - 1 = k + hammingDist (pos v) y := by omega
            rw [e']
            have := mul_le_mul_of_nonneg_left hI hPv
            have := mul_nonneg hPv hp2
            linarith
          · have e := (hstep v hv).2 h
            have e' : k + d + 1 = k + hammingDist (pos v) y := by omega
            rw [e', zero_mul, zero_add]
            exact mul_le_mul_of_nonneg_left hI hPv
      calc iterP P (k + 1) (fun v => if v = w then 1 else 0) u
          ≤ ∑ v, ((if hammingDist (pos v) y < d then P u v else 0) * (2 ^ k * s ^ (k + d - 1)) +
              P u v * (2 ^ k * s ^ (k + d + 1))) := sum_le_sum fun v _ => hterm v
        _ = (∑ v, (if hammingDist (pos v) y < d then P u v else 0)) * (2 ^ k * s ^ (k + d - 1)) +
              (∑ v, P u v) * (2 ^ k * s ^ (k + d + 1)) := by
            rw [sum_add_distrib, sum_mul, sum_mul]
        _ ≤ (d * b) * (2 ^ k * s ^ (k + d - 1)) + 1 * (2 ^ k * s ^ (k + d + 1)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right (sum_closer_le hP hadj hb u y) (by positivity)
            · exact mul_le_mul_of_nonneg_right (h1 u) (by positivity)
        _ ≤ 2 ^ k * s ^ (k + d + 1) + 1 * (2 ^ k * s ^ (k + d + 1)) := by
            refine add_le_add ?_ le_rfl
            rcases Nat.eq_zero_or_pos d with h0 | hpos
            · rw [h0]; simp; positivity
            · have hds : (d : ℝ) * b ≤ s ^ 2 :=
                (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d ≤ J)) hb0).trans hs
              have e : s ^ (k + d + 1) = s ^ 2 * s ^ (k + d - 1) := by
                rw [← pow_add]; congr 1; omega
              rw [e]
              have := mul_le_mul_of_nonneg_right hds
                (show 0 ≤ 2 ^ k * s ^ (k + d - 1) by positivity)
              calc _ ≤ _ := this
                _ = _ := by ring
        _ = 2 ^ (k + 1) * s ^ (k + 1 + d) := by
            rw [show k + 1 + d = k + d + 1 by omega]; ring

/-- More steps cannot increase the largest entry. -/
lemma iterP_antitone [DecidableEq α] {P : α → α → ℝ} (hP : ∀ u v, 0 ≤ P u v)
    (h1 : ∀ u, ∑ v, P u v ≤ 1) {j : ℕ} {m : ℝ} (hm : 0 ≤ m) {f : α → ℝ} (hf : ∀ v, 0 ≤ f v)
    (h : ∀ u, iterP P j f u ≤ m) {j' : ℕ} (hj : j ≤ j') (u : α) : iterP P j' f u ≤ m := by
  induction j', hj using Nat.le_induction generalizing u with
  | base => exact h u
  | succ k _ ih =>
    exact (le_abs_self _).trans (abs_pstep_le hP h1 hm
      (fun v => by rw [abs_of_nonneg (iterP_nonneg hP hf k v)]; exact ih v) u)

open Classical in
/-- **The dispersion lemma (i)**, with the explicit `j = ⌊2(p+1)/a⌋ + 1` and the explicit threshold
`n ≥ (8 j c₀)^{j/2}` of the article. -/
theorem dispersion_explicit {a p c₀ : ℝ} (ha : 0 < a) (hp : 0 < p) (hc : 1 ≤ c₀) {j : ℕ}
    (hj : j = ⌊2 * (p + 1) / a⌋₊ + 1) (hn : (8 * j * c₀) ^ ((j : ℝ) / 2) ≤ (n : ℝ))
    {pos : α → V n} {P : α → α → ℝ} (hP : ∀ u v, 0 ≤ P u v) (h1 : ∀ u, ∑ v, P u v ≤ 1)
    (hadj : ∀ u v, P u v ≠ 0 → (Q n).Adj (pos u) (pos v))
    (hb : ∀ u x, ∑ v ∈ univ.filter (fun v => pos v = x), P u v ≤ c₀ * (n : ℝ) ^ (-a))
    {j' : ℕ} (hj' : j ≤ j') (u w : α) :
    iterP P j' (fun v => if v = w then 1 else 0) u ≤ (n : ℝ) ^ (-p) := by
  have hj1 : (1 : ℝ) ≤ j := by rw [hj]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊2 * (p + 1) / a⌋₊]
  have hbase : 1 ≤ 8 * j * c₀ := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hbase (by positivity)).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have haj : p + 1 < a * j / 2 := by
    have := Nat.lt_floor_add_one (2 * (p + 1) / a)
    rw [div_lt_iff₀ ha] at this
    rw [hj]; push_cast; linarith
  set b := c₀ * (n : ℝ) ^ (-a) with hbdef
  have hb0 : 0 ≤ b := by positivity
  set s := Real.sqrt (j * b) with hs
  have hs2 : s ^ 2 = j * b := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have key : ∀ u, iterP P j (fun v => if v = w then 1 else 0) u ≤ (n : ℝ) ^ (-p) := by
    intro u
    refine (iterP_le_pow hP h1 hadj hb0 hb hs0 hs2.ge w j le_rfl u).2.trans ?_
    -- `2^j s^j ≤ n^{-p}`
    have hmain : (2 : ℝ) ^ j * s ^ j ≤ (n : ℝ) ^ (-p) := by
      have e1 : (2 : ℝ) ^ j * s ^ j = (4 * j * c₀) ^ ((j : ℝ) / 2) * (n : ℝ) ^ (-(a * j / 2)) := by
        have h2 : (2 : ℝ) ^ j * s ^ j = (4 * (j * b)) ^ ((j : ℝ) / 2) := by
          have h4 : (2 * s) = (4 * (j * b)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), ← hs,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [← mul_pow, h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rw [h2, hbdef, show 4 * (j * (c₀ * (n : ℝ) ^ (-a))) = (4 * j * c₀) * (n : ℝ) ^ (-a) by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
        congr 2; ring
      have e2 : (4 * j * c₀) ^ ((j : ℝ) / 2) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)).trans hn
      have e3 : (n : ℝ) ^ (-(a * j / 2)) ≤ (n : ℝ) ^ (-(p + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      rw [e1]
      calc _ ≤ (n : ℝ) * (n : ℝ) ^ (-(p + 1)) := mul_le_mul e2 e3 (by positivity) hn0.le
        _ = (n : ℝ) ^ (-p) := by
          conv_lhs => rw [← Real.rpow_one (n : ℝ), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
          congr 1; ring
    -- `s ≤ 1`, so `s^(j+d) ≤ s^j`
    have hs1 : s ≤ 1 := by
      by_contra hc'
      have h3 : 1 < s := not_le.1 hc'
      have h4 : (1 : ℝ) < 2 ^ j * s ^ j := by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have hj0 : j ≠ 0 := by rw [hj]; omega
        have := one_lt_pow₀ h3 hj0
        nlinarith
      have h5 : (n : ℝ) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1 ?_) (by positivity))
      hmain
    omega
  exact iterP_antitone hP h1 (by positivity) (fun v => by split_ifs <;> norm_num) key hj' u

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage

/-- **The dispersion lemma (i)** as stated in `RuskeySavage/Statements/Tools`. -/
theorem toolDispersion : ToolDispersion := by
  intro a p c₀ ha hp hc j hj n _ hn α _ pos P hP h1 hadj hb j' hj' u v
  classical
  have := Proofs.dispersion_explicit (n := n) ha hp hc hj hn hP h1 hadj
    (fun u x => by convert hb u x) hj' u v
  convert this

end Combined
