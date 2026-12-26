module

public import Groups.Steps
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The alphabet (`Alphabet`)

For a cyclic summand of order `m` the digits are `1, 2, 4, …, 2^l`, `l = ⌊log₂ (m - 1)⌋`; the relations are
`2 e_ν - e_(ν+1)` (`ν < l`) and the binary expansion of `m` (or `2 e_l` if `m = 2^(l+1)`).
-/

@[expose] public section

namespace Groups.AlphabetProof

open Finset

/-! ## One cyclic summand -/

/-- The entries of the relations. -/
def g (m l ν μ : ℕ) : ℤ :=
  if ν < l then (if μ = ν then 2 else 0) - (if μ = ν + 1 then 1 else 0)
  else if m = 2 ^ (l + 1) then (if μ = l then 2 else 0) else (if m.testBit μ then 1 else 0)

/-- The long relation. -/
def gs (m l μ : ℕ) : ℤ := g m l l μ

theorem gs_range (m l μ : ℕ) : 0 ≤ gs m l μ ∧ gs m l μ ≤ 2 := by
  unfold gs g
  rw [if_neg (lt_irrefl l)]
  split_ifs <;> norm_num

theorem sum_testBit : ∀ (k x : ℕ), x < 2 ^ k →
    ∑ μ ∈ range k, (if x.testBit μ then (2 : ℤ) ^ μ else 0) = x := by
  intro k
  induction k with
  | zero => intro x h; have : x = 0 := by omega
            simp [this]
  | succ k ih =>
    intro x h
    rw [sum_range_succ']
    have a : ∑ μ ∈ range k, (if x.testBit (μ + 1) then (2 : ℤ) ^ (μ + 1) else 0) =
        2 * ∑ μ ∈ range k, (if (x / 2).testBit μ then (2 : ℤ) ^ μ else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun μ _ => ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [a, ih (x / 2) (by rw [pow_succ] at h; omega)]
    have b : (if x.testBit 0 then (2 : ℤ) ^ 0 else 0) = (x % 2 : ℕ) := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with q | q <;> simp [q]
    rw [b]
    have := Nat.div_add_mod x 2
    exact_mod_cast this

variable {m l : ℕ}

/-- The value of the long relation is `m`. -/
theorem sum_gs (hm : m ≤ 2 ^ (l + 1)) : ∑ μ ∈ range (l + 1), gs m l μ * 2 ^ μ = m := by
  unfold gs g
  simp only [lt_irrefl, if_false]
  split_ifs with h
  · simp only [ite_mul, zero_mul]
    rw [sum_ite_eq', if_pos (by simp), h]
    push_cast; ring
  · simp only [ite_mul, one_mul, zero_mul]
    exact sum_testBit _ _ (lt_of_le_of_ne hm h)

/-- The coefficient of the long relation. -/
def cs (m l : ℕ) (u : ℕ → ℤ) : ℤ := (∑ μ ∈ range (l + 1), 2 ^ μ * u μ) / m

/-- What remains after the long relation. -/
def v' (m l : ℕ) (u : ℕ → ℤ) (μ : ℕ) : ℤ := u μ - cs m l u * gs m l μ

/-- The partial sums. -/
def P (m l : ℕ) (u : ℕ → ℤ) (k : ℕ) : ℤ := ∑ μ ∈ range k, 2 ^ μ * v' m l u μ

def c (m l : ℕ) (u : ℕ → ℤ) (ν : ℕ) : ℤ := P m l u (ν + 1) / 2 ^ (ν + 1)

def coef (m l : ℕ) (u : ℕ → ℤ) (ν : ℕ) : ℤ := if ν < l then c m l u ν else cs m l u

theorem total (hm : m ≤ 2 ^ (l + 1)) {u : ℕ → ℤ} (h : (m : ℤ) ∣ ∑ μ ∈ range (l + 1), 2 ^ μ * u μ) :
    P m l u (l + 1) = 0 := by
  have e : P m l u (l + 1) =
      (∑ μ ∈ range (l + 1), 2 ^ μ * u μ) - cs m l u * ∑ μ ∈ range (l + 1), gs m l μ * 2 ^ μ := by
    unfold P v'
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun μ _ => by ring
  rw [e, sum_gs hm]
  unfold cs
  rw [Int.ediv_mul_cancel h, sub_self]

theorem dvdP (hm : m ≤ 2 ^ (l + 1)) {u : ℕ → ℤ} (h : (m : ℤ) ∣ ∑ μ ∈ range (l + 1), 2 ^ μ * u μ)
    {k : ℕ} (hk : k ≤ l + 1) : (2 : ℤ) ^ k ∣ P m l u k := by
  have e : P m l u k + ∑ μ ∈ Ico k (l + 1), 2 ^ μ * v' m l u μ = 0 := by
    rw [← total hm h]
    exact sum_range_add_sum_Ico _ hk
  rw [eq_neg_of_add_eq_zero_left e, dvd_neg]
  exact dvd_sum fun μ hμ => Dvd.dvd.mul_right (pow_dvd_pow 2 (mem_Ico.1 hμ).1) _

theorem two_c (hm : m ≤ 2 ^ (l + 1)) {u : ℕ → ℤ} (h : (m : ℤ) ∣ ∑ μ ∈ range (l + 1), 2 ^ μ * u μ)
    {ν : ℕ} (hν : ν ≤ l) : 2 ^ (ν + 1) * c m l u ν = P m l u (ν + 1) :=
  Int.mul_ediv_cancel' (dvdP hm h (by omega))

/-- The relations give back `u`. -/
theorem solve (hm : m ≤ 2 ^ (l + 1)) {u : ℕ → ℤ} (h : (m : ℤ) ∣ ∑ μ ∈ range (l + 1), 2 ^ μ * u μ)
    {μ : ℕ} (hμ : μ ≤ l) : ∑ ν ∈ range (l + 1), coef m l u ν * g m l ν μ = u μ := by
  have split : ∑ ν ∈ range (l + 1), coef m l u ν * g m l ν μ =
      (∑ ν ∈ range l, c m l u ν * ((if μ = ν then 2 else 0) - (if μ = ν + 1 then 1 else 0))) +
        cs m l u * gs m l μ := by
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun ν hν => ?_
      have := mem_range.1 hν
      unfold coef g
      rw [if_pos this, if_pos this]
    · unfold coef gs
      rw [if_neg (lt_irrefl l)]
  have first : ∑ ν ∈ range l, c m l u ν * ((if μ = ν then 2 else 0) - (if μ = ν + 1 then 1 else 0)) =
      (if μ < l then 2 * c m l u μ else 0) - (if 0 < μ then c m l u (μ - 1) else 0) := by
    simp only [mul_sub, mul_ite, mul_zero, mul_one]
    rw [sum_sub_distrib, sum_ite_eq]
    congr 1
    · simp only [mem_range, mul_comm]
    · rcases Nat.eq_zero_or_pos μ with q | q
      · subst q; simp
      · rw [if_pos q]
        have e : ∀ ν, (μ = ν + 1) = (ν = μ - 1) := fun ν => propext (by omega)
        simp only [e]
        rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
  have rest : u μ = v' m l u μ + cs m l u * gs m l μ := by unfold v'; ring
  rw [split, first, rest]
  congr 1
  have step : P m l u (μ + 1) = P m l u μ + 2 ^ μ * v' m l u μ := sum_range_succ _ _
  have low : P m l u μ = 2 ^ μ * (if 0 < μ then c m l u (μ - 1) else 0) := by
    rcases Nat.eq_zero_or_pos μ with q | q
    · subst q; simp [P]
    · rw [if_pos q]
      have := two_c hm h (ν := μ - 1) (by omega)
      rw [Nat.sub_add_cancel q] at this
      exact this.symm
  have p0 : (2 : ℤ) ^ μ ≠ 0 := by positivity
  refine mul_left_cancel₀ p0 ?_
  by_cases q : μ < l
  · rw [if_pos q]
    have a := two_c hm h (ν := μ) hμ
    rw [step, low, pow_succ] at a
    linear_combination a
  · rw [if_neg q]
    have e : μ = l := by omega
    have a := total hm h
    have a1 : P m l u (μ + 1) = 0 := by rw [e]; exact a
    rw [step, low] at a1
    linear_combination -a1

theorem bound (hm : m ≤ 2 ^ (l + 1)) (hl : 2 ^ l < m) {u : ℕ → ℤ} {B : ℤ} (B0 : 0 ≤ B)
    (hu : ∀ μ ≤ l, |u μ| ≤ B) {ν : ℕ} : |coef m l u ν| ≤ 5 * B ∨ l < ν := by
  have geo : ∀ k : ℕ, ∑ μ ∈ range k, (2 : ℤ) ^ μ = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  have weighted : ∀ (w : ℕ → ℤ) (M : ℤ), 0 ≤ M → ∀ k, (∀ μ < k, |w μ| ≤ M) →
      |∑ μ ∈ range k, 2 ^ μ * w μ| ≤ (2 ^ k - 1) * M := by
    intro w M _ k hw
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← geo, sum_mul]
    refine sum_le_sum fun μ hμ => ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ μ)]
    exact mul_le_mul_of_nonneg_left (hw μ (mem_range.1 hμ)) (by positivity)
  have mpos : (0 : ℤ) < m := by
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hl
    exact_mod_cast this
  have csb : |cs m l u| ≤ 2 * B := by
    have a := weighted u B B0 (l + 1) fun μ hμ => hu μ (by omega)
    have b : (2 : ℤ) ^ (l + 1) - 1 ≤ 2 * m := by
      have : (2 : ℤ) ^ l < m := by exact_mod_cast hl
      rw [pow_succ]; omega
    have d := abs_le.1 (a.trans (mul_le_mul_of_nonneg_right b B0))
    unfold cs
    refine abs_le.2 ⟨?_, ?_⟩
    · exact Int.le_ediv_of_mul_le mpos (le_trans (le_of_eq (by ring)) d.1)
    · exact Int.ediv_le_of_le_mul mpos (le_trans d.2 (le_of_eq (by ring)))
  have vb : ∀ μ ≤ l, |v' m l u μ| ≤ 5 * B := by
    intro μ hμ
    obtain ⟨g0, g2⟩ := gs_range m l μ
    have a : |cs m l u * gs m l μ| ≤ 2 * B * 2 := by
      rw [abs_mul, abs_of_nonneg g0]
      exact mul_le_mul csb g2 g0 (by omega)
    have := hu μ hμ
    unfold v'
    exact (abs_sub _ _).trans (by omega)
  rcases lt_or_ge l ν with q | q
  · exact Or.inr q
  left
  unfold coef
  split_ifs with h
  swap
  · exact csb.trans (by omega)
  have a := weighted (v' m l u) (5 * B) (by omega) (ν + 1) fun μ hμ => vb μ (by omega)
  have p : (0 : ℤ) < 2 ^ (ν + 1) := by positivity
  have d := abs_le.1 (a.trans (mul_le_mul_of_nonneg_right (show (2 : ℤ) ^ (ν + 1) - 1 ≤ 2 ^ (ν + 1) by omega)
    (by omega : (0 : ℤ) ≤ 5 * B)))
  unfold c P
  refine abs_le.2 ⟨?_, ?_⟩
  · exact Int.le_ediv_of_mul_le p (le_trans (le_of_eq (by ring)) d.1)
  · exact Int.ediv_le_of_le_mul p (le_trans d.2 (le_of_eq (by ring)))

theorem coef_add (hm : m ≤ 2 ^ (l + 1)) {u w : ℕ → ℤ} (h : (m : ℤ) ∣ ∑ μ ∈ range (l + 1), 2 ^ μ * u μ)
    (h' : (m : ℤ) ∣ ∑ μ ∈ range (l + 1), 2 ^ μ * w μ) {ν : ℕ} (hν : ν ≤ l) :
    coef m l (u + w) ν = coef m l u ν + coef m l w ν := by
  have a : cs m l (u + w) = cs m l u + cs m l w := by
    unfold cs
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    exact Int.add_ediv_of_dvd_left h
  unfold coef
  split_ifs with q
  swap
  · exact a
  have b : P m l (u + w) (ν + 1) = P m l u (ν + 1) + P m l w (ν + 1) := by
    unfold P v'
    rw [← sum_add_distrib]
    exact sum_congr rfl fun μ _ => by rw [a, Pi.add_apply]; ring
  unfold c
  rw [b]
  exact Int.add_ediv_of_dvd_left (dvdP hm h (by omega))

/-! ## The group -/

theorem alphabet : Alphabet := by
  classical
  refine ⟨5, fun H _ _ => ?_⟩
  obtain ⟨κ, _, m, m1, ⟨e0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  set e : H ≃+ ∀ i, ZMod (m i) := e0.trans (DirectSum.addEquivProd fun i => ZMod (m i)) with he
  have nz : ∀ i, NeZero (m i) := fun i => ⟨by have := m1 i; omega⟩
  set l : κ → ℕ := fun i => Nat.log 2 (m i - 1) with hl
  have up : ∀ i, m i ≤ 2 ^ (l i + 1) := by
    intro i
    have := Nat.lt_pow_succ_log_self one_lt_two (m i - 1)
    have := m1 i
    simp only [hl, Nat.succ_eq_add_one] at *
    omega
  have low : ∀ i, 2 ^ l i < m i := by
    intro i
    have h1 := m1 i
    have := Nat.pow_log_le_self 2 (x := m i - 1) (by omega)
    simp only [hl]
    omega
  set S := Σ i : κ, Fin (l i + 1) with hS
  set val : S → H := fun s => e.symm (Pi.single s.1 ((2 : ZMod (m s.1)) ^ (s.2 : ℕ))) with hval
  set dig : H → Finset S := fun h => univ.filter fun s => (e h s.1).val.testBit s.2 with hdig
  set rel : S → S → ℤ := fun r s => if r.1 = s.1 then g (m s.1) (l s.1) r.2 s.2 else 0 with hrel
  set U : (S → ℤ) → ∀ i : κ, ℕ → ℤ := fun v i μ => if h : μ < l i + 1 then v ⟨i, ⟨μ, h⟩⟩ else 0 with hU
  set co : (S → ℤ) → S → ℤ := fun v r => coef (m r.1) (l r.1) (U v r.1) r.2 with hco
  -- evaluation
  have ev : ∀ (v : S → ℤ) (i : κ), e (∑ s, v s • val s) i =
      ((∑ μ ∈ range (l i + 1), 2 ^ μ * U v i μ : ℤ) : ZMod (m i)) := by
    intro v i
    rw [map_sum, Finset.sum_apply]
    have one : ∀ s : S, e (v s • val s) i = if h : s.1 = i then
        (v s : ZMod (m i)) * 2 ^ (s.2 : ℕ) else 0 := by
      intro s
      rw [map_zsmul, Pi.smul_apply, hval]
      simp only [AddEquiv.apply_symm_apply]
      obtain ⟨j, t⟩ := s
      split_ifs with h
      · simp only at h
        subst h
        rw [Pi.single_eq_same, zsmul_eq_mul]
      · rw [Pi.single_eq_of_ne (Ne.symm h), smul_zero]
    rw [sum_congr rfl fun s _ => one s, Fintype.sum_sigma, sum_eq_single i]
    · simp only [dif_pos]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun μ => (2 : ZMod (m i)) ^ μ * ((U v i μ : ℤ) : ZMod (m i)))]
      refine sum_congr rfl fun t _ => ?_
      have : U v i t.val = v ⟨i, t⟩ := by
        simp only [hU]
        rw [dif_pos t.isLt]
      rw [this, mul_comm]
    · intro j _ ne
      exact sum_eq_zero fun t _ => dif_neg ne
    · exact fun h => absurd (mem_univ _) h
  have ker : ∀ v : S → ℤ, ∑ s, v s • val s = 0 → ∀ i, (m i : ℤ) ∣ ∑ μ ∈ range (l i + 1), 2 ^ μ * U v i μ := by
    intro v hv i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ev, hv, map_zero]
    rfl
  -- sizes
  have digits : ∀ i, ((l i + 1 : ℕ) : ℝ) ≤ 3 * Real.log (m i) := by
    intro i
    have h1 := m1 i
    have a : (2 : ℝ) ^ l i ≤ m i := by exact_mod_cast (low i).le
    have b := Real.log_le_log (by positivity) a
    rw [Real.log_pow] at b
    have d : Real.log 2 ≤ Real.log (m i) := Real.log_le_log (by norm_num) (by exact_mod_cast h1)
    have l2 := Real.log_two_gt_d9
    push_cast
    have : (l i : ℝ) * 0.69 ≤ l i * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have cardH : Real.log (Fintype.card H) = ∑ i, Real.log (m i) := by
    have c : Fintype.card H = ∏ i, m i := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
      exact prod_congr rfl fun i _ => ZMod.card (m i)
    rw [c, Nat.cast_prod, Real.log_prod]
    intro i _
    have := m1 i
    exact_mod_cast (show m i ≠ 0 by omega)
  have logm : ∀ i, 0 ≤ Real.log (m i) := fun i => Real.log_natCast_nonneg _
  refine ⟨S, inferInstance, inferInstance, val, dig, rel, co, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cardH, mul_sum, Fintype.card_sigma, Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.card_fin]
    exact (digits i).trans (mul_le_mul_of_nonneg_right (by norm_num) (logm i))
  · rintro ⟨i, t⟩ h
    have h' := congrArg e h
    simp only [hval, AddEquiv.apply_symm_apply, map_zero] at h'
    have h'' := congrFun h' i
    rw [Pi.single_eq_same, Pi.zero_apply] at h''
    have d : ((2 ^ (t : ℕ) : ℕ) : ZMod (m i)) = 0 := by exact_mod_cast h''
    rw [ZMod.natCast_eq_zero_iff] at d
    have a := Nat.le_of_dvd (by positivity) d
    have b : 2 ^ (t : ℕ) ≤ 2 ^ l i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := low i
    omega
  · intro h
    apply e.injective
    funext i
    have s : ∑ s ∈ dig h, val s = ∑ s, (if (e h s.1).val.testBit s.2 then (1 : ℤ) else 0) • val s := by
      simp only [hdig, sum_filter, ite_smul, one_smul, zero_smul]
    rw [s, ev]
    have t : ∑ μ ∈ range (l i + 1), 2 ^ μ * U (fun s => if (e h s.1).val.testBit s.2 then (1 : ℤ) else 0) i μ =
        ((e h i).val : ℤ) := by
      rw [← sum_testBit (l i + 1) (e h i).val (lt_of_lt_of_le (ZMod.val_lt _) (up i))]
      refine sum_congr rfl fun μ hμ => ?_
      simp only [hU]
      rw [dif_pos (mem_range.1 hμ)]
      split_ifs <;> simp
    rw [t, Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro r
    apply e.injective
    funext i
    rw [ev, map_zero, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨j, t⟩ := r
    by_cases q : j = i
    swap
    · have z : ∀ μ ∈ range (l i + 1), (2 : ℤ) ^ μ * U (rel ⟨j, t⟩) i μ = 0 := by
        intro μ hμ
        simp only [hU, hrel]
        rw [dif_pos (mem_range.1 hμ), if_neg q, mul_zero]
      rw [sum_eq_zero z]
      exact dvd_zero _
    subst q
    have s : ∑ μ ∈ range (l j + 1), 2 ^ μ * U (rel ⟨j, t⟩) j μ =
        ∑ μ ∈ range (l j + 1), g (m j) (l j) t μ * 2 ^ μ := by
      refine sum_congr rfl fun μ hμ => ?_
      simp only [hU, hrel]
      rw [dif_pos (mem_range.1 hμ)]
      simp [mul_comm]
    rw [s]
    by_cases h : t.val < l j
    · have a : ∑ μ ∈ range (l j + 1), g (m j) (l j) t μ * 2 ^ μ = 0 := by
        unfold g
        simp only [if_pos h, sub_mul, ite_mul, zero_mul, one_mul]
        rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
          if_pos (mem_range.2 (by omega)), pow_succ]
        ring
      rw [a]
      exact dvd_zero _
    · have tl : t.val = l j := by have := t.isLt; omega
      rw [tl]
      have a := sum_gs (up j)
      unfold gs at a
      rw [a]
  · rintro ⟨i, t⟩
    have z : ∑ s, |rel ⟨i, t⟩ s| = ∑ μ ∈ range (l i + 1), |g (m i) (l i) t μ| := by
      rw [Fintype.sum_sigma, sum_eq_single i]
      · rw [← Fin.sum_univ_eq_sum_range (fun μ => |g (m i) (l i) t μ|)]
        exact sum_congr rfl fun x _ => by simp [hrel]
      · intro j _ ne
        exact sum_eq_zero fun x _ => by simp [hrel, Ne.symm ne]
      · exact fun h => absurd (mem_univ _) h
    have le : ∑ μ ∈ range (l i + 1), |g (m i) (l i) t μ| ≤ max 3 (((l i + 1 : ℕ)) : ℤ) := by
      by_cases h : t.val < l i
      · refine le_trans ?_ (le_max_left _ _)
        unfold g
        simp only [if_pos h]
        refine (sum_le_sum fun μ _ => abs_sub _ _).trans ?_
        simp only [sum_add_distrib, apply_ite abs, abs_zero, abs_one, Nat.abs_ofNat]
        rw [sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
        norm_num
      · have tl : t.val = l i := by have := t.isLt; omega
        unfold g
        simp only [tl, lt_irrefl, if_false]
        split_ifs with q
        · refine le_trans ?_ (le_max_left _ _)
          simp only [apply_ite abs, abs_zero, Nat.abs_ofNat]
          rw [sum_ite_eq', if_pos (by simp)]
          norm_num
        · refine le_trans ?_ (le_max_right _ _)
          refine (sum_le_sum (g := fun _ => (1 : ℤ)) fun μ _ => ?_).trans (by simp)
          split_ifs <;> norm_num
    have h1 := m1 i
    have d : Real.log 2 ≤ Real.log (m i) := Real.log_le_log (by norm_num) (by exact_mod_cast h1)
    have single : Real.log (m i) ≤ Real.log (Fintype.card H) := by
      rw [cardH]
      exact single_le_sum (fun j _ => logm j) (mem_univ i)
    have l2 := Real.log_two_gt_d9
    have r : ((∑ s, |rel ⟨i, t⟩ s| : ℤ) : ℝ) ≤ max 3 (((l i + 1 : ℕ)) : ℝ) := by
      rw [z]
      have := (Int.cast_le (R := ℝ)).2 le
      rwa [Int.cast_max, Int.cast_natCast] at this
    refine r.trans (max_le (by linarith) ?_)
    refine (digits i).trans ?_
    have := logm i
    linarith
  · intro v hv
    refine ⟨fun s => ?_, fun B hB r => ?_⟩
    · obtain ⟨i, t⟩ := s
      have z : ∑ r, co v r * rel r ⟨i, t⟩ = ∑ ν ∈ range (l i + 1), coef (m i) (l i) (U v i) ν * g (m i) (l i) ν t := by
        rw [Fintype.sum_sigma, sum_eq_single i]
        · rw [← Fin.sum_univ_eq_sum_range (fun ν => coef (m i) (l i) (U v i) ν * g (m i) (l i) ν t)]
          exact sum_congr rfl fun x _ => by simp [hco, hrel]
        · intro j _ ne
          exact sum_eq_zero fun x _ => by simp [hrel, ne]
        · exact fun h => absurd (mem_univ _) h
      rw [z, solve (up i) (ker v hv i) (by have := t.isLt; omega)]
      simp only [hU]
      rw [dif_pos t.isLt]
    · obtain ⟨i, t⟩ := r
      have B0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨i, t⟩)
      have hu : ∀ μ ≤ l i, |U v i μ| ≤ B := by
        intro μ hμ
        simp only [hU]
        rw [dif_pos (by omega)]
        exact hB _
      rcases bound (up i) (low i) B0 hu (ν := t.val) with h | h
      · exact h
      · have := t.isLt; omega
  · intro v w hv hw
    funext ⟨i, t⟩
    have a : U (v + w) i = U v i + U w i := by
      funext μ
      simp only [hU, Pi.add_apply]
      split_ifs <;> simp
    simp only [hco, Pi.add_apply, a]
    exact coef_add (up i) (ker v hv i) (ker w hw i) (by have := t.isLt; omega)

end Groups.AlphabetProof
