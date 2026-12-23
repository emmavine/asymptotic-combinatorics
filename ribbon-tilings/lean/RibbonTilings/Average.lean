module

public import RibbonTilings.Entropy

/-!
# Averaging over a cycle

`log_L_ge`: for every number `r` of cycles of `2 n` steps, `log L ≥ 2 n r · V`, where `V` is the
average entropy gained per step over one cycle.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonTilings

variable {n m B : ℕ} {C : Type} [Fintype C] (O : OneColour C m B)

/-- Weight of the state `Y` at time `k`. -/
noncomputable def mass (n k : ℕ) (Y : Fin n → C) : ℝ := ∏ c : Fin n, O.law (sgn n k c.val) (Y c)

noncomputable def Ex (k : ℕ) (f : (Fin n → C) → ℝ) : ℝ := ∑ Y : Fin n → C, mass O n k Y * f Y

variable {O}

lemma mass_pos (k : ℕ) (Y : Fin n → C) : 0 < mass O n k Y := prod_pos fun _ _ => O.law_pos _ _

lemma mass_sum (k : ℕ) : ∑ Y : Fin n → C, mass O n k Y = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (c : Fin n) x => O.law (sgn n k c.val) x)]
  exact prod_eq_one fun c _ => O.law_sum _

lemma Ex_add (k : ℕ) (f g : (Fin n → C) → ℝ) : Ex O k (fun Y => f Y + g Y) = Ex O k f + Ex O k g := by
  unfold Ex
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => mul_add _ _ _

lemma Ex_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → (Fin n → C) → ℝ) :
    Ex O k (fun Y => ∑ i ∈ s, f i Y) = ∑ i ∈ s, Ex O k (f i) := by
  unfold Ex
  simp only [mul_sum]
  rw [sum_comm]

lemma Ex_const_mul (k : ℕ) (c : ℝ) (f : (Fin n → C) → ℝ) : Ex O k (fun Y => c * f Y) = c * Ex O k f := by
  unfold Ex
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma Ex_const (k : ℕ) (c : ℝ) : Ex O k (fun _ : Fin n → C => c) = c := by
  unfold Ex
  rw [← sum_mul, mass_sum, one_mul]

lemma Ex_mono (k : ℕ) {f g : (Fin n → C) → ℝ} (h : ∀ Y, f Y ≤ g Y) : Ex O k f ≤ Ex O k g :=
  sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (h Y) (mass_pos k Y).le

/-- Exchanging the value of one coordinate with an auxiliary variable. -/
lemma sum_swap (a : Fin n) (F : (Fin n → C) → C → ℝ) :
    ∑ Y, ∑ x, F Y x = ∑ Z, ∑ d, F (Function.update Z a d) (Z a) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  set e : (Fin n → C) × C → (Fin n → C) × C := fun p => (Function.update p.1 a p.2, p.1 a) with he
  have inv : Function.Involutive e := by
    rintro ⟨Y, x⟩
    simp [he]
  exact (Equiv.sum_comp (inv.toPerm e) fun p : (Fin n → C) × C => F p.1 p.2).symm

lemma mass_split (k : ℕ) (a : Fin n) (Y : Fin n → C) :
    mass O n k Y = O.law (sgn n k a.val) (Y a) *
      ∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Y c) := by
  unfold mass
  rw [← mul_prod_erase univ _ (mem_univ a)]

/-- A function which does not depend on the colour `a` is independent of it. -/
lemma Ex_indep (k : ℕ) (a : Fin n) (q : C → ℝ) (G : (Fin n → C) → ℝ)
    (hG : ∀ Y x, G (Function.update Y a x) = G Y) :
    Ex O k (fun Y => q (Y a) * G Y)
      = (∑ x, O.law (sgn n k a.val) x * q x) * Ex O k G := by
  set l := O.law (sgn n k a.val) with hl
  have h1 : Ex O k (fun Y => q (Y a) * G Y)
      = ∑ Y, ∑ x, mass O n k Y * (q (Y a) * G Y) * l x := by
    unfold Ex
    exact sum_congr rfl fun Y _ => by rw [← mul_sum, hl, O.law_sum, mul_one]
  rw [h1, sum_swap a]
  have key : ∀ (Z : Fin n → C) (d : C),
      mass O n k (Function.update Z a d) * (q (Function.update Z a d a)
        * G (Function.update Z a d)) * l (Z a) = (l d * q d) * (mass O n k Z * G Z) := by
    intro Z d
    rw [Function.update_self, hG, mass_split k a, mass_split k a Z, Function.update_self]
    have : ∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Function.update Z a d c)
        = ∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Z c) :=
      prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
    rw [this, ← hl]; ring
  simp only [key, ← sum_mul]
  unfold Ex
  rw [mul_sum]

/-- Each step carries the law of time `k` to the law of time `k + 1`. -/
lemma Ex_step (hn : 0 < n) (k : ℕ) (f : (Fin n → C) → ℝ) :
    Ex O k (fun Y => ∑ c', O.P (sched' n k) (Y (act hn k)) c' * f (Function.update Y (act hn k) c'))
      = Ex O (k + 1) f := by
  set a := act hn k with ha
  set s := sched' n k with hs
  have hsa : sgn n k a.val = s := rfl
  have h1 : Ex O k (fun Y => ∑ c', O.P s (Y a) c' * f (Function.update Y a c'))
      = ∑ Y, ∑ c', mass O n k Y * (O.P s (Y a) c' * f (Function.update Y a c')) := by
    unfold Ex
    exact sum_congr rfl fun Y _ => mul_sum _ _ _
  rw [h1, sum_swap a]
  unfold Ex
  refine sum_congr rfl fun Z _ => ?_
  have nxt : sgn n (k + 1) a.val = !s := by
    rw [sgn_succ hn a.isLt, if_pos (show a.val = k % n from rfl), hsa]
  have rest : ∀ c ∈ univ.erase a, sgn n (k + 1) c.val = sgn n k c.val := by
    intro c hc
    rw [sgn_succ hn c.isLt, if_neg]
    exact fun e => ne_of_mem_erase hc (Fin.ext e)
  have key : ∀ d : C, mass O n k (Function.update Z a d) *
        (O.P s (Function.update Z a d a) (Z a) *
          f (Function.update (Function.update Z a d) a (Z a)))
      = (O.law s d * O.P s d (Z a)) *
        ((∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Z c)) * f Z) := by
    intro d
    rw [Function.update_self, Function.update_idem, Function.update_eq_self, mass_split k a,
      Function.update_self, hsa]
    have : ∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Function.update Z a d c)
        = ∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Z c) :=
      prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
    rw [this]; ring
  simp only [key, ← sum_mul]
  rw [O.stationary, mass_split (k + 1) a Z, nxt]
  have : ∏ c ∈ univ.erase a, O.law (sgn n (k + 1) c.val) (Z c)
      = ∏ c ∈ univ.erase a, O.law (sgn n k c.val) (Z c) :=
    prod_congr rfl fun c hc => by rw [rest c hc]
  rw [this]; ring

lemma total_zero (hn : 0 < n) (k : ℕ) : total (n := n) O hn 0 k = fun _ => 0 := by
  funext Y; simp only [total]

lemma total_succ (hn : 0 < n) (t k : ℕ) : total (n := n) O hn (t + 1) k = fun Y => gain O hn k Y +
    ∑ c', O.P (sched' n k) (Y (act hn k)) c' *
      total O hn t (k + 1) (Function.update Y (act hn k) c') := by
  funext Y; simp only [total]

section
attribute [local irreducible] total gain Ex

lemma Ex_total (hn : 0 < n) (t : ℕ) : ∀ k, Ex O k (total (n := n) O hn t k)
    = ∑ j ∈ range t, Ex O (k + j) (gain O hn (k + j)) := by
  induction t with
  | zero =>
    intro k
    rw [range_zero, sum_empty, total_zero]
    exact Ex_const k 0
  | succ t ih =>
    intro k
    have h1 : Ex O k (total (n := n) O hn (t + 1) k)
        = Ex O k (gain O hn k) + Ex O (k + 1) (total O hn t (k + 1)) := by
      rw [total_succ]
      refine (Ex_add k _ _).trans ?_
      congr 1
      exact Ex_step hn k (total O hn t (k + 1))
    have h2 : ∑ j ∈ range t, Ex O (k + 1 + j) (gain (n := n) O hn (k + 1 + j))
        = ∑ j ∈ range t, Ex O (k + (j + 1)) (gain O hn (k + (j + 1))) :=
      sum_congr rfl fun j _ => by rw [show k + 1 + j = k + (j + 1) by omega]
    rw [h1, ih (k + 1), h2, sum_range_succ', Nat.add_zero, add_comm]

end

lemma log_L_ge_sum (hn : 0 < n) (hB : 0 < B) (t : ℕ) :
    ∑ j ∈ range t, Ex O j (gain (n := n) O hn j) ≤ Real.log (L n m (sched' n) t) := by
  have e : Ex O 0 (total (n := n) O hn t 0) = ∑ j ∈ range t, Ex O j (gain O hn j) := by
    rw [Ex_total]
    simp only [Nat.zero_add]
  rw [← e]
  refine (Ex_mono 0 (g := fun _ => Real.log (L n m (sched' n) t))
    fun Y => total_le_log_L hn hB t Y).trans_eq (Ex_const _ _)

/-! ## The number of letters in a bin -/

variable (O) in
/-- Probability that the set of a colour of sign `s` contains the bin `b`. -/
noncomputable def occp (s : Bool) (b : ℤ) : ℝ := ∑ x, O.law s x * if ∃ i, O.bins s x i = b then 1 else 0

lemma occp_nonneg (s : Bool) (b : ℤ) : 0 ≤ occp O s b :=
  sum_nonneg fun x _ => mul_nonneg (O.law_pos _ _).le (by split_ifs <;> norm_num)

lemma occp_le_one (s : Bool) (b : ℤ) : occp O s b ≤ 1 := by
  refine le_trans (sum_le_sum fun x _ => mul_le_of_le_one_right (O.law_pos _ _).le ?_)
    (O.law_sum s).le
  split_ifs <;> norm_num

lemma sum_bins (s : Bool) (x : C) (Φ : ℤ → ℝ) :
    ∑ i, Φ (O.bins s x i) = ∑ b ∈ Icc (1 : ℤ) B, (if ∃ i, O.bins s x i = b then 1 else 0) * Φ b := by
  have img : univ.image (O.bins s x) = (Icc (1 : ℤ) B).filter fun b => ∃ i, O.bins s x i = b := by
    ext b
    simp only [mem_image, mem_univ, true_and, mem_filter, mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨O.bins_mem _ _ _, i, rfl⟩
    · exact fun h => h.2
  rw [← sum_image (f := Φ) (g := O.bins s x) (s := univ)
    fun i _ j _ e => (O.bins_mono s x).injective e, img, sum_filter]
  exact sum_congr rfl fun b _ => by split_ifs <;> simp

lemma sum_occp (s : Bool) : ∑ b ∈ Icc (1 : ℤ) B, occp O s b = m := by
  unfold occp
  rw [sum_comm]
  have : ∀ x : C, ∑ b ∈ Icc (1 : ℤ) B, O.law s x * (if ∃ i, O.bins s x i = b then 1 else 0)
      = O.law s x * m := by
    intro x
    rw [← mul_sum]
    congr 1
    have := sum_bins (O := O) s x (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this.symm
  simp only [this]
  rw [← sum_mul, O.law_sum, one_mul]

/-- Generating function of the number of other colours in the bin `b`. -/
lemma Ex_pow (k : ℕ) (a : Fin n) (b : ℤ) (z : ℝ) :
    Ex O k (fun Y => z ^ occup O (sgn n k) a Y b)
      = ∏ c ∈ univ.erase a, (1 - occp O (sgn n k c.val) b * (1 - z)) := by
  set F : Fin n → C → ℝ := fun c x => O.law (sgn n k c.val) x *
    (if c ≠ a ∧ ∃ i, O.bins (sgn n k c.val) x i = b then z else 1) with hF
  have e : ∀ Y : Fin n → C, mass O n k Y * z ^ occup O (sgn n k) a Y b = ∏ c, F c (Y c) := by
    intro Y
    unfold mass occup
    rw [hF, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
  unfold Ex
  simp only [e]
  rw [← Fintype.prod_sum F, ← mul_prod_erase univ _ (mem_univ a)]
  have h1 : ∑ x, F a x = 1 := by
    simp only [hF, ne_eq, not_true_eq_false, false_and, if_false, mul_one]
    exact O.law_sum _
  rw [h1, one_mul]
  refine prod_congr rfl fun c hc => ?_
  have hc' : c ≠ a := ne_of_mem_erase hc
  have : ∀ x, F c x = O.law (sgn n k c.val) x
      - (O.law (sgn n k c.val) x * (if ∃ i, O.bins (sgn n k c.val) x i = b then 1 else 0))
        * (1 - z) := by
    intro x
    simp only [hF, ne_eq, hc', not_false_eq_true, true_and]
    split_ifs <;> ring
  simp only [this]
  rw [sum_sub_distrib, O.law_sum, ← sum_mul]
  rfl

/-- The estimates for the number of letters in a bin. -/
lemma Ex_bin {k : ℕ} {a : Fin n} {b : ℤ} {l : ℝ} (hl : 0 < l)
    (hsum : l ≤ ∑ c ∈ univ.erase a, occp O (sgn n k c.val) b) :
    Real.log l - Real.log 3 * (2 / l) - Real.log B * Real.exp (-l) * (if 0 < B then 1 else 0)
      ≤ Ex O k (fun Y => Real.log (occup O (sgn n k) a Y b + 1)
        - Real.log 3 * (2 / (occup O (sgn n k) a Y b + 1))
        - Real.log B * (if occup O (sgn n k) a Y b = 0 then 1 else 0)) := by
  set N : (Fin n → C) → ℕ := fun Y => occup O (sgn n k) a Y b with hN
  set lam := ∑ c ∈ univ.erase a, occp O (sgn n k c.val) b with hlam
  have lampos : 0 < lam := lt_of_lt_of_le hl hsum
  have prodle : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      Ex O k (fun Y => z ^ N Y) ≤ Real.exp (-lam * (1 - z)) := by
    intro z z0 z1
    rw [hN, Ex_pow]
    have : -lam * (1 - z) = ∑ c ∈ univ.erase a, -(occp O (sgn n k c.val) b * (1 - z)) := by
      rw [hlam, sum_neg_distrib, ← sum_mul, neg_mul]
    rw [this, Real.exp_sum]
    refine prod_le_prod₀ (fun c _ => ?_) fun c _ => ?_
    · have h1 := occp_le_one (O := O) (sgn n k c.val) b
      have h2 := occp_nonneg (O := O) (sgn n k c.val) b
      nlinarith
    · have := Real.add_one_le_exp (-(occp O (sgn n k c.val) b * (1 - z)))
      linarith
  have p0 : Ex O k (fun Y => if N Y = 0 then (1 : ℝ) else 0) ≤ Real.exp (-l) := by
    have h := prodle 0 le_rfl zero_le_one
    have e : (fun Y => (0 : ℝ) ^ N Y) = fun Y => if N Y = 0 then (1 : ℝ) else 0 := by
      funext Y; exact zero_pow_eq (N Y)
    rw [e, sub_zero, mul_one] at h
    exact h.trans (Real.exp_le_exp.2 (neg_le_neg hsum))
  have inv : Ex O k (fun Y => 1 / ((N Y : ℝ) + 1)) ≤ 1 / l := by
    have e : (fun Y => 1 / ((N Y : ℝ) + 1)) = fun Y => ∫ z in (0 : ℝ)..1, z ^ N Y := by
      funext Y
      rw [integral_pow]
      simp
    have e2 : Ex O k (fun Y => ∫ z in (0 : ℝ)..1, z ^ N Y)
        = ∫ z in (0 : ℝ)..1, Ex O k (fun Y => z ^ N Y) := by
      unfold Ex
      rw [intervalIntegral.integral_finsetSum fun Y _ =>
        ((continuous_pow (N Y)).const_mul _).intervalIntegrable _ _]
      exact sum_congr rfl fun Y _ => (intervalIntegral.integral_const_mul _ _).symm
    rw [e, e2]
    have cont : Continuous fun z => Ex O k (fun Y => z ^ N Y) := by
      unfold Ex
      exact continuous_finsetSum _ fun Y _ => (continuous_pow (N Y)).const_mul _
    have le : ∫ z in (0 : ℝ)..1, Ex O k (fun Y => z ^ N Y)
        ≤ ∫ z in (0 : ℝ)..1, Real.exp (-lam * (1 - z)) :=
      intervalIntegral.integral_mono_on zero_le_one (cont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun z => Real.exp (-lam * (1 - z))).intervalIntegrable _ _)
        fun z hz => prodle z hz.1 hz.2
    have val : ∫ z in (0 : ℝ)..1, Real.exp (-lam * (1 - z)) = (1 - Real.exp (-lam)) / lam := by
      have d : ∀ z : ℝ, HasDerivAt (fun z => Real.exp (-lam * (1 - z)) / lam)
          (Real.exp (-lam * (1 - z))) z := by
        intro z
        have h := ((((hasDerivAt_id z).const_sub 1).const_mul (-lam)).exp).div_const lam
        simp only [id_eq] at h
        refine h.congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d z)
        ((by fun_prop : Continuous fun z => Real.exp (-lam * (1 - z))).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
      ring
    refine le.trans (val.le.trans ?_)
    refine le_trans (div_le_div_of_nonneg_right ?_ lampos.le) (one_div_le_one_div_of_le hl hsum)
    linarith [Real.exp_pos (-lam)]
  have logle : Real.log l ≤ Ex O k (fun Y => Real.log ((N Y : ℝ) + 1)) := by
    have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := (univ : Finset (Fin n → C)))
      (w := mass O n k) (p := fun Y => 1 / ((N Y : ℝ) + 1)) (fun Y _ => (mass_pos k Y).le)
      (mass_sum k) (fun Y _ => Set.mem_Ioi.2 (by positivity))
    simp only [smul_eq_mul] at jensen
    have e : ∑ Y, mass O n k Y * Real.log (1 / ((N Y : ℝ) + 1))
        = -Ex O k (fun Y => Real.log ((N Y : ℝ) + 1)) := by
      unfold Ex
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun Y _ => by rw [one_div, Real.log_inv, mul_neg]
    rw [e] at jensen
    have pos : 0 < ∑ Y, mass O n k Y * (1 / ((N Y : ℝ) + 1)) :=
      sum_pos (fun Y _ => mul_pos (mass_pos k Y) (by positivity))
        (by
          rcases (univ : Finset (Fin n → C)).eq_empty_or_nonempty with h | h
          · have := mass_sum (O := O) (n := n) k
            rw [h, sum_empty] at this
            exact absurd this zero_ne_one
          · exact h)
    have := Real.log_le_log pos (show ∑ Y, mass O n k Y * (1 / ((N Y : ℝ) + 1)) ≤ 1 / l from inv)
    rw [one_div l, Real.log_inv] at this
    linarith
  have split : Ex O k (fun Y => Real.log ((N Y : ℝ) + 1) - Real.log 3 * (2 / ((N Y : ℝ) + 1))
        - Real.log B * (if N Y = 0 then 1 else 0))
      = Ex O k (fun Y => Real.log ((N Y : ℝ) + 1))
        - Real.log 3 * 2 * Ex O k (fun Y => 1 / ((N Y : ℝ) + 1))
        - Real.log B * Ex O k (fun Y => if N Y = 0 then (1 : ℝ) else 0) := by
    unfold Ex
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun Y _ => by ring
  show _ ≤ Ex O k (fun Y => Real.log ((N Y : ℝ) + 1) - Real.log 3 * (2 / ((N Y : ℝ) + 1))
        - Real.log B * (if N Y = 0 then 1 else 0))
  rw [split]
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have lB : 0 ≤ Real.log B := Real.log_natCast_nonneg B
  have h1 := mul_le_mul_of_nonneg_left inv (mul_nonneg l3 zero_le_two)
  have h2 := mul_le_mul_of_nonneg_left p0 lB
  have e : Real.log 3 * (2 / l) = Real.log 3 * 2 * (1 / l) := by ring
  have h3 : Real.log B * Real.exp (-l) * (if 0 < B then 1 else 0)
      = Real.log B * Real.exp (-l) := by
    split_ifs with h
    · rw [mul_one]
    · have : B = 0 := by omega
      simp [this]
  rw [e, h3]
  linarith

/-! ## One cycle -/

/-- Among the colours other than the active one, each sign occurs often enough. -/
lemma sum_others_ge (hn : 3 ≤ n) (j : ℕ) (a : Fin n) (ha : a.val = j % n) (b : ℤ) :
    ((n : ℝ) - 2) * ((occp O true b + occp O false b) / 2)
      ≤ ∑ c ∈ univ.erase a, occp O (sgn n j c.val) b := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have e : univ.erase a = (univ : Finset (Fin p)).image a.succAbove := by
    rw [Fin.image_succAbove_univ, compl_eq_univ_sdiff, sdiff_singleton_eq_erase]
  rw [e, sum_image fun x _ y _ h => Fin.succAbove_right_injective h]
  simp only [sgn_succAbove _ a ha]
  set q := decide ((j / (p + 1)) % 2 = 1) with hq
  set F : ℕ → ℝ := fun i => occp O (decide (i % 2 = 1) != q) b with hF
  rw [Fin.sum_univ_eq_sum_range F]
  have pair : ∀ i, F (2 * i) + F (2 * i + 1) = occp O true b + occp O false b := by
    intro i
    have h1 : (2 * i) % 2 = 0 := by omega
    have h2 : (2 * i + 1) % 2 = 1 := by omega
    simp only [hF, h1, h2]
    cases q
    · simp [add_comm]
    · simp
  have even : ∀ h, ∑ i ∈ range (2 * h), F i = h * (occp O true b + occp O false b) := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        add_assoc, pair]
      push_cast; ring
  have Fnn : ∀ i, 0 ≤ F i := fun i => occp_nonneg _ _
  have h2 : ∑ i ∈ range (2 * (p / 2)), F i ≤ ∑ i ∈ range p, F i :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => Fnn i
  rw [even] at h2
  refine le_trans ?_ h2
  have h3 : ((p + 1 : ℕ) : ℝ) - 2 ≤ 2 * ((p / 2 : ℕ) : ℝ) := by
    have : p + 1 ≤ 2 * (p / 2) + 2 := by omega
    have : ((p + 1 : ℕ) : ℝ) ≤ 2 * ((p / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
    linarith
  have h4 : 0 ≤ occp O true b + occp O false b := add_nonneg (occp_nonneg _ _) (occp_nonneg _ _)
  have := mul_le_mul_of_nonneg_right h3 h4
  linarith

variable (O) in
noncomputable def rho (b : ℤ) : ℝ := (occp O true b + occp O false b) / 2

variable (O) in
/-- The entropy gained per step, on average over a cycle. -/
noncomputable def value (n : ℕ) : ℝ :=
  Real.log O.σ
    + ∑ b ∈ Icc (1 : ℤ) B, (rho O b * Real.log (((n : ℝ) - 2) * rho O b)
        - Real.log B * (rho O b * Real.exp (-(((n : ℝ) - 2) * rho O b))))
    - 2 * B * Real.log 3 / ((n : ℝ) - 2)

lemma Ex_gain (hn : 0 < n) (j : ℕ) :
    Ex O j (gain (n := n) O hn j) = O.ent (sched' n j)
      + ∑ b ∈ Icc (1 : ℤ) B, occp O (!sched' n j) b *
        Ex O j (fun Y => Real.log (occup O (sgn n j) (act hn j) Y b + 1)
          - Real.log 3 * (2 / (occup O (sgn n j) (act hn j) Y b + 1))
          - Real.log B * (if occup O (sgn n j) (act hn j) Y b = 0 then 1 else 0)) := by
  set a := act hn j with ha
  set s := sched' n j with hs
  have hsa : sgn n j a.val = s := rfl
  set φ : ℤ → (Fin n → C) → ℝ := fun b Y => Real.log (occup O (sgn n j) a Y b + 1)
    - Real.log 3 * (2 / (occup O (sgn n j) a Y b + 1))
    - Real.log B * (if occup O (sgn n j) a Y b = 0 then 1 else 0) with hφ
  have indep : ∀ (b : ℤ) (Y : Fin n → C) (x : C), φ b (Function.update Y a x) = φ b Y := by
    intro b Y x
    have : occup O (sgn n j) a (Function.update Y a x) b = occup O (sgn n j) a Y b := by
      unfold occup
      congr 1
      refine filter_congr fun c _ => and_congr_right fun hc => ?_
      rw [Function.update_of_ne hc]
    simp only [hφ, this]
  have e : gain (n := n) O hn j = fun Y =>
      (∑ c', O.P s (Y a) c' * -Real.log (O.P s (Y a) c'))
      + ∑ c', O.P s (Y a) c' * ∑ i, φ (O.bins (!s) c' i) Y := by
    funext Y
    unfold gain
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c' _ => mul_add _ _ _
  rw [e, Ex_add]
  have h1 : Ex O j (fun Y => ∑ c', O.P s (Y a) c' * -Real.log (O.P s (Y a) c')) = O.ent s := by
    have h := Ex_indep (O := O) j a (fun x => ∑ c', O.P s x c' * -Real.log (O.P s x c'))
      (fun _ => 1) (fun _ _ => rfl)
    simp only [mul_one] at h
    rw [h, Ex_const, mul_one, hsa]
    rfl
  rw [h1]
  congr 1
  have h2 : ∀ c', Ex O j (fun Y => O.P s (Y a) c' * ∑ i, φ (O.bins (!s) c' i) Y)
      = (∑ x, O.law s x * O.P s x c') * ∑ i, Ex O j (φ (O.bins (!s) c' i)) := by
    intro c'
    rw [Ex_indep j a (fun x => O.P s x c') (fun Y => ∑ i, φ (O.bins (!s) c' i) Y)
      (fun Y x => sum_congr rfl fun i _ => indep _ _ _), Ex_sum, hsa]
  rw [Ex_sum]
  simp only [h2, O.stationary]
  simp only [sum_bins (O := O) (!s) _ (fun b => Ex O j (φ b)), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold occp
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma cycle_ge (hn : 3 ≤ n) (hB : 0 < B) (hn0 : 0 < n) :
    2 * n * value O n ≤ ∑ j ∈ range (2 * n), Ex O j (gain (n := n) O hn0 j) := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set ψ : ℤ → ℝ := fun b => Real.log (((n : ℝ) - 2) * rho O b)
    - Real.log 3 * (2 / (((n : ℝ) - 2) * rho O b))
    - Real.log B * Real.exp (-(((n : ℝ) - 2) * rho O b)) with hψ
  have step : ∀ j, O.ent (sched' n j) + ∑ b ∈ Icc (1 : ℤ) B, occp O (!sched' n j) b * ψ b
      ≤ Ex O j (gain (n := n) O hn0 j) := by
    intro j
    rw [Ex_gain]
    refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
    rcases (occp_nonneg (O := O) (!sched' n j) b).lt_or_eq with h | h
    swap
    · rw [← h, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have rpos : 0 < rho O b := by
      unfold rho
      have h1 := occp_nonneg (O := O) true b
      have h2 := occp_nonneg (O := O) false b
      cases hs : sched' n j <;> rw [hs] at h <;> simp at h <;> linarith
    have := Ex_bin (O := O) (k := j) (a := act hn0 j) (b := b) (mul_pos hn2 rpos)
      (sum_others_ge hn j (act hn0 j) rfl b)
    rw [if_pos hB, mul_one] at this
    exact this
  refine le_trans ?_ (sum_le_sum fun j _ => step j)
  rw [sum_add_distrib, sum_comm]
  have h1 : ∑ j ∈ range (2 * n), O.ent (sched' n j) = n * (2 * Real.log O.σ) := by
    rw [← O.ent_add]
    exact sum_cycle hn0 O.ent
  have h2 : ∀ b, ∑ j ∈ range (2 * n), occp O (!sched' n j) b * ψ b = 2 * n * (rho O b * ψ b) := by
    intro b
    have h := sum_cycle hn0 (fun s => occp O (!s) b * ψ b)
    simp only [Bool.not_true, Bool.not_false] at h
    rw [show (∑ j ∈ range (2 * n), occp O (!sched' n j) b * ψ b)
      = n * (occp O false b * ψ b + occp O true b * ψ b) from h]
    unfold rho; ring
  rw [h1]
  simp only [h2, ← mul_sum]
  have bound : ∑ b ∈ Icc (1 : ℤ) B, (rho O b * Real.log (((n : ℝ) - 2) * rho O b)
        - Real.log B * (rho O b * Real.exp (-(((n : ℝ) - 2) * rho O b))))
      - 2 * B * Real.log 3 / ((n : ℝ) - 2)
      ≤ ∑ b ∈ Icc (1 : ℤ) B, rho O b * ψ b := by
    have c : 2 * (B : ℝ) * Real.log 3 / ((n : ℝ) - 2)
        = ∑ _b ∈ Icc (1 : ℤ) B, 2 * Real.log 3 / ((n : ℝ) - 2) := by
      rw [sum_const, Int.card_Icc, nsmul_eq_mul]
      have : ((B : ℤ) + 1 - 1).toNat = B := by omega
      rw [this]; ring
    rw [c, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have r0 : 0 ≤ rho O b := by
      unfold rho
      linarith [occp_nonneg (O := O) true b, occp_nonneg (O := O) false b]
    rcases r0.lt_or_eq with h | h
    swap
    · rw [← h]
      simp only [zero_mul, mul_zero, sub_zero, zero_sub]
      exact neg_nonpos.2 (div_nonneg (mul_nonneg zero_le_two l3) hn2.le)
    have e : rho O b * ψ b = rho O b * Real.log (((n : ℝ) - 2) * rho O b)
        - Real.log B * (rho O b * Real.exp (-(((n : ℝ) - 2) * rho O b)))
        - 2 * Real.log 3 / ((n : ℝ) - 2) := by
      simp only [hψ]
      have := h.ne'
      have := hn2.ne'
      field_simp
      ring
    rw [e]
  have := mul_le_mul_of_nonneg_left bound (show (0 : ℝ) ≤ 2 * n by positivity)
  unfold value
  nlinarith [this]

lemma gain_periodic (hn : 0 < n) (j : ℕ) :
    Ex O (j + 2 * n) (gain (n := n) O hn (j + 2 * n)) = Ex O j (gain O hn j) := by
  have s : sgn n (j + 2 * n) = sgn n j := funext fun c => sgn_period hn
  have a : act hn (j + 2 * n) = act hn j := Fin.ext (by
    show (j + 2 * n) % n = j % n
    rw [Nat.add_mul_mod_self_right])
  have sc : sched' n (j + 2 * n) = sched' n j := by
    unfold sched'
    have : (j + 2 * n) % n = j % n := by rw [Nat.add_mul_mod_self_right]
    rw [this, s]
  unfold Ex mass gain
  simp only [s, a, sc]

/-- **Entropy bound.** -/
theorem log_L_ge (hn : 3 ≤ n) (hB : 0 < B) (r : ℕ) :
    ((2 * n * r : ℕ) : ℝ) * value O n ≤ Real.log (L n m (sched' n) (2 * n * r)) := by
  have hn0 : 0 < n := by omega
  refine le_trans ?_ (log_L_ge_sum (O := O) hn0 hB _)
  induction r with
  | zero => simp
  | succ r ih =>
    have per : ∀ r j, Ex O (2 * n * r + j) (gain (n := n) O hn0 (2 * n * r + j))
        = Ex O j (gain O hn0 j) := by
      intro r
      induction r with
      | zero => intro j; rw [Nat.mul_zero, Nat.zero_add]
      | succ r ih =>
        intro j
        rw [show 2 * n * (r + 1) + j = 2 * n * r + j + 2 * n by ring, gain_periodic, ih]
    rw [show 2 * n * (r + 1) = 2 * n * r + 2 * n by ring, sum_range_add]
    simp only [per]
    have := cycle_ge (O := O) hn hB hn0
    push_cast at ih ⊢
    linarith

end RibbonTilings
