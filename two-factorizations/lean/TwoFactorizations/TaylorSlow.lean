module

public import OneFactorizations.Cumulants.Cumulant
public import TwoFactorizations.TaylorCount
public import TwoFactorizations.TwoFactorCount

/-!
# The normalized number of completions varies slowly

`H N p q k = val p q (N-k-p-q) N! / (2^(p+q) (N-k)! a_N)`. Every finite difference of `H` in `k`, `p` or `q` gains a
factor `1/N`. This follows from the recurrences of `val` and of the number of 2-regular graphs.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset Filter Asymptotics
open OneFactorizations.Cumulants (Ord ord_const Ord.mono Ord.mul Ord.congr')
open TwoFactorizations.TFC

noncomputable section

/-! ## One variable -/

/-- The finite differences of order `b ≤ M` are `O(N^{-(a+b)})`. -/
def Sl : ℕ → ℕ → (ℕ → ℕ → ℝ) → Prop
  | 0, a, F => ∀ k, Ord a fun N => F N k
  | M + 1, a, F => (∀ k, Ord a fun N => F N k) ∧ Sl M (a + 1) fun N k => F N (k + 1) - F N k

lemma Sl.pt {M a F} (h : Sl M a F) (k : ℕ) : Ord a fun N => F N k := by
  cases M with
  | zero => exact h k
  | succ M => exact h.1 k

lemma Sl.pred {M : ℕ} : ∀ {a F}, Sl (M + 1) a F → Sl M a F := by
  induction M with
  | zero => intro a F h; exact h.1
  | succ M ih => intro a F h; exact ⟨h.1, ih h.2⟩

lemma Sl.congr {M : ℕ} : ∀ {a F F'}, Sl M a F → (∀ k, ∀ᶠ N in atTop, F N k = F' N k) → Sl M a F' := by
  induction M with
  | zero => intro a F F' h e k; exact (h k).congr' (e k)
  | succ M ih =>
    intro a F F' h e
    refine ⟨fun k => (h.1 k).congr' (e k), ih h.2 fun k => ?_⟩
    filter_upwards [e k, e (k + 1)] with N h1 h2
    rw [h1, h2]

lemma Sl.mono {M : ℕ} : ∀ {a a' F}, Sl M a F → a' ≤ a → Sl M a' F := by
  induction M with
  | zero => intro a a' F h e k; exact (h k).mono e
  | succ M ih => intro a a' F h e; exact ⟨fun k => (h.1 k).mono e, ih h.2 (by omega)⟩

lemma Sl.add {M : ℕ} : ∀ {a F G}, Sl M a F → Sl M a G → Sl M a fun N k => F N k + G N k := by
  induction M with
  | zero => intro a F G h h' k; exact IsBigO.add (h k) (h' k)
  | succ M ih =>
    intro a F G h h'
    refine ⟨fun k => IsBigO.add (h.1 k) (h'.1 k), (ih h.2 h'.2).congr fun k => Eventually.of_forall fun N => ?_⟩
    ring

lemma Sl.shift {M : ℕ} : ∀ {a F}, Sl M a F → Sl M a fun N k => F N (k + 1) := by
  induction M with
  | zero => intro a F h k; exact h (k + 1)
  | succ M ih => intro a F h; exact ⟨fun k => h.1 (k + 1), ih h.2⟩

lemma Sl.mul {M : ℕ} : ∀ {a b F G}, Sl M a F → Sl M b G → Sl M (a + b) fun N k => F N k * G N k := by
  induction M with
  | zero => intro a b F G h h' k; exact (h k).mul (h' k)
  | succ M ih =>
    intro a b F G h h'
    refine ⟨fun k => (h.1 k).mul (h'.1 k), ?_⟩
    have h1 := ih h.2 h'.pred.shift
    have h2 := ih h.pred h'.2
    refine ((h1.mono (by omega : a + b + 1 ≤ a + 1 + b)).add (h2.mono (by omega : a + b + 1 ≤ a + (b + 1)))).congr
      fun k => Eventually.of_forall fun N => ?_
    ring

lemma sl_const {M : ℕ} : ∀ {a : ℕ} {g : ℕ → ℝ}, Ord a g → Sl M a fun N _ => g N := by
  induction M with
  | zero => intro a g h k; exact h
  | succ M ih =>
    intro a g h
    refine ⟨fun k => h, ?_⟩
    have : Sl M (a + 1) fun (_ : ℕ) (_ : ℕ) => (0 : ℝ) := ih (g := fun _ => 0) (isBigO_zero _ _)
    exact this.congr fun k => Eventually.of_forall fun N => by simp

lemma sl_ode {a : ℕ} {F : ℕ → ℕ → ℝ} (h0 : ∀ k, Ord a fun N => F N k)
    (h : ∀ M, Sl M a F → Sl M (a + 1) fun N k => F N (k + 1) - F N k) : ∀ M, Sl M a F := by
  intro M
  induction M with
  | zero => exact h0
  | succ M ih => exact ⟨h0, h M ih⟩

lemma ord_inv : Ord 1 fun N : ℕ => (N : ℝ)⁻¹ := by
  unfold OneFactorizations.Cumulants.Ord; simp only [pow_one]; exact isBigO_refl _ _

/-- `N / (N - k)`. -/
def Iv (N k : ℕ) : ℝ := (1 - k * (N : ℝ)⁻¹)⁻¹

lemma inv_mul_Iv {N k : ℕ} (h : k < N) : (N : ℝ)⁻¹ * Iv N k = ((N - k : ℕ) : ℝ)⁻¹ := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold Iv
  rw [← _root_.mul_inv, Nat.cast_sub h.le]
  congr 1
  field_simp

lemma sl_Iv (M : ℕ) : Sl M 0 Iv := by
  refine sl_ode (fun k => ?_) (fun M h => ?_) M
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h1 : (k : ℝ) * (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h0]
      have : ((2 * k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      push_cast at this; linarith
    unfold Iv
    rw [pow_zero, norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by norm_num)
  · have h1 : Sl M 1 fun N k => (N : ℝ)⁻¹ * (Iv N k * Iv N (k + 1)) := (sl_const ord_inv).mul (h.mul h.shift)
    refine h1.congr fun k => ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with N hN
    have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hN' : ((k + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at hN'
    have a1 : (N : ℝ) - k ≠ 0 := by intro h; linarith
    have a2 : (N : ℝ) - (k + 1) ≠ 0 := by intro h; linarith
    have e1 : Iv N k = N / (N - k) := by unfold Iv; field_simp
    have e2 : Iv N (k + 1) = N / (N - (k + 1)) := by unfold Iv; push_cast; field_simp
    rw [e1, e2]
    field_simp
    ring

/-! ## The number of 2-regular graphs -/

lemma bb_nonneg (n : ℕ) : 0 ≤ bb n := by
  have h := tc_eq n
  have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (0 : ℝ) ≤ n.factorial * bb n := h ▸ Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_right h2 h1

lemma bb_le_two (m : ℕ) : bb (m + 2) ≤ 2 * bb (m + 3) := by
  have h := bb_rec m
  have h0 := bb_nonneg m
  have h2 := bb_nonneg (m + 2)
  have h3 := bb_nonneg (m + 3)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  by_contra hc
  push Not at hc
  nlinarith

lemma bb_le_pow (k : ℕ) : ∀ n, 2 ≤ n → bb n ≤ 2 ^ k * bb (n + k) := by
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 := bb_le_two m
    have h2 := ih (m + 3) (by omega)
    rw [show m + 2 + (k + 1) = m + 3 + k by ring, pow_succ]
    linarith

lemma bb_pos {n : ℕ} (hn : 3 ≤ n) : 0 < bb n := by
  have h := bb_rec 0
  simp only [zero_add, bb_two, bb_zero] at h
  have h3 : 0 < bb 3 := by push_cast at h; linarith
  have h1 := bb_le_pow (n - 3) 3 (by norm_num)
  rw [show 3 + (n - 3) = n by omega] at h1
  exact pos_of_mul_pos_right (h3.trans_le h1) (by positivity)

/-- `bb (N-k) / bb N`. -/
def Ub (N k : ℕ) : ℝ := bb (N - k) / bb N

lemma sl_Ub (M : ℕ) : Sl M 0 Ub := by
  refine sl_ode (fun k => ?_) (fun M h => ?_) M
  · refine IsBigO.of_bound (2 ^ k) ?_
    filter_upwards [eventually_ge_atTop (k + 3)] with N hN
    have h0 := bb_pos (by omega : 3 ≤ N)
    have h1 := bb_le_pow k (N - k) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1
    unfold Ub
    rw [pow_zero, norm_one, mul_one, Real.norm_of_nonneg (div_nonneg (bb_nonneg _) h0.le), div_le_iff₀ h0]
    exact h1
  · have h1 : Sl M 1 fun N k => (N : ℝ)⁻¹ * (Iv N k * (Ub N (k + 1) + (-(1 / 2)) * Ub N (k + 3))) :=
      (sl_const ord_inv).mul ((sl_Iv M).mul (h.shift.add ((sl_const (ord_const _)).mul h.shift.shift.shift)))
    refine h1.congr fun k => ?_
    filter_upwards [eventually_ge_atTop (k + 3)] with N hN
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 + k := ⟨N - k - 3, by omega⟩
    have h0 := (bb_pos (by omega : 3 ≤ m + 3 + k)).ne'
    rw [← mul_assoc, inv_mul_Iv (by omega)]
    unfold Ub
    rw [show m + 3 + k - (k + 1) = m + 2 by omega, show m + 3 + k - (k + 3) = m by omega,
      show m + 3 + k - k = m + 3 by omega]
    have h := bb_rec m
    have h3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at h3 ⊢
    field_simp
    linear_combination 2 * h

/-! ## Three variables -/

/-- The mixed differences, with at most `m` of them in `p` and `q`, gain a factor `1/N` each. -/
def SlP : ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℝ) → Prop
  | 0, a, F => ∀ p q M, Sl M a fun N => F N p q
  | m + 1, a, F => (∀ p q M, Sl M a fun N => F N p q) ∧
      SlP m (a + 1) (fun N p q k => F N (p + 1) q k - F N p q k) ∧
      SlP m (a + 1) (fun N p q k => F N p (q + 1) k - F N p q k)

lemma SlP.base {m a F} (h : SlP m a F) : ∀ p q M, Sl M a fun N => F N p q := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

lemma SlP.pred {m : ℕ} : ∀ {a F}, SlP (m + 1) a F → SlP m a F := by
  induction m with
  | zero => intro a F h; exact h.1
  | succ m ih => intro a F h; exact ⟨h.1, ih h.2.1, ih h.2.2⟩

lemma SlP.congr {m : ℕ} : ∀ {a F F'}, SlP m a F → (∀ p q k, ∀ᶠ N in atTop, F N p q k = F' N p q k) → SlP m a F' := by
  induction m with
  | zero => intro a F F' h e p q M; exact (h p q M).congr (e p q)
  | succ m ih =>
    intro a F F' h e
    refine ⟨fun p q M => (h.1 p q M).congr (e p q), ih h.2.1 fun p q k => ?_, ih h.2.2 fun p q k => ?_⟩
    · filter_upwards [e p q k, e (p + 1) q k] with N h1 h2
      rw [h1, h2]
    · filter_upwards [e p q k, e p (q + 1) k] with N h1 h2
      rw [h1, h2]

lemma SlP.mono {m : ℕ} : ∀ {a a' F}, SlP m a F → a' ≤ a → SlP m a' F := by
  induction m with
  | zero => intro a a' F h e p q M; exact (h p q M).mono e
  | succ m ih =>
    intro a a' F h e
    exact ⟨fun p q M => (h.1 p q M).mono e, ih h.2.1 (by omega), ih h.2.2 (by omega)⟩

lemma SlP.add {m : ℕ} : ∀ {a F G}, SlP m a F → SlP m a G → SlP m a fun N p q k => F N p q k + G N p q k := by
  induction m with
  | zero => intro a F G h h' p q M; exact (h p q M).add (h' p q M)
  | succ m ih =>
    intro a F G h h'
    refine ⟨fun p q M => (h.1 p q M).add (h'.1 p q M),
      (ih h.2.1 h'.2.1).congr fun p q k => Eventually.of_forall fun N => ?_,
      (ih h.2.2 h'.2.2).congr fun p q k => Eventually.of_forall fun N => ?_⟩ <;> ring

lemma SlP.shiftk {m : ℕ} : ∀ {a F}, SlP m a F → SlP m a fun N p q k => F N p q (k + 1) := by
  induction m with
  | zero => intro a F h p q M; exact (h p q M).shift
  | succ m ih => intro a F h; exact ⟨fun p q M => (h.1 p q M).shift, ih h.2.1, ih h.2.2⟩

lemma SlP.shiftp {m : ℕ} : ∀ {a F}, SlP m a F → SlP m a fun N p q k => F N (p + 1) q k := by
  induction m with
  | zero => intro a F h p q M; exact h (p + 1) q M
  | succ m ih => intro a F h; exact ⟨fun p q M => h.1 (p + 1) q M, ih h.2.1, ih h.2.2⟩

lemma SlP.shiftq {m : ℕ} : ∀ {a F}, SlP m a F → SlP m a fun N p q k => F N p (q + 1) k := by
  induction m with
  | zero => intro a F h p q M; exact h p (q + 1) M
  | succ m ih => intro a F h; exact ⟨fun p q M => h.1 p (q + 1) M, ih h.2.1, ih h.2.2⟩

lemma SlP.mul {m : ℕ} : ∀ {a b F G}, SlP m a F → SlP m b G →
    SlP m (a + b) fun N p q k => F N p q k * G N p q k := by
  induction m with
  | zero => intro a b F G h h' p q M; exact (h p q M).mul (h' p q M)
  | succ m ih =>
    intro a b F G h h'
    refine ⟨fun p q M => (h.1 p q M).mul (h'.1 p q M), ?_, ?_⟩
    · refine (((ih h.2.1 h'.pred.shiftp).mono (by omega : a + b + 1 ≤ a + 1 + b)).add
        ((ih h.pred h'.2.1).mono (by omega : a + b + 1 ≤ a + (b + 1)))).congr
        fun p q k => Eventually.of_forall fun N => ?_
      ring
    · refine (((ih h.2.2 h'.pred.shiftq).mono (by omega : a + b + 1 ≤ a + 1 + b)).add
        ((ih h.pred h'.2.2).mono (by omega : a + b + 1 ≤ a + (b + 1)))).congr
        fun p q k => Eventually.of_forall fun N => ?_
      ring

lemma slP_k {m : ℕ} : ∀ {a : ℕ} {G : ℕ → ℕ → ℝ}, (∀ M, Sl M a G) → SlP m a fun N _ _ k => G N k := by
  induction m with
  | zero => intro a G h p q M; exact h M
  | succ m ih =>
    intro a G h
    have h0 : SlP m (a + 1) fun (_ _ _ _ : ℕ) => (0 : ℝ) :=
      ih (G := fun _ _ => 0) fun M => sl_const (g := fun _ => 0) (isBigO_zero _ _)
    refine ⟨fun p q M => h M, h0.congr fun p q k => Eventually.of_forall fun N => ?_,
      h0.congr fun p q k => Eventually.of_forall fun N => ?_⟩ <;> simp

lemma slP_const {m a : ℕ} {g : ℕ → ℝ} (h : Ord a g) : SlP m a fun N _ _ _ => g N := slP_k fun _ => sl_const h

lemma slP_lin (m : ℕ) : SlP m 0 fun N p q _ => ((p : ℝ) + q) * (N : ℝ)⁻¹ := by
  have h0 : ∀ p q M : ℕ, Sl M 0 fun (N : ℕ) (_ : ℕ) => ((p : ℝ) + q) * (N : ℝ)⁻¹ := fun p q M =>
    sl_const (((ord_const _).mul ord_inv).mono (Nat.zero_le _))
  cases m with
  | zero => exact h0
  | succ m =>
    refine ⟨h0, (slP_const ord_inv).congr fun p q k => Eventually.of_forall fun N => ?_,
      (slP_const ord_inv).congr fun p q k => Eventually.of_forall fun N => ?_⟩ <;> push_cast <;> ring

/-! ## The normalized number of completions -/

/-- The normalized number of completions. -/
def Hn (N p q k : ℕ) : ℝ :=
  val p q (N - k - p - q) * (N.factorial : ℝ) / (2 ^ (p + q) * ((N - k).factorial : ℝ) * tc N)

/-- The coefficient of the recurrence. -/
def cf (N p q k : ℕ) : ℝ :=
  (1 / 2) * ((N : ℝ)⁻¹ * (Iv N k * (1 + (-1) * (((p : ℝ) + q) * (N : ℝ)⁻¹ * Iv N (k + 1)))))

lemma slP_cf (m : ℕ) : SlP m 1 cf := by
  have h1 : SlP m 0 fun N _ _ k => Iv N k := slP_k sl_Iv
  have h2 := (slP_const (m := m) (ord_const (-1))).mul ((slP_lin m).mul h1.shiftk)
  have h3 := (slP_const (m := m) (ord_const 1)).add h2
  exact (slP_const (m := m) (ord_const (1 / 2))).mul ((slP_const (m := m) ord_inv).mul (h1.mul h3))

lemma tc_pos {N : ℕ} (hN : 3 ≤ N) : (0 : ℝ) < tc N := by
  rw [tc_eq]
  exact mul_pos (by exact_mod_cast N.factorial_pos) (bb_pos hN)

lemma Hn_zero (k : ℕ) : ∀ᶠ N in atTop, Ub N k = Hn N 0 0 k := by
  filter_upwards [eventually_ge_atTop 3] with N hN
  unfold Hn Ub
  simp only [Nat.sub_zero, val_zero, add_zero, pow_zero, one_mul]
  rw [tc_eq, tc_eq]
  have h1 := (bb_pos hN).ne'
  have h2 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have h3 : ((N - k).factorial : ℝ) ≠ 0 := by exact_mod_cast (N - k).factorial_ne_zero
  field_simp

lemma Hn_p (p q k : ℕ) : ∀ᶠ N in atTop, cf N p q k * Hn N p q (k + 2) = Hn N (p + 1) q k - Hn N p q k := by
  filter_upwards [eventually_ge_atTop (k + p + q + 4)] with N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + p + q + k := ⟨N - (k + p + q + 1), by omega⟩
  set N := n + 1 + p + q + k with hNd
  have ht := (tc_pos (by omega : 3 ≤ N)).ne'
  obtain ⟨s, hs⟩ : ∃ s, n + p + q = s + 1 := ⟨n + p + q - 1, by omega⟩
  have ek : N - k = s + 2 := by omega
  have ek1 : N - (k + 1) = s + 1 := by omega
  have ek2 : N - (k + 2) = s := by omega
  have e1 : cf N p q k = (1 / 2) * (((s + 2 : ℕ) : ℝ)⁻¹ * (1 - (p + q) * ((s + 1 : ℕ) : ℝ)⁻¹)) := by
    have i1 := inv_mul_Iv (N := N) (k := k) (by omega)
    have i2 := inv_mul_Iv (N := N) (k := k + 1) (by omega)
    rw [ek] at i1
    rw [ek1] at i2
    unfold cf
    rw [← i1, ← i2]
    ring
  rw [e1]
  unfold Hn
  rw [ek, ek2, show s + 2 - (p + 1) - q = n by omega, show s + 2 - p - q = n + 1 by omega,
    show s - p - q = n - 1 by omega, val_succ_left]
  have f1 : ((s + 2).factorial : ℝ) = (s + 2) * ((s + 1) * s.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f0 : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hs2 : (s : ℝ) + 2 ≠ 0 := by positivity
  have hn : (n : ℝ) = s + 1 - p - q := by
    have : ((n + p + q : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) := by rw [hs]
    push_cast at this; linarith
  rw [f1, show p + 1 + q = p + q + 1 by ring, pow_succ (2 : ℝ) (p + q), hn]
  push_cast
  field_simp
  ring

lemma Hn_q (p q k : ℕ) : ∀ᶠ N in atTop,
    cf N p q k * Hn N p q (k + 2) + (1 / 2) * ((N : ℝ)⁻¹ * (Iv N k * Hn N p q (k + 1))) =
      Hn N p (q + 1) k - Hn N p q k := by
  filter_upwards [Hn_p p q k, eventually_ge_atTop (k + p + q + 4)] with N hp hN
  rw [hp, ← mul_assoc (N : ℝ)⁻¹, inv_mul_Iv (by omega)]
  have ht := (tc_pos (by omega : 3 ≤ N)).ne'
  obtain ⟨s, hs⟩ : ∃ s, N - k = s + 1 := ⟨N - k - 1, by omega⟩
  unfold Hn
  rw [show N - (k + 1) = s by omega, hs, show s + 1 - (p + 1) - q = s - p - q by omega,
    show s + 1 - p - (q + 1) = s - p - q by omega, val_succ_right]
  have f1 : ((s + 1).factorial : ℝ) = (s + 1) * s.factorial := by rw [Nat.factorial_succ]; push_cast; ring
  have f0 : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  rw [f1, show p + 1 + q = p + q + 1 by ring, show p + (q + 1) = p + q + 1 by ring, pow_succ (2 : ℝ) (p + q)]
  push_cast
  field_simp
  ring

lemma sl_Hn (p q M : ℕ) : Sl M 0 fun N => Hn N p q := by
  induction q with
  | zero =>
    induction p with
    | zero => exact (sl_Ub M).congr Hn_zero
    | succ p ih =>
      have h := ((slP_cf 0) p 0 M).mul ih.shift.shift
      refine (ih.add (h.mono (Nat.zero_le _))).congr fun k => ?_
      filter_upwards [Hn_p p 0 k] with N hN
      rw [hN]; ring
  | succ q ih =>
    have h1 := ((slP_cf 0) p q M).mul ih.shift.shift
    have h2 := (sl_const (M := M) (ord_const (1 / 2))).mul ((sl_const (M := M) ord_inv).mul ((sl_Iv M).mul ih.shift))
    refine (ih.add ((h1.mono (Nat.zero_le _)).add (h2.mono (Nat.zero_le _)))).congr fun k => ?_
    filter_upwards [Hn_q p q k] with N hN
    rw [hN]; ring

/-- **The normalized number of completions varies slowly.** -/
theorem slP_Hn (m : ℕ) : SlP m 0 Hn := by
  induction m with
  | zero => exact sl_Hn
  | succ m ih =>
    have h1 := (slP_cf m).mul ih.shiftk.shiftk
    have h2 := (slP_const (m := m) (ord_const (1 / 2))).mul
      ((slP_const (m := m) ord_inv).mul ((slP_k (m := m) sl_Iv).mul ih.shiftk))
    exact ⟨sl_Hn, h1.congr Hn_p, (h1.add h2).congr Hn_q⟩

/-! ## Newton's formula -/

/-- The finite difference. -/
def dk (f : ℕ → ℝ) : ℕ → ℝ := fun k => f (k + 1) - f k

lemma newton1 (f : ℕ → ℝ) {K n : ℕ} (hn : n ≤ K) :
    f n = ∑ m ∈ range (K + 1), (n.choose m : ℝ) * dk^[m] f 0 := by
  have key : ∀ n (f : ℕ → ℝ), f n = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * dk^[m] f 0 := by
    intro n f
    have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
    simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h
    exact h
  rw [key n f]
  refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hm), Nat.cast_zero, zero_mul]

lemma Sl.iter {b : ℕ} : ∀ {a F}, (∀ M, Sl M a F) → ∀ k, Ord (a + b) fun N => dk^[b] (F N) k := by
  induction b with
  | zero => intro a F h k; exact h 0 k
  | succ b ih =>
    intro a F h k
    exact (ih (fun M => (h (M + 1)).2) k).mono (by omega)

lemma SlP.iterq {b : ℕ} : ∀ {a F}, (∀ m, SlP m a F) →
    ∀ m, SlP m (a + b) fun N p q k => dk^[b] (fun q => F N p q k) q := by
  induction b with
  | zero => intro a F h m; exact h m
  | succ b ih => intro a F h m; exact (ih (fun m => (h (m + 1)).2.2) m).mono (by omega)

lemma SlP.iterp {b : ℕ} : ∀ {a F}, (∀ m, SlP m a F) →
    ∀ m, SlP m (a + b) fun N p q k => dk^[b] (fun p => F N p q k) p := by
  induction b with
  | zero => intro a F h m; exact h m
  | succ b ih => intro a F h m; exact (ih (fun m => (h (m + 1)).2.1) m).mono (by omega)

/-- **The expansion of the normalized number of completions.** -/
theorem expand_Hn : ∃ D : ℕ → ℕ → ℕ → ℕ → ℝ, (∀ m₂ m₁ m₀, Ord (m₂ + m₁ + m₀) (D m₂ m₁ m₀)) ∧
    ∀ N K p q k, p ≤ K → q ≤ K → k ≤ K → Hn N p q k =
      ∑ m₂ ∈ range (K + 1), ∑ m₁ ∈ range (K + 1), ∑ m₀ ∈ range (K + 1),
        D m₂ m₁ m₀ N * ((q.choose m₂ : ℝ) * (p.choose m₁ : ℝ) * (k.choose m₀ : ℝ)) := by
  refine ⟨fun m₂ m₁ m₀ N => dk^[m₀] (fun k => dk^[m₁] (fun p => dk^[m₂] (fun q => Hn N p q k) 0) 0) 0,
    fun m₂ m₁ m₀ => ?_, fun N K p q k hp hq hk => ?_⟩
  · have h1 := SlP.iterp (b := m₁) (SlP.iterq (b := m₂) slP_Hn)
    have h2 := Sl.iter (b := m₀) (fun M => (h1 0) 0 0 M) 0
    exact h2.mono (by omega)
  · rw [newton1 (fun q => Hn N p q k) hq]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [newton1 (fun p => dk^[m₂] (fun q => Hn N p q k) 0) hp, mul_sum]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [newton1 (fun k => dk^[m₁] (fun p => dk^[m₂] (fun q => Hn N p q k) 0) 0) hk, mul_sum, mul_sum]
    refine sum_congr rfl fun m₀ _ => ?_
    ring

end

end TwoFactorizations.Taylor
