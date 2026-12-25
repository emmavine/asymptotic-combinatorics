module

public import Mathlib

@[expose] public section

/-!
# Lemma IX.3: domination of factorial moments by independent capped variables

The article uses capped Poisson variables; here `X_v` takes the value `n ∈ [1,a]` with probability
`μ_v^n / n!`, which already gives `E (X)_n ≥ μ^n`, and the average of `exp(Q(X))` is bounded by
integrating out one variable at a time (no derivative in the parameter).
-/

namespace BoundedDegree.Local.Boundary

open Finset Real

noncomputable section

/-! ## The cone of nonnegative combinations of falling factorials -/

section Cone

variable {V : Type*} [Fintype V] [DecidableEq V]

def ffac (n l : V → ℕ) : ℝ := ∏ v, ((l v).descFactorial (n v) : ℝ)

inductive Cone : ((V → ℕ) → ℝ) → Prop
  | zero : Cone fun _ => 0
  | add {F G} : Cone F → Cone G → Cone fun l => F l + G l
  | smul {F} (c : ℝ) : 0 ≤ c → Cone F → Cone fun l => c * F l
  | ff (n : V → ℕ) : Cone (ffac n)

/-- Multiplication by `Q` preserves the cone. -/
def Mul (Q : (V → ℕ) → ℝ) : Prop := ∀ F, Cone F → Cone fun l => Q l * F l

lemma cone_one : Cone (fun _ : V → ℕ => (1 : ℝ)) := by
  have e : (ffac (fun _ : V => 0)) = fun _ => 1 := by funext l; simp [ffac]
  rw [← e]; exact Cone.ff _

lemma desc_mul (x k : ℕ) : x * x.descFactorial k = x.descFactorial (k + 1) + k * x.descFactorial k := by
  rcases lt_or_ge x k with h | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.descFactorial_eq_zero_iff_lt.2 (Nat.lt_succ_of_lt h)]
  · rw [Nat.descFactorial_succ, ← add_mul, Nat.sub_add_cancel h]

lemma mul_coord (u : V) : Mul (fun l : V → ℕ => (l u : ℝ)) := by
  intro F hF
  induction hF with
  | zero => simpa using Cone.zero
  | add _ _ h1 h2 => simpa only [mul_add] using h1.add h2
  | smul c c0 _ ih =>
    have e : ∀ l : V → ℕ, ∀ x : ℝ, (l u : ℝ) * (c * x) = c * ((l u : ℝ) * x) := fun l x => by ring
    simpa only [e] using ih.smul c c0
  | ff n =>
    have e : (fun l : V → ℕ => (l u : ℝ) * ffac n l)
        = fun l => ffac (Function.update n u (n u + 1)) l + (n u : ℝ) * ffac n l := by
      funext l
      unfold ffac
      rw [← mul_prod_erase univ _ (mem_univ u),
        ← mul_prod_erase univ (fun v => ((l v).descFactorial (Function.update n u (n u + 1) v) : ℝ)) (mem_univ u)]
      have h1 : ∏ v ∈ univ.erase u, ((l v).descFactorial (Function.update n u (n u + 1) v) : ℝ)
          = ∏ v ∈ univ.erase u, ((l v).descFactorial (n v) : ℝ) :=
        prod_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.1 hv).1]
      rw [h1, Function.update_self]
      have h2 : (l u : ℝ) * ((l u).descFactorial (n u) : ℝ)
          = ((l u).descFactorial (n u + 1) : ℝ) + (n u : ℝ) * ((l u).descFactorial (n u) : ℝ) := by
        exact_mod_cast desc_mul (l u) (n u)
      linear_combination (∏ v ∈ univ.erase u, ((l v).descFactorial (n v) : ℝ)) * h2
    rw [e]
    exact (Cone.ff _).add ((Cone.ff n).smul _ (Nat.cast_nonneg _))

lemma mul_const {c : ℝ} (c0 : 0 ≤ c) : Mul (fun _ : V → ℕ => c) := fun _ h => h.smul c c0

lemma Mul.add {P Q : (V → ℕ) → ℝ} (hP : Mul P) (hQ : Mul Q) : Mul fun l => P l + Q l := by
  intro F hF
  simpa only [add_mul] using (hP F hF).add (hQ F hF)

lemma Mul.mul {P Q : (V → ℕ) → ℝ} (hP : Mul P) (hQ : Mul Q) : Mul fun l => P l * Q l := by
  intro F hF
  simpa only [mul_assoc] using hP _ (hQ F hF)

lemma Mul.sum {ι : Type*} (s : Finset ι) (P : ι → (V → ℕ) → ℝ) (h : ∀ i ∈ s, Mul (P i)) :
    Mul fun l => ∑ i ∈ s, P i l := by
  classical
  induction s using Finset.induction with
  | empty => simpa using mul_const (V := V) le_rfl
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Mul.cone_pow {Q : (V → ℕ) → ℝ} (hQ : Mul Q) (k : ℕ) : Cone fun l => Q l ^ k := by
  induction k with
  | zero => simpa using cone_one
  | succ k ih => simpa only [pow_succ'] using hQ _ ih

lemma Mul.cone_exp_partial {Q : (V → ℕ) → ℝ} (hQ : Mul Q) (m : ℕ) :
    Cone fun l => ∑ k ∈ range m, Q l ^ k / (k.factorial : ℝ) := by
  induction m with
  | zero => simpa using Cone.zero
  | succ m ih =>
    simp only [sum_range_succ, div_eq_inv_mul (Q _ ^ m)]
    exact ih.add ((hQ.cone_pow m).smul _ (by positivity))

end Cone

/-! ## The capped law -/

def pr (a : ℕ) (μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 - ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) else μ ^ n / (n.factorial : ℝ)

lemma tail_le {a : ℕ} {μ : ℝ} (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 4) :
    ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) ≤ 2 * μ := by
  have h1 : ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) ≤ Real.exp μ - 1 := by
    have h := Real.sum_le_exp_of_nonneg μ0 (a + 1)
    have e : ∑ k ∈ range (a + 1), μ ^ k / (k.factorial : ℝ) = 1 + ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos a)]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
      rfl
    linarith
  have h2 : Real.exp μ - 1 ≤ 2 * μ := by
    have := Real.abs_exp_sub_one_le (x := μ) (by rw [abs_of_nonneg μ0]; linarith)
    rw [abs_of_nonneg μ0] at this
    exact (le_abs_self _).trans this
  exact h1.trans h2

lemma pr_nonneg {a n : ℕ} {μ : ℝ} (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 4) : 0 ≤ pr a μ n := by
  unfold pr
  split_ifs
  · have := tail_le (a := a) μ0 μ1; linarith
  · positivity

lemma sum_fin_split {a : ℕ} (f : ℕ → ℝ) : ∑ n : Fin (a + 1), f n = f 0 + ∑ k ∈ Icc 1 a, f k := by
  rw [Fin.sum_univ_eq_sum_range, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos a)]
  rfl

/-- The average of `g(X)`. -/
lemma sum_pr {a : ℕ} {μ : ℝ} (g : ℕ → ℝ) :
    ∑ n : Fin (a + 1), pr a μ n * g n = g 0 + ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) * (g k - g 0) := by
  rw [sum_fin_split (fun n => pr a μ n * g n)]
  have e : ∑ k ∈ Icc 1 a, pr a μ k * g k = ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) * g k :=
    sum_congr rfl fun k hk => by
      rw [pr, if_neg (by have := (mem_Icc.1 hk).1; omega)]
  rw [e, pr, if_pos rfl]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

lemma moment_ge {a n : ℕ} {μ : ℝ} (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 4) (hn : n ≤ a) :
    μ ^ n ≤ ∑ x : Fin (a + 1), pr a μ x * ((x : ℕ).descFactorial n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := sum_pr (a := a) (μ := μ) (fun _ => (1 : ℝ))
    simp only [sub_self, mul_zero, sum_const_zero, add_zero] at this
    simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one]
    exact this.ge
  · have hn' : n < a + 1 := by omega
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x : Fin (a + 1) => pr a μ x * ((x : ℕ).descFactorial n : ℝ))
      (fun x _ => mul_nonneg (pr_nonneg μ0 μ1) (Nat.cast_nonneg _)) (mem_univ ⟨n, hn'⟩))
    simp only [pr, if_neg h.ne', Nat.descFactorial_self]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-! ## Domination -/

variable {V : Type*} [Fintype V] [DecidableEq V]

def Ex (a : ℕ) (μ : V → ℝ) (F : (V → ℕ) → ℝ) : ℝ :=
  ∑ x : V → Fin (a + 1), (∏ v, pr a (μ v) (x v)) * F fun v => (x v : ℕ)

lemma Ex_ffac (a : ℕ) (μ : V → ℝ) (n : V → ℕ) :
    Ex a μ (ffac n) = ∏ v, ∑ x : Fin (a + 1), pr a (μ v) x * ((x : ℕ).descFactorial (n v) : ℝ) := by
  unfold Ex ffac
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib]

lemma domination_cone {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (l : Ω → V → ℕ) {a : ℕ} {H : ℝ} (μ : V → ℝ)
    (w0 : ∀ o ∈ s, 0 ≤ w o) (H0 : 0 ≤ H) (μ0 : ∀ v, 0 ≤ μ v) (μ1 : ∀ v, μ v ≤ 1 / 4)
    (hm : ∀ n : V → ℕ, ∑ o ∈ s, w o * ffac n (l o) ≤ H * ∏ v, μ v ^ n v)
    (F : (V → ℕ) → ℝ) (hF : Cone F) :
    ∑ o ∈ s with ∀ v, l o v ≤ a, w o * F (l o) ≤ H * Ex a μ F := by
  induction hF with
  | zero => simp [Ex]
  | add _ _ h1 h2 =>
    rename_i F G _ _
    have e : Ex a μ (fun l => F l + G l) = Ex a μ F + Ex a μ G := by
      unfold Ex; simp only [mul_add, sum_add_distrib]
    rw [e, mul_add]
    simp only [mul_add, sum_add_distrib]
    exact add_le_add h1 h2
  | @smul F c c0 _ ih =>
    have e1 : ∑ o ∈ s with ∀ v, l o v ≤ a, w o * (c * F (l o))
        = c * ∑ o ∈ s with ∀ v, l o v ≤ a, w o * F (l o) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e2 : Ex a μ (fun l => c * F l) = c * Ex a μ F := by
      unfold Ex; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e1, e2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih c0
  | ff n =>
    rw [Ex_ffac]
    have E0 : 0 ≤ ∏ v, ∑ x : Fin (a + 1), pr a (μ v) x * ((x : ℕ).descFactorial (n v) : ℝ) :=
      prod_nonneg fun v _ => sum_nonneg fun x _ =>
        mul_nonneg (pr_nonneg (μ0 v) (μ1 v)) (Nat.cast_nonneg _)
    by_cases h : ∀ v, n v ≤ a
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun o ho _ =>
        mul_nonneg (w0 o ho) (prod_nonneg fun _ _ => Nat.cast_nonneg _)) ((hm n).trans ?_)
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun v _ => pow_nonneg (μ0 v) _)
        fun v _ => moment_ge (μ0 v) (μ1 v) (h v)) H0
    · push Not at h
      obtain ⟨v, hv⟩ := h
      refine le_trans (le_of_eq (sum_eq_zero fun o ho => ?_)) (mul_nonneg H0 E0)
      have hz : (l o v).descFactorial (n v) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_le_of_lt ((mem_filter.1 ho).2 v) hv)
      rw [ffac, prod_eq_zero (mem_univ v) (by rw [hz, Nat.cast_zero]), mul_zero]

theorem domination {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (l : Ω → V → ℕ) {a : ℕ} {H : ℝ} (μ : V → ℝ)
    (w0 : ∀ o ∈ s, 0 ≤ w o) (H0 : 0 ≤ H) (μ0 : ∀ v, 0 ≤ μ v) (μ1 : ∀ v, μ v ≤ 1 / 4)
    (hm : ∀ n : V → ℕ, ∑ o ∈ s, w o * ffac n (l o) ≤ H * ∏ v, μ v ^ n v)
    (Q : (V → ℕ) → ℝ) (hQ : Mul Q) :
    ∑ o ∈ s with ∀ v, l o v ≤ a, w o * Real.exp (Q (l o)) ≤ H * Ex a μ (fun l => Real.exp (Q l)) := by
  have lim : ∀ x : ℝ, Filter.Tendsto (fun m => ∑ k ∈ range m, x ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp x)) := by
    intro x
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' (b := Filter.atTop)
    (f := fun m => ∑ o ∈ s with ∀ v, l o v ≤ a, w o * ∑ k ∈ range m, Q (l o) ^ k / (k.factorial : ℝ))
    (g := fun m => H * Ex a μ (fun l => ∑ k ∈ range m, Q l ^ k / (k.factorial : ℝ)))
    (tendsto_finsetSum _ fun o _ => (lim _).const_mul _) ?_
    (fun m => domination_cone s w l μ w0 H0 μ0 μ1 hm _ (hQ.cone_exp_partial m))
  unfold Ex
  exact (tendsto_finsetSum _ fun x _ => (lim _).const_mul _).const_mul H

/-! ## The average of the exponential of a quadratic form -/

lemma one_site {a : ℕ} {μ c B : ℝ} (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 4) (c0 : 0 ≤ c) (cB : c ≤ B)
    (f : ℕ → ℝ) (f0 : f 0 = 1) (fle : ∀ n ≤ a, f n ≤ Real.exp (a * c)) :
    ∑ n : Fin (a + 1), pr a μ n * f n ≤ Real.exp (2 * a * Real.exp (a * B) * μ * c) := by
  rw [sum_pr, f0]
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have ac : 0 ≤ (a : ℝ) * c := mul_nonneg a0 c0
  have d : Real.exp (a * c) - 1 ≤ a * c * Real.exp (a * B) := by
    have h1 : Real.exp (a * c) - 1 ≤ a * c * Real.exp (a * c) := by
      have h := Real.add_one_le_exp (-(a * c))
      have e : Real.exp (-(a * c)) * Real.exp (a * c) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (a * c)).le]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left cB a0)) ac)
  have d0 : 0 ≤ Real.exp (a * c) - 1 := by
    have := Real.one_le_exp ac; linarith
  have h2 : ∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ) * (f k - 1)
      ≤ (∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ)) * (Real.exp (a * c) - 1) := by
    rw [sum_mul]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := fle k (mem_Icc.1 hk).2
    linarith
  have h3 : (∑ k ∈ Icc 1 a, μ ^ k / (k.factorial : ℝ)) * (Real.exp (a * c) - 1)
      ≤ 2 * a * Real.exp (a * B) * μ * c := by
    refine (mul_le_mul (tail_le μ0 μ1) d d0 (by positivity)).trans_eq ?_
    ring
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith

theorem quad_bound {a : ℕ} {B : ℝ} : ∀ (m : ℕ) (b μ : Fin m → ℝ) (K : Fin m → Fin m → ℝ),
    (∀ v, 0 ≤ b v) → (∀ u v, 0 ≤ K u v) → (∀ u v, K u v = K v u) → (∀ v, 0 ≤ μ v) → (∀ v, μ v ≤ 1 / 4) →
    (∀ v, 2 * Real.exp (a * B) * μ v ≤ 1) → (∀ v, b v + a * K v v + 2 * a * ∑ u, K v u ≤ B) →
    Ex a μ (fun x => Real.exp (∑ v, b v * x v + ∑ u, ∑ v, K u v * x u * x v))
      ≤ Real.exp (2 * a * Real.exp (a * B) * ∑ v, μ v * (b v + a * K v v)
          + 2 * (2 * a * Real.exp (a * B)) ^ 2 * ∑ u, ∑ v, K u v * μ u * μ v) := by
  intro m
  induction m with
  | zero => intros; simp [Ex]
  | succ m ih =>
    intro b μ K b0 K0 Ks μ0 μ1 μe inv
    set κ : ℝ := 2 * a * Real.exp (a * B) with hκ
    have κ0 : 0 ≤ κ := by positivity
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    set b' : Fin m → ℝ := fun u => b u.succ + 2 * κ * μ 0 * K 0 u.succ with hb'
    set K' : Fin m → Fin m → ℝ := fun u v => K u.succ v.succ with hK'
    have b'0 : ∀ u, 0 ≤ b' u := fun u => add_nonneg (b0 _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two κ0) (μ0 0)) (K0 _ _))
    have κμ : κ * μ 0 ≤ a := by
      have := mul_le_mul_of_nonneg_left (μe 0) a0
      rw [mul_one] at this
      calc κ * μ 0 = a * (2 * Real.exp (a * B) * μ 0) := by rw [hκ]; ring
        _ ≤ a := this
    have inv' : ∀ v, b' v + a * K' v v + 2 * a * ∑ u, K' v u ≤ B := by
      intro v
      have h := inv v.succ
      rw [Fin.sum_univ_succ] at h
      have h1 : 2 * κ * μ 0 * K 0 v.succ ≤ 2 * a * K v.succ 0 := by
        rw [Ks v.succ 0]
        have := mul_le_mul_of_nonneg_right κμ (K0 0 v.succ)
        calc 2 * κ * μ 0 * K 0 v.succ = 2 * (κ * μ 0 * K 0 v.succ) := by ring
          _ ≤ 2 * (a * K 0 v.succ) := by linarith
          _ = 2 * a * K 0 v.succ := by ring
      simp only [hb', hK']
      linarith
    have IH := ih b' (fun u => μ u.succ) K' b'0 (fun _ _ => K0 _ _) (fun _ _ => Ks _ _) (fun _ => μ0 _)
      (fun _ => μ1 _) (fun _ => μe _) inv'
    have split : Ex a μ (fun x => Real.exp (∑ v, b v * x v + ∑ u, ∑ v, K u v * x u * x v))
        ≤ Real.exp (κ * μ 0 * (b 0 + a * K 0 0)) * Ex a (fun u => μ u.succ)
            (fun x => Real.exp (∑ v, b' v * x v + ∑ u, ∑ v, K' u v * x u * x v)) := by
      unfold Ex
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin (a + 1)).sum_comp, Fintype.sum_prod_type_right, mul_sum]
      refine sum_le_sum fun y _ => ?_
      set c : ℝ := b 0 + a * K 0 0 + 2 * ∑ u : Fin m, K 0 u.succ * (y u : ℕ) with hc
      set R : ℝ := ∑ v : Fin m, b v.succ * (y v : ℕ) + ∑ u : Fin m, ∑ v : Fin m, K' u v * (y u : ℕ) * (y v : ℕ)
        with hR
      have ya : ∀ u : Fin m, ((y u : ℕ) : ℝ) ≤ a := fun u => by
        exact_mod_cast Nat.lt_succ_iff.1 (y u).2
      have y0 : ∀ u : Fin m, (0 : ℝ) ≤ ((y u : ℕ) : ℝ) := fun u => Nat.cast_nonneg _
      have c0 : 0 ≤ c := add_nonneg (add_nonneg (b0 _) (mul_nonneg a0 (K0 _ _)))
        (mul_nonneg zero_le_two (sum_nonneg fun _ _ => mul_nonneg (K0 _ _) (y0 _)))
      have cB : c ≤ B := by
        have h := inv 0
        rw [Fin.sum_univ_succ] at h
        have h1 : ∑ u : Fin m, K 0 u.succ * (y u : ℕ) ≤ a * ∑ u : Fin m, K 0 u.succ := by
          rw [mul_sum]
          refine sum_le_sum fun u _ => ?_
          rw [mul_comm (a : ℝ)]
          exact mul_le_mul_of_nonneg_left (ya u) (K0 _ _)
        have h2 : 0 ≤ (a : ℝ) * K 0 0 := mul_nonneg a0 (K0 _ _)
        rw [hc]
        nlinarith
      have expo : ∀ n : ℕ,
          (∑ v : Fin (m + 1), b v * ((Fin.cons n (fun u => (y u : ℕ)) : Fin (m + 1) → ℕ) v)
            + ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
              K u v * ((Fin.cons n (fun u => (y u : ℕ)) : Fin (m + 1) → ℕ) u)
                * ((Fin.cons n (fun u => (y u : ℕ)) : Fin (m + 1) → ℕ) v))
          = R + (b 0 * n + K 0 0 * n * n + 2 * n * ∑ u : Fin m, K 0 u.succ * (y u : ℕ)) := by
        intro n
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib]
        have e : ∑ u : Fin m, K u.succ 0 * ((y u : ℕ) : ℝ) * n = n * ∑ u : Fin m, K 0 u.succ * (y u : ℕ) := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by rw [Ks u.succ 0]; ring
        have e' : ∑ v : Fin m, K 0 v.succ * n * ((y v : ℕ) : ℝ) = n * ∑ u : Fin m, K 0 u.succ * (y u : ℕ) := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
        rw [e, e', hR, hK']
        ring
      have term : ∀ n : Fin (a + 1),
          (∏ v, pr a (μ v) (((Fin.consEquiv fun _ : Fin (m + 1) => Fin (a + 1)) (n, y) v : Fin (a + 1)) : ℕ))
            * Real.exp (∑ v, b v * ((((Fin.consEquiv fun _ : Fin (m + 1) => Fin (a + 1)) (n, y) v : Fin (a + 1)) : ℕ) : ℝ)
              + ∑ u, ∑ v, K u v
                * ((((Fin.consEquiv fun _ : Fin (m + 1) => Fin (a + 1)) (n, y) u : Fin (a + 1)) : ℕ) : ℝ)
                * ((((Fin.consEquiv fun _ : Fin (m + 1) => Fin (a + 1)) (n, y) v : Fin (a + 1)) : ℕ) : ℝ))
          = ((∏ u : Fin m, pr a (μ u.succ) (y u)) * Real.exp R)
            * (pr a (μ 0) n * Real.exp (b 0 * (n : ℕ) + K 0 0 * (n : ℕ) * (n : ℕ)
                + 2 * (n : ℕ) * ∑ u : Fin m, K 0 u.succ * (y u : ℕ))) := by
        intro n
        have ec : ∀ v : Fin (m + 1), (((Fin.consEquiv fun _ : Fin (m + 1) => Fin (a + 1)) (n, y) v : Fin (a + 1)) : ℕ)
            = (Fin.cons (n : ℕ) (fun u => (y u : ℕ)) : Fin (m + 1) → ℕ) v := by
          intro v
          refine Fin.cases ?_ (fun i => ?_) v <;> simp [Fin.consEquiv]
        simp only [ec]
        rw [expo (n : ℕ), Real.exp_add, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      simp only [term]
      rw [← mul_sum]
      have os : ∑ n : Fin (a + 1), pr a (μ 0) n * Real.exp (b 0 * (n : ℕ) + K 0 0 * (n : ℕ) * (n : ℕ)
            + 2 * (n : ℕ) * ∑ u : Fin m, K 0 u.succ * (y u : ℕ))
          ≤ Real.exp (κ * μ 0 * c) := by
        refine one_site (B := B) (μ0 0) (μ1 0) c0 cB
          (fun n => Real.exp (b 0 * n + K 0 0 * n * n + 2 * n * ∑ u : Fin m, K 0 u.succ * (y u : ℕ)))
          (by simp) fun n hn => Real.exp_le_exp.2 ?_
        have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have na : (n : ℝ) ≤ a := by exact_mod_cast hn
        have S0 : 0 ≤ ∑ u : Fin m, K 0 u.succ * ((y u : ℕ) : ℝ) :=
          sum_nonneg fun _ _ => mul_nonneg (K0 _ _) (y0 _)
        have h1 : b 0 * n + K 0 0 * n * n + 2 * n * ∑ u : Fin m, K 0 u.succ * (y u : ℕ) ≤ n * c := by
          have := mul_le_mul_of_nonneg_left na (mul_nonneg (K0 0 0) n0)
          rw [hc]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right na c0)
      have P0 : 0 ≤ (∏ u : Fin m, pr a (μ u.succ) (y u)) * Real.exp R :=
        mul_nonneg (prod_nonneg fun u _ => pr_nonneg (μ0 _) (μ1 _)) (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_left os P0).trans_eq ?_
      have e : κ * μ 0 * c + R = κ * μ 0 * (b 0 + a * K 0 0)
          + (∑ v : Fin m, b' v * (y v : ℕ) + ∑ u : Fin m, ∑ v : Fin m, K' u v * (y u : ℕ) * (y v : ℕ)) := by
        have h : ∑ v : Fin m, b' v * ((y v : ℕ) : ℝ) = ∑ v : Fin m, b v.succ * (y v : ℕ)
            + 2 * κ * μ 0 * ∑ u : Fin m, K 0 u.succ * (y u : ℕ) := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun u _ => by simp only [hb']; ring
        rw [h, hc, hR]; ring
      rw [mul_assoc, ← Real.exp_add, add_comm R, e, Real.exp_add]
      ring
    refine split.trans ((mul_le_mul_of_nonneg_left IH (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : ∑ v : Fin m, μ v.succ * (b' v + a * K' v v)
        = ∑ v : Fin m, μ v.succ * (b v.succ + a * K v.succ v.succ)
          + 2 * κ * ∑ u : Fin m, K 0 u.succ * μ 0 * μ u.succ := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by simp only [hb', hK']; ring
    set X : ℝ := ∑ u : Fin m, K 0 u.succ * μ 0 * μ u.succ with hX
    set Y : ℝ := ∑ u : Fin m, ∑ v : Fin m, K' u v * μ u.succ * μ v.succ with hY
    have full : 2 * X + Y ≤ ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), K u v * μ u * μ v := by
      simp only [Fin.sum_univ_succ (n := m), sum_add_distrib]
      have e : ∑ u : Fin m, K u.succ 0 * μ u.succ * μ 0 = X :=
        sum_congr rfl fun u _ => by rw [Ks u.succ 0]; ring
      rw [e]
      have d : 0 ≤ K 0 0 * μ 0 * μ 0 := mul_nonneg (mul_nonneg (K0 _ _) (μ0 _)) (μ0 _)
      simp only [hK'] at hY
      rw [← hY]
      linarith
    have s1 : ∑ v : Fin (m + 1), μ v * (b v + a * K v v)
        = μ 0 * (b 0 + a * K 0 0) + ∑ v : Fin m, μ v.succ * (b v.succ + a * K v.succ v.succ) :=
      Fin.sum_univ_succ _
    rw [h1, s1]
    have X0 : 0 ≤ 2 * κ ^ 2 * X := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg κ))
      (sum_nonneg fun u _ => mul_nonneg (mul_nonneg (K0 _ _) (μ0 _)) (μ0 _))
    have := mul_le_mul_of_nonneg_left full (mul_nonneg zero_le_two (sq_nonneg κ))
    linear_combination this + X0

end

end BoundedDegree.Local.Boundary
