module

public import GrayFine.Defs

/-!
# Section 8.2: the trace inequality

The averaging operator `W` of the cube is diagonal in the Walsh basis. We cut its spectrum at a level `θ`. For a product of
matrices, each of them equal to `W` or to the matrix of a partial matching, a telescoping sum gives
`|trace| ≤ V θ^l + l N`, where `l` is the number of factors `W` and `N` is the number of eigenvalues larger than `θ`.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical Matrix

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ}

/-- The sign `(-1)^(s i v i)`. -/
def sgn (a b : Bool) : ℝ := if a && b then -1 else 1

/-- Walsh functions. -/
def chi (s v : V d) : ℝ := ∏ i, sgn (s i) (v i)

lemma sgn_mul_self (a b : Bool) : sgn a b * sgn a b = 1 := by cases a <;> cases b <;> norm_num [sgn]

lemma chi_mul_self (s v : V d) : chi s v * chi s v = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => sgn_mul_self _ _

lemma chi_comm (s v : V d) : chi s v = chi v s :=
  prod_congr rfl fun i _ => by rw [sgn, sgn, Bool.and_comm]

lemma chi_orth (u v : V d) : ∑ s, chi s u * chi s v = if u = v then (2 : ℝ) ^ d else 0 := by
  have h : ∑ s : V d, chi s u * chi s v = ∏ i, ∑ a : Bool, sgn a (u i) * sgn a (v i) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun s _ => by rw [chi, chi, ← prod_mul_distrib]
  have hh (i : Fin d) : ∑ a : Bool, sgn a (u i) * sgn a (v i) = if u i = v i then (2 : ℝ) else 0 := by
    cases u i <;> cases v i <;> norm_num [sgn]
  rw [h]
  simp_rw [hh]
  split
  · next he => simp [he]
  · next he =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The number of ones. -/
def wt (s : V d) : ℕ := (univ.filter fun i => s i = true).card

/-- Eigenvalues. -/
def lam (s : V d) : ℝ := 1 - 2 * wt s / d

lemma chi_flip (s v : V d) (j : Fin d) : chi s (bitFlip j v) = (if s j then -1 else 1) * chi s v := by
  unfold chi
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => sgn (s i) (v i)) (mem_univ j), ← mul_assoc]
  congr 1
  · rw [RuskeySavage.flip_apply_self]
    cases s j <;> cases v j <;> norm_num [sgn]
  · exact prod_congr rfl fun i hi => by rw [RuskeySavage.flip_apply_ne (mem_erase.mp hi).1]

lemma chi_sum (hd : 0 < d) (s v : V d) : ∑ j, chi s (bitFlip j v) = d * lam s * chi s v := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp_rw [chi_flip]
  rw [← sum_mul]
  congr 1
  have h (j : Fin d) : (if s j then (-1 : ℝ) else 1) = 1 - 2 * (if s j = true then 1 else 0) := by
    split <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, lam, wt]
  field_simp

lemma abs_lam_le (s : V d) : |lam s| ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lam]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (wt s : ℝ) ≤ d := by
    have := card_filter_le (univ : Finset (Fin d)) (fun i => s i = true)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h' : 2 * (wt s : ℝ) / d ≤ 2 := by rw [div_le_iff₀ hd']; linarith
  have h'' : 0 ≤ 2 * (wt s : ℝ) / d := by positivity
  rw [lam, abs_le]
  constructor <;> linarith

/-! ### Number of large eigenvalues -/

lemma exp_wt_sum (t : ℝ) : ∑ s : V d, Real.exp (t * (d - 2 * wt s)) = (2 * Real.cosh t) ^ d := by
  have h (s : V d) : Real.exp (t * (d - 2 * wt s)) = ∏ i, if s i then Real.exp (-t) else Real.exp t := by
    have hh : ∏ i, (if s i then Real.exp (-t) else Real.exp t) =
        Real.exp (∑ i, (if s i then -t else t)) := by
      rw [Real.exp_sum]
      exact prod_congr rfl fun i _ => by split <;> rfl
    rw [hh]
    congr 1
    have h' (i : Fin d) : (if s i then -t else t) = t - 2 * t * (if s i = true then 1 else 0) := by
      split <;> ring
    simp_rw [h']
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, wt]
    ring
  simp_rw [h]
  have := (prod_univ_sum (fun _ : Fin d => (univ : Finset Bool))
    (fun _ a => if a then Real.exp (-t) else Real.exp t)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, prod_const, card_univ, Fintype.card_fin]
  rw [Real.cosh_eq]
  congr 1
  ring

/-- The eigenvalues larger than `θ` in absolute value. -/
def large (d : ℕ) (θ : ℝ) : Finset (V d) := univ.filter fun s => θ < |lam s|

lemma large_card (hd : 0 < d) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((large d θ).card : ℝ) ≤ 2 * 2 ^ d * Real.exp (-(d * θ ^ 2 / 2)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ((large d θ).card : ℝ) * Real.exp (d * θ ^ 2) ≤
      (2 * Real.cosh θ) ^ d + (2 * Real.cosh (-θ)) ^ d := by
    rw [← exp_wt_sum, ← exp_wt_sum, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    have h := (mem_filter.mp hs).2
    have he : (d : ℝ) - 2 * wt s = d * lam s := by rw [lam]; field_simp
    rw [he]
    rcases lt_abs.mp h with h | h
    · refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h.le (mul_nonneg hd'.le hθ)]
    · refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h.le (mul_nonneg hd'.le hθ)]
  have hc : (2 * Real.cosh θ) ^ d ≤ 2 ^ d * Real.exp (d * θ ^ 2 / 2) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq θ) d).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [Real.cosh_neg] at key
  have h1 : ((large d θ).card : ℝ) * Real.exp (d * θ ^ 2) ≤ 2 * 2 ^ d * Real.exp (d * θ ^ 2 / 2) := by linarith
  have h2 : Real.exp (d * θ ^ 2 / 2) = Real.exp (-(d * θ ^ 2 / 2)) * Real.exp (d * θ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (Real.exp_pos _)

/-! ### Contractions -/

/-- `‖M f‖ ≤ a ‖f‖`. -/
def Contr {α : Type} [Fintype α] (M : Matrix α α ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ f : α → ℝ, ∑ v, (M *ᵥ f) v ^ 2 ≤ a ^ 2 * ∑ v, f v ^ 2

section General
variable {α : Type} [Fintype α]

lemma Contr.mul {M N : Matrix α α ℝ} {a b : ℝ} (hM : Contr M a) (hN : Contr N b) : Contr (M * N) (a * b) := by
  refine ⟨mul_nonneg hM.1 hN.1, fun f => ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
  exact (hM.2 _).trans (mul_le_mul_of_nonneg_left (hN.2 f) (sq_nonneg _))

lemma contr_one [DecidableEq α] : Contr (1 : Matrix α α ℝ) 1 := ⟨zero_le_one, fun f => by simp⟩

lemma Contr.diag {M : Matrix α α ℝ} {a : ℝ} (hM : Contr M a) (v : α) : |M v v| ≤ a := by
  have h := hM.2 (Pi.single v 1)
  have h1 : ∑ x, (Pi.single v (1 : ℝ) : α → ℝ) x ^ 2 = 1 := by
    rw [sum_eq_single v] <;> simp +contextual
  rw [h1, mul_one, Matrix.mulVec_single_one] at h
  have h2 : M v v ^ 2 ≤ ∑ x, (M.col v) x ^ 2 :=
    single_le_sum (f := fun x => (M.col v) x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
  exact abs_le_of_sq_le_sq (h2.trans h) hM.1

lemma Contr.trace {M : Matrix α α ℝ} {a : ℝ} (hM : Contr M a) : |M.trace| ≤ Fintype.card α * a := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => hM.diag v).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

lemma Contr.quad {M : Matrix α α ℝ} {a : ℝ} (hM : Contr M a) (f : α → ℝ) :
    |f ⬝ᵥ (M *ᵥ f)| ≤ a * ∑ v, f v ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ f (M *ᵥ f)
  have h0 : 0 ≤ ∑ v, f v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hM.1 h0)
  refine h.trans ((mul_le_mul_of_nonneg_left (hM.2 f) h0).trans_eq ?_)
  ring

/-- The matrix of a graph. -/
def mat (G : SimpleGraph α) : Matrix α α ℝ := fun u v => if G.Adj u v then 1 else 0

lemma mat_comm (G : SimpleGraph α) (u v : α) : mat G u v = mat G v u := by simp only [mat, G.adj_comm]

lemma mat_nonneg (G : SimpleGraph α) (u v : α) : 0 ≤ mat G u v := by unfold mat; split <;> norm_num

lemma mat_row (G : SimpleGraph α) (u : α) : ∑ v, mat G u v = deg G u := by
  simp only [mat]
  rw [sum_boole, deg, Set.ncard_eq_toFinset_card']
  congr 2
  ext v
  simp

lemma contr_matching {P : SimpleGraph α} (hP : ∀ v, deg P v ≤ 1) : Contr (mat P) 1 := by
  refine ⟨zero_le_one, fun f => ?_⟩
  have h (u : α) : (mat P *ᵥ f) u ^ 2 ≤ ∑ v, mat P u v * f v ^ 2 := by
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun v => mat P u v * f v) (f := fun v => mat P u v)
      (g := fun v => mat P u v * f v ^ 2) (fun v _ => mat_nonneg P u v)
      (fun v _ => mul_nonneg (mat_nonneg P u v) (sq_nonneg _)) (fun v _ => (by ring : _ = _).le)
    refine hc.trans ?_
    have h1 : ∑ v, mat P u v ≤ 1 := by rw [mat_row]; exact_mod_cast hP u
    exact mul_le_of_le_one_left (sum_nonneg fun v _ => mul_nonneg (mat_nonneg P u v) (sq_nonneg _)) h1
  rw [one_pow, one_mul]
  refine (sum_le_sum fun u _ => h u).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  have h1 : ∑ u, mat P u v ≤ 1 := by
    simp_rw [mat_comm P _ v]
    rw [mat_row]
    exact_mod_cast hP v
  exact mul_le_of_le_one_left (sq_nonneg _) h1

end General

/-! ### Cutting the spectrum -/

/-- The part of `d W` with the eigenvalues in `S`. -/
def cut (S : Finset (V d)) : Matrix (V d) (V d) ℝ := fun u v => (∑ s ∈ S, d * lam s * (chi s u * chi s v)) / 2 ^ d

lemma cut_univ (hd : 0 < d) : cut (univ : Finset (V d)) = mat (Q d) := by
  ext u v
  have h (s : V d) : d * lam s * (chi s u * chi s v) = ∑ j, chi s (bitFlip j u) * chi s v := by
    rw [← sum_mul, chi_sum hd]
    ring
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  have h4 : cut (univ : Finset (V d)) u v = (∑ j, if bitFlip j u = v then (2 : ℝ) ^ d else 0) / 2 ^ d := by
    simp only [cut, h]
    rw [sum_comm]
    simp_rw [chi_orth]
  rw [h4]
  unfold mat
  split
  · next ha =>
    obtain ⟨j, rfl⟩ := RuskeySavage.adj_iff_flip.mp ha
    rw [sum_eq_single j (fun i _ hi => ite_eq_right fun he => hi (RuskeySavage.flip_inj_left he)) (by simp), ite_eq_left rfl,
      div_self h2]
  · next ha =>
    rw [sum_eq_zero fun j _ => ite_eq_right fun he : bitFlip j u = v => ha (he ▸ RuskeySavage.adj_flip j u), zero_div]

lemma cut_add (S : Finset (V d)) : cut S + cut Sᶜ = cut univ := by
  ext u v
  change cut S u v + cut Sᶜ u v = cut univ u v
  simp only [cut]
  rw [← add_div, sum_add_sum_compl]

/-- Parseval. -/
lemma parseval (f : V d → ℝ) : ∑ s, (∑ v, chi s v * f v) ^ 2 = 2 ^ d * ∑ v, f v ^ 2 := by
  have h (s : V d) : (∑ v, chi s v * f v) ^ 2 = ∑ u, ∑ v, f u * f v * (chi s u * chi s v) := by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (V d))) (t := (univ : Finset (V d)))
    (f := fun s v => f _ * f v * (chi s _ * chi s v)), ← mul_sum, chi_orth]
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u (fun v _ hv => by rw [ite_eq_right hv.symm, mul_zero]) (by simp), ite_eq_left rfl]
  ring

lemma cut_mulVec (S : Finset (V d)) (f : V d → ℝ) (u : V d) :
    (cut S *ᵥ f) u = (∑ s, chi u s * (if s ∈ S then d * lam s * ∑ v, chi s v * f v else 0)) / 2 ^ d := by
  have h (s : V d) : chi u s * (if s ∈ S then d * lam s * ∑ v, chi s v * f v else 0) =
      if s ∈ S then ∑ v, d * lam s * (chi s u * chi s v) * f v else 0 := by
    split
    · rw [mul_sum, mul_sum]
      exact sum_congr rfl fun v _ => by rw [chi_comm u s]; ring
    · exact mul_zero _
  simp_rw [h]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_comm, sum_div]
  change ∑ v, cut S u v * f v = _
  refine sum_congr rfl fun v _ => ?_
  simp only [cut]
  rw [← sum_mul]
  ring

lemma contr_cut {S : Finset (V d)} {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ s ∈ S, |lam s| ≤ θ) : Contr (cut S) (d * θ) := by
  refine ⟨by positivity, fun f => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  simp_rw [cut_mulVec, div_pow]
  rw [← sum_div, parseval, div_le_iff₀ (by positivity)]
  have h : ∑ s, (if s ∈ S then d * lam s * ∑ v, chi s v * f v else 0) ^ 2 ≤
      (d * θ) ^ 2 * ∑ s, (∑ v, chi s v * f v) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    split
    · next hs =>
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact sq_le_sq' (by linarith [(abs_le.mp (hS s hs)).1]) (abs_le.mp (hS s hs)).2
    · rw [zero_pow two_ne_zero]
      positivity
  rw [parseval] at h
  nlinarith [mul_le_mul_of_nonneg_left h h2.le]

lemma contr_cube (hd : 0 < d) : Contr (mat (Q d)) d := by
  rw [← cut_univ hd]
  simpa using contr_cut (S := univ) zero_le_one fun s _ => abs_lam_le s

lemma trace_cut {M : Matrix (V d) (V d) ℝ} {a : ℝ} (hM : Contr M a) (S : Finset (V d)) :
    |(M * cut S).trace| ≤ a * (d * S.card) := by
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have h : (M * cut S).trace = ∑ s ∈ S, d * lam s * (chi s ⬝ᵥ (M *ᵥ chi s)) / 2 ^ d := by
    have h1 : (M * cut S).trace = ∑ u, ∑ v, ∑ s ∈ S, d * lam s * (chi s u * (M u v * chi s v)) / 2 ^ d := by
      refine sum_congr rfl fun u _ => ?_
      change ∑ v, M u v * cut S v u = _
      refine sum_congr rfl fun v _ => ?_
      simp only [cut]
      rw [mul_div_assoc', mul_sum, sum_div]
      exact sum_congr rfl fun s _ => by ring
    rw [h1]
    simp_rw [sum_comm (s := (univ : Finset (V d))) (t := S)]
    refine sum_congr rfl fun s _ => ?_
    simp only [dotProduct, Matrix.mulVec, mul_sum, sum_div]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (a * d) fun s _ => ?_).trans_eq ?_)
  · have h3 : ∑ v, chi s v ^ 2 = 2 ^ d := by
      simp_rw [pow_two, chi_mul_self]
      simp [Fintype.card_bool]
    have h4 := hM.quad (chi s)
    rw [h3] at h4
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, abs_mul, abs_mul, Nat.abs_cast]
    have h5 : (d : ℝ) * |lam s| ≤ d := mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_lam_le s)
    calc _ ≤ (d : ℝ) * (a * 2 ^ d) := mul_le_mul h5 h4 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by ring
  · rw [nsmul_eq_mul]
    ring

/-! ### Products -/

/-- The product of the matrices of a pattern: `true` is a step in the cube, `false` a step in the matching `P`. -/
def patt (P : SimpleGraph (V d)) (s : List Bool) : Matrix (V d) (V d) ℝ :=
  (s.map fun b => if b then mat (Q d) else mat P).prod

lemma patt_cons (P : SimpleGraph (V d)) (b : Bool) (s : List Bool) :
    patt P (b :: s) = (if b then mat (Q d) else mat P) * patt P s := by
  rw [patt, List.map_cons, List.prod_cons]
  rfl

/-- **The trace inequality.** -/
theorem trace_patt (hd : 0 < d) {P : SimpleGraph (V d)} (hP : ∀ v, deg P v ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (s : List Bool) {M : Matrix (V d) (V d) ℝ} {a : ℝ} (hM : Contr M a) :
    |(M * patt P s).trace| ≤
      a * d ^ s.count true * (2 ^ d * θ ^ s.count true + s.count true * (large d θ).card) := by
  have hc : (Fintype.card (V d) : ℝ) = 2 ^ d := by simp [Fintype.card_bool]
  induction s generalizing M a with
  | nil =>
    have h := hM.trace
    rw [hc] at h
    simpa [patt, mul_comm] using h
  | cons b s ih =>
    rw [patt_cons, ← mul_assoc]
    cases b with
    | false =>
      have h := ih (hM.mul (contr_matching hP))
      simpa using h
    | true =>
      rw [ite_eq_left rfl, List.count_cons_self, ← cut_univ hd, ← cut_add (large d θ), mul_add, add_mul, Matrix.trace_add]
      set l := s.count true
      have hs : ∀ t : List Bool, Contr (patt P t) (d ^ t.count true) := by
        intro t
        induction t with
        | nil => simpa [patt] using contr_one (α := V d)
        | cons b t iht =>
          rw [patt_cons]
          cases b with
          | false => simpa using (contr_matching hP).mul iht
          | true => simpa [pow_succ'] using (contr_cube hd).mul iht
      have h1 : |(M * cut (large d θ) * patt P s).trace| ≤ a * d ^ (l + 1) * (large d θ).card := by
        have h := trace_cut ((hs s).mul hM) (large d θ)
        rw [mul_assoc, ← Matrix.trace_mul_comm] at h
        refine h.trans_eq ?_
        ring
      have h2 : |(M * cut (large d θ)ᶜ * patt P s).trace| ≤
          a * (d * θ) * d ^ l * (2 ^ d * θ ^ l + l * (large d θ).card) :=
        ih (hM.mul (contr_cut hθ fun s hs => by simpa [large] using hs))
      have h3 : a * (d * θ) * d ^ l * (2 ^ d * θ ^ l + l * (large d θ).card) ≤
          a * d ^ (l + 1) * (2 ^ d * θ ^ (l + 1) + l * (large d θ).card) := by
        have h4 : θ * (l * ((large d θ).card : ℝ)) ≤ l * (large d θ).card :=
          mul_le_of_le_one_left (by positivity) hθ'
        have h5 : 0 ≤ a * d ^ (l + 1) := mul_nonneg hM.1 (by positivity)
        have := mul_le_mul_of_nonneg_left h4 h5
        calc _ = a * d ^ (l + 1) * (2 ^ d * θ ^ (l + 1)) + a * d ^ (l + 1) * (θ * (l * ((large d θ).card : ℝ))) := by ring
          _ ≤ _ := by rw [mul_add]; linarith
      refine (abs_add_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans_eq ?_)
      push_cast
      ring

/-- The number of closed words with a given pattern, up to the estimate of the large eigenvalues. -/
theorem trace_bound (hd : 0 < d) {P : SimpleGraph (V d)} (hP : ∀ v, deg P v ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (s : List Bool) :
    (patt P s).trace ≤
      d ^ s.count true * 2 ^ d * (θ ^ s.count true + 2 * s.count true * Real.exp (-(d * θ ^ 2 / 2))) := by
  have h := (le_abs_self _).trans (trace_patt hd hP hθ hθ' s (contr_one (α := V d)))
  rw [one_mul, one_mul] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add]
  refine add_le_add le_rfl ?_
  calc _ ≤ (s.count true : ℝ) * (2 * 2 ^ d * Real.exp (-(d * θ ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (large_card hd hθ) (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ### Entries -/

lemma patt_nonneg (P : SimpleGraph (V d)) (s : List Bool) (u v : V d) : 0 ≤ patt P s u v := by
  induction s generalizing u with
  | nil =>
    simp only [patt, List.map_nil, List.prod_nil, Matrix.one_apply]
    split <;> norm_num
  | cons b s ih =>
    rw [patt_cons]
    change 0 ≤ ∑ w, (if b then mat (Q d) else mat P) u w * patt P s w v
    refine sum_nonneg fun w _ => mul_nonneg ?_ (ih w)
    split <;> exact mat_nonneg _ _ _

lemma deg_cube (v : V d) : deg (Q d) v = d := by
  have h := Gray3.Q_degree d v
  rw [deg, Set.ncard_eq_toFinset_card']
  convert h using 2
  ext w
  simp

lemma patt_col {P : SimpleGraph (V d)} (hP : ∀ v, deg P v ≤ 1) (s : List Bool) (v : V d) :
    ∑ u, patt P s u v ≤ d ^ s.count true := by
  induction s with
  | nil => simp [patt, Matrix.one_apply]
  | cons b s ih =>
    rw [patt_cons]
    change ∑ u, ∑ w, (if b then mat (Q d) else mat P) u w * patt P s w v ≤ _
    rw [sum_comm]
    simp_rw [← sum_mul]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine (sum_le_sum fun w _ => mul_le_of_le_one_left (patt_nonneg P s w v) ?_).trans (by simpa using ih)
      simp_rw [mat_comm P _ w]
      rw [mat_row]
      exact_mod_cast hP w
    | true =>
      simp only [ite_true]
      have h (w : V d) : ∑ u, mat (Q d) u w = d := by
        simp_rw [mat_comm (Q d) _ w]
        rw [mat_row, deg_cube]
      simp_rw [h]
      rw [← mul_sum, List.count_cons_self, pow_succ']
      exact mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)

/-- With prescribed ends, the last step in the cube is determined. -/
lemma patt_entry (hd : 0 < d) {P : SimpleGraph (V d)} (hP : ∀ v, deg P v ≤ 1) (s : List Bool) (u v : V d) :
    patt P s u v ≤ d ^ (s.count true - 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  induction s generalizing u with
  | nil =>
    simp only [patt, List.map_nil, List.prod_nil, Matrix.one_apply]
    split <;> simp
  | cons b s ih =>
    rw [patt_cons]
    change ∑ w, (if b then mat (Q d) else mat P) u w * patt P s w v ≤ _
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (mat_nonneg P u w)).trans ?_
      rw [← sum_mul, mat_row]
      refine (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hP u)).trans_eq ?_
      simp
    | true =>
      simp only [ite_true, List.count_cons_self, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos (s.count true) with h0 | h0
      · refine (sum_le_sum fun w _ => mul_le_of_le_one_left (patt_nonneg P s w v) ?_).trans (patt_col hP s v)
        unfold mat
        split <;> norm_num
      · refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (mat_nonneg _ u w)).trans ?_
        rw [← sum_mul, mat_row, deg_cube, ← pow_succ', Nat.sub_add_cancel h0]

end GrayFine.Cycles
