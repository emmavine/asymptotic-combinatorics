module

public import Decomp.CountLarge.PeelLaw
public import Decomp.CountLarge.Typical
public import Decomp.Large.Exhaust

@[expose] public section

/-!
# Removals in all the groups at once

`Groups`: a partition of a graph `L` in graphs `S i` of degrees `2 t i`, close to the host. With independent removals in the groups, the whole rest is close to the
host except with probability `exp (-2 w)`. So the number of the outcomes with this property is nearly the exponential of the entropy (`many_outcomes`).
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Matrix ArcMarginals Decomp Decomp.Count Decomp.Thin Decomp.Extract Decomp.Large

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A partition of `L` in graphs of degrees `2 t i`, with `D ≤ t i < 2 D`, close to the host. -/
structure Groups (G : SimpleGraph V) (d : ℕ) (L : SimpleGraph V) (h D : ℕ) (e : ℝ) (t : ι → ℕ) (S : ι → SimpleGraph V) : Prop where
  disj : Disj S
  union : un S univ = L
  sum : ∑ i, t i = h
  regular : ∀ i, IsRegular (S i) (2 * t i)
  low : ∀ i, D ≤ t i
  high : ∀ i, t i < 2 * D
  near : ∀ i, IsNear G d (S i) (2 * t i) e

/-- The number of cycles which remain, over two, in the group `i`. -/
abbrev hf (t : ι → ℕ) (i : ι) : ℕ := t i / 2

/-- The outcomes of the removals. -/
abbrev Outc (V : Type) (t : ι → ℕ) : Type := ∀ i, Fin (t i - hf t i) → Equiv.Perm V

/-- The good outcomes: disjoint circuits in each group, and a whole rest close to the host. -/
def GoodOut (G : SimpleGraph V) (d : ℕ) (e : ℝ) (t : ι → ℕ) (S : ι → SimpleGraph V) (ω : Outc V t) : Prop :=
  (∀ i, IsPeel (S i) (ω i)) ∧ IsNear G d (un (fun i => rest (S i) (ω i)) univ) (2 * ∑ i, hf t i) e

lemma ones_mono {A B : V → V → Prop} (h : ∀ x y, A x y → B x y) (x y : V) : ones A x y ≤ ones B x y := by
  by_cases c : A x y
  · rw [ones_of c, ones_of (h x y c)]
  · rw [ones_not c]; exact ones_nonneg _ _ _

variable {G L : SimpleGraph V} {d h D w : ℕ} {e : ℝ} {t : ι → ℕ} {S : ι → SimpleGraph V}

set_option maxHeartbeats 800000 in
/-- The rest is close to the host with large probability. -/
lemma prob_good (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (hD : 2 ≤ D) (hDh : D ^ 2 ≤ h) (H : Groups G d L h D e t S) {ε : ℝ}
    (p : ∀ i, (Fin (t i - hf t i) → Equiv.Perm V) → ℝ) (hp : ∀ i, SeqLaw (S i) (hf t i) (t i - hf t i) ε (p i)) :
    ∃ A : Finset (Outc V t), (∀ ω, ω ∈ A ↔ GoodOut G d (e + 48 * √(w / D)) t S ω) ∧ A.Nonempty ∧
      ∑ i, ∑ a, Real.negMulLog (p i a) ≤ Real.log 2 + Real.log #A + Real.exp (-(2 * w)) * Real.log (Fintype.card (Outc V t)) := by
  classical
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have w0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have h0 : 0 < h := by nlinarith
  have ne : Nonempty ι := by
    by_contra c
    rw [not_nonempty_iff] at c
    have := H.sum
    rw [Fintype.sum_empty] at this
    omega
  have ci : 0 < Fintype.card ι := Fintype.card_pos
  have tp : ∀ i, (0 : ℝ) < t i := fun i => by have := H.low i; exact_mod_cast (by omega : 0 < t i)
  let q : ι → ℕ := hf t
  have hq : q = hf t := rfl
  have qt : ∀ i, q i + (t i - q i) = t i := fun i => by simp only [hq, hf]; omega
  let X : ∀ i : ι, (Fin (t i - q i) → Equiv.Perm V) → Matrix V V ℝ := fun i ω => adjM (rest (S i) ω) - ((q i : ℕ) / (t i) : ℝ) • adjM (S i)
  let Q : FinProd := { ι := ι, Ω := fun i => Fin (t i - q i) → Equiv.Perm V, p := p, p_nonneg := fun i => (hp i).nonneg, p_sum := fun i => (hp i).sum_one }
  have tail := matrix_tail Q (X := X) (fun i a => by simp only [X]; rw [transpose_sub, transpose_smul, adjM_symm, adjM_symm]) (fun i => by
      ext x y
      rw [Matrix.sum_apply]
      have m := (hp i).mean x y
      simp only [X, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub, sum_sub_distrib, Matrix.zero_apply]
      rw [← sum_mul, (hp i).sum_one, one_mul, sub_eq_zero]
      refine m.trans ?_
      rw [show hf t i + (t i - hf t i) = t i from qt i]; rfl)
    (fun _ => (4 * D : ℝ) ^ 2 • (1 : Matrix V V ℝ)) (fun i a a' f => by
      have e1 : X i a - X i a' = adjM (rest (S i) a) - adjM (rest (S i) a') := by simp only [X]; abel
      rw [e1, qf_smul, qf_one]
      refine schur (by rw [transpose_sub, adjM_symm, adjM_symm]) (fun x => ?_) f
      have h1 : ∀ y, |(adjM (rest (S i) a) - adjM (rest (S i) a')) x y| ≤ |adjM (S i) x y| := fun y => by
        have a1 : adjM (rest (S i) a) x y ≤ adjM (S i) x y := ones_mono (fun x y hh => hh.1) x y
        have a2 : adjM (rest (S i) a') x y ≤ adjM (S i) x y := ones_mono (fun x y hh => hh.1) x y
        have a3 : 0 ≤ adjM (rest (S i) a) x y := ones_nonneg _ _ _
        have a4 : 0 ≤ adjM (rest (S i) a') x y := ones_nonneg _ _ _
        rw [Matrix.sub_apply, abs_of_nonneg (a3.trans a1)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine (sum_le_sum fun y _ => h1 y).trans ?_
      rw [adjM_row (H.regular i)]
      exact_mod_cast (by have := H.high i; omega : 2 * t i ≤ 4 * D))
    (v := (4 * D : ℝ) ^ 2 * Fintype.card ι) (by positivity) (fun f => by
      rw [qf_sum]
      simp only [qf_smul, qf_one]
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (by change (Fintype.card ι : ℝ) * _ = _; ring)) hw hN
  -- the numbers
  set h' := ∑ i, q i with hh'
  have h'3 : h ≤ 3 * h' := by
    rw [← H.sum, hh', mul_sum]
    exact sum_le_sum fun i _ => by have := H.low i; simp only [hq, hf]; omega
  have hh0 : 0 < h' := by omega
  have h'0 : (0 : ℝ) < h' := by exact_mod_cast hh0
  -- the rest is close to the host
  have near : ∀ ω : Outc V t, (∀ f, |qf (total Q X ω) f| ≤ 8 * √((4 * D : ℝ) ^ 2 * Fintype.card ι * w) * ∑ x, f x ^ 2) →
      IsNear G d (un (fun i => rest (S i) (ω i)) univ) (2 * h') (e + 48 * √(w / D)) := by
    intro ω hω f
    have dR : Disj fun i => rest (S i) (ω i) := fun i j x y h1 h2 => H.disj i j x y h1.1 h2.1
    set n2 := ∑ x, f x ^ 2 with hn2
    have n0 : 0 ≤ n2 := sum_nonneg fun _ _ => sq_nonneg _
    set α := qf (adjM G) f / d with hα
    set Z := qf (total Q X ω) f with hZ
    have eZ : qf (adjM (un (fun i => rest (S i) (ω i)) univ)) f = Z + ∑ i, 2 * (q i : ℝ) * (qf (adjM (S i)) f / (2 * t i : ℕ)) := by
      have e1 : Z = ∑ i, qf (X i (ω i)) f := by rw [hZ]; unfold total; exact qf_sum _ _ f
      rw [e1, adjM_un dR, qf_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have ti := (tp i).ne'
      simp only [X, qf_sub, qf_smul]
      push_cast; field_simp; ring
    have sq2 : ∑ i, 2 * (q i : ℝ) = 2 * h' := by rw [← mul_sum, hh']; push_cast; ring
    have e2 : qf (adjM (un (fun i => rest (S i) (ω i)) univ)) f / (2 * h' : ℕ) - α =
        (Z + ∑ i, 2 * (q i : ℝ) * (qf (adjM (S i)) f / (2 * t i : ℕ) - α)) / (2 * h') := by
      rw [eZ]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq2]
      push_cast; field_simp; ring
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h'), div_le_iff₀ (by positivity)]
    have b1 : |∑ i, 2 * (q i : ℝ) * (qf (adjM (S i)) f / (2 * t i : ℕ) - α)| ≤ 2 * h' * (e * n2) := by
      rw [← sq2, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * q i)]
      exact mul_le_mul_of_nonneg_left (H.near i f) (by positivity)
    have b2 : |Z| ≤ 2 * h' * (48 * √(w / D) * n2) := by
      refine (hω f).trans ?_
      rw [← hn2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ n0
      have m1 : (Fintype.card ι : ℝ) * D ≤ h := by
        have : Fintype.card ι * D ≤ h := by
          rw [← H.sum, ← card_univ, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun i _ => H.low i
        exact_mod_cast this
      have m2 : (D : ℝ) ^ 2 ≤ h := by exact_mod_cast hDh
      have m3 : (h : ℝ) ≤ 3 * h' := by exact_mod_cast h'3
      have m4 : √((4 * D : ℝ) ^ 2 * Fintype.card ι * w) ≤ 4 * (h * √(w / D)) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow (4 : ℝ) (D : ℝ), mul_pow (4 : ℝ), mul_pow (h : ℝ), Real.sq_sqrt (by positivity)]
        have m5 : (D : ℝ) ^ 2 * Fintype.card ι * w * D ≤ h ^ 2 * w := by
          have : (D : ℝ) ^ 2 * (Fintype.card ι * D) ≤ h * h := mul_le_mul m2 m1 (by positivity) (by positivity)
          nlinarith
        have : (D : ℝ) ^ 2 * Fintype.card ι * w ≤ h ^ 2 * (w / D) := by rw [← mul_div_assoc, le_div_iff₀ D0]; exact m5
        linarith
      have m6 := Real.sqrt_nonneg ((w : ℝ) / D)
      have m7 := mul_le_mul_of_nonneg_right m3 m6
      calc 8 * √((4 * D : ℝ) ^ 2 * Fintype.card ι * w) ≤ 8 * (4 * (h * √(w / D))) := by linarith
        _ ≤ _ := by linarith
    refine (abs_add_le _ _).trans ((add_le_add b2 b1).trans (le_of_eq ?_))
    ring
  let A : Finset (Outc V t) := univ.filter (GoodOut G d (e + 48 * √(w / D)) t S)
  have hA : ∀ ω, ω ∈ A ↔ GoodOut G d (e + 48 * √(w / D)) t S ω := fun ω => by simp only [A, mem_filter, mem_univ, true_and]
  refine ⟨A, hA, ?_⟩
  have pr : Q.prob (fun ω => ω ∉ A) ≤ Real.exp (-(2 * w)) := by
    refine (ProbTools.prob_mono_ae Q fun ω hω hc => ?_).trans tail
    intro hf
    refine hc ((hA ω).2 ⟨fun i => (hp i).supp _ ?_, near ω hf⟩)
    exact prod_ne_zero_iff.1 hω i (mem_univ i)
  exact entropy_le_card Q A pr (by rw [Real.exp_lt_one_iff]; linarith)

/-- The number of all the outcomes. -/
lemma log_card_outc (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (t : ι → ℕ) : Real.log (Fintype.card (Outc V t)) ≤ (∑ i, t i : ℕ) * (Fintype.card V * w) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with c | c
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 c
    have h1 : Fintype.card (Outc V t) = 1 := by
      rw [Fintype.card_pi]; exact prod_eq_one fun i _ => by rw [Fintype.card_fun, Fintype.card_perm, c]; simp
    rw [h1, c]; simp
  have c0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast c
  have f1 : Real.log (Fintype.card V).factorial ≤ Fintype.card V * w := by
    refine (Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_le_pow (Fintype.card V) :
      ((Fintype.card V).factorial : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V)).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp c0).2 hN) c0.le
  have f0 : (0 : ℝ) ≤ Fintype.card V * w := by positivity
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun i _ => by exact_mod_cast Fintype.card_ne_zero, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  refine (mul_le_mul_of_nonneg_left f1 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right ?_ f0)
  exact_mod_cast Nat.sub_le _ _

/-- **Many good outcomes.** -/
theorem many_outcomes (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (hD : 2 ≤ D) (hDh : D ^ 2 ≤ h) (H : Groups G d L h D e t S) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ i, ∃ p, SeqLaw (S i) (hf t i) (t i - hf t i) ε p) :
    ∃ A : Finset (Outc V t), (∀ ω, ω ∈ A ↔ GoodOut G d (e + 48 * √(w / D)) t S ω) ∧
      Real.exp (Nat.card V * ∑ i, (prof (2 * t i : ℕ) - prof (2 * hf t i : ℕ)) - ε * (Nat.card V * h) - Real.log 2 - Real.exp (-(2 * w)) * (h * (Nat.card V * w))) ≤ #A := by
  choose p hp using hp
  obtain ⟨A, hA, ne, h1⟩ := prob_good hw hN hD hDh H p hp
  refine ⟨A, hA, ?_⟩
  have h2 := log_card_outc (V := V) hN t
  rw [H.sum] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(2 * (w : ℝ)))).le
  have h4 : Nat.card V * ∑ i, (prof (2 * t i : ℕ) - prof (2 * hf t i : ℕ)) - ε * (Nat.card V * h) ≤ ∑ i, ∑ a, Real.negMulLog (p i a) := by
    have e1 : (h : ℝ) = ∑ i, (t i : ℝ) := by rw [← H.sum]; push_cast; rfl
    rw [e1, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (hp i).ent
    have e2 : hf t i + (t i - hf t i) = t i := by simp only [hf]; omega
    rw [e2]
    have h5 : ((t i - hf t i : ℕ) : ℝ) ≤ t i := by exact_mod_cast Nat.sub_le _ _
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (Nat.card V))) hε
    linarith
  rw [← Nat.card_eq_fintype_card (α := V)] at h3
  have h5 : Nat.card V * ∑ i, (prof (2 * t i : ℕ) - prof (2 * hf t i : ℕ)) - ε * (Nat.card V * h) - Real.log 2 - Real.exp (-(2 * w)) * (h * (Nat.card V * w)) ≤
      Real.log #A := by linarith
  exact (Real.le_log_iff_exp_le (by exact_mod_cast ne.card_pos)).1 h5

end

end Decomp.CountLarge
