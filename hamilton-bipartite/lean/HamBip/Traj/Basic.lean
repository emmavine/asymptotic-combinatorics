module

public import HamBip.Steps
public import LatinSeq.Entropy.Inequality

/-!
# The law `qU` of a short prefix, and the entropy inequality

* `rm_regs`, `uni_univ_regs`: the graph which remains and the union of the pairs are regular;
* `qU_bounds`: the prefixes with at most `K` pairs have almost the same probability, `K` small;
* `sum_qU_prefix_le`: forgetting the last pairs can only increase the `Q`-average;
* `EU_log_le`: `E_U log g ≤ Ent + log M` if `E_Q g ≤ M`.
-/

@[expose] public section

namespace HamBip.Traj

open Finset Equiv
open LatinSeq (Bip regs IsPartial rem)
open scoped Classical

noncomputable section

variable {n t k l L : ℕ}

/-! ## The rows of a prefix -/

/-- The rows: `2 a`, `2 a + 1` are the pair `a`; then the single matchings. -/
def rws {r : ℕ} (h : t + 2 * k = r) (F : Pre n t k) (i : Fin r) : Perm (Fin n) :=
  if h' : i.val / 2 < k then (if i.val % 2 = 0 then (F.2 ⟨i.val / 2, h'⟩).1 else (F.2 ⟨i.val / 2, h'⟩).2)
  else F.1 ⟨i.val - 2 * k, by have := i.isLt; omega⟩

theorem rws_edg {r : ℕ} (h : t + 2 * k = r) (F : Pre n t k) (i : Fin r) (h' : i.val / 2 < k) (c : Fin n) :
    edg (F.2 ⟨i.val / 2, h'⟩) c (rws h F i c) := by
  unfold rws
  rw [dif_pos h']
  split_ifs
  exacts [.inl rfl, .inr rfl]

theorem rws_partial {r : ℕ} (hn : 2 ≤ n) (h : t + 2 * k = r) {F : Pre n t k} (hF : Adm F) : IsPartial (rws h F) := by
  obtain ⟨h1, h2, h3⟩ := hF
  intro i j ij c e
  by_cases hi : i.val / 2 < k <;> by_cases hj : j.val / 2 < k
  · by_cases hh : i.val / 2 = j.val / 2
    · have ap := h2.apart ⟨i.val / 2, hi⟩ hn c
      have ne : i.val ≠ j.val := fun x => ij (Fin.ext x)
      have jj : (⟨j.val / 2, hj⟩ : Fin k) = ⟨i.val / 2, hi⟩ := Fin.ext hh.symm
      unfold rws at e
      rw [dif_pos hi, dif_pos hj, jj] at e
      rcases Nat.mod_two_eq_zero_or_one i.val with a | a <;> rcases Nat.mod_two_eq_zero_or_one j.val with b | b
      · omega
      · rw [if_pos a, if_neg (by omega)] at e; exact ap e
      · rw [if_neg (by omega), if_pos b] at e; exact ap e.symm
      · omega
    · have x := rws_edg h F i hi c
      have y := rws_edg h F j hj c
      rw [← e] at y
      exact h2.2 _ _ (fun q => hh (congrArg Fin.val q)) c _ ⟨x, y⟩
  · have x := rws_edg h F i hi c
    rw [e] at x
    unfold rws at x
    rw [dif_neg hj] at x
    exact h3 _ _ c x
  · have x := rws_edg h F j hj c
    rw [← e] at x
    unfold rws at x
    rw [dif_neg hi] at x
    exact h3 _ _ c x
  · unfold rws at e
    rw [dif_neg hi, dif_neg hj] at e
    refine h1 (fun q => ij (Fin.ext ?_)) c e
    have := congrArg Fin.val q
    simp only at this
    omega

theorem exists_rws {r : ℕ} (h : t + 2 * k = r) (F : Pre n t k) (c s : Fin n) :
    (∃ i, rws h F i c = s) ↔ (∃ i, F.1 i c = s) ∨ ∃ a, edg (F.2 a) c s := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h' : i.val / 2 < k
    · exact .inr ⟨_, hi ▸ rws_edg h F i h' c⟩
    · unfold rws at hi
      rw [dif_neg h'] at hi
      exact .inl ⟨_, hi⟩
  · rintro (⟨i, hi⟩ | ⟨a, ha⟩)
    · have := i.isLt
      refine ⟨⟨2 * k + i.val, by omega⟩, ?_⟩
      unfold rws
      have h' : ¬(2 * k + i.val) / 2 < k := by omega
      rw [dif_neg h']
      have : (⟨2 * k + i.val - 2 * k, by omega⟩ : Fin t) = i := Fin.ext (by simp)
      dsimp only
      rw [this]; exact hi
    · have := a.isLt
      rcases ha with e | e
      · refine ⟨⟨2 * a.val, by omega⟩, ?_⟩
        unfold rws
        have h' : 2 * a.val / 2 < k := by omega
        have ea : (⟨2 * a.val / 2, h'⟩ : Fin k) = a := Fin.ext (by simp)
        rw [dif_pos h', if_pos (by dsimp only; omega)]
        dsimp only
        rw [ea]; exact e
      · refine ⟨⟨2 * a.val + 1, by omega⟩, ?_⟩
        unfold rws
        have h' : (2 * a.val + 1) / 2 < k := by omega
        have ea : (⟨(2 * a.val + 1) / 2, h'⟩ : Fin k) = a := Fin.ext (by simp only; omega)
        rw [dif_pos h', if_neg (by dsimp only; omega)]
        dsimp only
        rw [ea]; exact e

theorem rm_eq (F : Pre n t k) : rm F = rem (rws (r := t + 2 * k) rfl F) := by
  funext c s
  refine propext ?_
  rw [LatinSeq.rem_apply]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases (exists_rws rfl F c s).1 ⟨i, hi⟩ with ⟨a, ha⟩ | ⟨a, ha⟩
    exacts [h1 a ha, h2 a ha]
  · intro h
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨i, hi⟩ := (exists_rws rfl F c s).2 (.inl ⟨a, ha⟩); exact h i hi
    · obtain ⟨i, hi⟩ := (exists_rws rfl F c s).2 (.inr ⟨a, ha⟩); exact h i hi

theorem rm_regs (hn : 2 ≤ n) {F : Pre n t k} (hF : Adm F) : rm F ∈ regs n (n - (t + 2 * k)) := by
  rw [rm_eq]; exact LatinSeq.rem_mem_regs (rws_partial hn rfl hF)

/-- The union of a list of pairs. -/
theorem uni_univ_regs (hn : 2 ≤ n) {P : Fin k → Pr n} (hP : Good P) : uni P univ ∈ regs n (2 * k) := by
  have hF : Adm ((Fin.elim0, P) : Pre n 0 k) := ⟨fun i => i.elim0, hP, fun i => i.elim0⟩
  have e : uni P univ = LatinSeq.colourGraph (rws (Nat.zero_add (2 * k)) ((Fin.elim0, P) : Pre n 0 k)) := by
    funext c s
    refine propext ?_
    rw [LatinSeq.colourGraph_apply, exists_rws]
    constructor
    · rintro ⟨i, _, h⟩; exact .inr ⟨i, h⟩
    · rintro (⟨i, _⟩ | ⟨i, h⟩)
      exacts [i.elim0, ⟨i, mem_univ _, h⟩]
  have h := LatinSeq.colourGraph_mem_regs (rws_partial hn (Nat.zero_add (2 * k)) hF)
  rw [e]; exact h

/-! ## The probability of a short prefix -/

theorem adm_cut {w : Pre n t k} (hw : Adm w) (i : Fin k) : Adm (cut w i) :=
  ⟨hw.1, hw.2.1.comp _ (Fin.castLE_injective _), fun a b c => hw.2.2 a _ c⟩

/-- `n! (n - 1)!`. -/
def Hh (n : ℕ) : ℝ := n.factorial * (n - 1).factorial

theorem Hh_pos (n : ℕ) : 0 < Hh n := by unfold Hh; exact_mod_cast Nat.mul_pos n.factorial_pos (n - 1).factorial_pos

/-- `∑_{i < k} 2 (t + 2 i) = 2 t k + 2 k (k - 1)`. -/
def ek (t k : ℕ) : ℝ := 2 * t * k + 2 * k * ((k : ℝ) - 1)

theorem sum_ek (t k : ℕ) : ∑ i : Fin k, 2 * ((t + 2 * i.val : ℕ) : ℝ) = ek t k := by
  unfold ek
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring

/-- **The prefixes with few pairs have almost the same probability.** -/
theorem qU_bounds (av : AvoidH) : ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ 1 ≤ A ∧ ∀ n t k K : ℕ, 2 ≤ n → t ≤ 1 → k ≤ K → A * (2 * K + 2) ≤ n → ∀ w : Pre n t k, Adm w →
    (((n.factorial : ℝ) ^ t)⁻¹ * (Hh n ^ k)⁻¹) * Real.exp (ek t k - k * (C * (2 * K + 2) ^ 2 / n)) ≤ qU w ∧
      qU w ≤ (((n.factorial : ℝ) ^ t)⁻¹ * (Hh n ^ k)⁻¹) * Real.exp (ek t k + k * (C * (2 * K + 2) ^ 2 / n)) := by
  unfold AvoidH at av
  obtain ⟨C, hC, A, h⟩ := av
  refine ⟨C, A + 1, hC, by omega, fun n t k K hn ht hk hA w hw => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set ε : ℝ := C * (2 * K + 2) ^ 2 / n with hε
  have H0 := Hh_pos n
  have each : ∀ i : Fin k, Real.exp (-(2 * ((t + 2 * i.val : ℕ) : ℝ)) - ε) * Hh n ≤ HP (rm (cut w i)) ∧
      (HP (rm (cut w i)) : ℝ) ≤ Real.exp (-(2 * ((t + 2 * i.val : ℕ) : ℝ)) + ε) * Hh n := by
    intro i
    have ik := i.isLt
    have reg := rm_regs hn (adm_cut hw i)
    have small : (A * (t + 2 * i.val + 1)) ≤ n := by
      refine le_trans ?_ hA
      exact Nat.mul_le_mul (Nat.le_succ A) (by omega)
    obtain ⟨a, b⟩ := h n (t + 2 * i.val) (by omega) small _ reg
    have e : C * (((t + 2 * i.val : ℕ) : ℝ) * (((t + 2 * i.val : ℕ) : ℝ) + 1)) / n ≤ ε := by
      rw [hε]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) n0.le
      have : ((t + 2 * i.val : ℕ) : ℝ) + 1 ≤ 2 * K + 2 := by exact_mod_cast (by omega : t + 2 * i.val + 1 ≤ 2 * K + 2)
      have x0 : (0 : ℝ) ≤ ((t + 2 * i.val : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [sq]
      exact mul_le_mul (by linarith) this (by linarith) (by linarith)
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) H0.le) a
      linarith
    · refine b.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) H0.le)
      linarith
  have pos : ∀ i : Fin k, (0 : ℝ) < HP (rm (cut w i)) := fun i => lt_of_lt_of_le (mul_pos (Real.exp_pos _) H0) (each i).1
  have prod : ∀ s : ℝ, ∏ i : Fin k, (Real.exp (-(2 * ((t + 2 * i.val : ℕ) : ℝ)) + s) * Hh n)⁻¹ = (Hh n ^ k)⁻¹ * Real.exp (ek t k - k * s) := by
    intro s
    rw [prod_inv_distrib, prod_mul_distrib, ← Real.exp_sum, sum_add_distrib, sum_neg_distrib, sum_ek, prod_const, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv, ← Real.exp_neg, mul_comm]
    congr 2; ring
  have f0 : (0 : ℝ) ≤ ((n.factorial : ℝ) ^ t)⁻¹ := by positivity
  unfold qU
  rw [if_pos hw]
  constructor
  · have := prod ε
    rw [mul_assoc, ← this]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => (inv_pos.2 (mul_pos (Real.exp_pos _) H0)).le) fun i _ => inv_anti₀ (pos i) (each i).2) f0
  · have := prod (-ε)
    rw [mul_neg, sub_neg_eq_add] at this
    rw [mul_assoc, ← this]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => (inv_pos.2 (pos i)).le) fun i _ => inv_anti₀ (mul_pos (Real.exp_pos _) H0) (each i).1) f0

/-! ## Forgetting the last pairs -/

theorem sum_qU_last (μ : Fin t → Perm (Fin n)) (P : Fin k → Pr n) :
    ∑ x, qU ((μ, Fin.snoc (α := fun _ => Pr n) P x) : Pre n t (k + 1)) ≤ qU ((μ, P) : Pre n t k) := by
  simp only [qU_snoc]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_right (qU_nonneg _) mul_inv_le_one

theorem sum_qU_prefix_le (h : Pre n t l → ℝ) (hh : ∀ τ, 0 ≤ h τ) (hle : l ≤ k) :
    ∑ w : Pre n t k, qU w * h (w.1, fun i => w.2 (Fin.castLE hle i)) ≤ ∑ τ : Pre n t l, qU τ * h τ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact le_of_eq (sum_congr rfl fun w _ => rfl)
  | succ d ih =>
    refine le_trans ?_ (ih (by omega))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun μ _ => ?_
    change ∑ P : Fin (l + d + 1) → Pr n, qU ((μ, P) : Pre n t (l + d + 1)) * h (μ, fun i => P (Fin.castLE hle i)) ≤ _
    rw [LatinSeq.sum_snoc]
    refine sum_le_sum fun P _ => ?_
    have e : ∀ x : Pr n, (fun i => Fin.snoc (α := fun _ => Pr n) P x (Fin.castLE hle i)) = fun i => P (Fin.castLE (by omega : l ≤ l + d) i) := by
      intro x
      funext i
      have : (Fin.castLE hle i : Fin (l + d + 1)) = (Fin.castLE (by omega : l ≤ l + d) i).castSucc := by ext; simp
      rw [this, Fin.snoc_castSucc]
    simp only [e]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_qU_last μ P) (hh _)

/-! ## The entropy inequality -/

/-- `E_U log g ≤ Ent + log M` whenever `E_Q g ≤ M`, and `g > 0` on the support of `U`. -/
theorem EU_log_le (h : t + 2 * L = n) (hk : k ≤ L) (ne : (full n t L).Nonempty) (g : Pre n t k → ℝ) (hg : ∀ w, 0 ≤ g w)
    (hpos : ∀ w, 0 < pU L w → 0 < g w) {M : ℝ} (hM : ∑ w : Pre n t k, qU w * g w ≤ M) :
    EU L (fun w => Real.log (g w)) ≤ EntU n t L k + Real.log M := by
  have hs := sum_pU h hk ne
  have hM0 : 0 < M := by
    obtain ⟨w, hw⟩ : ∃ w : Pre n t k, 0 < pU L w := by
      by_contra hc
      push Not at hc
      have : ∑ w : Pre n t k, pU L w ≤ 0 := sum_nonpos fun w _ => hc w
      linarith
    have hq := (qU_pos_of_pU_pos h hk hw).2.1
    refine lt_of_lt_of_le (mul_pos hq (hpos w hw)) (le_trans ?_ hM)
    exact single_le_sum (f := fun w => qU w * g w) (fun τ _ => mul_nonneg (qU_nonneg τ) (hg τ)) (mem_univ w)
  have key : ∀ w : Pre n t k, pU L w * Real.log (g w) - pU L w * Real.log (pU L w / qU w) - pU L w * Real.log M ≤ qU w * g w / M - pU L w := by
    intro w
    rcases (pU_nonneg (L := L) w).lt_or_eq with hp | hp
    swap
    · rw [← hp]
      simp only [zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (qU_nonneg w) (hg w)) hM0.le
    have hq := (qU_pos_of_pU_pos h hk hp).2.1
    have hgs := hpos w hp
    have hy : 0 < qU w * g w / (M * pU L w) := div_pos (mul_pos hq hgs) (mul_pos hM0 hp)
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hp.le
    have e1 : Real.log (qU w * g w / (M * pU L w)) = Real.log (g w) - Real.log (pU L w / qU w) - Real.log M := by
      rw [Real.log_div (mul_pos hq hgs).ne' (mul_pos hM0 hp).ne', Real.log_mul hq.ne' hgs.ne', Real.log_mul hM0.ne' hp.ne', Real.log_div hp.ne' hq.ne']
      ring
    have e2 : pU L w * (qU w * g w / (M * pU L w) - 1) = qU w * g w / M - pU L w := by
      have := hp.ne'
      have := hM0.ne'
      field_simp
    rw [e1, e2] at hl
    linarith
  have := sum_le_sum fun w (_ : w ∈ univ) => key w
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hs, ← sum_div] at this
  have h1 : (∑ w : Pre n t k, qU w * g w) / M ≤ 1 := (div_le_one hM0).2 hM
  unfold EU EntU
  linarith

end

end HamBip.Traj
