module

public import HamBip.Steps
public import LatinSeq.Lower.Main

/-!
# Lists and Latin squares; the exact symmetry of the quotients; the constant

* `Dn_eq`: the number of complete lists is the number of Latin squares whose given pairs of rows are Hamiltonian;
* `rat_symm` (Lemma 10.1): `ϱ_j = ϱ_{n+2-j}` for `ϱ_j = y_j / (z_j z_{j-1})`, exactly;
* `Pn_div_Pz` ((10.1)): `P / (z_1 ⋯ z_n)` is the product of the `ϱ_j`, `j` even;
* `tendsto_constant`: with `RatioDense`, `P / (z_1 ⋯ z_n) ∼ (e/n)^⌊n/2⌋`, for both parities of `n`.
-/

@[expose] public section

namespace HamBip

open Finset Equiv Filter
open OneFactorizations (Apart)
open LatinSeq (Bip regs Emu zbar Z Pz IsPartial mem_regs)
open LatinSeq.Counting (mg regs_card_pos card_regs_compl sup_mg_mem_regs zbar_step)
open scoped Classical Topology

noncomputable section

variable {n t k m b L j : ℕ}

/-! ## The complete lists -/

theorem disjoint_gr_iff {p q : Pr n} : Disjoint (gr p.1 p.2) (gr q.1 q.2) ↔ ∀ c s, ¬(edg p c s ∧ edg q c s) := by
  rw [disjoint_gr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ c s ⟨a | a, b | b⟩
    exacts [h1 c (a.trans b.symm), h2 c (a.trans b.symm), h3 c (a.trans b.symm), h4 c (a.trans b.symm)]
  · intro h
    exact ⟨⟨fun c e => h c _ ⟨.inl rfl, .inl e.symm⟩, fun c e => h c _ ⟨.inl rfl, .inr e.symm⟩⟩,
      fun c e => h c _ ⟨.inr rfl, .inl e.symm⟩, fun c e => h c _ ⟨.inr rfl, .inr e.symm⟩⟩

theorem mem_lists {P : Fin m → Pr n} : P ∈ lists n m ↔ Good P := by
  unfold lists Good
  rw [mem_filter, and_iff_right (mem_univ _)]
  exact and_congr (forall_congr' fun i => mem_hp.symm) (forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => disjoint_gr_iff)

theorem edg_rows {P : Fin m → Pr n} {j : Fin m} {c s : Fin n} (h : edg (P j) c s) : ∃ i, rows P i c = s := by
  rcases h with h | h
  · refine ⟨⟨2 * j, by have := j.isLt; omega⟩, ?_⟩
    have e : (⟨(2 * (j : ℕ)) / 2, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by simp)
    unfold rows
    rw [if_pos (by simp)]
    exact (congrArg (fun q => (P q).1 c) e).trans h
  · refine ⟨⟨2 * j + 1, by have := j.isLt; omega⟩, ?_⟩
    have e : (⟨(2 * (j : ℕ) + 1) / 2, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    unfold rows
    rw [if_neg (show ¬(2 * (j : ℕ) + 1) % 2 = 0 by omega)]
    exact (congrArg (fun q => (P q).2 c) e).trans h

theorem rows_edg {P : Fin m → Pr n} {i : Fin (2 * m)} {c : Fin n} : ∃ j, edg (P j) c (rows P i c) := by
  unfold rows
  split_ifs
  exacts [⟨_, .inl rfl⟩, ⟨_, .inr rfl⟩]

/-- The single matching is determined by the pairs. -/
theorem card_full (hn : 2 ≤ n) (h : t + 2 * L = n) (ht : t ≤ 1) : (full n t L).card = (lists n L).card := by
  refine card_bij (fun F _ => F.2) (fun F hF => mem_lists.2 (mem_full.1 hF).2.1) (fun F hF F' hF' e => ?_) fun P hP => ?_
  · have hF := mem_full.1 hF
    have hF' := mem_full.1 hF'
    refine Prod.ext (funext fun i => Equiv.ext fun c => ?_) e
    rcases cover h hF' c (F.1 i c) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have : a = i := by have := a.isLt; have := i.isLt; exact Fin.ext (by omega)
      rw [this] at ha; exact ha.symm
    · have ha : edg (F'.2 a) c (F.1 i c) := ha
      rw [← show F.2 = F'.2 from e] at ha
      exact absurd ha (hF.2.2 i a c)
  · have good := mem_lists.1 hP
    have part := rows_partial hn hP
    rcases Nat.lt_or_ge (2 * L) n with lt | ge
    · obtain ⟨last, hl⟩ := card_pos.1 (LatinSeq.Z_rem_pos part lt)
      have hl := (mem_filter.1 hl).2
      refine ⟨(fun _ => last, P), mem_full.2 ⟨fun i j ij => ?_, good, fun i j c x => ?_⟩, rfl⟩
      · have := i.isLt; have := j.isLt; exact absurd (Fin.ext (by omega)) ij
      · obtain ⟨a, ha⟩ := edg_rows x
        exact (LatinSeq.rem_apply _ _ _).1 (hl c) a ha
    · have t0 : t = 0 := by omega
      subst t0
      exact ⟨(fun i => i.elim0, P), mem_full.2 ⟨fun i => i.elim0, good, fun i => i.elim0⟩, rfl⟩

theorem Dn_eq (hn : 2 ≤ n) : Dn n = numHamPairs n (std n) := by
  unfold Dn
  rw [card_full hn (Nat.mod_add_div n 2) (by omega), card_lists_latin hn]

/-! ## The symmetry -/

/-- The incidences of `j`-regular graphs with their Hamiltonian pairs. -/
def incH (n j : ℕ) : Finset (Bip n × Pr n) := (regs n j ×ˢ univ).filter fun q => q.2 ∈ hpIn q.1

theorem mem_incH {q : Bip n × Pr n} : q ∈ incH n j ↔ q.1 ∈ regs n j ∧ q.2 ∈ hpIn q.1 := by simp [incH]

theorem sum_HP_eq (j : ℕ) : ∑ G ∈ regs n j, (HP G : ℝ) = (incH n j).card := by
  have : (incH n j).card = ∑ G ∈ regs n j, HP G := by
    unfold incH HP
    rw [card_filter, sum_product]
    refine sum_congr rfl fun G _ => ?_
    rw [← card_filter]
    congr 1; ext p
    exact (mem_filter.trans (and_iff_right (mem_univ _)))
  rw [this]; push_cast; rfl

/-- Complement, then put the pair back. -/
def flipH (q : Bip n × Pr n) : Bip n × Pr n := (fun c s => ¬q.1 c s ∨ edg q.2 c s, q.2)

theorem flipH_mem (hn : 2 ≤ n) (hjn : j ≤ n) {q : Bip n × Pr n} (hq : q ∈ incH n j) :
    flipH q ∈ incH n (n + 2 - j) ∧ flipH (flipH q) = q := by
  obtain ⟨G, p⟩ := q
  obtain ⟨hG, hp⟩ := mem_incH.1 hq
  obtain ⟨ham, sub⟩ := mem_hpIn.1 hp
  dsimp only at hG hp ham sub
  have ap := IsHam.apart hn ham
  constructor
  · refine mem_incH.2 ⟨?_, mem_hpIn.2 ⟨ham, fun c s h => .inr h⟩⟩
    have h1 := sup_mg_mem_regs (LatinSeq.compl_mem_regs hG) (σ := p.1) fun v h => h (sub v _ (.inl rfl))
    have h2 := sup_mg_mem_regs h1 (σ := p.2) (by
      rintro v (h | h)
      · exact h (sub v _ (.inr rfl))
      · exact ap v h)
    have e : (Gᶜ ⊔ mg p.1) ⊔ mg p.2 = (flipH (G, p)).1 := by
      funext c s
      exact propext or_assoc
    rw [e, show n - j + 1 + 1 = n + 2 - j by omega] at h2
    exact h2
  · refine Prod.ext (funext fun c => funext fun s => propext ?_) rfl
    change (¬(¬G c s ∨ edg p c s) ∨ edg p c s) ↔ G c s
    constructor
    · rintro (h | h)
      · by_contra hc; exact h (.inl hc)
      · exact sub c s h
    · intro h
      by_cases e : edg p c s
      · exact .inr e
      · exact .inl fun h' => h'.elim (fun h' => h' h) e

theorem sum_HP_symm (h2 : 2 ≤ j) (hjn : j ≤ n) : ∑ G ∈ regs n j, (HP G : ℝ) = ∑ G ∈ regs n (n + 2 - j), (HP G : ℝ) := by
  have hn : 2 ≤ n := h2.trans hjn
  have h3 : n + 2 - j ≤ n := by omega
  have e : n + 2 - (n + 2 - j) = j := by omega
  rw [sum_HP_eq, sum_HP_eq]
  congr 1
  refine card_bij' (fun q _ => flipH q) (fun q _ => flipH q) (fun q hq => (flipH_mem hn hjn hq).1) (fun q hq => ?_)
    (fun q hq => (flipH_mem hn hjn hq).2) (fun q hq => (flipH_mem hn h3 hq).2)
  have := (flipH_mem hn h3 hq).1
  rwa [e] at this

/-- Lemma 3.3 (b): `N_j y_j = N_{j-2} y_{n+2-j}`. -/
theorem hbar_step (h2 : 2 ≤ j) (hjn : j ≤ n) :
    hbar n j * (regs n j).card = hbar n (n + 2 - j) * (regs n (j - 2)).card := by
  have hC : (regs n (j - 2)).card = (regs n (n + 2 - j)).card := by
    rw [card_regs_compl (by omega : j - 2 ≤ n)]; congr 2; omega
  rw [hC]
  unfold hbar Emu
  rw [div_mul_cancel₀ _ (regs_card_pos hjn).ne', div_mul_cancel₀ _ (regs_card_pos (by omega)).ne']
  exact sum_HP_symm h2 hjn

/-- `ϱ_j = y_j / (z_j z_{j-1})`. -/
def rat (n j : ℕ) : ℝ := hbar n j / (zbar n j * zbar n (j - 1))

/-- **Lemma 10.1.** -/
theorem rat_symm (h2 : 2 ≤ j) (hjn : j ≤ n) : rat n j = rat n (n + 2 - j) := by
  have a1 := hbar_step h2 hjn
  have a2 := zbar_step (n := n) (i := j) (by omega) hjn
  have a3 := zbar_step (n := n) (i := j - 1) (by omega) (by omega)
  rw [show n + 1 - (j - 1) = n + 2 - j by omega, show j - 1 - 1 = j - 2 by omega] at a3
  have N0 := regs_card_pos (n := n) (j := j) hjn
  have N1 := regs_card_pos (n := n) (j := j - 1) (by omega)
  have N2 := regs_card_pos (n := n) (j := j - 2) (by omega)
  have z0 := LatinSeq.zbar_pos (n := n) (j := j) (by omega) hjn
  have z1 := LatinSeq.zbar_pos (n := n) (j := j - 1) (by omega) (by omega)
  have z2 := LatinSeq.zbar_pos (n := n) (j := n + 1 - j) (by omega) (by omega)
  have z3 := LatinSeq.zbar_pos (n := n) (j := n + 2 - j) (by omega) (by omega)
  unfold rat
  rw [show n + 2 - j - 1 = n + 1 - j by omega, div_eq_div_iff (mul_pos z0 z1).ne' (mul_pos z3 z2).ne']
  refine mul_right_cancel₀ (mul_pos N0 (mul_pos N1 N2)).ne' ?_
  calc hbar n j * (zbar n (n + 2 - j) * zbar n (n + 1 - j)) * ((regs n j).card * ((regs n (j - 1)).card * (regs n (j - 2)).card))
      = (hbar n j * (regs n j).card) * (zbar n (n + 1 - j) * (regs n (j - 1)).card) * (zbar n (n + 2 - j) * (regs n (j - 2)).card) := by ring
    _ = (hbar n (n + 2 - j) * (regs n (j - 2)).card) * (zbar n j * (regs n j).card) * (zbar n (j - 1) * (regs n (j - 1)).card) := by
        rw [a1, ← a2, ← a3]
    _ = _ := by ring

/-! ## The product of the quotients -/

theorem zbar_self (n : ℕ) : zbar n n = n.factorial := by
  unfold zbar Emu
  rw [LatinSeq.Lower.regs_top, sum_singleton, card_singleton, Nat.cast_one, div_one]
  have full : ∀ G : Bip n, (∀ c s, G c s) → Z G = n.factorial := by
    intro G hG
    unfold Z
    rw [filter_true_of_mem fun σ _ c => hG c _, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [full ⊤ fun _ _ => trivial]

theorem prod_even (f : ℕ → ℝ) : ∀ h, ∏ i ∈ Icc 1 (2 * h), f i = ∏ m ∈ Icc 1 h, (f (2 * m) * f (2 * m - 1)) := by
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega), ih,
      prod_Icc_succ_top (by omega), show 2 * (h + 1) = 2 * h + 1 + 1 by ring, Nat.add_sub_cancel]
    ring

/-- (10.1). -/
theorem Pn_div_Pz (hn : 2 ≤ n) : Pn n / Pz n n = ∏ m ∈ Icc 1 (n / 2), rat n (2 * m) := by
  have split : Pz n n = (n.factorial : ℝ) ^ (n % 2) * ∏ m ∈ Icc 1 (n / 2), (zbar n (2 * m) * zbar n (2 * m - 1)) := by
    unfold Pz
    rw [← prod_even]
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [e, pow_zero, one_mul]; congr 2; omega
    · rw [e, pow_one, ← zbar_self n]
      have key : ∀ (h N : ℕ) (f : ℕ → ℝ), N = 2 * h + 1 → ∏ i ∈ Icc 1 N, f i = f N * ∏ i ∈ Icc 1 (2 * h), f i := by
        rintro h N f rfl
        rw [prod_Icc_succ_top (by omega), mul_comm]
      exact key (n / 2) n (zbar n) (by omega)
  have f0 : (0 : ℝ) < (n.factorial : ℝ) ^ (n % 2) := by positivity
  unfold Pn Ph rat
  rw [split, mul_div_mul_left _ _ f0.ne', prod_div_distrib]

theorem tendsto_constant (h : RatioDense) :
    Tendsto (fun n : ℕ => Pn n / Pz n n * ((n : ℝ) / Real.exp 1) ^ (n / 2)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose `δ` with `exp δ - 1 < ε`
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), Real.exp δ - 1 < ε := by
    refine ⟨Real.log (1 + ε / 2), Real.log_pos (by linarith), ?_⟩
    rw [Real.exp_log (by linarith)]; linarith
  filter_upwards [h δ δ0, eventually_ge_atTop 2] with n hd hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have each : ∀ m ∈ Icc 1 (n / 2), |rat n (2 * m) * (n / Real.exp 1) - 1| ≤ δ / n := by
    intro m hm
    rw [mem_Icc] at hm
    rcases Nat.lt_or_ge (2 * (2 * m)) n with lt | ge
    · rw [rat_symm (by omega) (by omega)]
      exact hd (n + 2 - 2 * m) (by omega) (by omega)
    · exact hd (2 * m) ge (by omega)
  have e : Pn n / Pz n n * ((n : ℝ) / Real.exp 1) ^ (n / 2) = ∏ m ∈ Icc 1 (n / 2), (1 + (rat n (2 * m) * (n / Real.exp 1) - 1)) := by
    have c : ((n : ℝ) / Real.exp 1) ^ (n / 2) = ∏ _m ∈ Icc 1 (n / 2), ((n : ℝ) / Real.exp 1) := by
      rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [Pn_div_Pz hn, c, ← prod_mul_distrib]
    exact prod_congr rfl fun m _ => by ring
  rw [e, Real.dist_eq, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_prod_one_add_sub_one_le _ _) (lt_of_le_of_lt ?_ hδ)
  refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
  refine (sum_le_sum fun m hm => (Real.norm_eq_abs _).trans_le (each m hm)).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  calc ((n / 2 : ℕ) : ℝ) * (δ / n) ≤ n * (δ / n) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = δ := by field_simp

end

end HamBip
