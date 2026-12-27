module

public import HamBip.Low.Counts
public import HamBip.Traj.Basic
public import LatinSeq.TwoBlocks.Main

/-!
# Two early blocks (lemma 9.3) and the entropy gain
-/

@[expose] public section

namespace HamBip.Low

open Finset Filter Equiv HamBip.Conc LatinSeq.Counting
open LatinSeq (Bip regs Emu Z bsize tendsto_bsize)
open scoped Classical Topology

noncomputable section

variable {n t k b : ℕ}

/-! ## Lists grouped by their union -/

theorem sum_lists (n2 : 2 ≤ n) (b : ℕ) (F : Bip n → ℝ) :
    ∑ P ∈ univ.filter (fun P : Fin b → Pr n => Good P), F (uni P univ) = ∑ G ∈ regs n (2 * b), (HC b G : ℝ) * F G := by
  have maps : ∀ P ∈ univ.filter (fun P : Fin b → Pr n => Good P), uni P univ ∈ regs n (2 * b) := fun P hP =>
    Traj.uni_univ_regs n2 (mem_filter.1 hP).2
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun G _ => ?_
  have e : ((univ.filter fun P : Fin b → Pr n => Good P).filter fun P => uni P univ = G) =
      univ.filter fun P : Fin b → Pr n => Good P ∧ ∀ c s, G c s ↔ ∃ i, edg (P i) c s := by
    rw [filter_filter]
    refine filter_congr fun P _ => and_congr_right fun _ => ?_
    constructor
    · rintro rfl c s
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ _, h⟩⟩
    · intro h
      funext c s
      refine propext (Iff.trans ?_ (h c s).symm)
      exact ⟨fun ⟨i, _, x⟩ => ⟨i, x⟩, fun ⟨i, x⟩ => ⟨i, mem_univ _, x⟩⟩
  have val : ∀ P ∈ (univ.filter fun P : Fin b → Pr n => Good P).filter (fun P => uni P univ = G),
      F (uni P univ) = F G := fun P hP => by rw [(mem_filter.1 hP).2]
  rw [sum_congr rfl val, sum_const, nsmul_eq_mul, e]
  rfl

theorem HC_rel (z : Perm (Fin n) × Perm (Fin n)) (G : Bip n) : HC b (LatinSeq.TwoBlocks.rel z G) = HC b G := by
  have le : ∀ (z : Perm (Fin n) × Perm (Fin n)) (G : Bip n), HC b G ≤ HC b (LatinSeq.TwoBlocks.rel z G) := by
    intro z G
    unfold HC
    set f : Pr n → Pr n := fun q => (z.1.trans (q.1.trans z.2.symm), z.1.trans (q.2.trans z.2.symm)) with hf
    have ed : ∀ q c s, edg (f q) c s ↔ edg q (z.1 c) (z.2 s) := by
      intro q c s
      unfold edg
      simp only [hf, Equiv.trans_apply, Equiv.symm_apply_eq]
    have ham : ∀ q ∈ hp n, f q ∈ hp n := by
      intro q hq
      refine mem_filter.2 ⟨mem_univ _, fun x y => ?_⟩
      have h := (mem_filter.1 hq).2
      have e : (f q).1⁻¹ * (f q).2 = z.1⁻¹ * (q.1⁻¹ * q.2) * (z.1⁻¹)⁻¹ := by
        refine Equiv.ext fun u => ?_
        simp [hf, Perm.mul_apply, Perm.inv_def]
      rw [e, Perm.sameCycle_conj]
      exact h _ _
    have inj : Function.Injective f := by
      intro a c h
      have a1 := congrArg Prod.fst h
      have a2 := congrArg Prod.snd h
      refine Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_)
      · have := congrArg (fun p : Perm (Fin n) => p (z.1.symm u)) a1
        simpa [hf] using this
      · have := congrArg (fun p : Perm (Fin n) => p (z.1.symm u)) a2
        simpa [hf] using this
    refine card_le_card_of_injOn (fun P i => f (P i)) (fun P hP => ?_) fun P _ P' _ h =>
      funext fun i => inj (congrFun h i)
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_filter.1 (mem_coe.1 hP)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨fun i => ham _ (h1 i), fun i j ij c s => ?_⟩, fun c s => ?_⟩)
    · rw [ed, ed]; exact h2 i j ij _ _
    · change G (z.1 c) (z.2 s) ↔ _
      rw [h3]
      exact exists_congr fun i => (ed _ _ _).symm
  refine le_antisymm ?_ (le z G)
  have := le (z.1.symm, z.2.symm) (LatinSeq.TwoBlocks.rel z G)
  rwa [(LatinSeq.TwoBlocks.rel_inv z G).1] at this

/-- The lists of two blocks. -/
theorem sum_two (n2 : 2 ≤ n) (b : ℕ) (f : Bip n → ℝ) :
    ∑ P ∈ univ.filter (fun P : Fin (b + b) → Pr n => Good P),
        f (uni (P ∘ Fin.castAdd b) univ) * f (uni (P ∘ Fin.natAdd b) univ) =
      ∑ G₁ ∈ regs n (2 * b), ∑ G₂ ∈ regs n (2 * b),
        if Disjoint G₁ G₂ then ((HC b G₁ : ℝ) * f G₁) * ((HC b G₂ : ℝ) * f G₂) else 0 := by
  have dis : ∀ P Q : Fin b → Pr n, (∀ i j c s, ¬(edg (P i) c s ∧ edg (Q j) c s)) ↔ Disjoint (uni P univ) (uni Q univ) := by
    intro P Q
    rw [disjoint_iff_inf_le]
    constructor
    · intro h c s ⟨⟨i, _, a⟩, ⟨j, _, x⟩⟩
      exact h i j c s ⟨a, x⟩
    · intro h i j c s ⟨a, x⟩
      exact h c s ⟨⟨i, mem_univ _, a⟩, ⟨j, mem_univ _, x⟩⟩
  have split : ∑ P ∈ univ.filter (fun P : Fin (b + b) → Pr n => Good P),
      f (uni (P ∘ Fin.castAdd b) univ) * f (uni (P ∘ Fin.natAdd b) univ) =
      ∑ P ∈ univ.filter (fun P : Fin b → Pr n => Good P), ∑ Q ∈ univ.filter (fun P : Fin b → Pr n => Good P),
        if Disjoint (uni P univ) (uni Q univ) then f (uni P univ) * f (uni Q univ) else 0 := by
    rw [sum_filter, ← (Fin.appendEquiv b b).sum_comp (fun P => if Good P then
      f (uni (P ∘ Fin.castAdd b) univ) * f (uni (P ∘ Fin.natAdd b) univ) else 0), Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun P _ => ?_
    have e1 : ∀ Q : Fin b → Pr n, Fin.append P Q ∘ Fin.castAdd b = P := fun Q => funext fun i => Fin.append_left P Q i
    have e2 : ∀ Q : Fin b → Pr n, Fin.append P Q ∘ Fin.natAdd b = Q := fun Q => funext fun i => Fin.append_right P Q i
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, e1, e2, good_append, dis]
    by_cases hP : Good P
    · rw [if_pos hP, sum_filter]
      refine sum_congr rfl fun Q _ => ?_
      by_cases hQ : Good Q
      · simp [hP, hQ]
      · simp [hQ]
    · rw [if_neg hP]
      exact sum_eq_zero fun Q _ => if_neg fun h => hP h.1
  rw [split, sum_lists n2 b fun G => ∑ Q ∈ univ.filter (fun P : Fin b → Pr n => Good P),
    if Disjoint G (uni Q univ) then f G * f (uni Q univ) else 0]
  refine sum_congr rfl fun G₁ _ => ?_
  rw [sum_lists n2 b fun H => if Disjoint G₁ H then f G₁ * f H else 0, mul_sum]
  refine sum_congr rfl fun G₂ _ => ?_
  split_ifs <;> ring

/-! ## The bound for one value of `n` -/

set_option maxHeartbeats 1000000 in
theorem two_le {ε e1 e2 : ℝ} (n2 : 2 ≤ n) (ht : t ≤ 1) (b1 : 1 ≤ b) (big : 16 * (2 * b) ^ 2 ≤ n)
    (small : 8 * (4 * b + 1) ≤ n) (bb : 4 * b ≤ n)
    (hp2 : ∀ i ≤ 2 * b, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - ε) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + ε) * Fn n)
    (up : ∀ w : Pre n t (b + b), Adm w → qU w ≤
      (((n.factorial : ℝ) ^ t)⁻¹ * (Fn n ^ (b + b))⁻¹) * Real.exp (Traj.ek t (b + b) + e1))
    (av : ∀ G ∈ regs n (n - 4 * b), (Z G : ℝ) ≤ Real.exp (-(4 * b : ℝ) + e2) * n.factorial) :
    ∑ w : Pre n t (b + b), qU w * gf n b (uni (w.2 ∘ Fin.castAdd b) univ) * gf n b (uni (w.2 ∘ Fin.natAdd b) univ) ≤
      Real.exp (e1 + t * e2 + 16 * (2 * (b : ℝ)) ^ 4 / n + 2 * (b * ε)) *
        (Emu n (2 * b) fun G => gf n b G ^ 2) ^ 2 := by
  have F0 := Fn_pos n
  have nf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have Phpos : 0 < Ph n b := Ph_pos (by omega)
  set f := gf n b with hf
  have f0 : ∀ G, 0 ≤ f G := fun G => div_nonneg (Nat.cast_nonneg _) Phpos.le
  set ff : (Fin (b + b) → Pr n) → ℝ := fun P => f (uni (P ∘ Fin.castAdd b) univ) * f (uni (P ∘ Fin.natAdd b) univ) with hff
  have ff0 : ∀ P, 0 ≤ ff P := fun P => mul_nonneg (f0 _) (f0 _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (((n.factorial : ℝ) ^ t)⁻¹ * (Fn n ^ (b + b))⁻¹) * Real.exp (Traj.ek t (b + b) + e1) :=
    ⟨_, rfl⟩
  rw [← hQ] at up
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (n.factorial : ℝ) ^ t * Real.exp (t * (-(4 * b : ℝ) + e2)) := ⟨_, rfl⟩
  -- the single matchings which avoid the pairs
  have count : ∀ P : Fin (b + b) → Pr n, Good P →
      ((univ.filter fun μ : Fin t → Perm (Fin n) => Adm ((μ, P) : Pre n t (b + b))).card : ℝ) ≤ W := by
    intro P hP
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
    · have : ((univ.filter fun μ : Fin 0 → Perm (Fin n) => Adm ((μ, P) : Pre n 0 (b + b)))).card ≤ 1 :=
        (card_le_univ _).trans (by simp)
      simp only [hW, pow_zero, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
      exact_mod_cast this
    · have U := Traj.uni_univ_regs n2 hP
      have C : (uni P univ)ᶜ ∈ regs n (n - 4 * b) := by
        have := compl_mem U
        rwa [show 2 * (b + b) = 4 * b by ring] at this
      have le : (univ.filter fun μ : Fin 1 → Perm (Fin n) => Adm ((μ, P) : Pre n 1 (b + b))).card ≤ Z (uni P univ)ᶜ := by
        refine card_le_card_of_injOn (fun μ => μ 0) (fun μ hμ => ?_) fun μ _ ν _ h => ?_
        · have a := (mem_filter.1 (mem_coe.1 hμ)).2
          refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun c x => ?_⟩)
          obtain ⟨j, _, x⟩ := x
          exact a.2.2 0 j c x
        · funext i; rw [Subsingleton.elim i 0]; exact h
      simp only [hW, pow_one, Nat.cast_one, one_mul]
      refine (Nat.cast_le.2 le).trans ((av _ C).trans (le_of_eq (mul_comm _ _)))
  -- the sum over the prefixes
  have s1 : ∑ w : Pre n t (b + b), qU w * f (uni (w.2 ∘ Fin.castAdd b) univ) * f (uni (w.2 ∘ Fin.natAdd b) univ) ≤
      Q * W * ∑ P ∈ univ.filter (fun P : Fin (b + b) → Pr n => Good P), ff P := by
    have pt : ∀ w : Pre n t (b + b), qU w * f (uni (w.2 ∘ Fin.castAdd b) univ) * f (uni (w.2 ∘ Fin.natAdd b) univ) ≤
        if Adm w then Q * ff w.2 else 0 := by
      intro w
      split_ifs with a
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (up w a) (ff0 _)
      · have z : qU w = 0 := if_neg a
        rw [z, zero_mul, zero_mul]
    refine (sum_le_sum fun w _ => pt w).trans ?_
    rw [Fintype.sum_prod_type, sum_comm, mul_sum, sum_filter]
    refine sum_le_sum fun P _ => ?_
    split_ifs with hP
    · dsimp only
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (count P hP) (mul_nonneg Q0 (ff0 P))
      exact le_trans (le_of_eq (mul_comm _ _)) (h1.trans_eq (mul_right_comm _ _ _))
    · refine le_of_eq (sum_eq_zero fun μ _ => if_neg fun a => hP a.2.1)
  -- disjointness after relabelling
  set h : Bip n → ℝ := fun G => f G ^ 2 with hh
  have inv : ∀ (G : Bip n) z, h (LatinSeq.TwoBlocks.rel z G) = h G := by
    intro G z
    simp only [hh, hf, gf, HC_rel]
  set D := ∑ G₁ ∈ regs n (2 * b), ∑ G₂ ∈ regs n (2 * b), (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) with hD
  have PD : ∑ P ∈ univ.filter (fun P : Fin (b + b) → Pr n => Good P), ff P = Ph n b ^ 2 * D := by
    simp only [hff]
    rw [sum_two n2 b f, hD, mul_sum]
    refine sum_congr rfl fun G₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun G₂ _ => ?_
    have c : ∀ G, (HC b G : ℝ) = Ph n b * f G := fun G => by
      rw [hf]; unfold gf; rw [mul_div_cancel₀ _ Phpos.ne']
    rw [c, c]
    split_ifs
    · simp only [hh]; ring
    · ring
  set N : ℝ := ((regs n (2 * b)).card : ℝ) with hN
  have N0 : 0 < N := regs_card_pos (by omega)
  set m2 := Emu n (2 * b) fun G => f G ^ 2 with hm2
  have sumh : ∑ G ∈ regs n (2 * b), h G = m2 * N := by
    rw [hm2]; unfold Emu
    rw [← hN, div_mul_cancel₀ _ N0.ne']
  set δ : ℝ := 16 * (2 * (b : ℝ)) ^ 4 / n with hδ
  have D2 : D ≤ Real.exp (-(2 * (b : ℝ)) ^ 2 + δ) * (m2 * N) ^ 2 := by
    have hrel := LatinSeq.TwoBlocks.sum_disjoint_rel (n := n) (k := 2 * b) h inv
    rw [← hD] at hrel
    have sq : (m2 * N) ^ 2 = ∑ G₁ ∈ regs n (2 * b), ∑ G₂ ∈ regs n (2 * b), h G₁ * h G₂ := by
      rw [← sumh, pow_two, sum_mul_sum]
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (n.factorial : ℝ) ^ 2 by positivity)
    rw [hrel, sq, mul_left_comm, ← mul_assoc, mul_sum]
    refine sum_le_sum fun G₁ g1 => ?_
    rw [mul_sum]
    refine sum_le_sum fun G₂ g2 => ?_
    have d := LatinSeq.TwoBlocks.disjoint_le g1 g2 (b := 2 * b) (by omega) big
    have hb : ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) := by push_cast; ring
    rw [hb, ← hδ] at d
    have := mul_le_mul_of_nonneg_left d (mul_nonneg (sq_nonneg (f G₁)) (sq_nonneg (f G₂)))
    refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
    simp only [hh]
  -- assembly
  have lb := (lists_bounds (ε := ε) (b := b) n2 bb hp2).1.2
  rw [← hN] at lb
  have PN0 : 0 ≤ N * Ph n b := (mul_pos N0 Phpos).le
  have B0 := Bn_pos n b
  have Bv : Bn n b = Real.exp (-(2 * b * ((b : ℝ) - 1))) * Fn n ^ b := by
    unfold Bn
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum]
    congr 2
    have : ∀ c : ℕ, ∑ i ∈ range c, (-(4 * (i : ℝ))) = -(2 * c * ((c : ℝ) - 1)) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih => rw [sum_range_succ, ih]; push_cast; ring
    exact this b
  have m20 : 0 ≤ m2 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  refine s1.trans ?_
  rw [PD]
  have step : Q * W * (Ph n b ^ 2 * D) ≤ Q * W * (Real.exp (-(2 * (b : ℝ)) ^ 2 + δ) * m2 ^ 2 *
      (Real.exp (b * ε) * Bn n b) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg Q0 (by rw [hW]; positivity))
    refine (mul_le_mul_of_nonneg_left D2 (sq_nonneg _)).trans ?_
    have h1 := pow_le_pow_left₀ PN0 lb 2
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ Real.exp (-(2 * (b : ℝ)) ^ 2 + δ) * m2 ^ 2 by positivity)
    refine le_trans (le_of_eq (by ring)) h2
  refine step.trans (le_of_eq ?_)
  have nft : (n.factorial : ℝ) ^ t ≠ 0 := pow_ne_zero _ nf.ne'
  have Fb : Fn n ^ (b + b) ≠ 0 := pow_ne_zero _ F0.ne'
  have ex : Real.exp (e1 + t * e2 + δ + 2 * (b * ε)) =
      Real.exp (Traj.ek t (b + b) + e1) * Real.exp (t * (-(4 * b : ℝ) + e2)) * Real.exp (-(2 * (b : ℝ)) ^ 2 + δ) *
        (Real.exp (b * ε) * Real.exp (-(2 * b * ((b : ℝ) - 1)))) ^ 2 := by
    rw [pow_two (Real.exp (b * ε) * Real.exp (-(2 * b * ((b : ℝ) - 1)))), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Traj.ek
    push_cast; ring
  rw [ex, Bv, hQ, hW]
  have p2 : (Fn n ^ b) ^ 2 = Fn n ^ (b + b) := by rw [pow_two, pow_add]
  rw [show (Real.exp (b * ε) * (Real.exp (-(2 * b * ((b : ℝ) - 1))) * Fn n ^ b)) ^ 2 =
    (Real.exp (b * ε) * Real.exp (-(2 * b * ((b : ℝ) - 1)))) ^ 2 * Fn n ^ (b + b) by rw [← p2]; ring]
  field_simp

/-! ## The step -/

theorem stepTwoBlocksH : StepTwoBlocksH := by
  intro _ av small ε0 hε0
  obtain ⟨εn, εpos, εb, εz, hb⟩ := hp_bounds av
  obtain ⟨C, A, C0, A1, qb⟩ := Traj.qU_bounds av
  obtain ⟨Ca, Ca0, avo⟩ := LatinSeq.Counting.avoid
  -- the threshold
  set g : ℝ → ℝ := fun σ => Real.exp σ * (σ + 2 * Real.exp σ - 1) ^ 2 with hg
  have g0 : g 0 = 1 := by rw [hg]; norm_num
  have gc : Continuous g := by rw [hg]; fun_prop
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ > 0, g σ ≤ 1 + ε0 := by
    have h := (gc.tendsto 0).eventually_le_const (show g 0 < 1 + ε0 by rw [g0]; linarith)
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η / 2, by positivity, h' ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨m0, hm0⟩ := small σ hσ
  have err : Tendsto (fun n => ((bh n : ℝ) + bh n) * (C * (2 * ((bh n : ℝ) + bh n) + 2) ^ 2 / n) +
      Ca * (4 * (bh n : ℝ)) * (4 * bh n + 1) / n + 16 * (2 * (bh n : ℝ)) ^ 4 / n + 2 * ((bh n : ℝ) * εn n)) atTop (𝓝 0) := by
    have t1 := bh_pow 1 (by norm_num)
    have t2 := bh_pow 2 (by norm_num)
    have t3 := bh_pow 3 (by norm_num)
    have t4 := bh_pow 4 (by norm_num)
    have a := ((t3.const_mul (32 * C)).add ((t2.const_mul (32 * C)).add (t1.const_mul (8 * C))))
    have b := (t2.const_mul (16 * Ca)).add (t1.const_mul (4 * Ca))
    have c := t4.const_mul 256
    have d := εb.const_mul 2
    have := ((a.add b).add c).add d
    simp only [mul_zero, add_zero] at this
    exact this.congr fun n => by ring
  have sm : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, c * bh n ≤ n := by
    intro c
    have t := (bh_pow 1 (by norm_num)).const_mul (c : ℝ)
    rw [mul_zero] at t
    filter_upwards [t.eventually_le_const one_pos, eventually_ge_atTop 1] with n h n1
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    rw [pow_one, mul_div_assoc', div_le_one n0] at h
    exact_mod_cast h
  have sm2 : ∀ᶠ n : ℕ in atTop, 64 * bh n ^ 2 ≤ n := by
    have t := (bh_pow 2 (by norm_num)).const_mul (64 : ℝ)
    rw [mul_zero] at t
    filter_upwards [t.eventually_le_const one_pos, eventually_ge_atTop 1] with n h n1
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    rw [mul_div_assoc', div_le_one n0] at h
    exact_mod_cast h
  filter_upwards [hb, hm0, err.eventually_le_const hσ, εb.eventually_le_const (half_pos hσ), sm (40 + 4 * A + 2 * A),
    sm2, tendsto_bh.eventually_ge_atTop (max m0 2), tendsto_bsize.eventually_ge_atTop 3, eventually_ge_atTop 2]
    with n hbn hmn herr hbε hsm hsm2 hbm hbs n2
  set b := bh n with hbd
  have b2 : 2 ≤ b := le_trans (le_max_right _ _) hbm
  have b1 : 1 ≤ b := by omega
  have t1 : n % 2 ≤ 1 := by omega
  have bn : (40 : ℕ) * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hsm
  have An : A * (2 * (b + b) + 2) ≤ n := by
    refine le_trans ?_ hsm
    have : 2 * (b + b) + 2 ≤ 6 * b := by omega
    refine le_trans (Nat.mul_le_mul_left A this) ?_
    refine le_trans (le_of_eq (by ring : A * (6 * b) = (6 * A) * b)) (Nat.mul_le_mul_right _ (by omega))
  have hp2 : ∀ i ≤ 2 * b, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - εn n) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + εn n) * Fn n :=
    fun i hi G hG => hbn.2 i (by omega) G hG
  set e1 : ℝ := ((b : ℝ) + b) * (C * (2 * ((b : ℝ) + b) + 2) ^ 2 / n) with he1
  set e2 : ℝ := Ca * (4 * (b : ℝ)) * (4 * b + 1) / n with he2
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e20 : 0 ≤ e2 := by positivity
  have up : ∀ w : Pre n (n % 2) (b + b), Adm w → qU w ≤
      (((n.factorial : ℝ) ^ (n % 2))⁻¹ * (Fn n ^ (b + b))⁻¹) * Real.exp (Traj.ek (n % 2) (b + b) + e1) := by
    intro w hw
    have h := (qb n (n % 2) (b + b) (b + b) n2 t1 le_rfl An w hw).2
    have e : ((b + b : ℕ) : ℝ) * (C * (2 * ((b + b : ℕ) : ℝ) + 2) ^ 2 / n) = e1 := by
      rw [he1]; push_cast; ring
    rw [e] at h
    exact h
  have avd : ∀ G ∈ regs n (n - 4 * b), (Z G : ℝ) ≤ Real.exp (-(4 * b : ℝ) + e2) * n.factorial := by
    intro G hG
    obtain ⟨-, h⟩ := avo n (4 * b) (by omega) G hG
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [he2]; push_cast; ring
  have main := two_le (ε := εn n) (e1 := e1) (e2 := e2) n2 t1 b1 (by
    have : 16 * (2 * b) ^ 2 = 64 * b ^ 2 := by ring
    omega) (by omega) (by omega) hp2 up avd
  refine main.trans (le_trans ?_ hgσ)
  have tot : e1 + ((n % 2 : ℕ) : ℝ) * e2 + 16 * (2 * (b : ℝ)) ^ 4 / n + 2 * (b * εn n) ≤ σ := by
    have : ((n % 2 : ℕ) : ℝ) * e2 ≤ e2 := mul_le_of_le_one_left e20 (by exact_mod_cast t1)
    linarith
  have m2b : (Emu n (2 * b) fun G => gf n b G ^ 2) ≤ σ + 2 * Real.exp σ - 1 := by
    have N0 : (0 : ℝ) < (regs n (2 * b)).card := regs_card_pos (by omega)
    have Phpos : 0 < Ph n b := Ph_pos (by omega)
    have v : Emu n (2 * b) (fun G => (gf n b G - 1) ^ 2) ≤ σ :=
      hmn b (le_trans (le_max_left _ _) hbm) (bh_le hbs)
    have eq : (Emu n (2 * b) fun G => gf n b G ^ 2) =
        Emu n (2 * b) (fun G => (gf n b G - 1) ^ 2) + 2 * Emu n (2 * b) (gf n b) - 1 := by
      unfold Emu
      have e : ∑ G ∈ regs n (2 * b), gf n b G ^ 2 = (∑ G ∈ regs n (2 * b), (gf n b G - 1) ^ 2) +
          2 * (∑ G ∈ regs n (2 * b), gf n b G) - (regs n (2 * b)).card := by
        rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun G _ => by rw [Nat.cast_one]; ring
      rw [e]
      field_simp
    have mean : Emu n (2 * b) (gf n b) ≤ Real.exp σ := by
      have lb := lists_bounds (ε := εn n) (b := b) n2 (by omega) hp2
      have val : Emu n (2 * b) (gf n b) = GN n b / ((regs n (2 * b)).card * Ph n b) := by
        unfold Emu gf GN
        rw [← sum_div, div_div, mul_comm (Ph n b)]
      rw [val, div_le_iff₀ (mul_pos N0 Phpos)]
      refine lb.2.2.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lb.1.1 (Real.exp_pos _).le)
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Bn_pos _ _).le
      have : (b : ℝ) * εn n ≤ σ / 2 := hbε
      linarith
    rw [eq]; linarith
  have m20 : 0 ≤ Emu n (2 * b) fun G => gf n b G ^ 2 :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  simp only [hg]
  exact mul_le_mul (Real.exp_le_exp.2 tot) (pow_le_pow_left₀ m20 m2b 2) (sq_nonneg _) (Real.exp_pos _).le

/-- **Lemma 9.3 gives the entropy gain.** -/
theorem stepGainH : StepGainH := by
  intro two ε hε
  have sm : ∀ᶠ n : ℕ in atTop, 8 * bh n ≤ n := by
    have t := (bh_pow 1 (by norm_num)).const_mul (8 : ℝ)
    rw [mul_zero] at t
    filter_upwards [t.eventually_le_const one_pos, eventually_ge_atTop 1] with n h n1
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    rw [pow_one, mul_div_assoc', div_le_one n0] at h
    exact_mod_cast h
  filter_upwards [two ε hε, sm, eventually_ge_atTop 2] with n hQ h8 n2
  set b := bh n with hbd
  set t := n % 2 with ht
  set L := n / 2 with hL
  set k := L - b with hk
  have htL : t + 2 * L = n := by omega
  have kL : k ≤ L := by omega
  have le2 : b + b ≤ k := by omega
  by_cases ne : (full n t L).Nonempty
  swap
  · have z : ∀ w : Pre n t k, pU L w = 0 := by
      intro w
      rw [pU_eq htL (show k + b = L by omega), not_nonempty_iff_eq_empty.1 ne, card_empty, Nat.cast_zero, div_zero]
    have a : EU L (fun w : Pre n t k => Real.log (gf n b (rm w))) = 0 := by
      unfold EU; exact sum_eq_zero fun w _ => by rw [z, zero_mul]
    have c : Hn n = 0 := by
      unfold Hn EntU
      exact sum_eq_zero fun w _ => by
        have := z w
        simp only [← ht, ← hL, ← hbd, ← hk, this, zero_mul]
    rw [a, c]; linarith
  have Phpos : 0 < Ph n b := Ph_pos (by omega)
  set f := gf n b with hf
  have f0 : ∀ G, 0 ≤ f G := fun G => div_nonneg (Nat.cast_nonneg _) Phpos.le
  set e1 : Fin b → Fin k := fun i => Fin.castLE le2 (Fin.castAdd b i) with he1
  set e2 : Fin b → Fin k := fun i => Fin.castLE le2 (Fin.natAdd b i) with he2
  have inj1 : Function.Injective e1 := (Fin.castLE_injective le2).comp (Fin.castAdd_injective _ _)
  have inj2 : Function.Injective e2 := (Fin.castLE_injective le2).comp (Fin.natAdd_injective _ _)
  set g1 : Pre n t k → ℝ := fun w => f (uni (w.2 ∘ e1) univ) with hg1
  set g2 : Pre n t k → ℝ := fun w => f (uni (w.2 ∘ e2) univ) with hg2
  have pos : ∀ (e : Fin b → Fin k) (_ : Function.Injective e) (w : Pre n t k), 0 < pU L w →
      0 < f (uni (w.2 ∘ e) univ) := by
    intro e he w hw
    have a := (qU_pos_of_pU_pos htL kL hw).1
    have G : Good (w.2 ∘ e) := a.2.1.comp e he
    refine div_pos (Nat.cast_pos.2 (card_pos.2 ⟨w.2 ∘ e, mem_filter.2 ⟨mem_univ _, G, fun c s => ?_⟩⟩)) Phpos
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ _, h⟩⟩
  have hQk : ∑ w : Pre n t k, qU w * (g1 w * g2 w) ≤ 1 + ε := by
    have h := Traj.sum_qU_prefix_le (n := n) (t := t) (l := b + b) (k := k)
      (fun τ => f (uni (τ.2 ∘ Fin.castAdd b) univ) * f (uni (τ.2 ∘ Fin.natAdd b) univ))
      (fun τ => mul_nonneg (f0 _) (f0 _)) le2
    refine h.trans (le_trans (le_of_eq ?_) hQ)
    exact sum_congr rfl fun τ _ => by ring
  have ent := Traj.EU_log_le htL kL ne (fun w => g1 w * g2 w) (fun w => mul_nonneg (f0 _) (f0 _))
    (fun w hw => mul_pos (pos _ inj1 w hw) (pos _ inj2 w hw)) hQk
  have hlog : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)
    linarith
  have split : EU L (fun w : Pre n t k => Real.log (g1 w * g2 w)) =
      EU L (fun w => Real.log (g1 w)) + EU L (fun w => Real.log (g2 w)) := by
    unfold EU
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rcases (pU_nonneg (L := L) w).lt_or_eq with hp | hp
    · have a : 0 < g1 w := pos _ inj1 w hp
      have c : 0 < g2 w := pos _ inj2 w hp
      dsimp only
      rw [Real.log_mul a.ne' c.ne', mul_add]
    · simp [← hp]
  -- exchangeability
  have kb : k + b = L := by omega
  have ex : ∀ (e : Fin b → Fin k) (_ : Function.Injective e),
      EU L (fun w : Pre n t k => Real.log (f (uni (w.2 ∘ e) univ))) =
        EU L (fun w : Pre n t k => Real.log (f (rm w))) := by
    intro e he
    have htkb : t + 2 * (k + b) = n := by omega
    have r : EU (k + b) (fun w : Pre n t k => Real.log (f (rm w))) =
        avgH n t (k + b) fun F => Real.log (f (uni F.2 (univ.filter fun a : Fin (k + b) => k ≤ a.val))) := by
      rw [EU_eq_avgH htkb]
      unfold avgH
      congr 1
      refine sum_congr rfl fun F hF => ?_
      have h := rm_eq_uni (n := n) (t := t) (L := k + b) htkb (mem_full.1 hF) k (Nat.le_add_right _ _)
      exact congrArg (fun G => Real.log (f G)) h
    have l : EU (k + b) (fun w : Pre n t k => Real.log (f (uni (w.2 ∘ e) univ))) =
        avgH n t (k + b) fun F => Real.log (f (uni F.2 (univ.image fun i => Fin.castAdd b (e i)))) := by
      rw [EU_eq_avgH htkb]
      unfold avgH
      congr 1
      refine sum_congr rfl fun F _ => ?_
      have u : uni ((F.2 ∘ Fin.castAdd b) ∘ e) univ = uni F.2 (univ.image fun i => Fin.castAdd b (e i)) := by
        funext c s
        refine propext ⟨fun ⟨i, _, h⟩ => ⟨_, mem_image_of_mem _ (mem_univ i), h⟩, fun ⟨j, hj, h⟩ => ?_⟩
        obtain ⟨i, _, rfl⟩ := mem_image.1 hj
        exact ⟨i, mem_univ _, h⟩
      exact congrArg (fun G => Real.log (f G)) u
    rw [← kb, l, r]
    unfold avgH
    congr 1
    refine sum_uni_eq (fun G => Real.log (f G)) ?_
    rw [card_image_of_injective _ fun a c h => he (Fin.castAdd_injective _ _ h), card_univ, Fintype.card_fin]
    have c : (univ.filter fun a : Fin (k + b) => k ≤ a.val) = univ.image (Fin.natAdd k : Fin b → Fin (k + b)) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        have := a.isLt
        exact ⟨⟨a.val - k, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, rfl⟩
        simp
    rw [c, card_image_of_injective _ (Fin.natAdd_injective _ _), card_univ, Fintype.card_fin]
  have a1 := ex e1 inj1
  have a2 := ex e2 inj2
  change EU L (fun w => Real.log (g1 w)) = _ at a1
  change EU L (fun w => Real.log (g2 w)) = _ at a2
  have hH : Hn n = EntU n t L k := rfl
  rw [split, a1, a2, ← hH] at ent
  change EU L (fun w : Pre n t k => Real.log (f (rm w))) ≤ Hn n / 2 + ε
  linarith

end

end HamBip.Low
