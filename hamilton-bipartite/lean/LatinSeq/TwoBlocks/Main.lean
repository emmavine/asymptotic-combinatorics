module

public import LatinSeq.TwoBlocks.Disjoint
public import LatinSeq.Counting.Scale

@[expose] public section

/-!
# Two small blocks: `E_Q f_b(H_1) f_b(H_2) ≤ 1 + o(1)` (`StepTwoBlocks`)

Origin. The idea of separating two blocks of rows by a random relabelling is in Mira, preprint hexagon:2612.02237v1,
Lemma 5.1; the proof is different.
-/

namespace LatinSeq.TwoBlocks

open Finset Equiv Filter LatinSeq LatinSeq.Counting
open OneFactorizations (Apart)
open scoped Classical Topology

noncomputable section

variable {n b k : ℕ}

/-! ## Relabelling the columns and the symbols -/

/-- The graph `G` seen through the permutations `z.1` of the columns and `z.2` of the symbols. -/
def rel (z : Perm (Fin n) × Perm (Fin n)) (G : Bip n) : Bip n := fun u v => G (z.1 u) (z.2 v)

lemma rel_inv (z : Perm (Fin n) × Perm (Fin n)) (G : Bip n) :
    rel (z.1.symm, z.2.symm) (rel z G) = G ∧ rel z (rel (z.1.symm, z.2.symm) G) = G := by
  constructor <;> · funext u v; simp [rel]

lemma rel_mem_regs {G : Bip n} (z : Perm (Fin n) × Perm (Fin n)) (hG : G ∈ regs n k) : rel z G ∈ regs n k := by
  rw [mem_regs] at hG ⊢
  constructor
  · intro u
    rw [← hG.1 (z.1 u)]
    refine card_bij' (fun v _ => z.2 v) (fun v _ => z.2.symm v) (fun v hv => ?_) (fun v hv => ?_)
      (fun v _ => z.2.symm_apply_apply v) (fun v _ => z.2.apply_symm_apply v)
    · simpa [rel] using hv
    · simpa [rel] using hv
  · intro v
    rw [← hG.2 (z.2 v)]
    refine card_bij' (fun u _ => z.1 u) (fun u _ => z.1.symm u) (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => z.1.symm_apply_apply u) (fun u _ => z.1.apply_symm_apply u)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change G (z.1 (z.1.symm u)) (z.2 v)
      rw [apply_symm_apply]
      exact (mem_filter.1 hu).2

lemma col_rel_le (G : Bip n) (z : Perm (Fin n) × Perm (Fin n)) : Col k G ≤ Col k (rel z G) := by
  rw [col_eq_fiber, col_eq_fiber]
  refine card_le_card_of_injOn (fun F i => (z.1.trans (F i)).trans z.2.symm) (fun F hF => ?_) (fun F _ F' _ h => ?_)
  · rw [mem_coe, mem_filter, mem_facts] at hF ⊢
    obtain ⟨hF, hG⟩ := hF
    refine ⟨fun i j hij v h => hF hij (z.1 v) (z.2.symm.injective h), ?_⟩
    funext u v
    refine propext ?_
    rw [colourGraph_apply]
    change _ ↔ G (z.1 u) (z.2 v)
    rw [← hG, colourGraph_apply]
    exact exists_congr fun i => by
      change z.2.symm (F i (z.1 u)) = v ↔ _
      rw [symm_apply_eq]
  · funext i
    have := congrFun h i
    ext u
    have h1 := DFunLike.congr_fun this (z.1.symm u)
    simp only [trans_apply, apply_symm_apply] at h1
    exact congrArg Fin.val (z.2.symm.injective h1)

lemma col_rel (G : Bip n) (z : Perm (Fin n) × Perm (Fin n)) : Col k (rel z G) = Col k G := by
  refine le_antisymm ?_ (col_rel_le G z)
  have := col_rel_le (k := k) (rel z G) (z.1.symm, z.2.symm)
  rwa [(rel_inv z G).1] at this

/-- Averaging the disjointness over the relabellings. -/
lemma sum_disjoint_rel (g : Bip n → ℝ) (hg : ∀ (G : Bip n) z, g (rel z G) = g G) :
    (n.factorial : ℝ) ^ 2 * ∑ G₁ ∈ regs n k, ∑ G₂ ∈ regs n k, (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)
      = ∑ G₁ ∈ regs n k, ∑ G₂ ∈ regs n k, g G₁ * g G₂ *
          ((univ.filter fun z : Perm (Fin n) × Perm (Fin n) => ∀ p q, G₂ p q → ¬ G₁ (z.1 p) (z.2 q)).card : ℝ) := by
  have inv : ∀ z : Perm (Fin n) × Perm (Fin n), ∑ G₁ ∈ regs n k, ∑ G₂ ∈ regs n k,
      (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)
      = ∑ G₁ ∈ regs n k, ∑ G₂ ∈ regs n k, (if Disjoint (rel z G₁) G₂ then g G₁ * g G₂ else 0) := by
    intro z
    refine sum_nbij' (fun G => rel (z.1.symm, z.2.symm) G) (fun G => rel z G) (fun G hG => rel_mem_regs _ hG)
      (fun G hG => rel_mem_regs _ hG) (fun G _ => (rel_inv z G).2) (fun G _ => (rel_inv z G).1) (fun G _ => ?_)
    refine sum_congr rfl fun G₂ _ => ?_
    rw [(rel_inv z G).2, hg]
  have h1 : (n.factorial : ℝ) ^ 2 * ∑ G₁ ∈ regs n k, ∑ G₂ ∈ regs n k, (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)
      = ∑ z : Perm (Fin n) × Perm (Fin n), ∑ G₁ ∈ regs n k, ∑ G₂ ∈ regs n k,
        (if Disjoint (rel z G₁) G₂ then g G₁ * g G₂ else 0) := by
    rw [← sum_congr rfl fun z _ => inv z, sum_const, card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [h1, sum_comm]
  refine sum_congr rfl fun G₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun G₂ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  refine congrArg card (filter_congr fun z _ => ?_)
  rw [disjoint_iff_inf_le]
  constructor
  · intro h p q h2 h1
    exact h p q ⟨h1, h2⟩
  · intro h p q hpq
    exact (h p q hpq.2 hpq.1).elim

/-! ## The two blocks -/

lemma disjoint_colourGraph {F F' : Fin b → Perm (Fin n)} :
    Disjoint (colourGraph F) (colourGraph F') ↔ ∀ i j, Apart (F i) (F' j) := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h i j v e
    exact h v (F i v) ⟨(colourGraph_apply _ _ _).2 ⟨i, rfl⟩, (colourGraph_apply _ _ _).2 ⟨j, e.symm⟩⟩
  · intro h u v huv
    obtain ⟨i, hi⟩ := (colourGraph_apply _ _ _).1 huv.1
    obtain ⟨j, hj⟩ := (colourGraph_apply _ _ _).1 huv.2
    exact absurd (hi.trans hj.symm) (h i j u)

/-- Pairs of blocks, grouped by their unions. -/
lemma sum_blocks (g : Bip n → ℝ) :
    ∑ σ ∈ facts n (b + b), g (colourGraph (σ ∘ Fin.castAdd b)) * g (colourGraph (σ ∘ Fin.natAdd b))
      = ∑ G₁ ∈ regs n b, ∑ G₂ ∈ regs n b,
          (if Disjoint G₁ G₂ then ((Col b G₁ : ℝ) * g G₁) * ((Col b G₂ : ℝ) * g G₂) else 0) := by
  have h1 : ∑ σ ∈ facts n (b + b), g (colourGraph (σ ∘ Fin.castAdd b)) * g (colourGraph (σ ∘ Fin.natAdd b))
      = ∑ F₁ ∈ facts n b, ∑ F₂ ∈ facts n b,
        (if Disjoint (colourGraph F₁) (colourGraph F₂) then g (colourGraph F₁) * g (colourGraph F₂) else 0) := by
    unfold facts
    rw [sum_filter, ← (Fin.appendEquiv b b).sum_comp (fun σ => if IsPartial σ then
      g (colourGraph (σ ∘ Fin.castAdd b)) * g (colourGraph (σ ∘ Fin.natAdd b)) else 0),
      Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun F₁ _ => ?_
    have e1 : ∀ F₂ : Fin b → Perm (Fin n), Fin.append F₁ F₂ ∘ Fin.castAdd b = F₁ :=
      fun F₂ => funext fun i => Fin.append_left F₁ F₂ i
    have e2 : ∀ F₂ : Fin b → Perm (Fin n), Fin.append F₁ F₂ ∘ Fin.natAdd b = F₂ :=
      fun F₂ => funext fun i => Fin.append_right F₁ F₂ i
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, e1, e2]
    split_ifs with h₁
    · rw [sum_filter]
      refine sum_congr rfl fun F₂ _ => ?_
      by_cases h₂ : IsPartial F₂
      · rw [if_pos h₂]
        refine if_congr ?_ rfl rfl
        rw [isPartial_append, disjoint_colourGraph]
        simp [h₁, h₂]
      · rw [if_neg h₂, if_neg fun h => h₂ (isPartial_append.1 h).2.1]
    · exact sum_eq_zero fun F₂ _ => if_neg fun h => h₁ (isPartial_append.1 h).1
  rw [h1, sum_congr rfl fun F₁ _ => sum_facts_colourGraph (n := n) (k := b) fun G₂ =>
    if Disjoint (colourGraph F₁) G₂ then g (colourGraph F₁) * g G₂ else 0]
  rw [sum_facts_colourGraph (n := n) (k := b) fun G₁ => ∑ G₂ ∈ regs n b,
    (Col b G₂ : ℝ) * (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)]
  refine sum_congr rfl fun G₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun G₂ _ => ?_
  split_ifs <;> ring

/-- The second moment of `f_k`. -/
def m2 (n k : ℕ) : ℝ := Emu n k fun G => ff n k G ^ 2

lemma m2_nonneg (n k : ℕ) : 0 ≤ m2 n k := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- `E f² = E (f - 1)² + 2 E f - 1`. -/
lemma m2_eq (hk : k ≤ n) : m2 n k = Emu n k (fun G => (ff n k G - 1) ^ 2) + 2 * Emu n k (ff n k) - 1 := by
  have hM := regs_card_pos hk
  unfold m2 Emu
  have e : ∑ G ∈ regs n k, ff n k G ^ 2 =
      (∑ G ∈ regs n k, (ff n k G - 1) ^ 2) + 2 * (∑ G ∈ regs n k, ff n k G) - (regs n k).card := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun G _ => ?_
    rw [Nat.cast_one]; ring
  rw [e]
  field_simp

/-- The sum over two blocks is at most `(E f_b²)²`, up to `exp (error)`. -/
lemma two_blocks_le (hb : 1 ≤ b) (hK : 8 * (2 * b + 1) ≤ n) (hN : 16 * b ^ 2 ≤ n) :
    ∑ σ : Fin (b + b) → Perm (Fin n), qW σ * ff n b (colourGraph (σ ∘ Fin.castAdd b)) *
        ff n b (colourGraph (σ ∘ Fin.natAdd b)) ≤
      Real.exp (4 * (b : ℝ) * er n (2 * b) + 16 * (b : ℝ) ^ 4 / n) * m2 n b ^ 2 := by
  have hbn : b ≤ n := by omega
  set A : ℝ := (n.factorial : ℝ) with hAdef
  have hA : 0 < A := factorial_pos' n
  set ρ := er n (2 * b) with hρ
  have hM : (0 : ℝ) < (regs n b).card := regs_card_pos hbn
  set M : ℝ := ((regs n b).card : ℝ) with hMdef
  set P := Pz n b with hPdef
  have hP : 0 < P := Pz_pos hbn
  set f := ff n b with hf
  have hf0 : ∀ G, 0 ≤ f G := fun G => div_nonneg (Nat.cast_nonneg _) hP.le
  have hcol : ∀ G, (Col b G : ℝ) = P * f G := fun G => by
    rw [hf]; unfold ff; rw [← hPdef, mul_div_cancel₀ _ hP.ne']
  set h : Bip n → ℝ := fun G => f G ^ 2 with hh
  have hinv : ∀ (G : Bip n) z, h (rel z G) = h G := by
    intro G z
    simp only [hh, hf, ff, col_rel]
  -- the sum over pairs of blocks
  set T := ∑ σ ∈ facts n (b + b), f (colourGraph (σ ∘ Fin.castAdd b)) * f (colourGraph (σ ∘ Fin.natAdd b)) with hT
  set D := ∑ G₁ ∈ regs n b, ∑ G₂ ∈ regs n b, (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) with hD
  have hTD : T = P ^ 2 * D := by
    rw [hT, sum_blocks, hD, mul_sum]
    refine sum_congr rfl fun G₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun G₂ _ => ?_
    rw [hcol, hcol]
    split_ifs
    · simp only [hh]; ring
    · ring
  have hsum : ∑ G ∈ regs n b, h G = m2 n b * M := by
    unfold m2 Emu
    rw [← hf, ← hMdef, div_mul_cancel₀ _ hM.ne']
  -- disjointness after relabelling
  set δ := 16 * (b : ℝ) ^ 4 / n with hδ
  have hD2 : D ≤ Real.exp (-(b : ℝ) ^ 2 + δ) * (m2 n b * M) ^ 2 := by
    have hrel := sum_disjoint_rel (n := n) (k := b) h hinv
    rw [← hD] at hrel
    have sq : (m2 n b * M) ^ 2 = ∑ G₁ ∈ regs n b, ∑ G₂ ∈ regs n b, h G₁ * h G₂ := by
      rw [← hsum, pow_two, sum_mul_sum]
    refine le_of_mul_le_mul_left ?_ (show 0 < A ^ 2 by positivity)
    rw [hrel, sq, mul_left_comm, ← mul_assoc, mul_sum]
    refine sum_le_sum fun G₁ h1 => ?_
    rw [mul_sum]
    refine sum_le_sum fun G₂ h2 => ?_
    have := mul_le_mul_of_nonneg_left (disjoint_le h1 h2 hb hN) (mul_nonneg (sq_nonneg (f G₁)) (sq_nonneg (f G₂)))
    rw [← hδ] at this
    refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
    simp only [hh]
  -- the sequential law
  have hKK : 8 * (2 * b + 1) ≤ n := hK
  have hS : ∑ σ : Fin (b + b) → Perm (Fin n), qW σ * f (colourGraph (σ ∘ Fin.castAdd b)) *
      f (colourGraph (σ ∘ Fin.natAdd b)) ≤
      (A ^ (b + b))⁻¹ * Real.exp ((b : ℝ) * (2 * b - 1) + 2 * b * ρ) * T := by
    rw [hT, mul_sum]
    have hsupp : ∑ σ : Fin (b + b) → Perm (Fin n), qW σ * f (colourGraph (σ ∘ Fin.castAdd b)) *
        f (colourGraph (σ ∘ Fin.natAdd b)) = ∑ σ ∈ facts n (b + b), qW σ *
          (f (colourGraph (σ ∘ Fin.castAdd b)) * f (colourGraph (σ ∘ Fin.natAdd b))) := by
      unfold facts
      rw [sum_filter]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs with hσ
      · rw [mul_assoc]
      · unfold qW; rw [if_neg hσ, zero_mul, zero_mul]
    rw [hsupp]
    refine sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hf0 _) (hf0 _))
    refine (qW_upper (K := 2 * b) (by omega) hKK (mem_facts.1 hσ)).trans_eq ?_
    congr 2
    push_cast; ring
  -- `N_b P_b`
  have hX : P * M ≤ A ^ b * Real.exp (-((b : ℝ) * (b - 1) / 2) + b * ρ) := (Xk_bounds hKK (by omega)).2
  have hTup : T ≤ A ^ (b + b) * Real.exp (-((b : ℝ) * (b - 1)) + 2 * b * ρ + (-(b : ℝ) ^ 2 + δ)) * m2 n b ^ 2 := by
    rw [hTD]
    refine (mul_le_mul_of_nonneg_left hD2 (sq_nonneg P)).trans ?_
    have h1 := pow_le_pow_left₀ (mul_nonneg hP.le hM.le) hX 2
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sq_nonneg (m2 n b)) (Real.exp_pos (-(b : ℝ) ^ 2 + δ)).le)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
    have e : Real.exp (-((b : ℝ) * (b - 1) / 2) + b * ρ) ^ 2 = Real.exp (-((b : ℝ) * (b - 1)) + 2 * b * ρ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e, Real.exp_add (-((b : ℝ) * (b - 1)) + 2 * b * ρ), pow_add]
    ring
  refine hS.trans ((mul_le_mul_of_nonneg_left hTup (by positivity)).trans_eq ?_)
  have hAp : A ^ (b + b) ≠ 0 := (pow_pos hA _).ne'
  have e : Real.exp (4 * (b : ℝ) * ρ + δ) = Real.exp ((b : ℝ) * (2 * b - 1) + 2 * b * ρ) *
      Real.exp (-((b : ℝ) * (b - 1)) + 2 * b * ρ + (-(b : ℝ) ^ 2 + δ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  field_simp

/-! ## The step -/

theorem stepTwoBlocks : StepTwoBlocks := by
  intro _ small ε hε
  set g : ℝ → ℝ := fun σ => Real.exp (3 * σ) * (σ + 2 * Real.exp (2 * σ) - 1) ^ 2 with hg
  have g0 : g 0 = 1 := by rw [hg]; norm_num
  have gc : Continuous g := by rw [hg]; fun_prop
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ > 0, g σ ≤ 1 + ε := by
    have h := (gc.tendsto 0).eventually_le_const (show g 0 < 1 + ε by rw [g0]; linarith)
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η / 2, by positivity, h' ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨k0, hk0⟩ := small σ hσ
  filter_upwards [hk0, tendsto_bsize.eventually_ge_atTop (max k0 1), ev_er_le 2 hσ, ev_const_div 16 hσ,
    ev_pow_le 16 (p := 2) (by norm_num), ev_pow_le 24 (p := 1) (by norm_num),
    tendsto_As.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h1 hb her h4 h16 h24 ha hn
  set b := bsize n with hbdef
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have hbA := bsize_le_As n
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hN : 16 * b ^ 2 ≤ n := by
    have : (16 : ℝ) * (b : ℝ) ^ 2 ≤ n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbA 2) (by norm_num)).trans h16
    exact_mod_cast this
  have hK : 8 * (2 * b + 1) ≤ n := by
    have : (8 : ℝ) * (2 * b + 1) ≤ n := by rw [pow_one] at h24; linarith
    exact_mod_cast this
  have hbn : b ≤ n := by omega
  refine (two_blocks_le hb1 hK hN).trans (le_trans ?_ hgσ)
  have e2 : (b : ℝ) * er n (2 * b) ≤ σ := her b (by omega)
  have e1 : 16 * (b : ℝ) ^ 4 / n ≤ σ := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hbA 4) (by norm_num)) (Nat.cast_nonneg _)) ?_
    exact (pow_div_le (by norm_num) ha (by norm_num)).trans h4
  have e3 : 2 * ((b : ℝ) * er n (2 * b)) ≤ σ := by
    have := her (2 * b) le_rfl
    push_cast at this
    linarith
  have hm : m2 n b ≤ σ + 2 * Real.exp (2 * σ) - 1 := by
    rw [m2_eq hbn]
    have a1 := h1 b ((le_max_left _ _).trans hb) (by omega)
    have a2 : Emu n b (ff n b) ≤ Real.exp (2 * σ) := by
      rw [Emu_ff hbn]
      refine (facts_div_Xk hK (by omega : b ≤ 2 * b)).2.trans (Real.exp_le_exp.2 ?_)
      linarith
    linarith
  simp only [hg]
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) (pow_le_pow_left₀ (m2_nonneg _ _) hm 2) (sq_nonneg _)
    (Real.exp_pos _).le

end

end LatinSeq.TwoBlocks
