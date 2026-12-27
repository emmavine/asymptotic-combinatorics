module

public import OneFactorizations.SmallBlocks.SmallBlock
public import OneFactorizations.Common.Bijections

@[expose] public section

/-!
# Two small blocks: `E_Q f_b(H_1) f_b(H_2) → 1`
-/

namespace OneFactorizations.SmallBlocks

open Finset Equiv Filter OneFactorizations OneFactorizations.Common
open scoped Classical Topology

noncomputable section

variable {n b N : ℕ}

/-! ## The sequential law through `l` colours -/

lemma qW_bounds (hn : 0 < n) {l : ℕ} (hl : 8 * (l + 1) ≤ 2 * n)
    {σ : Fin l → Perm (Fin (2 * n))} (hσ : IsPartial σ) :
    Real.exp ((l : ℝ) * (l - 1) / 4 - l * er n l) / ((matchings (2 * n)).card : ℝ) ^ l ≤ qW σ ∧
      qW σ ≤ Real.exp ((l : ℝ) * (l - 1) / 4 + l * er n l) / ((matchings (2 * n)).card : ℝ) ^ l := by
  have hA : (0 : ℝ) < (matchings (2 * n)).card := by
    exact_mod_cast Entropy.card_matchings_pos hn
  set A : ℝ := ((matchings (2 * n)).card : ℝ) with hAdef
  have hZ : ∀ i : Fin l, Real.exp (((i : ℕ) : ℝ) / 2 - er n l) / A ≤ (Z (rem (pre σ i)) : ℝ)⁻¹ ∧
      (Z (rem (pre σ i)) : ℝ)⁻¹ ≤ Real.exp (((i : ℕ) : ℝ) / 2 + er n l) / A := by
    intro i
    have h := reg_avoid (n := n) (K := l) hn (l := (i : ℕ)) i.isLt.le hl
      (colourGraph_mem_regs (isPartial_pre hσ i))
    change _ ≤ (Z (rem (pre σ i)) : ℝ) ∧ (Z (rem (pre σ i)) : ℝ) ≤ _ at h
    rw [← hAdef] at h
    have h0 : (0 : ℝ) < Z (rem (pre σ i)) := by exact_mod_cast Z_pre_pos hσ i
    have e : ∀ x : ℝ, Real.exp x / A = (Real.exp (-x) * A)⁻¹ := by
      intro x; rw [Real.exp_neg]; field_simp
    rw [e, e]
    constructor
    · refine inv_anti₀ h0 (h.2.trans_eq ?_)
      congr 2; ring
    · refine inv_anti₀ (mul_pos (Real.exp_pos _) hA) (le_trans (le_of_eq ?_) h.1)
      congr 2; ring
  have hprod : ∀ ε : ℝ, ∏ i : Fin l, Real.exp (((i : ℕ) : ℝ) / 2 + ε) / A
      = Real.exp ((l : ℝ) * (l - 1) / 4 + l * ε) / A ^ l := by
    intro ε
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
      sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) / 2), sum_half, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold qW
  rw [ite_eq_left hσ]
  constructor
  · have h := hprod (-er n l)
    simp only [← sub_eq_add_neg, mul_neg] at h
    rw [← h]
    exact prod_le_prod₀ (fun i _ => div_nonneg (Real.exp_pos _).le hA.le) fun i _ => (hZ i).1
  · rw [← hprod]
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hZ i).2

/-! ## Relabelling the vertices -/

lemma regs_comap {k : ℕ} {G : SimpleGraph (Fin N)} (π : Perm (Fin N)) (hG : G ∈ regs N k) :
    G.comap π ∈ regs N k := by
  rw [Entropy.mem_regs] at hG ⊢
  intro v
  rw [← hG (π v)]
  unfold Entropy.deg
  refine card_bij' (fun w _ => π w) (fun w _ => π.symm w) (fun w hw => ?_) (fun w hw => ?_)
    (fun w _ => π.symm_apply_apply w) (fun w _ => π.apply_symm_apply w)
  · simpa using hw
  · simpa using hw

lemma comap_comap_symm (G : SimpleGraph (Fin N)) (π : Perm (Fin N)) :
    (G.comap π).comap π.symm = G ∧ (G.comap π.symm).comap π = G := by
  constructor <;> · ext u v; simp

lemma col_comap_le {k : ℕ} (G : SimpleGraph (Fin N)) (π : Perm (Fin N)) :
    Col k G ≤ Col k (G.comap π) := by
  rw [col_eq_fiber, col_eq_fiber]
  refine card_le_card_of_injOn (fun F i => π.symm.permCongr (F i)) (fun F hF => ?_)
    (fun F _ F' _ h => ?_)
  · rw [mem_coe, mem_filter, mem_facts] at hF ⊢
    obtain ⟨hF, hG⟩ := hF
    have ap : ∀ i v, π.symm.permCongr (F i) v = π.symm (F i (π v)) := fun i v => by
      simp [Equiv.permCongr_apply]
    have hP : IsPartial fun i => π.symm.permCongr (F i) := by
      refine ⟨fun i => ⟨fun v h => ?_, fun v => ?_⟩, fun i j hij v h => ?_⟩
      · rw [ap] at h
        have := congrArg π h
        rw [π.apply_symm_apply] at this
        exact (hF.1 i).1 _ this
      · rw [ap, ap, π.apply_symm_apply, (hF.1 i).2, π.symm_apply_apply]
      · rw [ap, ap] at h
        exact hF.2 hij (π v) (π.symm.injective h)
    refine ⟨hP, ?_⟩
    ext u v
    rw [colourGraph_adj hP, SimpleGraph.comap_adj, ← hG, colourGraph_adj hF]
    exact exists_congr fun i => by rw [ap, symm_apply_eq]
  · funext i
    exact π.symm.permCongr.injective (congrFun h i)

lemma col_comap {k : ℕ} (G : SimpleGraph (Fin N)) (π : Perm (Fin N)) :
    Col k (G.comap π) = Col k G := by
  refine le_antisymm ?_ (col_comap_le G π)
  have := col_comap_le (k := k) (G.comap π) π.symm
  rwa [(comap_comap_symm G π).1] at this

/-- Averaging the disjointness over relabellings. -/
lemma sum_disjoint_comap {k : ℕ} (g : SimpleGraph (Fin N) → ℝ)
    (hg : ∀ (G : SimpleGraph (Fin N)) (π : Perm (Fin N)), g (G.comap π) = g G) :
    (N.factorial : ℝ) * ∑ G₁ ∈ regs N k, ∑ G₂ ∈ regs N k,
        (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)
      = ∑ G₁ ∈ regs N k, ∑ G₂ ∈ regs N k, g G₁ * g G₂ *
          ((univ : Finset (Perm (Fin N))).filter fun π =>
            ∀ p q, G₂.Adj p q → ¬ G₁.Adj (π p) (π q)).card := by
  have inv : ∀ π : Perm (Fin N), ∑ G₁ ∈ regs N k, ∑ G₂ ∈ regs N k,
      (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)
      = ∑ G₁ ∈ regs N k, ∑ G₂ ∈ regs N k,
        (if Disjoint (G₁.comap π) G₂ then g G₁ * g G₂ else 0) := by
    intro π
    refine sum_nbij' (fun G => G.comap π.symm) (fun G => G.comap π)
      (fun G hG => regs_comap _ hG) (fun G hG => regs_comap _ hG)
      (fun G _ => (comap_comap_symm G π).2) (fun G _ => (comap_comap_symm G π).1)
      (fun G _ => ?_)
    refine sum_congr rfl fun G₂ _ => ?_
    rw [(comap_comap_symm G π).2, hg]
  have h1 : (N.factorial : ℝ) * ∑ G₁ ∈ regs N k, ∑ G₂ ∈ regs N k,
      (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0)
      = ∑ π : Perm (Fin N), ∑ G₁ ∈ regs N k, ∑ G₂ ∈ regs N k,
        (if Disjoint (G₁.comap π) G₂ then g G₁ * g G₂ else 0) := by
    rw [← sum_congr rfl fun π _ => inv π, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [h1, sum_comm]
  refine sum_congr rfl fun G₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun G₂ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have e : ((univ : Finset (Perm (Fin N))).filter fun π : Perm (Fin N) => Disjoint (G₁.comap π) G₂)
      = (univ : Finset (Perm (Fin N))).filter fun π =>
        ∀ p q, G₂.Adj p q → ¬ G₁.Adj (π p) (π q) := by
    refine filter_congr fun π _ => ?_
    rw [disjoint_iff_inf_le]
    constructor
    · intro h p q h2 h1
      exact h (show ((G₁.comap π) ⊓ G₂).Adj p q from ⟨h1, h2⟩)
    · intro h p q hpq
      exact absurd hpq.1 (h p q hpq.2)
  rw [e]

/-! ## The two blocks -/

lemma disjoint_colourGraph {F F' : Fin b → Perm (Fin N)} (hF : IsPartial F) (hF' : IsPartial F') :
    Disjoint (colourGraph F) (colourGraph F') ↔ ∀ i j, Apart (F i) (F' j) := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h i j v e
    have : (colourGraph F ⊓ colourGraph F').Adj v (F i v) :=
      ⟨(colourGraph_adj hF _ _).2 ⟨i, rfl⟩, (colourGraph_adj hF' _ _).2 ⟨j, e.symm⟩⟩
    exact h this
  · intro h u v huv
    obtain ⟨i, hi⟩ := (colourGraph_adj hF _ _).1 huv.1
    obtain ⟨j, hj⟩ := (colourGraph_adj hF' _ _).1 huv.2
    exact absurd (hi.trans hj.symm) (h i j u)

/-- Pairs of blocks, grouped by their unions. -/
lemma sum_blocks (g : SimpleGraph (Fin N) → ℝ) :
    ∑ σ ∈ facts N (b + b), g (colourGraph (σ ∘ Fin.castAdd b)) *
        g (colourGraph (σ ∘ Fin.natAdd b))
      = ∑ G₁ ∈ regs N b, ∑ G₂ ∈ regs N b,
          (if Disjoint G₁ G₂ then ((Col b G₁ : ℝ) * g G₁) * ((Col b G₂ : ℝ) * g G₂) else 0) := by
  have h1 : ∑ σ ∈ facts N (b + b), g (colourGraph (σ ∘ Fin.castAdd b)) *
        g (colourGraph (σ ∘ Fin.natAdd b))
      = ∑ F₁ ∈ facts N b, ∑ F₂ ∈ facts N b,
        (if Disjoint (colourGraph F₁) (colourGraph F₂) then
          g (colourGraph F₁) * g (colourGraph F₂) else 0) := by
    unfold facts
    rw [sum_filter, ← (Fin.appendEquiv b b).sum_comp (fun σ => if IsPartial σ then
      g (colourGraph (σ ∘ Fin.castAdd b)) * g (colourGraph (σ ∘ Fin.natAdd b)) else 0),
      Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun F₁ _ => ?_
    have e1 : ∀ F₂ : Fin b → Perm (Fin N), Fin.append F₁ F₂ ∘ Fin.castAdd b = F₁ :=
      fun F₂ => funext fun i => Fin.append_left F₁ F₂ i
    have e2 : ∀ F₂ : Fin b → Perm (Fin N), Fin.append F₁ F₂ ∘ Fin.natAdd b = F₂ :=
      fun F₂ => funext fun i => Fin.append_right F₁ F₂ i
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, e1, e2]
    split_ifs with h₁
    · rw [sum_filter]
      refine sum_congr rfl fun F₂ _ => ?_
      by_cases h₂ : IsPartial F₂
      · rw [ite_eq_left h₂]
        refine if_congr ?_ rfl rfl
        rw [isPartial_append, disjoint_colourGraph h₁ h₂]
        simp [h₁, h₂]
      · rw [ite_eq_right h₂, ite_eq_right fun h => h₂ (isPartial_append.1 h).2.1]
    · exact sum_eq_zero fun F₂ _ => ite_eq_right fun h => h₁ (isPartial_append.1 h).1
  have maps : ∀ F ∈ facts N b, colourGraph F ∈ regs N b := fun F hF =>
    colourGraph_mem_regs (mem_facts.1 hF)
  rw [h1, ← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun G₁ _ => ?_
  have inner : ∀ F₁ ∈ (facts N b).filter (fun F => colourGraph F = G₁),
      (∑ F₂ ∈ facts N b, if Disjoint (colourGraph F₁) (colourGraph F₂) then
        g (colourGraph F₁) * g (colourGraph F₂) else 0)
      = ∑ G₂ ∈ regs N b, (Col b G₂ : ℝ) * (if Disjoint G₁ G₂ then g G₁ * g G₂ else 0) := by
    intro F₁ hF₁
    rw [(mem_filter.1 hF₁).2, ← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun G₂ _ => ?_
    rw [col_eq_fiber, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun F₂ hF₂ => by rw [(mem_filter.1 hF₂).2]
  rw [sum_congr rfl inner, sum_const, ← col_eq_fiber, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun G₂ _ => ?_
  split_ifs <;> ring

/-! ## `stepTwoBlocks` -/

/-- The second moment of `f_k`. -/
def m2 (n k : ℕ) : ℝ := Emu (2 * n) k fun G => ff (2 * n) k G ^ 2

lemma tendsto_m2 (small : SmallBlock) : Tendsto (fun n => m2 n (bsize n)) atTop (𝓝 1) := by
  set v : ℕ → ℝ := fun n => Emu (2 * n) (bsize n) fun G => (ff (2 * n) (bsize n) G - 1) ^ 2 with hv
  have v0 : ∀ n, 0 ≤ v n := fun n =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have tv : Tendsto v atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k0, h⟩ := small (ε / 2) (by positivity)
    filter_upwards [h, tendsto_bsize.eventually_ge_atTop k0] with n hn hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (v0 n)]
    exact lt_of_le_of_lt (hn (bsize n) hk (by omega)) (by linarith)
  have ts : Tendsto (fun n => Real.sqrt (v n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp tv
    rw [Real.sqrt_zero] at this
    exact this
  have bound : ∀ᶠ n in atTop, |m2 n (bsize n) - 1| ≤ v n + 2 * Real.sqrt (v n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hbd : bsize n ≤ 2 * n - 1 := bsize_le_dg hn
    have hM : (0 : ℝ) < (regs (2 * n) (bsize n)).card := by
      exact_mod_cast Entropy.card_regs_pos hn hbd
    set s := regs (2 * n) (bsize n) with hs
    set g : SimpleGraph (Fin (2 * n)) → ℝ := fun G => ff (2 * n) (bsize n) G - 1 with hg
    have key := abs_avg_le s g
    have evn : v n = (∑ G ∈ s, g G ^ 2) / s.card := rfl
    rw [← evn] at key
    have h1 : m2 n (bsize n) - 1 = v n + 2 * ((∑ G ∈ s, g G) / s.card) := by
      have e : ∑ G ∈ s, ff (2 * n) (bsize n) G ^ 2
          = (∑ G ∈ s, g G ^ 2) + 2 * (∑ G ∈ s, g G) + s.card := by
        rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun G _ => ?_
        rw [hg, Nat.cast_one]; ring
      unfold m2 Emu
      rw [evn, ← hs, e]
      field_simp
      ring
    have h2 : |(∑ G ∈ s, g G) / s.card| ≤ Real.sqrt (v n) := by
      refine le_trans ?_ key
      rw [abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hM.le
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (v0 n), abs_mul, abs_two]
    linarith
  have h0 : Tendsto (fun n => v n + 2 * Real.sqrt (v n)) atTop (𝓝 0) := by
    simpa using tv.add (ts.const_mul 2)
  have := squeeze_zero_norm' (f := fun n => m2 n (bsize n) - 1) bound h0
  simpa using this.add_const 1

/-- The sum over two blocks, up to `exp (± error)`, is `(E f_b²)²`. -/
lemma two_blocks_bounds (hn : 0 < n) {b : ℕ} (hb : 1 ≤ b) (hK : 8 * (2 * b + 1) ≤ 2 * n)
    (hN : 1000 * b ^ 2 ≤ 2 * n) :
    let S := ∑ σ : Fin (b + b) → Perm (Fin (2 * n)),
      qW σ * ff (2 * n) b (colourGraph (σ ∘ Fin.castAdd b)) *
        ff (2 * n) b (colourGraph (σ ∘ Fin.natAdd b))
    let e := 2 * ((b + b : ℕ) : ℝ) * er n (b + b) + 6 * (b : ℝ) * er n (b + b)
      + 100 * (b : ℝ) ^ 4 / (2 * n : ℕ)
    Real.exp (-e) * m2 n b ^ 2 ≤ S ∧ S ≤ Real.exp e * m2 n b ^ 2 := by
  intro S e
  have hbd : b ≤ 2 * n - 1 := by omega
  have hA : (0 : ℝ) < (matchings (2 * n)).card := by exact_mod_cast Entropy.card_matchings_pos hn
  set A : ℝ := ((matchings (2 * n)).card : ℝ) with hAdef
  set ρ := er n (b + b) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; unfold er; positivity
  have hM : (0 : ℝ) < (regs (2 * n) b).card := by exact_mod_cast Entropy.card_regs_pos hn hbd
  set M : ℝ := ((regs (2 * n) b).card : ℝ) with hMdef
  set P := Pz (2 * n) b with hPdef
  have hP : 0 < P := Pz_pos hn hbd
  set f := ff (2 * n) b with hf
  have hf0 : ∀ G, 0 ≤ f G := fun G => div_nonneg (Nat.cast_nonneg _) hP.le
  have hcol : ∀ G, (Col b G : ℝ) = P * f G := fun G => by
    rw [hf]; unfold ff; rw [← hPdef, mul_div_cancel₀ _ hP.ne']
  set h : SimpleGraph (Fin (2 * n)) → ℝ := fun G => f G ^ 2 with hh
  have hinv : ∀ (G : SimpleGraph (Fin (2 * n))) (π : Perm (Fin (2 * n))),
      h (G.comap π) = h G := by
    intro G π
    rw [hh, hf]
    unfold ff
    simp only [col_comap]
  -- the sum over pairs of blocks
  set T := ∑ σ ∈ facts (2 * n) (b + b), f (colourGraph (σ ∘ Fin.castAdd b)) *
    f (colourGraph (σ ∘ Fin.natAdd b)) with hT
  set D := ∑ G₁ ∈ regs (2 * n) b, ∑ G₂ ∈ regs (2 * n) b,
    (if Disjoint G₁ G₂ then h G₁ * h G₂ else 0) with hD
  have hTD : T = P ^ 2 * D := by
    rw [hT, sum_blocks, hD, mul_sum]
    refine sum_congr rfl fun G₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun G₂ _ => ?_
    rw [hcol, hcol]
    split_ifs
    · simp only [hh]; ring
    · ring
  have hsum : ∑ G ∈ regs (2 * n) b, h G = m2 n b * M := by
    unfold m2 Emu
    rw [← hf, ← hMdef, div_mul_cancel₀ _ hM.ne']
  -- disjointness after relabelling
  set δ := 100 * (b : ℝ) ^ 4 / (2 * n : ℕ) with hδ
  have hD2 : Real.exp (-((b : ℝ) ^ 2 / 2) - δ) * (m2 n b * M) ^ 2 ≤ D ∧
      D ≤ Real.exp (-((b : ℝ) ^ 2 / 2) + δ) * (m2 n b * M) ^ 2 := by
    have hfac : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hrel := sum_disjoint_comap (N := 2 * n) (k := b) h hinv
    rw [← hD] at hrel
    have hb2 : ∀ G ∈ regs (2 * n) b, ∀ v, (nb G v).card = b := by
      intro G hG v
      rw [← (Entropy.mem_regs.1 hG) v]
      unfold nb Entropy.deg
      rfl
    have est : ∀ G₁ ∈ regs (2 * n) b, ∀ G₂ ∈ regs (2 * n) b, _ := fun G₁ h1 G₂ h2 =>
      card_disjoint_bounds (G := G₁) (H := G₂) (b := b) (hb2 G₁ h1) (hb2 G₂ h2) hb
        (by rw [Fintype.card_fin]; exact hN)
    simp only [Fintype.card_fin] at est
    have sq : (m2 n b * M) ^ 2 = ∑ G₁ ∈ regs (2 * n) b, ∑ G₂ ∈ regs (2 * n) b, h G₁ * h G₂ := by
      rw [← hsum, pow_two, sum_mul_sum]
    have h0 : ∀ G₁ G₂, 0 ≤ h G₁ * h G₂ := fun G₁ G₂ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    constructor
    · refine le_of_mul_le_mul_left ?_ hfac
      rw [hrel, sq, mul_left_comm, ← mul_assoc, mul_sum]
      refine sum_le_sum fun G₁ h1 => ?_
      rw [mul_sum]
      refine sum_le_sum fun G₂ h2 => ?_
      have this := mul_le_mul_of_nonneg_left (est G₁ h1 G₂ h2).1 (h0 G₁ G₂)
      rw [← hδ] at this
      refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
      congr
    · refine le_of_mul_le_mul_left ?_ hfac
      rw [hrel, sq, mul_left_comm, ← mul_assoc, mul_sum]
      refine sum_le_sum fun G₁ h1 => ?_
      rw [mul_sum]
      refine sum_le_sum fun G₂ h2 => ?_
      have this := mul_le_mul_of_nonneg_left (est G₁ h1 G₂ h2).2 (h0 G₁ G₂)
      rw [← hδ] at this
      refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
      congr
  -- the sequential law
  have hsupp : S = ∑ σ ∈ facts (2 * n) (b + b), qW σ *
      (f (colourGraph (σ ∘ Fin.castAdd b)) * f (colourGraph (σ ∘ Fin.natAdd b))) := by
    unfold facts
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · rw [mul_assoc]
    · unfold qW; rw [ite_eq_right hσ, zero_mul, zero_mul]
  set c : ℝ := ((b + b : ℕ) : ℝ) * (((b + b : ℕ) : ℝ) - 1) / 4 with hc
  have hS : Real.exp (c - ((b + b : ℕ) : ℝ) * ρ) / A ^ (b + b) * T ≤ S ∧
      S ≤ Real.exp (c + ((b + b : ℕ) : ℝ) * ρ) / A ^ (b + b) * T := by
    have hl : 8 * (b + b + 1) ≤ 2 * n := by omega
    have hff : ∀ σ : Fin (b + b) → Perm (Fin (2 * n)),
        0 ≤ f (colourGraph (σ ∘ Fin.castAdd b)) * f (colourGraph (σ ∘ Fin.natAdd b)) :=
      fun σ => mul_nonneg (hf0 _) (hf0 _)
    rw [hsupp, hT, mul_sum, mul_sum]
    exact ⟨sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right
        (qW_bounds hn hl (mem_facts.1 hσ)).1 (hff σ),
      sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right
        (qW_bounds hn hl (mem_facts.1 hσ)).2 (hff σ)⟩
  -- `M_b P_b`
  have hKX : 8 * (b + b + 1) ≤ 2 * n := by omega
  set L : ℝ := (b : ℝ) * (b - 1) / 4 with hL
  have hXl : A ^ b * Real.exp (-L - b * ρ) ≤ P * M := by
    exact Xk_lower (K := b + b) (k := b) hn hKX (by omega)
  have hXu : P * M ≤ A ^ b * Real.exp (-L + 3 * b * ρ) := by
    have h1 := facts_div_Xk (K := b + b) (k := b) hn hKX (by omega)
    have h2 : ((facts (2 * n) b).card : ℝ) ≤ A ^ b * Real.exp (-L - b * ρ)
        * Real.exp (2 * b * ρ) := by
      have up : ∀ k ≤ b + b, ((facts (2 * n) k).card : ℝ)
          ≤ A ^ k * Real.exp (-((k : ℝ) * (k - 1) / 4) + k * ρ) := facts_upper hn hKX
      refine (up b (by omega)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hL]; ring
    have hX0 : 0 < P * M := mul_pos hP hM
    change Real.exp (-(2 * b * ρ)) ≤ ((facts (2 * n) b).card : ℝ) / (P * M) at h1
    rw [le_div_iff₀ hX0] at h1
    have h3 := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * b * ρ)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
    refine h4.trans_eq ?_
    rw [show ∀ x y z : ℝ, x * (y * Real.exp z * x) = y * (Real.exp z * x * x) from
      fun x y z => by ring, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  -- assembly
  have hPM0 : 0 ≤ A ^ b * Real.exp (-L - b * ρ) := by positivity
  have sqX : ∀ x : ℝ, (A ^ b * Real.exp x) ^ 2 = A ^ (b + b) * Real.exp (2 * x) := by
    intro x
    rw [mul_pow, ← pow_mul, mul_two, ← Real.exp_nat_mul]
    norm_num
  have hTlow : A ^ (b + b) * Real.exp (2 * (-L - b * ρ)) * m2 n b ^ 2
      * Real.exp (-((b : ℝ) ^ 2 / 2) - δ) ≤ T := by
    rw [← sqX, hTD]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD2.1 (sq_nonneg P))
    have h1 := pow_le_pow_left₀ hPM0 hXl 2
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sq_nonneg (m2 n b)) (Real.exp_pos (-((b : ℝ) ^ 2 / 2) - δ)).le)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  have hTup : T ≤ A ^ (b + b) * Real.exp (2 * (-L + 3 * b * ρ)) * m2 n b ^ 2
      * Real.exp (-((b : ℝ) ^ 2 / 2) + δ) := by
    rw [← sqX, hTD]
    refine le_trans (mul_le_mul_of_nonneg_left hD2.2 (sq_nonneg P)) ?_
    have h1 := pow_le_pow_left₀ (mul_nonneg hP.le hM.le) hXu 2
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sq_nonneg (m2 n b)) (Real.exp_pos (-((b : ℝ) ^ 2 / 2) + δ)).le)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  have hAp : A ^ (b + b) ≠ 0 := (pow_pos hA _).ne'
  have combine : ∀ x y z : ℝ, Real.exp x / A ^ (b + b) *
      (A ^ (b + b) * Real.exp y * m2 n b ^ 2 * Real.exp z)
        = Real.exp (x + y + z) * m2 n b ^ 2 := by
    intro x y z
    rw [Real.exp_add, Real.exp_add]
    field_simp
  have hbρ : 0 ≤ (b : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ0
  constructor
  · have h1 := le_trans (mul_le_mul_of_nonneg_left hTlow
      (div_nonneg (Real.exp_pos (c - ((b + b : ℕ) : ℝ) * ρ)).le (pow_nonneg hA.le (b + b)))) hS.1
    rw [combine] at h1
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)) h1
    have e1 : c - ((b + b : ℕ) : ℝ) * ρ + 2 * (-L - b * ρ) + (-((b : ℝ) ^ 2 / 2) - δ)
        = -(4 * ((b : ℝ) * ρ)) - δ := by
      simp only [hc, hL]; push_cast; ring
    have e2 : e = 10 * ((b : ℝ) * ρ) + δ := by
      change 2 * ((b + b : ℕ) : ℝ) * ρ + 6 * (b : ℝ) * ρ + δ = _
      push_cast; ring
    rw [e1, e2]
    linarith only [hbρ]
  · have h1 := hS.2.trans (mul_le_mul_of_nonneg_left hTup
      (div_nonneg (Real.exp_pos (c + ((b + b : ℕ) : ℝ) * ρ)).le (pow_nonneg hA.le (b + b))))
    rw [combine] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _))
    have e1 : c + ((b + b : ℕ) : ℝ) * ρ + 2 * (-L + 3 * b * ρ) + (-((b : ℝ) ^ 2 / 2) + δ)
        = 8 * ((b : ℝ) * ρ) + δ := by
      simp only [hc, hL]; push_cast; ring
    have e2 : e = 10 * ((b : ℝ) * ρ) + δ := by
      change 2 * ((b + b : ℕ) : ℝ) * ρ + 6 * (b : ℝ) * ρ + δ = _
      push_cast; ring
    rw [e1, e2]
    linarith only [hbρ]

theorem stepTwoBlocks : StepTwoBlocks := by
  intro small
  set e : ℕ → ℝ := fun n => 2 * ((bsize n + bsize n : ℕ) : ℝ) * er n (bsize n + bsize n)
    + 6 * (bsize n : ℝ) * er n (bsize n + bsize n) + 100 * (bsize n : ℝ) ^ 4 / (2 * n : ℕ) with he
  have hbig : ∀ᶠ n in atTop, 1 ≤ bsize n ∧ 8 * (2 * bsize n + 1) ≤ 2 * n ∧
      1000 * bsize n ^ 2 ≤ 2 * n ∧ e n ≤ 3000 / As n := by
    filter_upwards [tendsto_bsize.eventually_ge_atTop 1, tendsto_As.eventually_ge_atTop 10]
      with n hb ha
    have ha1 : 1 ≤ As n := by linarith
    have hbA := bsize_le_As n
    have hbr : (1 : ℝ) ≤ (bsize n : ℝ) := by exact_mod_cast hb
    have h10 : ∀ p, 4 ≤ p → p ≤ 200 → 1000 * As n ≤ As n ^ p := by
      intro p hp hp'
      have h1 := pow_le_pow_left₀ (by norm_num) ha 3
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ As n by linarith)
      rw [← pow_succ] at h2
      refine le_trans (le_of_eq_of_le (by norm_num) h2) (pow_le_pow_right₀ ha1 hp)
    have hN : ((2 * n : ℕ) : ℝ) = As n ^ 200 := (As_pow n).symm
    have h2 : As n ^ 2 * 1000 ≤ As n ^ 200 := by
      have h3 : (1000 : ℝ) ≤ As n ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) ha 3
        linarith only [this, show (10 : ℝ) ^ 3 = 1000 by norm_num]
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (As n))
      rw [← pow_add] at h4
      exact h4.trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hb2 : (bsize n : ℝ) ^ 2 ≤ As n ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbA 2
    refine ⟨hb, ?_, ?_, ?_⟩
    · have h5 := h10 4 le_rfl (by norm_num)
      have h6 : As n ^ 4 ≤ As n ^ 200 := pow_le_pow_right₀ ha1 (by norm_num)
      have h7 : (8 : ℝ) * (2 * (bsize n : ℝ) + 1) ≤ ((2 * n : ℕ) : ℝ) := by
        rw [hN]; linarith only [h5, h6, hbA, ha]
      exact_mod_cast h7
    · have h7 : (1000 : ℝ) * (bsize n : ℝ) ^ 2 ≤ ((2 * n : ℕ) : ℝ) := by
        rw [hN]; linarith only [h2, hb2]
      exact_mod_cast h7
    · have hρ : er n (bsize n + bsize n) ≤ 45 * As n ^ 2 / ((2 * n : ℕ) : ℝ) := by
        unfold er
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h1 : (((bsize n + bsize n : ℕ) : ℝ) + 1) ^ 2 ≤ (3 * As n) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          push_cast
          linarith only [hbA, ha1]
        linarith only [h1, show (3 * As n) ^ 2 = 9 * As n ^ 2 by ring]
      have hρ0 : 0 ≤ er n (bsize n + bsize n) := by unfold er; positivity
      have h1 : 2 * ((bsize n + bsize n : ℕ) : ℝ) * er n (bsize n + bsize n)
          + 6 * (bsize n : ℝ) * er n (bsize n + bsize n)
          ≤ 10 * As n * (45 * As n ^ 2 / ((2 * n : ℕ) : ℝ)) := by
        have e1 : 2 * ((bsize n + bsize n : ℕ) : ℝ) * er n (bsize n + bsize n)
            + 6 * (bsize n : ℝ) * er n (bsize n + bsize n)
            = 10 * (bsize n : ℝ) * er n (bsize n + bsize n) := by push_cast; ring
        rw [e1]
        exact mul_le_mul (by linarith only [hbA]) hρ hρ0 (by linarith only [ha])
      have h3 : 10 * As n * (45 * As n ^ 2 / ((2 * n : ℕ) : ℝ))
          = 450 * As n ^ 3 / ((2 * n : ℕ) : ℝ) := by ring
      have h4 := pow_div_le (n := n) (p := 3) (c := 450) (by norm_num) ha1 (by norm_num)
      have h5 : 100 * (bsize n : ℝ) ^ 4 / ((2 * n : ℕ) : ℝ) ≤ 100 / As n := by
        refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hbA 4) (by norm_num)) (Nat.cast_nonneg _))
          (pow_div_le (by norm_num) ha1 (by norm_num))
      have h6 : 450 / As n + 100 / As n ≤ 3000 / As n := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [ha])
      simp only [he]
      linarith only [h1, h3, h4, h5, h6]
  have te : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) (hbig.mono fun n h => h.2.2.2)
      (tendsto_As.const_div_atTop _)
    have : 0 ≤ er n (bsize n + bsize n) := by unfold er; positivity
    simp only [he]; positivity
  have tm := (tendsto_m2 small).pow 2
  rw [one_pow] at tm
  have lower : Tendsto (fun n => Real.exp (-e n) * m2 n (bsize n) ^ 2) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp te.neg
    simpa using this.mul tm
  have upper : Tendsto (fun n => Real.exp (e n) * m2 n (bsize n) ^ 2) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp te
    simpa using this.mul tm
  unfold TwoBlocks
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [hbig, eventually_gt_atTop 0] with n h hn
    exact (two_blocks_bounds hn h.1 h.2.1 h.2.2.1).1
  · filter_upwards [hbig, eventually_gt_atTop 0] with n h hn
    exact (two_blocks_bounds hn h.1 h.2.1 h.2.2.1).2

end

end OneFactorizations.SmallBlocks
