module

public import HamiltonDecompositions.Skeleton

/-!
# The product `P_{2n}`: the step `StepProduct`, proved

* `zbar_step`: the incidence identity (3.2), `#(regs N 2j) z_{2j} = #(regs N (2j-2)) z_{2n-2j+2}`;
* `log_Pz`: `log P_{2n}` from the `z_{2j}` with `2j ≥ n` and the number of regular graphs of degree `2⌊n/2⌋`;
* `stepProduct : StepProduct`. The constant `e^(-5/12)` comes out of the constants of `DenseExpansion` and
  `MiddleCount`: `5/12 = 1/4 + 1/4 - 1/12`, for `n` even and `n` odd together.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open OneFactorizations.Entropy (stirR tendsto_stirR card_regs_compl)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

variable {N n k m L : ℕ}

/-! ## The incidence identity -/

/-- `mem_regs` for every decidability instance. -/
theorem card_adj {r : ℕ} {G : SimpleGraph (Fin N)} (h : G ∈ regs N r) (v : Fin N) [DecidablePred (G.Adj v)] :
    (univ.filter (G.Adj v)).card = r := by
  rw [← mem_regs.1 h v]; congr

theorem flip_mem {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {G F : SimpleGraph (Fin (2 * n + 1))}
    (hG : G ∈ regs (2 * n + 1) (2 * j)) (hF : F ∈ hams (2 * n + 1)) (h : F ≤ G) :
    Gᶜ ⊔ F ∈ regs (2 * n + 1) (2 * (n + 1 - j)) := by
  rw [mem_regs]
  intro v
  have h1 : univ.filter ((Gᶜ ⊔ F).Adj v) = univ.filter (Gᶜ.Adj v) ∪ univ.filter (F.Adj v) := by
    ext w; simp [SimpleGraph.sup_adj]
  have h2 : Disjoint (univ.filter (Gᶜ.Adj v)) (univ.filter (F.Adj v)) := by
    refine Finset.disjoint_left.2 fun w hw hw' => ?_
    have a := (mem_filter.1 hw).2
    rw [SimpleGraph.compl_adj] at a
    exact a.2 (h (mem_filter.1 hw').2)
  have h3 : univ.filter (Gᶜ.Adj v) = (univ.erase v) \ univ.filter (G.Adj v) := by
    ext w
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, SimpleGraph.compl_adj]
    have : v ≠ w ↔ w ≠ v := ne_comm
    simp [this]
  have h4 : univ.filter (G.Adj v) ⊆ univ.erase v := fun w hw =>
    mem_erase.2 ⟨((mem_filter.1 hw).2).ne', mem_univ _⟩
  have goal : (univ.filter ((Gᶜ ⊔ F).Adj v)).card = 2 * (n + 1 - j) := by
    rw [h1, card_union_of_disjoint h2, h3, card_sdiff_of_subset h4, card_adj hG v, card_adj (hams_sub hF) v,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  convert goal

theorem flip_flip {G F : SimpleGraph (Fin N)} (h : F ≤ G) : (Gᶜ ⊔ F)ᶜ ⊔ F = G := by
  rw [compl_sup, compl_compl, sup_comm, sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_eq_right.2 h]

theorem sum_Z_symm {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∑ G ∈ regs (2 * n + 1) (2 * j), (Z G : ℝ) = ∑ G ∈ regs (2 * n + 1) (2 * (n + 1 - j)), (Z G : ℝ) := by
  have key : ∀ i, ∑ G ∈ regs (2 * n + 1) (2 * i), (Z G : ℝ) =
      (((regs (2 * n + 1) (2 * i)) ×ˢ (hams (2 * n + 1))).filter fun p => p.2 ≤ p.1).card := by
    intro i
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun G _ => ?_
    unfold Z
    rw [card_filter]; push_cast; rfl
  rw [key, key]
  have e : n + 1 - (n + 1 - j) = j := by omega
  congr 1
  refine card_nbij' (fun p => (p.1ᶜ ⊔ p.2, p.2)) (fun p => (p.1ᶜ ⊔ p.2, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨G, F⟩ hp
    obtain ⟨hp, hle⟩ := mem_filter.1 hp
    obtain ⟨hG, hF⟩ := mem_product.1 hp
    exact mem_filter.2 ⟨mem_product.2 ⟨flip_mem hj hjn hG hF hle, hF⟩, le_sup_right⟩
  · rintro ⟨G, F⟩ hp
    obtain ⟨hp, hle⟩ := mem_filter.1 hp
    obtain ⟨hG, hF⟩ := mem_product.1 hp
    have := flip_mem (j := n + 1 - j) (by omega) (by omega) hG hF hle
    rw [e] at this
    exact mem_filter.2 ⟨mem_product.2 ⟨this, hF⟩, le_sup_right⟩
  · rintro ⟨G, F⟩ hp
    exact Prod.ext (flip_flip (mem_filter.1 hp).2) rfl
  · rintro ⟨G, F⟩ hp
    exact Prod.ext (flip_flip (mem_filter.1 hp).2) rfl

theorem card_regs_pos {j : ℕ} (hj : j ≤ n) : (0 : ℝ) < (regs (2 * n + 1) (2 * j)).card := by
  exact_mod_cast card_pos.2 (regs_nonempty hj)

/-- (3.2). -/
theorem zbar_step {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    zbar (2 * n + 1) j * (regs (2 * n + 1) (2 * j)).card =
      zbar (2 * n + 1) (n + 1 - j) * (regs (2 * n + 1) (2 * (j - 1))).card := by
  have hC : (regs (2 * n + 1) (2 * (j - 1))).card = (regs (2 * n + 1) (2 * (n + 1 - j))).card := by
    rw [card_regs_compl (by omega : 2 * (j - 1) ≤ 2 * n + 1 - 1)]
    congr 2
    omega
  rw [hC]
  unfold zbar Emu
  rw [div_mul_cancel₀ _ (card_regs_pos hjn).ne',
    div_mul_cancel₀ _ (card_regs_pos (by omega : n + 1 - j ≤ n)).ne']
  exact sum_Z_symm hj hjn

theorem Pz_mul_card : ∀ m, m ≤ n →
    Pz (2 * n + 1) m * (regs (2 * n + 1) (2 * m)).card = ∏ i ∈ Icc 1 m, zbar (2 * n + 1) (n + 1 - i) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [Pz, OneFactorizations.Entropy.regs_zero]
  | succ m ih =>
    intro hm
    have h := zbar_step (n := n) (j := m + 1) (by omega) hm
    rw [Nat.add_sub_cancel] at h
    rw [prod_Icc_succ_top (by omega), ← ih (by omega)]
    unfold Pz
    rw [prod_Icc_succ_top (by omega), mul_assoc, h]
    ring

theorem log_Pz (hm : 2 * m ≤ n + 1) (hmn : m ≤ n) :
    Real.log (Pz (2 * n + 1) n) =
      ∑ j ∈ Ioc (n - m) n, Real.log (zbar (2 * n + 1) j) + ∑ j ∈ Ioc m n, Real.log (zbar (2 * n + 1) j)
        - Real.log (regs (2 * n + 1) (2 * m)).card := by
  have hz : ∀ j, 1 ≤ j → j ≤ n → zbar (2 * n + 1) j ≠ 0 := fun j h1 h2 => (zbar_pos h1 h2).ne'
  have hM : ((regs (2 * n + 1) (2 * m)).card : ℝ) ≠ 0 := (card_regs_pos hmn).ne'
  have h1 := Pz_mul_card (n := n) m hmn
  have h2 : ∏ i ∈ Icc 1 m, zbar (2 * n + 1) (n + 1 - i) = ∏ j ∈ Ioc (n - m) n, zbar (2 * n + 1) j := by
    refine prod_nbij' (fun i => n + 1 - i) (fun j => n + 1 - j) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) (fun a _ => rfl)
    · simp only [mem_Icc, mem_Ioc] at ha ⊢; omega
    · simp only [mem_Icc, mem_Ioc] at ha ⊢; omega
    · simp only [coe_Icc, Set.mem_Icc, mem_Icc] at ha; omega
    · simp only [coe_Ioc, Set.mem_Ioc, mem_Ioc] at ha; omega
  have h3 : Pz (2 * n + 1) n = Pz (2 * n + 1) m * ∏ j ∈ Ioc m n, zbar (2 * n + 1) j := by
    have hu : ∀ m, Icc 1 m = Ioc 0 m := fun m => by
      ext x; simp only [mem_Icc, mem_Ioc]; omega
    unfold Pz
    rw [hu, hu]
    exact (prod_Ioc_consecutive _ (by omega) hmn).symm
  have hz1 : ∀ j ∈ Ioc m n, zbar (2 * n + 1) j ≠ 0 := fun j hj => by
    rw [mem_Ioc] at hj; exact hz j (by omega) hj.2
  have hz2 : ∀ j ∈ Ioc (n - m) n, zbar (2 * n + 1) j ≠ 0 := fun j hj => by
    rw [mem_Ioc] at hj; exact hz j (by omega) hj.2
  have hP : Pz (2 * n + 1) m ≠ 0 := (Pz_pos hmn).ne'
  have h4 : Real.log (Pz (2 * n + 1) m) =
      (∑ j ∈ Ioc (n - m) n, Real.log (zbar (2 * n + 1) j)) - Real.log (regs (2 * n + 1) (2 * m)).card := by
    have := congrArg Real.log h1
    rw [h2, Real.log_mul hP hM, Real.log_prod hz2] at this
    linarith
  rw [h3, Real.log_mul hP (prod_ne_zero_iff.2 hz1), Real.log_prod hz1, h4]
  ring

/-! ## Sums over `a < j ≤ n` -/

theorem sum_log_Ioc {a : ℕ} (h : a ≤ n) :
    ∑ j ∈ Ioc a n, Real.log j = Real.log n.factorial - Real.log a.factorial := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp), ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring

/-- `∑_{a < j ≤ n} 1/j²`. -/
def Sq (a n : ℕ) : ℝ := ∑ j ∈ Ioc a n, 1 / (j : ℝ) ^ 2

theorem Sq_bounds {a : ℕ} (ha : 1 ≤ a) (h : a ≤ n) :
    1 / ((a : ℝ) + 1) - 1 / ((n : ℝ) + 1) ≤ Sq a n ∧ Sq a n ≤ 1 / (a : ℝ) - 1 / n := by
  unfold Sq
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast ha.trans h
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp)]
    push_cast
    have e1 : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e2 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    constructor <;> linarith [ih.1, ih.2]

/-! ## Limits -/

theorem tendsto_half : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩

theorem tendsto_half' : Tendsto (fun n : ℕ => n - n / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩

theorem tendsto_div_half : Tendsto (fun n : ℕ => (n : ℝ) / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_half
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (2 : ℝ)))
    (by simpa using h.const_add 2) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : 1 ≤ n / 2 := by omega
    have h2 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  · rw [le_div_iff₀ (by linarith)]
    exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  · rw [div_le_iff₀ (by linarith), add_mul, inv_mul_cancel₀ (by linarith)]
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)

theorem tendsto_div_half' : Tendsto (fun n : ℕ => (n : ℝ) / ((n - n / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n - n / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_half'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.const_sub 2)
    (tendsto_const_nhds (x := (2 : ℝ))) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : 1 ≤ n - n / 2 := by omega
    have h2 : (1 : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  · rw [le_div_iff₀ (by linarith), sub_mul, inv_mul_cancel₀ (by linarith), sub_le_iff_le_add]
    exact_mod_cast (by omega : 2 * (n - n / 2) ≤ n + 1)
  · rw [div_le_iff₀ (by linarith)]
    exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))

/-- `n ∑_{a_n < j ≤ n} 1/j² → 1` when `n / a_n → 2`. -/
theorem tendsto_mul_Sq {a : ℕ → ℕ} (h1 : ∀ᶠ n in atTop, 1 ≤ a n) (h2 : ∀ n, a n ≤ n)
    (h : Tendsto (fun n : ℕ => (n : ℝ) / (a n : ℝ)) atTop (𝓝 2)) :
    Tendsto (fun n : ℕ => (n : ℝ) * Sq (a n) n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- `n / (a + 1) → 2` and `n / (n + 1) → 1`
  have l1 : Tendsto (fun n : ℕ => (n : ℝ) / ((a n : ℝ) + 1)) atTop (𝓝 2) := by
    have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) / (a n : ℝ))⁻¹⁻¹ + 1 / (n : ℝ)) atTop (𝓝 (1 / 2 + 0)) := by
      refine Tendsto.add ?_ hinv
      simp only [inv_inv]
      exact tendsto_const_nhds.div h two_ne_zero
    have h4 := h3.inv₀ (by norm_num)
    rw [show ((1 : ℝ) / 2 + 0)⁻¹ = 2 by norm_num] at h4
    refine h4.congr' ?_
    filter_upwards [h1, eventually_ge_atTop 1] with n ha hn
    have : (0 : ℝ) < a n := by exact_mod_cast ha
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have l2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have lo := l1.sub l2
  have hi := h.sub_const 1
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [h1, eventually_ge_atTop 1] with n ha hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := Sq_bounds ha (h2 n)
  · have := mul_le_mul_of_nonneg_left hb.1 hn'.le
    refine le_trans (le_of_eq ?_) this
    ring
  · have := mul_le_mul_of_nonneg_left hb.2 hn'.le
    refine le_trans this (le_of_eq ?_)
    field_simp

/-- The correction term of the dense expansion, summed: it tends to `1/12`. -/
def corr (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 * (Sq (n - n / 2) n + Sq (n / 2) n) - n) / (6 * (2 * n + 1))

theorem tendsto_two_mul_add_one_div : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / n) atTop (𝓝 2) := by
  have : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / n) atTop (𝓝 (2 + 0)) :=
    tendsto_one_div_atTop_nhds_zero_nat.const_add 2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_corr : Tendsto corr atTop (𝓝 (1 / 12)) := by
  have h1 := tendsto_mul_Sq (a := fun n => n - n / 2)
    ((eventually_ge_atTop 2).mono fun n hn => by omega) (fun n => by omega) tendsto_div_half'
  have h2 := tendsto_mul_Sq (a := fun n => n / 2)
    ((eventually_ge_atTop 2).mono fun n hn => by omega) (fun n => by omega) tendsto_div_half
  have h := ((h1.add h2).sub_const 1).div (tendsto_two_mul_add_one_div.const_mul 6) (by norm_num)
  rw [show ((1 : ℝ) + 1 - 1) / (6 * 2) = 1 / 12 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  unfold corr
  simp only [Pi.div_apply]
  field_simp

/-- The Stirling remainders: `N (R(n) - R(m) - R(m') - R(2n) + R(2m) + R(2m')) → -1/4`, `m = ⌊n/2⌋`, `m' = n - m`. -/
def stirPart (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 1) * (stirR n - stirR (n / 2) - stirR (n - n / 2) - stirR (2 * n) + stirR (2 * (n / 2)) +
    stirR (2 * (n - n / 2)))

theorem tendsto_stirPart : Tendsto stirPart atTop (𝓝 (-(1 / 4))) := by
  have key : ∀ (a : ℕ → ℕ) (c : ℝ), Tendsto a atTop atTop →
      Tendsto (fun n : ℕ => (n : ℝ) / (a n : ℝ)) atTop (𝓝 c) →
      Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * stirR (a n)) atTop (𝓝 (2 * c * (1 / 12))) := by
    intro a c ha hc
    have h := (tendsto_two_mul_add_one_div.mul hc).mul (OneFactorizations.MiddleDegree.tendsto_mul_stirR.comp ha)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1, ha.eventually_ge_atTop 1] with n hn han
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (a n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  have two : ∀ (a : ℕ → ℕ) (c : ℝ), Tendsto (fun n : ℕ => (n : ℝ) / (a n : ℝ)) atTop (𝓝 c) →
      Tendsto (fun n : ℕ => (n : ℝ) / ((2 * a n : ℕ) : ℝ)) atTop (𝓝 (c / 2)) := by
    intro a c hc
    refine (hc.div_const 2).congr fun n => ?_
    push_cast
    rw [div_div, mul_comm (2 : ℝ)]
  have dbl : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (fun n => 2 * a n) atTop atTop := fun a ha =>
    tendsto_atTop_mono (fun n => by omega) ha
  have self : Tendsto (fun n : ℕ => (n : ℝ) / ((id n : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    exact (div_self this).symm
  have h := ((((key id 1 tendsto_id self).sub (key _ 2 tendsto_half tendsto_div_half)).sub
    (key _ 2 tendsto_half' tendsto_div_half')).sub (key _ _ (dbl _ tendsto_id) (two _ _ self))).add
      (key _ _ (dbl _ tendsto_half) (two _ _ tendsto_div_half)) |>.add
      (key _ _ (dbl _ tendsto_half') (two _ _ tendsto_div_half'))
  have e : (2 * 1 * (1 / 12) - 2 * 2 * (1 / 12) - 2 * 2 * (1 / 12) - 2 * (1 / 2) * (1 / 12) +
    2 * (2 / 2) * (1 / 12) + 2 * (2 / 2) * (1 / 12) : ℝ) = -(1 / 4) := by norm_num
  rw [e] at h
  refine h.congr fun n => ?_
  unfold stirPart
  simp only [id]
  ring

/-! ## The exact identity -/

/-- The model for `log z_{2j}` at the dense degrees. -/
def tj (n j : ℕ) : ℝ :=
  Real.log (hams (2 * n + 1)).card + (2 * n + 1) * (Real.log j - Real.log n) +
    ((n : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2) - 1) / (6 * (2 * n + 1))

/-- The error of the model. -/
def ej (n j : ℕ) : ℝ := Real.log (zbar (2 * n + 1) j) - tj n j

def Eterm (n : ℕ) : ℝ := ∑ j ∈ Ioc (n - n / 2) n, ej n j + ∑ j ∈ Ioc (n / 2) n, ej n j

/-- The formula of `MiddleCount`. -/
def midFormula (n : ℕ) : ℝ :=
  √2 * Real.exp (1 / 4) *
    ((midDeg n / (2 * n) : ℝ) ^ (midDeg n / (2 * n) : ℝ) *
      (1 - midDeg n / (2 * n) : ℝ) ^ (1 - midDeg n / (2 * n) : ℝ)) ^ (n * (2 * n + 1)) *
    ((2 * n).choose (midDeg n) : ℝ) ^ (2 * n + 1)

theorem card_twoFactors_pos (hn : 0 < n) : (0 : ℝ) < (hams (2 * n + 1)).card := by
  exact_mod_cast card_pos.2 (hams_nonempty hn)

theorem tendsto_Eterm (hD : DenseExpansion) : Tendsto Eterm atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hD (ε / 2) (by positivity), eventually_ge_atTop 1] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ∀ a, n ≤ 2 * a + 1 → ∀ j ∈ Ioc a n, |ej n j| ≤ ε / 2 / (2 * n + 1) := by
    intro a ha j hj
    rw [mem_Ioc] at hj
    have h1 := h j (by omega) hj.2
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hA := card_twoFactors_pos hn
    have hp0 : (0 : ℝ) < pdens n j := by unfold pdens; positivity
    dsimp only at h1
    have hk : 2 * ((1 - pdens n j) / pdens n j) + ((1 - pdens n j) / pdens n j) ^ 2 =
        (n : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2) - 1 := by
      unfold pdens; field_simp; ring
    have hN : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
    rw [hk, Real.log_mul hA.ne' (pow_ne_zero _ hp0.ne'), Real.log_pow, hN] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold ej tj pdens
    rw [Real.log_div hj0.ne' (by positivity)]
  have hs : ∀ a, n ≤ 2 * a + 1 → |∑ j ∈ Ioc a n, ej n j| ≤ (n - a : ℕ) * (ε / 2 / (2 * n + 1)) := by
    intro a ha
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (hb a ha)).trans (le_of_eq ?_))
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h1 := hs (n - n / 2) (by omega)
  have h2 := hs (n / 2) (by omega)
  have h3 : ((n - (n - n / 2) : ℕ) : ℝ) * (ε / 2 / (2 * n + 1)) + ((n - n / 2 : ℕ) : ℝ) * (ε / 2 / (2 * n + 1)) =
      n * (ε / 2 / (2 * n + 1)) := by
    rw [← add_mul]
    congr 1
    exact_mod_cast (by omega : n - (n - n / 2) + (n - n / 2) = n)
  have h4 : (n : ℝ) * (ε / 2 / (2 * n + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, sub_zero]
  unfold Eterm
  exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add h1 h2)) (by rw [h3]; exact h4)

theorem sum_tj {a : ℕ} (h : a ≤ n) :
    ∑ j ∈ Ioc a n, tj n j = ((n : ℝ) - a) * Real.log (hams (2 * n + 1)).card +
      (2 * n + 1) * (Real.log n.factorial - Real.log a.factorial - ((n : ℝ) - a) * Real.log n) +
      ((n : ℝ) ^ 2 * Sq a n - ((n : ℝ) - a)) / (6 * (2 * n + 1)) := by
  have hc : ((Ioc a n).card : ℝ) = (n : ℝ) - a := by rw [Nat.card_Ioc, Nat.cast_sub h]
  unfold tj Sq
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hc, ← mul_sum, sum_sub_distrib,
    sum_log_Ioc h, sum_const, nsmul_eq_mul, hc, ← sum_div, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, hc, mul_one]

theorem log_factorial_eq {k : ℕ} (hk : 1 ≤ k) : Real.log k.factorial =
    stirR k + (k * Real.log k - k + (Real.log (2 * Real.pi) + Real.log k) / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold OneFactorizations.Entropy.stirR
  rw [Real.log_mul (by positivity) hk'.ne']
  ring

theorem log_ratio (hcount : HamCount) (hn : 2 ≤ n) :
    Real.log (Pz (2 * n + 1) n / mainTerm n) =
      stirPart n + 1 / 4 + (corr n - 1 / 12) + Eterm n -
        Real.log ((regs (2 * n + 1) (midDeg n)).card / midFormula n) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨x, hx⟩ : ∃ x, x = n / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = n - n / 2 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hxy : n = x + y := by omega
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx1
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy1
  have hxyR : (n : ℝ) = x + y := by exact_mod_cast hxy
  have hfac : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k => by exact_mod_cast Nat.factorial_pos k
  have hM := card_twoFactors_pos hn0
  have hR : (0 : ℝ) < (regs (2 * n + 1) (2 * x)).card := card_regs_pos (by omega)
  have hmid : midDeg n = 2 * x := by unfold midDeg; rw [hx]
  have hq : ((2 * x : ℕ) : ℝ) / (2 * n) = x / n := by push_cast; field_simp
  have hq' : 1 - (x : ℝ) / n = y / n := by rw [hxyR]; field_simp; ring
  have hch : (0 : ℝ) < ((2 * n).choose (2 * x) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * x ≤ 2 * n)
  -- the enumeration of the regular graphs
  have hF : Real.log (midFormula n) = Real.log 2 / 2 + 1 / 4 +
      n * (2 * n + 1) * (x / n * (Real.log x - Real.log n) + y / n * (Real.log y - Real.log n)) +
      (2 * n + 1) * (Real.log (2 * n).factorial - Real.log (2 * x).factorial - Real.log (2 * y).factorial) := by
    have lch : Real.log ((2 * n).choose (2 * x) : ℝ) =
        Real.log (2 * n).factorial - Real.log (2 * x).factorial - Real.log (2 * y).factorial := by
      rw [Nat.cast_choose ℝ (by omega : 2 * x ≤ 2 * n), show 2 * n - 2 * x = 2 * y by omega,
        Real.log_div (hfac _).ne' (mul_ne_zero (hfac _).ne' (hfac _).ne'),
        Real.log_mul (hfac _).ne' (hfac _).ne']
      ring
    have h1 : (0 : ℝ) < x / n := by positivity
    have h2 : (0 : ℝ) < y / n := by positivity
    have p1 := Real.rpow_pos_of_pos h1 (x / n)
    have p2 := Real.rpow_pos_of_pos h2 (y / n)
    have hs : (0 : ℝ) < √2 := by positivity
    unfold midFormula
    rw [hmid, hq, hq', Real.log_mul (mul_pos (mul_pos hs (Real.exp_pos _)) (pow_pos (mul_pos p1 p2) _)).ne'
      (pow_pos hch _).ne', Real.log_mul (mul_pos hs (Real.exp_pos _)).ne' (pow_pos (mul_pos p1 p2) _).ne',
      Real.log_mul hs.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_sqrt (by norm_num), Real.log_pow,
      Real.log_pow, Real.log_mul p1.ne' p2.ne', Real.log_rpow h1, Real.log_rpow h2,
      Real.log_div hx'.ne' hn'.ne', Real.log_div hy'.ne' hn'.ne', lch]
    push_cast
    ring
  have hFpos : 0 < midFormula n := by
    unfold midFormula
    rw [hmid, hq, hq']
    positivity
  -- the main term
  have hmain : Real.log (mainTerm n) = -(5 / 12) + n * (Real.log 2 + Real.log (hams (2 * n + 1)).card) +
      (2 * n + 1) * (Real.log n.factorial - n * Real.log n) := by
    have hc : ((2 * n).factorial : ℝ) = 2 * ((hams (2 * n + 1)).card : ℝ) := by
      have := hcount (2 * n + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this.symm
    unfold mainTerm
    rw [hc]
    have h1 : ((n.factorial : ℝ) / (n : ℝ) ^ n) ≠ 0 := (div_pos (hfac _) (pow_pos hn' _)).ne'
    have h2 : (2 * ((hams (2 * n + 1)).card : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hM.ne'
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ h2)) (pow_ne_zero _ h1),
      Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ h2), Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_mul two_ne_zero hM.ne', Real.log_div (hfac _).ne' (pow_ne_zero _ hn'.ne'), Real.log_pow]
    push_cast
    ring
  -- the product
  have hsum : ∀ a, ∑ j ∈ Ioc a n, Real.log (zbar (2 * n + 1) j) =
      ∑ j ∈ Ioc a n, tj n j + ∑ j ∈ Ioc a n, ej n j := by
    intro a
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold ej; ring
  have hP := log_Pz (n := n) (m := x) (by omega) (by omega)
  rw [show n - x = y by omega, hsum, hsum, sum_tj (by omega : y ≤ n), sum_tj (by omega : x ≤ n)] at hP
  have two : ∀ k : ℕ, 1 ≤ k → Real.log ((2 * k : ℕ) : ℝ) = Real.log 2 + Real.log k := fun k hk => by
    push_cast
    exact Real.log_mul two_ne_zero (by positivity)
  rw [Real.log_div (Pz_pos le_rfl).ne' (mainTerm_pos hn0).ne', hP, hmain, hmid,
    Real.log_div hR.ne' hFpos.ne', hF]
  unfold Eterm stirPart corr
  rw [← hy, ← hx, log_factorial_eq hx1, log_factorial_eq hy1, log_factorial_eq (by omega : 1 ≤ n),
    log_factorial_eq (by omega : 1 ≤ 2 * x), log_factorial_eq (by omega : 1 ≤ 2 * y),
    log_factorial_eq (by omega : 1 ≤ 2 * n), two x hx1, two y hy1, two n (by omega)]
  have hN : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  generalize Real.log (n : ℝ) = ln
  generalize Real.log (x : ℝ) = lx
  generalize Real.log (y : ℝ) = ly
  generalize Real.log ((hams (2 * n + 1)).card : ℝ) = lM
  generalize Real.log ((regs (2 * n + 1) (2 * x)).card : ℝ) = lR
  generalize Sq x n = s1
  generalize Sq y n = s2
  rw [hxyR] at hN hn' ⊢
  field_simp
  ring

/-- **The step `StepProduct`, proved**: the dense expansion and the enumeration at the middle degree give
`P_{2n} ∼ e^(-5/12) ((2n)!)^n (n!/n^n)^(2n+1)`. -/
theorem stepProduct : StepProduct := by
  intro hcount hD hM
  have hdl : Tendsto (fun n => Real.log ((regs (2 * n + 1) (midDeg n)).card / midFormula n)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hM
    rw [Real.log_one] at this
    exact this
  have h := (((tendsto_stirPart.add_const (1 / 4)).add (tendsto_corr.sub_const (1 / 12))).add
    (tendsto_Eterm hD)).sub hdl
  rw [show (-(1 / 4) + 1 / 4 + (1 / 12 - 1 / 12) + 0 - 0 : ℝ) = 0 by norm_num] at h
  have he := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp]
  rw [← log_ratio hcount hn]
  exact Real.exp_log (div_pos (Pz_pos le_rfl) (mainTerm_pos (by omega)))

end

end HamiltonDecompositions
