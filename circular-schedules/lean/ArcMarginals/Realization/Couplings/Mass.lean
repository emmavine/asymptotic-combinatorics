module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Toolbox.Circuits.Final

@[expose] public section

/-!
# Two-sided mass of the circuits through one step
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Realization.Couplings

open Finset Matrix Toolbox Toolbox.Circuits

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {A : Matrix ρ ρ ℝ} {L J : ℕ} {z η₁ η₂ : ℝ}

/-- The global error parameter. -/
noncomputable def errE (J L : ℕ) (η₁ η₂ m : ℝ) : ℝ :=
  ((J : ℝ) + 1) ^ 2 * η₁ + (2 * (L : ℝ) + 1) ^ 2 * η₂ + 9 * (L : ℝ) ^ 2 / m

noncomputable def massUp (L : ℕ) (z e δ τ : ℝ) : ℝ :=
  (1 + e) * ((1 + δ) * (z ^ (L - 1) - z ^ (⌈(2 + τ) * (L : ℝ)⌉₊ + 1)) + 3 * e / τ)

noncomputable def massLo (L : ℕ) (z e δ τ : ℝ) : ℝ :=
  Real.exp (-e) * z * ((1 - δ - 3 * e) * (z ^ (L + ⌈τ * (L : ℝ)⌉₊) - z ^ (2 * L)) - 3 * e / τ)

lemma cauchy_le (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (N : ℕ) :
    ∑ n ∈ range N, ∑ j ∈ range n, a j * b (n - j) ≤ (∑ j ∈ range N, a j) * ∑ k ∈ range N, b k := by
  rw [sum_mul_sum, ← sum_product', sum_sigma']
  have inj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)) ((range N).sigma fun n => range n) := by
    rintro ⟨n, j⟩ h ⟨n', j'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl : n = n' := by omega
    rfl
  have img : ((range N).sigma fun n => range n).image (fun x => (x.2, x.1 - x.2)) ⊆
      range N ×ˢ range N := by
    intro p hp
    obtain ⟨⟨n, j⟩, h, rfl⟩ := mem_image.1 hp
    simp only [mem_sigma, mem_range] at h
    simp only [mem_product, mem_range]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg img fun p _ _ => mul_nonneg (ha _) (hb _))
  rw [sum_image inj]

lemma sum_coe_geom_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    ∑ j ∈ range N, (j : ℝ) * z ^ j ≤ ((1 - z)⁻¹) ^ 2 := by
  have h : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one h
  refine (sum_le_hasSum _ (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)) hs).trans ?_
  rw [inv_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) hz1.le

/-- The hypotheses of this file: the data of `Circuits/` and mixing with relative error `δ`. -/
structure Sharp (A : Matrix ρ ρ ℝ) (L : ℕ) (z : ℝ) (J : ℕ) (η₁ η₂ δ : ℝ) : Prop extends
    Data A L z J η₁ η₂ where
  smix : ∀ t, L ≤ 4 * t → ∀ x y, (1 - δ) / (Fintype.card ρ : ℝ) ≤ (A ^ t) x y ∧
    (A ^ t) x y ≤ (1 + δ) / (Fintype.card ρ : ℝ)

variable {δ : ℝ}

lemma errE_nonneg (D : Sharp A L z J η₁ η₂ δ) : 0 ≤ errE J L η₁ η₂ (Fintype.card ρ) := by
  unfold errE
  have := D.eta1
  have := D.eta2
  positivity

/-- Weighted sum of the entries of the powers. -/
lemma weighted_le (D : Sharp A L z J η₁ η₂ δ) (f : ℕ → ℝ) (hf0 : ∀ j, 0 ≤ f j)
    (hf : ∀ j, 1 ≤ j → f j ≤ Mb J η₁ η₂ j + 3 / 2 / (Fintype.card ρ : ℝ)) (N : ℕ) :
    ∑ j ∈ range N, (j : ℝ) * z ^ j * f j ≤ errE J L η₁ η₂ (Fintype.card ρ) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have h1 := D.eta1
  have h2 := D.eta2
  have pt : ∀ j ∈ range N, (j : ℝ) * z ^ j * f j ≤
      (if j ∈ range J then (J : ℝ) * η₁ else 0) + (η₂ + 3 / 2 / m) * ((j : ℝ) * z ^ j) := by
    intro j _
    have hjz : 0 ≤ (j : ℝ) * z ^ j := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)
    have h3 : 0 ≤ 3 / 2 / m := by positivity
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      split_ifs <;> positivity
    refine (mul_le_mul_of_nonneg_left (hf j h0) hjz).trans ?_
    unfold Mb
    rw [if_neg (by omega : j ≠ 0)]
    split_ifs with hJ hr hr
    · have : (j : ℝ) * z ^ j * η₁ ≤ J * η₁ := by
        refine mul_le_mul_of_nonneg_right ?_ h1
        refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hz0 hz1.le)).trans ?_
        exact_mod_cast hJ.le
      have h4 : 0 ≤ η₂ * ((j : ℝ) * z ^ j) := mul_nonneg h2 hjz
      nlinarith
    · exact absurd (mem_range.2 hJ) hr
    · exact absurd (mem_range.1 hr) hJ
    · rw [zero_add]; exact le_of_eq (by ring)
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, ← mul_sum]
  have h3 : ((range N ∩ range J).card : ℝ) * ((J : ℝ) * η₁) ≤ ((J : ℝ) + 1) ^ 2 * η₁ := by
    have : ((range N ∩ range J).card : ℝ) ≤ J := by
      exact_mod_cast (card_le_card inter_subset_right).trans_eq (card_range J)
    refine (mul_le_mul_of_nonneg_right this (mul_nonneg (Nat.cast_nonneg _) h1)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) J]) h1
  have h4 : (η₂ + 3 / 2 / m) * ∑ j ∈ range N, (j : ℝ) * z ^ j ≤
      (2 * (L : ℝ) + 1) ^ 2 * η₂ + 9 * (L : ℝ) ^ 2 / m := by
    have h5 := sum_coe_geom_le hz0 hz1 N
    rw [hzi] at h5
    refine (mul_le_mul_of_nonneg_left h5 (add_nonneg h2 (by positivity))).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) L]) h2
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (L : ℝ)]) hm0
  unfold errE
  linarith

/-- **Expected erased length**, summed over the walks of at least `L/2` steps. -/
lemma phi_sum_le (D : Sharp A L z J η₁ η₂ δ) (hδ1 : δ ≤ 1 / 2) (S : Finset ρ) (u r : ρ) (n₀ N : ℕ)
    (hn₀ : L ≤ 2 * n₀) :
    ∑ n ∈ Ico n₀ N, z ^ n * phi A S u r n ≤
      3 * errE J L η₁ η₂ (Fintype.card ρ) * (L : ℝ) ^ 2 / (Fintype.card ρ : ℝ) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  set e := errE J L η₁ η₂ m with he
  have he0 : 0 ≤ e := errE_nonneg D
  set κ : ℝ := 3 / 2 / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hp : ∀ n x y, 0 ≤ (A ^ n) x y := fun n x y => pow_nonneg' D.dbl.nonneg n x y
  have hmixu : ∀ t, L ≤ 4 * t → ∀ x y, (A ^ t) x y ≤ κ := fun t ht x y =>
    (D.smix t ht x y).2.trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
  set M : ℕ → ℝ := fun j => if L ≤ 4 * j then κ else Mb J η₁ η₂ j with hM
  have hMb := D.toData.Mb_nonneg
  have hM0 : ∀ j, 0 ≤ M j := fun j => by
    simp only [hM]; split_ifs <;> [exact hκ0; exact hMb j]
  set a : ℕ → ℝ := fun j => (j : ℝ) * z ^ j * M j with ha
  set b : ℕ → ℝ := fun j => (j : ℝ) * z ^ j with hb
  set c : ℕ → ℝ := fun j => (j : ℝ) * z ^ j * (A ^ j) r u with hc
  have hjz : ∀ j : ℕ, 0 ≤ (j : ℝ) * z ^ j := fun j => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)
  have ha0 : ∀ j, 0 ≤ a j := fun j => mul_nonneg (hjz j) (hM0 j)
  have hb0 : ∀ j, 0 ≤ b j := hjz
  have hc0 : ∀ j, 0 ≤ c j := fun j => mul_nonneg (hjz j) (hp _ _ _)
  have hsa : ∑ j ∈ range N, a j ≤ e := by
    refine weighted_le D M hM0 (fun j _ => ?_) N
    simp only [hM]
    split_ifs
    · exact le_add_of_nonneg_left (hMb j)
    · exact le_add_of_nonneg_right hκ0
  have hsc : ∑ j ∈ range N, c j ≤ e := by
    refine weighted_le D (fun j => (A ^ j) r u) (fun j => hp _ _ _) (fun j hj => ?_) N
    exact (D.toData.le_Mb hj r u).trans (le_add_of_nonneg_right hκ0)
  have hsb : ∑ j ∈ range N, b j ≤ (L : ℝ) ^ 2 := by
    rw [← hzi]; exact sum_coe_geom_le hz0 hz1 N
  have pt : ∀ n ∈ Ico n₀ N, z ^ n * phi A S u r n ≤
      κ * ∑ j ∈ range n, a j * b (n - j) + κ * ∑ j ∈ range n, b j * c (n - j) := by
    intro n hn
    have hn0 := (mem_Ico.1 hn).1
    have h1 := phi_le hA S u r n M (fun j hj1 _ w => by
      simp only [hM]
      split_ifs with h
      · exact hmixu j h w w
      · exact D.toData.le_Mb hj1 w w) hM0
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hz0 _)).trans ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hjn := mem_range.1 hj
    have hz : z ^ n = z ^ j * z ^ (n - j) := by rw [← pow_add]; congr 1; omega
    have e1 : z ^ n * (((n - j : ℕ) : ℝ) * ((j : ℝ) * M j * (A ^ (n - j)) r u)) =
        a j * (b (n - j) * (A ^ (n - j)) r u) := by
      rw [hz]; simp only [ha, hb]; ring
    rw [e1]
    have h2 : 0 ≤ κ * (a j * b (n - j)) := mul_nonneg hκ0 (mul_nonneg (ha0 _) (hb0 _))
    have h3 : 0 ≤ κ * (b j * c (n - j)) := mul_nonneg hκ0 (mul_nonneg (hb0 _) (hc0 _))
    by_cases h : 2 * j ≤ n
    · refine le_add_of_le_of_nonneg ?_ h3
      rw [show κ * (a j * b (n - j)) = a j * (b (n - j) * κ) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmixu _ (by omega) r u) (hb0 _)) (ha0 _)
    · refine le_add_of_nonneg_of_le h2 ?_
      have hMj : M j = κ := by simp only [hM]; rw [if_pos (by omega)]
      refine le_of_eq ?_
      simp only [ha, hb, hc, hMj]; ring
  have hsub : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → ∑ n ∈ Ico n₀ N, f n ≤ ∑ n ∈ range N, f n := fun f hf =>
    sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.2 (mem_Ico.1 hn).2) fun n _ _ => hf n
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := (hsub _ fun n => sum_nonneg fun j _ => mul_nonneg (ha0 j) (hb0 _)).trans
    ((cauchy_le a b ha0 hb0 N).trans (mul_le_mul hsa hsb (sum_nonneg fun j _ => hb0 j) he0))
  have h2 := (hsub _ fun n => sum_nonneg fun j _ => mul_nonneg (hb0 j) (hc0 _)).trans
    ((cauchy_le b c hb0 hc0 N).trans
      (mul_le_mul hsb hsc (sum_nonneg fun j _ => hc0 j) (sq_nonneg _)))
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hκ0) (mul_le_mul_of_nonneg_left h2 hκ0)).trans_eq ?_
  simp only [hκ]; ring

/-- The paths that give circuits of admissible length through `u → r`. -/
def goodP (L : ℕ) (u r : ρ) : Finset (List ρ) :=
  (paths (univ.erase u) r).filter fun cr => L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1

lemma sum_gen_eq (D : Sharp A L z J η₁ η₂ δ) {u r : ρ} (hur : r ≠ u) :
    Summable (fun n => z ^ n * ∑ cr ∈ goodP L u r, term A u (univ.erase u) n cr) ∧
    ∑ cr ∈ goodP L u r, gen A u z cr (univ.erase u) =
      ∑' n, z ^ n * ∑ cr ∈ goodP L u r, term A u (univ.erase u) n cr := by
  obtain ⟨hz2, hz1, -⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hr : r ∈ univ.erase u := mem_erase.2 ⟨hur, mem_univ _⟩
  have hm : ∀ c ∈ goodP L u r, c ∈ paths (univ.erase u) r := fun c hc => (mem_filter.1 hc).1
  have h := fun c hc => gen_eq_tsum_term hA u hz0 hz1 hr (hm c hc)
  simp only [mul_sum]
  refine ⟨summable_sum fun c hc => (h c hc).1, ?_⟩
  rw [sum_congr rfl fun c hc => (h c hc).2, ← Summable.tsum_finsetSum fun c hc => (h c hc).1]

lemma term_nonneg (h : Sub A) (u : ρ) (S : Finset ρ) (n : ℕ) (c : List ρ) : 0 ≤ term A u S n c := by
  unfold term
  split_ifs <;> [exact coef_nonneg h _ _ _ _; exact le_rfl]

lemma eterm_nonneg (h : Sub A) (u : ρ) (S : Finset ρ) (n : ℕ) (c : List ρ) : 0 ≤ eterm A u S n c := by
  unfold eterm
  split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (coef_nonneg h _ _ _ _); exact le_rfl]

/-- Paths that are much shorter than the walk carry little weight. -/
lemma sum_short_le (h : Sub A) {u r : ρ} {S : Finset ρ} (hr : r ∈ S) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (F : Finset (List ρ)) (hF : F ⊆ paths S r) (hlen : ∀ c ∈ F, c.length ≤ n → t ≤ ((n - c.length : ℕ) : ℝ)) :
    ∑ c ∈ F, term A u S n c ≤ phi A S u r n / t := by
  rw [le_div_iff₀ ht, sum_mul]
  refine le_trans (sum_le_sum (g := fun c => eterm A u S n c) fun c hc => ?_)
    ((sum_le_sum_of_subset_of_nonneg hF fun c _ _ => eterm_nonneg h _ _ _ _).trans
      (sum_eterm_le h u S r hr n))
  unfold term eterm
  split_ifs with hl
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hlen c hc hl) (coef_nonneg h _ _ _ _)
  · rw [zero_mul]

lemma sum_geom_Ico {z : ℝ} {L : ℕ} (hz1 : z < 1) (hzi : (1 - z)⁻¹ = L) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, z ^ n = L * (z ^ a - z ^ b) := by
  have h : (1 - z) ≠ 0 := by linarith
  have h1 := geom_sum_Ico_mul_neg z hab
  rw [← hzi, ← h1, mul_comm _ (1 - z), ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- **Upper bound for the generating function of the good paths.** -/
lemma gen_upper (D : Sharp A L z J η₁ η₂ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) {u r : ρ}
    (hur : r ≠ u) {τ : ℝ} (hτ : 0 < τ) :
    ∑ cr ∈ goodP L u r, gen A u z cr (univ.erase u) ≤
      (L : ℝ) / (Fintype.card ρ : ℝ) * ((1 + δ) * (z ^ (L - 1) - z ^ (⌈(2 + τ) * (L : ℝ)⌉₊ + 1)) +
        3 * errE J L η₁ η₂ (Fintype.card ρ) / τ) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hL := D.L100
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  set e := errE J L η₁ η₂ m with he
  have he0 : 0 ≤ e := errE_nonneg D
  set S := univ.erase u with hS
  have hr : r ∈ S := mem_erase.2 ⟨hur, mem_univ _⟩
  set M := ⌈(2 + τ) * (L : ℝ)⌉₊ with hMd
  have hML : (2 + τ) * (L : ℝ) ≤ M := Nat.le_ceil _
  have h2LM : 2 * L ≤ M := by
    have : (2 : ℝ) * L ≤ M := le_trans (by nlinarith) hML
    exact_mod_cast this
  set H : ℕ → ℝ := fun n => ∑ cr ∈ goodP L u r, term A u S n cr with hH
  have hphi : ∀ n, 0 ≤ phi A S u r n := fun n =>
    sum_nonneg fun i _ => sum_nonneg fun w _ =>
      mul_nonneg (pow_nonneg' (hA.res S).nonneg _ _ _) (beta_nonneg hA _ _ _)
  have hPsub : goodP L u r ⊆ paths S r := filter_subset _ _
  -- pointwise bound
  have pt : ∀ n, z ^ n * H n ≤
      (if n ∈ Ico (L - 1) (M + 1) then (1 + δ) / m * z ^ n else 0) +
      (if n ∈ Ico (M + 1) (max n (M + 1) + 1) then z ^ n * phi A S u r n / (τ * L) else 0) := by
    intro n
    have hzn : 0 ≤ z ^ n := pow_nonneg hz0 _
    have hsecond : 0 ≤ z ^ n * phi A S u r n / (τ * L) :=
      div_nonneg (mul_nonneg hzn (hphi n)) (by positivity)
    by_cases h1 : n < L - 1
    · have : H n = 0 := by
        refine sum_eq_zero fun c hc => ?_
        have := (mem_filter.1 hc).2.1
        rw [term, if_neg (by omega)]
      rw [this, mul_zero]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> first
        | exact le_rfl
        | exact mul_nonneg (div_nonneg (by linarith) hm0.le) hzn
        | exact hsecond
    by_cases h2 : n < M + 1
    · rw [if_pos (mem_Ico.2 ⟨by omega, h2⟩), if_neg (fun h => by have := (mem_Ico.1 h).1; omega),
        add_zero, mul_comm ((1 + δ) / m)]
      refine mul_le_mul_of_nonneg_left ?_ hzn
      refine (sum_le_sum_of_subset_of_nonneg hPsub fun c _ _ => term_nonneg hA _ _ _ _).trans ?_
      rw [sum_term u S r hr]
      exact (hit_le hA _ u r (by omega)).trans (D.smix n (by omega) r u).2
    · have hn : n ∈ Ico (M + 1) (max n (M + 1) + 1) :=
        mem_Ico.2 ⟨by omega, Nat.lt_succ_of_le (le_max_left _ _)⟩
      rw [if_neg (fun h => by have := (mem_Ico.1 h).2; omega), if_pos hn, zero_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hzn
      refine sum_short_le hA hr n (by positivity) _ hPsub fun c hc _ => ?_
      have hc2 := (mem_filter.1 hc).2.2
      have h3 : M - 2 * L + 1 ≤ n - c.length := by omega
      have h4 : τ * (L : ℝ) ≤ ((M - 2 * L : ℕ) : ℝ) := by
        rw [Nat.cast_sub h2LM]; push_cast; linarith
      refine h4.trans ?_
      exact_mod_cast (by omega : M - 2 * L ≤ n - c.length)
  obtain ⟨hsum, heq⟩ := sum_gen_eq D (u := u) (r := r) hur
  rw [heq]
  refine Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (pow_nonneg hz0 _)
    (sum_nonneg fun c _ => term_nonneg hA _ _ _ _)) fun N => ?_
  have pt' : ∀ n ∈ range N, z ^ n * H n ≤
      (if n ∈ Ico (L - 1) (M + 1) then (1 + δ) / m * z ^ n else 0) +
      (if n ∈ Ico (M + 1) N then z ^ n * phi A S u r n / (τ * L) else 0) := by
    intro n hn
    refine (pt n).trans (le_of_eq ?_)
    congr 1
    refine if_congr ?_ rfl rfl
    have := mem_range.1 hn
    simp only [mem_Ico]
    omega
  refine (sum_le_sum pt').trans ?_
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem]
  have h1 : ∑ n ∈ range N ∩ Ico (L - 1) (M + 1), (1 + δ) / m * z ^ n ≤
      (L : ℝ) / m * ((1 + δ) * (z ^ (L - 1) - z ^ (M + 1))) := by
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ =>
      mul_nonneg (div_nonneg (by linarith) hm0.le) (pow_nonneg hz0 _)).trans_eq ?_
    rw [← mul_sum, sum_geom_Ico hz1 hzi (by omega)]
    ring
  have h2 : ∑ n ∈ range N ∩ Ico (M + 1) N, z ^ n * phi A S u r n / (τ * L) ≤
      (L : ℝ) / m * (3 * e / τ) := by
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ =>
      div_nonneg (mul_nonneg (pow_nonneg hz0 _) (hphi n)) (by positivity)).trans ?_
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (phi_sum_le D hδ1 S u r (M + 1) N (by omega))
      (by positivity)).trans_eq ?_
    rw [← hm, ← he]
    field_simp
  rw [mul_add]
  exact add_le_add h1 h2

/-- **Lower bound for the generating function of the good paths.** -/
lemma gen_lower (D : Sharp A L z J η₁ η₂ δ) (hδ1 : δ ≤ 1 / 2) {u r : ρ}
    (hur : r ≠ u) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    (L : ℝ) / (Fintype.card ρ : ℝ) *
      ((1 - δ - 3 * errE J L η₁ η₂ (Fintype.card ρ)) * (z ^ (L + ⌈τ * (L : ℝ)⌉₊) - z ^ (2 * L)) -
        3 * errE J L η₁ η₂ (Fintype.card ρ) / τ) ≤
      ∑ cr ∈ goodP L u r, gen A u z cr (univ.erase u) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hA0 := D.dbl.nonneg
  have hL := D.L100
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  set e := errE J L η₁ η₂ m with he
  have he0 : 0 ≤ e := errE_nonneg D
  set S := univ.erase u with hS
  have hr : r ∈ S := mem_erase.2 ⟨hur, mem_univ _⟩
  set t := ⌈τ * (L : ℝ)⌉₊ with ht
  have htl : τ * (L : ℝ) ≤ t := Nat.le_ceil _
  have htL : t ≤ L := by
    rw [ht]; exact Nat.ceil_le.2 (by nlinarith)
  set H : ℕ → ℝ := fun n => ∑ cr ∈ goodP L u r, term A u S n cr with hH
  have hp : ∀ n x y, 0 ≤ (A ^ n) x y := fun n x y => pow_nonneg' hA0 n x y
  have hphi : ∀ n, 0 ≤ phi A S u r n := fun n =>
    sum_nonneg fun i _ => sum_nonneg fun w _ =>
      mul_nonneg (pow_nonneg' (hA.res S).nonneg _ _ _) (beta_nonneg hA _ _ _)
  set κ : ℝ := 3 / 2 / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hmixu : ∀ t, L ≤ 4 * t → ∀ x y, (A ^ t) x y ≤ κ := fun t ht x y =>
    (D.smix t ht x y).2.trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
  -- short sums of entries
  have hshort : ∀ (x y : ρ) (N : ℕ), N ≤ 2 * L → ∑ j ∈ Ico 1 N, (A ^ j) x y ≤ e := by
    intro x y N hN
    have h1 := D.eta1
    have h2 := D.eta2
    have pt : ∀ j ∈ Ico 1 N, (A ^ j) x y ≤ (if j ∈ range J then η₁ else 0) + (η₂ + κ) := by
      intro j hj
      have hj1 := (mem_Ico.1 hj).1
      by_cases hJ : j < J
      · rw [if_pos (mem_range.2 hJ)]
        have := D.first j hj1 x y
        linarith
      rw [if_neg (fun h => hJ (mem_range.1 h)), zero_add]
      have := D.late j (by omega) x y
      linarith
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ico]
    have h3 : ((Ico 1 N ∩ range J).card : ℝ) * η₁ ≤ ((J : ℝ) + 1) ^ 2 * η₁ := by
      have : ((Ico 1 N ∩ range J).card : ℝ) ≤ J := by
        exact_mod_cast (card_le_card inter_subset_right).trans_eq (card_range J)
      exact mul_le_mul_of_nonneg_right (this.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) J])) h1
    have h4 : ((N - 1 : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast (by omega : N - 1 ≤ 2 * L)
    have h5 : ((N - 1 : ℕ) : ℝ) * (η₂ + κ) ≤ (2 * (L : ℝ) + 1) ^ 2 * η₂ + 9 * (L : ℝ) ^ 2 / m := by
      have hL1 : (100 : ℝ) ≤ L := by exact_mod_cast hL
      refine (mul_le_mul_of_nonneg_right h4 (add_nonneg h2 hκ0)).trans ?_
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) h2) ?_
      have h6 : 2 * (L : ℝ) * κ = 3 * L / m := by rw [hκ]; ring
      rw [h6]
      exact div_le_div_of_nonneg_right (by nlinarith) hm0.le
    rw [he]; unfold errE; linarith
  have hpt : ∀ n ∈ Ico (L + t) (2 * L),
      (1 - δ - 3 * e) / m - phi A S u r n / (τ * L) ≤ H n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ico.1 hn
    have hsplit : hit A S u r n ≤ H n + phi A S u r n / (τ * L) := by
      rw [← sum_term u S r hr]
      rw [← sum_filter_add_sum_filter_not (paths S r)
        (fun cr => L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1)]
      have hz : ∑ c ∈ (paths S r).filter (fun cr => ¬(L - 1 ≤ cr.length ∧ cr.length ≤ 2 * L - 1)),
          term A u S n c = ∑ c ∈ (paths S r).filter (fun cr => cr.length < L - 1), term A u S n c := by
        symm
        refine sum_subset (fun c hc => ?_) (fun c hc hc' => ?_)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hc
          exact mem_filter.2 ⟨h1, fun h => by omega⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 hc
          have h3 : ¬ c.length < L - 1 := fun h => hc' (mem_filter.2 ⟨h1, h⟩)
          rw [term, if_neg (by omega)]
      rw [hz]
      refine add_le_add le_rfl (sum_short_le hA hr n (by positivity) _ (filter_subset _ _)
        fun c hc _ => ?_)
      have hc2 := (mem_filter.1 hc).2
      refine htl.trans ?_
      exact_mod_cast (by omega : t ≤ n - c.length)
    have hhit := pow_le_hit_add hA S u n (by omega) r hr
    have hc : Sᶜ = {u} := by
      ext x; simp [hS]
    rw [hc] at hhit
    simp only [sum_singleton] at hhit
    have hvis : ∑ j ∈ Ico 1 n, (A ^ j) r u * (A ^ (n - j)) u u ≤ 3 * e / m := by
      have h1 : ∀ j ∈ Ico 1 n, (A ^ j) r u * (A ^ (n - j)) u u ≤
          κ * (A ^ j) r u + κ * (A ^ (n - j)) u u := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
        by_cases h : 2 * j ≤ n
        · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hκ0 (hp _ _ _))
          rw [mul_comm κ]
          exact mul_le_mul_of_nonneg_left (hmixu _ (by omega) u u) (hp _ _ _)
        · refine le_add_of_nonneg_of_le (mul_nonneg hκ0 (hp _ _ _)) ?_
          exact mul_le_mul_of_nonneg_right (hmixu j (by omega) r u) (hp _ _ _)
      have h2 : ∑ j ∈ Ico 1 n, (A ^ (n - j)) u u = ∑ j ∈ Ico 1 n, (A ^ j) u u := by
        have := sum_Ico_reflect (fun j => (A ^ j) u u) 1 (m := n) (n := n) (by omega)
        rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at this
        exact this
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hshort r u n (by omega)) hκ0)
        (mul_le_mul_of_nonneg_left (hshort u u n (by omega)) hκ0)).trans_eq ?_
      rw [hκ]; ring
    have hmix := (D.smix n (by omega) r u).1
    rw [← hm] at hmix
    have e1 : (1 - δ - 3 * e) / m = (1 - δ) / m - 3 * e / m := by ring
    rw [e1]
    linarith
  obtain ⟨hsum, heq⟩ := sum_gen_eq D (u := u) (r := r) hur
  rw [heq]
  refine le_trans ?_ (hsum.sum_le_tsum (Ico (L + t) (2 * L)) fun n _ =>
    mul_nonneg (pow_nonneg hz0 _) (sum_nonneg fun c _ => term_nonneg hA _ _ _ _))
  refine le_trans ?_ (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hpt n hn) (pow_nonneg hz0 n))
  simp only [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, sum_geom_Ico hz1 hzi (by omega : L + t ≤ 2 * L)]
  refine sub_le_sub (le_of_eq (by ring)) ?_
  simp only [← mul_div_assoc]
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (phi_sum_le D hδ1 S u r (L + t) (2 * L) (by omega))
    (by positivity)).trans_eq ?_
  rw [← hm, ← he]
  field_simp

/-- `gen_bounds` with the sharp factor. -/
lemma gen_le_exp (D : Sharp A L z J η₁ η₂ δ) {u : ρ} {l : List ρ} (hl : l ∈ paths univ u)
    (hlen : l.length ≤ 2 * L) :
    gen A u z l univ ≤ Real.exp (errE J L η₁ η₂ (Fintype.card ρ)) *
      (Real.exp (Tr J z A - Tr J z (res A l.toFinsetᶜ)) * wl A u z l) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have h := D.dbl.sub
  have hηJ : ∀ i, J < i → ∀ x, (A ^ i) x x ≤ η₂ := fun i hi x => D.late i hi.le x x
  set C := l.toFinset with hC
  set R := res A Cᶜ with hR
  have hRs : Sub R := h.res _
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have dA := det_pos h hz0 hz1
  have dR := det_pos hRs hz0 hz1
  set d : ℕ → ℝ := fun k => z ^ (k + 1) * (A ^ (k + 1)).trace / (k + 1) -
    z ^ (k + 1) * (R ^ (k + 1)).trace / (k + 1) with hd
  have hds : Summable d := (summable_logS h hz0 hz1).sub (summable_logS hRs hz0 hz1)
  set Λ := logS A z - logS R z with hΛ
  have hΛd : Λ = ∑' k, d k := by
    rw [hΛ, logS, logS, ← (summable_logS h hz0 hz1).tsum_sub (summable_logS hRs hz0 hz1)]
  have hgen : gen A u z l univ = wl A u z l * Real.exp Λ := by
    have h1 := gen_eq h u hz0 hz1 l univ u (mem_univ u) hl
    rw [res_univ, ← compl_eq_univ_sdiff, ← hC, ← hR] at h1
    have h2 : (1 - z • R).det = (1 - z • A).det * Real.exp Λ := by
      have e1 := log_det h hz0 hz1
      have e2 := log_det hRs hz0 hz1
      have : Λ = Real.log (1 - z • R).det - Real.log (1 - z • A).det := by
        rw [e1, e2, hΛ]; ring
      rw [this, Real.exp_sub, Real.exp_log dR, Real.exp_log dA]
      field_simp
    rw [h2] at h1
    exact mul_right_cancel₀ dA.ne' (by rw [h1]; ring)
  have hT : Tr J z A - Tr J z R = ∑ k ∈ range J, d k := by
    unfold Tr
    rw [← sum_sub_distrib, range_eq_Ico, show Icc 1 J = Ico (0 + 1) (J + 1) from by
      ext; simp [Nat.lt_succ_iff], ← sum_Ico_add' _ 0 J 1]
    exact sum_congr rfl fun k _ => by simp only [hd]; push_cast; ring
  have hsplit : Λ - (Tr J z A - Tr J z R) = ∑' k, d (k + J) := by
    rw [hT, hΛd, ← hds.sum_add_tsum_nat_add J]; ring
  have htd := fun k => trace_diff h Cᶜ (k + 1) (by omega)
  have hdle : ∀ k, d (k + J) ≤ z ^ k * (2 * C.card * η₂) := by
    intro k
    have h1 := (htd (k + J)).2
    rw [compl_compl] at h1
    have h2 : ∑ v ∈ C, (A ^ (k + J + 1)) v v ≤ C.card * η₂ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hηJ _ (by omega) v
    simp only [hd]
    rw [← sub_div, ← mul_sub, div_le_iff₀ (by positivity)]
    have h3 : (A ^ (k + J + 1)).trace - (R ^ (k + J + 1)).trace ≤
        2 * ((k + J + 1 : ℕ) : ℝ) * (C.card * η₂) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : z ^ (k + J + 1) ≤ z ^ k := pow_le_pow_of_le_one hz0 hz1.le (by omega)
    refine (mul_le_mul h4 h3 (htd (k + J)).1 (pow_nonneg hz0 _)).trans_eq ?_
    push_cast; ring
  have hup : ∑' k, d (k + J) ≤ errE J L η₁ η₂ (Fintype.card ρ) := by
    have h1 : ∑' k, d (k + J) ≤ 2 * C.card * η₂ * L := by
      rw [mul_comm (2 * _ * η₂), ← hzi, ← tsum_geometric_of_lt_one hz0 hz1, ← tsum_mul_right]
      exact Summable.tsum_le_tsum hdle ((summable_nat_add_iff J).2 hds)
        ((summable_geometric_of_lt_one hz0 hz1).mul_right _)
    have h2 : (C.card : ℝ) ≤ 2 * L := by
      exact_mod_cast (List.toFinset_card_le l).trans hlen
    have h3 := D.eta2
    have h4 := D.eta1
    have h5 : 2 * (C.card : ℝ) * η₂ * L ≤ 2 * (2 * L) * η₂ * L := by gcongr
    have h6 : 2 * (2 * (L : ℝ)) * η₂ * L ≤ (2 * L + 1) ^ 2 * η₂ := by
      rw [show 2 * (2 * (L : ℝ)) * η₂ * L = (2 * L) ^ 2 * η₂ by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) h3
    have h7 : 0 ≤ ((J : ℝ) + 1) ^ 2 * η₁ := by positivity
    have h8 : 0 ≤ 9 * (L : ℝ) ^ 2 / (Fintype.card ρ : ℝ) := by positivity
    unfold errE
    linarith
  have hw := wl_nonneg h u hz0 l
  rw [hgen, mul_comm (wl A u z l), ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hw

lemma gfM_le (D : Sharp A L z J η₁ η₂ δ) (u : ρ) :
    gfM A z u u ≤ 1 + errE J L η₁ η₂ (Fintype.card ρ) := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hs := D.dbl.sub.summable hz u u
  have h1 := D.eta1
  have h2 := D.eta2
  set f : ℕ → ℝ := fun k => (if k = 0 then 1 else 0) + (if k ∈ range J then η₁ else 0) with hf
  have hf1 : Summable fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq 0 1).summable
  have hf2 : Summable fun k : ℕ => (if k ∈ range J then η₁ else 0) :=
    summable_of_ne_finset_zero (s := range J) fun k hk => if_neg hk
  have hg := (summable_geometric_of_lt_one hz0 hz1).mul_right η₂
  have hle : ∀ k, z ^ k * (A ^ k) u u ≤ f k + z ^ k * η₂ := by
    intro k
    have hge : 0 ≤ z ^ k * η₂ := mul_nonneg (pow_nonneg hz0 _) h2
    simp only [hf]
    by_cases hk : k = 0
    · subst hk
      simp only [pow_zero, Matrix.one_apply_eq, one_mul, if_true]
      have : (0 : ℝ) ≤ if (0 : ℕ) ∈ range J then η₁ else 0 := by split_ifs <;> [exact h1; exact le_rfl]
      linarith
    rw [if_neg hk, zero_add]
    by_cases hkJ : k ∈ range J
    · rw [if_pos hkJ]
      refine le_add_of_le_of_nonneg ?_ hge
      exact (mul_le_of_le_one_left (pow_nonneg' D.dbl.nonneg _ _ _) (pow_le_one₀ hz0 hz1.le)).trans
        (D.first k (by omega) u u)
    · rw [if_neg hkJ, zero_add]
      exact mul_le_mul_of_nonneg_left (D.late k (by simpa using hkJ) u u) (pow_nonneg hz0 _)
  have := Summable.tsum_le_tsum hle hs ((hf1.add hf2).add hg)
  rw [(hf1.add hf2).tsum_add hg, hf1.tsum_add hf2, tsum_ite_eq, tsum_mul_right,
    tsum_geometric_of_lt_one hz0 hz1, hzi,
    tsum_eq_sum (s := range J) (fun k hk => if_neg hk), sum_ite_mem, inter_self, sum_const,
    card_range, nsmul_eq_mul] at this
  refine this.trans ?_
  have h3 : (J : ℝ) * η₁ ≤ ((J : ℝ) + 1) ^ 2 * η₁ :=
    mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) J]) h1
  have h4 : (L : ℝ) * η₂ ≤ (2 * (L : ℝ) + 1) ^ 2 * η₂ :=
    mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) L]) h2
  have h5 : 0 ≤ 9 * (L : ℝ) ^ 2 / (Fintype.card ρ : ℝ) := by positivity
  unfold errE
  linarith

/-! ## The two bounds on the circuits -/

/-- A circuit through the step `u → r` is the circuit of a path. -/
lemma list_of_circuit {c : Circuit ρ} {u r : ρ} (hur : r ≠ u) (hu : u ∈ c.rows) (hσ : c.σ u = r) :
    ∃ rest : List ρ, (u :: r :: rest).Nodup ∧ (u :: r :: rest).formPerm = c.σ ∧
      (u :: r :: rest).toFinset = c.rows ∧ (c.σ.toList u).tail = r :: rest := by
  have hmove : c.σ u ≠ u := by rw [hσ]; exact hur
  have hcyc : c.σ.IsCycle ∧ c.rows = c.σ.support := by
    rcases c.valid with h | ⟨h1, _⟩
    · exact h
    · exact absurd (by rw [h1]; rfl) hmove
  have hof : c.σ.cycleOf u = c.σ := hcyc.1.cycleOf_eq hmove
  have hlen : (c.σ.toList u).length = c.rows.card := by
    rw [Equiv.Perm.length_toList, hof, hcyc.2]
  have hnd : (c.σ.toList u).Nodup := Equiv.Perm.nodup_toList _ _
  have h2 : 2 ≤ c.rows.card := by rw [hcyc.2]; exact hcyc.1.two_le_card_support
  have h0 : ∀ (i : ℕ) (hi : i < (c.σ.toList u).length), (c.σ.toList u)[i] = (c.σ ^ i) u :=
    fun i hi => Equiv.Perm.getElem_toList _ _ i hi
  obtain ⟨rest, hrest⟩ : ∃ rest, c.σ.toList u = u :: r :: rest := by
    have h2' : 2 ≤ (c.σ.toList u).length := by omega
    match hl : c.σ.toList u, h2' with
    | a :: b :: rest, _ =>
      have e0 := h0 0 (by omega)
      have e1 := h0 1 (by omega)
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ, pow_zero, pow_one] at e0 e1
      refine ⟨rest, ?_⟩
      rw [e0, e1, hσ]; rfl
  have hfp : (u :: r :: rest).formPerm = c.σ := by
    rw [← hrest, Equiv.Perm.formPerm_toList, hof]
  have hfs : (u :: r :: rest).toFinset = c.rows := by
    rw [← hrest, hcyc.2]
    ext x
    rw [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
    constructor
    · rintro ⟨hs, hus⟩
      exact hs.mem_support_iff.1 hus
    · intro hx
      exact ⟨hcyc.1.sameCycle hmove (Equiv.Perm.mem_support.1 hx), Equiv.Perm.mem_support.2 hmove⟩
  exact ⟨rest, hrest ▸ hnd, hfp, hfs, by rw [hrest]; rfl⟩

variable (K : Circuit ρ → ℝ)

/-- The hypotheses on the weights. -/
structure Weights (A : Matrix ρ ρ ℝ) (L : ℕ) (z : ℝ) (J : ℕ) (K : Circuit ρ → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ K c
  adm : ∀ c, c.rows.card ≠ 1 → K c ≠ 0 → L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L
  long : ∀ c, L ≤ c.rows.card → c.rows.card ≤ 2 * L → c.rows.card ≠ 1 →
    K c = (Fintype.card ρ : ℝ) / L * (∏ x ∈ c.rows, z * A x (c.σ x)) *
      Real.exp (Tr J z A - Tr J z (res A c.rowsᶜ))

lemma mass_upper (D : Sharp A L z J η₁ η₂ δ) (W : Weights A L z J K) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) {u r : ρ} (hur : r ≠ u) {τ : ℝ} (hτ : 0 < τ) :
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r), K c ≤
      massUp L z (errE J L η₁ η₂ (Fintype.card ρ)) δ τ * A u r := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hAur := D.dbl.nonneg u r
  have hL := D.L100
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  set e := errE J L η₁ η₂ m with he
  have he0 : 0 ≤ e := errE_nonneg D
  set F := (univ.filter fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r).filter fun c => K c ≠ 0 with hF
  rw [← sum_filter_ne_zero, ← hF]
  set t : Circuit ρ → List ρ := fun c => (c.σ.toList u).tail with ht
  set g : List ρ → ℝ := fun cr => (m / L) * (z * A u r) * ((1 + e) * gen A u z cr (univ.erase u))
    with hg
  have main : ∀ c ∈ F, (u :: t c).formPerm = c.σ ∧ (u :: t c).toFinset = c.rows ∧
      t c ∈ goodP L u r ∧ K c ≤ g (t c) := by
    intro c hc
    obtain ⟨hc1, hKc⟩ := mem_filter.1 hc
    obtain ⟨hu, hσ⟩ := (mem_filter.1 hc1).2
    obtain ⟨rest, hnd, hfp, hfs, htc⟩ := list_of_circuit hur hu hσ
    have htc' : t c = r :: rest := htc
    have hcard : c.rows.card = (r :: rest).length + 1 := by
      rw [← hfs, List.toFinset_card_of_nodup hnd]; rfl
    have hcard1 : c.rows.card ≠ 1 := by
      rw [hcard, List.length_cons]; omega
    obtain ⟨hlo, hhi⟩ := W.adm c hcard1 hKc
    have hmemu : u :: r :: rest ∈ paths univ u := mem_paths.2 ⟨rfl, hnd, fun _ _ => mem_univ _⟩
    have hmemr : r :: rest ∈ paths (univ.erase u) r := mem_paths.2
      ⟨rfl, (List.nodup_cons.1 hnd).2, fun x hx => mem_erase.2
        ⟨fun e => (List.nodup_cons.1 hnd).1 (e ▸ hx), mem_univ _⟩⟩
    have hlenl : (u :: r :: rest).length = (r :: rest).length + 1 := rfl
    rw [htc']
    refine ⟨hfp, hfs, mem_filter.2 ⟨hmemr, by omega, by omega⟩, ?_⟩
    have hwl : wl A u z (u :: r :: rest) = ∏ x ∈ c.rows, z * A x (c.σ x) := by
      rw [wl_formPerm A u z _ hnd, hfs, hfp]
    have hR := (D.toData.ratio hmemu (by omega)).1
    rw [hfs] at hR
    have hgc := gen_cons hA hz0 hz1 hmemu hmemr
    have hgn := gen_nonneg hA u hz0 (r :: rest) (univ.erase u)
    rw [W.long c hlo hhi hcard1, ← hm, ← hwl, mul_assoc, mul_comm (wl _ _ _ _)]
    refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
    rw [hgc]
    simp only [hg]
    rw [mul_assoc (m / L)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hz0 hAur))
      (by positivity)
    exact mul_le_mul_of_nonneg_right (gfM_le D u) hgn
  have hg0 : ∀ cr, 0 ≤ g cr := fun cr => by
    have := gen_nonneg hA u hz0 cr (univ.erase u)
    simp only [hg]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hz0 hAur))
      (mul_nonneg (by linarith) this)
  have hinj : Set.InjOn t F := by
    intro c1 h1 c2 h2 e
    obtain ⟨f1, s1, -⟩ := main c1 h1
    obtain ⟨f2, s2, -⟩ := main c2 h2
    have eσ : c1.σ = c2.σ := by rw [← f1, ← f2, e]
    have er : c1.rows = c2.rows := by rw [← s1, ← s2, e]
    obtain ⟨σ1, r1, _⟩ := c1
    obtain ⟨σ2, r2, _⟩ := c2
    simp only at eσ er
    subst eσ er
    rfl
  have hup := gen_upper D hδ0 hδ1 (u := u) (r := r) hur hτ
  rw [← hm, ← he] at hup
  set G := (1 + δ) * (z ^ (L - 1) - z ^ (⌈(2 + τ) * (L : ℝ)⌉₊ + 1)) + 3 * e / τ with hG
  have hG0 : 0 ≤ (L : ℝ) / m * G :=
    le_trans (sum_nonneg fun cr _ => gen_nonneg hA u hz0 cr (univ.erase u)) hup
  calc ∑ c ∈ F, K c ≤ ∑ c ∈ F, g (t c) := sum_le_sum fun c hc => (main c hc).2.2.2
    _ = ∑ cr ∈ F.image t, g cr := (sum_image hinj).symm
    _ ≤ ∑ cr ∈ goodP L u r, g cr :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun c hc => (main c hc).2.2.1)
          fun cr _ _ => hg0 cr
    _ = (m / L) * (z * A u r) * (1 + e) * ∑ cr ∈ goodP L u r, gen A u z cr (univ.erase u) := by
        simp only [hg, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ (m / L) * (z * A u r) * (1 + e) * ((L : ℝ) / m * G) :=
        mul_le_mul_of_nonneg_left hup (mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg hz0 hAur)) (by linarith))
    _ = z * ((1 + e) * G) * A u r := by field_simp
    _ ≤ massUp L z e δ τ * A u r := by
        refine mul_le_mul_of_nonneg_right ?_ hAur
        have : 0 ≤ (1 + e) * G := by
          refine mul_nonneg (by linarith) ?_
          exact nonneg_of_mul_nonneg_right hG0 (div_pos hL0 hm0)
        exact mul_le_of_le_one_left this hz1.le

lemma mass_lower (D : Sharp A L z J η₁ η₂ δ) (W : Weights A L z J K) (hδ1 : δ ≤ 1 / 2) {u r : ρ}
    (hur : r ≠ u) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    massLo L z (errE J L η₁ η₂ (Fintype.card ρ)) δ τ * A u r ≤
      ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r), K c := by
  obtain ⟨hz2, hz1, hzi⟩ := D.zbounds
  have hz0 : 0 ≤ z := by linarith
  have hA := D.dbl.sub
  have hAur := D.dbl.nonneg u r
  have hL := D.L100
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨u⟩
    rw [hm]; exact_mod_cast this
  set e := errE J L η₁ η₂ m with he
  set S := univ.erase u with hS
  set G := goodP L u r with hG
  set k : ℝ := m / L * Real.exp (-e) * (z * A u r) with hk
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (mul_nonneg hz0 hAur)
  have key : ∀ cr ∈ G, circOf u cr ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r) ∧
      k * gen A u z cr S ≤ K (circOf u cr) ∧ (circOf u cr).σ.toList u = u :: cr := by
    intro cr hcr
    obtain ⟨hp, hlo, hhi⟩ := mem_filter.1 hcr
    obtain ⟨hhead, hnd, hsub⟩ := mem_paths.1 hp
    obtain ⟨rest, rfl⟩ : ∃ rest, cr = r :: rest := by
      cases cr with
      | nil => simp at hhead
      | cons a t => exact ⟨t, by simp at hhead; rw [hhead]⟩
    have hucr : u ∉ r :: rest := fun h => (mem_erase.1 (hsub u h)).1 rfl
    have hndu : (u :: r :: rest).Nodup := List.nodup_cons.2 ⟨hucr, hnd⟩
    have h2 : 2 ≤ (u :: r :: rest).length := by simp
    have hlen : (u :: r :: rest).length = (r :: rest).length + 1 := rfl
    have hc : circOf u (r :: rest) = ⟨(u :: r :: rest).formPerm, (u :: r :: rest).toFinset,
        Or.inl (circ_valid hndu h2)⟩ := by rw [circOf, dif_pos ⟨hndu, h2⟩]
    have hcard : (u :: r :: rest).toFinset.card = (r :: rest).length + 1 := by
      rw [List.toFinset_card_of_nodup hndu, hlen]
    have hmemu : u :: r :: rest ∈ paths univ u := mem_paths.2 ⟨rfl, hndu, fun _ _ => mem_univ _⟩
    have hmemr : r :: rest ∈ paths (univ.erase u) r := hp
    rw [hc]
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_, ?_⟩
    · exact List.mem_toFinset.2 (by simp)
    · exact List.formPerm_apply_head u r rest hndu
    · rw [W.long _ (by show L ≤ _; rw [hcard]; omega) (by show _ ≤ 2 * L; rw [hcard]; omega)
        (by show _ ≠ 1; rw [hcard, List.length_cons]; omega)]
      show _ ≤ m / L * (∏ x ∈ (u :: r :: rest).toFinset, z * A x ((u :: r :: rest).formPerm x)) *
        Real.exp (Tr J z A - Tr J z (res A (u :: r :: rest).toFinsetᶜ))
      rw [← wl_formPerm A u z _ hndu]
      have hR := gen_le_exp D hmemu (by rw [hlen]; omega)
      rw [← hm, ← he] at hR
      have hgc := gen_cons hA hz0 hz1 hmemu hmemr
      have hgf := D.toData.gfM_bounds u
      have hgn := gen_nonneg hA u hz0 (r :: rest) (univ.erase u)
      have h3 : z * A u r * gen A u z (r :: rest) S ≤ gen A u z (u :: r :: rest) univ := by
        rw [hgc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hz0 hAur)
        exact le_mul_of_one_le_left hgn hgf.1
      have h4 := mul_le_mul_of_nonneg_left (h3.trans hR)
        (show (0 : ℝ) ≤ m / L * Real.exp (-e) by positivity)
      have h5 : m / L * Real.exp (-e) * (z * A u r * gen A u z (r :: rest) S) =
          k * gen A u z (r :: rest) S := by rw [hk]; ring
      rw [h5] at h4
      refine h4.trans_eq ?_
      have h6 : Real.exp (-e) * Real.exp e = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc _ = (Real.exp (-e) * Real.exp e) * (m / L * wl A u z (u :: r :: rest) *
            Real.exp (Tr J z A - Tr J z (res A (u :: r :: rest).toFinsetᶜ))) := by ring
        _ = _ := by rw [h6, one_mul]
    · have := Equiv.Perm.toList_formPerm_nontrivial (u :: r :: rest) h2 hndu
      simpa using this
  have hinj : Set.InjOn (circOf u) G := by
    intro a ha b hb e
    have h1 := (key a ha).2.2
    have h2 := (key b hb).2.2
    rw [e, h2] at h1
    exact (List.cons.inj h1).2.symm
  have hsum : k * ∑ cr ∈ G, gen A u z cr S ≤
      ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r), K c := by
    rw [mul_sum]
    refine (sum_le_sum fun cr hcr => (key cr hcr).2.1).trans ?_
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun cr hcr => (key cr hcr).1)
      fun c _ _ => W.nonneg c
  have hlo := gen_lower D hδ1 (u := u) (r := r) hur hτ hτ1
  rw [← hm, ← he] at hlo
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hlo hk0).trans hsum)
  unfold massLo
  rw [hk]
  field_simp

end Realization.Couplings
