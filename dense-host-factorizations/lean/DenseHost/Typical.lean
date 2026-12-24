module

public import DenseHost.Known
public import OneFactorizations.Sequential.Lower
public import OneFactorizations.MeanBound.Pairs

@[expose] public section

/-!
# Almost all dense regular graphs

An unconditional theorem on typical hosts: for `b ≤ g ≤ d - b` (`N = 2n`, `d = N - 1`, `b = ⌊N^(1/200)⌋`), all but a
proportion `o(1)` of the `g`-regular graphs `G` on `N` vertices satisfy `Col(G) = (1 + o(1)) P_g`, uniformly in `g`
(`typical_col`).

Proof. `E_{μ_g} [f_g(G) f_{d-g}(Gᶜ)] = Col(K_N)/P_d` exactly (`pair_identity`), and the right side tends to one: this is the
theorem for the complete graph. The sequential process started from a uniform `g`-regular graph gives a function
`0 ≤ h ≤ min(1, f_g)` with `E h = 1 - o(1)`; the same for the complement. Two factors which are at least `1 - o(1)` in
probability and whose product has mean `1 + o(1)` are both `1 + o(1)` in probability.
-/

namespace DenseHost

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

/-! ## The exact identity -/

/-- `|R_j| z_j = |R_{j-1}| z_{N-j}`. -/
lemma card_regs_step {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ dg n) :
    ((regs (2 * n) j).card : ℝ) * zbar (2 * n) j = (regs (2 * n) (j - 1)).card * zbar (2 * n) (dg n - (j - 1)) := by
  have hz : ∀ i, ((regs (2 * n) i).card : ℝ) * zbar (2 * n) i = ∑ G ∈ regs (2 * n) i, (Z G : ℝ) := by
    intro i
    unfold zbar Emu
    rcases Nat.eq_zero_or_pos (regs (2 * n) i).card with h | h
    · rw [h, Nat.cast_zero, zero_mul, card_eq_zero.1 h, sum_empty]
    · rw [mul_div_cancel₀]; exact_mod_cast h.ne'
  have h1 := MeanBound.sum_pairs (N := 2 * n) hj (fun _ _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, ← MeanBound.Z_eq] at h1
  have h2 := sum_compl_regs (N := 2 * n) (j := j - 1) (by unfold dg at hjd; omega) (fun G => (Z G : ℝ))
  have h3 := card_compl_regs (N := 2 * n) (j := j - 1) (by unfold dg at hjd; omega)
  rw [hz, h1, h2, h3]
  exact (hz _).symm

/-- `|R_g| P_g P_{d-g} = P_d`. -/
lemma card_regs_prod (hn : 0 < n) : ∀ g ≤ dg n,
    ((regs (2 * n) g).card : ℝ) * Pz (2 * n) g * Pz (2 * n) (dg n - g) = Pz (2 * n) (dg n) := by
  intro g
  induction g with
  | zero =>
    intro _
    have h : regs (2 * n) 0 = {⊥} := by
      ext G
      simp only [regs, mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero, filter_eq_empty_iff]
      constructor
      · intro h; ext u v; simpa using h u (x := v)
      · rintro rfl v w; simp
    rw [h]; simp [Pz]
  | succ g ih =>
    intro hg
    have h1 := card_regs_step (n := n) (j := g + 1) (by omega) hg
    have h2 := ih (by omega)
    rw [Nat.add_sub_cancel] at h1
    have e1 : Pz (2 * n) (g + 1) = Pz (2 * n) g * zbar (2 * n) (g + 1) := by
      unfold Pz; rw [prod_Icc_succ_top (by omega)]
    have e2 : Pz (2 * n) (dg n - g) = Pz (2 * n) (dg n - (g + 1)) * zbar (2 * n) (dg n - g) := by
      obtain ⟨m, hm⟩ : ∃ m, dg n - g = m + 1 := ⟨dg n - g - 1, by omega⟩
      rw [hm, show dg n - (g + 1) = m by omega]
      unfold Pz; rw [prod_Icc_succ_top (by omega)]
    rw [← h2, e1, e2]
    linear_combination (Pz (2 * n) g * Pz (2 * n) (dg n - (g + 1))) * h1

lemma Col_eq_card_colourGraph {N k : ℕ} (G : SimpleGraph (Fin N)) :
    Col k G = ((facts N k).filter fun σ => colourGraph σ = G).card := by
  unfold Col facts
  rw [filter_filter]
  congr 1
  refine filter_congr fun σ _ => and_congr_right fun hσ => ?_
  constructor
  · intro h; ext u v; rw [colourGraph_adj hσ]; exact (h u v).symm
  · rintro rfl u v; exact colourGraph_adj hσ u v

/-- `∑_G Col_g(G) Col_{d-g}(Gᶜ) = Col(K_N)`. -/
lemma sum_col_mul {N k m : ℕ} (h : k + m = N - 1) :
    ∑ G ∈ regs N k, (Col k G : ℝ) * Col m Gᶜ = numOneFactorizations N := by
  rw [← card_facts_top, ← h]
  have h1 := OneFactorizations.sum_compl (N := N) (k := k) (m := m) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [← h1]
  have h2 : ∀ σ : Fin k → Perm (Fin N), ((OneFactorizations.compl σ m).card : ℝ) =
      if σ ∈ facts N k then (Col m (rem σ) : ℝ) else 0 := by
    intro σ
    split_ifs with hσ
    · rw [Col_rem (mem_facts.1 hσ) h]
    · rw [Nat.cast_eq_zero, card_eq_zero]
      exact filter_eq_empty_iff.2 fun τ _ hτ => hσ (mem_facts.2 (isPartial_append.1 hτ).1)
  simp only [h2]
  rw [sum_ite_mem, univ_inter, ← sum_fiberwise_of_maps_to (t := regs N k) (g := colourGraph)
    (fun σ hσ => colourGraph_mem_regs (mem_facts.1 hσ))]
  refine sum_congr rfl fun G _ => ?_
  rw [Col_eq_card_colourGraph, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ => ?_
  rw [← (mem_filter.1 hσ).2]; rfl

/-- `E_{μ_g} [f_g(G) f_{d-g}(Gᶜ)] = Col(K_N)/P_d`. -/
theorem pair_identity (hn : 0 < n) {g : ℕ} (hg : g ≤ dg n) :
    Emu (2 * n) g (fun G => ff (2 * n) g G * ff (2 * n) (dg n - g) Gᶜ) =
      (numOneFactorizations (2 * n) : ℝ) / Pz (2 * n) (dg n) := by
  have h1 := card_regs_prod hn g hg
  have h2 := sum_col_mul (N := 2 * n) (k := g) (m := dg n - g) (by unfold dg at *; omega)
  have hP := Pz_pos hn (le_refl (2 * n - 1))
  have hP' : Pz (2 * n) (dg n) ≠ 0 := hP.ne'
  have hne : ((regs (2 * n) g).card : ℝ) * Pz (2 * n) g * Pz (2 * n) (dg n - g) ≠ 0 := by rw [h1]; exact hP'
  have hR : ((regs (2 * n) g).card : ℝ) ≠ 0 := fun h => hne (by rw [h]; ring)
  have hP1 : Pz (2 * n) g ≠ 0 := fun h => hne (by rw [h]; ring)
  have hP2 : Pz (2 * n) (dg n - g) ≠ 0 := fun h => hne (by rw [h]; ring)
  unfold Emu ff
  have e : ∀ G : SimpleGraph (Fin (2 * n)), (Col g G : ℝ) / Pz (2 * n) g * ((Col (dg n - g) Gᶜ : ℝ) / Pz (2 * n) (dg n - g)) =
      (Col g G : ℝ) * Col (dg n - g) Gᶜ / (Pz (2 * n) g * Pz (2 * n) (dg n - g)) := by
    intro G; field_simp
  simp only [e]
  rw [← sum_div, h2, ← h1, div_div]
  congr 1; ring

/-! ## The process seen from its end -/

/-- `h_m(G)`, `G` of degree `b + m`: weighted probability that the process started from `G` ends well. -/
def back (n b : ℕ) : ℕ → SimpleGraph (Fin (2 * n)) → ℝ
  | 0 => fun G => min 1 (ff (2 * n) b G)
  | m + 1 => fun G => wt n (b + m + 1) G * ((∑ σ ∈ PM G, back n b m (G \ mg σ)) / Z G)

lemma back_nonneg {b : ℕ} (hn : 0 < n) (hb : b ≤ dg n) : ∀ m G, 0 ≤ back n b m G := by
  intro m
  induction m with
  | zero =>
    intro G
    have := (Pz_pos hn hb).le
    exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) this)
  | succ m ih =>
    intro G
    exact mul_nonneg (wt_nonneg G) (div_nonneg (sum_nonneg fun σ _ => ih _) (Nat.cast_nonneg _))

lemma back_le_one {b : ℕ} : ∀ m G, back n b m G ≤ 1 := by
  intro m
  induction m with
  | zero => intro G; exact min_le_left _ _
  | succ m ih =>
    intro G
    have h1 : (∑ σ ∈ PM G, back n b m (G \ mg σ)) / Z G ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      calc _ ≤ ∑ σ ∈ PM G, (1 : ℝ) := sum_le_sum fun σ _ => ih _
        _ = Z G := by rw [sum_const, nsmul_eq_mul, mul_one, card_PM]
    calc _ ≤ wt n (b + m + 1) G * 1 := mul_le_mul_of_nonneg_left h1 (wt_nonneg G)
      _ ≤ 1 := by rw [mul_one]; exact wt_le_one G

lemma back_le_ff {b : ℕ} (hn : 0 < n) : ∀ m, b + m ≤ dg n → ∀ G, back n b m G ≤ ff (2 * n) (b + m) G := by
  intro m
  induction m with
  | zero => intro _ G; exact min_le_right _ _
  | succ m ih =>
    intro hm G
    have hP := Pz_pos (j := b + m) hn (by unfold dg at *; omega)
    have hz := zbar_pos (j := b + m + 1) hn (by omega) (by unfold dg at *; omega)
    have e1 : Pz (2 * n) (b + m + 1) = Pz (2 * n) (b + m) * zbar (2 * n) (b + m + 1) := by
      unfold Pz; rw [prod_Icc_succ_top (by omega)]
    have h1 : wt n (b + m + 1) G ≤ Z G / zbar (2 * n) (b + m + 1) := by
      have h0 : 0 ≤ (Z G : ℝ) / zbar (2 * n) (b + m + 1) := div_nonneg (Nat.cast_nonneg _) hz.le
      refine max_le h0 ?_
      have := neg_abs_le ((Z G : ℝ) / zbar (2 * n) (b + m + 1) - 1)
      have := le_abs_self ((Z G : ℝ) / zbar (2 * n) (b + m + 1) - 1)
      linarith
    have h2 : ∑ σ ∈ PM G, back n b m (G \ mg σ) ≤ (Col (b + m + 1) G : ℝ) / Pz (2 * n) (b + m) := by
      rw [Col_succ]
      push_cast
      rw [sum_div]
      exact sum_le_sum fun σ _ => ih (by omega) _
    have h3 : 0 ≤ (∑ σ ∈ PM G, back n b m (G \ mg σ)) / Z G :=
      div_nonneg (sum_nonneg fun σ _ => back_nonneg hn (by omega) _ _) (Nat.cast_nonneg _)
    change wt n (b + m + 1) G * ((∑ σ ∈ PM G, back n b m (G \ mg σ)) / Z G) ≤ (Col (b + m + 1) G : ℝ) / Pz (2 * n) (b + m + 1)
    rcases Nat.eq_zero_or_pos (Z G) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, mul_zero]
      exact div_nonneg (Nat.cast_nonneg _) (by rw [e1]; positivity)
    · have h0' : (0 : ℝ) < Z G := by exact_mod_cast h0
      calc _ ≤ (Z G / zbar (2 * n) (b + m + 1)) * (((Col (b + m + 1) G : ℝ) / Pz (2 * n) (b + m)) / Z G) :=
            mul_le_mul h1 (div_le_div_of_nonneg_right h2 h0'.le) h3 (div_nonneg h0'.le hz.le)
        _ = _ := by rw [e1]; field_simp

lemma one_sub_wt_le {j : ℕ} (G : SimpleGraph (Fin (2 * n))) : 1 - wt n j G ≤ |(Z G : ℝ) / zbar (2 * n) j - 1| := by
  have := le_max_right 0 (1 - |(Z G : ℝ) / zbar (2 * n) j - 1|)
  unfold wt; linarith

/-- One step back: `E_{μ_{j+1}} h_{m+1} ≥ E_{μ_j} h_m - 2 e_{j+1} - e_{d-j}`. -/
lemma back_step {b m : ℕ} (hn : 0 < n) (hm : b + m + 1 ≤ dg n) :
    Emu (2 * n) (b + m) (back n b m) - (2 * er1 n (b + m + 1) + er1 n (dg n - (b + m))) ≤
      Emu (2 * n) (b + m + 1) (back n b (m + 1)) := by
  set j := b + m with hj
  have hb0 := back_nonneg (n := n) (b := b) hn (by omega) m
  have hb1 := back_le_one (n := n) (b := b) m
  -- the left side of the step
  have e1 : Emu (2 * n) (j + 1) (back n b (m + 1)) = ∑ K, T (fun G => wt n (j + 1) G * mu n (j + 1) G) K * back n b m K := by
    rw [sum_T_mul, ← sum_mu_mul]
    refine sum_congr rfl fun G _ => ?_
    change mu n (j + 1) G * (wt n (j + 1) G * ((∑ σ ∈ PM G, back n b m (G \ mg σ)) / Z G)) = _
    ring
  -- removing the weight
  have h1 : ∀ K, T (mu n (j + 1)) K = T (fun G => wt n (j + 1) G * mu n (j + 1) G) K +
      T (fun G => (1 - wt n (j + 1) G) * mu n (j + 1) G) K := by
    intro K; rw [← T_add]; congr 1; funext G; ring
  have h0 : ∀ G : SimpleGraph (Fin (2 * n)), 0 ≤ (1 - wt n (j + 1) G) * mu n (j + 1) G := fun G =>
    mul_nonneg (sub_nonneg.2 (wt_le_one G)) (mu_nonneg G)
  have h2 : ∑ K, T (fun G => (1 - wt n (j + 1) G) * mu n (j + 1) G) K * back n b m K ≤ er1 n (j + 1) := by
    calc _ ≤ ∑ K, T (fun G => (1 - wt n (j + 1) G) * mu n (j + 1) G) K :=
          sum_le_sum fun K _ => mul_le_of_le_one_right (T_nonneg h0 K) (hb1 K)
      _ ≤ ∑ G, (1 - wt n (j + 1) G) * mu n (j + 1) G := sum_T_le h0
      _ ≤ ∑ G, mu n (j + 1) G * |(Z G : ℝ) / zbar (2 * n) (j + 1) - 1| := by
          refine sum_le_sum fun G _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (one_sub_wt_le G) (mu_nonneg G)
      _ = er1 n (j + 1) := sum_mu_mul _
  -- the uniform law one degree below
  have h3 : Emu (2 * n) j (back n b m) - (er1 n (j + 1) + er1 n (dg n - j)) ≤ ∑ K, T (mu n (j + 1)) K * back n b m K := by
    have h4 := T_mu (n := n) hn (i := j) (by omega)
    rw [← sum_mu_mul]
    have h5 : ∑ K, mu n j K * back n b m K - ∑ K, T (mu n (j + 1)) K * back n b m K ≤ ∑ K, |T (mu n (j + 1)) K - mu n j K| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun K _ => ?_
      rw [← sub_mul]
      have h6 := neg_abs_le (T (mu n (j + 1)) K - mu n j K)
      calc _ ≤ |T (mu n (j + 1)) K - mu n j K| * back n b m K := mul_le_mul_of_nonneg_right (by linarith) (hb0 K)
        _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (hb1 K)
    linarith
  rw [e1]
  have h7 : ∑ K, T (mu n (j + 1)) K * back n b m K = ∑ K, T (fun G => wt n (j + 1) G * mu n (j + 1) G) K * back n b m K +
      ∑ K, T (fun G => (1 - wt n (j + 1) G) * mu n (j + 1) G) K * back n b m K := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun K _ => by rw [h1]; ring
  linarith

/-- `E h ≥ 1 - E|f_b - 1| - 3 ∑ e_i`. -/
lemma back_mean {b : ℕ} (hn : 0 < n) : ∀ m, b + m + b ≤ dg n →
    1 - Emu (2 * n) b (fun G => |ff (2 * n) b G - 1|) -
      (2 * ∑ i ∈ range m, er1 n (b + i + 1) + ∑ i ∈ range m, er1 n (dg n - (b + i))) ≤
      Emu (2 * n) (b + m) (back n b m) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [range_zero, sum_empty, mul_zero, add_zero, sub_zero]
    have hR : 0 < (regs (2 * n) b).card := by
      have h1 := card_regs_prod hn b (by omega)
      have hP := Pz_pos hn (le_refl (2 * n - 1))
      rcases Nat.eq_zero_or_pos (regs (2 * n) b).card with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul, zero_mul] at h1; exact absurd h1.symm hP.ne'
      · exact h0
    have hR' : (0 : ℝ) < (regs (2 * n) b).card := by exact_mod_cast hR
    unfold Emu
    rw [sub_le_iff_le_add, ← add_div, one_le_div hR', ← sum_add_distrib]
    calc ((regs (2 * n) b).card : ℝ) = ∑ G ∈ regs (2 * n) b, (1 : ℝ) := by simp
      _ ≤ _ := by
          refine sum_le_sum fun G _ => ?_
          change 1 ≤ min 1 (ff (2 * n) b G) + |ff (2 * n) b G - 1|
          rcases le_total 1 (ff (2 * n) b G) with h | h
          · rw [min_eq_left h]; linarith [abs_nonneg (ff (2 * n) b G - 1)]
          · rw [min_eq_right h]; linarith [neg_abs_le (ff (2 * n) b G - 1)]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := back_step (n := n) (b := b) (m := m) hn (by omega)
    rw [sum_range_succ, sum_range_succ]
    rw [show b + (m + 1) = b + m + 1 by ring]
    linarith

lemma sum_shift_le (hn : 0 < n) {b m : ℕ} (hb : 1 ≤ b) (hm : b + m + b ≤ dg n) :
    2 * ∑ i ∈ range m, er1 n (b + i + 1) + ∑ i ∈ range m, er1 n (dg n - (b + i)) ≤
      3 * ∑ j ∈ Icc b (dg n - b), er1 n j := by
  have h1 : ∑ i ∈ range m, er1 n (b + i + 1) ≤ ∑ j ∈ Icc b (dg n - b), er1 n j := by
    rw [← sum_image (f := er1 n) (g := fun i => b + i + 1) (s := range m) (fun x _ y _ h => by simpa using h)]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => er1_nonneg n j
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    rw [mem_range] at hi
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have h2 : ∑ i ∈ range m, er1 n (dg n - (b + i)) ≤ ∑ j ∈ Icc b (dg n - b), er1 n j := by
    rw [← sum_image (f := er1 n) (g := fun i => dg n - (b + i)) (s := range m) (fun x hx y hy h => by
      have hx' := mem_range.1 (mem_coe.1 hx); have hy' := mem_range.1 (mem_coe.1 hy)
      dsimp only at h; omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => er1_nonneg n j
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    rw [mem_range] at hi
    exact mem_Icc.2 ⟨by omega, by omega⟩
  linarith

/-! ## Two factors with product of mean one -/

/-- If `0 ≤ h ≤ min(1, f)`, `0 ≤ h' ≤ min(1, f')`, `E h, E h' ≥ 1 - η` and `E f f' ≤ 1 + η`, then `f` is close to one except
with probability at most `7 η/ε`. -/
lemma two_factors {α : Type*} (s : Finset α) (f f' h h' : α → ℝ) {η ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ∀ a ∈ s, 0 ≤ h a ∧ h a ≤ 1 ∧ h a ≤ f a) (h0' : ∀ a ∈ s, 0 ≤ h' a ∧ h' a ≤ 1 ∧ h' a ≤ f' a)
    (h1 : (1 - η) * s.card ≤ ∑ a ∈ s, h a) (h1' : (1 - η) * s.card ≤ ∑ a ∈ s, h' a)
    (h2 : ∑ a ∈ s, f a * f' a ≤ (1 + η) * s.card) (hη : 0 ≤ η) :
    ((s.filter fun a => ε < |f a - 1|).card : ℝ) ≤ 7 * η / ε * s.card := by
  -- pointwise: the indicator is at most `(1 - h)/ε + (f f' - h h')/ε + (1 - h')`
  have key : ∀ a ∈ s, (if ε < |f a - 1| then (1 : ℝ) else 0) ≤
      (1 - h a) / ε + (f a * f' a - h a * h' a) / ε + (1 - h' a) := by
    intro a ha
    obtain ⟨a1, a2, a3⟩ := h0 a ha
    obtain ⟨b1, b2, b3⟩ := h0' a ha
    have c1 : 0 ≤ (1 - h a) / ε := div_nonneg (by linarith) hε.le
    have c2 : h a * h' a ≤ f a * f' a := mul_le_mul a3 b3 b1 (a1.trans a3)
    have c3 : 0 ≤ (f a * f' a - h a * h' a) / ε := div_nonneg (by linarith) hε.le
    split_ifs with hc
    · rcases lt_abs.1 hc with h3 | h3
      · have d1 : h' a ≤ (f a * f' a - h a * h' a) / ε := by
          rw [le_div_iff₀ hε]
          have : f a * h' a ≤ f a * f' a := mul_le_mul_of_nonneg_left b3 (a1.trans a3)
          nlinarith
        linarith
      · have d1 : 1 ≤ (1 - h a) / ε := by rw [one_le_div hε]; linarith
        linarith
    · linarith
  have h3 : ((s.filter fun a => ε < |f a - 1|).card : ℝ) = ∑ a ∈ s, if ε < |f a - 1| then (1 : ℝ) else 0 := by
    rw [sum_boole]
  rw [h3]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one]
  -- `∑ h h' ≥ ∑ h + ∑ h' - |s|`
  have h4 : (1 - 2 * η) * s.card ≤ ∑ a ∈ s, h a * h' a := by
    have : ∑ a ∈ s, (h a + h' a - 1) ≤ ∑ a ∈ s, h a * h' a := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨a1, a2, -⟩ := h0 a ha
      obtain ⟨b1, b2, -⟩ := h0' a ha
      nlinarith [mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2)]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have hs : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have e1 : ((s.card : ℝ) - ∑ a ∈ s, h a) / ε ≤ η * s.card / ε := div_le_div_of_nonneg_right (by linarith) hε.le
  have e2 : (∑ a ∈ s, f a * f' a - ∑ a ∈ s, h a * h' a) / ε ≤ 3 * η * s.card / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  have e3 : (s.card : ℝ) - ∑ a ∈ s, h' a ≤ 3 * η * s.card / ε := by
    rw [le_div_iff₀ hε]
    have : (s.card : ℝ) - ∑ a ∈ s, h' a ≤ η * s.card := by linarith
    have h5 : 0 ≤ η * s.card := mul_nonneg hη hs
    nlinarith
  calc _ ≤ η * s.card / ε + 3 * η * s.card / ε + 3 * η * s.card / ε := add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

/-! ## The theorem -/

/-- **Typical hosts.** For every `ε > 0` and `n` large, for all degrees `b ≤ g ≤ d - b`, all but a proportion `ε` of the
`g`-regular graphs `G` on `2n` vertices satisfy `|Col(G)/P_g - 1| ≤ ε`. No hypothesis. -/
theorem typical_col : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g, bsize n ≤ g → g + bsize n ≤ dg n →
    (((regs (2 * n) g).filter fun G => ε < |(Col g G : ℝ) / Pz (2 * n) g - 1|).card : ℝ) ≤ ε * (regs (2 * n) g).card := by
  -- it is enough to treat `ε ≤ 1`
  suffices H : ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ᶠ n in atTop, ∀ g, bsize n ≤ g → g + bsize n ≤ dg n →
      (((regs (2 * n) g).filter fun G => ε < |(Col g G : ℝ) / Pz (2 * n) g - 1|).card : ℝ) ≤ ε * (regs (2 * n) g).card by
    intro ε hε
    filter_upwards [H (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n hn g h1 h2
    refine le_trans ?_ ((hn g h1 h2).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
    exact_mod_cast card_le_card (monotone_filter_right _ fun G _ hG => lt_of_le_of_lt (min_le_left _ _) hG)
  intro ε hε hε1
  set η : ℝ := ε ^ 2 / 7 with hη
  have hη0 : 0 < η := by positivity
  -- the block
  have hsmall : ∀ᶠ n in atTop, Emu (2 * n) (bsize n) (fun G => |ff (2 * n) (bsize n) G - 1|) ≤ η / 2 := by
    obtain ⟨k0, h⟩ := known_smallBlock ((η / 2) ^ 2) (by positivity)
    filter_upwards [h, tendsto_bsize.eventually_ge_atTop k0] with n hn hk
    refine (abs_avg_le (regs (2 * n) (bsize n)) (fun G => ff (2 * n) (bsize n) G - 1)).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    exact hn _ hk (by omega)
  have hconc : ∀ᶠ n in atTop, ∑ j ∈ Icc (bsize n) (dg n - bsize n), er1 n j ≤ η / 6 :=
    (show Tendsto (fun n => ∑ j ∈ Icc (bsize n) (dg n - bsize n), er1 n j) atTop (𝓝 0) from
      known_concentration).eventually_le_const (by positivity)
  have hKN : ∀ᶠ n in atTop, (numOneFactorizations (2 * n) : ℝ) / Pz (2 * n) (dg n) ≤ 1 + η := by
    have h1 := (mainTheorem_iff_tendsto.1 oneFactorizations_asymptotic).div known_product one_ne_zero
    rw [div_one] at h1
    have h2 : Tendsto (fun n => (numOneFactorizations (2 * n) : ℝ) / Pz (2 * n) (dg n)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ (OneFactorizations.mainTerm_pos hn).ne']
    exact h2.eventually_le_const (by linarith)
  filter_upwards [hsmall, hconc, hKN, eventually_gt_atTop 0, tendsto_bsize.eventually_ge_atTop 1]
    with n h1 h2 h3 hn hb1 g hg1 hg2
  set b := bsize n with hb
  have hback : ∀ j, b ≤ j → j + b ≤ dg n → 1 - η ≤ Emu (2 * n) j (back n b (j - b)) := by
    intro j hj1 hj2
    have h4 := back_mean (n := n) (b := b) hn (j - b) (by omega)
    have h5 := sum_shift_le (n := n) hn hb1 (b := b) (m := j - b) (by omega)
    rw [show b + (j - b) = j by omega] at h4
    linarith
  have hR : 0 < (regs (2 * n) g).card := by
    have h4 := card_regs_prod hn g (by omega)
    have hP := Pz_pos hn (le_refl (2 * n - 1))
    rcases Nat.eq_zero_or_pos (regs (2 * n) g).card with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul, zero_mul] at h4; exact absurd h4.symm hP.ne'
    · exact h0
  have hR' : (0 : ℝ) < (regs (2 * n) g).card := by exact_mod_cast hR
  have a1 := hback g hg1 hg2
  have a2 := hback (dg n - g) (by omega) (by omega)
  have a3 := (pair_identity hn (g := g) (by omega)).trans_le h3
  unfold Emu at a1 a2 a3
  rw [le_div_iff₀ hR'] at a1
  rw [← sum_compl_regs (N := 2 * n) (j := g) (by unfold dg at *; omega) (back n b (dg n - g - b)),
    ← card_compl_regs (N := 2 * n) (j := g) (by unfold dg at *; omega), le_div_iff₀ hR'] at a2
  rw [div_le_iff₀ hR'] at a3
  have h6 := two_factors (regs (2 * n) g) (ff (2 * n) g) (fun G => ff (2 * n) (dg n - g) Gᶜ) (back n b (g - b))
    (fun G => back n b (dg n - g - b) Gᶜ) hε hε1
    (fun G _ => ⟨back_nonneg hn (by omega) _ _, back_le_one _ _, by
      have := back_le_ff (n := n) (b := b) hn (g - b) (by omega) G
      rwa [show b + (g - b) = g by omega] at this⟩)
    (fun G _ => ⟨back_nonneg hn (by omega) _ _, back_le_one _ _, by
      have := back_le_ff (n := n) (b := b) hn (dg n - g - b) (by omega) Gᶜ
      rwa [show b + (dg n - g - b) = dg n - g by omega] at this⟩)
    a1 a2 a3 hη0.le
  refine h6.trans_eq ?_
  rw [hη]; field_simp

end

end DenseHost
