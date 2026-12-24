module

public import HamiltonDecompositions.LowerChain

/-!
# The lower bound `HD(K_{2n+1}) / P_{2n} ≥ 1 - o(1)`

Port of `Sequential/Lower.lean` of the project `oneFactorizations`. No coupling: we follow the law of the graph along
the sequential process, weighted by `w_j = (1 - |Z/z_{2j} - 1|)^+`, and compare it with the uniform law on regular
graphs. The index counts the colours; after `m` colours have been removed the degree is `2(n - m)`.
-/

@[expose] public section

namespace HamiltonDecompositions.Low

open Finset Filter
open OneFactorizations (regs Emu)
open HamiltonDecompositions.SmallDeg (reg_avoid zbar_bounds facts_bounds mean_bounds er)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

variable {n j m : ℕ}

/-- `E_{μ_j} |Z/z_j - 1|`. -/
def er1 (n j : ℕ) : ℝ := Emu (2 * n + 1) (2 * j) fun G => |(Z G : ℝ) / zbar (2 * n + 1) j - 1|

/-- The uniform law on `j`-regular graphs. -/
def mu (n j : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) : ℝ :=
  if G ∈ regs (2 * n + 1) (2 * j) then ((regs (2 * n + 1) (2 * j)).card : ℝ)⁻¹ else 0

def wt (n j : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) : ℝ :=
  max 0 (1 - |(Z G : ℝ) / zbar (2 * n + 1) j - 1|)

/-- The weighted law of the graph after `m` colours have been removed. -/
def rho (n : ℕ) : ℕ → SimpleGraph (Fin (2 * n + 1)) → ℝ
  | 0 => fun G => if G = ⊤ then 1 else 0
  | m + 1 => T fun G => wt n (n - m) G * rho n m G

def mass (n m : ℕ) : ℝ := ∑ G, rho n m G

/-- The part of `rho` exceeding the uniform law. -/
def ex (n m : ℕ) : ℝ := ∑ G, max 0 (rho n m G - mu n (n - m) G)

lemma wt_nonneg (G : SimpleGraph (Fin (2 * n + 1))) : 0 ≤ wt n j G := le_max_left _ _

lemma wt_le_one (G : SimpleGraph (Fin (2 * n + 1))) : wt n j G ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg ((Z G : ℝ) / zbar (2 * n + 1) j - 1)])

lemma wt_of_Z_zero {G : SimpleGraph (Fin (2 * n + 1))} (h : Z G = 0) : wt n j G = 0 := by
  simp [wt, h]

lemma rho_nonneg : ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * n + 1))), 0 ≤ rho n m G
  | 0, G => by simp only [rho]; split <;> norm_num
  | m + 1, G => T_nonneg (fun H => mul_nonneg (wt_nonneg H) (rho_nonneg m H)) G

lemma mu_nonneg (G : SimpleGraph (Fin (2 * n + 1))) : 0 ≤ mu n j G := by
  unfold mu; split <;> positivity

lemma sum_mu_mul (g : SimpleGraph (Fin (2 * n + 1)) → ℝ) : ∑ G, mu n j G * g G = Emu (2 * n + 1) (2 * j) g := by
  unfold mu Emu
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, inv_mul_eq_div]

lemma rho_support : ∀ m ≤ n, ∀ G, G ∉ regs (2 * n + 1) (2 * (n - m)) → rho n m G = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ G hG
    rw [Nat.sub_zero, regs_top, mem_singleton] at hG
    simp [rho, hG]
  | succ m ih =>
    intro hm G hG
    refine T_support (j := n - (m + 1)) (fun H hH => ?_) hG
    rw [show n - (m + 1) + 1 = n - m by omega] at hH
    rw [ih (by omega) H hH, mul_zero]

/-! ## The product inequality -/

lemma col_top : Col n (⊤ : SimpleGraph (Fin (2 * n + 1))) = numHamiltonDecompositions n := by
  have h := sum_Col (N := 2 * n + 1) n
  rw [regs_top, sum_singleton] at h
  rw [← card_facts_top]
  exact_mod_cast h

lemma sum_rho_ff_le : ∀ m ≤ n,
    ∑ G, rho n m G * ff (2 * n + 1) (n - m) G ≤
      (numHamiltonDecompositions n : ℝ) / Pz (2 * n + 1) n := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [rho, Nat.sub_zero, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' univ, if_pos (mem_univ _), ff, col_top]
  | succ m ih =>
    intro hm
    refine le_trans ?_ (ih (by omega))
    obtain ⟨i, hi⟩ : ∃ i, n - m = i + 1 := ⟨n - m - 1, by omega⟩
    have hi' : n - (m + 1) = i := by omega
    rw [hi', hi]
    change ∑ G, T (fun H => wt n (n - m) H * rho n m H) G * ff (2 * n + 1) i G ≤ _
    rw [sum_T_mul, hi]
    refine sum_le_sum fun G _ => ?_
    have hz : 0 < zbar (2 * n + 1) (i + 1) := zbar_pos (by omega) (by omega)
    have hP : 0 < Pz (2 * n + 1) i := Pz_pos (by omega)
    have hPs : Pz (2 * n + 1) (i + 1) = Pz (2 * n + 1) i * zbar (2 * n + 1) (i + 1) := by
      unfold Pz; rw [prod_Icc_succ_top (by omega)]
    have hsum : ∑ F ∈ PM G, ff (2 * n + 1) i (G \ F)
        = zbar (2 * n + 1) (i + 1) * ff (2 * n + 1) (i + 1) G := by
      unfold ff
      rw [← sum_div, hPs, Col_succ, Nat.cast_sum]
      field_simp
    rw [hsum]
    have hff : 0 ≤ ff (2 * n + 1) (i + 1) G := by
      unfold ff; rw [hPs]; positivity
    have key : wt n (i + 1) G / Z G * zbar (2 * n + 1) (i + 1) ≤ 1 := by
      rcases eq_or_ne (Z G) 0 with h0 | h0
      · simp [wt_of_Z_zero h0]
      have hZ : (0 : ℝ) < Z G := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hw : wt n (i + 1) G ≤ Z G / zbar (2 * n + 1) (i + 1) := by
        refine max_le (by positivity) ?_
        have := neg_abs_le ((Z G : ℝ) / zbar (2 * n + 1) (i + 1) - 1)
        have := le_abs_self (1 - (Z G : ℝ) / zbar (2 * n + 1) (i + 1))
        rw [abs_sub_comm] at this
        linarith
      rw [div_mul_eq_mul_div, div_le_one hZ]
      rwa [le_div_iff₀ hz] at hw
    have hmul := mul_le_mul_of_nonneg_right key (mul_nonneg (rho_nonneg m G) hff)
    rw [one_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    ring

/-! ## One step of the chain -/

lemma mass_succ (m : ℕ) : mass n (m + 1) = ∑ G, wt n (n - m) G * rho n m G := by
  refine sum_T_eq fun G h => ?_
  rw [wt_of_Z_zero h, zero_mul]

lemma mass_antitone (m : ℕ) : mass n (m + 1) ≤ mass n m := by
  rw [mass_succ]
  exact sum_le_sum fun G _ => mul_le_of_le_one_left (rho_nonneg m G) (wt_le_one G)

/-- The image of the uniform law is close to the uniform law of the next degree. -/
lemma T_mu {i : ℕ} (hi : i + 1 ≤ n) :
    ∑ K, |T (mu n (i + 1)) K - mu n i K| ≤ er1 n (i + 1) + er1 n (n - i) := by
  have hz : 0 < zbar (2 * n + 1) (i + 1) := zbar_pos (by omega) hi
  have hz' : 0 < zbar (2 * n + 1) (n - i) := zbar_pos (by omega) (Nat.sub_le _ _)
  have hR : ∀ k : ℕ, 0 < zbar (2 * n + 1) k → ((regs (2 * n + 1) (2 * k)).card : ℝ) ≠ 0 := by
    intro k hk h
    unfold zbar Emu at hk
    rw [h, div_zero] at hk
    exact lt_irrefl _ hk
  set A : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G =>
    mu n (i + 1) G * ((Z G : ℝ) / zbar (2 * n + 1) (i + 1)) with hA
  have hA1 : ∑ G, A G = 1 := by
    rw [hA, sum_mu_mul]
    have h1 : Emu (2 * n + 1) (2 * (i + 1)) (fun G => (Z G : ℝ) / zbar (2 * n + 1) (i + 1))
        = zbar (2 * n + 1) (i + 1) / zbar (2 * n + 1) (i + 1) := by
      conv_rhs => arg 1; unfold zbar Emu
      unfold Emu
      rw [← sum_div, div_right_comm]
    rw [h1, div_self hz.ne']
  -- the image of the size-biased law
  have hTA : ∀ K, T A K = if K ∈ regs (2 * n + 1) (2 * i) then
      (Z Kᶜ : ℝ) / (((regs (2 * n + 1) (2 * (i + 1))).card : ℝ) * zbar (2 * n + 1) (i + 1)) else 0 := by
    intro K
    rw [T_eq_sum]
    split
    · rename_i hK
      have : ∀ F ∈ PM Kᶜ, A (K ⊔ F) / Z (K ⊔ F)
          = (((regs (2 * n + 1) (2 * (i + 1))).card : ℝ) * zbar (2 * n + 1) (i + 1))⁻¹ := by
        intro F hF
        have hmem : K ⊔ F ∈ regs (2 * n + 1) (2 * (i + 1)) := sup_regs hK hF
        have hZ : (Z (K ⊔ F) : ℝ) ≠ 0 := by
          exact_mod_cast (card_pos.2 ⟨F, (sup_sdiff_mem hF).1⟩).ne'
        simp only [hA, mu, if_pos hmem]
        rw [mul_inv]
        field_simp
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, card_PM, div_eq_mul_inv]
    · rename_i hK
      refine sum_eq_zero fun F hF => ?_
      have hmem : K ⊔ F ∉ regs (2 * n + 1) (2 * (i + 1)) := by
        intro h
        have := sdiff_regs h (sup_sdiff_mem hF).1
        rw [(sup_sdiff_mem hF).2] at this
        exact hK this
      simp [hA, mu, hmem]
  have htot : ∑ K ∈ regs (2 * n + 1) (2 * i), (Z Kᶜ : ℝ)
      = ((regs (2 * n + 1) (2 * (i + 1))).card : ℝ) * zbar (2 * n + 1) (i + 1) := by
    have h := sum_T_eq (ρ := A) (fun G h => by simp [hA, h])
    rw [hA1] at h
    simp only [hTA] at h
    rw [sum_ite_mem, univ_inter, ← sum_div, div_eq_one_iff_eq] at h
    · exact h
    · exact mul_ne_zero (hR _ hz) hz.ne'
  have hcompl := sum_compl (n := n) (j := i) (by omega)
    (fun H => (Z H : ℝ))
  have hcard := card_compl (n := n) (j := i) (by omega)
  have htot' : ((regs (2 * n + 1) (2 * (i + 1))).card : ℝ) * zbar (2 * n + 1) (i + 1)
      = ((regs (2 * n + 1) (2 * (n - i))).card : ℝ) * zbar (2 * n + 1) (n - i) := by
    rw [← htot, hcompl]
    unfold zbar Emu
    rw [mul_div_cancel₀ _ (hR _ hz')]
  have h2 : ∑ K, |T A K - mu n i K| = er1 n (n - i) := by
    have hpt : ∀ K, |T A K - mu n i K| = if K ∈ regs (2 * n + 1) (2 * i) then
        ((regs (2 * n + 1) (2 * (n - i))).card : ℝ)⁻¹ *
          |(Z Kᶜ : ℝ) / zbar (2 * n + 1) (n - i) - 1| else 0 := by
      intro K
      rw [hTA]
      unfold mu
      split
      · rw [htot', hcard]
        have hRpos : (0 : ℝ) < ((regs (2 * n + 1) (2 * (n - i))).card : ℝ)⁻¹ :=
          inv_pos.2 (lt_of_le_of_ne (Nat.cast_nonneg _) (hR _ hz').symm)
        rw [← abs_of_pos hRpos, ← abs_mul, abs_of_pos hRpos]
        congr 1
        rw [mul_sub, mul_one, inv_mul_eq_div, div_div, mul_comm (zbar _ _)]
      · simp
    simp only [hpt]
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    rw [sum_compl (n := n) (j := i) (by omega)
      (fun H => |(Z H : ℝ) / zbar (2 * n + 1) (n - i) - 1|)]
    unfold er1 Emu
    rw [inv_mul_eq_div]
  have h1 : ∑ K, |T (mu n (i + 1)) K - T A K| ≤ er1 n (i + 1) := by
    set D : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => |mu n (i + 1) G - A G| with hD
    have hpt : ∀ K, |T (mu n (i + 1)) K - T A K| ≤ T D K := by
      intro K
      rw [abs_sub_le_iff]
      constructor
      · rw [sub_le_iff_le_add', ← T_add]
        refine T_mono (fun G => ?_) K
        have := le_abs_self (mu n (i + 1) G - A G)
        simp only [hD]; linarith
      · rw [sub_le_iff_le_add', ← T_add]
        refine T_mono (fun G => ?_) K
        have := neg_abs_le (mu n (i + 1) G - A G)
        simp only [hD]; linarith
    refine (sum_le_sum fun K _ => hpt K).trans ((sum_T_le fun G => abs_nonneg _).trans_eq ?_)
    unfold er1
    rw [← sum_mu_mul]
    refine sum_congr rfl fun G _ => ?_
    have : D G = mu n (i + 1) G * |1 - (Z G : ℝ) / zbar (2 * n + 1) (i + 1)| := by
      conv_rhs => arg 1; rw [← abs_of_nonneg (mu_nonneg (n := n) (j := i + 1) G)]
      rw [← abs_mul, mul_sub, mul_one]
    change D G = _
    rw [this, abs_sub_comm]
  calc ∑ K, |T (mu n (i + 1)) K - mu n i K|
      ≤ ∑ K, (|T (mu n (i + 1)) K - T A K| + |T A K - mu n i K|) :=
        sum_le_sum fun K _ => abs_sub_le _ _ _
    _ ≤ er1 n (i + 1) + er1 n (n - i) := by rw [sum_add_distrib, h2]; linarith

lemma step {m : ℕ} (hm : m + 1 ≤ n) :
    ex n (m + 1) - mass n (m + 1) ≤
      ex n m - mass n m + (2 * er1 n (n - m) + er1 n (m + 1)) := by
  obtain ⟨i, hi⟩ : ∃ i, n - m = i + 1 := ⟨n - m - 1, by omega⟩
  have hi' : n - (m + 1) = i := by omega
  have hmi : n - i = m + 1 := by omega
  set ν : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => wt n (i + 1) G * rho n m G with hν
  have hmass : mass n (m + 1) = ∑ G, ν G := by rw [mass_succ, hi]
  have hrho : rho n (m + 1) = T ν := by simp only [rho, hi, hν]
  have a : (∑ G, max 0 (ν G - mu n (i + 1) G)) + (mass n m - mass n (m + 1))
      ≤ ex n m + er1 n (i + 1) := by
    rw [hmass]
    unfold mass ex er1
    rw [← sum_mu_mul, hi, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun G _ => ?_
    have h1 := rho_nonneg (n := n) m G
    have h2 := mu_nonneg (n := n) (j := i + 1) G
    have h3 := wt_nonneg (n := n) (j := i + 1) G
    have h4 := wt_le_one (n := n) (j := i + 1) G
    have h5 : 1 - wt n (i + 1) G ≤ |(Z G : ℝ) / zbar (2 * n + 1) (i + 1) - 1| := by
      have := le_max_right 0 (1 - |(Z G : ℝ) / zbar (2 * n + 1) (i + 1) - 1|)
      unfold wt; linarith
    have h6 := le_max_left 0 (rho n m G - mu n (i + 1) G)
    have h7 := le_max_right 0 (rho n m G - mu n (i + 1) G)
    have h8 := mul_le_mul_of_nonneg_left h5 h2
    have h9 := mul_le_mul_of_nonneg_left (show rho n m G ≤
      mu n (i + 1) G + max 0 (rho n m G - mu n (i + 1) G) by linarith)
      (sub_nonneg.2 h4)
    have h10 := mul_nonneg h3 h6
    have h11 := mul_nonneg h2 (abs_nonneg ((Z G : ℝ) / zbar (2 * n + 1) (i + 1) - 1))
    simp only [hν]
    rcases le_total (wt n (i + 1) G * rho n m G - mu n (i + 1) G) 0 with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]
      have := mul_le_of_le_one_left h1 h4
      linarith
  have b : ex n (m + 1) ≤ (∑ G, max 0 (ν G - mu n (i + 1) G))
      + (er1 n (i + 1) + er1 n (m + 1)) := by
    have hT := T_mu (n := n) (i := i) (by omega)
    rw [hmi] at hT
    refine le_trans ?_ (add_le_add
      (sum_T_le (ρ := fun G => max 0 (ν G - mu n (i + 1) G)) fun G => le_max_left _ _) hT)
    unfold ex
    rw [hi', hrho, ← sum_add_distrib]
    refine sum_le_sum fun K _ => ?_
    have h1 : T ν K ≤ T (mu n (i + 1)) K + T (fun G => max 0 (ν G - mu n (i + 1) G)) K := by
      rw [← T_add]
      refine T_mono (fun G => ?_) K
      have := le_max_right 0 (ν G - mu n (i + 1) G)
      linarith
    refine max_le (add_nonneg (T_nonneg (fun G => le_max_left _ _) K) (abs_nonneg _)) ?_
    have := le_abs_self (T (mu n (i + 1)) K - mu n i K)
    linarith
  rw [hi]
  linarith

/-! ## Telescoping -/

lemma er1_nonneg (n j : ℕ) : 0 ≤ er1 n j :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

lemma telescope {b : ℕ} (hb : b + b ≤ n) :
    ex n (n - b) - mass n (n - b) ≤
      ex n b - mass n b + 3 * ∑ i ∈ Icc b (n - b), er1 n i := by
  have key : ∀ m, b ≤ m → m ≤ n - b → ex n m - mass n m ≤
      ex n b - mass n b + ∑ i ∈ Ico b m, (2 * er1 n (n - i) + er1 n (i + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      intro h
      rw [sum_Ico_succ_top hm]
      linarith [ih (by omega), step (n := n) (m := m) (by omega)]
  refine (key _ (by omega) le_rfl).trans (add_le_add le_rfl ?_)
  have reindex : ∀ f : ℕ → ℕ, Set.InjOn f (Ico b (n - b)) →
      (∀ i ∈ Ico b (n - b), f i ∈ Icc b (n - b)) →
      ∑ i ∈ Ico b (n - b), er1 n (f i) ≤ ∑ i ∈ Icc b (n - b), er1 n i := by
    intro f hf hmem
    rw [← sum_image hf]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmem) fun _ _ _ => er1_nonneg _ _
  have h1 := reindex (fun i => n - i)
    (fun x hx y hy h => by
      simp only [coe_Ico, Set.mem_Ico] at hx hy h
      omega)
    (fun i hi => by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
  have h2 := reindex (fun i => i + 1) (fun x _ y _ h => Nat.add_right_cancel h)
    (fun i hi => by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
  rw [sum_add_distrib, ← mul_sum]
  linarith

/-! ## The first `b` steps -/

lemma mass_zero : mass n 0 = 1 := by
  unfold mass
  simp only [rho]
  rw [sum_ite_eq' univ, if_pos (mem_univ _)]

lemma mass_first {b : ℕ} (hK : 100 * (2 * b + 1) ≤ 2 * n + 1) (her : 2 * er (2 * n + 1) b ≤ 1) 
    (her' : 4 * er (2 * n + 1) b ≤ 1) : ∀ m ≤ b, (1 - 4 * er (2 * n + 1) b) ^ m ≤ mass n m := by
  have hA : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos (by omega)
  have her0 : 0 ≤ er (2 * n + 1) b := by unfold er; positivity
  intro m
  induction m with
  | zero => intro _; rw [mass_zero, pow_zero]
  | succ m ih =>
    intro hm
    have hmd : m ≤ n := by omega
    rw [pow_succ', mass_succ]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans ?_
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun G _ => ?_
    by_cases hG : G ∈ regs (2 * n + 1) (2 * (n - m))
    swap
    · rw [rho_support m hmd G hG]; simp
    refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg m G)
    have hH : Gᶜ ∈ regs (2 * n + 1) (2 * m) := by
      have h := compl_mem (j := n - m) (Nat.sub_le _ _) hG
      rwa [show n - (n - m) = m by omega] at h
    have h1 := reg_avoid (K := b) (i := m) (by omega) hK hH
    rw [compl_compl] at h1
    have h2 := zbar_bounds (K := b) hK (i := m) (by omega)
    have hz : 0 < zbar (2 * n + 1) (n - m) :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA) h2.1
    have hc : Real.exp (2 * er (2 * n + 1) b) - 1 ≤ 4 * er (2 * n + 1) b := by
      have h := Real.abs_exp_sub_one_le (x := 2 * er (2 * n + 1) b) (by rw [abs_of_nonneg] <;> linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ 2 * er (2 * n + 1) b)] at h
      linarith [le_abs_self (Real.exp (2 * er (2 * n + 1) b) - 1)]
    have hup : (Z G : ℝ) / zbar (2 * n + 1) (n - m) ≤ Real.exp (2 * er (2 * n + 1) b) := by
      rw [div_le_iff₀ hz]
      refine h1.2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2.1 (Real.exp_pos _).le))
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlo : Real.exp (-(2 * er (2 * n + 1) b)) ≤ (Z G : ℝ) / zbar (2 * n + 1) (n - m) := by
      rw [le_div_iff₀ hz]
      refine (mul_le_mul_of_nonneg_left h2.2 (Real.exp_pos _).le).trans (le_trans (le_of_eq ?_) h1.1)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlo' := Real.add_one_le_exp (-(2 * er (2 * n + 1) b))
    refine le_trans ?_ (le_max_right _ _)
    have : |(Z G : ℝ) / zbar (2 * n + 1) (n - m) - 1| ≤ 4 * er (2 * n + 1) b := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-- `∏_{i<m}` of the inverse lower bounds for the number of Hamilton cycles. -/
def Cm (n b m : ℕ) : ℝ :=
  ∏ i ∈ range m, (Real.exp (-(2 * (i : ℝ)) - er (2 * n + 1) b) * (hams (2 * n + 1)).card)⁻¹

lemma Cm_nonneg (n b m : ℕ) : 0 ≤ Cm n b m := prod_nonneg fun _ _ => by positivity

lemma col_zero_bot : Col 0 (⊥ : SimpleGraph (Fin (2 * n + 1))) = 1 := by
  unfold Col
  rw [card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext F
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact fun _ => funext fun i => i.elim0
  · rintro rfl
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    ext u v
    rw [union_adj]
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun h => h.elim⟩

lemma rho_le_col {b : ℕ} (hK : 100 * (2 * b + 1) ≤ 2 * n + 1) : ∀ m ≤ b, ∀ G,
    rho n m G ≤ Cm n b m * Col m Gᶜ := by
  have hA : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos (by omega)
  intro m
  induction m with
  | zero =>
    intro _ G
    simp only [rho, Cm, prod_range_zero, one_mul]
    split
    · rename_i h
      rw [h, compl_top, col_zero_bot, Nat.cast_one]
    · exact Nat.cast_nonneg _
  | succ m ih =>
    intro hm K
    have hmd : m ≤ n := by omega
    refine (T_mono (ρ' := rho n m) (fun G =>
      mul_le_of_le_one_left (rho_nonneg m G) (wt_le_one G)) K).trans ?_
    rw [T_eq_sum, Col_succ, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun F _ => ?_
    have hcompl : (K ⊔ F)ᶜ = Kᶜ \ F := by rw [compl_sup, sdiff_eq]
    have hC : Cm n b (m + 1) = Cm n b m *
        (Real.exp (-(2 * (m : ℝ)) - er (2 * n + 1) b) * (hams (2 * n + 1)).card)⁻¹ := by
      unfold Cm; rw [prod_range_succ]
    by_cases hG : K ⊔ F ∈ regs (2 * n + 1) (2 * (n - m))
    swap
    · rw [rho_support m hmd _ hG, zero_div]
      exact mul_nonneg (Cm_nonneg _ _ _) (Nat.cast_nonneg _)
    have hH : (K ⊔ F)ᶜ ∈ regs (2 * n + 1) (2 * m) := by
      have h := compl_mem (j := n - m) (Nat.sub_le _ _) hG
      rwa [show n - (n - m) = m by omega] at h
    have h1 := (reg_avoid (K := b) (i := m) (by omega) hK hH).1
    rw [compl_compl] at h1
    have h2 := ih (by omega) (K ⊔ F)
    rw [hcompl] at h2
    rw [hC, div_eq_mul_inv]
    refine (mul_le_mul h2 (inv_anti₀ (mul_pos (Real.exp_pos _) hA) h1) (by positivity)
      (mul_nonneg (Cm_nonneg _ _ _) (Nat.cast_nonneg _))).trans_eq ?_
    ring

/-- `C_b |facts| ≤ e^{2 b er}`. -/
lemma Cm_facts {b : ℕ} (hK : 100 * (2 * b + 1) ≤ 2 * n + 1) :
    Cm n b b * (facts (2 * n + 1) b).card ≤ Real.exp (2 * (b : ℝ) * er (2 * n + 1) b) := by
  have hA : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos (by omega)
  have hC : Cm n b b = Real.exp ((b : ℝ) * (b - 1) + b * er (2 * n + 1) b) /
      ((hams (2 * n + 1)).card : ℝ) ^ b := by
    unfold Cm
    have : ∀ i ∈ range b, (Real.exp (-(2 * (i : ℝ)) - er (2 * n + 1) b) * (hams (2 * n + 1)).card)⁻¹
        = Real.exp (2 * (i : ℝ) + er (2 * n + 1) b) * ((hams (2 * n + 1)).card : ℝ)⁻¹ := by
      intro i _
      rw [mul_inv, ← Real.exp_neg]; congr 2; ring
    rw [prod_congr rfl this, prod_mul_distrib, ← Real.exp_sum, prod_const, card_range,
      sum_add_distrib, TwoBlk.sum_range_two_mul, sum_const, card_range, nsmul_eq_mul, inv_pow]
    simp only [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left ((facts_bounds hK b le_rfl).2) (Cm_nonneg _ _ _)).trans_eq ?_
  rw [hC, div_mul_eq_mul_div, mul_comm (((hams (2 * n + 1)).card : ℝ) ^ b), ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hA.ne'), ← Real.exp_add]
  congr 1; ring

/-- The excess after `b` steps, from the second moment at degree `b`. -/
lemma ex_first {b : ℕ} (hb : b ≤ n) (hK : 100 * (2 * b + 1) ≤ 2 * n + 1) {v : ℝ}
    (hv : Emu (2 * n + 1) (2 * b) (fun G => (ff (2 * n + 1) b G - 1) ^ 2) = v) (hv1 : Real.sqrt v < 1)
    (hP : 0 < Pz (2 * n + 1) b) (hR : 0 < (regs (2 * n + 1) (2 * b)).card) :
    ex n b ≤ Real.exp (2 * (b : ℝ) * er (2 * n + 1) b) / (1 - Real.sqrt v) * Real.sqrt v +
      max 0 (Real.exp (2 * (b : ℝ) * er (2 * n + 1) b) / (1 - Real.sqrt v) - 1) := by
  set R : ℝ := ((regs (2 * n + 1) (2 * b)).card : ℝ) with hRdef
  have hR' : 0 < R := by rw [hRdef]; exact_mod_cast hR
  set s := Real.sqrt v with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have habs : (∑ G ∈ regs (2 * n + 1) (2 * b), |ff (2 * n + 1) b G - 1|) / R ≤ s := by
    refine (OneFactorizations.abs_avg_le _ _).trans_eq ?_
    rw [hs, ← hv]; rfl
  have hfacts : ∑ G ∈ regs (2 * n + 1) (2 * b), ff (2 * n + 1) b G
      = (facts (2 * n + 1) b).card / Pz (2 * n + 1) b := by
    unfold ff
    rw [← sum_div, sum_Col]
  set a : ℝ := (facts (2 * n + 1) b).card / Pz (2 * n + 1) b / R with ha
  have ha1 : 1 - s ≤ a := by
    have h1 : |a - 1| ≤ s := by
      have e : a - 1 = (∑ G ∈ regs (2 * n + 1) (2 * b), (ff (2 * n + 1) b G - 1)) / R := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, hfacts, ← hRdef,
          div_self hR'.ne']
      rw [e, abs_div, abs_of_pos hR']
      exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hR'.le).trans habs
    linarith [(abs_le.1 h1).1]
  set κ : ℝ := Cm n b b * Pz (2 * n + 1) b * R with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg (Cm_nonneg _ _ _) hP.le) hR'.le
  set κ' : ℝ := Real.exp (2 * (b : ℝ) * er (2 * n + 1) b) / (1 - s) with hκ'
  have hκκ : κ ≤ κ' := by
    rw [hκ', le_div_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_left ha1 hκ0).trans (le_trans (le_of_eq ?_) (Cm_facts hK))
    rw [hκ, ha]
    field_simp
  have hcard : (regs (2 * n + 1) (2 * (n - b))).card = (regs (2 * n + 1) (2 * b)).card := by
    have h := card_compl (j := b) hb
    exact h.symm
  have hpt : ∀ G, max 0 (rho n b G - mu n (n - b) G) ≤
      if G ∈ regs (2 * n + 1) (2 * (n - b)) then
        R⁻¹ * (κ' * |ff (2 * n + 1) b Gᶜ - 1| + max 0 (κ' - 1)) else 0 := by
    intro G
    have hnn : 0 ≤ R⁻¹ * (κ' * |ff (2 * n + 1) b Gᶜ - 1| + max 0 (κ' - 1)) :=
      mul_nonneg (inv_nonneg.2 hR'.le)
        (add_nonneg (mul_nonneg (hκ0.trans hκκ) (abs_nonneg _)) (le_max_left _ _))
    split
    swap
    · rename_i hG
      rw [rho_support b hb G hG]
      unfold mu; rw [if_neg hG, sub_zero, max_self]
    rename_i hG
    refine max_le hnn ?_
    have h1 := rho_le_col hK b le_rfl G
    have h2 : (Col b Gᶜ : ℝ) = ff (2 * n + 1) b Gᶜ * Pz (2 * n + 1) b := by
      unfold ff; rw [div_mul_cancel₀ _ hP.ne']
    have h3 : Cm n b b * (Col b Gᶜ : ℝ) = R⁻¹ * (κ * ff (2 * n + 1) b Gᶜ) := by
      rw [h2, hκ]; field_simp
    have h4 : mu n (n - b) G = R⁻¹ * 1 := by
      unfold mu; rw [if_pos hG, hcard, mul_one]
    rw [h4]
    refine (sub_le_sub_right (h1.trans_eq h3) _).trans ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR'.le)
    have hf0 : 0 ≤ ff (2 * n + 1) b Gᶜ := by unfold ff; positivity
    have h5 := mul_le_mul_of_nonneg_right hκκ hf0
    have h6 := mul_le_mul_of_nonneg_left (le_abs_self (ff (2 * n + 1) b Gᶜ - 1)) (hκ0.trans hκκ)
    have h7 := le_max_right 0 (κ' - 1)
    linarith
  refine (sum_le_sum fun G _ => hpt G).trans ?_
  rw [sum_ite_mem, univ_inter, ← mul_sum,
    sum_compl (j := n - b) (Nat.sub_le _ _)
      (fun H => κ' * |ff (2 * n + 1) b H - 1| + max 0 (κ' - 1)),
    show n - (n - b) = b by omega,
    sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_add, ← hRdef,
    inv_mul_cancel_left₀ hR'.ne']
  refine add_le_add ?_ le_rfl
  rw [mul_left_comm, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left habs (hκ0.trans hκκ)

/-! ## The end of the chain -/

lemma final_bound {b : ℕ} (hb : b ≤ n) {δ v : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hv : Emu (2 * n + 1) (2 * b) (fun G => (ff (2 * n + 1) b G - 1) ^ 2) = v) :
    (1 - δ) * (mass n (n - b) - (v / δ ^ 2 + ex n (n - b))) ≤
      (numHamiltonDecompositions n : ℝ) / Pz (2 * n + 1) n := by
  have hm : n - b ≤ n := Nat.sub_le _ _
  have hdb : n - (n - b) = b := by omega
  have h := sum_rho_ff_le _ hm
  rw [hdb] at h
  refine le_trans ?_ h
  have hff : ∀ G, 0 ≤ ff (2 * n + 1) b G := by
    intro G
    have : 0 ≤ Pz (2 * n + 1) b := (Pz_pos hb).le
    unfold ff; positivity
  set bad : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G =>
    (ff (2 * n + 1) b G - 1) ^ 2 / δ ^ 2 with hbad
  have hbad0 : ∀ G, 0 ≤ bad G := fun G => by positivity
  have hsplit : ∀ G, rho n (n - b) G * bad G ≤
      mu n b G * bad G + max 0 (rho n (n - b) G - mu n b G) * bad G := by
    intro G
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hbad0 G)
    linarith [le_max_right 0 (rho n (n - b) G - mu n b G)]
  -- split according to whether `ff` is close to one
  have hpt : ∀ G, (1 - δ) * (rho n (n - b) G -
        (mu n b G * bad G + max 0 (rho n (n - b) G - mu n b G)))
      ≤ rho n (n - b) G * ff (2 * n + 1) b G := by
    intro G
    have hr := rho_nonneg (n := n) (n - b) G
    have hmu := mu_nonneg (n := n) (j := b) G
    have hR := mul_nonneg hr (hff G)
    have hex := le_max_left 0 (rho n (n - b) G - mu n b G)
    have hmb := mul_nonneg hmu (hbad0 G)
    rcases le_or_gt (1 - δ) (ff (2 * n + 1) b G) with hg | hg
    · have h1 := mul_le_mul_of_nonneg_left hg hr
      have h2 := mul_nonneg (sub_nonneg.2 hδ1) (add_nonneg hmb hex)
      linarith
    · have h1 : 1 ≤ bad G := by
        simp only [hbad]
        rw [one_le_div (by positivity)]
        nlinarith
      have h2 : rho n (n - b) G ≤
          mu n b G * bad G + max 0 (rho n (n - b) G - mu n b G) := by
        have := le_mul_of_one_le_right hmu h1
        linarith [le_max_right 0 (rho n (n - b) G - mu n b G)]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hδ1) ?_) hR
      linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun G _ => hpt G)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_mu_mul]
  have e1 : Emu (2 * n + 1) (2 * b) bad = v / δ ^ 2 := by
    unfold Emu at hv ⊢
    simp only [hbad]
    rw [← sum_div, div_right_comm, hv]
  have e2 : ex n (n - b) = ∑ G, max 0 (rho n (n - b) G - mu n b G) := by
    unfold ex; rw [hdb]
  rw [e1, e2]
  rfl

/-! ## Asymptotics -/

lemma tendsto_b_er : Tendsto (fun n => (bsize n : ℝ) * er (2 * n + 1) (bsize n)) atTop (𝓝 0) := by
  have h := (TwoBlk.tendsto_pow_bsize_div (p := 3) (by norm_num)).const_mul 549
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold er; positivity) ?_ h
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1] with n hb
  have hb1 : (1 : ℝ) ≤ bsize n := by exact_mod_cast hb
  unfold er
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have a : (2 * (bsize n : ℝ) + 1) ^ 2 ≤ (3 * bsize n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (bsize n : ℝ))]

lemma eventually_b_small : ∀ᶠ n in atTop, 100 * (2 * bsize n + 1) ≤ 2 * n + 1 ∧ bsize n + bsize n ≤ n := by
  filter_upwards [mul_bsize_le 500, eventually_ge_atTop 1000] with n h1 h2
  omega

theorem stepLower : StepLower := by
  intro _ small conc ε0 hε0
  obtain ⟨ε, hε, hε1, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε0 :=
    ⟨min ε0 1, lt_min hε0 one_pos, min_le_right _ _, min_le_left _ _⟩
  -- the second moment at degree `2b`
  set v : ℕ → ℝ := fun n => Emu (2 * n + 1) (2 * (bsize n)) fun G => (ff (2 * n + 1) (bsize n) G - 1) ^ 2
    with hv
  have hvlim : Tendsto v atTop (𝓝 0) := TwoBlk.tendsto_vb small
  have hs : Tendsto (fun n => Real.sqrt (v n)) atTop (𝓝 0) := by
    simpa using hvlim.sqrt
  have hber := tendsto_b_er
  have her : Tendsto (fun n => er (2 * n + 1) (bsize n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold er; positivity) ?_ hber
    filter_upwards [tendsto_bsize.eventually_ge_atTop 1] with n hb
    exact le_mul_of_one_le_left (by unfold er; positivity) (by exact_mod_cast hb)
  -- the upper bound for the excess after `b` steps
  set κ : ℕ → ℝ := fun n => Real.exp (2 * (bsize n : ℝ) * er (2 * n + 1) (bsize n)) /
    (1 - Real.sqrt (v n)) with hκ
  have hκlim : Tendsto κ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 2 * (bsize n : ℝ) * er (2 * n + 1) (bsize n)) atTop (𝓝 0) := by
      have := hber.const_mul 2
      simp only [mul_zero] at this
      exact this.congr fun n => by ring
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    have h3 := h2.div (tendsto_const_nhds.sub hs) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simp only [Real.exp_zero, sub_zero, div_one] at h3
    exact h3
  set X : ℕ → ℝ := fun n => κ n * Real.sqrt (v n) + max 0 (κ n - 1) with hX
  have hXlim : Tendsto X atTop (𝓝 0) := by
    have h1 := hκlim.mul hs
    have h2 : Tendsto (fun n => max 0 (κ n - 1)) atTop (𝓝 (max 0 (1 - 1))) :=
      tendsto_const_nhds.max (hκlim.sub_const 1)
    have h3 := h1.add h2
    simp only [mul_zero, sub_self, max_self, add_zero] at h3
    exact h3
  set S : ℕ → ℝ := fun n => ∑ i ∈ Icc (bsize n) n, er1 n i with hS
  have hSlim : Tendsto S atTop (𝓝 0) := conc
  set δ : ℝ := ε / 3 with hδ
  set low : ℕ → ℝ := fun n => (1 - 4 * ((bsize n : ℝ) * er (2 * n + 1) (bsize n)))
    - 2 * X n - 6 * S n - v n / δ ^ 2 with hlow
  have hlowlim : Tendsto low atTop (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hber.const_mul 4)).sub
      (hXlim.const_mul 2)).sub (hSlim.const_mul 6) |>.sub (hvlim.div_const (δ ^ 2))
    simp only [mul_zero, sub_zero, zero_div] at h1
    exact h1
  filter_upwards [hlowlim.eventually_const_le (show 1 - ε / 3 < 1 by linarith),
    eventually_b_small, eventually_gt_atTop 0, hs.eventually_lt_const one_pos,
    her.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    tendsto_bsize.eventually_ge_atTop 1]
    with n hl hb hn hs1 her4 hb1
  obtain ⟨hK, hbd⟩ := hb
  set b := bsize n with hbdef
  have hbd' : b ≤ n := by omega
  have her0 : 0 ≤ er (2 * n + 1) b := by unfold er; positivity
  have hP : 0 < Pz (2 * n + 1) b := Pz_pos hbd'
  have hR : 0 < (regs (2 * n + 1) (2 * b)).card := by
    have h := zbar_pos (j := b) hb1 hbd'
    rcases Nat.eq_zero_or_pos (regs (2 * n + 1) (2 * b)).card with h0 | h0
    · unfold zbar Emu at h
      rw [h0, Nat.cast_zero, div_zero] at h
      exact absurd h (lt_irrefl _)
    · exact h0
  have hexb : ex n b ≤ X n := ex_first hbd' hK rfl hs1 hP hR
  have hM : 1 - 4 * ((b : ℝ) * er (2 * n + 1) b) ≤ mass n b := by
    refine le_trans ?_ (mass_first hK (by linarith) (by linarith) b le_rfl)
    have h := one_add_mul_le_pow (a := -(4 * er (2 * n + 1) b)) (by linarith) b
    rw [← sub_eq_add_neg] at h
    linarith
  have htel := telescope (b := b) hbd
  have hmono : mass n (n - b) ≤ mass n b :=
    antitone_nat_of_succ_le (f := mass n) mass_antitone (by omega : b ≤ n - b)
  have hex0 : 0 ≤ ex n (n - b) := sum_nonneg fun _ _ => le_max_left _ _
  have hfin := final_bound hbd' (δ := δ) (v := v n) (by positivity)
    (by rw [hδ]; linarith) rfl
  have hS' : ∑ i ∈ Icc b (n - b), er1 n i ≤ S n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) fun _ _ _ => er1_nonneg _ _
  have hle : low n ≤ mass n (n - b) - (v n / δ ^ 2 + ex n (n - b)) := by
    simp only [hlow, ← hbdef]
    linarith
  have h1 : (1 - δ) * (1 - ε / 3) ≤
      (numHamiltonDecompositions n : ℝ) / Pz (2 * n + 1) n :=
    (mul_le_mul_of_nonneg_left (hl.trans hle) (by rw [hδ]; linarith)).trans hfin
  refine le_trans ?_ h1
  rw [hδ]
  nlinarith [sq_nonneg ε]

end

end HamiltonDecompositions.Low

namespace HamiltonDecompositions

theorem stepLower : StepLower := Low.stepLower

end HamiltonDecompositions
