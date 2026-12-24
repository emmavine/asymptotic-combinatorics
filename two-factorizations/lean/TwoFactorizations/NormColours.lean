module

public import TwoFactorizations.Consistency

/-!
# The norm bound for a random set of colours

The step `NormTailColours`, proved. Adapted from `ColourNorm/NormColours.lean` of the library `OneFactorizations`. The
adjacency matrix of a 2-factor has row sums `2`, so a pair of words of length `m` counts at most `4^m N` closed walks.
-/

@[expose] public section

namespace TwoFactorizations.NormCol

open Finset Filter Matrix
open OneFactorizations (regs Ymat weight centred weight_nonneg abs_sum_weight_prod_le sum_doubled_le weight_mode
  sq_norm_mulVec_le)
open scoped Classical

noncomputable section

variable {N d : ℕ}

/-! ## Words of colours -/

/-- The adjacency matrix of a colour. -/
def adjM (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- The product of the adjacency matrices of the word `w`. -/
def wordM (F : Fin d → SimpleGraph (Fin N)) : {m : ℕ} → (Fin m → Fin d) → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | _ + 1, w => adjM (F (w 0)) * wordM F (Fin.tail w)

lemma wordM_succ (F : Fin d → SimpleGraph (Fin N)) {m : ℕ} (w : Fin (m + 1) → Fin d) :
    wordM F w = adjM (F (w 0)) * wordM F (Fin.tail w) := rfl

lemma wordM_nonneg (F : Fin d → SimpleGraph (Fin N)) : ∀ {m : ℕ} (w : Fin m → Fin d) (u v : Fin N), 0 ≤ wordM F w u v
  | 0, _, u, v => by
    unfold wordM; rw [Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, w, u, v => by
    unfold wordM; rw [Matrix.mul_apply]
    refine sum_nonneg fun x _ => mul_nonneg ?_ (wordM_nonneg F _ _ _)
    unfold adjM; rw [Matrix.of_apply]; split_ifs <;> norm_num

lemma adjM_row {G : SimpleGraph (Fin N)} (hG : G ∈ regs N 2) (u : Fin N) : ∑ v, adjM G u v = 2 := by
  unfold adjM
  simp only [Matrix.of_apply]
  rw [sum_boole]
  have : (univ.filter fun v => G.Adj u v).card = 2 := by rw [← mem_regs.1 hG u]
  exact_mod_cast this

/-- The number of walks with given colours from a vertex. -/
lemma wordM_row {F : Fin d → SimpleGraph (Fin N)} (hF : ∀ i, F i ∈ regs N 2) :
    ∀ {m : ℕ} (w : Fin m → Fin d) (u : Fin N), ∑ v, wordM F w u v = 2 ^ m
  | 0, _, u => by
    unfold wordM; simp [Matrix.one_apply]
  | m + 1, w, u => by
    unfold wordM
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, wordM_row hF]
    rw [← sum_mul, adjM_row (hF _)]
    ring

lemma wordM_le {F : Fin d → SimpleGraph (Fin N)} (hF : ∀ i, F i ∈ regs N 2) {m : ℕ} (w : Fin m → Fin d)
    (u v : Fin N) : wordM F w u v ≤ 2 ^ m := by
  rw [← wordM_row hF w u]
  exact single_le_sum (f := fun v => wordM F w u v) (fun _ _ => wordM_nonneg F w _ _) (mem_univ v)

/-- The weighted sum of the colour matrices. -/
def colourMatrix (F : Fin d → SimpleGraph (Fin N)) (a : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v => ∑ c, a c * adjM (F c) u v

theorem colourMatrix_pow (F : Fin d → SimpleGraph (Fin N)) (a : Fin d → ℝ) : ∀ (m : ℕ) (u v : Fin N),
    (colourMatrix F a ^ m) u v = ∑ w : Fin m → Fin d, (∏ k, a (w k)) * wordM F w u v := by
  intro m
  induction m with
  | zero => intro u v; simp [wordM]
  | succ m ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (c : Fin d) (w : Fin m → Fin d),
        (∏ k, a ((Fin.consEquiv fun _ : Fin (m + 1) => Fin d) (c, w) k)) *
          wordM F ((Fin.consEquiv fun _ : Fin (m + 1) => Fin d) (c, w)) u v =
        ∑ x, a c * adjM (F c) u x * ((∏ k, a (w k)) * wordM F w x v) := by
      intro c w
      have e1 : (Fin.consEquiv fun _ : Fin (m + 1) => Fin d) (c, w) = Fin.cons c w := rfl
      rw [e1, Fin.prod_univ_succ]
      rw [wordM_succ, Matrix.mul_apply, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
      ring
    simp only [e, colourMatrix, Matrix.of_apply, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => arg 2; ext c; rw [sum_comm]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]

/-- The number of pairs of walks with the same ends, for a pair of words. -/
def kap (F : Fin d → SimpleGraph (Fin N)) {m : ℕ} (w : Fin m ⊕ Fin m → Fin d) : ℝ :=
  ∑ u, ∑ v, wordM F (w ∘ Sum.inl) u v * wordM F (w ∘ Sum.inr) u v

lemma kap_nonneg (F : Fin d → SimpleGraph (Fin N)) {m : ℕ} (w : Fin m ⊕ Fin m → Fin d) : 0 ≤ kap F w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (wordM_nonneg F _ _ _) (wordM_nonneg F _ _ _)

lemma kap_le {F : Fin d → SimpleGraph (Fin N)} (hF : ∀ i, F i ∈ regs N 2) {m : ℕ} (w : Fin m ⊕ Fin m → Fin d) :
    kap F w ≤ N * 4 ^ m := by
  unfold kap
  have h : ∀ u, ∑ v, wordM F (w ∘ Sum.inl) u v * wordM F (w ∘ Sum.inr) u v ≤ 4 ^ m := by
    intro u
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (wordM_le hF _ u v) (wordM_nonneg F _ _ _)).trans ?_
    rw [← sum_mul, wordM_row hF, ← mul_pow]
    norm_num
  refine (sum_le_sum fun u _ => h u).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_sq_colourMatrix_pow (F : Fin d → SimpleGraph (Fin N)) (a : Fin d → ℝ) (m : ℕ) :
    ∑ u, ∑ v, (colourMatrix F a ^ m) u v ^ 2 = ∑ w : Fin m ⊕ Fin m → Fin d, kap F w * ∏ k, a (w k) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin d)).symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ u v : Fin N, (colourMatrix F a ^ m) u v ^ 2 = ∑ w : Fin m → Fin d, ∑ w' : Fin m → Fin d,
      (wordM F w u v * wordM F w' u v) * ((∏ k, a (w k)) * ∏ k, a (w' k)) := by
    intro u v
    rw [colourMatrix_pow, sq, Fintype.sum_mul_sum]
    exact sum_congr rfl fun w _ => sum_congr rfl fun w' _ => by ring
  simp only [h]
  have e : ∀ w w' : Fin m → Fin d,
      kap F ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin d)).symm (w, w')) *
        ∏ k, a ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin d)).symm (w, w') k) =
      ∑ u, ∑ v, (wordM F w u v * wordM F w' u v) * ((∏ k, a (w k)) * ∏ k, a (w' k)) := by
    intro w w'
    rw [Fintype.prod_sum_type]
    unfold kap
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    rfl
  simp only [e]
  have s1 : ∀ u : Fin N, ∑ v, ∑ w : Fin m → Fin d, ∑ w' : Fin m → Fin d,
      (wordM F w u v * wordM F w' u v) * ((∏ k, a (w k)) * ∏ k, a (w' k)) =
      ∑ w : Fin m → Fin d, ∑ w' : Fin m → Fin d, ∑ v,
        (wordM F w u v * wordM F w' u v) * ((∏ k, a (w k)) * ∏ k, a (w' k)) := by
    intro u
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_comm
  simp only [s1]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_comm

/-- The trace moment bound, summed over the sets of exactly `j` colours. -/
theorem sum_trace_le {F : Fin d → SimpleGraph (Fin N)} (hF : ∀ i, F i ∈ regs N 2) (j m : ℕ) (hj : 1 ≤ j)
    (hjd : j ≤ d) :
    ∑ S ∈ powersetCard j (univ : Finset (Fin d)), ∑ u, ∑ v, (colourMatrix F (centred (j / d) S) ^ m) u v ^ 2 ≤
      (d + 1) * d.choose j * (N * 4 ^ m * ((m + 1) * (m : ℝ) ^ (2 * m) * (j : ℝ) ^ m)) := by
  have hd : 0 < d := lt_of_lt_of_le hj hjd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set p : ℝ := j / d with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hd']; exact_mod_cast hjd
  have hpd : p * Fintype.card (Fin d) = j := by rw [Fintype.card_fin, hp, div_mul_cancel₀ _ hd'.ne']
  set T : Finset (Fin d) → ℝ := fun S => ∑ u, ∑ v, (colourMatrix F (centred p S) ^ m) u v ^ 2 with hT
  have hT0 : ∀ S, 0 ≤ T S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set μ : ℝ := p ^ j * (1 - p) ^ (d - j) with hμ
  have hmode : 1 ≤ (d + 1 : ℝ) * (d.choose j * μ) := weight_mode d j hd hjd
  have hμ0 : 0 ≤ μ := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hw : ∀ S ∈ powersetCard j (univ : Finset (Fin d)), weight p S = μ := by
    intro S hS
    have hc := (mem_powersetCard.1 hS).2
    rw [weight, hμ, prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hc,
      filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, hc]
  have hE : ∑ S : Finset (Fin d), weight p S * T S ≤
      N * 4 ^ m * ((m + 1) * (m : ℝ) ^ (2 * m) * (j : ℝ) ^ m) := by
    have e : ∑ S : Finset (Fin d), weight p S * T S =
        ∑ w : Fin m ⊕ Fin m → Fin d, kap F w * ∑ S : Finset (Fin d), weight p S * ∏ k, centred p S (w k) := by
      simp only [hT, sum_sq_colourMatrix_pow, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun S _ => by ring
    rw [e]
    have h1 := sum_doubled_le (β := Fin d) (ι := Fin m ⊕ Fin m) hp0 (m := m)
      (by simp [two_mul]) (by rw [hpd]; exact_mod_cast hj)
    rw [hpd] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have h2 := (le_abs_self _).trans (abs_sum_weight_prod_le hp0 hp1 w)
    exact (mul_le_mul_of_nonneg_left h2 (kap_nonneg F w)).trans
      (mul_le_mul_of_nonneg_right (kap_le hF w) ((abs_nonneg _).trans (abs_sum_weight_prod_le hp0 hp1 w)))
  have hsub : μ * ∑ S ∈ powersetCard j (univ : Finset (Fin d)), T S ≤ ∑ S : Finset (Fin d), weight p S * T S := by
    rw [mul_sum, sum_congr rfl fun S hS => by rw [← hw S hS]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun S _ _ => mul_nonneg (weight_nonneg hp0 hp1 S) (hT0 S)
  have h2 := mul_le_mul_of_nonneg_left (hsub.trans hE) (by positivity : (0 : ℝ) ≤ (d + 1) * d.choose j)
  have hs0 : 0 ≤ ∑ S ∈ powersetCard j (univ : Finset (Fin d)), T S := sum_nonneg fun S _ => hT0 S
  refine le_trans (le_mul_of_one_le_left hs0 hmode) (le_of_eq_of_le ?_ h2)
  ring

/-! ## Assembly -/

variable {n j : ℕ}

theorem sum_colour_eq {F : Fin n → SimpleGraph (Fin (2 * n + 1))} (hF : IsPartial F)
    {u v : Fin (2 * n + 1)} (h : u ≠ v) (a : Fin n → ℝ) :
    ∃ c, (F c).Adj u v ∧ (∑ c', a c' * adjM (F c') u v) = a c ∧ ∀ c', (F c').Adj u v → c' = c := by
  have h1 : (union F).Adj u v := by rw [union_eq_top hF]; exact h
  obtain ⟨c, hc⟩ := (union_adj F u v).1 h1
  have huniq : ∀ c', (F c').Adj u v → c' = c := by
    intro c' hc'
    by_contra hne
    exact SimpleGraph.disjoint_left.1 (hF.2 hne) u v hc' hc
  refine ⟨c, hc, ?_, huniq⟩
  rw [sum_eq_single c]
  · simp [adjM, hc]
  · intro b _ hb
    have : ¬(F b).Adj u v := fun h => hb (huniq b h)
    simp [adjM, this]
  · exact fun h => absurd (mem_univ c) h

theorem colourMatrix_transpose (F : Fin d → SimpleGraph (Fin N)) (a : Fin d → ℝ) :
    (colourMatrix F a)ᵀ = colourMatrix F a := by
  ext u v
  simp only [transpose_apply, colourMatrix, adjM, of_apply]
  refine sum_congr rfl fun c _ => ?_
  simp only [(F c).adj_comm]

theorem Ymat_eq {F : Fin n → SimpleGraph (Fin (2 * n + 1))} (hF : IsPartial F) (S : Finset (Fin n))
    (hp : pdens n j ≠ 0) (u v : Fin (2 * n + 1)) :
    Ymat (unionOn F S) (pdens n j) u v = colourMatrix F (centred (pdens n j) S) u v / pdens n j := by
  unfold OneFactorizations.Ymat colourMatrix
  rw [of_apply]
  split_ifs with h hadj
  · subst h
    rw [sum_eq_zero fun c _ => by simp [adjM], zero_div]
  all_goals
    obtain ⟨c, hc, hsum, huniq⟩ := sum_colour_eq hF h (centred (pdens n j) S)
    rw [hsum]
    rw [unionOn_adj] at hadj
    unfold OneFactorizations.centred
  · obtain ⟨i, hi, hiv⟩ := hadj
    rw [if_pos (huniq i hiv ▸ hi)]
    field_simp
  · have hcS : c ∉ S := fun hcS => hadj ⟨c, hcS, hc⟩
    rw [if_neg hcS]
    field_simp
    ring

/-- `N^k ≤ (2j)^(200 k)` for `b ≤ j`. -/
lemma pow_le_of_bsize (hj1 : 1 ≤ j) (hj : bsize n ≤ j) (k : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) ^ k ≤ 2 ^ (200 * k) * (j : ℝ) ^ (200 * k) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h1 : ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j := by
    have h := (Nat.lt_floor_add_one (((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200))).le
    have h2 : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
    unfold bsize at h2
    linarith
  have h2 : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 * j) ^ 200 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h1 200)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 k).trans (le_of_eq ?_)
  rw [← pow_mul, mul_pow]

theorem normTailColours : NormTailColours := by
  intro K
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 200 * (K + 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 * q := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨4 ^ m * ((m + 1) * (m : ℝ) ^ (2 * m)) * 2 ^ q, ?_⟩
  filter_upwards [tendsto_bsize.eventually_ge_atTop 1] with n hb F hF j hj hjd
  have hFP : IsPartial F := mem_facts.1 hF
  have hj1 : 1 ≤ j := hb.trans hj
  have hd : 0 < n := lt_of_lt_of_le hj1 hjd
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hd0 : (0 : ℝ) < n := by exact_mod_cast hd
  have hp0 : 0 < pdens n j := by unfold pdens; positivity
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by positivity
  have hNd : (n : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
  -- the threshold
  set τ : ℝ := (j : ℝ) ^ ((2 : ℝ) / 3) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hj0 _
  have hτm : (τ ^ 2) ^ m = (j : ℝ) ^ (4 * q) := by
    rw [← pow_mul, hτ, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le, ← Real.rpow_natCast (j : ℝ) (4 * q)]
    congr 1
    rw [hm]; push_cast; ring
  have hτm0 : 0 < (τ ^ 2) ^ m := by positivity
  set T : Finset (Fin n) → ℝ := fun S => ∑ u, ∑ v, (colourMatrix F (centred (pdens n j) S) ^ m) u v ^ 2 with hT
  have hT0 : ∀ S, 0 ≤ T S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have good : ∀ S : Finset (Fin n), T S ≤ (τ ^ 2) ^ m → NormBound 1 n j (unionOn F S) := by
    intro S hS x
    have h := sq_norm_mulVec_le _ (colourMatrix_transpose F (centred (pdens n j) S)) m hm1 τ hS x
    have hpN : (j : ℝ) ≤ pdens n j * N := by
      unfold pdens
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      exact mul_le_mul_of_nonneg_left (by linarith) hj0.le
    have e : ∀ u, ∑ v, Ymat (unionOn F S) (pdens n j) u v / ((2 * n + 1 : ℕ) : ℝ) * x v =
        (colourMatrix F (centred (pdens n j) S) *ᵥ x) u / (pdens n j * N) := by
      intro u
      simp only [mulVec, dotProduct]
      rw [sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [Ymat_eq hFP S hp0.ne', ← hN]
      field_simp
    simp only [e, div_pow]
    rw [← sum_div, div_le_iff₀ (by positivity)]
    refine h.trans ?_
    have h1 : τ ≤ 1 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * (pdens n j * N) := by
      have e1 : τ = (j : ℝ) ^ (-(1 / 3 : ℝ)) * j := by
        rw [hτ]
        conv_rhs => arg 2; rw [← Real.rpow_one (j : ℝ)]
        rw [← Real.rpow_add hj0]
        norm_num
      rw [e1, one_mul]
      exact mul_le_mul_of_nonneg_left hpN (by positivity)
    have h2 := pow_le_pow_left₀ hτ0.le h1 2
    rw [mul_pow] at h2
    refine (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
    ring
  have ind : ∀ S : Finset (Fin n), (if NormBound 1 n j (unionOn F S) then (0 : ℝ) else 1) ≤ T S / (τ ^ 2) ^ m := by
    intro S
    split_ifs with h
    · exact div_nonneg (hT0 S) hτm0.le
    · rw [one_le_div hτm0]
      exact (not_le.1 fun hle => h (good S hle)).le
  have htr := sum_trace_le hFP.1 j m hj1 hjd
  have hC : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjd
  unfold avgSub
  rw [card_powersetCard, card_univ, Fintype.card_fin, div_le_iff₀ hC]
  refine (sum_le_sum fun S _ => ind S).trans ?_
  rw [← sum_div, div_le_iff₀ hτm0]
  refine htr.trans ?_
  have hNj : N ^ (K + 2) ≤ 2 ^ q * (j : ℝ) ^ q := by rw [hq]; exact pow_le_of_bsize hj1 hj (K + 2)
  rw [hτm]
  have hjm : (j : ℝ) ^ (4 * q) = (j : ℝ) ^ m * (j : ℝ) ^ q := by rw [← pow_add]; congr 1; omega
  rw [hjm, ← hN]
  set A : ℝ := (m + 1) * (m : ℝ) ^ (2 * m) with hA
  have hA0 : 0 ≤ A := by positivity
  have hJ : 0 ≤ (j : ℝ) ^ m := by positivity
  generalize (j : ℝ) ^ m = J at *
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNd hC.le)
    (show 0 ≤ N * 4 ^ m * (A * J) by positivity)).trans ?_
  have e : 4 ^ m * A * 2 ^ q * (N ^ K)⁻¹ * (n.choose j : ℝ) * (J * (j : ℝ) ^ q) =
      N * (n.choose j : ℝ) * (N * 4 ^ m * (A * J)) * ((2 ^ q * (j : ℝ) ^ q) / N ^ (K + 2)) := by
    rw [pow_add]
    field_simp
  rw [e]
  refine le_mul_of_one_le_right (by positivity) ?_
  rwa [one_le_div (by positivity)]

end

end TwoFactorizations.NormCol

namespace TwoFactorizations

theorem normTailColours : NormTailColours := NormCol.normTailColours

end TwoFactorizations
