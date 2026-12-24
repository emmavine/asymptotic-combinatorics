module

public import TwoFactorizations.NormTail
public import HamiltonDecompositions.LowerChain
public import OneFactorizations.MeanBound.Count

/-!
# Injective counts: dispersion, change of degree, new copies when a Hamilton cycle is added

Port of `MeanBound/Count.lean` of the project `oneFactorizations` to `N = 2n + 1` vertices and even degrees. In this file
`j` (or `i₀`) is the degree. A graph `G` of degree `j` with a marked Hamilton cycle is written `G' ⊔ σ`, `G'` of degree `j - 2`.
The bound `(16/N)^|S|` for the probability that a uniform Hamilton cycle of the complement of `G'` contains `S` holds for
`2 j < n`; it comes from the 2-switch `SmallDeg.edge_upper`.
-/

@[expose] public section

namespace HamiltonDecompositions.Conc

open Finset Filter Equiv
open OneFactorizations (regs Emu Ymat)
open OneFactorizations.Inclusion (pr ind has W Big)
open OneFactorizations.Sequential (inj)
open OneFactorizations.CentredMoments (Disp Std cen Mo S F_nil NonLoop disp_inj W_le Disp.sum)
open OneFactorizations.MeanBound (Eg card_Eg map_le_iff nonLoop_Eg has_eq has_nonneg inj_eq_sum card_le_edges Un sum_union_weight)
open OneFactorizations (Cumulants.chiG)
open TwoFactorizations.Moments (moment_count)
open HamiltonDecompositions.Low (PM mem_PM)
open HamiltonDecompositions.SmallDeg (X mem_X X_insert edge_upper)
open TwoFactorizations.SmallDeg (LN)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

/-! ## Dispersion -/

/-- The dispersion of a combination of injective counts, for arbitrary coefficients of the right size. -/
theorem disp_comb (K : ℕ) (v : Fin K → ℕ) (F : ∀ i, SimpleGraph (Fin (v i)))
    (hF : ∀ i, v i + 1 ≤ (F i).edgeFinset.card + Nat.card (F i).ConnectedComponent)
    (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ Dc : ℝ, 0 ≤ Dc ∧ ∀ᶠ n in atTop, ∀ i₀ : ℕ, 1 ≤ i₀ → i₀ + 2 ≤ 2 * n + 1 → Even i₀ → ∀ c : Fin K → ℝ,
      (∀ i, |c i| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
          (i₀ : ℝ) ^ (F i).edgeFinset.card ≤ C1 * (2 * n + 1 : ℕ)) →
      Disp (2 * n + 1) i₀ (fun G => ∑ i, c i * inj (F i) G)
        (Dc * ((i₀ : ℝ)⁻¹) ^ 3 * (regs (2 * n + 1) i₀).card) := by
  set Em := univ.sup fun i => (F i).edgeFinset.card with hEm
  obtain ⟨CA, A, hCA, hA⟩ := moment_count (2 * Em)
  have each : ∀ i : Fin K, ∃ D : ℝ, 0 ≤ D ∧ ∀ N j : ℕ, Std N j (F i).edgeFinset.card CA →
      Disp N j (inj (F i)) (D *
        (N : ℝ) ^ (2 * v i + ((F i).edgeFinset.card + Cumulants.chiG (F i) - 1 - v i)) *
        pr N j ^ (2 * (F i).edgeFinset.card) * ((j : ℝ)⁻¹) ^ 3 * (regs N j).card) :=
    fun i => disp_inj (v i) (F i) (hF i) CA hCA
  choose D hD0 hD using each
  refine ⟨(univ : Finset (Fin K)).card * ∑ i : Fin K, C1 ^ 2 * 4 ^ (F i).edgeFinset.card * D i,
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => by
      have := hD0 i
      positivity), ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 1] with n hnA hn1
  intro i₀ hj1 hj2 hje c hc
  set N := 2 * n + 1 with hN
  have hstd : ∀ i : Fin K, Std N i₀ (F i).edgeFinset.card CA := by
    intro i
    have le : (F i).edgeFinset.card ≤ Em := le_sup (f := fun i => (F i).edgeFinset.card)
      (mem_univ i)
    exact ⟨hj1, hj2, hCA, fun H hH hK => hA n i₀ hnA hj1 hj2 hje H hH (by omega)⟩
  have hR0 : (0 : ℝ) ≤ (regs N i₀).card := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (i₀ : ℝ)⁻¹ := by positivity
  have shift : Disp N i₀ (fun G => ∑ i, c i * inj (F i) G) ((univ : Finset (Fin K)).card *
      ∑ i, c i ^ 2 * (D i *
        (N : ℝ) ^ (2 * v i + ((F i).edgeFinset.card + Cumulants.chiG (F i) - 1 - v i)) *
        pr N i₀ ^ (2 * (F i).edgeFinset.card) * ((i₀ : ℝ)⁻¹) ^ 3 * (regs N i₀).card)) :=
    Disp.sum (N := N) (j := i₀) (univ : Finset (Fin K)) c (fun i _ => hD i N i₀ (hstd i))
  refine shift.mono ?_
  have term : ∀ i : Fin K, c i ^ 2 * (D i *
      (N : ℝ) ^ (2 * v i + ((F i).edgeFinset.card + Cumulants.chiG (F i) - 1 - v i)) *
      pr N i₀ ^ (2 * (F i).edgeFinset.card) * ((i₀ : ℝ)⁻¹) ^ 3 * (regs N i₀).card) ≤
      (C1 ^ 2 * 4 ^ (F i).edgeFinset.card * D i) * (((i₀ : ℝ)⁻¹) ^ 3 * (regs N i₀).card) := by
    intro i
    set e := (F i).edgeFinset.card with he
    set χ := Cumulants.chiG (F i) with hχ
    have hch : Nat.card (F i).ConnectedComponent = χ := rfl
    have h1 := hc i
    rw [hch, ← he] at h1
    have h1' : |c i| * (N : ℝ) ^ χ * (i₀ : ℝ) ^ e ≤ C1 * N :=
      h1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN0 : (0 : ℝ) < N := by linarith
    have hj0 : (0 : ℝ) < i₀ := by exact_mod_cast hj1
    have hp := (hstd i).p_pos
    have hpj : pr N i₀ * N ≤ 2 * i₀ := by
      have hd := (hstd i).d_pos
      have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
      rw [pr, div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith
    -- the square of `|c| p^e N^(v+k)` is small
    have v1 := hF i
    rw [hch, ← he] at v1
    set k := e + χ - 1 - v i with hk
    have key : (|c i| * pr N i₀ ^ e) ^ 2 * (N : ℝ) ^ (2 * v i + k) ≤ C1 ^ 2 * 4 ^ e := by
      have a : |c i| * pr N i₀ ^ e * ((N : ℝ) ^ χ * (N : ℝ) ^ e) ≤ C1 * N * 2 ^ e := by
        have b : (pr N i₀ * N) ^ e ≤ (2 * i₀) ^ e :=
          pow_le_pow_left₀ (mul_nonneg hp.le hN0.le) hpj _
        calc |c i| * pr N i₀ ^ e * ((N : ℝ) ^ χ * (N : ℝ) ^ e)
            = |c i| * (N : ℝ) ^ χ * (pr N i₀ * N) ^ e := by rw [mul_pow]; ring
          _ ≤ |c i| * (N : ℝ) ^ χ * (2 * i₀) ^ e := mul_le_mul_of_nonneg_left b (by positivity)
          _ = |c i| * (N : ℝ) ^ χ * (i₀ : ℝ) ^ e * 2 ^ e := by rw [mul_pow]; ring
          _ ≤ C1 * N * 2 ^ e := mul_le_mul_of_nonneg_right h1' (by positivity)
      have a2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hp.le _))
        (by positivity)) a 2
      have pw : (N : ℝ) ^ (2 * v i + k) * (N : ℝ) ^ 2 ≤ ((N : ℝ) ^ χ * (N : ℝ) ^ e) ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (by omega)
      have a3 := (mul_le_mul_of_nonneg_left pw
        (sq_nonneg (|c i| * pr N i₀ ^ e))).trans (le_of_eq (mul_pow _ _ 2).symm)
      have a4 := a3.trans a2
      have e4 : (C1 * N * 2 ^ e) ^ 2 = C1 ^ 2 * 4 ^ e * (N : ℝ) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 e, pow_mul]; ring
      rw [e4, ← mul_assoc] at a4
      exact le_of_mul_le_mul_right a4 (by positivity)
    have := mul_le_mul_of_nonneg_right key
      (show 0 ≤ D i * (((i₀ : ℝ)⁻¹) ^ 3 * (regs N i₀).card) by
        have := hD0 i
        positivity)
    have esq : (|c i| * pr N i₀ ^ e) ^ 2 = c i ^ 2 * pr N i₀ ^ (2 * e) := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm e]
    rw [esq] at this
    exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => term i) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← sum_mul]
  ring

/-! ## Mean inclusion probabilities -/

variable {N v : ℕ}

/-- `μ_i(H ⊆ G) = p_i^{|H|} (1 + O(1/i))`. -/
lemma incl (E : ℕ) : ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n i N : ℕ, N = 2 * n + 1 → A ≤ n → 1 ≤ i →
    i + 2 ≤ N → Even i → ∀ H : Finset (Sym2 (Fin N)), NonLoop H → H.card ≤ E →
    |(∑ G ∈ regs N i, has G H) - pr N i ^ H.card * (regs N i).card| ≤
      2 ^ E * C * pr N i ^ H.card * (i : ℝ)⁻¹ * (regs N i).card := by
  obtain ⟨C, A, hC, hm⟩ := moment_count E
  refine ⟨C, max A 1, hC, fun n i N hN hn hi1 hi2 hie H hH hE => ?_⟩
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  subst hN
  revert H
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hN] at hi2 ⊢
  intro H hH hE
  have hm' : ∀ T : Finset (Sym2 (Fin N)), NonLoop T → T.card ≤ E →
      |Mo i T| ≤ C * pr N i ^ T.card * ((i : ℝ)⁻¹) ^ ((T.card + 1) / 2) * (regs N i).card := by
    subst hN
    exact hm n i hnA hi1 hi2 hie
  set p := pr N i with hp
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hd.le
  have hs0 : (0 : ℝ) ≤ (i : ℝ)⁻¹ := by positivity
  have hs1 : (i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hi1)
  have expand : ∑ G ∈ regs N i, has G H =
      ∑ T ∈ H.powerset, p ^ (H.card - T.card) * Mo i T := by
    have e : ∀ G : SimpleGraph (Fin N), has G H =
        ∑ T ∈ H.powerset, p ^ (H.card - T.card) * ∏ e ∈ T, cen i G e := by
      intro G
      have : has G H = ∏ e ∈ H, (cen i G e + p) := by
        unfold has cen
        exact prod_congr rfl fun e _ => by rw [← hp]; ring
      rw [this, prod_add]
      refine sum_congr rfl fun T hT => ?_
      rw [prod_const, card_sdiff_of_subset (mem_powerset.1 hT), mul_comm]
    rw [sum_congr rfl fun G _ => e G, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← mul_sum]
    congr 1
    exact sum_congr rfl fun G _ => by rw [F_nil]
  have empty : Mo (N := N) i ∅ = (regs N i).card := by
    unfold Mo S
    simp only [F_nil, prod_empty, sum_const, nsmul_eq_mul, mul_one]
  rw [expand, ← sum_erase_add _ _ (empty_mem_powerset H), card_empty, Nat.sub_zero, empty,
    add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set X : ℝ := C * p ^ H.card * (i : ℝ)⁻¹ * (regs N i).card with hX
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have each : ∀ T ∈ H.powerset.erase ∅, |p ^ (H.card - T.card) * Mo i T| ≤ X := by
    intro T hT
    obtain ⟨hne, hsub⟩ := mem_erase.1 hT
    rw [mem_powerset] at hsub
    have hc := card_le_card hsub
    have hpos : 0 < T.card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    have m := hm' T (fun e he => hH e (hsub he)) (hc.trans hE)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp0 _)]
    refine (mul_le_mul_of_nonneg_left m (pow_nonneg hp0 _)).trans ?_
    have mono : ((i : ℝ)⁻¹) ^ ((T.card + 1) / 2) ≤ (i : ℝ)⁻¹ := by
      refine (pow_le_pow_of_le_one hs0 hs1 (show 1 ≤ (T.card + 1) / 2 by omega)).trans_eq
        (pow_one _)
    have pe : p ^ (H.card - T.card) * p ^ T.card = p ^ H.card := by
      rw [← pow_add, Nat.sub_add_cancel hc]
    have e : p ^ (H.card - T.card) * (C * p ^ T.card * ((i : ℝ)⁻¹) ^ ((T.card + 1) / 2) *
        (regs N i).card) = C * p ^ H.card * ((i : ℝ)⁻¹) ^ ((T.card + 1) / 2) *
          (regs N i).card := by rw [← pe]; ring
    rw [e, hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono
      (mul_nonneg hC (pow_nonneg hp0 _))) (Nat.cast_nonneg _)
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have card : ((H.powerset.erase ∅).card : ℝ) ≤ 2 ^ E := by
    have h : (H.powerset.erase ∅).card ≤ 2 ^ E :=
      (card_erase_le).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right two_pos hE)
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right card X0).trans_eq ?_
  rw [hX]; ring

/-- The means of `inj F` at the degrees `j - 2` and `j` differ by `O(1/j)` after scaling. -/
lemma mean_shift (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j : ℕ, 4 ≤ j → j + 2 ≤ 2 * n + 1 → Even j → ∀ c : ℝ,
      |c| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card F.ConnectedComponent * (j : ℝ) ^ F.edgeFinset.card ≤
        C1 * (2 * n + 1 : ℕ) →
      |c| * |Emu (2 * n + 1) (j - 2) (inj F) - Emu (2 * n + 1) j (inj F)| ≤ B * (j : ℝ)⁻¹ := by
  set E := F.edgeFinset.card with hE
  set χ := Nat.card F.ConnectedComponent with hχ
  obtain ⟨C, A, hC, h⟩ := incl E
  set D : ℝ := 2 ^ E * C with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C1 * 2 ^ E * (3 * D + 2 * E), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max A 2)] with n hn j hj2 hjN hje c hc
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hN] at hjN hc ⊢
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj2r : (4 : ℝ) ≤ j := by exact_mod_cast hj2
  set p := pr N j with hp
  set p' := pr N (j - 2) with hp'
  have hp0 : 0 ≤ p := div_nonneg hj0.le hd.le
  have hp'0 : 0 ≤ p' := div_nonneg (Nat.cast_nonneg _) hd.le
  have cj : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have pp : p' = p * (1 - 2 * (j : ℝ)⁻¹) := by
    rw [hp, hp', pr, pr, cj]; field_simp
  have inv1 : 2 * (j : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hj0]; linarith
  have inv0 : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have q1 : (1 - 2 * (j : ℝ)⁻¹) ^ E ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have q2 : 1 - E * (2 * (j : ℝ)⁻¹) ≤ (1 - 2 * (j : ℝ)⁻¹) ^ E := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * (j : ℝ)⁻¹) by linarith) E
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at this
    exact this
  have pe : p' ^ E = p ^ E * (1 - 2 * (j : ℝ)⁻¹) ^ E := by rw [pp, mul_pow]
  have pe' : p' ^ E ≤ p ^ E := by rw [pe]; exact mul_le_of_le_one_right (pow_nonneg hp0 _) q1
  have inv2 : ((j - 2 : ℕ) : ℝ)⁻¹ ≤ 2 * (j : ℝ)⁻¹ := by
    rw [cj, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hj0]
    linarith
  have hne : ∀ i, 1 ≤ i → i ≤ j → Even i → (0 : ℝ) < (regs N i).card := by
    intro i hi hij hie
    obtain ⟨m, rfl⟩ := hie
    have h := (regs_nonempty (n := n) (j := m) (by omega)).card_pos
    rw [← hN, two_mul] at h
    exact_mod_cast h
  have hje' : Even (j - 2) := by obtain ⟨m, hm⟩ := hje; exact ⟨m - 1, by omega⟩
  -- one copy
  have one : ∀ φ : Fin v ↪ Fin N,
      |(∑ G ∈ regs N (j - 2), has G (Eg F φ)) / (regs N (j - 2)).card -
        (∑ G ∈ regs N j, has G (Eg F φ)) / (regs N j).card| ≤
        p ^ E * (3 * D + 2 * E) * (j : ℝ)⁻¹ := by
    intro φ
    have near : ∀ i, 1 ≤ i → i ≤ j → Even i →
        |(∑ G ∈ regs N i, has G (Eg F φ)) / (regs N i).card - pr N i ^ E| ≤
          D * pr N i ^ E * (i : ℝ)⁻¹ := by
      intro i hi hij hie
      have hR := hne i hi hij hie
      have h1 := h n i N hN hnA hi (by omega) hie (Eg F φ) (nonLoop_Eg F φ) (card_Eg F φ).le
      rw [card_Eg, ← hE] at h1
      rw [div_sub' hR.ne', abs_div, abs_of_pos hR, div_le_iff₀ hR, mul_comm ((regs N i).card : ℝ)]
      exact h1
    have a := near (j - 2) (by omega) (by omega) hje'
    have b := near j (by omega) le_rfl hje
    rw [← hp'] at a
    rw [← hp] at b
    have a' : D * p' ^ E * ((j - 2 : ℕ) : ℝ)⁻¹ ≤ D * p ^ E * (2 * (j : ℝ)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left pe' hD0) inv2 (by positivity)
        (mul_nonneg hD0 (pow_nonneg hp0 _))
    have c' : |p' ^ E - p ^ E| ≤ p ^ E * (E * (2 * (j : ℝ)⁻¹)) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 pe'), pe, ← mul_one_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp0 _)
    have t := abs_sub_le ((∑ G ∈ regs N (j - 2), has G (Eg F φ)) / (regs N (j - 2)).card)
      (p' ^ E) ((∑ G ∈ regs N j, has G (Eg F φ)) / (regs N j).card)
    have t' := abs_sub_le (p' ^ E) (p ^ E)
      ((∑ G ∈ regs N j, has G (Eg F φ)) / (regs N j).card)
    rw [abs_sub_comm (p ^ E)] at t'
    have e : p ^ E * (3 * D + 2 * E) * (j : ℝ)⁻¹ = D * p ^ E * (2 * (j : ℝ)⁻¹) +
        p ^ E * (E * (2 * (j : ℝ)⁻¹)) + D * p ^ E * (j : ℝ)⁻¹ := by ring
    rw [e]
    linarith
  have mean : ∀ i, Emu N i (inj F) =
      ∑ φ : Fin v ↪ Fin N, (∑ G ∈ regs N i, has G (Eg F φ)) / (regs N i).card := by
    intro i
    unfold Emu
    rw [sum_congr rfl fun G _ => inj_eq_sum F G, sum_comm, sum_div]
  have cnt : (Fintype.card (Fin v ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ v := by
    have h : Fintype.card (Fin v ↪ Fin N) ≤ N ^ v := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast h
  have tot : |Emu N (j - 2) (inj F) - Emu N j (inj F)| ≤
      (N : ℝ) ^ v * (p ^ E * (3 * D + 2 * E) * (j : ℝ)⁻¹) := by
    rw [mean, mean, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun φ _ => one φ).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cnt (by positivity)
  have key : |c| * (N : ℝ) ^ v * p ^ E ≤ C1 * 2 ^ E := by
    have pN : p * N ≤ 2 * j := by
      rw [hp, pr, div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith
    have a : |c| * p ^ E * ((N : ℝ) ^ χ * (N : ℝ) ^ E) ≤ C1 * N * 2 ^ E := by
      have b : (p * N) ^ E ≤ (2 * j) ^ E := pow_le_pow_left₀ (mul_nonneg hp0 hN0.le) pN _
      calc |c| * p ^ E * ((N : ℝ) ^ χ * (N : ℝ) ^ E)
          = |c| * (N : ℝ) ^ χ * (p * N) ^ E := by rw [mul_pow]; ring
        _ ≤ |c| * (N : ℝ) ^ χ * (2 * j) ^ E := mul_le_mul_of_nonneg_left b (by positivity)
        _ = |c| * (N : ℝ) ^ χ * (j : ℝ) ^ E * 2 ^ E := by rw [mul_pow]; ring
        _ ≤ C1 * N * 2 ^ E := mul_le_mul_of_nonneg_right hc (by positivity)
    have pw : (N : ℝ) ^ v * N ≤ (N : ℝ) ^ χ * (N : ℝ) ^ E := by
      rw [← pow_succ, ← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have h2 := (mul_le_mul_of_nonneg_left pw
      (mul_nonneg (abs_nonneg c) (pow_nonneg hp0 E))).trans a
    refine le_of_mul_le_mul_right ?_ hN0
    exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left tot (abs_nonneg c)).trans ?_
  have := mul_le_mul_of_nonneg_right key (show 0 ≤ (3 * D + 2 * E) * (j : ℝ)⁻¹ by positivity)
  exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))

/-! ## Prescribed edges in a Hamilton cycle of the complement of a sparse regular graph -/

/-- `σ` uses all the edges of `S`. -/
def Uses (σ : SimpleGraph (Fin N)) (S : Finset (Sym2 (Fin N))) : Prop := ∀ e ∈ S, e ∈ σ.edgeSet

lemma PM_compl_eq (G : SimpleGraph (Fin N)) (S : Finset (Sym2 (Fin N))) :
    ((PM Gᶜ).filter fun σ => Uses σ S) = X G.edgeFinset S := by
  ext σ
  rw [mem_filter, mem_PM, mem_X, and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h e he hσ
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact (h (show σ.Adj x y from hσ)).2 he
  · intro h x y hxy
    exact ⟨hxy.ne, fun hG => h s(x, y) (by simpa using hG) hxy⟩

/-- A prescribed set of edges of a uniform Hamilton cycle avoiding an `l`-regular graph costs `T^{-|S|}`. -/
lemma factor_prob {G : SimpleGraph (Fin N)} {l : ℕ} (hG : G ∈ regs N l) (T : ℕ) (S : Finset (Sym2 (Fin N)))
    (hT : 4 * T + (4 * l + 16 + 2 * S.card) ≤ 2 * N) :
    T ^ S.card * ((PM Gᶜ).filter fun σ => Uses σ S).card ≤ (PM Gᶜ).card := by
  have hl : ∀ v, (LN G.edgeFinset v).card ≤ l := by
    intro v
    refine le_of_eq ((congrArg card ?_).trans (mem_regs.1 hG v))
    ext w; simp [LN]
  induction S using Finset.induction with
  | empty => simpa using card_filter_le _ _
  | insert e S he ih =>
    rw [card_insert_of_notMem he] at hT ⊢
    have step : T * (X G.edgeFinset (insert e S)).card ≤ (X G.edgeFinset S).card := by
      induction e using Sym2.inductionOn with
      | hf x y =>
        rcases eq_or_ne x y with rfl | hxy
        · have : X G.edgeFinset (insert s(x, x) S) = ∅ := by
            refine eq_empty_of_forall_notMem fun F hF => ?_
            exact F.loopless.irrefl x ((mem_X.1 hF).2.2 _ (mem_insert_self _ _))
          simp [this]
        have h := edge_upper hl hxy he
        have h2 : 4 * T ≤ 2 * N - (4 * l + 16 + 2 * S.card) := by omega
        have h3 := (Nat.mul_le_mul_left (X G.edgeFinset (insert s(x, y) S)).card h2).trans h
        nlinarith
    rw [PM_compl_eq] at ih ⊢
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ step).trans (ih (by omega))

/-! ## New copies -/

/-- The number of copies of `F` in `G + σ` (`σ` a Hamilton cycle) which are not in `G`. -/
def newc (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (σ : SimpleGraph (Fin N)) : ℝ :=
  ∑ φ : Fin v ↪ Fin N, if F.map φ ≤ G ⊔ σ ∧ ¬F.map φ ≤ G then 1 else 0

lemma inj_add (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (σ : SimpleGraph (Fin N)) :
    inj F (G ⊔ σ) = inj F G + newc F G σ := by
  unfold inj newc
  rw [← sum_boole, ← sum_boole, ← sum_add_distrib]
  refine sum_congr rfl fun φ _ => ?_
  by_cases h : F.map φ ≤ G
  · rw [if_pos h, if_pos (h.trans le_sup_left), if_neg (fun a => a.2 h), add_zero]
  · rw [if_neg h, zero_add]
    exact if_congr (and_iff_left h).symm rfl rfl

lemma newc_nonneg (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (σ : SimpleGraph (Fin N)) :
    0 ≤ newc F G σ :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The fourth moment over the Hamilton cycles, for a fixed graph `G`. -/
lemma sum_newc_four (F : SimpleGraph (Fin v)) {G : SimpleGraph (Fin N)} {T : ℕ} (hT0 : 0 < T)
    (hT : ∀ S : Finset (Sym2 (Fin N)), S.card ≤ 4 * F.edgeFinset.card →
      T ^ S.card * ((PM Gᶜ).filter fun σ => Uses σ S).card ≤ (PM Gᶜ).card) :
    ∑ σ ∈ PM Gᶜ, newc F G σ ^ 4 ≤
      (PM Gᶜ).card * ∑ Φ : Fin 4 → (Fin v ↪ Fin N),
        ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
          ((T : ℝ) ^ S.card)⁻¹ * has G (Un F Φ \ S) := by
  have pt : ∀ σ ∈ PM Gᶜ, newc F G σ ^ 4 ≤ ∑ Φ : Fin 4 → (Fin v ↪ Fin N),
      ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
        (if Uses σ S then (1 : ℝ) else 0) * has G (Un F Φ \ S) := by
    intro σ _
    unfold newc
    rw [Fintype.sum_pow]
    refine sum_le_sum fun Φ _ => ?_
    have rhs0 : 0 ≤ ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
        (if Uses σ S then (1 : ℝ) else 0) * has G (Un F Φ \ S) :=
      sum_nonneg fun S _ => mul_nonneg (by split_ifs <;> norm_num) (has_nonneg _ _)
    by_cases all : ∀ t, F.map (Φ t) ≤ G ⊔ σ ∧ ¬F.map (Φ t) ≤ G
    swap
    · push Not at all
      obtain ⟨t, ht⟩ := all
      rw [prod_eq_zero (mem_univ t) (if_neg fun h => h.2 (ht h.1))]
      exact rhs0
    rw [prod_eq_one fun t _ => if_pos (all t)]
    set S := (Un F Φ).filter fun e => e ∈ σ.edgeSet with hS
    have inU : ∀ t, ∀ e ∈ Eg F (Φ t), e ∈ Un F Φ := fun t e he =>
      mem_biUnion.2 ⟨t, mem_univ _, he⟩
    have mem : S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty) := by
      refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun t => ?_⟩
      have h := (all t).2
      rw [map_le_iff] at h
      push Not at h
      obtain ⟨e, he, hn⟩ := h
      have h2 := (map_le_iff _ _ _).1 (all t).1 e he
      rw [SimpleGraph.edgeSet_sup] at h2
      exact ⟨e, mem_inter.2 ⟨he, mem_filter.2 ⟨inU t e he, h2.resolve_left hn⟩⟩⟩
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun S => (if Uses σ S then (1 : ℝ) else 0) * has G (Un F Φ \ S))
      (fun S _ => mul_nonneg (by split_ifs <;> norm_num) (has_nonneg _ _)) mem)
    have u : Uses σ S := fun e he => (mem_filter.1 he).2
    have g : ∀ e ∈ Un F Φ \ S, e ∈ G.edgeSet := by
      intro e he
      obtain ⟨heU, heS⟩ := mem_sdiff.1 he
      obtain ⟨t, _, ht⟩ := mem_biUnion.1 heU
      have h2 := (map_le_iff _ _ _).1 (all t).1 e ht
      rw [SimpleGraph.edgeSet_sup] at h2
      exact h2.resolve_right fun hm => heS (mem_filter.2 ⟨heU, hm⟩)
    rw [if_pos u, has_eq, if_pos g, mul_one]
  refine (sum_le_sum pt).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun Φ _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [← sum_mul, sum_boole, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (has_nonneg _ _)
  have hSc : S.card ≤ 4 * F.edgeFinset.card := by
    refine (card_le_card (mem_powerset.1 (mem_filter.1 hS).1)).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl fun t _ => card_Eg F (Φ t), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h := hT S hSc
  have h' : (T : ℝ) ^ S.card * (((PM Gᶜ).filter fun σ => Uses σ S).card : ℝ) ≤
      (PM Gᶜ).card := by exact_mod_cast h
  have T0 : (0 : ℝ) < (T : ℝ) ^ S.card := pow_pos (by exact_mod_cast hT0) _
  rw [← div_eq_mul_inv, le_div_iff₀ T0, mul_comm]
  exact h'

/-- **The fourth moment of the new copies**, over `(G, σ)`. -/
lemma new_moment (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j : ℕ, 4 ≤ j → 2 * j < n → Even j →
      ∑ G ∈ regs (2 * n + 1) (j - 2), (∑ σ ∈ PM Gᶜ, newc F G σ ^ 4) / (PM Gᶜ).card ≤
        B * (j : ℝ) ^ (4 * F.edgeFinset.card) * ((j : ℝ)⁻¹) ^ 4 *
          (((2 * n + 1 : ℕ) : ℝ) ^ Nat.card F.ConnectedComponent / (2 * n + 1 : ℕ)) ^ 4 *
          (regs (2 * n + 1) (j - 2)).card := by
  set E := F.edgeFinset.card with hE
  set χ := Nat.card F.ConnectedComponent with hχ
  set Kc : ℝ := 2 ^ v * (2 * (4 * E : ℕ) + 1 : ℝ) ^ v with hKc
  refine ⟨2 ^ (4 * E) * 128 ^ (4 * E) * Kc ^ 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (64 * E + 64)] with n hn j hj2 hjn hje
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hN]
  have hn2 : 2 ≤ n := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  set T := n / 4 with hT
  have hT0 : 0 < T := by omega
  have Tinv : (T : ℝ)⁻¹ ≤ 16 / N := by
    have h : N ≤ 16 * T := by omega
    have h' : (N : ℝ) ≤ 16 * T := by exact_mod_cast h
    have T0 : (0 : ℝ) < T := by exact_mod_cast hT0
    rw [inv_eq_one_div, div_le_div_iff₀ T0 hN0]
    linarith
  have hB : Big N (j - 2) (2 * (4 * E) + 4) := ⟨by omega, by omega, by omega, by omega⟩
  set R := regs N (j - 2) with hR
  set p := pr N (j - 2) with hp
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hd.le
  have hpj : 64 * p ≤ 128 * j / N := by
    have cj : ((j - 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 2
    have : p ≤ 2 * j / N := by
      rw [hp, pr, div_le_div_iff₀ hd hN0]
      refine (mul_le_mul_of_nonneg_right cj hN0.le).trans ?_
      nlinarith
    refine (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
    ring
  -- for each graph
  have perG : ∀ G ∈ R, (∑ σ ∈ PM Gᶜ, newc F G σ ^ 4) / (PM Gᶜ).card ≤
      ∑ Φ : Fin 4 → (Fin v ↪ Fin N),
        ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
          ((T : ℝ) ^ S.card)⁻¹ * has G (Un F Φ \ S) := by
    intro G hG
    have h := sum_newc_four F (G := G) hT0 fun S hS =>
      factor_prob (l := j - 2) hG T S (by rw [← hE] at hS; omega)
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (has_nonneg _ _))
      (h.trans_eq (mul_comm _ _))
  refine (sum_le_sum perG).trans ?_
  rw [sum_comm]
  set M : ℝ := 2 ^ (4 * E) * 128 ^ (4 * E) * (j : ℝ) ^ (4 * E) * ((j : ℝ)⁻¹) ^ 4 * R.card with hM
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have perΦ : ∀ Φ : Fin 4 → (Fin v ↪ Fin N),
      ∑ G ∈ R, ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
          ((T : ℝ) ^ S.card)⁻¹ * has G (Un F Φ \ S) ≤ M * ((N : ℝ) ^ (Un F Φ).card)⁻¹ := by
    intro Φ
    set U := Un F Φ with hU
    have sumE : ∑ t : Fin 4, (Eg F (Φ t)).card = 4 * E := by
      rw [sum_congr rfl fun t _ => card_Eg F (Φ t), sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hUc : U.card ≤ 4 * E := card_biUnion_le.trans sumE.le
    have nl : NonLoop U := by
      intro e he
      obtain ⟨t, _, ht⟩ := mem_biUnion.1 he
      exact nonLoop_Eg F (Φ t) e ht
    rw [sum_comm]
    set X : ℝ := 128 ^ (4 * E) * (j : ℝ) ^ (4 * E) * ((j : ℝ)⁻¹) ^ 4 * R.card *
      ((N : ℝ) ^ U.card)⁻¹ with hX
    have X0 : 0 ≤ X := by rw [hX]; positivity
    have perS : ∀ S ∈ U.powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
        ∑ G ∈ R, ((T : ℝ) ^ S.card)⁻¹ * has G (U \ S) ≤ X := by
      intro S hS
      obtain ⟨hSU, hmeet⟩ := mem_filter.1 hS
      rw [mem_powerset] at hSU
      have hSc := card_le_card hSU
      have small : U.card + 4 ≤ S.card + 4 * E := by
        have each : ∀ t : Fin 4, 1 + (Eg F (Φ t) \ S).card ≤ (Eg F (Φ t)).card := by
          intro t
          have h1 := card_inter_add_card_sdiff (Eg F (Φ t)) S
          have h2 := card_pos.2 (hmeet t)
          omega
        have h1 := sum_le_sum fun t (_ : t ∈ univ) => each t
        rw [sum_add_distrib, sumE, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
        have h2 : U \ S ⊆ univ.biUnion fun t => Eg F (Φ t) \ S := by
          intro e he
          obtain ⟨heU, heS⟩ := mem_sdiff.1 he
          obtain ⟨t, _, ht⟩ := mem_biUnion.1 heU
          exact mem_biUnion.2 ⟨t, mem_univ _, mem_sdiff.2 ⟨ht, heS⟩⟩
        have h3 := (card_le_card h2).trans card_biUnion_le
        rw [card_sdiff_of_subset hSU] at h3
        omega
      have w := W_le (j := j - 2) hB (U \ S) (fun e he => nl e (mem_sdiff.1 he).1)
        (by have := card_le_card (sdiff_subset (s := U) (t := S)); omega)
      rw [card_sdiff_of_subset hSU, ← hp, ← hR] at w
      rw [← mul_sum]
      have w' : ∑ G ∈ R, has G (U \ S) ≤ (128 * j / N) ^ (U.card - S.card) * R.card :=
        w.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (by norm_num) hp0) hpj _) (Nat.cast_nonneg _))
      have t' : ((T : ℝ) ^ S.card)⁻¹ ≤ (128 / N) ^ S.card := by
        rw [← inv_pow]
        refine pow_le_pow_left₀ (by positivity) (Tinv.trans ?_) _
        exact div_le_div_of_nonneg_right (by norm_num) hN0.le
      refine (mul_le_mul t' w' (sum_nonneg fun _ _ => has_nonneg _ _) (by positivity)).trans ?_
      obtain ⟨a, ha⟩ : ∃ a, U.card = S.card + a := ⟨U.card - S.card, by omega⟩
      have ea : U.card - S.card = a := by omega
      have e : (128 / (N : ℝ)) ^ S.card * ((128 * j / N) ^ a * R.card) =
          128 ^ U.card * (j : ℝ) ^ a * R.card * ((N : ℝ) ^ U.card)⁻¹ := by
        rw [ha, div_pow, div_pow, mul_pow, pow_add, pow_add, mul_inv]
        ring
      rw [ea, e, hX]
      have h128 : (128 : ℝ) ^ U.card ≤ 128 ^ (4 * E) := pow_le_pow_right₀ (by norm_num) hUc
      have hja : (j : ℝ) ^ a ≤ (j : ℝ) ^ (4 * E) * ((j : ℝ)⁻¹) ^ 4 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hj0 _), ← pow_add]
        exact pow_le_pow_right₀ hj1 (by omega)
      have h1 := mul_le_mul h128 hja (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (Nat.cast_nonneg R.card) (inv_nonneg.2 (pow_nonneg hN0.le U.card)))
      exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
    refine (sum_le_sum perS).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have card : ((U.powerset.filter fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty).card : ℝ) ≤
        2 ^ (4 * E) := by
      have h : (U.powerset.filter fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty).card ≤ 2 ^ (4 * E) :=
        (card_filter_le _ _).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right two_pos hUc)
      exact_mod_cast h
    refine (mul_le_mul_of_nonneg_right card X0).trans_eq ?_
    rw [hX, hM]; ring
  refine (sum_le_sum fun Φ _ => perΦ Φ).trans ?_
  rw [← mul_sum]
  have h := sum_union_weight F hF hN1 (4 * E) 4 le_rfl
  rw [← hKc, ← hχ] at h
  refine (mul_le_mul_of_nonneg_left h M0).trans_eq ?_
  rw [hM]; ring


end

end HamiltonDecompositions.Conc
