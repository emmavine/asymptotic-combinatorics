module

public import OneFactorizations.CentredMoments.Variance
public import OneFactorizations.MeanBound.Pairs

@[expose] public section

/-!
# Counting copies of a fixed graph

* the dispersion of a combination of injective counts, for arbitrary coefficients;
* the mean of `inj F` at the degrees `j` and `j - 1`;
* the fourth moment of the number of copies created by adding a perfect matching.
-/

namespace OneFactorizations.MeanBound

open Finset Filter Equiv OneFactorizations.Inclusion OneFactorizations.Sequential OneFactorizations.CentredMoments
open scoped Classical Topology

noncomputable section

/-! ## Dispersion -/

/-- `CentredMoments.taylor_dispersion`, for arbitrary coefficients of the right size (same proof). -/
theorem disp_comb (K : ℕ) (v : Fin K → ℕ) (F : ∀ i, SimpleGraph (Fin (v i)))
    (hF : ∀ i, v i + 1 ≤ (F i).edgeFinset.card + Nat.card (F i).ConnectedComponent)
    (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ Dc : ℝ, 0 ≤ Dc ∧ ∀ᶠ n in atTop, ∀ i₀ : ℕ, 1 ≤ i₀ → i₀ + 2 ≤ 2 * n → ∀ c : Fin K → ℝ,
      (∀ i, |c i| * ((2 * n : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
          (i₀ : ℝ) ^ (F i).edgeFinset.card ≤ C1 * (2 * n : ℕ)) →
      Disp (2 * n) i₀ (fun G => ∑ i, c i * inj (F i) G)
        (Dc * ((i₀ : ℝ)⁻¹) ^ 3 * (regs (2 * n) i₀).card) := by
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
  intro i₀ hj1 hj2 c hc
  set N := 2 * n with hN
  have hstd : ∀ i : Fin K, Std N i₀ (F i).edgeFinset.card CA := by
    intro i
    have le : (F i).edgeFinset.card ≤ Em := le_sup (f := fun i => (F i).edgeFinset.card)
      (mem_univ i)
    exact ⟨hj1, hj2, hCA, fun H hH hK => hA n i₀ hnA hj1 hj2 H hH (by omega)⟩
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

/-! ## Copies -/

variable {N v : ℕ}

/-- The edges of the copy `φ` of `F`. -/
def Eg (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) : Finset (Sym2 (Fin N)) :=
  F.edgeFinset.image (Sym2.map φ)

lemma card_Eg (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) :
    (Eg F φ).card = F.edgeFinset.card :=
  card_image_of_injective _ (Sym2.map.injective φ.injective)

lemma map_le_iff (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) (G : SimpleGraph (Fin N)) :
    F.map φ ≤ G ↔ ∀ e ∈ Eg F φ, e ∈ G.edgeSet := by
  constructor
  · intro h e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    induction f using Sym2.inductionOn with
    | hf a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hf
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      exact h ((SimpleGraph.map_adj_apply (f := φ)).2 hf)
  · intro h x y hxy
    obtain ⟨_, a, b, hab, rfl, rfl⟩ := hxy
    have := h (Sym2.map φ s(a, b)) (mem_image_of_mem _ (by simpa using hab))
    rwa [Sym2.map_mk, SimpleGraph.mem_edgeSet] at this

lemma nonLoop_Eg (F : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin N) : NonLoop (Eg F φ) := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.1 he
  rw [Sym2.isDiag_map φ.injective]
  exact F.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 hf)

lemma has_eq (G : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) :
    has G E = if ∀ e ∈ E, e ∈ G.edgeSet then 1 else 0 := by
  unfold has ind
  split_ifs with h
  · exact prod_eq_one fun e he => if_pos (h e he)
  · push Not at h
    obtain ⟨e, he, hn⟩ := h
    exact prod_eq_zero he (if_neg hn)

lemma has_nonneg (G : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) : 0 ≤ has G E := by
  rw [has_eq]; split_ifs <;> norm_num

lemma inj_eq_sum (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) :
    inj F G = ∑ φ : Fin v ↪ Fin N, has G (Eg F φ) := by
  unfold inj
  rw [← sum_boole]
  exact sum_congr rfl fun φ _ => by rw [has_eq]; exact if_congr (map_le_iff F φ G) rfl rfl

/-! ## Mean inclusion probabilities -/

/-- `μ_i(H ⊆ G) = p_i^{|H|} (1 + O(1/i))`. -/
lemma incl (E : ℕ) : ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ n i N : ℕ, N = 2 * n → A ≤ n → 1 ≤ i →
    i + 2 ≤ N → ∀ H : Finset (Sym2 (Fin N)), NonLoop H → H.card ≤ E →
    |(∑ G ∈ regs N i, has G H) - pr N i ^ H.card * (regs N i).card| ≤
      2 ^ E * C * pr N i ^ H.card * (i : ℝ)⁻¹ * (regs N i).card := by
  obtain ⟨C, A, hC, hm⟩ := moment_count E
  refine ⟨C, max A 1, hC, fun n i N hN hn hi1 hi2 H hH hE => ?_⟩
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  subst hN
  revert H
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  rw [← hN] at hi2 ⊢
  intro H hH hE
  have hm' : ∀ T : Finset (Sym2 (Fin N)), NonLoop T → T.card ≤ E →
      |Mo i T| ≤ C * pr N i ^ T.card * ((i : ℝ)⁻¹) ^ ((T.card + 1) / 2) * (regs N i).card := by
    subst hN
    exact hm n i hnA hi1 hi2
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

/-- The means of `inj F` at the degrees `j - 1` and `j` differ by `O(1/j)` after scaling. -/
lemma mean_shift (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j : ℕ, 2 ≤ j → j + 2 ≤ 2 * n → ∀ c : ℝ,
      |c| * ((2 * n : ℕ) : ℝ) ^ Nat.card F.ConnectedComponent * (j : ℝ) ^ F.edgeFinset.card ≤
        C1 * (2 * n : ℕ) →
      |c| * |Emu (2 * n) (j - 1) (inj F) - Emu (2 * n) j (inj F)| ≤ B * (j : ℝ)⁻¹ := by
  set E := F.edgeFinset.card with hE
  set χ := Nat.card F.ConnectedComponent with hχ
  obtain ⟨C, A, hC, h⟩ := incl E
  set D : ℝ := 2 ^ E * C with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C1 * 2 ^ E * (3 * D + E), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max A 2)] with n hn j hj2 hjN c hc
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  rw [← hN] at hjN hc ⊢
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj2r : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  set p := pr N j with hp
  set p' := pr N (j - 1) with hp'
  have hp0 : 0 ≤ p := div_nonneg hj0.le hd.le
  have hp'0 : 0 ≤ p' := div_nonneg (Nat.cast_nonneg _) hd.le
  have cj : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have pp : p' = p * (1 - (j : ℝ)⁻¹) := by
    rw [hp, hp', pr, pr, cj]; field_simp
  have inv1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have inv0 : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have q1 : (1 - (j : ℝ)⁻¹) ^ E ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have q2 : 1 - E * (j : ℝ)⁻¹ ≤ (1 - (j : ℝ)⁻¹) ^ E := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(j : ℝ)⁻¹ by linarith) E
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at this
    exact this
  have pe : p' ^ E = p ^ E * (1 - (j : ℝ)⁻¹) ^ E := by rw [pp, mul_pow]
  have pe' : p' ^ E ≤ p ^ E := by rw [pe]; exact mul_le_of_le_one_right (pow_nonneg hp0 _) q1
  have inv2 : ((j - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (j : ℝ)⁻¹ := by
    rw [cj, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hj0]
    linarith
  have hne : ∀ i, 1 ≤ i → i ≤ j → (0 : ℝ) < (regs N i).card := by
    intro i hi hij
    have h := zbar_pos (n := n) (by omega) (j := i) hi (show i ≤ 2 * n - 1 by omega)
    rw [← hN] at h
    by_contra h0
    push Not at h0
    have : (regs N i).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    unfold zbar Emu at h
    rw [card_eq_zero.1 this] at h
    simp at h
  -- one copy
  have one : ∀ φ : Fin v ↪ Fin N,
      |(∑ G ∈ regs N (j - 1), has G (Eg F φ)) / (regs N (j - 1)).card -
        (∑ G ∈ regs N j, has G (Eg F φ)) / (regs N j).card| ≤
        p ^ E * (3 * D + E) * (j : ℝ)⁻¹ := by
    intro φ
    have near : ∀ i, 1 ≤ i → i ≤ j →
        |(∑ G ∈ regs N i, has G (Eg F φ)) / (regs N i).card - pr N i ^ E| ≤
          D * pr N i ^ E * (i : ℝ)⁻¹ := by
      intro i hi hij
      have hR := hne i hi hij
      have h1 := h n i N hN hnA hi (by omega) (Eg F φ) (nonLoop_Eg F φ) (card_Eg F φ).le
      rw [card_Eg, ← hE] at h1
      rw [div_sub' hR.ne', abs_div, abs_of_pos hR, div_le_iff₀ hR, mul_comm ((regs N i).card : ℝ)]
      exact h1
    have a := near (j - 1) (by omega) (by omega)
    have b := near j (by omega) le_rfl
    rw [← hp'] at a
    rw [← hp] at b
    have a' : D * p' ^ E * ((j - 1 : ℕ) : ℝ)⁻¹ ≤ D * p ^ E * (2 * (j : ℝ)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left pe' hD0) inv2 (by positivity)
        (mul_nonneg hD0 (pow_nonneg hp0 _))
    have c' : |p' ^ E - p ^ E| ≤ p ^ E * (E * (j : ℝ)⁻¹) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 pe'), pe, ← mul_one_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp0 _)
    have t := abs_sub_le ((∑ G ∈ regs N (j - 1), has G (Eg F φ)) / (regs N (j - 1)).card)
      (p' ^ E) ((∑ G ∈ regs N j, has G (Eg F φ)) / (regs N j).card)
    have t' := abs_sub_le (p' ^ E) (p ^ E)
      ((∑ G ∈ regs N j, has G (Eg F φ)) / (regs N j).card)
    rw [abs_sub_comm (p ^ E)] at t'
    have e : p ^ E * (3 * D + E) * (j : ℝ)⁻¹ = D * p ^ E * (2 * (j : ℝ)⁻¹) +
        p ^ E * (E * (j : ℝ)⁻¹) + D * p ^ E * (j : ℝ)⁻¹ := by ring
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
  have tot : |Emu N (j - 1) (inj F) - Emu N j (inj F)| ≤
      (N : ℝ) ^ v * (p ^ E * (3 * D + E) * (j : ℝ)⁻¹) := by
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
  have := mul_le_mul_of_nonneg_right key (show 0 ≤ (3 * D + E) * (j : ℝ)⁻¹ by positivity)
  exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))

/-! ## New copies -/

/-- Adding the vertices of `W` to the other side costs at least `|W| + 1 - χ` edges. -/
lemma card_le_edges (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) (W : Finset (Fin v)) :
    W.card + 1 ≤ (F.edgeFinset.filter fun e => ∃ x ∈ e, x ∈ W).card +
      Nat.card F.ConnectedComponent := by
  set T := F.edgeFinset.filter fun e => ∃ x ∈ e, x ∈ W with hT
  rcases eq_or_ne W univ with hW | hW
  · have : T = F.edgeFinset := by
      refine filter_true_of_mem fun e _ => ?_
      induction e using Sym2.inductionOn with
      | hf a b => exact ⟨a, Sym2.mem_mk_left _ _, hW ▸ mem_univ _⟩
    rw [this, hW, card_univ, Fintype.card_fin]
    exact hF
  obtain ⟨x0, hx0⟩ : ∃ x, x ∉ W := by
    by_contra h
    push Not at h
    exact hW (eq_univ_iff_forall.2 h)
  set S : Set (Sym2 (Fin v)) := {e | e ∈ F.edgeSet ∧ ∀ x ∈ e, x ∉ W} with hS
  have eF : SimpleGraph.fromEdgeSet (S ∪ (T : Set (Sym2 (Fin v)))) = F := by
    have : S ∪ (T : Set (Sym2 (Fin v))) = F.edgeSet := by
      ext e
      simp only [Set.mem_union, hS, Set.mem_setOf_eq, hT, coe_filter, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hx : ∃ x ∈ e, x ∈ W
        · exact Or.inr ⟨h, hx⟩
        · exact Or.inl ⟨h, fun x hxe hxW => hx ⟨x, hxe, hxW⟩⟩
    rw [this, SimpleGraph.fromEdgeSet_edgeSet]
  have le := Cumulants.chiG_le_add S T
  rw [eF] at le
  set H := SimpleGraph.fromEdgeSet S with hH
  have iso : ∀ w ∈ W, ∀ y, H.Reachable w y → y = w := by
    intro w hw y ⟨q⟩
    cases q with
    | nil => rfl
    | cons h _ =>
      rw [hH, SimpleGraph.fromEdgeSet_adj] at h
      exact absurd hw (h.1.2 w (Sym2.mem_mk_left _ _))
  have lower : W.card + 1 ≤ Cumulants.chiG H := by
    set f : Option W → H.ConnectedComponent := fun o =>
      H.connectedComponentMk (o.elim x0 Subtype.val) with hf
    have finj : Function.Injective f := by
      intro a b h
      have hr := SimpleGraph.ConnectedComponent.exact h
      match a, b with
      | none, none => rfl
      | some a, none =>
        have := iso a.1 a.2 x0 hr
        exact absurd (this ▸ a.2) hx0
      | none, some b =>
        have := iso b.1 b.2 x0 hr.symm
        exact absurd (this ▸ b.2) hx0
      | some a, some b =>
        have := iso a.1 a.2 b.1 hr
        exact congrArg some (Subtype.ext this.symm)
    have := Nat.card_le_card_of_injective f finj
    rwa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe] at this
  have e : Cumulants.chiG F = Nat.card F.ConnectedComponent := rfl
  omega

/-- The weight of one more copy. -/
lemma sum_new_weight (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) (hN : 1 ≤ N)
    (A : Finset (Sym2 (Fin N))) (a0 : ℕ) (hA : A.card ≤ a0) :
    ∑ φ : Fin v ↪ Fin N, ((N : ℝ) ^ (Eg F φ \ A).card)⁻¹ ≤
      2 ^ v * (2 * a0 + 1 : ℝ) ^ v * ((N : ℝ) ^ Nat.card F.ConnectedComponent / N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set χ := Nat.card F.ConnectedComponent with hχ
  set V := A.biUnion Sym2.toFinset with hV
  have hVc : V.card ≤ 2 * a0 := by
    refine card_biUnion_le.trans ?_
    have : ∑ e ∈ A, e.toFinset.card ≤ A.card * 2 := by
      refine (sum_le_card_nsmul _ _ 2 fun e _ => ?_).trans_eq (by rw [smul_eq_mul])
      rw [Sym2.card_toFinset]
      split <;> omega
    omega
  set out : (Fin v ↪ Fin N) → Finset (Fin v) := fun φ => univ.filter fun x => φ x ∉ V with hout
  rw [← sum_fiberwise_of_maps_to (g := out) (t := (univ : Finset (Fin v)).powerset)
    (fun _ _ => mem_powerset.2 (subset_univ _))]
  have each : ∀ W ∈ (univ : Finset (Fin v)).powerset,
      ∑ φ ∈ univ.filter (fun φ => out φ = W), ((N : ℝ) ^ (Eg F φ \ A).card)⁻¹ ≤
        (2 * a0 + 1 : ℝ) ^ v * ((N : ℝ) ^ χ / N) := by
    intro W _
    set EW := F.edgeFinset.filter fun e => ∃ x ∈ e, x ∈ W with hEW
    have term : ∀ φ ∈ univ.filter (fun φ => out φ = W),
        ((N : ℝ) ^ (Eg F φ \ A).card)⁻¹ ≤ ((N : ℝ) ^ EW.card)⁻¹ := by
      intro φ hφ
      rw [mem_filter] at hφ
      refine inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 ?_)
      rw [← card_image_of_injective EW (Sym2.map.injective φ.injective)]
      refine card_le_card fun e he => ?_
      obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      obtain ⟨hf1, x, hxf, hxW⟩ := mem_filter.1 hf
      refine mem_sdiff.2 ⟨mem_image_of_mem _ hf1, fun hA' => ?_⟩
      rw [← hφ.2] at hxW
      refine (mem_filter.1 hxW).2 (mem_biUnion.2 ⟨_, hA', Sym2.mem_toFinset.2 ?_⟩)
      exact Sym2.mem_map.2 ⟨x, hxf, rfl⟩
    have count : (univ.filter fun φ => out φ = W).card ≤ N ^ W.card * (2 * a0 + 1) ^ v := by
      have h1 : (univ.filter fun φ => out φ = W).card ≤
          (Fintype.piFinset fun x => if x ∈ W then (univ : Finset (Fin N)) else V).card := by
        refine card_le_card_of_injOn (fun φ => ⇑φ) (fun φ hφ => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        rw [mem_coe, mem_filter] at hφ
        rw [mem_coe, Fintype.mem_piFinset]
        intro x
        split_ifs with hx
        · exact mem_univ _
        · by_contra h
          exact hx (hφ.2 ▸ mem_filter.2 ⟨mem_univ _, h⟩)
      refine h1.trans ?_
      have e : ∀ x : Fin v, (if x ∈ W then (univ : Finset (Fin N)) else V).card =
          if x ∈ W then N else V.card := fun x => by
        split_ifs
        · rw [card_univ, Fintype.card_fin]
        · rfl
      rw [Fintype.card_piFinset, prod_congr rfl fun x _ => e x, prod_ite, prod_const, prod_const]
      refine Nat.mul_le_mul (le_of_eq ?_) ?_
      · rw [filter_univ_mem]
      · refine (Nat.pow_le_pow_left (show V.card ≤ 2 * a0 + 1 by omega) _).trans
          (Nat.pow_le_pow_right (by omega) ?_)
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (sum_le_sum term).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have c' : ((univ.filter fun φ => out φ = W).card : ℝ) ≤
        (N : ℝ) ^ W.card * (2 * a0 + 1 : ℝ) ^ v := by exact_mod_cast count
    refine (mul_le_mul_of_nonneg_right c' (by positivity)).trans ?_
    have comb := card_le_edges F hF W
    rw [← hEW, ← hχ] at comb
    have pw : (N : ℝ) ^ W.card * ((N : ℝ) ^ EW.card)⁻¹ ≤ (N : ℝ) ^ χ / N := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hN0 _) hN0, ← pow_succ, ← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have := mul_le_mul_of_nonneg_left pw (show (0 : ℝ) ≤ (2 * a0 + 1 : ℝ) ^ v by positivity)
    exact le_trans (le_of_eq (by ring)) this
  refine (sum_le_sum each).trans_eq ?_
  rw [sum_const, card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The union of the edge sets of several copies. -/
def Un (F : SimpleGraph (Fin v)) {k : ℕ} (Φ : Fin k → (Fin v ↪ Fin N)) :
    Finset (Sym2 (Fin N)) := univ.biUnion fun t => Eg F (Φ t)

lemma sum_union_weight (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) (hN : 1 ≤ N) (a0 : ℕ) :
    ∀ k : ℕ, k * F.edgeFinset.card ≤ a0 →
      ∑ Φ : Fin k → (Fin v ↪ Fin N), ((N : ℝ) ^ (Un F Φ).card)⁻¹ ≤
        (2 ^ v * (2 * a0 + 1 : ℝ) ^ v *
          ((N : ℝ) ^ Nat.card F.ConnectedComponent / N)) ^ k := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set X := 2 ^ v * (2 * a0 + 1 : ℝ) ^ v * ((N : ℝ) ^ Nat.card F.ConnectedComponent / N) with hX
  have X0 : 0 ≤ X := by rw [hX]; positivity
  intro k
  induction k with
  | zero =>
    intro _
    simp [Un]
  | succ k ih =>
    intro hk
    rw [Nat.succ_mul] at hk
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => (Fin v ↪ Fin N)).sum_comp,
      Fintype.sum_prod_type_right]
    have key : ∀ Ψ : Fin k → (Fin v ↪ Fin N),
        ∑ φ : Fin v ↪ Fin N,
          ((N : ℝ) ^ (Un F (Fin.cons (α := fun _ => Fin v ↪ Fin N) φ Ψ)).card)⁻¹ ≤
        X * ((N : ℝ) ^ (Un F Ψ).card)⁻¹ := by
      intro Ψ
      have eu : ∀ φ : Fin v ↪ Fin N,
          Un F (Fin.cons (α := fun _ => Fin v ↪ Fin N) φ Ψ) = Un F Ψ ∪ Eg F φ := by
        intro φ
        ext e
        simp only [Un, mem_biUnion, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨t, ht⟩
          cases t using Fin.cases with
          | zero => exact Or.inr ht
          | succ t => exact Or.inl ⟨t, by rwa [Fin.cons_succ] at ht⟩
        · rintro (⟨t, ht⟩ | h)
          · exact ⟨t.succ, by rwa [Fin.cons_succ]⟩
          · exact ⟨0, h⟩
      have ec : ∀ φ : Fin v ↪ Fin N,
          ((N : ℝ) ^ (Un F (Fin.cons (α := fun _ => Fin v ↪ Fin N) φ Ψ)).card)⁻¹ =
          ((N : ℝ) ^ (Eg F φ \ Un F Ψ).card)⁻¹ * ((N : ℝ) ^ (Un F Ψ).card)⁻¹ := by
        intro φ
        have : (Un F Ψ ∪ Eg F φ).card = (Eg F φ \ Un F Ψ).card + (Un F Ψ).card := by
          rw [card_sdiff_add_card, union_comm]
        rw [eu, this, pow_add, mul_inv]
      rw [sum_congr rfl fun φ _ => ec φ, ← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine sum_new_weight F hF hN _ a0 ?_
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun t _ => card_Eg F (Ψ t), sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega
    refine (sum_le_sum fun Ψ _ => key Ψ).trans ?_
    rw [← mul_sum, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (by omega)) X0

/-- The number of copies of `F` in `G + σ` which are not in `G`. -/
def newc (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (σ : Perm (Fin N)) : ℝ :=
  ∑ φ : Fin v ↪ Fin N, if F.map φ ≤ G ⊔ mg σ ∧ ¬F.map φ ≤ G then 1 else 0

lemma inj_add (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (σ : Perm (Fin N)) :
    inj F (G ⊔ mg σ) = inj F G + newc F G σ := by
  unfold inj newc
  rw [← sum_boole, ← sum_boole, ← sum_add_distrib]
  refine sum_congr rfl fun φ _ => ?_
  by_cases h : F.map φ ≤ G
  · rw [if_pos h, if_pos (h.trans le_sup_left), if_neg (fun a => a.2 h), add_zero]
  · rw [if_neg h, zero_add]
    exact if_congr (and_iff_left h).symm rfl rfl

lemma newc_nonneg (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) (σ : Perm (Fin N)) :
    0 ≤ newc F G σ :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The fourth moment over the matchings, for a fixed graph `G`. -/
lemma sum_newc_four (F : SimpleGraph (Fin v)) {G : SimpleGraph (Fin N)} {D T : ℕ}
    (hH : Gᶜ ∈ regs N D) (hT0 : 0 < T)
    (hT : T + N + 2 * (4 * F.edgeFinset.card) + 1 ≤ 2 * D) :
    ∑ σ ∈ Mh Gᶜ, newc F G σ ^ 4 ≤
      (Mh Gᶜ).card * ∑ Φ : Fin 4 → (Fin v ↪ Fin N),
        ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
          ((T : ℝ) ^ S.card)⁻¹ * has G (Un F Φ \ S) := by
  have pt : ∀ σ ∈ Mh Gᶜ, newc F G σ ^ 4 ≤ ∑ Φ : Fin 4 → (Fin v ↪ Fin N),
      ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
        (if Uses σ S then (1 : ℝ) else 0) * has G (Un F Φ \ S) := by
    intro σ _
    unfold newc
    rw [Fintype.sum_pow]
    refine sum_le_sum fun Φ _ => ?_
    have rhs0 : 0 ≤ ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
        (if Uses σ S then (1 : ℝ) else 0) * has G (Un F Φ \ S) :=
      sum_nonneg fun S _ => mul_nonneg (by split_ifs <;> norm_num) (has_nonneg _ _)
    by_cases all : ∀ t, F.map (Φ t) ≤ G ⊔ mg σ ∧ ¬F.map (Φ t) ≤ G
    swap
    · push Not at all
      obtain ⟨t, ht⟩ := all
      rw [prod_eq_zero (mem_univ t) (if_neg fun h => h.2 (ht h.1))]
      exact rhs0
    rw [prod_eq_one fun t _ => if_pos (all t)]
    set S := (Un F Φ).filter fun e => e ∈ (mg σ).edgeSet with hS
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
  have h := match_prob hH T S (by omega)
  have h' : (T : ℝ) ^ S.card * (((Mh Gᶜ).filter fun σ => Uses σ S).card : ℝ) ≤
      (Mh Gᶜ).card := by exact_mod_cast h
  have T0 : (0 : ℝ) < (T : ℝ) ^ S.card := pow_pos (by exact_mod_cast hT0) _
  rw [← div_eq_mul_inv, le_div_iff₀ T0, mul_comm]
  exact h'

/-- **The fourth moment of the new copies**, over `(G, σ)`. -/
lemma new_moment (F : SimpleGraph (Fin v))
    (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j : ℕ, 2 ≤ j → 2 * j < n →
      ∑ G ∈ regs (2 * n) (j - 1), (∑ σ ∈ Mh Gᶜ, newc F G σ ^ 4) / (Mh Gᶜ).card ≤
        B * (j : ℝ) ^ (4 * F.edgeFinset.card) * ((j : ℝ)⁻¹) ^ 4 *
          (((2 * n : ℕ) : ℝ) ^ Nat.card F.ConnectedComponent / (2 * n : ℕ)) ^ 4 *
          (regs (2 * n) (j - 1)).card := by
  set E := F.edgeFinset.card with hE
  set χ := Nat.card F.ConnectedComponent with hχ
  set Kc : ℝ := 2 ^ v * (2 * (4 * E : ℕ) + 1 : ℝ) ^ v with hKc
  refine ⟨2 ^ (4 * E) * 128 ^ (4 * E) * Kc ^ 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (64 * E + 64)] with n hn j hj2 hjn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  rw [← hN]
  have hn2 : 2 ≤ n := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  set T := n / 2 with hT
  have hT0 : 0 < T := by omega
  have Tinv : (T : ℝ)⁻¹ ≤ 8 / N := by
    have h : N ≤ 8 * T := by omega
    have h' : (N : ℝ) ≤ 8 * T := by exact_mod_cast h
    have T0 : (0 : ℝ) < T := by exact_mod_cast hT0
    rw [inv_eq_one_div, div_le_div_iff₀ T0 hN0]
    linarith
  have hB : Big N (j - 1) (2 * (4 * E) + 4) := ⟨by omega, by omega, by omega, by omega⟩
  set R := regs N (j - 1) with hR
  set p := pr N (j - 1) with hp
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hd.le
  have hpj : 64 * p ≤ 128 * j / N := by
    have cj : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
    have : p ≤ 2 * j / N := by
      rw [hp, pr, div_le_div_iff₀ hd hN0]
      refine (mul_le_mul_of_nonneg_right cj hN0.le).trans ?_
      nlinarith
    refine (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
    ring
  -- for each graph
  have perG : ∀ G ∈ R, (∑ σ ∈ Mh Gᶜ, newc F G σ ^ 4) / (Mh Gᶜ).card ≤
      ∑ Φ : Fin 4 → (Fin v ↪ Fin N),
        ∑ S ∈ (Un F Φ).powerset.filter (fun S => ∀ t, (Eg F (Φ t) ∩ S).Nonempty),
          ((T : ℝ) ^ S.card)⁻¹ * has G (Un F Φ \ S) := by
    intro G hG
    have hH : Gᶜ ∈ regs N (N - j) := by
      have h := Entropy.compl_mem_regs hG
      rwa [show N - 1 - (j - 1) = N - j by omega] at h
    have h := sum_newc_four F hH hT0 (by rw [← hE]; omega)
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
      have w := W_le (j := j - 1) hB (U \ S) (fun e he => nl e (mem_sdiff.1 he).1)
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

end OneFactorizations.MeanBound
