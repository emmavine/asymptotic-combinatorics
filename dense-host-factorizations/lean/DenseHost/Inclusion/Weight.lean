module

public import DenseHost.Inclusion.Main
public import DenseHost.Inclusion.Tail

@[expose] public section

/-!
Exponential concentration from the means, and the weight of the factors of large norm.
-/

namespace DenseHost.Motifs

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch
open scoped Classical Topology

noncomputable section

variable {N n g j k L : ℕ} {G : SimpleGraph (Fin N)} {f : Bool} {cf : Motif L → ℝ} {s : ℝ}

/-! ## The exponential concentration from the means -/

/-- If all tilted means are close to `t`, the exponential moment of the total deviation is bounded. -/
lemma exp_dev {α ι : Type*} [Fintype ι] (S : Finset α) (T : ι → α → ℝ) (t : ι → ℝ) {ε σ : ℝ} (hσ : 0 ≤ σ)
    (h : ∀ cf : ι → ℝ, (∀ i, |cf i| ≤ 1) → ∀ u ∈ Set.Icc 0 σ, ∀ i,
      |∑ a ∈ S, Real.exp (u * ∑ i, cf i * T i a) * (T i a - t i)| ≤ ε * ∑ a ∈ S, Real.exp (u * ∑ i, cf i * T i a)) :
    ∑ a ∈ S, Real.exp (σ * ∑ i, |T i a - t i|) ≤
      2 ^ Fintype.card ι * (S.card * Real.exp (Fintype.card ι * ε * σ)) := by
  set sg : (ι → Bool) → ι → ℝ := fun b i => if b i then 1 else -1 with hsg
  have hsg1 : ∀ b i, |sg b i| ≤ 1 := fun b i => by rw [hsg]; dsimp only; split_ifs <;> simp
  -- one choice of signs
  have key : ∀ b : ι → Bool, ∑ a ∈ S, Real.exp (σ * ∑ i, sg b i * (T i a - t i)) ≤
      S.card * Real.exp (Fintype.card ι * ε * σ) := by
    intro b
    set V : α → ℝ := fun a => ∑ i, sg b i * (T i a - t i) with hV
    set B : ℝ := Fintype.card ι * ε with hB
    set F : ℝ → ℝ := fun u => (∑ a ∈ S, Real.exp (u * V a)) * Real.exp (-(B * u)) with hF
    have hd : ∀ u : ℝ, HasDerivAt F ((∑ a ∈ S, Real.exp (u * V a) * V a) * Real.exp (-(B * u)) +
        (∑ a ∈ S, Real.exp (u * V a)) * (Real.exp (-(B * u)) * -B)) u := by
      intro u
      refine HasDerivAt.mul ?_ ?_
      · refine HasDerivAt.fun_sum fun a _ => ?_
        have := ((hasDerivAt_id u).mul_const (V a)).exp
        simpa using this
      · have := ((hasDerivAt_id u).const_mul B).neg.exp
        simpa using this
    have hbound : ∀ u ∈ Set.Icc 0 σ, ∑ a ∈ S, Real.exp (u * V a) * V a ≤ B * ∑ a ∈ S, Real.exp (u * V a) := by
      intro u hu
      set τ : ℝ := ∑ i, sg b i * t i with hτ
      have hVe : ∀ a, V a = (∑ i, sg b i * T i a) - τ := by
        intro a
        rw [hV, hτ]; dsimp only
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      have he : ∀ a, Real.exp (u * V a) = Real.exp (-(u * τ)) * Real.exp (u * ∑ i, sg b i * T i a) := by
        intro a
        rw [← Real.exp_add, hVe]; congr 1; ring
      set Z : ℝ := ∑ a ∈ S, Real.exp (u * ∑ i, sg b i * T i a) with hZ
      have h1 : ∑ a ∈ S, Real.exp (u * V a) * V a = Real.exp (-(u * τ)) *
          ∑ i, sg b i * ∑ a ∈ S, Real.exp (u * ∑ i, sg b i * T i a) * (T i a - t i) := by
        rw [mul_sum]
        simp only [mul_sum (s := S)]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        have hVa : V a = ∑ i, sg b i * (T i a - t i) := rfl
        rw [he, hVa]
        generalize Real.exp (u * ∑ i, sg b i * T i a) = E
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      have h2 : ∑ a ∈ S, Real.exp (u * V a) = Real.exp (-(u * τ)) * Z := by
        rw [hZ, mul_sum]; exact sum_congr rfl fun a _ => he a
      have h3 : ∑ i, sg b i * ∑ a ∈ S, Real.exp (u * ∑ i, sg b i * T i a) * (T i a - t i) ≤ B * Z := by
        have h4 : ∀ i ∈ (univ : Finset ι),
            sg b i * ∑ a ∈ S, Real.exp (u * ∑ i, sg b i * T i a) * (T i a - t i) ≤ ε * Z := by
          intro i _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hsg1 b i)).trans (h (sg b) (hsg1 b) u hu i)
        refine (sum_le_sum h4).trans_eq ?_
        rw [sum_const, card_univ, nsmul_eq_mul, hB, mul_assoc]
      rw [h1, h2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have hanti : AntitoneOn F (Set.Icc 0 σ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 σ) (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [(hd u).deriv]
      have h1 := mul_le_mul_of_nonneg_right (hbound u (interior_subset hu)) (Real.exp_pos (-(B * u))).le
      nlinarith
    have h1 := hanti (Set.left_mem_Icc.2 hσ) (Set.right_mem_Icc.2 hσ) hσ
    have e0 : F 0 = S.card := by rw [hF]; simp
    rw [e0] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (B * σ)).le
    refine le_trans (le_of_eq ?_) h2
    rw [hF]; dsimp only
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h1 : ∀ a ∈ S, Real.exp (σ * ∑ i, |T i a - t i|) ≤
      ∑ b : ι → Bool, Real.exp (σ * ∑ i, sg b i * (T i a - t i)) := by
    intro a _
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun b => Real.exp (σ * ∑ i, sg b i * (T i a - t i)))
      (fun b _ => (Real.exp_pos _).le) (mem_univ fun i => decide (0 ≤ T i a - t i)))
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [hsg]; dsimp only
    by_cases hi : 0 ≤ T i a - t i
    · rw [if_pos (decide_eq_true hi), one_mul, abs_of_nonneg hi]
    · rw [if_neg (by simpa using hi), neg_one_mul, abs_of_neg (not_le.1 hi)]
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast; rfl

/-! ## The weight of the factors of large norm -/

lemma abs_Vs_le {H : SimpleGraph (Fin N)} (hH : IsRegular H j) (hj : 1 ≤ j) (hcf : ∀ F, |cf F| ≤ 1) :
    |Vs cf j H| ≤ Fintype.card (Motif L) * (N : ℝ) / j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  unfold Vs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ F ∈ (univ : Finset (Motif L)), |cf F * Tm F.1.2 j H| ≤ (N : ℝ) / j := by
    intro F _
    set v := F.1.1.val with hv
    have hv3 := motif_three F
    have hvh := motif_edges F
    have h1 : (embs F.1.2 H).card ≤ N * j ^ (v - 1) := by
      have hsub : embs F.1.2 H ⊆ univ.biUnion fun u => (embs F.1.2 H).filter fun φ => φ ⟨0, by omega⟩ = u :=
        fun φ hφ => mem_biUnion.2 ⟨φ ⟨0, by omega⟩, mem_univ _, mem_filter.2 ⟨hφ, rfl⟩⟩
      have h2 : ∀ u : Fin N, ((embs F.1.2 H).filter fun φ => φ ⟨0, by omega⟩ = u).card ≤ j ^ (v - 1) := by
        intro u
        refine card_agree F.2.1 H hj (fun w => (hH w).le) {⟨0, by omega⟩} (le_of_eq (card_singleton _).symm) one_pos _
          (filter_subset _ _) fun φ hφ φ' hφ' x hx => ?_
        rw [mem_singleton.1 hx, (mem_filter.1 hφ).2, (mem_filter.1 hφ').2]
      refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum fun u _ => h2 u).trans_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hcf F)).trans ?_
    unfold Tm
    rw [inj_eq, abs_of_nonneg (by positivity)]
    have h3 : (j : ℝ) ^ v ≤ (j : ℝ) ^ F.1.2.edgeFinset.card := pow_le_pow_right₀ (by exact_mod_cast hj) hvh
    have h4 : ((embs F.1.2 H).card : ℝ) ≤ (N : ℝ) * (j : ℝ) ^ (v - 1) := by exact_mod_cast h1
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hjr v) h3).trans ?_
    refine (div_le_div_of_nonneg_right h4 (pow_pos hjr v).le).trans_eq ?_
    have h5 : (j : ℝ) ^ v = (j : ℝ) ^ (v - 1) * j := by rw [← pow_succ]; congr 1; omega
    rw [h5]; field_simp
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

lemma card_edges_regular {H : SimpleGraph (Fin (2 * n))} (hH : IsRegular H j) : H.edgeFinset.card = n * j := by
  have h1 := H.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, H.degree v = j := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hH v]
    congr 1
    ext w; simp
  simp only [h2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have : 2 * (n * j) = 2 * H.edgeFinset.card := by rw [← h1]; ring
  omega

/-- The number of `k`-factors whose normalised adjacency matrix is far from `J/N`. -/
lemma card_bad {G : SimpleGraph (Fin (2 * n))} (hn : 0 < n) (hG : IsRegular G g) (hk : 0 < k) (hkg : k < g)
    {ε : ℝ} (hε : 0 ≤ ε) (hR : opNorm (centred G g) ≤ ε) :
    (((factors G k).filter fun A => ¬opNorm (centred A k) ≤ 2 * ε).card : ℝ) *
        (((k : ℝ) / g) ^ (n * k) * (1 - (k : ℝ) / g) ^ (n * (g - k))) ≤
      (8 * ((2 * n : ℕ) : ℝ) + 1) ^ (2 * (2 * n)) * Real.exp (-(((k : ℝ) * ε) ^ 2 / 32)) := by
  set p : ℝ := (k : ℝ) / g with hp
  have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hgr]; exact_mod_cast hkg.le
  set bad := (factors G k).filter fun A => ¬opNorm (centred A k) ≤ 2 * ε with hbad
  set τ : ℝ := (k : ℝ) * ε with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hsub : bad.image (fun A => A.edgeFinset) ⊆
      G.edgeFinset.powerset.filter fun W => τ < opNorm (devM G p W) := by
    intro W hW
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hW
    obtain ⟨hAf, hAn⟩ := mem_filter.1 hA
    obtain ⟨hAr, hAG⟩ := mem_factors.1 hAf
    refine mem_filter.2 ⟨mem_powerset.2 (SimpleGraph.edgeFinset_mono hAG), ?_⟩
    have e : devM G p A.edgeFinset = (k : ℝ) • centred A k + (-(k : ℝ)) • centred G g := by
      ext u v
      have h1 : (if s(u, v) ∈ A.edgeFinset then (1 : ℝ) else 0) = adj A u v := by
        unfold adj
        rw [Matrix.of_apply]
        exact if_congr (by simp) rfl rfl
      unfold devM
      rw [Matrix.of_apply, h1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp only [centred, Matrix.of_apply, smul_eq_mul, hp]
      field_simp
      ring
    have h2 : (k : ℝ) • centred A k = devM G p A.edgeFinset + (k : ℝ) • centred G g := by
      rw [e, neg_smul, neg_add_cancel_right]
    have h3 := opNorm_add_le (devM G p A.edgeFinset) ((k : ℝ) • centred G g)
    rw [← h2, opNorm_smul, opNorm_smul, abs_of_pos hkr] at h3
    have h4 : (k : ℝ) * (2 * ε) < k * opNorm (centred A k) := mul_lt_mul_of_pos_left (not_le.1 hAn) hkr
    have h5 : (k : ℝ) * opNorm (centred G g) ≤ k * ε := mul_le_mul_of_nonneg_left hR hkr.le
    rw [hτ]; linarith
  have h1 := norm_tail (N := 2 * n) (by omega) G hp0 hp1 hτ0
  refine le_trans ?_ h1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => wt_nonneg G hp0 hp1 W)
  have hinj : Set.InjOn (fun A : SimpleGraph (Fin (2 * n)) => A.edgeFinset) bad := by
    intro A _ B _ h
    exact SimpleGraph.edgeFinset_inj.1 h
  rw [sum_image hinj]
  have h2 : ∀ A ∈ bad, wt G p A.edgeFinset = p ^ (n * k) * (1 - p) ^ (n * (g - k)) := by
    intro A hA
    obtain ⟨hAr, -⟩ := mem_factors.1 (mem_filter.1 hA).1
    unfold wt
    rw [card_edges_regular (isRegular_iff.2 hAr), card_edges_regular hG, Nat.mul_sub]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]

end

end DenseHost.Motifs

namespace DenseHost

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

lemma tendsto_cast_two : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)

lemma ev_rpow {e C : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, C ≤ ((2 * n : ℕ) : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_cast_two).eventually_ge_atTop C

lemma ev_rpow_neg {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ((2 * n : ℕ) : ℝ) ^ (-e) ≤ ε :=
  ((tendsto_rpow_neg_atTop he).comp tendsto_cast_two).eventually_le_const hε

/-- The exponent estimate for the weight of the bad factors. -/
lemma beta_exponent {X M C7 ω' L' : ℝ} (hX : 1 ≤ X) (hM : 0 ≤ M) (hω : ω' ≤ 3 / 5) (hL : 0 ≤ L')
    (h : 32 * (2 * M + |C7| + 12 + 2 * L') ≤ X ^ ((3 : ℝ) / 20)) :
    2 * (M * X ^ (1 + ω')) + C7 * X ^ ((8 : ℝ) / 5) + 2 * X * Real.log (8 * X + 1) -
      X ^ ((7 : ℝ) / 4) / 32 ≤ -(L' * Real.log X) := by
  have hX0 : 0 < X := by linarith
  set Y := X ^ ((8 : ℝ) / 5) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0.le _
  have hsq : ∀ a : ℝ, 0 < a → Real.log a ≤ 2 * Real.sqrt a := by
    intro a ha
    have h1 := Real.log_le_rpow_div ha.le (ε := 1 / 2) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    linarith
  have hs1 : Real.sqrt X ≤ Y := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hs2 : X * Real.sqrt X ≤ Y := by
    have e : X * Real.sqrt X = X ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hX0, Real.rpow_one]
    rw [e]; exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h1 : M * X ^ (1 + ω') ≤ M * Y :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hM
  have h2 : C7 * Y ≤ |C7| * Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0
  have h3 : 2 * X * Real.log (8 * X + 1) ≤ 12 * Y := by
    have h4 : Real.log (8 * X + 1) ≤ 6 * Real.sqrt X := by
      refine (hsq _ (by linarith)).trans ?_
      have h5 : Real.sqrt (8 * X + 1) ≤ 3 * Real.sqrt X := by
        have e : 3 * Real.sqrt X = Real.sqrt (9 * X) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [e]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * X by linarith)
    nlinarith
  have h7 : L' * Real.log X ≤ 2 * L' * Y := by
    have := mul_le_mul_of_nonneg_left ((hsq X hX0).trans (mul_le_mul_of_nonneg_left hs1 (by norm_num))) hL
    linarith
  have h8 : (2 * M + |C7| + 12 + 2 * L') * Y ≤ X ^ ((7 : ℝ) / 4) / 32 := by
    have e : X ^ ((7 : ℝ) / 4) = X ^ ((3 : ℝ) / 20) * Y := by
      rw [hY, ← Real.rpow_add hX0]; norm_num
    rw [e, le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right h hY0
    nlinarith
  nlinarith

end

end DenseHost
