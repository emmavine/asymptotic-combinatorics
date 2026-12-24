module

public import DenseHost.Inclusion.Weight

@[expose] public section

/-!
The tilted means of the motif counts (the three regimes).
-/

namespace DenseHost

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 8000000 in
/-- **The tilted means** (the heart of Proposition 8.1). -/
theorem mean_core (h7 : Section7aWeak) (L : ℕ) (c₀ : ℝ) (hc : 0 < c₀) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 10) :
    ∃ ω' > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ j₀ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))),
      IsHost c₀ δ G g → ∀ j, j₀ ≤ j → j < g → ∀ cf : Motif L → ℝ, (∀ F, |cf F| ≤ 1) → ∀ s : ℝ, 0 ≤ s →
        s ≤ (j : ℝ) ^ (1 + ω') → ∀ F : Motif L,
          |∑ H ∈ factors G j, Real.exp (s * Vs cf j H) * (Tm F.1.2 j H - tref F.1.2 G g j)| ≤
            C * (j : ℝ) ^ (-(1 + 2 * ω')) * ∑ H ∈ factors G j, Real.exp (s * Vs cf j H) := by
  -- parameters
  set α : ℝ := δ / (20 * (L + 1)) with hα
  have hL1 : (0 : ℝ) < 20 * (L + 1) := by positivity
  have hα0 : 0 < α := div_pos hδ hL1
  have hαL : α * (20 * (L + 1)) = δ := div_mul_cancel₀ _ hL1.ne'
  have hαδ : α * 20 ≤ δ := by
    have : α * 20 ≤ α * (20 * (L + 1)) :=
      mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ L := Nat.cast_nonneg _; linarith) hα0.le
    linarith
  have hα1 : α ≤ 1 / 200 := by linarith
  set ω' : ℝ := α / 10 with hω'
  have hω0 : 0 < ω' := by positivity
  set c1 : ℝ := min c₀ 1 with hc1
  have hc10 : 0 < c1 := lt_min hc one_pos
  have hc11 : c1 ≤ 1 := min_le_right _ _
  set s0 : ℕ := ⌈3 / α⌉₊ + 1 with hs0
  set t : ℕ := s0 + 1 with ht
  have ht1 : 1 ≤ t := by omega
  have hαs : 3 ≤ α * s0 := by
    have h1 : 3 / α ≤ (s0 : ℝ) := by
      rw [hs0]; push_cast
      linarith [Nat.le_ceil (3 / α)]
    rw [div_le_iff₀ hα0, mul_comm] at h1
    exact h1
  obtain ⟨sp, Cp, hCp, hpres⟩ := presence hc
  set np : ℕ := 2 * (sp + 1) with hnp
  set P : ℝ := max (Cp * Real.exp 1) 1 with hP
  have hP1 : 1 ≤ P := le_max_right _ _
  have hinc := fun v : ℕ => inclusion_avg L v hc10 hP1
  choose Cv hCv0 hCv using hinc
  set Ci : ℝ := ∑ v ∈ range (L + 1), Cv v with hCi
  have hCi0 : 0 ≤ Ci := sum_nonneg fun v _ => hCv0 v
  obtain ⟨C7, n7, h7'⟩ := h7 c₀ hc δ hδ hδ'
  obtain ⟨Np, hNp⟩ := hpres (2 * L + t)
  set M : ℝ := ((Fintype.card (Motif L) : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set Kθ : ℝ := 4 + 2 / c1 with hKθ
  set Ke : ℝ := Kθ ^ s0 + 4 * Kc (2 * t) L / c1 ^ 2 with hKe
  have hKc := Kc_nonneg (2 * t) L
  have hKθ0 : 0 ≤ Kθ := by positivity
  have hKe0 : 0 ≤ Ke := by positivity
  set KA : ℝ := Ka L t c1 P with hKA
  set KB : ℝ := Kb L t c1 P * (2 / c1) with hKB
  set KC : ℝ := 2 * ((2 / c1) * C1 L (2 * t) * (P ^ (2 * L + t) + 1) + 2 * Kr L t * 5) with hKC
  have hKA0 : 0 ≤ KA := Ka_nonneg _ _ hc10 hP1
  have hKB0 : 0 ≤ KB := mul_nonneg (Kb_nonneg _ _ hc10 hP1) (by positivity)
  have hC10 := C1_nonneg L (2 * t)
  have hP0 : 0 ≤ P := by linarith
  have hKr0 := Kr_nonneg L t
  have hKC0 : 0 ≤ KC := by positivity
  set Kt : ℝ := 2 + 2 * Ke + 2 * KA + KB / c1 + KC with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  set C : ℝ := 4 ^ L * (c1⁻¹) ^ L * (Ci * Kt) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the thresholds
  have hj0 : ∀ᶠ j : ℕ in atTop, 2 * t + 2 ≤ j ∧ np + 2 ≤ j ∧ C1 L (2 * t) + C1 L np ≤ (j : ℝ) ^ (1 - ω') := by
    refine (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ?_)
    exact ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - ω' by rw [hω']; linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hj0
  have hn0 : ∀ᶠ n : ℕ in atTop, 0 < n ∧ n7 ≤ n ∧ Np ≤ 2 * n ∧ ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ 1 / 10 ∧
      (8 * L : ℝ) / c1 ≤ ((2 * n : ℕ) : ℝ) ∧
      32 * (2 * M + |C7| + 12 + 2 * ((L : ℝ) + 4)) ≤ ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 20) := by
    refine (eventually_gt_atTop 0).and ((eventually_ge_atTop n7).and ?_)
    refine ((eventually_ge_atTop Np).mono fun n h => by omega).and ((ev_rpow_neg hδ (by norm_num)).and ?_)
    refine (tendsto_cast_two.eventually_ge_atTop _).and (ev_rpow (by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hn0
  refine ⟨ω', hω0, C, hC0, j₀, n₀, fun n hn g => ?_⟩
  obtain ⟨hnpos, hn7, hNp2, hRs, hNL, hbe⟩ := hn₀ n hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  rw [← hNdef] at hNp2 hRs hNL hbe ⊢
  intro G hG j hj hjg cf hcf s hs hsj F
  obtain ⟨hjt, hjnp, hjC⟩ := hj₀ j hj
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hj1 : 1 ≤ j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjr1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  -- the degrees
  have hgN : g ≤ N := by
    have : g ≤ N := by
      subst hNdef
      have := (host_degree hc hnpos hG).2
      omega
    omega
  have hgc : c1 * N ≤ g := le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hG.dense
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hjN : j ≤ N := by omega
  have hjNr : (j : ℝ) ≤ N := by exact_mod_cast hjN
  -- the reduction to the factor of smaller degree
  obtain ⟨f, k, hfk, hctx⟩ : ∃ (f : Bool) (k : ℕ), 0 < k ∧ Ctx G g j k f := by
    by_cases h : j ≤ g - j
    · exact ⟨false, j, hj1, ⟨hG.regular, by simp, by omega, hjg⟩⟩
    · exact ⟨true, g - j, by omega, ⟨hG.regular, by simp, by omega, hjg⟩⟩
  have hk0 := hfk
  have h2k := hctx.le
  have hkj : k ≤ j := by
    have := hctx.kj
    cases f <;> simp at this <;> omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkr1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  set x : ℝ := (k : ℝ) / g with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hgr]; exact_mod_cast (show k ≤ g by omega)
  set ρ : SimpleGraph (Fin N) → ℝ := Motifs.rho G f cf j s with hρdef
  have hρ : ∀ A, 0 ≤ ρ A := fun A => (rho_pos _ _ _ _ _ _).le
  set W := wIn G k ρ ∅ with hW
  have hWsum : W = ∑ A ∈ factors G k, ρ A := by
    rw [hW]; unfold wIn
    rw [filter_true_of_mem]
    intro A _ d hd
    simp at hd
  have e1 : ∑ H ∈ factors G j, Real.exp (s * Vs cf j H) * (Tm F.1.2 j H - tref F.1.2 G g j) =
      ∑ A ∈ factors G k, ρ A * (Tm F.1.2 j (hm G f A) - tref F.1.2 G g j) := by
    rw [sum_hm hctx]; rfl
  have e2 : ∑ H ∈ factors G j, Real.exp (s * Vs cf j H) = W := by
    rw [hWsum, sum_hm hctx]; rfl
  rw [e1, e2]
  -- the factors exist
  have hfac : (0 : ℝ) < (factors G k).card ∧ Real.exp (-C7 * (N : ℝ) ^ ((8 : ℝ) / 5)) ≤
      (factors G k).card * (x ^ (n * k) * (1 - x) ^ (n * (g - k))) := by
    have h7'' := h7' n hn7 g
    rw [← hNdef] at h7''
    have h := h7'' G hG k (by omega)
    rw [← hx] at h
    refine ⟨?_, h⟩
    rcases Nat.eq_zero_or_pos (factors G k).card with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h
      exact absurd h (not_le.2 (Real.exp_pos _))
    · exact_mod_cast h0
  have hW0 : 0 < W := by
    rw [hWsum]
    exact sum_pos (fun A _ => rho_pos _ _ _ _ _ _) (card_pos.1 (by exact_mod_cast hfac.1))
  -- the size of `s`
  have hsC : ∀ c : ℝ, 0 ≤ c → c ≤ (j : ℝ) ^ (1 - ω') → s * c ≤ (j : ℝ) ^ 2 := by
    intro c hc0' hcj
    refine (mul_le_mul hsj hcj hc0' (Real.rpow_nonneg hjr.le _)).trans_eq ?_
    rw [← Real.rpow_add hjr, show 1 + ω' + (1 - ω') = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hsC1 : s * C1 L (2 * t) ≤ (j : ℝ) ^ 2 :=
    hsC _ hC10 (le_trans (le_add_of_nonneg_right (C1_nonneg _ _)) hjC)
  have hsC2 : s * C1 L np ≤ (j : ℝ) ^ 2 :=
    hsC _ (C1_nonneg _ _) (le_trans (le_add_of_nonneg_left hC10) hjC)
  have hsN : s ≤ (N : ℝ) ^ (1 + ω') :=
    hsj.trans (Real.rpow_le_rpow hjr.le hjNr (by linarith))
  -- the presence bound
  have hRN : opNorm (centred G g) ≤ (N : ℝ) ^ (-δ) := hG.norm_le
  have hpr : ∀ E : Finset (Sym2 (Fin N)), E.card ≤ 2 * L + t → wIn G k ρ E ≤ (P * x) ^ E.card * W := by
    intro E hE
    have hM' : ∀ A ∈ factors G k, ∀ c : Fin (2 * (sp + 1) + 2) → Fin N, Function.Injective c →
        toggle A c ∈ factors G k → ρ A ≤ Real.exp 1 * ρ (toggle A c) := by
      intro A hA c hci htc
      have hne : ∀ i, c i ≠ c (i + 1) := fun i h => add_one_ne i (hci h).symm
      have hinj : Function.Injective (es c) := by
        intro i i' h
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hci h1
        · have a1 := hci h1
          have a2 := hci h2
          exfalso
          have h3 : (i' + 1) + 1 = i' := by rw [← a1]; exact a2
          have h4 : ((1 : Fin (2 * (sp + 1) + 2)) + 1) = 0 := by
            have := congrArg (fun z => z - i') h3
            simpa [add_assoc] using this
          have h5 := congrArg Fin.val h4
          rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h5
          omega
      have hgood : Good G c := by
        refine ⟨hinj, fun i => ?_⟩
        have hcy : (cycG c).Adj (c i) (c (i + 1)) := (cycG_adj_iff c _ _).2 ⟨hne i, i, rfl⟩
        by_cases hAi : A.Adj (c i) (c (i + 1))
        · exact (mem_factors.1 hA).2 hAi
        · exact (mem_factors.1 htc).2 ((toggle_adj A c _ _).2 (Or.inr ⟨hcy, hAi⟩))
      have hd : |dv G f cf j A c| ≤ C1 L np * ((j : ℝ) ^ 2)⁻¹ :=
        dv_abs_le hctx hjnp hcf hA hgood
      have h1 : |s * dv G f cf j A c| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hs]
        refine (mul_le_mul_of_nonneg_left hd hs).trans ?_
        rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hsC2
      have e : ρ (toggle A c) = ρ A * Real.exp (s * dv G f cf j A c) := by
        rw [hρdef]; unfold Motifs.rho dv
        rw [← Real.exp_add]; congr 1; ring
      rw [e, mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (hρ A) (Real.one_le_exp ?_)
      linarith [(abs_le.1 h1).1]
    have h := hNp N hNp2 g G hG.regular hG.dense (hRN.trans hRs) k hk0 ρ hρ (Real.exp 1)
      (Real.one_le_exp zero_le_one) hM' E hE
    rw [← hWsum] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hW0.le)
    have h2 : (k : ℝ) / N ≤ x := div_le_div_of_nonneg_left hkr.le hgr (by exact_mod_cast hgN)
    exact mul_le_mul (le_max_left _ _) h2 (by positivity) hP0
  -- the environment
  have env : Env G g j k L t f cf s c1 P :=
    { ctx := hctx, hN := hN0, hk := hk0, hjn := hjt, hcf := hcf, hs := hs, hsC := hsC1, hc := hc10, hc1 := hc11,
      hgN := hgc, hgle := hgN, hP := hP1, pres := hpr }
  have h8L : 8 * L ≤ g := by
    rw [div_le_iff₀ hc10, mul_comm (N : ℝ)] at hNL
    exact_mod_cast hNL.trans hgc
  have hl0 : (0 : ℝ) < ((g - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < g - k by omega)
  have hl2 : c1 * N / 2 ≤ ((g - k : ℕ) : ℝ) := by
    have : (g : ℝ) ≤ 2 * ((g - k : ℕ) : ℝ) := by exact_mod_cast (show g ≤ 2 * (g - k) by omega)
    linarith
  set θ0 : ℝ := (N : ℝ) ^ (-α) with hθ0
  have hθ00 : 0 < θ0 := Real.rpow_pos_of_pos hNr _
  have hδθ : (N : ℝ) ^ (-δ) ≤ θ0 := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hθs : θ0 ^ s0 ≤ ((N : ℝ) ^ 3)⁻¹ := by
    rw [hθ0, ← Real.rpow_natCast, ← Real.rpow_mul hNr.le, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_neg hNr.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    push_cast
    nlinarith
  -- the common error term of the recursion
  have he0 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Kθ * θ0 →
      e0c (2 * t) L N (g - k) k (θ ^ s0) ≤ Ke * (((N : ℝ) ^ 2)⁻¹ + ((N : ℝ) * k)⁻¹) := by
    intro θ hθ1 hθ2
    unfold e0c
    have h1 : θ ^ s0 ≤ Kθ ^ s0 * ((N : ℝ) ^ 3)⁻¹ := by
      refine (pow_le_pow_left₀ hθ1 hθ2 _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hθs (pow_nonneg hKθ0 _)
    have h2 : tau (g - k) k = (((g - k : ℕ)) : ℝ)⁻¹ := env.tau_eq
    have h3 : (((g - k : ℕ)) : ℝ)⁻¹ ≤ 2 / (c1 * N) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hl0 (by positivity)]
      linarith
    have h4 : tau (g - k) k * ((((g - k : ℕ)) : ℝ)⁻¹ * ((k : ℝ))⁻¹) ≤ 4 / c1 ^ 2 * (((N : ℝ) ^ 2)⁻¹ * (k : ℝ)⁻¹) := by
      rw [h2, ← mul_assoc]
      have h5 := mul_le_mul h3 h3 (inv_nonneg.2 hl0.le) (by positivity)
      refine (mul_le_mul_of_nonneg_right h5 (inv_nonneg.2 hkr.le)).trans_eq ?_
      field_simp
      ring
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h4 hKc)) hNr.le
    refine h6.trans ?_
    have e : (N : ℝ) * (Kθ ^ s0 * ((N : ℝ) ^ 3)⁻¹ + Kc (2 * t) L * (4 / c1 ^ 2 * (((N : ℝ) ^ 2)⁻¹ * (k : ℝ)⁻¹))) =
        Kθ ^ s0 * ((N : ℝ) ^ 2)⁻¹ + 4 * Kc (2 * t) L / c1 ^ 2 * ((N : ℝ) * k)⁻¹ := by
      field_simp
    rw [e, mul_add Ke]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (show (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ by positivity))
      (mul_le_mul_of_nonneg_right ?_ (show (0 : ℝ) ≤ ((N : ℝ) * k)⁻¹ by positivity))
    · rw [hKe]; exact le_add_of_nonneg_right (by positivity)
    · rw [hKe]; exact le_add_of_nonneg_left (pow_nonneg hKθ0 _)
  -- the target
  set T : ℝ := (j : ℝ) ^ (-(1 + 2 * ω')) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hjr _
  have hNT : (N : ℝ) ^ (-(1 + 2 * ω')) ≤ T :=
    Real.rpow_le_rpow_of_nonpos hjr hjNr (by linarith)
  have hjT : ∀ e : ℝ, e ≤ -(1 + 2 * ω') → (j : ℝ) ^ e ≤ T := fun e he => Real.rpow_le_rpow_of_exponent_le hjr1 he
  have hNinv : ∀ m : ℕ, 2 ≤ m → ((N : ℝ) ^ m)⁻¹ ≤ T := by
    intro m hm'
    refine le_trans ?_ hNT
    rw [← Real.rpow_natCast, ← Real.rpow_neg hNr.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg ?_)
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm'
    rw [hω']; linarith
  have hjj : ((j : ℝ) ^ 2)⁻¹ ≤ T := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hjr.le]
    exact hjT _ (by push_cast; rw [hω']; linarith)
  -- it is enough to bound the inclusion probabilities
  suffices hsuff : ∀ (w : ℕ), w ≤ L → ∀ J : Finset (Sym2 (Fin w)), (∀ e ∈ J, ¬e.IsDiag) → J.card ≤ L → J.Nonempty →
      (if f then x ^ J.card else 1) *
      ∑ φ ∈ adm G J, |wIn G k ρ (im φ J) / (x ^ J.card * W) - (1 - iS J * (1 / k - 1 / g))| ≤
        (Ci * Kt * T) * (N : ℝ) ^ w by
    have hv3 := motif_three F
    have h := mean_bound (L := L) hctx hk0 (by omega) hN0 (by have := motif_edges F; omega) (motif_edges F)
      (motif_edges_le F) hc10 hc11 hgc (ε := Ci * Kt * T) (by positivity) ρ hW0 (fun J hJ hJne => by
        have hJS : J ⊆ F.1.2.edgeFinset := by
          unfold Tset at hJ
          split_ifs at hJ
          · exact mem_powerset.1 hJ
          · rw [mem_singleton.1 hJ]
        exact hsuff _ (motif_le F) J (fun e he =>
          F.1.2.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 (hJS he)))
          ((card_le_card hJS).trans (motif_edges_le F)) hJne)
    refine h.trans_eq ?_
    rw [hC]; ring
  intro w hwL J hJd hJL hJne
  have hJ1 : 1 ≤ J.card := card_pos.2 hJne
  -- the inclusion bound, given the weight of the bad factors and the defects
  have happ : ∀ (η β δ₀ : ℝ), 0 ≤ η → 0 ≤ β → 0 ≤ δ₀ → wBad (2 * t) G k (g - k) η ρ ≤ β * W →
      (∀ (S : Finset (Sym2 (Fin w))) (a b : Fin w), a ≠ b → s(a, b) ∉ S → S.card + 1 ≤ L →
        ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) ρ (im φ S) (φ a) (φ b) ≤
          δ₀ * x ^ (S.card + 1) * (N : ℝ) ^ w * W) →
      ∑ φ ∈ adm G J, |wIn G k ρ (im φ J) / (x ^ J.card * W) - (1 - iS J * (1 / k - 1 / g))| ≤
        Ci * (N : ℝ) ^ w * ((if 2 ≤ J.card then 1 / (k : ℝ) ^ 2 else 0) + e0c (2 * t) L N (g - k) k η +
          β / x ^ J.card + δ₀) := by
    intro η β δ₀ hη hβ hδ₀ hbad hdef
    have h := hCv w (2 * t) N g k (g - k) G ρ η β δ₀ (isRegular_iff.1 hG.regular |> isRegular_iff.2) hk0 h2k rfl
      hgc h8L hN0 (even_two_mul t) (by omega) hη hρ hW0 hβ hδ₀ (fun E hE => hpr E (by omega)) hbad hdef J hJd hJL
    have he00 : 0 ≤ e0c (2 * t) L N (g - k) k η :=
      mul_nonneg hNr.le (add_nonneg hη (mul_nonneg (Kc_nonneg _ _) (mul_nonneg tau_nonneg (by positivity))))
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_)
    · exact single_le_sum (f := Cv) (fun v _ => hCv0 v) (mem_range.2 (by omega))
    · have h1 : 0 ≤ (if 2 ≤ J.card then 1 / (k : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
      positivity
  -- it remains to bound the four errors
  have hfin : ∀ (R θJ : ℝ), θJ * R ≤ Kt * T → 0 ≤ θJ → (if f then x ^ J.card else 1) = θJ →
      ∑ φ ∈ adm G J, |wIn G k ρ (im φ J) / (x ^ J.card * W) - (1 - iS J * (1 / k - 1 / g))| ≤ Ci * (N : ℝ) ^ w * R →
      (if f then x ^ J.card else 1) *
        ∑ φ ∈ adm G J, |wIn G k ρ (im φ J) / (x ^ J.card * W) - (1 - iS J * (1 / k - 1 / g))| ≤
          (Ci * Kt * T) * (N : ℝ) ^ w := by
    intro R θJ h1 h2 h3 h4
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h4 h2).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ci * (N : ℝ) ^ w by positivity)
    refine (le_of_eq (by ring)).trans (h5.trans_eq (by ring))
  set θJ : ℝ := if f then x ^ J.card else 1 with hθJ
  have hθJ0 : 0 ≤ θJ := by rw [hθJ]; split_ifs <;> positivity
  have hθJ1 : θJ ≤ 1 := by
    rw [hθJ]; split_ifs
    · exact pow_le_one₀ hx0.le hx1
    · exact le_rfl
  -- the `1/k²` term
  have hQ : θJ * (if 2 ≤ J.card then 1 / (k : ℝ) ^ 2 else 0) ≤ T := by
    split_ifs with h2
    swap
    · rw [mul_zero]; exact hT0.le
    refine le_trans ?_ hjj
    have hkj' := hctx.kj
    rw [hθJ]
    split_ifs with hf
    · have h3 : x ^ J.card ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 h2
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
      have e : x ^ 2 * (1 / (k : ℝ) ^ 2) = ((g : ℝ) ^ 2)⁻¹ := by rw [hx]; field_simp
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hjr.le (by exact_mod_cast hjg.le) 2)
    · rw [if_neg hf] at hkj'
      rw [one_mul, one_div, hkj']
  by_cases hR1 : (k : ℝ) < (N : ℝ) ^ (1 - α)
  · -- the sparse regimes
    have hxθ : x ≤ θ0 / c1 := by
      have e : (N : ℝ) ^ (1 - α) = θ0 * N := by
        rw [hθ0, show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add hNr, Real.rpow_one]
      rw [hx, div_le_div_iff₀ hgr hc10]
      have h1 := mul_le_mul_of_nonneg_right hR1.le hc10.le
      have h2 := mul_le_mul_of_nonneg_left hgc hθ00.le
      rw [e] at h1
      nlinarith
    set θ : ℝ := 2 * ((N : ℝ) ^ (-δ) + x) with hθ
    have hθ1 : 0 ≤ θ := by have := Real.rpow_nonneg hNr.le (-δ); positivity
    have hθ2 : θ ≤ Kθ * θ0 := by
      have h1 : θ0 / c1 = 1 / c1 * θ0 := by ring
      have h2 : Kθ * θ0 = 4 * θ0 + 2 * (1 / c1 * θ0) := by rw [hKθ]; ring
      rw [hθ, h2, ← h1]
      linarith
    have hbad : wBad (2 * t) G k (g - k) (θ ^ s0) ρ ≤ 0 * W := by
      rw [zero_mul]
      unfold wBad
      rw [filter_false_of_mem, sum_empty]
      intro A hA
      rw [not_not]
      exact goodA_sparse hN0 hG.regular hA hk0 h2k (mul_le_mul_of_nonneg_left (add_le_add hRN le_rfl) zero_le_two) rfl
    have heθ := he0 θ hθ1 hθ2
    -- the recursion error
    have hE : θJ * e0c (2 * t) L N (g - k) k (θ ^ s0) ≤ 2 * Ke * T := by
      have h1 : θJ * (((N : ℝ) ^ 2)⁻¹ + ((N : ℝ) * k)⁻¹) ≤ 2 * T := by
        rw [mul_add, two_mul]
        refine add_le_add ((mul_le_of_le_one_left (by positivity) hθJ1).trans (hNinv 2 le_rfl)) ?_
        refine le_trans ?_ hjj
        have hkj' := hctx.kj
        rw [hθJ]
        split_ifs with hf
        · have h3 : x ^ J.card ≤ x := pow_le_of_le_one hx0.le hx1 (by omega)
          refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
          have e : x * ((N : ℝ) * k)⁻¹ = ((g : ℝ) * N)⁻¹ := by rw [hx]; field_simp
          rw [e, sq]
          exact inv_anti₀ (by positivity) (mul_le_mul (by exact_mod_cast hjg.le) hjNr hjr.le hgr.le)
        · rw [if_neg hf] at hkj'
          rw [one_mul, sq, hkj']
          exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hjNr hjr.le)
      have h2 := mul_le_mul_of_nonneg_left heθ hθJ0
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_left h1 hKe0
      linarith
    -- the defect
    obtain ⟨δ₀, hδ₀, hdef, hθδ⟩ : ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ (∀ (S : Finset (Sym2 (Fin w))) (a b : Fin w), a ≠ b →
        s(a, b) ∉ S → S.card + 1 ≤ L →
        ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) ρ (im φ S) (φ a) (φ b) ≤
          δ₀ * x ^ (S.card + 1) * (N : ℝ) ^ w * W) ∧ θJ * δ₀ ≤ (2 * KA + KB / c1) * T := by
      have hKB1 : 0 ≤ KB / c1 := div_nonneg hKB0 hc10.le
      have hsj3 : s * ((j : ℝ) ^ 3)⁻¹ ≤ (j : ℝ) ^ (-2 + ω') := by
        refine (mul_le_mul_of_nonneg_right hsj (by positivity)).trans_eq ?_
        rw [← Real.rpow_natCast (j : ℝ) 3, ← Real.rpow_neg hjr.le, ← Real.rpow_add hjr]
        congr 1; push_cast; ring
      cases hf : f with
      | false =>
        have hkj' : k = j := by have := hctx.kj; rw [hf] at this; simpa using this
        refine ⟨KA * (s * (((j : ℝ) ^ 3)⁻¹ + ((N : ℝ) * j)⁻¹)), by positivity, fun S a b hab hS hSL => ?_, ?_⟩
        · have henv : Env G g j k L t false cf s c1 P := hf ▸ env
          have h := delta_a henv ht1 hwL S a b hab hS hSL
          have eρ : ρ = Motifs.rho G false cf j s := by rw [hρdef, hf]
          have eW : W = wIn G k (Motifs.rho G false cf j s) ∅ := by rw [hW, eρ]
          rw [eW, eρ]
          exact h
        · have hθe : θJ = 1 := by rw [hθJ, hf]; rfl
          rw [hθe, one_mul]
          have h1 : s * (((j : ℝ) ^ 3)⁻¹ + ((N : ℝ) * j)⁻¹) ≤ 2 * T := by
            rw [mul_add, two_mul]
            refine add_le_add (hsj3.trans (hjT _ (by rw [hω']; linarith))) ?_
            have hjN' : (j : ℝ) ^ (1 + α) ≤ N := by
              have h2 : (j : ℝ) ≤ (N : ℝ) ^ (1 - α) := by rw [← hkj']; exact hR1.le
              refine (Real.rpow_le_rpow hjr.le h2 (by linarith)).trans ?_
              rw [← Real.rpow_mul hNr.le]
              refine (Real.rpow_le_rpow_of_exponent_le hN1 (show (1 - α) * (1 + α) ≤ 1 by nlinarith)).trans_eq
                (Real.rpow_one _)
            have h3 : ((N : ℝ) * j)⁻¹ ≤ (j : ℝ) ^ (-(2 + α)) := by
              rw [Real.rpow_neg hjr.le]
              refine inv_anti₀ (Real.rpow_pos_of_pos hjr _) ?_
              rw [show 2 + α = (1 + α) + 1 by ring, Real.rpow_add hjr, Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hjN' hjr.le
            refine (mul_le_mul hsj h3 (by positivity) (Real.rpow_nonneg hjr.le _)).trans ?_
            rw [← Real.rpow_add hjr]
            exact hjT _ (by rw [hω']; linarith)
          have h4 := mul_le_mul_of_nonneg_left h1 hKA0
          have h5 := mul_nonneg hKB1 hT0.le
          linarith
      | true =>
        have hkj' : k = g - j := by have := hctx.kj; rw [hf] at this; simpa using this
        refine ⟨Kb L t c1 P * (s * ((j : ℝ) ^ 2)⁻¹), mul_nonneg (Kb_nonneg _ _ hc10 hP1) (by positivity),
          fun S a b hab hS hSL => ?_, ?_⟩
        · have henv : Env G g j k L t true cf s c1 P := hf ▸ env
          have h := delta_b henv ht1 S a b hab hS hSL
          have eρ : ρ = Motifs.rho G true cf j s := by rw [hρdef, hf]
          have eW : W = wIn G k (Motifs.rho G true cf j s) ∅ := by rw [hW, eρ]
          rw [eW, eρ]
          exact h
        · have hθe : θJ ≤ x := by
            rw [hθJ, hf]; exact pow_le_of_le_one hx0.le hx1 (by omega)
          have hjg2 : c1 * N / 2 ≤ (j : ℝ) := by
            have : (g : ℝ) ≤ 2 * j := by exact_mod_cast (show g ≤ 2 * j by omega)
            linarith
          have h1 : s * ((j : ℝ) ^ 2)⁻¹ ≤ 2 / c1 * (N : ℝ) ^ (-1 + ω') := by
            have h2 : s * ((j : ℝ) ^ 2)⁻¹ ≤ (j : ℝ) ^ (-1 + ω') := by
              refine (mul_le_mul_of_nonneg_right hsj (by positivity)).trans_eq ?_
              rw [← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_neg hjr.le, ← Real.rpow_add hjr]
              congr 1; push_cast; ring
            refine h2.trans ?_
            refine (Real.rpow_le_rpow_of_nonpos (by positivity) hjg2 (by rw [hω']; linarith)).trans ?_
            have e : c1 * (N : ℝ) / 2 = (c1 / 2) * N := by ring
            rw [e, Real.mul_rpow (by positivity) hNr.le]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNr.le _)
            have h3 : (c1 / 2) ^ (-1 + ω') ≤ (c1 / 2) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
            refine h3.trans_eq ?_
            rw [Real.rpow_neg_one, inv_div]
          have h4 : x * (N : ℝ) ^ (-1 + ω') ≤ T / c1 := by
            refine (mul_le_mul_of_nonneg_right hxθ (Real.rpow_nonneg hNr.le _)).trans ?_
            rw [div_mul_eq_mul_div, hθ0, ← Real.rpow_add hNr]
            refine div_le_div_of_nonneg_right (le_trans ?_ hNT) hc10.le
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hω']; linarith)
          have h5 : θJ * (Kb L t c1 P * (s * ((j : ℝ) ^ 2)⁻¹)) ≤ KB * (x * (N : ℝ) ^ (-1 + ω')) := by
            have h6 := mul_le_mul hθe (mul_le_mul_of_nonneg_left h1 (Kb_nonneg L t hc10 hP1))
              (mul_nonneg (Kb_nonneg _ _ hc10 hP1) (by positivity)) hx0.le
            refine h6.trans_eq ?_
            rw [hKB]; ring
          refine h5.trans ((mul_le_mul_of_nonneg_left h4 hKB0).trans ?_)
          rw [← mul_div_assoc, add_mul, div_mul_eq_mul_div]
          exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hKA0) hT0.le)
    have h := happ (θ ^ s0) 0 δ₀ (pow_nonneg hθ1 _) le_rfl hδ₀ hbad hdef
    rw [zero_div, add_zero] at h
    refine hfin _ θJ ?_ hθJ0 rfl h
    rw [mul_add, mul_add]
    refine (add_le_add (add_le_add hQ hE) hθδ).trans ?_
    have h1 := mul_nonneg hKC0 hT0.le
    rw [hKt]; linarith
  · -- the dense regime
    rw [not_lt] at hR1
    set good : SimpleGraph (Fin N) → Prop := fun A => opNorm (centred A k) ≤ 2 * (N : ℝ) ^ (-δ) with hgooddef
    have hNδ : 0 ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg hNr.le _
    have hxθ : θ0 ≤ x := by
      have e : (N : ℝ) ^ (1 - α) = θ0 * N := by
        rw [hθ0, show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add hNr, Real.rpow_one]
      rw [hx, le_div_iff₀ hgr]
      rw [e] at hR1
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hgN) hθ00.le).trans hR1
    -- the norm of the complement and of the factor
    have hsd : ∀ A ∈ factors G k, good A → opNorm (centred (G \ A) (g - k)) ≤ 4 * (N : ℝ) ^ (-δ) := by
      intro A hA hga
      have h1 := opNorm_sdiff_le hA hk0 h2k hN0
      have h2 : (k : ℝ) / g * opNorm (centred A k) ≤ opNorm (centred A k) := by
        rw [← hx]; exact mul_le_of_le_one_left (opNorm_nonneg _) hx1
      have h3 : (k : ℝ) / g * opNorm (centred A k) ≤ x * (2 * (N : ℝ) ^ (-δ)) := by
        rw [← hx]; exact mul_le_mul_of_nonneg_left hga hx0.le
      have h4 : x ≤ 1 / 2 := by
        rw [hx, div_le_div_iff₀ hgr two_pos]
        have : (2 : ℝ) * k ≤ g := by exact_mod_cast h2k
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg zero_le_two hNδ)
      linarith
    set θ : ℝ := 4 * (N : ℝ) ^ (-δ) with hθ
    have hθ1 : 0 ≤ θ := by positivity
    have hθ2 : θ ≤ Kθ * θ0 := by
      refine (mul_le_mul_of_nonneg_left hδθ (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ hθ00.le)
      rw [hKθ]; exact le_add_of_nonneg_right (by positivity)
    -- the weight of the bad factors
    set β : ℝ := ((N : ℝ) ^ (L + 4))⁻¹ with hβ
    have hβ0 : 0 ≤ β := by positivity
    have hbW : ∑ A ∈ (factors G k).filter (fun A => ¬good A), ρ A ≤ β * W := by
      set U : ℝ := M * (N : ℝ) ^ (1 + ω') with hU
      have hVU : ∀ A ∈ factors G k, |s * Vs cf j (hm G f A)| ≤ U := by
        intro A hA
        have h1 := abs_Vs_le (cf := cf) (hctx.reg hA) hj1 hcf
        rw [abs_mul, abs_of_nonneg hs]
        refine (mul_le_mul hsj h1 (abs_nonneg _) (Real.rpow_nonneg hjr.le _)).trans ?_
        rw [← hM]
        have e : (j : ℝ) ^ (1 + ω') * (M * N / j) = M * (N * (j : ℝ) ^ ω') := by
          rw [Real.rpow_add hjr, Real.rpow_one]; field_simp
        rw [e, hU]
        refine mul_le_mul_of_nonneg_left ?_ hM0
        rw [Real.rpow_add hNr, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hjr.le hjNr hω0.le) hNr.le
      set bad := (factors G k).filter (fun A => ¬good A) with hbad
      have h1 : ∑ A ∈ bad, ρ A ≤ bad.card * Real.exp U := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun A hA => Real.exp_le_exp.2 ?_
        exact (abs_le.1 (hVU A (mem_filter.1 hA).1)).2
      have h2 : ((factors G k).card : ℝ) * Real.exp (-U) ≤ W := by
        rw [hWsum, ← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun A hA => Real.exp_le_exp.2 ?_
        exact (abs_le.1 (hVU A hA)).1
      have h3 : (bad.card : ℝ) * Real.exp (2 * U) ≤ β * (factors G k).card := by
        set p : ℝ := x ^ (n * k) * (1 - x) ^ (n * (g - k)) with hp
        set Ff : ℝ := ((factors G k).card : ℝ) with hFf
        have hFf0 : 0 < Ff := hfac.1
        have hcb : (((factors G k).filter fun A => ¬opNorm (centred A k) ≤ 2 * (N : ℝ) ^ (-δ)).card : ℝ) *
            (x ^ (n * k) * (1 - x) ^ (n * (g - k))) ≤
            (8 * (N : ℝ) + 1) ^ (2 * N) * Real.exp (-(((k : ℝ) * (N : ℝ) ^ (-δ)) ^ 2 / 32)) := by
          subst hNdef
          exact card_bad hnpos hG.regular hk0 (by omega) hNδ hRN
        rw [← hp] at hcb
        have hbad' : (factors G k).filter (fun A => ¬opNorm (centred A k) ≤ 2 * (N : ℝ) ^ (-δ)) = bad := by
          rw [hbad]
        rw [hbad'] at hcb
        set τ2 : ℝ := ((k : ℝ) * (N : ℝ) ^ (-δ)) ^ 2 with hτ2
        have hτ : (N : ℝ) ^ ((7 : ℝ) / 4) ≤ τ2 := by
          have h4 : (N : ℝ) ^ (1 - α - δ) ≤ (k : ℝ) * (N : ℝ) ^ (-δ) := by
            rw [show 1 - α - δ = (1 - α) + -δ by ring, Real.rpow_add hNr]
            exact mul_le_mul_of_nonneg_right hR1 hNδ
          have h5 := pow_le_pow_left₀ (Real.rpow_nonneg hNr.le _) h4 2
          refine le_trans ?_ h5
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - α - δ)) 2, ← Real.rpow_mul hNr.le]
          refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
          push_cast; linarith
        set Eb : ℝ := (8 * (N : ℝ) + 1) ^ (2 * N) with hEb
        have hEbx : Eb = Real.exp (2 * N * Real.log (8 * N + 1)) := by
          rw [hEb, show (2 : ℝ) * N * Real.log (8 * N + 1) = ((2 * N : ℕ) : ℝ) * Real.log (8 * N + 1) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
        have h6 : (bad.card : ℝ) * p * Real.exp (2 * U) * Real.exp (-C7 * (N : ℝ) ^ ((8 : ℝ) / 5)) ≤
            β * (Ff * p) * Real.exp (-C7 * (N : ℝ) ^ ((8 : ℝ) / 5)) := by
          have h7b : Eb * Real.exp (-(τ2 / 32)) * Real.exp (2 * U) ≤ β * Real.exp (-C7 * (N : ℝ) ^ ((8 : ℝ) / 5)) := by
            have hβx : β = Real.exp (-(((L : ℝ) + 4) * Real.log N)) := by
              rw [hβ, Real.exp_neg, show (L : ℝ) + 4 = ((L + 4 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
                Real.exp_log hNr]
            rw [hEbx, hβx, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have h8 := beta_exponent (X := (N : ℝ)) (M := M) (C7 := C7) (ω' := ω') (L' := (L : ℝ) + 4) hN1 hM0
              (by rw [hω']; linarith) (by positivity) hbe
            rw [← hU] at h8
            linarith
          have h9 : (bad.card : ℝ) * p * Real.exp (2 * U) ≤ β * Real.exp (-C7 * (N : ℝ) ^ ((8 : ℝ) / 5)) :=
            (mul_le_mul_of_nonneg_right hcb (Real.exp_pos _).le).trans h7b
          have h10 := mul_le_mul_of_nonneg_left hfac.2 hβ0
          exact mul_le_mul_of_nonneg_right (h9.trans h10) (Real.exp_pos _).le
        have hp0 : 0 < p := by
          have h11 : 0 < Ff * p := lt_of_lt_of_le (Real.exp_pos _) hfac.2
          exact pos_of_mul_pos_right h11 hFf0.le
        have h12 := le_of_mul_le_mul_right h6 (Real.exp_pos _)
        have h13 : ((bad.card : ℝ) * Real.exp (2 * U)) * p ≤ (β * Ff) * p := by
          refine le_trans (le_of_eq (by ring)) (h12.trans_eq (by ring))
        exact le_of_mul_le_mul_right h13 hp0
      refine h1.trans ?_
      have h4 : (bad.card : ℝ) * Real.exp U = (bad.card : ℝ) * Real.exp (2 * U) * Real.exp (-U) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [h4]
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hβ0
    have hbad : wBad (2 * t) G k (g - k) (θ ^ s0) ρ ≤ β * W := by
      refine le_trans ?_ hbW
      unfold wBad
      refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => hρ A
      obtain ⟨hAf, hnG⟩ := mem_filter.1 hA
      refine mem_filter.2 ⟨hAf, fun hga => hnG ?_⟩
      exact goodA_of_norm hN0 (regular_sdiff hG.regular hAf) (isRegular_iff.2 (mem_factors.1 hAf).1) (by omega) hk0 hθ1
        (hsd A hAf hga) rfl
    have hgoodH : ∀ A ∈ factors G k, good A →
        opNorm (adj (hm G f A) - ((j : ℝ) / N) • of fun _ _ : Fin N => (1 : ℝ)) ≤ 4 * j * (N : ℝ) ^ (-δ) := by
      intro A hA hga
      have hreg := hctx.reg hA
      have e : adj (hm G f A) - ((j : ℝ) / N) • (of fun _ _ : Fin N => (1 : ℝ)) = (j : ℝ) • centred (hm G f A) j := by
        ext u v
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
        simp only [centred, Matrix.of_apply, smul_eq_mul]
        field_simp
      rw [e, opNorm_smul, abs_of_pos hjr]
      have h1 : opNorm (centred (hm G f A) j) ≤ 4 * (N : ℝ) ^ (-δ) := by
        have hkj' := hctx.kj
        have hjlt := hctx.jlt
        cases hf : f with
        | false =>
          rw [hf] at hkj'
          have : k = j := by simpa using hkj'
          have h2 : hm G false A = A := rfl
          rw [h2, ← this]
          exact hga.trans (mul_le_mul_of_nonneg_right (by norm_num) hNδ)
        | true =>
          rw [hf] at hkj'
          have : g - k = j := by simp at hkj'; omega
          have h2 : hm G true A = G \ A := rfl
          rw [h2, ← this]
          exact hsd A hA hga
      exact (mul_le_mul_of_nonneg_left h1 hjr.le).trans_eq (by ring)
    have hjk : (N : ℝ) ^ (1 - α) ≤ j := hR1.trans (by exact_mod_cast hkj)
    have hQ1 : ∀ v : ℕ, v ≤ L → (N : ℝ) ^ v / (j : ℝ) ^ v ≤ (N : ℝ) ^ (α * L) := by
      intro v hv
      have h1 : (N : ℝ) / j ≤ (N : ℝ) ^ α := by
        rw [div_le_iff₀ hjr]
        have h2 := mul_le_mul_of_nonneg_left hjk (Real.rpow_nonneg hNr.le α)
        rw [← Real.rpow_add hNr, show α + (1 - α) = 1 by ring, Real.rpow_one] at h2
        exact h2
      rw [← div_pow]
      refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hα0.le)
    have hR : ((k : ℝ) / g)⁻¹ ^ L ≤ (N : ℝ) ^ (α * L) := by
      rw [← hx]
      have h1 : x⁻¹ ≤ (N : ℝ) ^ α := by
        refine (inv_anti₀ hθ00 hxθ).trans_eq ?_
        rw [hθ0, Real.rpow_neg hNr.le, inv_inv]
      refine (pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    set Q : ℝ := (N : ℝ) ^ (α * L) with hQdef
    set δ₀ : ℝ := 2 * s * ((2 / c1) * C1 L (2 * t) * (P ^ (2 * L + t) * ((j : ℝ) ^ 3)⁻¹ + ((j : ℝ) ^ 2)⁻¹ * β * Q) +
        Kr L t * Q * Q * (4 * j * (N : ℝ) ^ (-δ) + 1) / ((N : ℝ) ^ 2 * k)) with hδ₀def
    have hQ0 : 0 < Q := Real.rpow_pos_of_pos hNr _
    have hδ₀ : 0 ≤ δ₀ := by positivity
    have hdef : ∀ (S : Finset (Sym2 (Fin w))) (a b : Fin w), a ≠ b → s(a, b) ∉ S → S.card + 1 ≤ L →
        ∑ φ ∈ adm G (insert s(a, b) S), defect (2 * t) G k (g - k) ρ (im φ S) (φ a) (φ b) ≤
          δ₀ * x ^ (S.card + 1) * (N : ℝ) ^ w * W := by
      intro S a b hab hS hSL
      exact delta_c (c1 := c1) (P := P) env ht1 hwL S a b hab hS hSL hjN (good := good) (by positivity) hβ0 hgoodH hbW
        hQ1 hR
    -- the four errors
    set D : ℝ := (N : ℝ) ^ (-1 - δ / 2) with hD
    have hDT : D ≤ T := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hNT
      rw [hω']; linarith
    have hD0 : 0 < D := Real.rpow_pos_of_pos hNr _
    have hE : θJ * e0c (2 * t) L N (g - k) k (θ ^ s0) ≤ 2 * Ke * T := by
      refine (mul_le_of_le_one_left ?_ hθJ1).trans ?_
      · exact mul_nonneg hNr.le (add_nonneg (pow_nonneg hθ1 _)
          (mul_nonneg hKc (mul_nonneg tau_nonneg (by positivity))))
      refine (he0 θ hθ1 hθ2).trans ?_
      have h1 : ((N : ℝ) * k)⁻¹ ≤ T := by
        refine le_trans ?_ hNT
        have h2 : (N : ℝ) ^ (2 - α) ≤ (N : ℝ) * k := by
          rw [show 2 - α = 1 + (1 - α) by ring, Real.rpow_add hNr, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left hR1 hNr.le
        refine (inv_anti₀ (Real.rpow_pos_of_pos hNr _) h2).trans ?_
        rw [← Real.rpow_neg hNr.le]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hω']; linarith)
      refine (mul_le_mul_of_nonneg_left (add_le_add (hNinv 2 le_rfl) h1) hKe0).trans_eq ?_
      ring
    have hB : θJ * (β / x ^ J.card) ≤ T := by
      refine (mul_le_of_le_one_left (by positivity) hθJ1).trans ?_
      have h1 : β / x ^ J.card ≤ β * (N : ℝ) := by
        rw [div_eq_mul_inv, ← inv_pow]
        refine mul_le_mul_of_nonneg_left ?_ hβ0
        have h2 : x⁻¹ ≤ (N : ℝ) ^ α := by
          refine (inv_anti₀ hθ00 hxθ).trans_eq ?_
          rw [hθ0, Real.rpow_neg hNr.le, inv_inv]
        refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
        refine (Real.rpow_le_rpow_of_exponent_le hN1
          (mul_le_mul_of_nonneg_left (show (J.card : ℝ) ≤ (L : ℝ) from Nat.cast_le.2 hJL) hα0.le)).trans ?_
        refine (Real.rpow_le_rpow_of_exponent_le hN1 (z := 1) ?_).trans_eq (Real.rpow_one _)
        have h3 : α * L ≤ α * (20 * (L + 1)) := mul_le_mul_of_nonneg_left (by
          have : (0 : ℝ) ≤ L := Nat.cast_nonneg _; linarith) hα0.le
        linarith
      refine h1.trans (le_trans ?_ (hNinv 2 le_rfl))
      have e : β * (N : ℝ) = ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ (L + 1))⁻¹ := by
        rw [hβ, show L + 4 = 2 + (L + 1) + 1 by ring, pow_succ, pow_add]; field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hN1))
    have hθδ : θJ * δ₀ ≤ KC * T := by
      refine (mul_le_of_le_one_left hδ₀ hθJ1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hDT hKC0))
      have h1 : s * ((j : ℝ) ^ 3)⁻¹ ≤ D := by
        have h2 : s * ((j : ℝ) ^ 3)⁻¹ ≤ (j : ℝ) ^ (-2 + ω') := by
          refine (mul_le_mul_of_nonneg_right hsj (by positivity)).trans_eq ?_
          rw [← Real.rpow_natCast (j : ℝ) 3, ← Real.rpow_neg hjr.le, ← Real.rpow_add hjr]
          congr 1; push_cast; ring
        refine h2.trans ((Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNr _) hjk
          (by rw [hω']; linarith)).trans ?_)
        rw [← Real.rpow_mul hNr.le]
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have h3 : 0 ≤ α * ω' := by positivity
        rw [hω'] at h3 ⊢
        nlinarith
      have h4 : s * (((j : ℝ) ^ 2)⁻¹ * β * Q) ≤ D := by
        have h5 : s * ((j : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ (2 : ℝ) := by
          have h6 : ((j : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hjr1)
          refine (mul_le_of_le_one_right hs h6).trans (hsN.trans ?_)
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hω']; linarith)
        have h7 : β = (N : ℝ) ^ (-((L : ℝ) + 4)) := by
          rw [hβ, Real.rpow_neg hNr.le, show (L : ℝ) + 4 = ((L + 4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        have e : s * (((j : ℝ) ^ 2)⁻¹ * β * Q) = (s * ((j : ℝ) ^ 2)⁻¹) * (β * Q) := by ring
        rw [e]
        refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
        rw [h7, hQdef, ← Real.rpow_add hNr, ← Real.rpow_add hNr]
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have h8 : α * L ≤ 1 := by
          have h3 : α * L ≤ α * (20 * (L + 1)) := mul_le_mul_of_nonneg_left (by
            have : (0 : ℝ) ≤ L := Nat.cast_nonneg _; linarith) hα0.le
          linarith
        have h9 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        linarith
      have h10 : s * (Q * Q * (4 * j * (N : ℝ) ^ (-δ) + 1) / ((N : ℝ) ^ 2 * k)) ≤ 5 * D := by
        set Nd : ℝ := (N : ℝ) ^ (-δ) with hNd
        have hNd0 : 0 < Nd := Real.rpow_pos_of_pos hNr _
        have hNα : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNr _
        have hk1' : ((k : ℝ))⁻¹ ≤ (N : ℝ) ^ (-1 + α) := by
          refine (inv_anti₀ (Real.rpow_pos_of_pos hNr _) hR1).trans_eq ?_
          rw [← Real.rpow_neg hNr.le]; congr 1; ring
        have hjk2 : (j : ℝ) / k ≤ (N : ℝ) ^ α := by
          rw [div_eq_mul_inv]
          refine (mul_le_mul hjNr hk1' (by positivity) hNr.le).trans_eq ?_
          rw [Real.rpow_add hNr, Real.rpow_neg_one]; field_simp
        have hNd1 : (N : ℝ) ^ (-1 : ℝ) ≤ Nd := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h11 : (4 * j * Nd + 1) / k ≤ 5 * ((N : ℝ) ^ α * Nd) := by
          have e : (4 * j * Nd + 1) / k = 4 * ((j : ℝ) / k) * Nd + (k : ℝ)⁻¹ := by
            field_simp
          rw [e]
          have a1 : 4 * ((j : ℝ) / k) * Nd ≤ 4 * (N : ℝ) ^ α * Nd :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjk2 (by norm_num)) hNd0.le
          have a2 : (k : ℝ)⁻¹ ≤ (N : ℝ) ^ α * Nd := by
            refine hk1'.trans ?_
            rw [add_comm, Real.rpow_add hNr]
            exact mul_le_mul_of_nonneg_left hNd1 hNα.le
          linarith
        have e : s * (Q * Q * (4 * j * Nd + 1) / ((N : ℝ) ^ 2 * k)) =
            s * (Q * Q * ((N : ℝ) ^ 2)⁻¹) * ((4 * j * Nd + 1) / k) := by
          field_simp
        rw [e]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right hsN (by positivity)) h11 (by positivity)
          (by positivity)).trans ?_
        have e2 : (N : ℝ) ^ (1 + ω') * (Q * Q * ((N : ℝ) ^ 2)⁻¹) * (5 * ((N : ℝ) ^ α * Nd)) =
            5 * (N : ℝ) ^ ((1 + ω') + (α * L + α * L + -2) + (α + -δ)) := by
          have e3 : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hNr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [e3, hQdef, hNd]
          simp only [Real.rpow_add hNr]
          ring
        rw [e2]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
        have h12 : α * (2 * L + 2) ≤ δ / 10 := by
          have h13 : α * (2 * L + 2) * 10 = α * (20 * (L + 1)) := by ring
          linarith
        have h14 : α * (2 * L + 2) = α * L + α * L + 2 * α := by ring
        rw [hω']; linarith
      have e4 : δ₀ = 2 * ((2 / c1) * C1 L (2 * t) * (P ^ (2 * L + t) * (s * ((j : ℝ) ^ 3)⁻¹) +
          s * (((j : ℝ) ^ 2)⁻¹ * β * Q)) +
          Kr L t * (s * (Q * Q * (4 * j * (N : ℝ) ^ (-δ) + 1) / ((N : ℝ) ^ 2 * k)))) := by
        rw [hδ₀def]; ring
      rw [e4, hKC]
      have h15 : 0 ≤ (2 / c1) * C1 L (2 * t) := mul_nonneg (by positivity) hC10
      have h16 : (2 / c1) * C1 L (2 * t) * (P ^ (2 * L + t) * (s * ((j : ℝ) ^ 3)⁻¹) + s * (((j : ℝ) ^ 2)⁻¹ * β * Q)) ≤
          (2 / c1) * C1 L (2 * t) * (P ^ (2 * L + t) + 1) * D := by
        have h17 := add_le_add (mul_le_mul_of_nonneg_left h1 (pow_nonneg hP0 (2 * L + t))) h4
        refine (mul_le_mul_of_nonneg_left h17 h15).trans_eq ?_
        ring
      have h18 := mul_le_mul_of_nonneg_left h10 hKr0
      refine (mul_le_mul_of_nonneg_left (add_le_add h16 h18) zero_le_two).trans ?_
      refine le_of_le_of_eq (le_add_of_nonneg_right (show 0 ≤ 10 * (Kr L t * D) from
        mul_nonneg (by norm_num) (mul_nonneg hKr0 hD0.le))) ?_
      ring
    have h := happ (θ ^ s0) β δ₀ (pow_nonneg hθ1 _) hβ0 hδ₀ hbad hdef
    refine hfin _ θJ ?_ hθJ0 rfl h
    rw [mul_add θJ, mul_add θJ, mul_add θJ]
    refine (add_le_add (add_le_add (add_le_add hQ hE) hB) hθδ).trans ?_
    have h1 := mul_nonneg hKA0 hT0.le
    have h2 := mul_nonneg (div_nonneg hKB0 hc10.le) hT0.le
    rw [hKt]; linarith

end

end DenseHost
