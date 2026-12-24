module

public import TwoFactorizations.ConcentrationCount
public import TwoFactorizations.Consistency
public import OneFactorizations.MeanBound.Dense

/-!
# The dense degrees, `2j ≥ n/2`

Relative variance of the number of 2-factors, and `log z_{2j} = log (m₂ p^N) + E Λ_G + O(N^{-3/2})`, uniformly for
`n ≤ 4 j`, `j ≤ n` (density `p ≥ 1/4`). The range `n ≤ 4 j` is
what the sparse degrees need. Adapted from `Variance/CountVariance.lean` and `MeanBound/Dense.lean` of the library
`OneFactorizations`. Here `j` is the number of colours, the degree is `2 j`.
-/

@[expose] public section

namespace TwoFactorizations.NormTail

open Finset
open OneFactorizations (regs Emu Ymat)
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The norm bound from the discrepancy bound; `j` is the degree. -/
lemma normBoundC_of_nice {n j : ℕ} (hj : 8 ≤ j) (hjd : j ≤ 2 * n)
    (G : SimpleGraph (Fin (2 * n + 1)))
    (h : OneFactorizations.Inclusion.Nice ((j : ℝ) / (((2 * n + 1 : ℕ) : ℝ) - 1)) ((j : ℝ) ^ (2 / 3 : ℝ) / 2) G.edgeFinset) :
    NormBoundC 1 n j G := by
  unfold NormBoundC
  revert G
  set N := 2 * n + 1 with hN
  intro G h x
  set p : ℝ := (j : ℝ) / ((N : ℝ) - 1) with hp
  set t : ℝ := (j : ℝ) ^ (2 / 3 : ℝ) / 2 with ht
  have pd : OneFactorizations.Inclusion.pr N j = p := rfl
  have hj8 : (8 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hjN : (j : ℝ) + 1 ≤ N := by
    have : j + 1 ≤ N := by omega
    exact_mod_cast this
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hp0 : 0 < p := div_pos hj0 hd
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hd]; linarith
  have hpN : (j : ℝ) ≤ p * N := by
    rw [hp, div_mul_eq_mul_div, le_div_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hj0.le
  set w : Fin N → ℝ := fun u => ∑ v, ((if s(u, v) ∈ G.edgeFinset then 1 else 0) - p) * x v
    with hw
  have nice : ∑ u, w u ^ 2 ≤ t ^ 2 * ∑ u, x u ^ 2 := h x
  set X := ∑ u, x u ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have row : ∀ u, ∑ v, Ymat G (OneFactorizations.Inclusion.pr N j) u v / (N : ℕ) * x v = (w u + p * x u) / (p * N) := by
    intro u
    have e : ∀ v, Ymat G (OneFactorizations.Inclusion.pr N j) u v / (N : ℕ) * x v =
        (((if s(u, v) ∈ G.edgeFinset then 1 else 0) - p) * x v
          + if u = v then p * x v else 0) / (p * N) := by
      intro v
      have N0 : (N : ℝ) ≠ 0 := by
        have : (0 : ℝ) < N := by linarith
        positivity
      have p0 := hp0.ne'
      rw [pd]
      unfold Ymat
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl, if_pos rfl, if_neg (G.loopless.irrefl u)]
        ring
      rw [if_neg huv, if_neg huv, add_zero]
      split_ifs <;> field_simp <;> ring
    rw [sum_congr rfl fun v _ => e v, ← sum_div, sum_add_distrib, sum_ite_eq,
      if_pos (mem_univ u)]
  have pN0 : 0 < p * N := lt_of_lt_of_le hj0 hpN
  rw [sum_congr rfl fun u _ => by rw [row u]]
  simp only [div_pow]
  rw [← sum_div, div_le_iff₀ (pow_pos pN0 2)]
  have s1 : ∑ u, (w u + p * x u) ^ 2 ≤ 2 * (t ^ 2 * X) + 2 * X := by
    have each : ∀ u ∈ univ, (w u + p * x u) ^ 2 ≤ 2 * w u ^ 2 + 2 * x u ^ 2 := by
      intro u _
      have h1 : (p * x u) ^ 2 ≤ x u ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp0.le hp1)
      nlinarith [sq_nonneg (w u - p * x u)]
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  refine s1.trans ?_
  set y : ℝ := (j : ℝ) ^ (1 / 3 : ℝ) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos hj0 _
  have y3 : y ^ 3 = j := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num
  have ty : t = y ^ 2 / 2 := by
    rw [ht, hy, ← Real.rpow_natCast ((j : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hj0.le]
    norm_num
  have neg : (j : ℝ) ^ (-(1 / 3 : ℝ)) = y⁻¹ := by rw [hy, Real.rpow_neg hj0.le]
  have y2 : 2 ≤ y := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) y0.le ?_
    rw [y3]; linarith
  have key : 2 * t ^ 2 + 2 ≤ (y⁻¹) ^ 2 * (j : ℝ) ^ 2 := by
    have e : (y⁻¹) ^ 2 * (j : ℝ) ^ 2 = y ^ 4 := by
      rw [← y3]; field_simp
    rw [e, ty]
    have := pow_le_pow_left₀ (by norm_num) y2 4
    nlinarith
  rw [neg, one_mul]
  have h1 := mul_le_mul_of_nonneg_right key X0
  have h2 : (y⁻¹) ^ 2 * (j : ℝ) ^ 2 * X ≤ (y⁻¹) ^ 2 * X * (p * N) ^ 2 := by
    have := pow_le_pow_left₀ hj0.le hpN 2
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (y⁻¹) ^ 2 * X by positivity)
    linarith
  linarith

end

end TwoFactorizations.NormTail

namespace TwoFactorizations.Conc

open Finset Filter Polynomial
open OneFactorizations (regs Emu Ymat)
open OneFactorizations.Sequential (inj Cyc)
open OneFactorizations.Variance (ne' alpha ne'_eq ncard_eq_degree Pr Pr_nonneg Pr_le_one map_comap_eq alpha_map ne'_map ov
  card_ov sup_support ne'_sup alpha_sup_disjoint alpha_le Var var_eq var_inj_eq cov_one cov_disjoint exp_bounds moments)
open scoped Classical Topology

noncomputable section

variable {v M : ℕ}

/-! ## The variance of an injective count -/

/-- The first order expansion, for every graph spanned by at most `k` vertices. -/
lemma expansion_small (ie : InclusionExpansion) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
      ∀ U : SimpleGraph (Fin (2 * n + 1)), (∃ χ : Fin k ↪ Fin (2 * n + 1), ∀ x y, U.Adj x y → x ∈ Set.range χ) →
        |Pr (2 * n + 1) (2 * j) U / pdens n j ^ ne' U - (1 - (alpha U : ℝ) * (1 / (2 * j) - 1 / (2 * n)))| ≤
          C * (((j : ℝ) ^ 2)⁻¹ + ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  choose C hC using ie k
  refine ⟨∑ H : SimpleGraph (Fin k), |C H|, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have h : ∀ᶠ n in atTop, ∀ H : SimpleGraph (Fin k), ∀ j, bsize n ≤ j → j ≤ n →
      ∀ φ : Fin k ↪ Fin (2 * n + 1),
        |Emu (2 * n + 1) (2 * j) (fun G => if H.map φ ≤ G then 1 else 0) / pdens n j ^ H.edgeFinset.card -
            (1 - (∑ x, ((H.degree x).choose 2 : ℝ)) * (1 / (2 * j) - 1 / (2 * n)))| ≤
          C H * (((j : ℝ) ^ 2)⁻¹ + ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    eventually_all.2 hC
  filter_upwards [h] with n hn
  rintro j hj hjd U ⟨χ, hχ⟩
  obtain ⟨H, hU⟩ : ∃ H : SimpleGraph (Fin k), H.map χ = U := ⟨_, map_comap_eq χ U hχ⟩
  have h1 := hn H j hj hjd χ
  have e1 : ne' U = H.edgeFinset.card := by rw [← hU, ne'_map, ne'_eq]
  have e2 : (alpha U : ℝ) = ∑ x, ((H.degree x).choose 2 : ℝ) := by
    rw [← hU, alpha_map]
    unfold alpha
    rw [Nat.cast_sum]
    exact sum_congr rfl fun x _ => by rw [ncard_eq_degree]
  rw [e1, e2]
  unfold Pr
  rw [← hU]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (le_abs_self _).trans (single_le_sum (f := fun H => |C H|) (fun _ _ => abs_nonneg _)
      (mem_univ H))
  · exact add_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **Variance of injective counts at dense degrees.** -/
theorem var_inj_half (ie : InclusionExpansion) (F : SimpleGraph (Fin v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
      Var (2 * n + 1) (2 * j) (inj F) ≤
        C * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * v) * ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨C0, hC0, he⟩ := expansion_small ie (v + v)
  set Cb : ℝ := ((2 * v + 1 : ℕ) : ℝ) ^ 3 + (alpha F : ℝ) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set a1 : ℝ := 36 * (alpha F : ℝ) ^ 2 + (2 + (alpha F : ℝ)) * (145 * C0) + 145 * C0 with ha1
  set a2 : ℝ := 6 * (3 * Cb + Cb ^ 2) + (2 + Cb) * (145 * C0) + 145 * C0 with ha2
  set b1 : ℝ := (v.choose 1 : ℝ) * (v : ℝ) ^ 1 with hb1
  set b2 : ℝ := (v.choose 2 : ℝ) * (v : ℝ) ^ 2 with hb2
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have hb10 : 0 ≤ b1 := by positivity
  have hb20 : 0 ≤ b2 := by positivity
  refine ⟨a1 + a2 * b1 + 2 * b2, by positivity, ?_⟩
  -- graphs on many vertices
  have hbig : ∀ᶠ n : ℕ in atTop, (2 * v + 2) ≤ n := eventually_ge_atTop _
  filter_upwards [he, hbig, tendsto_bsize.eventually_ge_atTop 1,
    (eventually_gt_atTop 0), mul_bsize_le 4, eventually_ge_atTop 6]
    with n hn hnv _ hn0 h2b hn4 j hj hjd
  have hbj : bsize n ≤ j := by omega
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNn : N ≤ 3 * (n : ℝ) := by rw [hN]; exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hj1 : (n : ℝ) ≤ 4 * j := by exact_mod_cast hj
  have hn4r : (6 : ℝ) ≤ n := by exact_mod_cast hn4
  have hj0 : (0 : ℝ) < j := by linarith
  have hjdr : (j : ℝ) ≤ n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < n := by linarith
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos hj0 hd0
  have hp1 : p ≤ 1 := by rw [hp]; unfold pdens; rw [div_le_one hd0]; exact hjdr
  set δ : ℝ := 1 / (2 * j) - 1 / (2 * n) with hδd
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hδ2 : δ ≤ 6 / N := by
    have h1 : 1 / (2 * (j : ℝ)) ≤ 6 / N := by
      rw [div_le_div_iff₀ (by linarith) hN0]; linarith
    have h2 : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
    rw [hδd]; linarith
  have hδ1 : δ ≤ 1 := by
    refine hδ2.trans ?_
    rw [div_le_one hN0, hN]; push_cast; linarith only [hn4r]
  set r : ℝ := N ^ (-(3 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hN0.le _
  have h32 : N ^ (-(2 : ℝ)) ≤ r := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN2 : (N ^ 2)⁻¹ = N ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hN0.le, Real.rpow_two]
  have hj2 : ((j : ℝ) ^ 2)⁻¹ ≤ 144 * r := by
    have h1 : ((j : ℝ) ^ 2)⁻¹ ≤ 144 * (N ^ 2)⁻¹ := by
      have h2 : ((j : ℝ) ^ 2)⁻¹ ≤ ((N / 12) ^ 2)⁻¹ := by
        have := pow_le_pow_left₀ (by positivity) (show N / 12 ≤ j by linarith) 2
        exact inv_anti₀ (by positivity) this
      refine h2.trans_eq ?_
      field_simp; ring
    rw [hN2] at h1
    linarith
  set η : ℝ := 145 * C0 * r with hη
  have hη0 : 0 ≤ η := by positivity
  have hne : (regs (2 * n + 1) (2 * j)).Nonempty := regs_nonempty hjd
  -- the expansion for a graph on at most `2v` vertices
  have hexp : ∀ U : SimpleGraph (Fin (2 * n + 1)),
      (∃ χ : Fin (v + v) ↪ Fin (2 * n + 1), ∀ x y, U.Adj x y → x ∈ Set.range χ) →
      |Pr (2 * n + 1) (2 * j) U - p ^ ne' U * (1 - (alpha U : ℝ) * δ)| ≤ η := by
    intro U hU
    have h := hn j hbj hjd U hU
    have hpe := pow_pos hp0 (ne' U)
    have h' : ((j : ℝ) ^ 2)⁻¹ + r ≤ 145 * r := by linarith
    have h2 := h.trans (mul_le_mul_of_nonneg_left h' hC0)
    have e : Pr (2 * n + 1) (2 * j) U - p ^ ne' U * (1 - (alpha U : ℝ) * δ) =
        (Pr (2 * n + 1) (2 * j) U / p ^ ne' U - (1 - (alpha U : ℝ) * δ)) * p ^ ne' U := by
      rw [sub_mul, div_mul_cancel₀ _ hpe.ne', mul_comm (p ^ ne' U)]
    rw [e, abs_mul, abs_of_pos hpe]
    refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hp0.le hp1)).trans ?_
    exact h2.trans_eq (by rw [hη]; ring)
  have hvv : v + v ≤ 2 * n + 1 := by omega
  have hsingle : ∀ φ : Fin v ↪ Fin (2 * n + 1),
      |Pr (2 * n + 1) (2 * j) (F.map φ) - p ^ ne' F * (1 - (alpha F : ℝ) * δ)| ≤ η := by
    intro φ
    have h := hexp (F.map φ) (by simpa using sup_support F φ φ hvv)
    rwa [ne'_map, alpha_map] at h
  -- equal probabilities by symmetry
  have hsym : ∀ φ ψ : Fin v ↪ Fin (2 * n + 1), Pr (2 * n + 1) (2 * j) (F.map φ) = Pr (2 * n + 1) (2 * j) (F.map ψ) := by
    intro φ ψ
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (2 * n + 1)), ∀ x, σ (φ x) = ψ x := by
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair φ ψ φ.injective ψ.injective
      exact ⟨σ, hσ⟩
    unfold Pr Emu
    congr 1
    have e : F.map ψ = (F.map φ).map σ.toEmbedding := by
      rw [SimpleGraph.map_map]
      congr 1
      funext x
      exact (hσ x).symm
    rw [← OneFactorizations.Inclusion.sum_regs_comap σ (fun G => if F.map φ ≤ G then (1 : ℝ) else 0)]
    refine sum_congr rfl fun G _ => ?_
    rw [e]
    exact if_congr (SimpleGraph.map_le_iff_le_comap (f := σ.toEmbedding)).symm rfl rfl
  -- the three kinds of pairs
  set cov : (Fin v ↪ Fin (2 * n + 1)) → (Fin v ↪ Fin (2 * n + 1)) → ℝ := fun φ ψ =>
    Pr (2 * n + 1) (2 * j) (F.map φ ⊔ F.map ψ) - Pr (2 * n + 1) (2 * j) (F.map φ) * Pr (2 * n + 1) (2 * j) (F.map ψ) with hcov
  have hbound : ∀ φ ψ : Fin v ↪ Fin (2 * n + 1), cov φ ψ ≤
      a1 * r + (if 1 ≤ ov φ ψ then a2 * N⁻¹ else 0) + (if 2 ≤ ov φ ψ then 2 else 0) := by
    intro φ ψ
    have hr1 : 0 ≤ a1 * r := mul_nonneg ha10 hr0
    have hr2 : 0 ≤ a2 * N⁻¹ := mul_nonneg ha20 (inv_nonneg.2 hN0.le)
    have hPA : |Pr (2 * n + 1) (2 * j) (F.map φ)| ≤ 1 := by
      rw [abs_of_nonneg (Pr_nonneg _ _)]; exact Pr_le_one _ _
    have hq0 : 0 ≤ p ^ ne' F := pow_nonneg hp0.le _
    have hq1 : p ^ ne' F ≤ 1 := pow_le_one₀ hp0.le hp1
    have hcovd : cov φ ψ =
        Pr (2 * n + 1) (2 * j) (F.map φ ⊔ F.map ψ) - Pr (2 * n + 1) (2 * j) (F.map φ) * Pr (2 * n + 1) (2 * j) (F.map φ) := by
      simp only [hcov, hsym ψ φ]
    by_cases h2 : 2 ≤ ov φ ψ
    · rw [if_pos (by omega : 1 ≤ ov φ ψ), if_pos h2]
      have h3 : cov φ ψ ≤ 1 := by
        refine (sub_le_self _ (mul_nonneg (Pr_nonneg _ _) (Pr_nonneg _ _))).trans (Pr_le_one _ _)
      linarith
    rw [if_neg h2, add_zero]
    have hU := hexp _ (sup_support F φ ψ hvv)
    rw [ne'_sup F φ ψ (by omega), pow_add] at hU
    by_cases h1 : 1 ≤ ov φ ψ
    · rw [if_pos h1]
      have halpha : (alpha (F.map φ ⊔ F.map ψ) : ℝ) ≤ Cb := by
        -- the union has few non-isolated vertices
        obtain ⟨χ, hχ⟩ := sup_support F φ ψ hvv
        have h := alpha_le ((F.map φ ⊔ F.map ψ).comap χ)
        rw [← alpha_map χ, map_comap_eq χ _ hχ, Fintype.card_fin] at h
        have h' : (alpha (F.map φ ⊔ F.map ψ) : ℝ) ≤ ((2 * v + 1 : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega) 3)
        rw [hCb]
        exact h'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have h := cov_one (Cb := Cb) hq0 hq1 hU (hsingle φ) hPA (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (by rw [hCb]; exact le_add_of_nonneg_left (by positivity))
        halpha hδ0 hδ1 hη0
      rw [hcovd]
      refine (le_abs_self _).trans (h.trans ?_)
      have hrN : r ≤ N⁻¹ := by
        rw [hr, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hηN : η ≤ 145 * C0 * N⁻¹ := mul_le_mul_of_nonneg_left hrN (by positivity)
      have hx : (3 * Cb + Cb ^ 2) * δ ≤ 6 * (3 * Cb + Cb ^ 2) * N⁻¹ := by
        refine (mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans_eq ?_
        rw [div_eq_mul_inv]; ring
      have hy := mul_le_mul_of_nonneg_left hηN (show (0:ℝ) ≤ 2 + Cb by positivity)
      have : a2 * N⁻¹ = 6 * (3 * Cb + Cb ^ 2) * N⁻¹ + (2 + Cb) * (145 * C0 * N⁻¹) +
          145 * C0 * N⁻¹ := by rw [ha2]; ring
      linarith
    · rw [if_neg h1, add_zero]
      rw [alpha_sup_disjoint F φ ψ (by omega), Nat.cast_add] at hU
      have h := cov_disjoint hq0 hq1 hU (hsingle φ) hPA (Nat.cast_nonneg _) hδ0 hδ1 hη0
      rw [hcovd]
      refine (le_abs_self _).trans (h.trans ?_)
      have hδr : δ ^ 2 ≤ 36 * r := by
        have h3 := pow_le_pow_left₀ hδ0 hδ2 2
        have e : (6 / N) ^ 2 = 36 * (N ^ 2)⁻¹ := by field_simp; ring
        rw [e, hN2] at h3
        linarith
      have hx := mul_le_mul_of_nonneg_left hδr (sq_nonneg (alpha F : ℝ))
      have : a1 * r = (alpha F : ℝ) ^ 2 * (36 * r) + (2 + (alpha F : ℝ)) * η + η := by
        rw [ha1, hη]; ring
      linarith
  -- sum over the pairs
  have hcnt : (Fintype.card (Fin v ↪ Fin (2 * n + 1)) : ℝ) ≤ N ^ v := by
    have h : Fintype.card (Fin v ↪ Fin (2 * n + 1)) ≤ (2 * n + 1) ^ v := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    rw [hN]
    exact_mod_cast h
  have hinner : ∀ φ : Fin v ↪ Fin (2 * n + 1), ∑ ψ, cov φ ψ ≤
      a1 * r * N ^ v + a2 * N⁻¹ * (b1 * N ^ (v - 1)) + 2 * (b2 * N ^ (v - 2)) := by
    intro φ
    refine (sum_le_sum fun ψ _ => hbound φ ψ).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
      sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    have hc : ∀ k, ((univ.filter fun ψ : Fin v ↪ Fin (2 * n + 1) => k ≤ ov φ ψ).card : ℝ) ≤
        (v.choose k : ℝ) * (v : ℝ) ^ k * N ^ (v - k) := by
      intro k
      have := card_ov φ k (by omega : 0 < 2 * n + 1)
      rw [← hN, ← mul_assoc] at this
      exact this
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hcnt (mul_nonneg ha10 hr0)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hc 1) (mul_nonneg ha20 (inv_nonneg.2 hN0.le))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hc 2) zero_le_two
  rw [var_inj_eq F (2 * j) hne]
  change ∑ φ, ∑ ψ, cov φ ψ ≤ _
  refine (sum_le_sum fun φ _ => hinner φ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hX0 : 0 ≤ a1 * r * N ^ v + a2 * N⁻¹ * (b1 * N ^ (v - 1)) + 2 * (b2 * N ^ (v - 2)) := by
    have : 0 ≤ N⁻¹ := inv_nonneg.2 hN0.le
    have := hN0.le
    positivity
  refine (mul_le_mul_of_nonneg_right hcnt hX0).trans ?_
  -- the three terms are all of order `N^(2v - 3/2)`
  have t2 : b1 * (N ^ v * (N⁻¹ * N ^ (v - 1))) ≤ b1 * (N ^ (2 * v) * r) := by
    rcases Nat.eq_zero_or_pos v with hv | hv
    · simp [hb1, hv]
    refine mul_le_mul_of_nonneg_left ?_ hb10
    have e : N ^ v * (N⁻¹ * N ^ (v - 1)) = N ^ (2 * v) * (N ^ 2)⁻¹ := by
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (w + 1) = w + w + 2 by ring, pow_add, pow_add, pow_succ]
      field_simp
      try ring
    rw [e, hN2]
    exact mul_le_mul_of_nonneg_left h32 (pow_nonneg hN0.le _)
  have t3 : b2 * (N ^ v * N ^ (v - 2)) ≤ b2 * (N ^ (2 * v) * r) := by
    rcases Nat.lt_or_ge v 2 with hv | hv
    · simp [hb2, Nat.choose_eq_zero_of_lt hv]
    refine mul_le_mul_of_nonneg_left ?_ hb20
    have e : N ^ v * N ^ (v - 2) = N ^ (2 * v) * (N ^ 2)⁻¹ := by
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 := ⟨v - 2, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (w + 2) = w + w + 2 + 2 by ring, pow_add, pow_add, pow_add,
        pow_add]
      field_simp
      try ring
    rw [e, hN2]
    exact mul_le_mul_of_nonneg_left h32 (pow_nonneg hN0.le _)
  have t1 : N ^ v * (a1 * r * N ^ v) = a1 * (N ^ (2 * v) * r) := by
    rw [two_mul, pow_add]; ring
  have u2 := mul_le_mul_of_nonneg_left t2 ha20
  have u3 := mul_le_mul_of_nonneg_left t3 (zero_le_two (α := ℝ))
  calc N ^ v * (a1 * r * N ^ v + a2 * N⁻¹ * (b1 * N ^ (v - 1)) + 2 * (b2 * N ^ (v - 2)))
      = N ^ v * (a1 * r * N ^ v) + a2 * (b1 * (N ^ v * (N⁻¹ * N ^ (v - 1))))
          + 2 * (b2 * (N ^ v * N ^ (v - 2))) := by ring
    _ ≤ a1 * (N ^ (2 * v) * r) + a2 * (b1 * (N ^ (2 * v) * r)) + 2 * (b2 * (N ^ (2 * v) * r)) :=
        add_le_add (add_le_add t1.le u2) u3
    _ = (a1 + a2 * b1 + 2 * b2) * (N ^ (2 * v) * r) := by ring

/-! ## The norm bound -/

lemma normBound_mono {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ c') {n j : ℕ} {G : SimpleGraph (Fin (2 * n + 1))}
    (hG : NormBound c n j G) : NormBound c' n j G := by
  intro x
  refine (hG x).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have h0 : (0 : ℝ) ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact pow_le_pow_left₀ (mul_nonneg hc h0) (mul_le_mul_of_nonneg_right h h0) 2

lemma eventually_norm_tail2 :
    ∀ᶠ n : ℕ in atTop, 21 * ((2 * n + 1 : ℕ) : ℝ) * Real.log ((2 * n + 1 : ℕ) : ℝ) ≤
      (n : ℝ) ^ (4 / 3 : ℝ) / 16384 := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).def
    (show (0 : ℝ) < 1 / 4000000 by norm_num)
  have hN : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  filter_upwards [hN.eventually h, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNd
  have hN0 : 0 < N := by rw [hNd]; positivity
  have e : N ≤ 3 * n := by rw [hNd]; exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * n)
  have h2 := (le_abs_self _).trans hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at h2
  have h3 : N ^ (1 / 3 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine (Real.rpow_le_rpow hN0.le e (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) hn0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have e43 : (n : ℝ) ^ (4 / 3 : ℝ) = n * (n : ℝ) ^ (1 / 3 : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    norm_num
  rw [e43]
  have p0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have h4 : Real.log N ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) / 4000000 := by
    refine h2.trans ?_
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 21 * N by positivity)
  refine h5.trans ?_
  have h6 : 21 * N * (3 * (n : ℝ) ^ (1 / 3 : ℝ) / 4000000) ≤
      21 * (3 * n) * (3 * (n : ℝ) ^ (1 / 3 : ℝ) / 4000000) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have : 0 ≤ (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := mul_nonneg hn0.le p0
  nlinarith

/-- The norm bound from the discrepancy bound of the library `OneFactorizations`, at the degree `r = 2j`. -/
lemma normBound_of_nice {n j : ℕ} (hn : 0 < n) (hj : 8 ≤ j) (hjd : j ≤ n) (G : SimpleGraph (Fin (2 * n + 1)))
    (h : OneFactorizations.Inclusion.Nice (((2 * j : ℕ) : ℝ) / (((2 * n + 1 : ℕ) : ℝ) - 1))
      (((2 * j : ℕ) : ℝ) ^ (2 / 3 : ℝ) / 2) G.edgeFinset) :
    NormBound 1 n j G := by
  refine normBound_of_normBoundC zero_le_one hn (by omega) ?_
  exact NormTail.normBoundC_of_nice (by omega) (by omega) G h

/-- The proportion of `2j`-regular graphs violating the norm bound, at dense degrees. -/
lemma half_norm_tail :
    ∀ᶠ n in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
      (((regs (2 * n + 1) (2 * j)).filter fun G => ¬ NormBound 1 n j G).card : ℝ) ≤
        (((2 * n + 1 : ℕ) : ℝ) ^ (12 * (2 * n + 1)))⁻¹ * (regs (2 * n + 1) (2 * j)).card := by
  filter_upwards [eventually_norm_tail2, eventually_ge_atTop 400] with n hn h200 j hj hjd
  have hn0 : 0 < n := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * j := ⟨_, rfl⟩
  have hr200 : (200 : ℝ) ≤ r := by exact_mod_cast (by omega : 200 ≤ r)
  have hr0 : (0 : ℝ) < r := by linarith
  set t : ℝ := (r : ℝ) ^ (2 / 3 : ℝ) / 2 with ht
  have ht2 : t ^ 2 = (r : ℝ) ^ (4 / 3 : ℝ) / 4 := by
    rw [ht, div_pow, ← Real.rpow_natCast ((r : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hr0.le]
    norm_num
  have ht16 : 16 ≤ t := by
    have h1 : (32 : ℝ) ≤ (r : ℝ) ^ (2 / 3 : ℝ) := by
      have h2 : (32 : ℝ) ^ (3 : ℕ) ≤ ((r : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((r : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hr0.le,
          show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hr0.le _) h2
    rw [ht]; linarith
  have hpar : Even ((2 * n + 1) * r) := by rw [hr]; exact ⟨(2 * n + 1) * j, by ring⟩
  have h := OneFactorizations.Inclusion.norm_tail (N := 2 * n + 1) (j := r) (by omega) (by omega)
    (by omega) hpar ht16
  have hsub : ((regs (2 * n + 1) r).filter fun G => ¬ NormBound 1 n j G) ⊆
      (regs (2 * n + 1) r).filter fun G =>
        ¬ OneFactorizations.Inclusion.Nice ((r : ℝ) / (((2 * n + 1 : ℕ) : ℝ) - 1)) t G.edgeFinset := by
    intro G hG
    rw [mem_filter] at hG ⊢
    refine ⟨hG.1, fun h' => hG.2 (normBound_of_nice hn0 (by omega) hjd G ?_)⟩
    rw [← hr]; exact h'
  rw [← hr]
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n + 1)
  have pw : ∀ k : ℕ, N ^ k = Real.exp (k * Real.log N) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log hN0]
  rw [pw, pw, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp, ht2]
  have h1 : (n : ℝ) ^ (4 / 3 : ℝ) ≤ 4 * (r : ℝ) ^ (4 / 3 : ℝ) := by
    have h2 : (n : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : n ≤ 2 * r)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num : (0:ℝ) ≤ 4 / 3)).trans ?_
    rw [Real.mul_rpow zero_le_two hr0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (4 / 3 : ℝ) ≤ 2)).trans ?_
    rw [Real.rpow_two]; norm_num
  have e : ((9 * (2 * n + 1) : ℕ) : ℝ) = 9 * N := by rw [hN]; push_cast; ring
  have e' : ((12 * (2 * n + 1) : ℕ) : ℝ) = 12 * N := by rw [hN]; push_cast; ring
  rw [e, e']
  linarith

/-! ## The number of 2-factors, and `W_G` -/

lemma card_factors_pos {n : ℕ} (hn : 0 < n) : 0 < (regs (2 * n + 1) 2).card :=
  card_pos.2 (by simpa using regs_nonempty (n := n) (j := 1) hn)

lemma card_factors_le (N : ℕ) : (regs N 2).card ≤ N ^ (2 * N) := by
  have h : (regs N 2).card ≤ (Fintype.piFinset fun _ : Fin N => powersetCard 2 (univ : Finset (Fin N))).card := by
    refine card_le_card_of_injOn (fun F v => univ.filter (F.Adj v)) (fun F hF => ?_) (fun F _ F' _ h => ?_)
    · rw [mem_coe, Fintype.mem_piFinset]
      exact fun v => mem_powersetCard.2 ⟨subset_univ _, mem_regs.1 hF v⟩
    · ext u w
      have := congrArg (w ∈ ·) (congrFun h u)
      simpa using this
  refine h.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_powersetCard, card_univ, Fintype.card_fin, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

lemma Z_eq_Wpoly {n : ℕ} (G : SimpleGraph (Fin (2 * n + 1))) {p : ℝ} (hp : p ≠ 0)
    (hM : (regs (2 * n + 1) 2).card ≠ 0) :
    (Z G : ℝ) = (regs (2 * n + 1) 2).card * p ^ (2 * n + 1) * (Wpoly G p).eval 1 := by
  have h1 : ((regs (2 * n + 1) 2).card : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [Wpoly_eval_one G hp]
  field_simp

lemma Wpoly_eval_zero {n : ℕ} (G : SimpleGraph (Fin (2 * n + 1))) (p : ℝ) (hM : (regs (2 * n + 1) 2).card ≠ 0) :
    (Wpoly G p).eval 0 = 1 := by
  have e : (Wpoly G p).eval 0 = ((regs (2 * n + 1) 2).card : ℝ)⁻¹ * (regs (2 * n + 1) 2).card := by
    simp [Wpoly, eval_finsetSum, eval_prod]
  rw [e]
  exact inv_mul_cancel₀ (by exact_mod_cast hM)

/-- The conclusion of `ZeroFree` for fixed `η`, `L` and `C`. -/
def ZeroFreeAt (η : ℝ) (L : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G| ≤ C * (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹

/-- The relative variance of the number of 2-factors under `μ_{2j}`. -/
def relVar (n j : ℕ) : ℝ := Emu (2 * n + 1) (2 * j) fun G => ((Z G : ℝ) / zbar (2 * n + 1) j - 1) ^ 2

set_option maxHeartbeats 2000000 in
/-- **The dense estimates**, `2j ≥ n/2`: relative variance of `Z`, and `log z_{2j}` from the mean of `Λ_G`. -/
theorem half_main (ie : InclusionExpansion) (tpl : Templates) (η : ℝ) (hη : 0 < η) (L : ℕ) (CZ : ℝ)
    (hZF : ZeroFreeAt η L CZ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
      relVar n j ≤ C * ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      |Real.log (zbar (2 * n + 1) j) -
          (Real.log (((regs (2 * n + 1) 2).card : ℝ) * pdens n j ^ (2 * n + 1)) +
            Emu (2 * n + 1) (2 * j) (Ptaylor L n j))| ≤ C * ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, v, F, _, hχ, CT, hT⟩ := tpl L
  choose Cv hCv0 hCv using fun i => var_inj_half ie (F i)
  set e_ : Fin K → ℕ := fun i => (F i).edgeFinset.card with he_
  set cb : Fin K → ℝ := fun i => max CT 0 * 6 ^ e_ i with hcb
  have hcb0 : ∀ i, 0 ≤ cb i := fun i => mul_nonneg (le_max_right _ _) (by positivity)
  set B : ℝ := ∑ i, cb i * 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hcb0 i) zero_le_two
  set V : ℝ := (K : ℝ) * ∑ i, cb i ^ 2 * Cv i with hV
  have hV0 : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hCv0 i))
  set CZ' : ℝ := max CZ 0 with hCZ'
  have hCZ0 : 0 ≤ CZ' := le_max_right _ _
  set T : ℝ := B + CZ' with hTd
  set A : ℝ := 2 * Real.exp T * (1 + CZ' ^ 2) + CZ' with hA
  set A' : ℝ := Real.exp T * (1 + CZ') with hA'
  have hA0 : 0 ≤ A := by positivity
  set D1 : ℝ := A * (V + 1) + 1 with hD1
  set D2 : ℝ := 2 * A' ^ 2 * (V + 1) + 1 with hD2
  have hD10 : 0 ≤ D1 := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  refine ⟨4 * D2 + 2 * D1, ?_⟩
  have hNt : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hr0 : Tendsto (fun n : ℕ => D1 * ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp hNt).const_mul D1
  have hall : ∀ᶠ n in atTop, ∀ i, ∀ j, n ≤ 4 * j → j ≤ n →
      Var (2 * n + 1) (2 * j) (inj (F i)) ≤
        Cv i * (((2 * n + 1 : ℕ) : ℝ) ^ (2 * v i) * ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    eventually_all.2 hCv
  filter_upwards [hZF, hT, hall, half_norm_tail,
    hNt.eventually_ge_atTop ((Real.exp T + 1 + B) ^ 2), hNt.eventually_ge_atTop 4,
    hr0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0, mul_bsize_le 4,
    eventually_ge_atTop 4]
    with n hzf htp hvar htail hNbig hN4 hsmall _ hn0 h2b hn4 j hj hjd
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNd
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNn : N ≤ 3 * (n : ℝ) := by rw [hNd]; exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * n)
  have hj1 : 1 ≤ j := by omega
  have hbj : bsize n ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjN : N ≤ 6 * ((2 * j : ℕ) : ℝ) := by
    rw [hNd]; exact_mod_cast (by omega : 2 * n + 1 ≤ 6 * (2 * j))
  have hjdr : (j : ℝ) ≤ n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < n := by linarith
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos hj0 hd0
  have hp1 : p ≤ 1 := by rw [hp]; unfold pdens; rw [div_le_one hd0]; exact hjdr
  have hp2 : p⁻¹ ≤ 4 := by
    rw [hp]; unfold pdens
    rw [inv_div, div_le_iff₀ hj0]
    exact_mod_cast hj
  set Mc : ℝ := ((regs (2 * n + 1) 2).card : ℝ) with hMc
  have hMcpos : (0 : ℝ) < Mc := by
    rw [hMc]; exact_mod_cast card_factors_pos hn0
  have hM : (regs (2 * n + 1) 2).card ≠ 0 := (card_factors_pos hn0).ne'
  have hMcN : Mc ≤ N ^ (2 * (2 * n + 1)) := by
    rw [hMc, hNd]; exact_mod_cast card_factors_le (2 * n + 1)
  have hne : (regs (2 * n + 1) (2 * j)).Nonempty := by
    exact regs_nonempty hjd
  set R := regs (2 * n + 1) (2 * j) with hR
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
  set r : ℝ := N ^ (-(3 / 2 : ℝ)) with hr
  have hr0' : 0 ≤ r := Real.rpow_nonneg hN0.le _
  set e4 : ℝ := (N ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  have he41 : e4 ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  have he4r : e4 ≤ r := by
    have e : e4 = N ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hN0.le, he4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, hr]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  -- the Taylor polynomial
  obtain ⟨κ, c, hc, hP⟩ := htp j hbj hjd
  set m : ℝ := Emu (2 * n + 1) (2 * j) (Ptaylor L n j) with hm
  set E : Fin K → ℝ := fun i => Emu (2 * n + 1) (2 * j) (inj (F i)) with hE
  set X : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => Ptaylor L n j G - m with hX
  have hcN : ∀ i, |c i| * N ^ v i ≤ cb i := by
    intro i
    have h1 := hc i
    set χ := Nat.card (F i).ConnectedComponent with hχd
    have h2 : |c i| * N ^ χ * ((2 * j : ℕ) : ℝ) ^ e_ i ≤ max CT 0 * N :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le)
    have h3 : |c i| * N ^ (χ + e_ i) ≤ cb i * N := by
      have h4 : N ^ e_ i ≤ 6 ^ e_ i * ((2 * j : ℕ) : ℝ) ^ e_ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hN0.le hjN _
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (abs_nonneg (c i)) (pow_nonneg hN0.le χ))
      have h6 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) (e_ i) : (0:ℝ) ≤ 6 ^ e_ i)
      rw [pow_add, ← mul_assoc]
      refine h5.trans (le_trans (le_of_eq ?_) (h6.trans_eq ?_))
      · ring
      · rw [hcb]; ring
    have h7 : N ^ (v i + 1) ≤ N ^ (χ + e_ i) :=
      pow_le_pow_right₀ hN1 (by rw [he_, add_comm χ]; exact hχ i)
    have h8 := (mul_le_mul_of_nonneg_left h7 (abs_nonneg (c i))).trans h3
    rw [pow_succ, ← mul_assoc] at h8
    exact le_of_mul_le_mul_right h8 hN0
  have hinj : ∀ i (G : SimpleGraph (Fin (2 * n + 1))), 0 ≤ inj (F i) G ∧ inj (F i) G ≤ N ^ v i := by
    intro i G
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have h : (univ.filter fun φ : Fin (v i) ↪ Fin (2 * n + 1) => (F i).map φ ≤ G).card
        ≤ (2 * n + 1) ^ v i := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    unfold inj
    rw [hNd]
    exact_mod_cast h
  have hEb : ∀ i, 0 ≤ E i ∧ E i ≤ N ^ v i := by
    intro i
    simp only [hE]
    unfold Emu
    rw [← hR]
    refine ⟨div_nonneg (sum_nonneg fun G _ => (hinj i G).1) hRc.le, ?_⟩
    rw [div_le_iff₀ hRc]
    refine (sum_le_card_nsmul _ _ _ fun G _ => (hinj i G).2).trans_eq ?_
    rw [nsmul_eq_mul, mul_comm]
  have hmE : m = κ + ∑ i, c i * E i := by
    simp only [hm, hE]
    unfold Emu
    rw [← hR, sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hRc.ne', sum_comm, sum_div]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← mul_sum, mul_div_assoc]
  have hXc : ∀ G ∈ R, X G = ∑ i, c i * (inj (F i) G - E i) := by
    intro G hG
    simp only [hX]
    rw [hP G hG, hmE]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hX0 : ∑ G ∈ R, X G = 0 := by
    have : m * R.card = ∑ G ∈ R, Ptaylor L n j G := by
      simp only [hm]
      unfold Emu
      rw [← hR, div_mul_cancel₀ _ hRc.ne']
    simp only [hX]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← this]
    ring
  have hXB : ∀ G ∈ R, |X G| ≤ B := by
    intro G hG
    rw [hXc G hG, hB]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h1 : |inj (F i) G - E i| ≤ N ^ v i * 2 := by
      have := hinj i G
      have := hEb i
      rw [abs_le]; constructor <;> linarith
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcN i) zero_le_two
  have hX2 : ∑ G ∈ R, X G ^ 2 ≤ R.card * (V * r) := by
    have h1 : ∀ G ∈ R, X G ^ 2 ≤ (K : ℝ) * ∑ i, c i ^ 2 * (inj (F i) G - E i) ^ 2 := by
      intro G hG
      rw [hXc G hG]
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K)))
        (f := fun i => c i * (inj (F i) G - E i))
      rw [card_univ, Fintype.card_fin] at h
      simpa only [mul_pow] using h
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_comm]
    have h2 : ∀ i, ∑ G ∈ R, c i ^ 2 * (inj (F i) G - E i) ^ 2 ≤
        R.card * (cb i ^ 2 * Cv i * r) := by
      intro i
      have h3 : ∑ G ∈ R, (inj (F i) G - E i) ^ 2 = R.card * Var (2 * n + 1) (2 * j) (inj (F i)) := by
        unfold Var Emu
        rw [← hR, mul_div_cancel₀ _ hRc.ne']
        rfl
      rw [← mul_sum, h3, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hRc.le
      refine (mul_le_mul_of_nonneg_left (hvar i j hj hjd) (sq_nonneg _)).trans ?_
      have h4 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (pow_nonneg hN0.le _)) (hcN i) 2
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm (v i)] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hCv0 i) hr0')
      refine le_trans (le_of_eq ?_) (h5.trans_eq ?_)
      · ring
      · ring
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h2 i) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← mul_sum, ← sum_mul, hV]
    ring
  -- the graphs satisfying the norm bound
  set W : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => (Wpoly G p).eval 1 with hW
  set Y : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => W G * Real.exp (-m) with hY
  have hZW : ∀ G : SimpleGraph (Fin (2 * n + 1)), (Z G : ℝ) = Mc * p ^ (2 * n + 1) * W G := fun G =>
    Z_eq_Wpoly G hp0.ne' hM
  have hMp : 0 < Mc * p ^ (2 * n + 1) := mul_pos hMcpos (pow_pos hp0 _)
  have hgood : ∀ G ∈ R, NormBound 1 n j G →
      0 < W G ∧ ∃ s : ℝ, |s| ≤ CZ' * e4 ∧ Y G = Real.exp (X G + s) := by
    intro G hG hnb
    obtain ⟨hz, happ⟩ := hzf j hbj hjd G hG (normBound_mono (by norm_num) (by norm_num) hnb)
    have hpos : 0 < W G := by
      by_contra hneg
      push Not at hneg
      have h0 : W G = (Wpoly G p).eval 1 := rfl
      have h00 := Wpoly_eval_zero G p hM
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
        (Wpoly G p).continuous.continuousOn
        (show (0:ℝ) ∈ Set.Icc ((Wpoly G p).eval 1) ((Wpoly G p).eval 0) by
          rw [← h0, h00]; exact ⟨hneg, zero_le_one⟩)
      refine hz (t : ℂ) ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2.trans (Real.one_le_rpow (by exact_mod_cast hj1) hη.le)
      · rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, ← hp,
          show (Wpoly G p).eval t = 0 from ht0, map_zero]
    refine ⟨hpos, Real.log (W G) - Ptaylor L n j G,
      happ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he40), ?_⟩
    have e : X G + (Real.log (W G) - Ptaylor L n j G) = Real.log (W G) + -m := by
      simp only [hX]; ring
    rw [e, Real.exp_add, Real.exp_log hpos]
  have hsT : ∀ G ∈ R, ∀ s : ℝ, |s| ≤ CZ' * e4 → |X G + s| ≤ T := by
    intro G hG s hs
    refine (abs_add_le _ _).trans (add_le_add (hXB G hG) (hs.trans ?_))
    exact mul_le_of_le_one_right hCZ0 he41
  set q : ℝ := (N ^ (12 * (2 * n + 1)))⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hqc : ((R.filter fun G => ¬ NormBound 1 n j G).card : ℝ) ≤ q * R.card := htail j hj hjd
  have hq1 : q < 1 := by
    refine inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
  obtain ⟨G0, hG0, hnb0⟩ : ∃ G ∈ R, NormBound 1 n j G := by
    by_contra h
    push Not at h
    rw [filter_true_of_mem h] at hqc
    have := mul_lt_mul_of_pos_right hq1 hRc
    linarith
  set M : ℝ := Real.exp T * N ^ (3 * (2 * n + 1)) with hMd
  have hMm : Real.exp (-m) ≤ Real.exp T * Mc := by
    obtain ⟨hpos, s, hs, hYs⟩ := hgood G0 hG0 hnb0
    have h1 : Y G0 ≤ Real.exp T := by
      rw [hYs]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hsT G0 hG0 s hs))
    have h2 : 1 ≤ Mc * W G0 := by
      have h3 : 0 < Z G0 := by
        have : (0 : ℝ) < Z G0 := by rw [hZW]; exact mul_pos hMp hpos
        exact_mod_cast this
      have h4 : (1 : ℝ) ≤ Z G0 := by exact_mod_cast h3
      rw [hZW] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
      exact mul_le_of_le_one_right hMcpos.le (pow_le_one₀ hp0.le hp1)
    calc Real.exp (-m) ≤ Mc * W G0 * Real.exp (-m) := le_mul_of_one_le_left (Real.exp_pos _).le h2
      _ = Mc * Y G0 := by simp only [hY]; ring
      _ ≤ Mc * Real.exp T := mul_le_mul_of_nonneg_left h1 hMcpos.le
      _ = Real.exp T * Mc := mul_comm _ _
  have hbadY : ∀ G ∈ R, ¬ NormBound 1 n j G → |Y G| ≤ M := by
    intro G _ _
    have hW0 : 0 ≤ W G := by
      have : 0 ≤ Mc * p ^ (2 * n + 1) * W G := by rw [← hZW]; positivity
      exact nonneg_of_mul_nonneg_right this hMp
    have hW2 : W G ≤ N ^ (2 * n + 1) := by
      have h1 : (Z G : ℝ) ≤ Mc := by
        rw [hMc]; exact_mod_cast card_filter_le _ _
      rw [hZW] at h1
      have h2 : p ^ (2 * n + 1) * W G ≤ 1 := by
        rw [mul_assoc] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) hMcpos
      have h3 : W G ≤ p⁻¹ ^ (2 * n + 1) := by
        rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hp0 _), mul_comm]
        exact h2
      exact h3.trans (pow_le_pow_left₀ (inv_nonneg.2 hp0.le) (hp2.trans (by linarith)) _)
    have h4 : Real.exp (-m) ≤ Real.exp T * N ^ (2 * (2 * n + 1)) :=
      hMm.trans (mul_le_mul_of_nonneg_left hMcN (Real.exp_pos _).le)
    have h5 := mul_le_mul hW2 h4 (Real.exp_pos _).le (pow_nonneg hN0.le _)
    rw [abs_of_nonneg (mul_nonneg hW0 (Real.exp_pos _).le), hMd,
      show 3 * (2 * n + 1) = (2 * n + 1) + 2 * (2 * n + 1) by ring, pow_add]
    exact h5.trans_eq (by ring)
  have hqe : q * (M + 1 + B) ^ 2 ≤ e4 := by
    set k : ℝ := Real.exp T + 1 + B with hk
    have hMk : M + 1 + B ≤ k * N ^ (3 * (2 * n + 1)) := by
      have h1 : (1 : ℝ) ≤ N ^ (3 * (2 * n + 1)) := one_le_pow₀ hN1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + B by linarith)
      rw [hMd, hk]
      linarith
    have h0 : 0 ≤ M + 1 + B := by
      have : 0 ≤ M := by positivity
      linarith
    have h3 := pow_le_pow_left₀ h0 hMk 2
    rw [mul_pow, ← pow_mul] at h3
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hNbig
      (pow_nonneg hN0.le _))) hq0).trans ?_
    rw [← pow_succ', hq, he4, inv_mul_le_iff₀ (pow_pos hN0 _), ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hN0 _), ← pow_add]
    exact pow_le_pow_right₀ hN1 (by omega)
  have hg1 : ∀ G ∈ R, NormBound 1 n j G → |Y G - 1 - X G| ≤ A * (X G ^ 2 + e4) := by
    intro G hG hnb
    obtain ⟨_, s, hs, hYs⟩ := hgood G hG hnb
    have h := (exp_bounds (hsT G hG s hs)).2
    have e : Y G - 1 - X G = (Real.exp (X G + s) - 1 - (X G + s)) + s := by rw [hYs]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h hs).trans ?_)
    have hs2 : s ^ 2 ≤ CZ' ^ 2 * e4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs, mul_pow] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [sq]; exact mul_le_of_le_one_left he40 he41
    have h2 : (X G + s) ^ 2 ≤ 2 * X G ^ 2 + 2 * (CZ' ^ 2 * e4) := by
      nlinarith [sq_nonneg (X G - s)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h2 (Real.exp_pos T).le) le_rfl).trans ?_
    have p1 : 0 ≤ Real.exp T * X G ^ 2 * CZ' ^ 2 := by positivity
    have p2 : 0 ≤ Real.exp T * e4 := by positivity
    have p3 : 0 ≤ CZ' * X G ^ 2 := mul_nonneg hCZ0 (sq_nonneg _)
    rw [hA]; nlinarith
  have hg2 : ∀ G ∈ R, NormBound 1 n j G → |Y G - 1| ≤ A' * (|X G| + e4) := by
    intro G hG hnb
    obtain ⟨_, s, hs, hYs⟩ := hgood G hG hnb
    have h := (exp_bounds (hsT G hG s hs)).1
    rw [hYs]
    refine h.trans ?_
    rw [hA', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (abs_add_le _ _).trans ((add_le_add le_rfl hs).trans ?_)
    have p1 : 0 ≤ CZ' * |X G| := mul_nonneg hCZ0 (abs_nonneg _)
    nlinarith
  have hmom := moments R hne (NormBound 1 n j) X Y (V := V * r) hX0 hX2 hXB hg1 hg2 hbadY hqc hA0
    he40 (by positivity) hB0 hqe hq0
  set μ : ℝ := (∑ G ∈ R, Y G) / R.card with hμ
  have hμ1 : |μ - 1| ≤ D1 * r := by
    refine hmom.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left he4r hA0
    have e : D1 * r = A * (V * r) + A * r + r := by rw [hD1]; ring
    rw [mul_add]
    linarith
  have hY2 : (∑ G ∈ R, (Y G - 1) ^ 2) / R.card ≤ D2 * r := by
    refine hmom.2.trans ?_
    have h0 : e4 ^ 2 ≤ r := by
      refine le_trans ?_ he4r
      rw [sq]; exact mul_le_of_le_one_left he40 he41
    have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2 * A' ^ 2 by positivity)
    have e : D2 * r = 2 * A' ^ 2 * (V * r) + 2 * A' ^ 2 * r + r := by rw [hD2]; ring
    rw [mul_add]
    linarith
  have hμh : 1 / 2 ≤ μ := by
    have h1 := (abs_le.1 (hμ1.trans hsmall)).1
    linarith only [h1]
  have hμ0 : 0 < μ := by linarith only [hμh]
  have hZY : ∀ G : SimpleGraph (Fin (2 * n + 1)), (Z G : ℝ) = Mc * p ^ (2 * n + 1) * Real.exp m * Y G := by
    intro G
    rw [hZW]
    simp only [hY]
    rw [Real.exp_neg]
    field_simp
  have hz : zbar (2 * n + 1) j = Mc * p ^ (2 * n + 1) * Real.exp m * μ := by
    unfold zbar Emu
    rw [← hR, sum_congr rfl fun G _ => hZY G, ← mul_sum, mul_div_assoc]
  constructor
  · have h1 : relVar n j = (∑ G ∈ R, (Y G - μ) ^ 2) / R.card / μ ^ 2 := by
      unfold relVar Emu
      rw [← hR, div_right_comm]
      congr 1
      rw [sum_div]
      refine sum_congr rfl fun G _ => ?_
      have h2 : (Z G : ℝ) / zbar (2 * n + 1) j = Y G / μ := by
        rw [hZY, hz, mul_div_mul_left _ _ (mul_pos hMp (Real.exp_pos _)).ne']
      dsimp only
      rw [h2, div_sub_one hμ0.ne', div_pow]
    have h3 : (∑ G ∈ R, (Y G - μ) ^ 2) / R.card ≤ (∑ G ∈ R, (Y G - 1) ^ 2) / R.card := by
      have hs : ∑ G ∈ R, Y G = μ * R.card := by rw [hμ, div_mul_cancel₀ _ hRc.ne']
      have e : ∑ G ∈ R, (Y G - 1) ^ 2 = ∑ G ∈ R, (Y G - μ) ^ 2 + R.card * (μ - 1) ^ 2 := by
        have e1 : ∀ G ∈ R, (Y G - 1) ^ 2 =
            (Y G - μ) ^ 2 + (2 * (μ - 1) * Y G + (1 - μ ^ 2)) := fun _ _ => by ring
        rw [sum_congr rfl e1, sum_add_distrib, sum_add_distrib, ← mul_sum, hs, sum_const,
          nsmul_eq_mul]
        ring
      refine div_le_div_of_nonneg_right ?_ hRc.le
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg hRc.le (sq_nonneg _))
    rw [h1, div_le_iff₀ (pow_pos hμ0 2)]
    refine (h3.trans hY2).trans ?_
    have h4 : 1 / 4 ≤ μ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) hμh 2
      norm_num at this ⊢
      exact this
    have h5 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (show 0 ≤ 4 * D2 + 2 * D1 by linarith only [hD10, hD20]) hr0')
    have h6 := mul_nonneg hD10 hr0'
    linarith only [h5, h6]
  · rw [hz, Real.log_mul (mul_pos hMp (Real.exp_pos _)).ne' hμ0.ne',
      Real.log_mul hMp.ne' (Real.exp_pos _).ne', Real.log_exp]
    have e : Real.log (Mc * p ^ (2 * n + 1)) + m + Real.log μ - (Real.log (Mc * p ^ (2 * n + 1)) + m) =
        Real.log μ := by ring
    rw [e]
    have hlog : |Real.log μ| ≤ 2 * |μ - 1| := by
      have h1 := Real.log_le_sub_one_of_pos hμ0
      have h2 := Real.one_sub_inv_le_log_of_pos hμ0
      have h3 : -(2 * |μ - 1|) ≤ 1 - μ⁻¹ := by
        have e1 : 1 - μ⁻¹ = (μ - 1) * μ⁻¹ := by field_simp
        have h4 : μ⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hμ0 zero_lt_two, ← one_div]; exact hμh
        have h5 : |(μ - 1) * μ⁻¹| ≤ 2 * |μ - 1| := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hμ0), mul_comm 2]
          exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        rw [e1]; exact (abs_le.1 h5).1
      rw [abs_le]
      refine ⟨h3.trans h2, h1.trans ?_⟩
      have h9 := le_abs_self (μ - 1)
      have h10 := abs_nonneg (μ - 1)
      linarith only [h9, h10]
    refine hlog.trans ?_
    have h7 := mul_nonneg hD20 hr0'
    linarith only [h7, hμ1]

end

end TwoFactorizations.Conc
