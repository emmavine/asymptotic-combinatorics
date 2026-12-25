module

public import BoundedDegree.Small.Final

@[expose] public section

/-!
# The block estimate follows from the second moments

The first moment of a block is given by the lists of section 4 (applied twice: to the `k` colours of degree `σ`,
and to the single colour of degree `kσ`, which counts the regular graphs). The bound on `E |f - 1|` then follows
from the second moment by the Cauchy-Schwarz inequality, so that only `BlockSecondMoment` is left to prove.
-/

namespace BoundedDegree

open Finset Filter
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The second moments of section 5 (Propositions XI.6 and XI.7 of the article), as upper bounds. -/
def BlockSecondMoment : Prop :=
  ∀ (Δ : ℕ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (k σ : ℕ), 1 ≤ σ → σ ≤ Δ → Even (N * σ) →
    bN N ≤ k * σ → k * σ ≤ 4 * bN N →
      avg (regs N (k * σ)) (fun H => fJ (cst k σ) univ H ^ 2) ≤ 1 + ε ∧
      (2 * (k * σ) ≤ 4 * bN N →
        avg (lists N (cst (k + k) σ) univ) (fun F =>
          fJ (cst (k + k) σ) (univ.map (Fin.castAddEmb k)) (unionG (univ.map (Fin.castAddEmb k)) F) *
          fJ (cst (k + k) σ) (univ.map (Fin.natAddEmb k)) (unionG (univ.map (Fin.natAddEmb k)) F)) ≤ 1 + ε)

/-- The regular graphs are the lists of one colour. -/
lemma card_regs_eq_lists (N s : ℕ) : (regs N s).card = (lists N (cst 1 s) univ).card := by
  refine card_bij (fun H _ => fun _ => H) (fun H hH => ?_) (fun H _ H' _ h => congrFun h 0)
    (fun F hF => ?_)
  · exact mem_lists.2 ⟨fun _ _ => mem_regs.1 hH, fun i hi => absurd (mem_univ i) hi,
      fun i _ j _ hij => absurd (Subsingleton.elim i j) hij⟩
  · refine ⟨F 0, mem_regs.2 ((mem_lists.1 hF).1 0 (mem_univ _)), ?_⟩
    funext i
    rw [Subsingleton.elim i 0]

/-- The sum of `T` over the regular graphs counts the lists. -/
lemma sum_Tn_regs (k σ : ℕ) :
    ∑ H ∈ regs N (k * σ), Tn (cst k σ) univ H = (lists N (cst k σ) univ).card := by
  have e : sdeg (cst k σ) univ = k * σ := by
    unfold sdeg
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine (card_eq_sum_card_fiberwise (f := unionG univ) fun F hF => ?_).symm
  rw [← e]
  exact unionG_mem_regs hF

/-- The first moment of a block tends to `1`. -/
theorem first_moment (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ k σ : ℕ, 1 ≤ k → 1 ≤ σ → Even (N * σ) → k * σ ≤ 4 * bN N →
      0 < (regs N (k * σ)).card ∧ |avg (regs N (k * σ)) (fJ (cst k σ) univ) - 1| ≤ δ := by
  filter_upwards [Small.eventually_small (δ / 4) (by positivity)] with N ⟨h4, hsm⟩
  intro k σ hk hσ heven hsize
  set s := k * σ with hs
  obtain ⟨hbig, herr⟩ := hsm s hsize
  have hs1 : 1 ≤ s := Nat.mul_pos hk hσ
  have hsum : (∑ _i : Fin k, σ : ℕ) = s := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum1 : (∑ _i : Fin 1, s : ℕ) = s := by simp
  obtain ⟨hLpos, hL⟩ := Small.lists_estimate (N := N) (a := cst k σ) (fun _ => hσ) hk (fun _ => heven)
    (by change 168 * (∑ _i : Fin k, σ) ^ 2 ≤ N; rw [hsum]; exact hbig) h4
  obtain ⟨hRpos, hR⟩ := Small.lists_estimate (N := N) (a := cst 1 s) (fun _ => hs1) le_rfl
    (fun _ => by
      change Even (N * s)
      rw [hs, mul_left_comm]
      exact heven.mul_left k)
    (by change 168 * (∑ _i : Fin 1, s) ^ 2 ≤ N; rw [hsum1]; exact hbig) h4
  have e1 : (∑ i : Fin k, cst k σ i) = s := hsum
  have e2 : (∑ i : Fin 1, cst 1 s i) = s := hsum1
  rw [e1] at hL
  rw [e2] at hR
  have hphi : phiJ N (cst 1 s) univ = 1 := by
    have h1 : sdeg (cst 1 s) univ = s := by unfold sdeg; simp
    unfold phiJ
    rw [h1]
    simp [(W_pos N s).ne']
  rw [hphi, mul_one, ← card_regs_eq_lists] at hR
  rw [← card_regs_eq_lists] at hRpos
  refine ⟨hRpos, ?_⟩
  have hPpos := phiJ_pos N (cst k σ) univ
  have hBpos := Bf_pos N (N - 1) s
  have hLR : (0 : ℝ) < (lists N (cst k σ) univ).card := by exact_mod_cast hLpos
  have hRR : (0 : ℝ) < (regs N s).card := by exact_mod_cast hRpos
  have havg : avg (regs N s) (fJ (cst k σ) univ)
      = (lists N (cst k σ) univ).card / phiJ N (cst k σ) univ / (regs N s).card := by
    unfold avg fJ
    rw [← sum_div, ← Nat.cast_sum, sum_Tn_regs]
  have hlog : |Real.log (avg (regs N s) (fJ (cst k σ) univ))| ≤ δ / 2 := by
    rw [havg, Real.log_div (div_pos hLR hPpos).ne' hRR.ne', Real.log_div hLR.ne' hPpos.ne']
    rw [Real.log_mul hBpos.ne' hPpos.ne'] at hL
    have A := abs_le.1 (hL.trans herr)
    have B := abs_le.1 (hR.trans herr)
    rw [abs_le]
    constructor <;> linarith [A.1, A.2, B.1, B.2]
  have hpos : 0 < avg (regs N s) (fJ (cst k σ) univ) := by
    rw [havg]; exact div_pos (div_pos hLR hPpos) hRR
  have h := Real.abs_exp_sub_one_le (hlog.trans (by linarith))
  rw [Real.exp_log hpos] at h
  linarith

/-- **`BlockEstimate` follows from the second moments.** -/
theorem blockEstimate_of_secondMoment (h2 : BlockSecondMoment) : BlockEstimate := by
  intro Δ ε hε
  set δ : ℝ := min (min ε (ε ^ 2 / 3)) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε (by positivity)) one_pos
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε ^ 2 / 3 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨N₁, h1⟩ := eventually_atTop.1 (first_moment δ hδ0 (min_le_right _ _))
  obtain ⟨N₂, h2⟩ := h2 Δ δ hδ0
  refine ⟨max (max N₁ N₂) 1, fun N hN k σ hσ hΔ heven hb hb4 => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN0 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hb1 : 1 ≤ bN N := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hN0) (by positivity)
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hb1 hb)
  obtain ⟨hsec, htwo⟩ := h2 N hN2 k σ hσ hΔ heven hb hb4
  obtain ⟨hpos, hfst⟩ := h1 N hN1 k σ hk hσ heven hb4
  refine ⟨⟨?_, hsec.trans (by linarith)⟩, fun h => (htwo h).trans (by linarith)⟩
  set S := regs N (k * σ) with hS
  set f := fJ (N := N) (cst k σ) univ with hf
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hpos
  -- Cauchy-Schwarz
  have hvar : avg S (fun H => (f H - 1) ^ 2) = avg S (fun H => f H ^ 2) - 2 * avg S f + 1 := by
    unfold avg
    have e : ∑ H ∈ S, (f H - 1) ^ 2 = ∑ H ∈ S, f H ^ 2 - 2 * ∑ H ∈ S, f H + S.card := by
      rw [mul_sum, ← sum_sub_distrib, card_eq_sum_ones S, Nat.cast_sum, ← sum_add_distrib]
      exact sum_congr rfl fun H _ => by push_cast; ring
    rw [e]
    field_simp
  have hcs : avg S (fun H => |f H - 1|) ^ 2 ≤ avg S (fun H => (f H - 1) ^ 2) := by
    unfold avg
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun H => |f H - 1|)
    simp only [sq_abs] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) hn]
    have := mul_le_mul_of_nonneg_right h hn.le
    refine this.trans_eq ?_
    ring
  have hle : avg S (fun H => (f H - 1) ^ 2) ≤ ε ^ 2 := by
    rw [hvar]
    have := (abs_le.1 hfst).1
    linarith
  have h0 : 0 ≤ avg S (fun H => |f H - 1|) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  exact le_of_sq_le_sq (hcs.trans hle) hε.le

end

end BoundedDegree
