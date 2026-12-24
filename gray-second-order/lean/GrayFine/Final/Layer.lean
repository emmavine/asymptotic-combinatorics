module

public import GrayFine.Final.Proof

/-!
# Proposition 2.2 from the count in one layer and the bound on the number of cycles
-/

@[expose] public section

open Finset SimpleGraph Filter
open Real (log)
open scoped Classical

noncomputable section

namespace GrayFine
namespace Final

open RuskeySavage (V)

variable {d : ℕ}

lemma opens_matching {Y X R' : SimpleGraph (V d)} (h : Opens Y X R') (hXY : X ≤ Y) (v : V d) : deg R' v ≤ 1 := by
  rw [deg_card]
  refine card_le_one.mpr fun a ha b hb => ?_
  have ha' : R'.Adj v a := by simpa using ha
  have hb' : R'.Adj v b := by simpa using hb
  set c := Y.connectedComponentMk v with hc
  have hcl : Closed Y c := h.closed v a ha'
  have mem : ∀ w, R'.Adj v w → ∀ z ∈ s(v, w), z ∈ c.supp := by
    intro w hw z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · rfl
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj (hXY (h.le hw)).symm
  have e := (h.one c hcl).unique (y₁ := s(v, a)) (y₂ := s(v, b)) ⟨ha', mem a ha'⟩ ⟨hb', mem b hb'⟩
  exact Sym2.congr_right.mp e

lemma opens_ends {Y X R' : SimpleGraph (V d)} (h : Opens Y X R') (hXY : X ≤ Y) :
    (ends R').card ≤ 2 * numClosed Y := by
  have hfin : {c : Y.ConnectedComponent | Closed Y c}.Finite := Set.toFinite _
  have e : numClosed Y = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ _
  rw [e]
  refine card_le_mul_card_image_of_maps_to (f := Y.connectedComponentMk) (fun v hv => ?_) 2 fun c hc => ?_
  · obtain ⟨w, hw⟩ := mem_ends.mp hv
    exact hfin.mem_toFinset.mpr (h.closed v w hw)
  have hcl : Closed Y c := hfin.mem_toFinset.mp hc
  obtain ⟨x, ⟨-, -⟩, huniq⟩ := h.one c hcl
  induction x using Sym2.ind with
  | _ a b =>
    refine le_trans (card_le_card (t := {a, b}) fun v hv => ?_) card_le_two
    rw [mem_filter] at hv
    obtain ⟨w, hw⟩ := mem_ends.mp hv.1
    have he := huniq s(v, w) ⟨hw, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hv.2
      · rw [← hv.2]
        exact ConnectedComponent.connectedComponentMk_eq_of_adj (hXY (h.le hw)).symm⟩
    have : v ∈ s(a, b) := he ▸ Sym2.mem_mk_left v w
    rw [mem_insert, mem_singleton]
    exact Sym2.mem_iff.mp this

end Final

open Final

/-- **Proposition 2.2**, from Proposition 7.1 and Section 8. -/
theorem layerStep : LayerStep := by
  intro hL hF
  obtain ⟨C0, d0, hL⟩ := hL
  set C := max C0 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  obtain ⟨d1, hF⟩ := hF (1 + 5 / 2 * C)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have P : ∀ᶠ d : ℕ in atTop, 1 ≤ log d ∧ 4 ≤ d :=
    ((Real.tendsto_log_atTop.comp cast).eventually (eventually_ge_atTop 1)).and (eventually_ge_atTop 4)
  obtain ⟨d2, hP⟩ := eventually_atTop.mp P
  refine ⟨5 + 5 / 2 * C, max d0 (max d1 d2), fun d hd B H hB hH R hR π hπ => ?_⟩
  have hd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : d1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  obtain ⟨hl, hd4⟩ := hP d (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd)
  have hD : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hD0 : (0 : ℝ) < d := by linarith
  obtain ⟨𝒳, hne, hlayer, hlog, hopen⟩ := hL d hd0 B H hB hH R hR.le hR.matching hR.room hR.disj π hπ
  set S : ℝ := ((ends R).card : ℝ) with hS
  set TT : ℝ := T d with hTT
  set LL : ℝ := log d with hLL
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hSTT : S ≤ 5 / 2 * TT := hR.card
  have hphi : Phi R ≤ TT := hR.phi
  have hsmall : (2 : ℝ) ^ d * (d : ℝ) ^ (-(23 / 20) : ℝ) ≤ TT := by
    rw [hTT]
    unfold T
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  have hT1 : 1 ≤ TT := by
    have hsq : d ^ 2 ≤ 2 ^ d := by
      have : ∀ k, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
          rw [pow_succ 2 k]
          omega
      exact this d hd4
    have h1 : (d : ℝ) ^ (28 / 25 : ℝ) ≤ 2 ^ d := by
      have h2 : (d : ℝ) ^ (28 / 25 : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_two] at h2
      exact h2.trans (by exact_mod_cast hsq)
    rw [hTT]
    unfold T
    rw [Real.rpow_neg hD0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hD0 _), one_mul]
    exact h1
  have hCS : C0 * S ≤ 5 / 2 * C * TT := by
    have h1 : C0 * S ≤ C * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    have h2 := mul_le_mul_of_nonneg_left hSTT hC0
    linarith only [h1, h2]
  have hPL : Phi R * LL ≤ TT * LL := mul_le_mul_of_nonneg_right hphi (by linarith only [hl])
  have hfew := hF d hd1 B H hB hH R hR π hπ 𝒳 hne hlayer (by
    refine le_trans ?_ hlog
    have e : (1 + 5 / 2 * C) * TT = TT + 5 / 2 * C * TT := by ring
    linarith only [hsmall, hCS, hPL, e])
  set 𝒴 := 𝒳.filter fun X => (numClosed (X ⊔ R ⊔ π) : ℝ) ≤ 5 / 4 * TT ∧
    ∀ R', Opens (X ⊔ R ⊔ π) X R' → Phi R' ≤ TT with h𝒴
  have hXpos : 0 < 𝒳.card := card_pos.mpr hne
  have hYpos : 0 < 𝒴.card := by omega
  refine ⟨𝒴, card_pos.mp hYpos, fun X hX => hlayer X (mem_filter.mp hX).1, ?_, fun X hX => ?_⟩
  · have h2 : (𝒳.card : ℝ) ≤ 2 * 𝒴.card := by exact_mod_cast hfew
    have hlog2 : log (𝒳.card : ℝ) ≤ log 2 + log (𝒴.card : ℝ) := by
      rw [← Real.log_mul two_ne_zero (by exact_mod_cast hYpos.ne')]
      exact Real.log_le_log (by exact_mod_cast hXpos) h2
    have l2 : log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have ld0 : 0 ≤ log ((d : ℝ) / 2) := Real.log_nonneg (by linarith)
    have ld1 : log ((d : ℝ) / 2) ≤ LL := Real.log_le_log (by positivity) (by linarith)
    have hSl : S / 2 * log ((d : ℝ) / 2) ≤ 5 / 4 * (TT * LL) := by
      have h := mul_le_mul (show S / 2 ≤ 5 / 4 * TT by linarith only [hSTT]) ld1 ld0 (by linarith only [hT1])
      refine h.trans_eq ?_
      ring
    have hTL : TT ≤ TT * LL := le_mul_of_one_le_right (by linarith only [hT1]) hl
    have hCT : 5 / 2 * C * TT ≤ 5 / 2 * C * (TT * LL) :=
      mul_le_mul_of_nonneg_left hTL (mul_nonneg (by norm_num) hC0)
    have split : ((H.card : ℝ) + S) / 2 * log ((d : ℝ) / 2) =
        (H.card : ℝ) / 2 * log ((d : ℝ) / 2) + S / 2 * log ((d : ℝ) / 2) := by ring
    have e : (5 + 5 / 2 * C) * (TT * LL) = 5 * (TT * LL) + 5 / 2 * C * (TT * LL) := by ring
    linarith only [hlog, hlog2, l2, hSl, hTL, hCT, hCS, hPL, hsmall, split, e, hT1]
  · obtain ⟨hXm, hnum, hphiX⟩ := mem_filter.mp hX
    obtain ⟨R', hOp, hroom, hdisj⟩ := hopen X hXm
    have hXY : X ≤ X ⊔ R ⊔ π := le_trans le_sup_left le_sup_left
    refine ⟨hnum, R', ⟨le_trans hOp.le (hlayer X hXm).le, opens_matching hOp hXY, hroom, hdisj, ?_,
      hphiX R' hOp⟩, hOp⟩
    have h : ((ends R').card : ℝ) ≤ 2 * numClosed (X ⊔ R ⊔ π) := by exact_mod_cast opens_ends hOp hXY
    rw [← hTT]
    linarith only [h, hnum]

end GrayFine
