module

public import HamiltonDecompositions.DenseProb

/-!
# The coefficients of order three and four

Port of the statements of `DenseGen.lean` and `DenseLim.lean` which contain the class of the colours. For the Hamilton
cycles the probabilities of `C₃` and `C₄` are zero: the rational functions `g` are evaluated at `(1/N, 0, 0)`.
-/

@[expose] public section

namespace HamiltonDecompositions.Dense

open Filter
open OneFactorizations (regs Ymat)
open OneFactorizations.MeanExpansion (Weight)
open TwoFactorizations.Dense hiding m2 cont Q hG card_filter_adj coeff_W good_hG Q_image Pp Q_img Phi_hG Q_deg Pp_end Pp_out Pp_closed
   Pp_perm Pp_dead Pp_empty Pp_end_list coeff1 coeff2 coeff3 coeff4 eqE1 eqK2e eqK2 eqP2e eqC3 eqP3e
   eqP3 eqP2 eqPKe eqPK eqK32 eqK22 val_K2 val_P2 val_K22 val_P3 val_PK val_K32 val_CK val_P4 val_PPK
   val_PP val_PKK val_K42 w3_eq w4_eq
open scoped Topology

noncomputable section

variable {N : ℕ}

lemma coeff1 (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).coeff 1 = (1 / 2 : ℝ) * (Pp N K2 * pt (Ymat G p) K2) := by
  rw [coeff_W, rep1 (good_hG G p), Phi_hG G p (show Simple K2 by decide)]

lemma coeff2 (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).coeff 2 = (1 / 2 : ℝ) * (Pp N P2 * pt (Ymat G p) P2) + (1 / 8 : ℝ) * (Pp N K22 * pt (Ymat G p) K22) := by
  rw [coeff_W, rep2 (good_hG G p), Phi_hG G p (show Simple P2 by decide), Phi_hG G p (show Simple K22 by decide)]

lemma coeff3 (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).coeff 3 = (1 / 6 : ℝ) * (Pp N C3 * pt (Ymat G p) C3) + (1 / 2 : ℝ) * (Pp N P3 * pt (Ymat G p) P3) + (1 / 4 : ℝ) * (Pp N PK * pt (Ymat G p) PK) + (1 / 48 : ℝ) * (Pp N K32 * pt (Ymat G p) K32) := by
  rw [coeff_W, rep3 (good_hG G p), Phi_hG G p (show Simple C3 by decide), Phi_hG G p (show Simple P3 by decide), Phi_hG G p (show Simple PK by decide), Phi_hG G p (show Simple K32 by decide)]

lemma coeff4 (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).coeff 4 = (1 / 12 : ℝ) * (Pp N CK * pt (Ymat G p) CK) + (1 / 8 : ℝ) * (Pp N C4 * pt (Ymat G p) C4) + (1 / 2 : ℝ) * (Pp N P4 * pt (Ymat G p) P4) + (1 / 4 : ℝ) * (Pp N PPK * pt (Ymat G p) PPK) + (1 / 8 : ℝ) * (Pp N PP * pt (Ymat G p) PP) + (1 / 16 : ℝ) * (Pp N PKK * pt (Ymat G p) PKK) + (1 / 384 : ℝ) * (Pp N K42 * pt (Ymat G p) K42) := by
  rw [coeff_W, rep4 (good_hG G p), Phi_hG G p (show Simple CK by decide), Phi_hG G p (show Simple C4 by decide), Phi_hG G p (show Simple P4 by decide), Phi_hG G p (show Simple PPK by decide), Phi_hG G p (show Simple PP by decide), Phi_hG G p (show Simple PKK by decide), Phi_hG G p (show Simple K42 by decide)]

lemma eqE1 (hv : 1 + 1 ≤ N) : ((N : ℝ) - 1) * Pp N K2 = 2 * Pp N E1 := by
  have e := Pp_end_list (N := N) E1 (by decide) (by decide) 0 hv
  rw [show ((List.finRange 1).filter fun j => decide ((0 : Fin 1) ≠ j ∧ Fresh E1 0 j)) = [] by decide,
    show dg E1 0 = 0 by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 E1) = Pp N K2 from Pp_perm K2 _ ![0, 1] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqK2e (hv : 2 + 1 ≤ N) : ((N : ℝ) - 2) * Pp N P2 = 1 * Pp N K2 := by
  have e := Pp_end_list (N := N) K2 (by decide) (by decide) 0 hv
  rw [show ((List.finRange 2).filter fun j => decide ((0 : Fin 2) ≠ j ∧ Fresh K2 0 j)) = [] by decide,
    show dg K2 0 = 1 by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 K2) = Pp N P2 from Pp_perm P2 _ ![1, 0, 2] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqK2 (hv : 2 + 2 ≤ N) : 2 * Pp N P2 + ((N : ℝ) - 2 - 1) * Pp N K22 = 2 * Pp N K2 := by
  have e := Pp_out (N := N) K2 (by decide) hv
  rw [sum_finRange, show List.finRange 2 = [0, 1] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 K2) = Pp N P2 from Pp_perm P2 _ ![1, 0, 2] (by decide) (by decide)] at e
  rw [show Pp N (pend 1 K2) = Pp N P2 from Pp_perm P2 _ ![0, 1, 2] (by decide) (by decide)] at e
  rw [show Pp N (disj K2) = Pp N K22 from Pp_perm K22 _ ![0, 1, 2, 3] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqP2e (hv : 3 + 1 ≤ N) : 1 * Pp N C3 + ((N : ℝ) - 3) * Pp N P3 = 1 * Pp N P2 := by
  have e := Pp_end_list (N := N) P2 (by decide) (by decide) 0 hv
  rw [show ((List.finRange 3).filter fun j => decide ((0 : Fin 3) ≠ j ∧ Fresh P2 0 j)) = [2] by decide,
    show dg P2 0 = 1 by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N ((0, 2) :: P2) = Pp N C3 from Pp_perm C3 _ ![0, 1, 2] (by decide) (by decide)] at e
  rw [show Pp N (pend 0 P2) = Pp N P3 from Pp_perm P3 _ ![2, 1, 0, 3] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqC3 (hv : 3 + 2 ≤ N) : 0 + ((N : ℝ) - 3 - 1) * Pp N CK = 2 * Pp N C3 := by
  have e := Pp_out (N := N) C3 (by decide) hv
  rw [sum_finRange, show List.finRange 3 = [0, 1, 2] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 C3) = 0 from Pp_dead _ (by decide) 0 (by decide)] at e
  rw [show Pp N (pend 1 C3) = 0 from Pp_dead _ (by decide) 1 (by decide)] at e
  rw [show Pp N (pend 2 C3) = 0 from Pp_dead _ (by decide) 2 (by decide)] at e
  rw [show Pp N (disj C3) = Pp N CK from Pp_perm CK _ ![0, 1, 2, 3, 4] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqP3e (hv : 4 + 1 ≤ N) : 1 * Pp N C4 + ((N : ℝ) - 4) * Pp N P4 = 1 * Pp N P3 := by
  have e := Pp_end_list (N := N) P3 (by decide) (by decide) 0 hv
  rw [show ((List.finRange 4).filter fun j => decide ((0 : Fin 4) ≠ j ∧ Fresh P3 0 j)) = [2, 3] by decide,
    show dg P3 0 = 1 by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N ((0, 2) :: P3) = 0 from Pp_dead _ (by decide) 2 (by decide)] at e
  rw [show Pp N ((0, 3) :: P3) = Pp N C4 from Pp_perm C4 _ ![0, 1, 2, 3] (by decide) (by decide)] at e
  rw [show Pp N (pend 0 P3) = Pp N P4 from Pp_perm P4 _ ![3, 2, 1, 0, 4] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqP3 (hv : 4 + 2 ≤ N) : 2 * Pp N P4 + ((N : ℝ) - 4 - 1) * Pp N PPK = 2 * Pp N P3 := by
  have e := Pp_out (N := N) P3 (by decide) hv
  rw [sum_finRange, show List.finRange 4 = [0, 1, 2, 3] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 P3) = Pp N P4 from Pp_perm P4 _ ![3, 2, 1, 0, 4] (by decide) (by decide)] at e
  rw [show Pp N (pend 1 P3) = 0 from Pp_dead _ (by decide) 1 (by decide)] at e
  rw [show Pp N (pend 2 P3) = 0 from Pp_dead _ (by decide) 2 (by decide)] at e
  rw [show Pp N (pend 3 P3) = Pp N P4 from Pp_perm P4 _ ![0, 1, 2, 3, 4] (by decide) (by decide)] at e
  rw [show Pp N (disj P3) = Pp N PPK from Pp_perm PPK _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqP2 (hv : 3 + 2 ≤ N) : 2 * Pp N P3 + ((N : ℝ) - 3 - 1) * Pp N PK = 2 * Pp N P2 := by
  have e := Pp_out (N := N) P2 (by decide) hv
  rw [sum_finRange, show List.finRange 3 = [0, 1, 2] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 P2) = Pp N P3 from Pp_perm P3 _ ![2, 1, 0, 3] (by decide) (by decide)] at e
  rw [show Pp N (pend 1 P2) = 0 from Pp_dead _ (by decide) 1 (by decide)] at e
  rw [show Pp N (pend 2 P2) = Pp N P3 from Pp_perm P3 _ ![0, 1, 2, 3] (by decide) (by decide)] at e
  rw [show Pp N (disj P2) = Pp N PK from Pp_perm PK _ ![0, 1, 2, 3, 4] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqPKe (hv : 5 + 1 ≤ N) : 2 * Pp N P4 + ((N : ℝ) - 5) * Pp N PP = 1 * Pp N PK := by
  have e := Pp_end_list (N := N) PK (by decide) (by decide) 3 hv
  rw [show ((List.finRange 5).filter fun j => decide ((3 : Fin 5) ≠ j ∧ Fresh PK 3 j)) = [0, 1, 2] by decide,
    show dg PK 3 = 1 by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N ((3, 0) :: PK) = Pp N P4 from Pp_perm P4 _ ![2, 1, 0, 3, 4] (by decide) (by decide)] at e
  rw [show Pp N ((3, 1) :: PK) = 0 from Pp_dead _ (by decide) 1 (by decide)] at e
  rw [show Pp N ((3, 2) :: PK) = Pp N P4 from Pp_perm P4 _ ![0, 1, 2, 3, 4] (by decide) (by decide)] at e
  rw [show Pp N (pend 3 PK) = Pp N PP from Pp_perm PP _ ![0, 1, 2, 4, 3, 5] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqPK (hv : 5 + 2 ≤ N) : 2 * Pp N PPK + 2 * Pp N PP + ((N : ℝ) - 5 - 1) * Pp N PKK = 2 * Pp N PK := by
  have e := Pp_out (N := N) PK (by decide) hv
  rw [sum_finRange, show List.finRange 5 = [0, 1, 2, 3, 4] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 PK) = Pp N PPK from Pp_perm PPK _ ![2, 1, 0, 5, 3, 4] (by decide) (by decide)] at e
  rw [show Pp N (pend 1 PK) = 0 from Pp_dead _ (by decide) 1 (by decide)] at e
  rw [show Pp N (pend 2 PK) = Pp N PPK from Pp_perm PPK _ ![0, 1, 2, 5, 3, 4] (by decide) (by decide)] at e
  rw [show Pp N (pend 3 PK) = Pp N PP from Pp_perm PP _ ![0, 1, 2, 4, 3, 5] (by decide) (by decide)] at e
  rw [show Pp N (pend 4 PK) = Pp N PP from Pp_perm PP _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)] at e
  rw [show Pp N (disj PK) = Pp N PKK from Pp_perm PKK _ ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqK32 (hv : 6 + 2 ≤ N) : 6 * Pp N PKK + ((N : ℝ) - 6 - 1) * Pp N K42 = 2 * Pp N K32 := by
  have e := Pp_out (N := N) K32 (by decide) hv
  rw [sum_finRange, show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 K32) = Pp N PKK from Pp_perm PKK _ ![1, 0, 6, 2, 3, 4, 5] (by decide) (by decide)] at e
  rw [show Pp N (pend 1 K32) = Pp N PKK from Pp_perm PKK _ ![0, 1, 6, 2, 3, 4, 5] (by decide) (by decide)] at e
  rw [show Pp N (pend 2 K32) = Pp N PKK from Pp_perm PKK _ ![3, 2, 6, 0, 1, 4, 5] (by decide) (by decide)] at e
  rw [show Pp N (pend 3 K32) = Pp N PKK from Pp_perm PKK _ ![2, 3, 6, 0, 1, 4, 5] (by decide) (by decide)] at e
  rw [show Pp N (pend 4 K32) = Pp N PKK from Pp_perm PKK _ ![5, 4, 6, 0, 1, 2, 3] (by decide) (by decide)] at e
  rw [show Pp N (pend 5 K32) = Pp N PKK from Pp_perm PKK _ ![4, 5, 6, 0, 1, 2, 3] (by decide) (by decide)] at e
  rw [show Pp N (disj K32) = Pp N K42 from Pp_perm K42 _ ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma eqK22 (hv : 4 + 2 ≤ N) : 4 * Pp N PK + ((N : ℝ) - 4 - 1) * Pp N K32 = 2 * Pp N K22 := by
  have e := Pp_out (N := N) K22 (by decide) hv
  rw [sum_finRange, show List.finRange 4 = [0, 1, 2, 3] by decide] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  rw [show Pp N (pend 0 K22) = Pp N PK from Pp_perm PK _ ![1, 0, 4, 2, 3] (by decide) (by decide)] at e
  rw [show Pp N (pend 1 K22) = Pp N PK from Pp_perm PK _ ![0, 1, 4, 2, 3] (by decide) (by decide)] at e
  rw [show Pp N (pend 2 K22) = Pp N PK from Pp_perm PK _ ![3, 2, 4, 0, 1] (by decide) (by decide)] at e
  rw [show Pp N (pend 3 K22) = Pp N PK from Pp_perm PK _ ![2, 3, 4, 0, 1] (by decide) (by decide)] at e
  rw [show Pp N (disj K22) = Pp N K32 from Pp_perm K32 _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)] at e
  push_cast at e
  linear_combination e

lemma val_K2 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K2 = 2 / ((N : ℝ) - 1) := by
  have hd : (N : ℝ) - 1 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 1) (by omega)
  have e := eqE1 (N := N) (by omega)
  rw [show Pp N E1 = 1 from Pp_empty (by omega) hm] at e
  rw [eq_div_iff hd]
  linear_combination e

lemma val_P2 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N P2 = Pp N K2 / ((N : ℝ) - 2) := by
  have hd : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
  have e := eqK2e (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_K22 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K22 = (2 * Pp N K2 - 2 * Pp N P2) / ((N : ℝ) - 3) := by
  have hd : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have e := eqK2 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_P3 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N P3 = (Pp N P2 - Pp N C3) / ((N : ℝ) - 3) := by
  have hd : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have e := eqP2e (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PK = (2 * Pp N P2 - 2 * Pp N P3) / ((N : ℝ) - 4) := by
  have hd : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have e := eqP2 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_K32 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K32 = (2 * Pp N K22 - 4 * Pp N PK) / ((N : ℝ) - 5) := by
  have hd : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have e := eqK22 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_CK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N CK = 2 * Pp N C3 / ((N : ℝ) - 4) := by
  have hd : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have e := eqC3 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_P4 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N P4 = (Pp N P3 - Pp N C4) / ((N : ℝ) - 4) := by
  have hd : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have e := eqP3e (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PPK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PPK = (2 * Pp N P3 - 2 * Pp N P4) / ((N : ℝ) - 5) := by
  have hd : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have e := eqP3 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PP (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PP = (Pp N PK - 2 * Pp N P4) / ((N : ℝ) - 5) := by
  have hd : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have e := eqPKe (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PKK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PKK = (2 * Pp N PK - 2 * Pp N PPK - 2 * Pp N PP) / ((N : ℝ) - 6) := by
  have hd : (N : ℝ) - 6 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 6) (by omega)
  have e := eqPK (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_K42 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K42 = (2 * Pp N K32 - 6 * Pp N PKK) / ((N : ℝ) - 7) := by
  have hd : (N : ℝ) - 7 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 7) (by omega)
  have e := eqK32 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

set_option maxHeartbeats 4000000 in
lemma w3_eq (hN : 9 ≤ N) (hm : m2 N ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ) (Y : Weight (Fin N))
    (hY : Y.y = Ymat G p) : (Wpoly G p).coeff 3 =
      (g301 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 1 + g302 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 2) / N +
      (g3T0 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 0) * pt Y.y C3 / (N : ℝ) ^ 3 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : (N : ℝ) - 1 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 1) (by omega)
  have h2 : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
  have h3 : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have h4 : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have h5 : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have h6 : (N : ℝ) - 6 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 6) (by omega)
  have h7 : (N : ℝ) - 7 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 7) (by omega)
  rw [coeff3, ← hY]
  rw [full_P3 Y, full_PK Y, full_K32 Y]
  rw [val_K32 hN hm]
  rw [val_PK hN hm]
  rw [val_P3 hN hm]
  rw [val_K22 hN hm]
  rw [val_P2 hN hm]
  rw [val_K2 hN hm]
  generalize Pp N C3 = c3
  generalize Pp N C4 = c4
  generalize pt Y.y C3 = T
  generalize pt Y.y C4 = F
  simp only [qD]
  generalize Y.a = κ
  simp only [g301, g301N, g301D, g302, g302N, g302D, g3T0, g3T0N, g3T0D]
  have q2 : 2 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 2) / N := by field_simp; ring
  have q3 : 3 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 3) / N := by field_simp; ring
  have q4 : 4 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 4) / N := by field_simp; ring
  have q5 : 5 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 5) / N := by field_simp; ring
  have q6 : 6 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 6) / N := by field_simp; ring
  have q7 : 7 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 7) / N := by field_simp; ring
  have q1 : (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 1) / N := by field_simp; ring
  simp only [q1, q2, q3, q4, q5, q6, q7]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma w4_eq (hN : 9 ≤ N) (hm : m2 N ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ) (Y : Weight (Fin N))
    (hY : Y.y = Ymat G p) : (Wpoly G p).coeff 4 =
      (g401 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 1 + g402 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 2 + g403 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 3) / N +
      (g4T0 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 0 + g4T1 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 1) * pt Y.y C3 / (N : ℝ) ^ 3 +
      (g4F0 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 0) * pt Y.y C4 / (N : ℝ) ^ 4 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : (N : ℝ) - 1 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 1) (by omega)
  have h2 : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
  have h3 : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have h4 : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have h5 : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have h6 : (N : ℝ) - 6 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 6) (by omega)
  have h7 : (N : ℝ) - 7 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 7) (by omega)
  rw [coeff4, ← hY]
  rw [full_CK Y, full_P4 Y, full_PPK Y, full_PP Y, full_PKK Y, full_K42 Y]
  rw [val_K42 hN hm]
  rw [val_PKK hN hm]
  rw [val_PP hN hm]
  rw [val_PPK hN hm]
  rw [val_P4 hN hm]
  rw [val_CK hN hm]
  rw [val_K32 hN hm]
  rw [val_PK hN hm]
  rw [val_P3 hN hm]
  rw [val_K22 hN hm]
  rw [val_P2 hN hm]
  rw [val_K2 hN hm]
  generalize Pp N C3 = c3
  generalize Pp N C4 = c4
  generalize pt Y.y C3 = T
  generalize pt Y.y C4 = F
  simp only [qD]
  generalize Y.a = κ
  simp only [g401, g401N, g401D, g402, g402N, g402D, g403, g403N, g403D, g4F0, g4F0N, g4F0D, g4T0, g4T0N, g4T0D, g4T1, g4T1N, g4T1D]
  have q2 : 2 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 2) / N := by field_simp; ring
  have q3 : 3 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 3) / N := by field_simp; ring
  have q4 : 4 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 4) / N := by field_simp; ring
  have q5 : 5 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 5) / N := by field_simp; ring
  have q6 : 6 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 6) / N := by field_simp; ring
  have q7 : 7 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 7) / N := by field_simp; ring
  have q1 : (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 1) / N := by field_simp; ring
  simp only [q1, q2, q3, q4, q5, q6, q7]
  field_simp
  ring

lemma lim0_g302 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g302 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g302 0 0 0 = (-1 : ℝ) / 3 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g302N q.1 q.2.1 q.2.2) := by unfold g302N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g302D q.1 q.2.1 q.2.2) := by unfold g302D; fun_prop
  have h0 : g302D 0 0 0 ≠ 0 := by norm_num [g302D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g302, g302N, g302D]⟩

lemma lim0_g301 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g301 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g301 0 0 0 = (1 : ℝ) / 3 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g301N q.1 q.2.1 q.2.2) := by unfold g301N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g301D q.1 q.2.1 q.2.2) := by unfold g301D; fun_prop
  have h0 : g301D 0 0 0 ≠ 0 := by norm_num [g301D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g301, g301N, g301D]⟩

lemma lim0_g3T0 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g3T0 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g3T0 0 0 0 = (-1 : ℝ) / 3 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g3T0N q.1 q.2.1 q.2.2) := by unfold g3T0N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g3T0D q.1 q.2.1 q.2.2) := by unfold g3T0D; fun_prop
  have h0 : g3T0D 0 0 0 ≠ 0 := by norm_num [g3T0D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g3T0, g3T0N, g3T0D]⟩

lemma lim0_g403 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g403 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g403 0 0 0 = 0 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g403N q.1 q.2.1 q.2.2) := by unfold g403N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g403D q.1 q.2.1 q.2.2) := by unfold g403D; fun_prop
  have h0 : g403D 0 0 0 ≠ 0 := by norm_num [g403D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g403, g403N, g403D]⟩

lemma lim0_g402 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g402 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g402 0 0 0 = (1 : ℝ) / 2 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g402N q.1 q.2.1 q.2.2) := by unfold g402N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g402D q.1 q.2.1 q.2.2) := by unfold g402D; fun_prop
  have h0 : g402D 0 0 0 ≠ 0 := by norm_num [g402D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g402, g402N, g402D]⟩

lemma lim0_g401 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g401 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g401 0 0 0 = 0 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g401N q.1 q.2.1 q.2.2) := by unfold g401N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g401D q.1 q.2.1 q.2.2) := by unfold g401D; fun_prop
  have h0 : g401D 0 0 0 ≠ 0 := by norm_num [g401D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g401, g401N, g401D]⟩

lemma lim0_g4T1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g4T1 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g4T1 0 0 0 = 0 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g4T1N q.1 q.2.1 q.2.2) := by unfold g4T1N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g4T1D q.1 q.2.1 q.2.2) := by unfold g4T1D; fun_prop
  have h0 : g4T1D 0 0 0 ≠ 0 := by norm_num [g4T1D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g4T1, g4T1N, g4T1D]⟩

lemma lim0_g4T0 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g4T0 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g4T0 0 0 0 = 0 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g4T0N q.1 q.2.1 q.2.2) := by unfold g4T0N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g4T0D q.1 q.2.1 q.2.2) := by unfold g4T0D; fun_prop
  have h0 : g4T0D 0 0 0 ≠ 0 := by norm_num [g4T0D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g4T0, g4T0N, g4T0D]⟩

lemma lim0_g4F0 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g4F0 q.1 q.2.1 q.2.2) (0, 0, 0) ∧
    g4F0 0 0 0 = 0 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g4F0N q.1 q.2.1 q.2.2) := by unfold g4F0N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g4F0D q.1 q.2.1 q.2.2) := by unfold g4F0D; fun_prop
  have h0 : g4F0D 0 0 0 ≠ 0 := by norm_num [g4F0D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g4F0, g4F0N, g4F0D]⟩

end

end HamiltonDecompositions.Dense
