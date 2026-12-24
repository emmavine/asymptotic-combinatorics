module

public import TwoFactorizations.DenseLeaf

/-! Patterns with at most four edges. The lemmas of this file were written by a program; Lean checks them like any
other proof. -/

@[expose] public section

namespace TwoFactorizations.Dense

open Finset
open OneFactorizations (regs Ymat)
open OneFactorizations.MeanExpansion (Weight)

noncomputable section

variable {N : ℕ} {h : Finset (Sym2 (Fin N)) → ℝ}

def E1 : List (Fin 1 × Fin 1) := []
def E0 : List (Fin 0 × Fin 0) := []
def K2 : List (Fin 2 × Fin 2) := [(0, 1)]
def P2 : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]
def K22 : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
def C3 : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (2, 0)]
def P3 : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3)]
def PK : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (3, 4)]
def K32 : List (Fin 6 × Fin 6) := [(0, 1), (2, 3), (4, 5)]
def C4 : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3), (3, 0)]
def CK : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 0), (3, 4)]
def P4 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (3, 4)]
def PPK : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (4, 5)]
def PP : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4), (4, 5)]
def PKK : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (3, 4), (5, 6)]
def K42 : List (Fin 8 × Fin 8) := [(0, 1), (2, 3), (4, 5), (6, 7)]

lemma Xt_E0 (hh : Good h) : Xt h E0 = (1 / 2 : ℝ) * Phi h K2 := by
  have h0 : Phi h (disj E0) = Phi h K2 := Phi_perm h K2 _ ![0, 1] (by decide) (by decide)
  rw [Xt_list, show frl E0 = ([] : List (Fin 0 × Fin 0)) by decide,
    show List.finRange 0 = [] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0]
  ring

lemma Xt_K2 (hh : Good h) : Xt h K2 = (2 / 1 : ℝ) * Phi h P2 + (1 / 2 : ℝ) * Phi h K22 := by
  have h0 : Phi h (pend 0 K2) = Phi h P2 := Phi_perm h P2 _ ![1, 0, 2] (by decide) (by decide)
  have h1 : Phi h (pend 1 K2) = Phi h P2 := Phi_perm h P2 _ ![0, 1, 2] (by decide) (by decide)
  have h2 : Phi h (disj K2) = Phi h K22 := Phi_perm h K22 _ ![0, 1, 2, 3] (by decide) (by decide)
  rw [Xt_list, show frl K2 = ([] : List (Fin 2 × Fin 2)) by decide,
    show List.finRange 2 = [0, 1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2]
  ring

lemma Xt_P2 (hh : Good h) : Xt h P2 = (1 / 1 : ℝ) * Phi h C3 + (2 / 1 : ℝ) * Phi h P3 + (1 / 2 : ℝ) * Phi h PK := by
  have h0 : Phi h ((0, 2) :: P2) = Phi h C3 := Phi_perm h C3 _ ![0, 1, 2] (by decide) (by decide)
  have h1 : Phi h ((2, 0) :: P2) = Phi h C3 := Phi_perm h C3 _ ![0, 1, 2] (by decide) (by decide)
  have h2 : Phi h (pend 0 P2) = Phi h P3 := Phi_perm h P3 _ ![2, 1, 0, 3] (by decide) (by decide)
  have h3 : Phi h (pend 1 P2) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h4 : Phi h (pend 2 P2) = Phi h P3 := Phi_perm h P3 _ ![0, 1, 2, 3] (by decide) (by decide)
  have h5 : Phi h (disj P2) = Phi h PK := Phi_perm h PK _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  rw [Xt_list, show frl P2 = ([(0, 2), (2, 0)] : List (Fin 3 × Fin 3)) by decide,
    show List.finRange 3 = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5]
  ring

lemma Xt_K22 (hh : Good h) : Xt h K22 = (4 / 1 : ℝ) * Phi h P3 + (4 / 1 : ℝ) * Phi h PK + (1 / 2 : ℝ) * Phi h K32 := by
  have h0 : Phi h ((0, 2) :: K22) = Phi h P3 := Phi_perm h P3 _ ![1, 0, 2, 3] (by decide) (by decide)
  have h1 : Phi h ((0, 3) :: K22) = Phi h P3 := Phi_perm h P3 _ ![1, 0, 3, 2] (by decide) (by decide)
  have h2 : Phi h ((1, 2) :: K22) = Phi h P3 := Phi_perm h P3 _ ![0, 1, 2, 3] (by decide) (by decide)
  have h3 : Phi h ((1, 3) :: K22) = Phi h P3 := Phi_perm h P3 _ ![0, 1, 3, 2] (by decide) (by decide)
  have h4 : Phi h ((2, 0) :: K22) = Phi h P3 := Phi_perm h P3 _ ![1, 0, 2, 3] (by decide) (by decide)
  have h5 : Phi h ((2, 1) :: K22) = Phi h P3 := Phi_perm h P3 _ ![0, 1, 2, 3] (by decide) (by decide)
  have h6 : Phi h ((3, 0) :: K22) = Phi h P3 := Phi_perm h P3 _ ![1, 0, 3, 2] (by decide) (by decide)
  have h7 : Phi h ((3, 1) :: K22) = Phi h P3 := Phi_perm h P3 _ ![0, 1, 3, 2] (by decide) (by decide)
  have h8 : Phi h (pend 0 K22) = Phi h PK := Phi_perm h PK _ ![1, 0, 4, 2, 3] (by decide) (by decide)
  have h9 : Phi h (pend 1 K22) = Phi h PK := Phi_perm h PK _ ![0, 1, 4, 2, 3] (by decide) (by decide)
  have h10 : Phi h (pend 2 K22) = Phi h PK := Phi_perm h PK _ ![3, 2, 4, 0, 1] (by decide) (by decide)
  have h11 : Phi h (pend 3 K22) = Phi h PK := Phi_perm h PK _ ![2, 3, 4, 0, 1] (by decide) (by decide)
  have h12 : Phi h (disj K22) = Phi h K32 := Phi_perm h K32 _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
  rw [Xt_list, show frl K22 = ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)] : List (Fin 4 × Fin 4)) by decide,
    show List.finRange 4 = [0, 1, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  ring

lemma Xt_C3 (hh : Good h) : Xt h C3 = (1 / 2 : ℝ) * Phi h CK := by
  have h0 : Phi h (pend 0 C3) = 0 := Phi_dead hh _ (by decide) 0 (by decide)
  have h1 : Phi h (pend 1 C3) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h2 : Phi h (pend 2 C3) = 0 := Phi_dead hh _ (by decide) 2 (by decide)
  have h3 : Phi h (disj C3) = Phi h CK := Phi_perm h CK _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  rw [Xt_list, show frl C3 = ([] : List (Fin 3 × Fin 3)) by decide,
    show List.finRange 3 = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3]
  ring

lemma Xt_P3 (hh : Good h) : Xt h P3 = (1 / 1 : ℝ) * Phi h C4 + (2 / 1 : ℝ) * Phi h P4 + (1 / 2 : ℝ) * Phi h PPK := by
  have h0 : Phi h ((0, 2) :: P3) = 0 := Phi_dead hh _ (by decide) 2 (by decide)
  have h1 : Phi h ((0, 3) :: P3) = Phi h C4 := Phi_perm h C4 _ ![0, 1, 2, 3] (by decide) (by decide)
  have h2 : Phi h ((1, 3) :: P3) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h3 : Phi h ((2, 0) :: P3) = 0 := Phi_dead hh _ (by decide) 2 (by decide)
  have h4 : Phi h ((3, 0) :: P3) = Phi h C4 := Phi_perm h C4 _ ![0, 1, 2, 3] (by decide) (by decide)
  have h5 : Phi h ((3, 1) :: P3) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h6 : Phi h (pend 0 P3) = Phi h P4 := Phi_perm h P4 _ ![3, 2, 1, 0, 4] (by decide) (by decide)
  have h7 : Phi h (pend 1 P3) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h8 : Phi h (pend 2 P3) = 0 := Phi_dead hh _ (by decide) 2 (by decide)
  have h9 : Phi h (pend 3 P3) = Phi h P4 := Phi_perm h P4 _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  have h10 : Phi h (disj P3) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
  rw [Xt_list, show frl P3 = ([(0, 2), (0, 3), (1, 3), (2, 0), (3, 0), (3, 1)] : List (Fin 4 × Fin 4)) by decide,
    show List.finRange 4 = [0, 1, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

lemma Xt_PK (hh : Good h) : Xt h PK = (1 / 1 : ℝ) * Phi h CK + (4 / 1 : ℝ) * Phi h P4 + (2 / 1 : ℝ) * Phi h PPK + (2 / 1 : ℝ) * Phi h PP + (1 / 2 : ℝ) * Phi h PKK := by
  have h0 : Phi h ((0, 2) :: PK) = Phi h CK := Phi_perm h CK _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  have h1 : Phi h ((0, 3) :: PK) = Phi h P4 := Phi_perm h P4 _ ![2, 1, 0, 3, 4] (by decide) (by decide)
  have h2 : Phi h ((0, 4) :: PK) = Phi h P4 := Phi_perm h P4 _ ![2, 1, 0, 4, 3] (by decide) (by decide)
  have h3 : Phi h ((1, 3) :: PK) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h4 : Phi h ((1, 4) :: PK) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h5 : Phi h ((2, 0) :: PK) = Phi h CK := Phi_perm h CK _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  have h6 : Phi h ((2, 3) :: PK) = Phi h P4 := Phi_perm h P4 _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  have h7 : Phi h ((2, 4) :: PK) = Phi h P4 := Phi_perm h P4 _ ![0, 1, 2, 4, 3] (by decide) (by decide)
  have h8 : Phi h ((3, 0) :: PK) = Phi h P4 := Phi_perm h P4 _ ![2, 1, 0, 3, 4] (by decide) (by decide)
  have h9 : Phi h ((3, 1) :: PK) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h10 : Phi h ((3, 2) :: PK) = Phi h P4 := Phi_perm h P4 _ ![0, 1, 2, 3, 4] (by decide) (by decide)
  have h11 : Phi h ((4, 0) :: PK) = Phi h P4 := Phi_perm h P4 _ ![2, 1, 0, 4, 3] (by decide) (by decide)
  have h12 : Phi h ((4, 1) :: PK) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h13 : Phi h ((4, 2) :: PK) = Phi h P4 := Phi_perm h P4 _ ![0, 1, 2, 4, 3] (by decide) (by decide)
  have h14 : Phi h (pend 0 PK) = Phi h PPK := Phi_perm h PPK _ ![2, 1, 0, 5, 3, 4] (by decide) (by decide)
  have h15 : Phi h (pend 1 PK) = 0 := Phi_dead hh _ (by decide) 1 (by decide)
  have h16 : Phi h (pend 2 PK) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 2, 5, 3, 4] (by decide) (by decide)
  have h17 : Phi h (pend 3 PK) = Phi h PP := Phi_perm h PP _ ![0, 1, 2, 4, 3, 5] (by decide) (by decide)
  have h18 : Phi h (pend 4 PK) = Phi h PP := Phi_perm h PP _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
  have h19 : Phi h (disj PK) = Phi h PKK := Phi_perm h PKK _ ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  rw [Xt_list, show frl PK = ([(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2)] : List (Fin 5 × Fin 5)) by decide,
    show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
  ring

lemma Xt_K32 (hh : Good h) : Xt h K32 = (12 / 1 : ℝ) * Phi h PPK + (6 / 1 : ℝ) * Phi h PKK + (1 / 2 : ℝ) * Phi h K42 := by
  have h0 : Phi h ((0, 2) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 2, 3, 4, 5] (by decide) (by decide)
  have h1 : Phi h ((0, 3) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 3, 2, 4, 5] (by decide) (by decide)
  have h2 : Phi h ((0, 4) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 4, 5, 2, 3] (by decide) (by decide)
  have h3 : Phi h ((0, 5) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 5, 4, 2, 3] (by decide) (by decide)
  have h4 : Phi h ((1, 2) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
  have h5 : Phi h ((1, 3) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 3, 2, 4, 5] (by decide) (by decide)
  have h6 : Phi h ((1, 4) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 4, 5, 2, 3] (by decide) (by decide)
  have h7 : Phi h ((1, 5) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 5, 4, 2, 3] (by decide) (by decide)
  have h8 : Phi h ((2, 0) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 2, 3, 4, 5] (by decide) (by decide)
  have h9 : Phi h ((2, 1) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
  have h10 : Phi h ((2, 4) :: K32) = Phi h PPK := Phi_perm h PPK _ ![3, 2, 4, 5, 0, 1] (by decide) (by decide)
  have h11 : Phi h ((2, 5) :: K32) = Phi h PPK := Phi_perm h PPK _ ![3, 2, 5, 4, 0, 1] (by decide) (by decide)
  have h12 : Phi h ((3, 0) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 3, 2, 4, 5] (by decide) (by decide)
  have h13 : Phi h ((3, 1) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 3, 2, 4, 5] (by decide) (by decide)
  have h14 : Phi h ((3, 4) :: K32) = Phi h PPK := Phi_perm h PPK _ ![2, 3, 4, 5, 0, 1] (by decide) (by decide)
  have h15 : Phi h ((3, 5) :: K32) = Phi h PPK := Phi_perm h PPK _ ![2, 3, 5, 4, 0, 1] (by decide) (by decide)
  have h16 : Phi h ((4, 0) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 4, 5, 2, 3] (by decide) (by decide)
  have h17 : Phi h ((4, 1) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 4, 5, 2, 3] (by decide) (by decide)
  have h18 : Phi h ((4, 2) :: K32) = Phi h PPK := Phi_perm h PPK _ ![3, 2, 4, 5, 0, 1] (by decide) (by decide)
  have h19 : Phi h ((4, 3) :: K32) = Phi h PPK := Phi_perm h PPK _ ![2, 3, 4, 5, 0, 1] (by decide) (by decide)
  have h20 : Phi h ((5, 0) :: K32) = Phi h PPK := Phi_perm h PPK _ ![1, 0, 5, 4, 2, 3] (by decide) (by decide)
  have h21 : Phi h ((5, 1) :: K32) = Phi h PPK := Phi_perm h PPK _ ![0, 1, 5, 4, 2, 3] (by decide) (by decide)
  have h22 : Phi h ((5, 2) :: K32) = Phi h PPK := Phi_perm h PPK _ ![3, 2, 5, 4, 0, 1] (by decide) (by decide)
  have h23 : Phi h ((5, 3) :: K32) = Phi h PPK := Phi_perm h PPK _ ![2, 3, 5, 4, 0, 1] (by decide) (by decide)
  have h24 : Phi h (pend 0 K32) = Phi h PKK := Phi_perm h PKK _ ![1, 0, 6, 2, 3, 4, 5] (by decide) (by decide)
  have h25 : Phi h (pend 1 K32) = Phi h PKK := Phi_perm h PKK _ ![0, 1, 6, 2, 3, 4, 5] (by decide) (by decide)
  have h26 : Phi h (pend 2 K32) = Phi h PKK := Phi_perm h PKK _ ![3, 2, 6, 0, 1, 4, 5] (by decide) (by decide)
  have h27 : Phi h (pend 3 K32) = Phi h PKK := Phi_perm h PKK _ ![2, 3, 6, 0, 1, 4, 5] (by decide) (by decide)
  have h28 : Phi h (pend 4 K32) = Phi h PKK := Phi_perm h PKK _ ![5, 4, 6, 0, 1, 2, 3] (by decide) (by decide)
  have h29 : Phi h (pend 5 K32) = Phi h PKK := Phi_perm h PKK _ ![4, 5, 6, 0, 1, 2, 3] (by decide) (by decide)
  have h30 : Phi h (disj K32) = Phi h K42 := Phi_perm h K42 _ ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
  rw [Xt_list, show frl K32 = ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 4), (2, 5), (3, 0), (3, 1), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3)] : List (Fin 6 × Fin 6)) by decide,
    show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]
  ring

lemma rep1 (hh : Good h) : Aset N h 1 = (1 / 2 : ℝ) * Phi h K2 := by
  have e := Aset_succ h 0
  have e0 : ∀ g : Finset (Sym2 (Fin N)) → ℝ, Aset N g 0 = Phi g E0 := by
    intro g
    have : emb N 0 = {Fin.elim0} := by
      ext x
      simp only [mem_emb, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ a => a.elim0⟩
    unfold Aset Phi
    rw [powersetCard_zero, sum_singleton, this, sum_singleton]
    rfl
  rw [e0, Phi_ext, Xt_E0 hh, Nat.cast_zero, zero_add, one_mul] at e
  exact e

lemma rep2 (hh : Good h) : Aset N h 2 = (1 / 2 : ℝ) * Phi h P2 + (1 / 8 : ℝ) * Phi h K22 := by
  have e := Aset_succ h 1
  rw [rep1 hh.step, Phi_ext h K2, Xt_K2 hh] at e
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at e
  linarith

lemma rep3 (hh : Good h) : Aset N h 3 = (1 / 6 : ℝ) * Phi h C3 + (1 / 2 : ℝ) * Phi h P3 + (1 / 4 : ℝ) * Phi h PK + (1 / 48 : ℝ) * Phi h K32 := by
  have e := Aset_succ h 2
  rw [rep2 hh.step, Phi_ext h P2, Phi_ext h K22, Xt_P2 hh, Xt_K22 hh] at e
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at e
  linarith

lemma rep4 (hh : Good h) : Aset N h 4 = (1 / 12 : ℝ) * Phi h CK + (1 / 8 : ℝ) * Phi h C4 + (1 / 2 : ℝ) * Phi h P4 + (1 / 4 : ℝ) * Phi h PPK + (1 / 8 : ℝ) * Phi h PP + (1 / 16 : ℝ) * Phi h PKK + (1 / 384 : ℝ) * Phi h K42 := by
  have e := Aset_succ h 3
  rw [rep3 hh.step, Phi_ext h C3, Phi_ext h P3, Phi_ext h PK, Phi_ext h K32, Xt_C3 hh, Xt_P3 hh, Xt_PK hh, Xt_K32 hh] at e
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at e
  linarith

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

lemma valM0 (Y : Weight (Fin N)) : pt Y.y ([(0, 1)] : List (Fin 2 × Fin 2)) = 
-(0) :=
by
  rw [pt_perm Y (pend 0 ([] : List (Fin 1 × Fin 1))) ([(0, 1)] : List (Fin 2 × Fin 2)) ![0, 1] (by decide) (by decide),
    pt_leaf_list Y 0 ([] : List (Fin 1 × Fin 1)),
    show ((List.finRange 1).filter fun w => decide (w ≠ (0 : Fin 1))) = [] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  try ring

lemma valM2 (Y : Weight (Fin N)) : pt Y.y ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2)) = 
qD Y :=
by
  rw [pt_perm Y ([(0, 1), (0, 1)] : List (Fin 2 × Fin 2)) ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2)) ![0, 1] (by decide) (by decide)]
  exact pt_double Y

lemma valM1 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) = 
-(pt Y.y ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2))) :=
by
  rw [pt_perm Y (pend 1 ([(0, 1)] : List (Fin 2 × Fin 2))) ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) ![0, 1, 2] (by decide) (by decide),
    pt_leaf_list Y 1 ([(0, 1)] : List (Fin 2 × Fin 2)),
    show ((List.finRange 2).filter fun w => decide (w ≠ (1 : Fin 2))) = [0] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((1, 0) :: ([(0, 1)] : List (Fin 2 × Fin 2))) = pt Y.y ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2)) from
    pt_perm Y ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2)) _ ![0, 1] (by decide) (by decide)]
  try ring

lemma valM3 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) + pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 2 ([(0, 1)] : List (Fin 3 × Fin 3))) ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide),
    pt_leaf_list Y 2 ([(0, 1)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (2 : Fin 3))) = [0, 1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((2, 0) :: ([(0, 1)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![1, 0, 2] (by decide) (by decide)]
  rw [show pt Y.y ((2, 1) :: ([(0, 1)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  try ring

lemma valM4 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) = 
pt Y.y C3 :=
by
  rw [pt_perm Y ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) ![0, 1, 2] (by decide) (by decide)]
  rfl

lemma valM7 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 0), (0, 1)] : List (Fin 2 × Fin 2)) = 
(Y.a - 1) * qD Y :=
by
  rw [pt_perm Y ([(0, 1), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) ([(0, 1), (1, 0), (0, 1)] : List (Fin 2 × Fin 2)) ![0, 1] (by decide) (by decide)]
  exact pt_triple Y

lemma valM6 (Y : Weight (Fin N)) : pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) = 
-(pt Y.y ([(0, 1), (1, 0), (0, 1)] : List (Fin 2 × Fin 2))) :=
by
  rw [pt_perm Y (pend 0 ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2))) ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) ![1, 2, 0] (by decide) (by decide),
    pt_leaf_list Y 0 ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2)),
    show ((List.finRange 2).filter fun w => decide (w ≠ (0 : Fin 2))) = [1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((0, 1) :: ([(1, 0), (0, 1)] : List (Fin 2 × Fin 2))) = pt Y.y ([(0, 1), (1, 0), (0, 1)] : List (Fin 2 × Fin 2)) from
    pt_perm Y ([(0, 1), (1, 0), (0, 1)] : List (Fin 2 × Fin 2)) _ ![0, 1] (by decide) (by decide)]
  try ring

lemma valM5 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) + pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 2 ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide),
    pt_leaf_list Y 2 ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (2 : Fin 3))) = [0, 1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((2, 0) :: ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  rw [show pt Y.y ((2, 1) :: ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  try ring

lemma valM9 (Y : Weight (Fin N)) : pt Y.y ([(3, 1), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) + pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 1 ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) ([(3, 1), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide),
    pt_leaf_list Y 1 ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (1 : Fin 3))) = [0, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((1, 0) :: ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![2, 1, 0] (by decide) (by decide)]
  rw [show pt Y.y ((1, 2) :: ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  try ring

lemma valM8 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) = 
-(pt Y.y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 1), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) + pt Y.y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) :=
by
  rw [pt_perm Y (pend 3 ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4))) ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) ![0, 1, 2, 3, 4] (by decide) (by decide),
    pt_leaf_list Y 3 ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4)),
    show ((List.finRange 4).filter fun w => decide (w ≠ (3 : Fin 4))) = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((3, 0) :: ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4))) = pt Y.y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![2, 1, 0, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 1) :: ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 1), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 1), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 2) :: ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4))) = pt Y.y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  try ring

lemma valM10 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) = 
-(pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) :=
by
  rw [pt_perm Y (pend 4 ([(0, 1), (2, 3)] : List (Fin 5 × Fin 5))) ([(0, 1), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) ![0, 1, 2, 3, 4, 5] (by decide) (by decide),
    pt_leaf_list Y 4 ([(0, 1), (2, 3)] : List (Fin 5 × Fin 5)),
    show ((List.finRange 5).filter fun w => decide (w ≠ (4 : Fin 5))) = [0, 1, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((4, 0) :: ([(0, 1), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![1, 0, 4, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((4, 1) :: ([(0, 1), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![0, 1, 4, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((4, 2) :: ([(0, 1), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![3, 2, 4, 0, 1] (by decide) (by decide)]
  rw [show pt Y.y ((4, 3) :: ([(0, 1), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![2, 3, 4, 0, 1] (by decide) (by decide)]
  try ring

lemma valM11 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4)) = 
pt Y.y C4 :=
by
  rw [pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4)) ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide)]
  rfl

lemma valM14 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) = 
(Y.a - 1) * pt Y.y C3 + Y.a * pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) :=
by
  rw [pt_perm Y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) ![0, 1, 2] (by decide) (by decide)]
  rw [pt_tridouble Y,
    pt_perm Y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) ([(1, 2), (2, 0)] : List (Fin 3 × Fin 3)) ![0, 2, 1] (by decide) (by decide)]
  rfl

lemma valM13 (Y : Weight (Fin N)) : pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) + pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 0 ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))) ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide),
    pt_leaf_list Y 0 ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (0 : Fin 3))) = [1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((0, 1) :: ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  rw [show pt Y.y ((0, 2) :: ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) _ ![0, 2, 1] (by decide) (by decide)]
  try ring

lemma valM12 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (2, 0), (3, 4)] : List (Fin 5 × Fin 5)) = 
-(pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4))) :=
by
  rw [pt_perm Y (pend 3 ([(0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4))) ([(0, 1), (1, 2), (2, 0), (3, 4)] : List (Fin 5 × Fin 5)) ![0, 1, 2, 3, 4] (by decide) (by decide),
    pt_leaf_list Y 3 ([(0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)),
    show ((List.finRange 4).filter fun w => decide (w ≠ (3 : Fin 4))) = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((3, 0) :: ([(0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 1) :: ([(0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) _ ![1, 0, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 2) :: ([(0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) _ ![2, 0, 1, 3] (by decide) (by decide)]
  try ring

lemma valM17 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) = 
(((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y :=
by
  rw [pt_perm Y ([(0, 1), (0, 1), (1, 2), (1, 2)] : List (Fin 3 × Fin 3)) ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) ![0, 1, 2] (by decide) (by decide)]
  exact pt_dpath Y

lemma valM16 (Y : Weight (Fin N)) : pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) + pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 0 ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) ![1, 2, 3, 0] (by decide) (by decide),
    pt_leaf_list Y 0 ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (0 : Fin 3))) = [1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((0, 1) :: ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  rw [show pt Y.y ((0, 2) :: ([(2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) _ ![1, 2, 0] (by decide) (by decide)]
  try ring

lemma valM15 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) = 
-(pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) :=
by
  rw [pt_perm Y (pend 3 ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) ![0, 1, 2, 3, 4] (by decide) (by decide),
    pt_leaf_list Y 3 ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)),
    show ((List.finRange 4).filter fun w => decide (w ≠ (3 : Fin 4))) = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((3, 0) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 1) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) _ ![1, 2, 3, 0] (by decide) (by decide)]
  rw [show pt Y.y ((3, 2) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  try ring

lemma valM22 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) = 
(Y.a ^ 2 - Y.a + 1) * qD Y :=
by
  rw [pt_perm Y ([(0, 1), (0, 1), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) ([(0, 1), (1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) ![0, 1] (by decide) (by decide)]
  exact pt_quad Y

lemma valM21 (Y : Weight (Fin N)) : pt Y.y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) = 
-(pt Y.y ([(0, 1), (1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2))) :=
by
  rw [pt_perm Y (pend 0 ([(1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2))) ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) ![1, 2, 0] (by decide) (by decide),
    pt_leaf_list Y 0 ([(1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)),
    show ((List.finRange 2).filter fun w => decide (w ≠ (0 : Fin 2))) = [1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((0, 1) :: ([(1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2))) = pt Y.y ([(0, 1), (1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) from
    pt_perm Y ([(0, 1), (1, 0), (0, 1), (0, 1)] : List (Fin 2 × Fin 2)) _ ![0, 1] (by decide) (by decide)]
  try ring

lemma valM20 (Y : Weight (Fin N)) : pt Y.y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) + pt Y.y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 2 ([(1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide),
    pt_leaf_list Y 2 ([(1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (2 : Fin 3))) = [0, 1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((2, 0) :: ([(1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)) _ ![1, 2, 0] (by decide) (by decide)]
  rw [show pt Y.y ((2, 1) :: ([(1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  try ring

lemma valM19 (Y : Weight (Fin N)) : pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) = 
-(pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) + pt Y.y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4))) :=
by
  rw [pt_perm Y (pend 1 ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) ![0, 1, 2, 3, 4] (by decide) (by decide),
    pt_leaf_list Y 1 ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)),
    show ((List.finRange 4).filter fun w => decide (w ≠ (1 : Fin 4))) = [0, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((1, 0) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![3, 2, 1, 0] (by decide) (by decide)]
  rw [show pt Y.y ((1, 2) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((1, 3) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 0), (0, 1), (1, 2), (2, 0)] : List (Fin 4 × Fin 4)) _ ![1, 2, 3, 0] (by decide) (by decide)]
  try ring

lemma valM18 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) = 
-(pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) + pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) + pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5))) :=
by
  rw [pt_perm Y (pend 4 ([(0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5))) ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) ![0, 1, 2, 3, 4, 5] (by decide) (by decide),
    pt_leaf_list Y 4 ([(0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)),
    show ((List.finRange 5).filter fun w => decide (w ≠ (4 : Fin 5))) = [0, 1, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((4, 0) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) _ ![3, 2, 1, 0, 4] (by decide) (by decide)]
  rw [show pt Y.y ((4, 1) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) _ ![0, 1, 2, 3, 4] (by decide) (by decide)]
  rw [show pt Y.y ((4, 2) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) _ ![3, 2, 1, 0, 4] (by decide) (by decide)]
  rw [show pt Y.y ((4, 3) :: ([(0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) _ ![0, 1, 2, 3, 4] (by decide) (by decide)]
  try ring

lemma valM25 (Y : Weight (Fin N)) : pt Y.y ([(1, 0), (3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4)) = 
qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y) :=
by
  rw [pt_perm Y ([(0, 1), (0, 1), (2, 3), (2, 3)] : List (Fin 4 × Fin 4)) ([(1, 0), (3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide)]
  exact pt_dd Y

lemma valM24 (Y : Weight (Fin N)) : pt Y.y ([(4, 3), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) = 
-(pt Y.y ([(1, 0), (3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) :=
by
  rw [pt_perm Y (pend 1 ([(3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4))) ([(4, 3), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) ![0, 1, 3, 4, 2] (by decide) (by decide),
    pt_leaf_list Y 1 ([(3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4)),
    show ((List.finRange 4).filter fun w => decide (w ≠ (1 : Fin 4))) = [0, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((1, 0) :: ([(3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(1, 0), (3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(1, 0), (3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((1, 2) :: ([(3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((1, 3) :: ([(3, 2), (0, 1), (2, 3)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![0, 1, 3, 2] (by decide) (by decide)]
  try ring

lemma valM23 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) = 
-(pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) + pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(4, 3), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) :=
by
  rw [pt_perm Y (pend 4 ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) ![0, 1, 2, 3, 4, 5] (by decide) (by decide),
    pt_leaf_list Y 4 ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)),
    show ((List.finRange 5).filter fun w => decide (w ≠ (4 : Fin 5))) = [0, 1, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((4, 0) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) _ ![2, 1, 0, 4, 3] (by decide) (by decide)]
  rw [show pt Y.y ((4, 1) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) _ ![0, 1, 4, 3, 2] (by decide) (by decide)]
  rw [show pt Y.y ((4, 2) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) _ ![0, 1, 2, 4, 3] (by decide) (by decide)]
  rw [show pt Y.y ((4, 3) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(4, 3), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(4, 3), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![0, 1, 2, 3, 4] (by decide) (by decide)]
  try ring

lemma valM29 (Y : Weight (Fin N)) : pt Y.y ([(3, 1), (1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) = 
-(pt Y.y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) + pt Y.y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) :=
by
  rw [pt_perm Y (pend 1 ([(1, 0), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) ([(3, 1), (1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) ![0, 1, 2, 3] (by decide) (by decide),
    pt_leaf_list Y 1 ([(1, 0), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)),
    show ((List.finRange 3).filter fun w => decide (w ≠ (1 : Fin 3))) = [0, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((1, 0) :: ([(1, 0), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(2, 1), (1, 2), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![2, 1, 0] (by decide) (by decide)]
  rw [show pt Y.y ((1, 2) :: ([(1, 0), (0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = pt Y.y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) from
    pt_perm Y ([(0, 1), (2, 1), (0, 1), (1, 2)] : List (Fin 3 × Fin 3)) _ ![0, 1, 2] (by decide) (by decide)]
  try ring

lemma valM28 (Y : Weight (Fin N)) : pt Y.y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) = 
-(pt Y.y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 1), (1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) + pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4))) :=
by
  rw [pt_perm Y (pend 3 ([(1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4))) ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) ![0, 1, 2, 3, 4] (by decide) (by decide),
    pt_leaf_list Y 3 ([(1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)),
    show ((List.finRange 4).filter fun w => decide (w ≠ (3 : Fin 4))) = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((3, 0) :: ([(1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4))) = pt Y.y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(1, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![2, 1, 0, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 1) :: ([(1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 1), (1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 1), (1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4)) _ ![0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((3, 2) :: ([(1, 0), (0, 1), (1, 2)] : List (Fin 4 × Fin 4))) = pt Y.y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) from
    pt_perm Y ([(3, 2), (0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) _ ![3, 2, 1, 0] (by decide) (by decide)]
  try ring

lemma valM27 (Y : Weight (Fin N)) : pt Y.y ([(5, 1), (0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6)) = 
-(pt Y.y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) + pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) + pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5))) :=
by
  rw [pt_perm Y (pend 1 ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) ([(5, 1), (0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6)) ![0, 1, 2, 3, 4, 5] (by decide) (by decide),
    pt_leaf_list Y 1 ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)),
    show ((List.finRange 5).filter fun w => decide (w ≠ (1 : Fin 5))) = [0, 2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((1, 0) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![0, 1, 2, 3, 4] (by decide) (by decide)]
  rw [show pt Y.y ((1, 2) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(1, 0), (0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) _ ![2, 1, 0, 3, 4] (by decide) (by decide)]
  rw [show pt Y.y ((1, 3) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) _ ![0, 1, 3, 4, 2] (by decide) (by decide)]
  rw [show pt Y.y ((1, 4) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5))) = pt Y.y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) from
    pt_perm Y ([(4, 1), (0, 1), (1, 2), (2, 3)] : List (Fin 5 × Fin 5)) _ ![0, 1, 4, 3, 2] (by decide) (by decide)]
  try ring

lemma valM26 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) = 
-(pt Y.y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) + pt Y.y ([(5, 1), (0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6)) + pt Y.y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6))) :=
by
  rw [pt_perm Y (pend 5 ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6))) ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide),
    pt_leaf_list Y 5 ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6)),
    show ((List.finRange 6).filter fun w => decide (w ≠ (5 : Fin 6))) = [0, 1, 2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((5, 0) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) _ ![2, 1, 0, 5, 3, 4] (by decide) (by decide)]
  rw [show pt Y.y ((5, 1) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6))) = pt Y.y ([(5, 1), (0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6)) from
    pt_perm Y ([(5, 1), (0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6)) _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)]
  rw [show pt Y.y ((5, 2) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6))) = pt Y.y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) from
    pt_perm Y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) _ ![0, 1, 2, 5, 3, 4] (by decide) (by decide)]
  rw [show pt Y.y ((5, 3) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) _ ![0, 1, 2, 4, 3, 5] (by decide) (by decide)]
  rw [show pt Y.y ((5, 4) :: ([(0, 1), (1, 2), (3, 4)] : List (Fin 6 × Fin 6))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) _ ![0, 1, 2, 3, 4, 5] (by decide) (by decide)]
  try ring

lemma valM30 (Y : Weight (Fin N)) : pt Y.y ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) = 
-(pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) + pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7))) :=
by
  rw [pt_perm Y (pend 6 ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide),
    pt_leaf_list Y 6 ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7)),
    show ((List.finRange 7).filter fun w => decide (w ≠ (6 : Fin 7))) = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show pt Y.y ((6, 0) :: ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) _ ![1, 0, 6, 2, 3, 4, 5] (by decide) (by decide)]
  rw [show pt Y.y ((6, 1) :: ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) _ ![0, 1, 6, 2, 3, 4, 5] (by decide) (by decide)]
  rw [show pt Y.y ((6, 2) :: ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) _ ![3, 2, 6, 0, 1, 4, 5] (by decide) (by decide)]
  rw [show pt Y.y ((6, 3) :: ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) _ ![2, 3, 6, 0, 1, 4, 5] (by decide) (by decide)]
  rw [show pt Y.y ((6, 4) :: ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) _ ![5, 4, 6, 0, 1, 2, 3] (by decide) (by decide)]
  rw [show pt Y.y ((6, 5) :: ([(0, 1), (2, 3), (4, 5)] : List (Fin 7 × Fin 7))) = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) from
    pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) _ ![4, 5, 6, 0, 1, 2, 3] (by decide) (by decide)]
  try ring

lemma pt_K2 (Y : Weight (Fin N)) : pt Y.y K2 = pt Y.y ([(0, 1)] : List (Fin 2 × Fin 2)) :=
  pt_perm Y ([(0, 1)] : List (Fin 2 × Fin 2)) K2 ![0, 1] (by decide) (by decide)

lemma pt_P2 (Y : Weight (Fin N)) : pt Y.y P2 = pt Y.y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) :=
  pt_perm Y ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) P2 ![0, 1, 2] (by decide) (by decide)

lemma pt_K22 (Y : Weight (Fin N)) : pt Y.y K22 = pt Y.y ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) :=
  pt_perm Y ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) K22 ![0, 1, 2, 3] (by decide) (by decide)

lemma pt_P3 (Y : Weight (Fin N)) : pt Y.y P3 = pt Y.y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) :=
  pt_perm Y ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) P3 ![0, 1, 2, 3] (by decide) (by decide)

lemma pt_PK (Y : Weight (Fin N)) : pt Y.y PK = pt Y.y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) :=
  pt_perm Y ([(0, 1), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)) PK ![0, 1, 2, 3, 4] (by decide) (by decide)

lemma pt_K32 (Y : Weight (Fin N)) : pt Y.y K32 = pt Y.y ([(0, 1), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) :=
  pt_perm Y ([(0, 1), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) K32 ![0, 1, 2, 3, 4, 5] (by decide) (by decide)

lemma pt_CK (Y : Weight (Fin N)) : pt Y.y CK = pt Y.y ([(0, 1), (1, 2), (2, 0), (3, 4)] : List (Fin 5 × Fin 5)) :=
  pt_perm Y ([(0, 1), (1, 2), (2, 0), (3, 4)] : List (Fin 5 × Fin 5)) CK ![0, 1, 2, 3, 4] (by decide) (by decide)

lemma pt_P4 (Y : Weight (Fin N)) : pt Y.y P4 = pt Y.y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) :=
  pt_perm Y ([(0, 1), (1, 2), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)) P4 ![0, 1, 2, 3, 4] (by decide) (by decide)

lemma pt_PPK (Y : Weight (Fin N)) : pt Y.y PPK = pt Y.y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) :=
  pt_perm Y ([(0, 1), (1, 2), (2, 3), (4, 5)] : List (Fin 6 × Fin 6)) PPK ![0, 1, 2, 3, 4, 5] (by decide) (by decide)

lemma pt_PP (Y : Weight (Fin N)) : pt Y.y PP = pt Y.y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) :=
  pt_perm Y ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) PP ![0, 1, 2, 3, 4, 5] (by decide) (by decide)

lemma pt_PKK (Y : Weight (Fin N)) : pt Y.y PKK = pt Y.y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) :=
  pt_perm Y ([(0, 1), (1, 2), (3, 4), (5, 6)] : List (Fin 7 × Fin 7)) PKK ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)

lemma pt_K42 (Y : Weight (Fin N)) : pt Y.y K42 = pt Y.y ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) :=
  pt_perm Y ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) K42 ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)

-- The values of the named patterns, in terms of qD, the triangles and the 4-cycles.
set_option maxHeartbeats 2000000 in
lemma full_K2 (Y : Weight (Fin N)) : pt Y.y K2 = -(0) := by
  rw [pt_K2 Y]
  try simp only [valM0 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_P2 (Y : Weight (Fin N)) : pt Y.y P2 = -((qD Y)) := by
  rw [pt_P2 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_K22 (Y : Weight (Fin N)) : pt Y.y K22 = -((-((qD Y))) + (-((qD Y)))) := by
  rw [pt_K22 Y]
  try simp only [valM3 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_P3 (Y : Weight (Fin N)) : pt Y.y P3 = -((pt Y.y C3) + (-(((Y.a - 1) * qD Y)))) := by
  rw [pt_P3 Y]
  try simp only [valM5 Y]
  try simp only [valM6 Y]
  try simp only [valM7 Y]
  try simp only [valM4 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_PK (Y : Weight (Fin N)) : pt Y.y PK = -((-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))) + (-((-(((Y.a - 1) * qD Y))) + (-(((Y.a - 1) * qD Y))))) + (-((pt Y.y C3) + (-(((Y.a - 1) * qD Y)))))) := by
  rw [pt_PK Y]
  try simp only [valM8 Y]
  try simp only [valM9 Y]
  try simp only [valM5 Y]
  try simp only [valM6 Y]
  try simp only [valM7 Y]
  try simp only [valM4 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_K32 (Y : Weight (Fin N)) : pt Y.y K32 = -((-((-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))) + (-((-(((Y.a - 1) * qD Y))) + (-(((Y.a - 1) * qD Y))))) + (-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))))) + (-((-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))) + (-((-(((Y.a - 1) * qD Y))) + (-(((Y.a - 1) * qD Y))))) + (-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))))) + (-((-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))) + (-((-(((Y.a - 1) * qD Y))) + (-(((Y.a - 1) * qD Y))))) + (-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))))) + (-((-((pt Y.y C3) + (-(((Y.a - 1) * qD Y))))) + (-((-(((Y.a - 1) * qD Y))) + (-(((Y.a - 1) * qD Y))))) + (-((pt Y.y C3) + (-(((Y.a - 1) * qD Y)))))))) := by
  rw [pt_K32 Y]
  try simp only [valM10 Y]
  try simp only [valM8 Y]
  try simp only [valM9 Y]
  try simp only [valM5 Y]
  try simp only [valM6 Y]
  try simp only [valM7 Y]
  try simp only [valM4 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_CK (Y : Weight (Fin N)) : pt Y.y CK = -((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y))))))) := by
  rw [pt_CK Y]
  try simp only [valM12 Y]
  try simp only [valM13 Y]
  try simp only [valM14 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_P4 (Y : Weight (Fin N)) : pt Y.y P4 = -((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y))))))) := by
  rw [pt_P4 Y]
  try simp only [valM15 Y]
  try simp only [valM16 Y]
  try simp only [valM17 Y]
  try simp only [valM13 Y]
  try simp only [valM14 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try simp only [valM11 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_PPK (Y : Weight (Fin N)) : pt Y.y PPK = -((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y))))))))) := by
  rw [pt_PPK Y]
  try simp only [valM18 Y]
  try simp only [valM19 Y]
  try simp only [valM20 Y]
  try simp only [valM21 Y]
  try simp only [valM22 Y]
  try simp only [valM15 Y]
  try simp only [valM16 Y]
  try simp only [valM17 Y]
  try simp only [valM13 Y]
  try simp only [valM14 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try simp only [valM11 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_PP (Y : Weight (Fin N)) : pt Y.y PP = -((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y))))))))) := by
  rw [pt_PP Y]
  try simp only [valM23 Y]
  try simp only [valM24 Y]
  try simp only [valM25 Y]
  try simp only [valM19 Y]
  try simp only [valM20 Y]
  try simp only [valM21 Y]
  try simp only [valM22 Y]
  try simp only [valM15 Y]
  try simp only [valM16 Y]
  try simp only [valM17 Y]
  try simp only [valM13 Y]
  try simp only [valM14 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try simp only [valM11 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_PKK (Y : Weight (Fin N)) : pt Y.y PKK = -((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y))))))))))) := by
  rw [pt_PKK Y]
  try simp only [valM26 Y]
  try simp only [valM27 Y]
  try simp only [valM28 Y]
  try simp only [valM29 Y]
  try simp only [valM23 Y]
  try simp only [valM24 Y]
  try simp only [valM25 Y]
  try simp only [valM18 Y]
  try simp only [valM19 Y]
  try simp only [valM20 Y]
  try simp only [valM21 Y]
  try simp only [valM22 Y]
  try simp only [valM15 Y]
  try simp only [valM16 Y]
  try simp only [valM17 Y]
  try simp only [valM13 Y]
  try simp only [valM14 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try simp only [valM11 Y]
  try ring

set_option maxHeartbeats 2000000 in
lemma full_K42 (Y : Weight (Fin N)) : pt Y.y K42 = -((-((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))))) + (-((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))))) + (-((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))))) + (-((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))))) + (-((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))))) + (-((-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-((-(((Y.a ^ 2 - Y.a + 1) * qD Y))) + ((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))))) + (-((-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + (-(((Y.a ^ 2 - Y.a + 1) * qD Y))))) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((pt Y.y C4) + (-(((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))))) + (-((qD Y ^ 2 - 4 * ((((N : ℝ) - 1) * Y.a) * qD Y) + 2 * ((Y.a ^ 2 - Y.a + 1) * qD Y)) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y)))))) + (-(((((N : ℝ) - 1) * Y.a) * qD Y - (Y.a ^ 2 - Y.a + 1) * qD Y) + ((Y.a - 1) * pt Y.y C3 + Y.a * (-((qD Y))))))))))))) := by
  rw [pt_K42 Y]
  try simp only [valM30 Y]
  try simp only [valM26 Y]
  try simp only [valM27 Y]
  try simp only [valM28 Y]
  try simp only [valM29 Y]
  try simp only [valM23 Y]
  try simp only [valM24 Y]
  try simp only [valM25 Y]
  try simp only [valM18 Y]
  try simp only [valM19 Y]
  try simp only [valM20 Y]
  try simp only [valM21 Y]
  try simp only [valM22 Y]
  try simp only [valM15 Y]
  try simp only [valM16 Y]
  try simp only [valM17 Y]
  try simp only [valM13 Y]
  try simp only [valM14 Y]
  try simp only [valM1 Y]
  try simp only [valM2 Y]
  try simp only [valM11 Y]
  try ring

end

end TwoFactorizations.Dense
