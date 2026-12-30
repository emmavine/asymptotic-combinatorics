module

public import ArcMarginals.Realization.Reduction.Compose

@[expose] public section

/-!
# The blocks of an admissible matrix, and small facts on laws
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Reduction

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r] {cls : V → ZMod r}
  {W : V → V → ℝ} {a B D : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- The block `V_i × V_j`. -/
def Bl (cls : V → ZMod r) (W : V → V → ℝ) (i j : ZMod r) (x : Cl cls i) (y : Cl cls j) : ℝ := W x.1 y.1

lemma sum_cl (i : ZMod r) (F : V → ℝ) : ∑ u : Cl cls i, F u.1 = ∑ x ∈ classOf cls i, F x :=
  (sum_subtype (classOf cls i) (fun x => by simp [classOf]) F).symm

lemma sum_cl_supp (i : ZMod r) (F : V → ℝ) (h : ∀ x, F x ≠ 0 → cls x = i) :
    ∑ u : Cl cls i, F u.1 = ∑ x, F x := by
  rw [sum_cl]
  exact sum_subset (subset_univ _) fun x _ hx => by
    by_contra c
    exact hx (mem_filter.2 ⟨mem_univ _, h x c⟩)

variable (hW : Admissible a B D nn n W r cls)
include hW

lemma card_cl (i j : ZMod r) : Fintype.card (Cl cls i) = Fintype.card (Cl cls j) := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact hW.card_eq i j

lemma card_total (i : ZMod r) : Fintype.card V = r * Fintype.card (Cl cls i) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv cls), Fintype.card_sigma,
    sum_congr rfl fun j _ => card_cl hW j i, sum_const, card_univ, ZMod.card, smul_eq_mul]

lemma entry_le (hnn : nn 0 ≤ n) (x y : V) : W x y ≤ (n : ℝ) ^ (-a) := by
  have h := hW.localNorm 0 hnn {x} {y} (by simp) (by simp) (fun _ => 1) (fun _ => 1)
  simp only [sum_singleton, mul_one, one_pow] at h
  exact (sq_le_sq₀ (hW.bisto.nonneg x y) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).1 h

lemma bl_bisto (i j : ZMod r) (hij : j = i + 1) : Bistochastic₂ (Bl cls W i j) where
  nonneg _ _ := hW.bisto.nonneg _ _
  row x := by
    refine (sum_cl_supp j (fun y => W x.1 y) fun y hy => ?_).trans (hW.bisto.row x.1)
    rw [hW.step _ _ hy, x.2, hij]
  col y := by
    refine (sum_cl_supp i (fun x => W x y.1) fun x hx => ?_).trans (hW.bisto.col y.1)
    have h := hW.step _ _ hx
    rw [y.2, hij] at h
    exact (add_right_cancel h).symm

lemma bl_data (hn : 1 ≤ n) (i j : ZMod r) (hij : j = i + 1) : SectorData a B D 1 nn n (Bl cls W i j) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have deg : ∀ F : V → ℝ, (∀ z, F z ≠ 0 → (n : ℝ) ^ (-D) ≤ F z) → (∀ z, 0 ≤ F z) → ∑ z, F z = 1 →
      ((univ.filter fun z => F z ≠ 0).card : ℝ) ≤ (n : ℝ) ^ D := by
    intro F h1 h0 hs
    have h2 : ((univ.filter fun z => F z ≠ 0).card : ℝ) * (n : ℝ) ^ (-D) ≤ 1 := by
      rw [← nsmul_eq_mul, ← hs]
      refine le_trans (card_nsmul_le_sum _ _ _ fun z hz => h1 z (mem_filter.1 hz).2) ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => h0 z
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn0 _)] at h2
    exact h2
  refine
    { bisto := bl_bisto hW i j hij
      dispersed := { row_deg := fun x => ?_, col_deg := fun y => ?_, localNorm := fun C hC S T hS hT => ?_ }
      gap := ?_
      size := ?_ }
  · refine le_trans ?_ (deg (fun y => W x.1 y) (hW.floor _) (hW.bisto.nonneg _) (hW.bisto.row _))
    refine Nat.cast_le.2 (card_le_card_of_injOn (s := univ.filter fun y : Cl cls j => Bl cls W i j x y ≠ 0)
      (t := univ.filter fun y => W x.1 y ≠ 0) (fun y => y.1) (fun y hy => ?_) Subtype.val_injective.injOn)
    rw [coe_filter] at hy ⊢
    exact ⟨mem_univ _, hy.2⟩
  · refine le_trans ?_ (deg (fun x => W x y.1) (fun x => hW.floor x _) (fun x => hW.bisto.nonneg x _)
      (hW.bisto.col _))
    refine Nat.cast_le.2 (card_le_card_of_injOn (s := univ.filter fun x : Cl cls i => Bl cls W i j x y ≠ 0)
      (t := univ.filter fun x => W x y.1 ≠ 0) (fun x => x.1) (fun x hx => ?_) Subtype.val_injective.injOn)
    rw [coe_filter] at hx ⊢
    exact ⟨mem_univ _, hx.2⟩
  · rw [one_mul]
    intro f g
    set f' : V → ℝ := fun x => if h : cls x = i then f ⟨x, h⟩ else 0 with hf'
    set g' : V → ℝ := fun x => if h : cls x = j then g ⟨x, h⟩ else 0 with hg'
    have ef : ∀ u : Cl cls i, f' u.1 = f u := fun u => by simp only [hf', dif_pos u.2]
    have eg : ∀ u : Cl cls j, g' u.1 = g u := fun u => by simp only [hg', dif_pos u.2]
    have h := hW.localNorm C hC (S.map (Function.Embedding.subtype _)) (T.map (Function.Embedding.subtype _))
      (by rwa [card_map]) (by rwa [card_map]) f' g'
    simp only [sum_map, Function.Embedding.subtype_apply, ef, eg] at h
    exact h
  · intro f g
    set f' : V → ℝ := fun x => if h : cls x = i then f ⟨x, h⟩ else 0 with hf'
    set g' : V → ℝ := fun x => if h : cls x = j then g ⟨x, h⟩ else 0 with hg'
    have ef : ∀ u : Cl cls i, f' u.1 = f u := fun u => by simp only [hf', dif_pos u.2]
    have eg : ∀ u : Cl cls j, g' u.1 = g u := fun u => by simp only [hg', dif_pos u.2]
    obtain ⟨m, hm⟩ := hW.gap i f' g'
    rw [← hij] at hm
    refine ⟨m, ?_⟩
    have e1 : ∑ u : Cl cls i, (f u - m) ^ 2 = ∑ x ∈ classOf cls i, (f' x - m) ^ 2 := by
      rw [← sum_cl]; exact sum_congr rfl fun u _ => by rw [ef]
    have e2 : ∑ u : Cl cls j, (g u - m) ^ 2 = ∑ x ∈ classOf cls j, (g' x - m) ^ 2 := by
      rw [← sum_cl]; exact sum_congr rfl fun u _ => by rw [eg]
    have e3 : ∑ u : Cl cls i, ∑ v : Cl cls j, Bl cls W i j u v * (f u - g v) ^ 2
        = ∑ x ∈ classOf cls i, ∑ y ∈ classOf cls j, W x y * (f' x - g' y) ^ 2 := by
      rw [← sum_cl]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_cl]
      exact sum_congr rfl fun v _ => by rw [ef, eg]; rfl
    rw [e1, e2, e3]
    exact hm
  · rcases Nat.eq_zero_or_pos (Fintype.card (Cl cls i)) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      positivity
    · refine le_trans (Real.log_le_log (by exact_mod_cast h) ?_) hW.size
      exact_mod_cast Fintype.card_subtype_le _

/-- The classes are large. -/
lemma card_large (hn : 3 ≤ n) (ha : 0 < a) (hnn : nn 1 ≤ n) [Nonempty V] (i : ZMod r) :
    n ≤ Fintype.card (Cl cls i) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hm0 : 0 < Fintype.card (Cl cls i) := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rw [card_cl hW i (cls x)]
    exact Fintype.card_pos_iff.2 ⟨⟨x, rfl⟩⟩
  by_contra hlt
  have hle : (Fintype.card (Cl cls i) : ℝ) ≤ (n : ℝ) ^ (1 : ℕ) := by
    rw [pow_one]; exact_mod_cast (by omega : Fintype.card (Cl cls i) ≤ n)
  have hle' : (Fintype.card (Cl cls (i + 1)) : ℝ) ≤ (n : ℝ) ^ (1 : ℕ) := by
    rwa [card_cl hW (i + 1) i]
  have hd := bl_data hW (by omega) i (i + 1) rfl
  have h := hd.dispersed.localNorm 1 hnn univ univ (by rwa [card_univ]) (by rwa [card_univ])
    (fun _ => 1) (fun _ => 1)
  simp only [mul_one, one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul] at h
  have e : ∑ u : Cl cls i, ∑ v : Cl cls (i + 1), Bl cls W i (i + 1) u v = Fintype.card (Cl cls i) := by
    rw [sum_congr rfl fun u _ => hd.bisto.row u, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [e, card_cl hW (i + 1) i] at h
  have m0 : (0 : ℝ) < Fintype.card (Cl cls i) := by exact_mod_cast hm0
  have h1 : ((n : ℝ) ^ (-a)) ^ 2 < 1 := by
    have : (n : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 (by linarith)
    exact pow_lt_one₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) this two_ne_zero
  have h2 := mul_lt_mul_of_pos_right h1 (mul_pos m0 m0)
  nlinarith

end Realization.Reduction
