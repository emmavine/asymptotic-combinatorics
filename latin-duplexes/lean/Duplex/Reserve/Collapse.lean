module

public import Duplex.Reserve.Round
public import Duplex.Weights.Main
public import Duplex.Weights.Reserve

@[expose] public section

/-!
# The phase of finite order, with powers of the order

If the direction of the first domain is close to an additive function on the cells with a hot letter, then a phase with small
values on the first domain is exact at almost all cells with a hot letter, and its lift has a projection which is not zero.
-/

namespace Duplex.Reserve
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Weights Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {η Q ω t : ℝ} {y w : Cell n → ℝ} {ψ : Phase n} {P : Finset (Cell n)} {Λ : ℝ}
  {b : Letter n → ℝ} {J : ℕ}

theorem bound_ref : bound refGap = 70000000 := by
  rw [bound, refGap]
  norm_num

/-- The cells with a hot letter which are not in the domain `warm K w` are not in the first domain. -/
theorem lost_warm {e : Cell n} (h : ¬ Disjoint (latin L e) (hotSet L w)) : e ∉ warm K w ↔ e ∉ K.H := by
  simp [warm, h]

theorem few_of_loss (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q) (hη : 1000 * η ≤ 0.001) {x : ℝ} (hx : x ≤ n ^ᵣ 0.996) :
    10 ^ 32 * x ≤ n := by
  have h1 := hL.absorb (a := 0.996) (b := 1) (C := 10 ^ 32) (le_trans (by norm_num) hQ) (by linarith)
  rw [← hL.self] at h1
  linarith

/-- **Rounding**, in the second case of the choice of the density. -/
theorem exists_phase (hV : K.Valid 0.004) (hH : (#K.Hᶜ : ℝ) ≤ n ^ᵣ 1.65)
    (hloss : ∀ v ∈ K.act, (#{e | v ∈ latin L e ∧ e ∉ K.H} : ℝ) ≤ n ^ᵣ 0.996) (h : Collapse K ω t y ψ P w Λ b)
    (hL : Scales.Large η Q n) (hQ : 10 ^ 40 ≤ Q) (hω : 1000 * η ≤ ω) (hω' : ω ≤ 1 / 10 ^ 4) (hJ1 : 10 ^ 13 * (J : ℝ) ≤ Q)
    (hJ2 : 8 * 12 ^ J ≤ Q) (hJ : 1 ≤ J * (ω / 2 - η)) :
    ∃ (χ : Phase n) (z : Cell n → ℝ), IsLift L K.H χ z ∧ (∀ e ∈ K.H, |z e| ≤ n ^ᵣ (-0.56)) ∧ proj L K.act K.H z ≠ 0 ∧
      (#{e ∈ warm K w | cellSum (latin L) χ e ≠ 0} : ℝ) ≤ n ^ᵣ (2 - 0.87 * ω) := by
  have hη := hL.eta
  have hI := hV.dense.square
  have hn := hV.dense.pos
  have hn' := hL.n_pos
  have hd := h.direction
  have ht := hd.pos
  have hsub : warm K w ⊆ K.H := filter_subset _ _
  -- the domain of the cells with a hot letter
  obtain ⟨hD, -⟩ := h.perron.dense_half hI hn h.large (D := warm K w) (fun e he => hV.dense.inside e (hsub he)) hV.dense.many
    fun v hv => few_of_loss hL hQ (by linarith) (le_trans (by
      exact_mod_cast card_le_card fun e he => by
        obtain ⟨h1, h2, h3⟩ := (mem_filter.mp he).2
        exact mem_filter.mpr ⟨mem_univ _, h1, (lost_warm h3).mp h2⟩) (hloss v hv))
  have hh : Hot L (hotSet L w) (warm K w) (n ^ᵣ (-(0.88 * ω))) := by
    refine ⟨hI, hn, ?_, ?_⟩
    · have h1 := h.perron.card_hot hI hn h.large
      have h2 : (#{e ∈ P | latin L e ⊆ hotSet L w} : ℝ) ≤ #{e | latin L e ⊆ hotSet L w} := by
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      have h3 : 0 ≤ (n : ℝ) ^ 2 := by positivity
      linarith
    · rw [← power_split hL]
      refine le_trans ?_ (hH.trans (hL.mono (by linarith)))
      exact_mod_cast card_le_card fun e he => by
        obtain ⟨h1, h2⟩ := (mem_filter.mp he).2
        exact mem_compl.mpr ((lost_warm h1).mp h2)
  -- the corrected phase
  let c := pot L K.act (warm K w) (t • y)
  let u : Cell n → ℝ := t • y - Lattice.add L c
  have hu : IsLift L K.H (fun v => ψ v - (c v : UnitAddCircle)) u := (IsLift.of_lift hd.lift).shift c
  have hsup (e : Cell n) : |(t • y) e| ≤ t * n ^ᵣ (-1.59) := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hd.sup e) ht.le
  have hM0 : 0 ≤ t * n ^ᵣ (-1.59) := mul_nonneg ht.le (hL.pos _).le
  have hMt : t * n ^ᵣ (-1.59) ≤ n ^ᵣ (-0.589) := hL.le_mul h.le le_rfl (hL.pos _).le (by linarith)
  have hu1 : ∀ e ∈ K.H, |u e| ≤ n ^ᵣ (-0.585) := fun e _ => by
    have h1 := abs_cell_le (L := L) (hD.pot_sup hM0 fun e _ => hsup e) e
    rw [bound_ref] at h1
    have h2 : |u e| ≤ 210000001 * (t * n ^ᵣ (-1.59)) := by
      refine (abs_sub _ _).trans ?_
      have h3 := hsup e
      rw [add_apply]
      linarith
    exact h2.trans (hL.le_const_mul (le_trans (by norm_num) hQ) hMt hM0 (by linarith))
  have hproj : proj L K.act K.H u = t • y := by
    rw [show u = t • y - cellSum (latin L) c from rfl, map_sub, hV.dense.proj_cell, sub_zero, map_smul]
    congr 1
    ext e
    by_cases he : e ∈ K.H
    · refine hV.dense.proj_self (fun v => ?_) he
      rw [← hd.sum v]
      refine sum_subset (filter_subset_filter _ (subset_univ _)) fun e h1 h2 => hd.off e fun h3 => h2 ?_
      exact mem_filter.mpr ⟨h3, (mem_filter.mp h1).2⟩
    · rw [proj_of_notMem he, hd.off e he]
  have hy0 : t • y ≠ 0 := smul_ne_zero ht.ne' fun h1 => by
    have h2 := hd.one
    simp [h1] at h2
  have hcost : ∑ e ∈ warm K w, |u e| ≤ n ^ᵣ (1 - 0.985 * ω) := by
    have h1 : ∀ e ∈ warm K w, u e = proj L K.act (warm K w) (t • (y - cellSum (latin L) b)) e := fun e he => by
      rw [smul_sub, map_sub, map_smul _ t (cellSum (latin L) b), hD.proj_cell, smul_zero, sub_zero, proj_of_mem he]
      rfl
    have h2 : ∑ e ∈ warm K w, |u e| ≤ boundP refGap * (t * ∑ e ∈ warm K w, |y e - cellSum (latin L) b e|) := by
      rw [sum_congr rfl fun e he => by rw [h1 e he]]
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans ((hD.proj_one _).trans_eq ?_)
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos ht, ← mul_sum]
    have h3 : 0 ≤ ∑ e ∈ warm K w, |y e - cellSum (latin L) b e| := sum_nonneg fun _ _ => abs_nonneg _
    have h4 : t * ∑ e ∈ warm K w, |y e - cellSum (latin L) b e| ≤ n ^ᵣ (1 - 0.99 * ω) :=
      hL.le_mul h.le h.close.le h3 (by linarith)
    rw [boundP_ref] at h2
    exact h2.trans (hL.le_const_mul (le_trans (by norm_num) hQ) h4 (mul_nonneg ht.le h3) (by linarith))
  -- the multiples
  have hJ0 : 0 < J := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hJ
    norm_num at hJ
  have hN : (⌊n ^ᵣ (1 + ω / 10)⌋₊ : ℝ) ≤ n ^ᵣ (1 + ω / 10) := Nat.floor_le (hL.pos _).le
  have hS : 0 ≤ ∑ e ∈ warm K w, |u e| := sum_nonneg fun _ _ => abs_nonneg _
  have hc1 : n ^ᵣ (-(0.88 * ω)) ≤ 1 / 10 ^ 12 := by
    rw [one_div]
    exact hL.le_inv_const (le_trans (by norm_num) hQ) (by norm_num) (by linarith)
  have hJω : 1 ≤ J * (0.88 * ω - η) := hJ.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨j, χ, z, hj, -, -, hz, hz1, hz2, hbad⟩ := exists_rounded hV.dense hh hc1 hu hsub hu1 (by rwa [hproj]) hJ0
    (steps_ok hL hJ1 hJω) (N := ⌊n ^ᵣ (1 + ω / 10)⌋₊) (N₁ := ⌊n ^ᵣ 0.57⌋₊) (by
      have h1 := hL.absorb (a := 1) (b := 1 + ω / 10) hJ2 (by linarith)
      rw [← hL.self] at h1
      exact h1.trans_lt (Nat.lt_floor_add_one _)) (by
      rw [← power_split hL]
      exact hL.le_mul hN hcost hS (by linarith)) (hL.pos _).le (by
      refine (hL.le_mul (c := -0.015) (Nat.floor_le (hL.pos 0.57).le) le_rfl (hL.pos _).le (by norm_num)).trans ?_
      exact (hL.le_inv_const (C := 100) (le_trans (by norm_num) hQ) (by norm_num) (by linarith)).trans_eq (by norm_num))
  refine ⟨χ, z, hz, fun e he => (hz1 e he).trans ?_, by rwa [hz2, hproj], hbad.trans ?_⟩
  · have hj' : n ^ᵣ 0.569 ≤ (j : ℝ) := by
      refine (hL.ge_floor (c := 0.569) (le_refl (n ^ᵣ 0.57)) (by linarith) (by linarith)).trans ?_
      exact_mod_cast hj.le
    have h1 : 3 / (2 * (j : ℝ)) ≤ n ^ᵣ (-0.565) := by
      refine hL.le_div (a := η) (b := 0.569) (hL.const_le (le_trans (by norm_num) hQ) le_rfl) ?_ (by linarith)
      linarith [hL.pos 0.569]
    exact hL.le_add le_rfl h1 (by linarith) (by linarith)
  · rw [mul_assoc, ← power_split hL]
    exact hL.absorb (le_trans (by norm_num) hQ) (by linarith)

end

end Duplex.Reserve
