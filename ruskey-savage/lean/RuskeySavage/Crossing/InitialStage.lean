module

public import RuskeySavage.Crossing.Doubling
public import RuskeySavage.Crossing.SpectralGap

@[expose] public section

/-!
# The crossing proposition: the initial stage, with the vertical weights of `Z`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage
open Combined.Proofs

variable {n : ℕ} {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}

namespace Ctx

variable (c : Ctx a B M F P Z s)

include c

/-- The only vertical neighbour of `x`. -/
lemma dir_iff {x u : V n} (h : Z s(x, u) ≠ 0) : IsDir s s(x, u) ↔ u = fl s x := by
  obtain ⟨i, hi⟩ := adj_iff_flip.1 (mem_freeE.1 (c.free_of_Z h)).1
  have hi' : u = fl i x := hi
  rw [hi', isDir_mk_iff]
  refine ⟨fun e => by rw [e], fun e => (flip_inj_left e).symm⟩

lemma wdeg_hz (x : V n) : wdeg (hz s Z) x = bet P x - vp Z s x := by
  classical
  have h1 : ∀ u, hz s Z s(x, u) = Z s(x, u) - if u = fl s x then Z s(x, u) else 0 := by
    intro u
    unfold hz
    by_cases hZ : Z s(x, u) = 0
    · rw [hZ]; simp
    by_cases hd : IsDir s s(x, u)
    · rw [if_pos hd, if_pos ((c.dir_iff hZ).1 hd), sub_self]
    · rw [if_neg hd, if_neg (fun h => hd ((c.dir_iff hZ).2 h)), sub_zero]
  unfold wdeg
  rw [sum_congr rfl fun u _ => h1 u, sum_sub_distrib, sum_ite_eq' univ (fl s x), if_pos (mem_univ _)]
  have := c.hS.deg_eq x
  unfold wdeg at this
  rw [this]; rfl

lemma hz_weight : IsWeight (cubeHor (some s)) (hz s Z) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · unfold hz; split_ifs
    · exact le_rfl
    · exact c.hS.weight.nonneg _
  · unfold hz
    split_ifs with hd
    · rfl
    by_contra hne
    refine he ?_
    have hf := mem_freeE.1 (c.hS.weight.mem_of_ne hne)
    classical
    unfold cubeHor
    exact mem_filter.2 ⟨mem_univ _, hf.1, fun t ht => by cases ht; exact hd⟩

lemma hz_le (e : Sym2 (V n)) : hz s Z e ≤ Z e := by
  unfold hz; split_ifs
  · exact c.hS.weight.nonneg _
  · exact le_rfl

lemma Z_le_beta (hn : 1 ≤ n) (u v : V n) : Z s(u, v) ≤ (n : ℝ) ^ (-a) * (bet P u * bet P v) := by
  have := c.hS.quot u v
  rwa [c.hS.deg_eq, c.hS.deg_eq] at this

lemma bet_nonneg (x : V n) : 0 ≤ bet P x := by
  have := c.hS.weight.wdeg_nonneg x
  rwa [c.hS.deg_eq] at this

lemma vp_nonneg (x : V n) : 0 ≤ vp Z s x := c.hS.weight.nonneg _

lemma vp_le (hn : 1 ≤ n) (x : V n) : vp Z s x ≤ 4 * (n : ℝ) ^ (-a) := by
  have h1 := c.Z_le_beta hn x (fl s x)
  have h2 : bet P x * bet P (fl s x) ≤ 2 * 2 :=
    mul_le_mul (bet_le P x) (bet_le P _) (c.bet_nonneg _) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg n) (-a))
  unfold vp; linarith

/-- The floor on the vertical weights. -/
lemma vp_floor {x : V n} (h : vp Z s x ≠ 0) : (n : ℝ) ^ (-B) ≤ vp Z s x := by
  refine c.hS.floor _ _ (c.free_of_Z h) (c.block_of_Z h) (c.deg_of_Z h) (c.deg_of_Z (y := x) ?_)
  have h' : Z s(x, fl s x) ≠ 0 := h
  rwa [Sym2.eq_swap] at h'

/-- The floor between an active position and a marked one. -/
lemma floor_marked {u y : V n} (he : s(u, y) ∈ freeE M) (hu : deg P u ≤ 1) (hy : y ∈ marked M F) :
    (n : ℝ) ^ (-B) ≤ Z s(u, y) := by
  have hnr : ¬ Reach (M ∪ F) u y := by
    intro hr
    have he' := mem_freeE.1 he
    have hne : u ≠ y := fun h' => not_isDiag_of_edge he'.1 (by rw [h']; exact Sym2.mk_isDiag_iff.2 rfl)
    rcases block_marked c.hM hy hr.symm' with h1 | h1
    · exact hne h1
    · exact he'.2 (by rwa [Sym2.eq_swap])
  exact c.hS.floor _ _ he hnr hu (c.hS.active_marked c.hM hy).deg_le_one

/-- **The initial stage.** -/
theorem init_stage (hn : 40 ≤ n) {cm C₀ e gp : ℝ} {K : Finset (V n × Fin n)} (hcm : 0 < cm)
    (hMk : Marks cm M (some s) (marked M F) K) (hC₀ : 0 ≤ C₀)
    (hC₀n : (n : ℝ) ^ (-C₀) ≤ cm * (n : ℝ) ^ (-(1 / 5) : ℝ)) (hBC : (n : ℝ) ^ (-C₀) ≤ (n : ℝ) ^ (-B))
    (hsmall : 4 * (n : ℝ) ^ (-a) ≤ 1 / 8) (htr : 4 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-e))
    (hgp : gp ≤ (n : ℝ) ^ (-(2 * C₀ + 7)) / 4) :
    Stage P Z s (vp Z s) (hz s Z) e gp 1 := by
  have hn1 : 1 ≤ n := by omega
  refine
    { sym := vp_fl Z s, nonneg := c.vp_nonneg,
      le := fun x => (c.vp_le hn1 x).trans hsmall, cand := fun _ h => h, weight := c.hz_weight,
      deg := c.wdeg_hz, trans := fun u v => ?_, gap := fun j => ?_,
      supp := fun _ => Iff.rfl, low := fun _ => by rw [one_mul] }
  · have hW := c.hz_weight
    by_cases h : hz s Z s(u, v) = 0
    · rw [h]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hW.wdeg_nonneg _)
    have hZ : Z s(u, v) ≠ 0 := fun h' => h (by unfold hz; rw [h']; split_ifs <;> rfl)
    have h1 := c.Z_le_beta hn1 u v
    have h2 := one_le_bet (c.deg_of_Z hZ)
    have h3 := c.vp_le hn1 u
    have h4 : bet P u ≤ 2 * wdeg (hz s Z) u := by rw [c.wdeg_hz]; linarith
    have h5 : bet P u * bet P v ≤ (2 * wdeg (hz s Z) u) * 2 :=
      mul_le_mul h4 (bet_le P v) (c.bet_nonneg v) (mul_nonneg two_pos.le (hW.wdeg_nonneg _))
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (Nat.cast_nonneg n) (-a))
    have h7 := mul_le_mul_of_nonneg_right htr (hW.wdeg_nonneg u)
    have h8 := c.hz_le s(u, v)
    calc hz s Z s(u, v) ≤ 4 * (n : ℝ) ^ (-a) * wdeg (hz s Z) u := by linarith
      _ ≤ _ := h7
  · have hsub : restrictTo (hz s Z) (region (some s) j) = restrictTo Z (region (some s) j) := by
      funext d
      induction d using Sym2.ind with
      | h u v =>
        rw [restrictTo_mk, restrictTo_mk]
        split_ifs with h
        · have hnd : ¬ IsDir s s(u, v) := by
            intro hd
            by_cases hZ : Z s(u, v) = 0
            · have h1 : u s ≠ v s := by
                obtain ⟨w, hw⟩ := hd
                have h2 : (RuskeySavage.flip s w) s = !w s := fl_at s w
                have h3 : ∀ b : Bool, b ≠ !b := by decide
                rcases Sym2.eq_iff.1 hw with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · rw [e1, e2, h2]; exact h3 _
                · rw [e1, e2, h2]; exact (h3 _).symm
              exact h1 ((mem_reg.1 h.1).trans (mem_reg.1 h.2).symm)
            · have h1 := (c.dir_iff hZ).1 hd
              have h2 := mem_reg.1 h.2
              rw [h1, fl_at, mem_reg.1 h.1] at h2
              cases j <;> exact Bool.noConfusion h2
          unfold hz; rw [if_neg hnd]
        · rfl
    rw [hsub]
    have h1 := Pl.gap_of_marks hn (Z := Z) (act := act P) c.hM hcm hMk hC₀ hC₀n c.hS.weight
      (fun u v h => mem_act.2 (c.deg_of_Z h))
      (fun y hy => mem_act.2 (c.hS.active_marked c.hM hy).deg_le_one)
      (fun u v he hu hv => hBC.trans (c.floor_marked he (mem_act.1 hu) hv))
      (fun v => by
        have := c.hS.wdeg_le v
        linarith) j
    exact h1.mono hgp (restrict_wdeg_nonneg c.hS.weight.nonneg _)

end Ctx

end Combined.Proofs.Cr
