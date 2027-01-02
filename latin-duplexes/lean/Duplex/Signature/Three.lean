module

public import Duplex.Signature.Order

@[expose] public section

/-!
# Three maps from an earlier layer

An earlier layer has three independent small lifts. Their phases are read on the last signatures, by three additive maps to the circle.
The combinations of these maps with coefficients less than about `n ^ s` are different from zero, already on the origins of the boxes:
otherwise a phase with a small lift of the earlier layer would be close to a gauge.
-/

namespace Duplex.Signature
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Patch Scales

noncomputable section

variable {n : ℕ} {E : Exps} {η Q c v : ℝ} {J : ℕ} {s s' : ℝ}

/-- The maximum of the small lifts of a layer. -/
def small (n : ℕ) (E : Exps) (η s : ℝ) : ℝ := n ^ᵣ (E.γ - s + 3 * η)

/-- The length of the combinations. -/
def reps (n : ℕ) (E : Exps) (s : ℝ) : ℕ := ⌊n ^ᵣ (s - 2 * E.γ)⌋₊

/-- Three independent small lifts of the layer `W'`, with their phases and the additive maps which read them. -/
structure Three (W' : Layer n E η Q c v J s') {W : Layer n E η Q c v J s} (b : Basis W) where
  ψ : Fin 3 → Phase n
  y : Fin 3 → Cell n → ℝ
  χ : Fin 3 → b.Γ
  h : Fin 3 → Fin b.d → ℤ
  γ : Fin 3 → Fin 3 → UnitAddCircle
  lift : ∀ l, IsLift W'.F.L W'.F.C (ψ l) (y l)
  fix : ∀ l, W'.F.sect (y l) = y l
  indep : LinearIndependent ℝ y
  le : ∀ l e, |y l e| ≤ small n E η s'
  gauge : ∀ l, ∑ i, γ l i = 0
  read : ∀ l, ∀ x ∈ W.F.act ∪ W.F.sup, ‖ψ l x - b.chr (χ l) (h l) (b.sig x) - γ l x.1‖ ≤ boundP W.g * small n E η s'
  freq : ∀ l j, |(h l j : ℝ)| * b.t j ≤ 3 * n ^ᵣ (1 + E.γ)

variable {W' : Layer n E η Q c v J s'} {W : Layer n E η Q c v J s} {b : Basis W}

theorem exists_three (b : Basis W) (hC : W.F.C ⊆ W'.F.C) (hL : W.F.L = W'.F.L) (hp : W'.p ≤ W.p)
    (hδ : ∀ j < W'.p, W.δ j = W'.δ j) (h3 : 3 ≤ Module.finrank ℝ W'.space) : Nonempty (Three W' b) := by
  obtain ⟨a, h1, h2⟩ := Frame.exists_family W'.F W'.δ W'.p (n ^ᵣ (1 + E.γ)) h3
  let y (l : Fin 3) := W'.F.sect (icomb W'.δ W'.p (a l))
  let ψ (l : Fin 3) : Phase n := W'.F.corr (Frame.iword W'.φ W'.p (a l)) (icomb W'.δ W'.p (a l))
  have hy (l : Fin 3) : IsLift W'.F.L W'.F.C (ψ l) (y l) := W'.stage.valid.corr_lift (Frame.icomb_lift W'.stage.isLift _)
  have hle (l : Fin 3) (e : Cell n) : |y l e| ≤ small n E η s' :=
    W'.stage.small_sup W'.before W'.test W'.kept W'.holds (a l) (h1 l) e
  have key (l : Fin 3) : ∃ (χ : b.Γ) (h : Fin b.d → ℤ) (γ : Fin 3 → UnitAddCircle), ∑ i, γ i = 0 ∧
      (∀ x ∈ W.F.act ∪ W.F.sup, ‖ψ l x - b.chr χ h (b.sig x) - γ x.1‖ ≤ boundP W.g * small n E η s') ∧
      ∀ j, |(h j : ℝ)| * b.t j ≤ 3 * n ^ᵣ (1 + E.γ) := by
    obtain ⟨a', -, h4, h5, -⟩ := W.stage.valid.restrict_mem hC hL hp hδ (h1 l)
    obtain ⟨h, h6, h7⟩ := b.exists_coord a' h4
    have h8 : IsLift W.F.L W.F.C (ψ l) (y l) := by rw [hL]; exact (hy l).mono hC
    obtain ⟨χ, γ, h9, h10⟩ := b.exists_read_near h8 h (h5.trans h6) (W.stage.large.pos _).le fun e _ => hle l e
    exact ⟨χ, h, γ, h9, h10, fun j => (h7 j).trans (mul_le_mul_of_nonneg_left h4 (by norm_num))⟩
  choose χ h γ h4 h5 h6 using key
  exact ⟨⟨ψ, y, χ, h, γ, hy, fun l => W'.stage.valid.sect_sect _, h2, hle, h4, h5, h6⟩⟩

theorem small_pos (W : Layer n E η Q c v J s) (s' : ℝ) : 0 < small n E η s' := W.stage.large.pos _

/-- Long combinations of small lifts are still small. -/
theorem reps_small (W : Layer n E η Q c v J s) (s' : ℝ) :
    reps n E s' * ((2 + 6 * boundP W.g) * small n E η s') ≤ n ^ᵣ (-E.γ + 4 * η) := by
  have hL := W.stage.large
  have hQ := W.stage.const₃
  have h0 := W.stage.valid.dense.boundP_pos
  have hQ' := W.stage.Q_large
  refine hL.le_mul (Nat.floor_le (hL.pos _).le) (hL.absorb (a := E.γ - s' + 3 * η) (b := E.γ - s' + 4 * η) ?_ (by linarith))
    (mul_nonneg (by positivity) (small_pos W s').le) (by linarith)
  rcases le_total (boundP W.g) 1 with h1 | h1 <;> linarith

theorem power_small (W : Layer n E η Q c v J s) : n ^ᵣ (-E.γ + 4 * η) ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  have hη := W.stage.margin
  exact W.stage.large.le_inv_const (by linarith [W.stage.Q_large]) (by norm_num) (by expo E)

/-- The frequencies of the combinations are less than the number of arcs. -/
theorem reps_freq (b : Basis W) {k : ℕ} (hs : s' ≤ E.s k) (j : Fin b.d) :
    9 * (reps n E s' * n ^ᵣ (1 + E.γ)) < b.steps k j * b.t j := by
  have hL := W.stage.large
  have hη := W.stage.margin
  have h1 : reps n E s' * n ^ᵣ (1 + E.γ) ≤ n ^ᵣ (1 + s' - E.γ) :=
    hL.le_mul (Nat.floor_le (hL.pos _).le) le_rfl (hL.pos _).le (by linarith)
  have h2 : 10 * n ^ᵣ (1 + s' - E.γ) ≤ n ^ᵣ (1 + E.s k + 100 * E.b) :=
    hL.absorb (by linarith [W.stage.Q_large]) (by expo E)
  have h3 : n ^ᵣ (1 + E.s k + 100 * E.b) ≤ b.steps k j * b.t j := by
    have h4 := Nat.le_ceil (b.t j * err E n k)⁻¹
    have h5 := b.t_pos j
    have h6 : (b.t j * err E n k)⁻¹ * b.t j = n ^ᵣ (1 + E.s k + 100 * E.b) := by
      rw [mul_inv, err, hL.inv, mul_right_comm, inv_mul_cancel₀ h5.ne', one_mul]
      congr 1
      ring
    rw [← h6]
    exact mul_le_mul_of_nonneg_right h4 h5.le
  linarith [hL.pos (1 + s' - E.γ)]

namespace Three

variable (T : Three W' b)

/-- The three maps. -/
def map (l : Fin 3) : b.G →+ UnitAddCircle := b.chr (T.χ l) (T.h l)

/-- **The combinations of the three maps are different from zero on the origins.** -/
theorem separate {k : ℕ} (hs : s' ≤ E.s k) (hX : (#(W.F.act ∪ W.F.sup)ᶜ : ℝ) ≤ n / 10 ^ 5) (m : Fin 3 → ℤ)
    (hm : ∀ l, |m l| < reps n E s') (h0 : ∀ β : b.Box k, ∑ l, m l • T.map l (origin (b.steps k) β) = 0) : m = 0 := by
  have hm' (l : Fin 3) : |(m l : ℝ)| ≤ reps n E s' := by exact_mod_cast (hm l).le
  have hM := small_pos W s'
  have hP := W.stage.valid.dense.boundP_pos
  have hsmall := (reps_small W s').trans (power_small W)
  have hq : (0 : ℝ) ≤ reps n E s' := Nat.cast_nonneg _
  have hqM : (0 : ℝ) ≤ reps n E s' * small n E η s' := by positivity
  have hqP : (0 : ℝ) ≤ reps n E s' * (boundP W.g * small n E η s') := by positivity
  -- the exact part
  have h1 : ∑ l, m l • T.χ l = 0 := by
    refine eq_zero_of_dual fun f => ?_
    have h2 := h0 (f, 0)
    simp only [map, Basis.chr_apply, origin_fst, origin_snd, Pi.zero_apply, map_zero, smul_zero, sum_const_zero, add_zero] at h2
    rw [map_sum, ← h2]
    exact sum_congr rfl fun l _ => map_zsmul _ _ _
  -- the frequencies
  have h2 (j : Fin b.d) : ∑ l, m l * T.h l j = 0 := by
    have h3 := h0 (0, Pi.single j 1)
    have h4 (l : Fin 3) : T.map l (origin (b.steps k) (0, Pi.single j 1)) =
        T.h l j • ZMod.toAddCircle (1 : ZMod (b.steps k j)) := by
      rw [map, Basis.chr_apply, origin_fst, AddMonoidHom.zero_apply, zero_add, sum_eq_single j]
      · rw [origin_snd]
        change T.h l j • ZMod.toAddCircle ((Pi.single j 1 : (j : Fin b.d) → ZMod (b.steps k j)) j) = _
        rw [Pi.single_eq_same]
      · intro j' _ hne
        rw [origin_snd]
        change T.h l j' • ZMod.toAddCircle ((Pi.single j 1 : (j : Fin b.d) → ZMod (b.steps k j)) j') = 0
        rw [Pi.single_eq_of_ne hne, map_zero, smul_zero]
      · exact fun hn => (hn (mem_univ _)).elim
    simp only [h4, smul_smul] at h3
    rw [← sum_smul, ← map_zsmul, zsmul_one, ZMod.toAddCircle_intCast] at h3
    have h5 := N_pos (b.steps k j)
    have h6 : |((∑ l, m l * T.h l j : ℤ) : ℝ)| < b.steps k j := by
      have h7 := b.t_pos j
      refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ (reps_freq b hs j)) h7.le
      push_cast
      calc _ ≤ (∑ l, |(m l : ℝ) * T.h l j|) * b.t j := mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) h7.le
        _ = ∑ l, |(m l : ℝ)| * (|(T.h l j : ℝ)| * b.t j) := by rw [sum_mul]; exact sum_congr rfl fun l _ => by rw [abs_mul]; ring
        _ ≤ ∑ _l : Fin 3, reps n E s' * (3 * n ^ᵣ (1 + E.γ)) := sum_le_sum fun l _ =>
          mul_le_mul (hm' l) (T.freq l j) (by positivity) hq
        _ = _ := by rw [Fin.sum_const, nsmul_eq_mul]; push_cast; ring
    have h7 := eq_zero_of_coe h3 (by rw [abs_div, abs_of_pos h5, div_lt_one h5]; exact h6)
    have h8 := (div_eq_zero_iff.mp h7).resolve_right h5.ne'
    exact_mod_cast h8
  -- the combination is zero on the whole group
  have h3 (g : b.G) : ∑ l, m l • T.map l g = 0 := by
    have h4 : ∑ l, m l • (g.1 (T.χ l)) = 0 := by
      rw [← map_zero g.1, ← h1, map_sum]
      exact sum_congr rfl fun l _ => (map_zsmul _ _ _).symm
    have h5 : ∑ l, m l • ∑ j, T.h l j • g.2 j = 0 := by
      simp only [smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_smul, h2, zero_smul]
    simp only [map, Basis.chr_apply, smul_add, sum_add_distrib]
    rw [h4, h5, add_zero]
  -- the phase is close to a gauge
  have h4 : Near (∑ l, m l • T.ψ l) := by
    refine ⟨fun i => ∑ l, m l • T.γ l i, ?_, ?_⟩
    · rw [sum_comm]
      exact sum_eq_zero fun l _ => by rw [← smul_sum, T.gauge, smul_zero]
    have h5 : ∀ x ∈ W.F.act ∪ W.F.sup, ‖(∑ l, m l • T.ψ l) x - ∑ l, m l • T.γ l x.1‖ ≤ 1 / 10 ^ 3 := fun x hx => by
      have h6 : (∑ l, m l • T.ψ l) x - ∑ l, m l • T.γ l x.1 =
          ∑ l, m l • (T.ψ l x - T.map l (b.sig x) - T.γ l x.1) := by
        simp only [smul_sub, sum_sub_distrib, h3, sub_zero, Finset.sum_apply, Pi.smul_apply]
      rw [h6]
      calc _ ≤ ∑ _l : Fin 3, reps n E s' * (boundP W.g * small n E η s') := (norm_sum_le _ _).trans (sum_le_sum fun l _ => by
            refine (norm_zsmul_le _ _).trans (mul_le_mul ?_ (T.read l x hx) (norm_nonneg _) hq)
            rw [Int.norm_eq_abs]
            exact hm' l)
        _ = 3 * (reps n E s' * (boundP W.g * small n E η s')) := by rw [Fin.sum_const, nsmul_eq_mul]; norm_num
        _ ≤ _ := by nlinarith
    have h6 (x : Letter n) : ‖(∑ l, m l • T.ψ l) x - ∑ l, m l • T.γ l x.1‖ ^ 2 ≤
        1 / 10 ^ 6 + if x ∈ (W.F.act ∪ W.F.sup)ᶜ then 1 else 0 := by
      by_cases hx : x ∈ W.F.act ∪ W.F.sup
      · rw [if_neg fun h => mem_compl.mp h hx, add_zero]
        exact (pow_le_pow_left₀ (norm_nonneg _) (h5 x hx) 2).trans_eq (by norm_num)
      · rw [if_pos (mem_compl.mpr hx)]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_half ((∑ l, m l • T.ψ l) x - ∑ l, m l • T.γ l x.1)) 2
        linarith
    refine (sum_le_sum fun x _ => h6 x).trans_lt ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have := W.stage.large.n_pos
    push_cast
    linarith
  -- but it has a small lift on the earlier domain
  have h5 : IsLift W'.F.L W'.F.C (∑ l, m l • T.ψ l) (∑ l, (m l : ℝ) • T.y l) := IsLift.comb univ (fun l _ => T.lift l) m
  have h6 : W'.F.sect (∑ l, (m l : ℝ) • T.y l) = ∑ l, (m l : ℝ) • T.y l := by
    rw [map_sum]
    exact sum_congr rfl fun l _ => by rw [map_smul, T.fix]
  have h7 : ∑ l, (m l : ℝ) • T.y l = 0 := by
    by_contra hne
    refine W'.stage.valid.far_zero (h5.small fun e _ => ?_) (by rwa [h6]) h4
    rw [Finset.sum_apply]
    calc _ ≤ ∑ _l : Fin 3, reps n E s' * small n E η s' := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul (hm' l) (T.le l e) (abs_nonneg _) hq)
      _ = 3 * (reps n E s' * small n E η s') := by rw [Fin.sum_const, nsmul_eq_mul]; norm_num
      _ ≤ _ := by nlinarith
  funext l
  have h8 := Fintype.linearIndependent_iff.mp T.indep (fun l => (m l : ℝ)) h7 l
  exact_mod_cast h8

end Three

end

end Duplex.Signature
