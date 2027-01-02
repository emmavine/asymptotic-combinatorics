module

public import Duplex.Law.Coherent

@[expose] public section

/-!
# Few families of phases of small energy

A family of phases of the copies with a small energy is close to its values at the chosen copies. These values form a phase of the letters
with a small cost. If two such phases are close, then the families are close, up to one constant for each type. Hence separated families give
phases of the letters which are far from each other, and there are few of them.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Transfer Duplex.Selection Duplex.Points Scales

noncomputable section

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

/-- The energy of a family of phases. -/
def energyOf (μ : Triple m → ℝ) (φ : Vect m) : ℝ := ∑ e, μ e * ‖1 - ∏ i, φ i (e i)‖ ^ 2

namespace Lettering

variable (ℓ : Lettering L T m) (hm : 0 < m)

/-- Replacement of one copy by the chosen copy of its letter. -/
def put (i : Fin 3) (e : Triple m) : Triple m := update e i (ℓ.rep hm i (e i))

theorem card_put (i : Fin 3) (e' : Triple m) : #{e | ℓ.put hm i e = e'} ≤ 2 := by
  refine (card_le_card_of_injOn (t := ({a | ℓ.letter i a = ℓ.letter i (e' i)} : Finset (Fin m))) (fun e => e i) (fun e he => ?_) ?_).trans
    ((ℓ.card i _).trans_le (cap_le _))
  · have h : ℓ.put hm i e = e' := by simpa using he
    have h1 : e' i = ℓ.rep hm i (e i) := by rw [← h, put, update_self]
    simp [h1, ℓ.letter_rep]
  · intro e he f hf hef
    have h1 : ℓ.put hm i e = e' := by simpa using he
    have h2 : ℓ.put hm i f = e' := by simpa using hf
    have h3 : update e' i (e i) = e := by rw [← h1, put, update_idem, update_eq_self]
    have h4 : update e' i (f i) = f := by rw [← h2, put, update_idem, update_eq_self]
    rw [← h3, ← h4]
    exact congrArg _ hef

theorem sum_put (hq : ∀ e, 0 ≤ q e) (i : Fin 3) {F : Triple m → ℝ} (hF : ∀ e, 0 ≤ F e) :
    ∑ e, (ℓ.law q).weight e * F (ℓ.put hm i e) ≤ 2 * ∑ e, (ℓ.law q).weight e * F e := by
  have h1 : ∀ e, (ℓ.law q).weight e * F (ℓ.put hm i e) = (ℓ.law q).weight (ℓ.put hm i e) * F (ℓ.put hm i e) := fun e => by
    rw [put, ℓ.weight_update e (ℓ.letter_rep hm i _)]
  rw [sum_congr rfl fun e _ => h1 e, ← sum_fiberwise univ (ℓ.put hm i), mul_sum]
  refine sum_le_sum fun e' _ => ?_
  rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (ℓ.weight_nonneg hq e') (hF e'))
  exact_mod_cast ℓ.card_put hm i e'

theorem put_all (e : Triple m) : ℓ.put hm 2 (ℓ.put hm 1 (ℓ.put hm 0 e)) = fun i => ℓ.rep hm i (e i) := by
  funext i
  fin_cases i <;> simp [put]

/-- The energy at the chosen copies. -/
theorem energy_rep (hq : ∀ e, 0 ≤ q e) (φ : Vect m) :
    ∑ e, (ℓ.law q).weight e * ‖1 - ∏ i, φ i (ℓ.rep hm i (e i))‖ ^ 2 ≤ 8 * energyOf (ℓ.law q).weight φ := by
  let F (e : Triple m) : ℝ := ‖1 - ∏ i, φ i (e i)‖ ^ 2
  have hF : ∀ e, 0 ≤ F e := fun e => sq_nonneg _
  have h1 := ℓ.sum_put hm hq 0 (F := fun e => F (ℓ.put hm 2 (ℓ.put hm 1 e))) fun e => hF _
  have h2 := ℓ.sum_put hm hq 1 (F := fun e => F (ℓ.put hm 2 e)) fun e => hF _
  have h3 := ℓ.sum_put hm hq 2 hF
  simp only [put_all] at h1
  change _ ≤ 8 * ∑ e, (ℓ.law q).weight e * F e
  change ∑ e, (ℓ.law q).weight e * F (fun i => ℓ.rep hm i (e i)) ≤ _
  linarith

/-- The distance to the values at the chosen copies. -/
theorem distance_rep {g J : ℝ} (hR : Regular g J (ℓ.law q).weight) (hq : ∀ e, 0 ≤ q e) {φ : Vect m} (hφ : ∀ i a, ‖φ i a‖ = 1) (i : Fin 3) :
    ∑ a, ‖φ i a - φ i (ℓ.rep hm i a)‖ ^ 2 ≤ 6 * (m * energyOf (ℓ.law q).weight φ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := sum_one_real hR i fun a => ‖φ i a - φ i (ℓ.rep hm i a)‖ ^ 2
  have h2 : ∀ e : Triple m, ‖φ i (e i) - φ i (ℓ.rep hm i (e i))‖ ^ 2 ≤
      2 * ‖1 - ∏ j, φ j (e j)‖ ^ 2 + 2 * ‖1 - ∏ j, φ j (ℓ.put hm i e j)‖ ^ 2 := fun e => by
    have h3 : ∏ j, φ j (ℓ.put hm i e j) = φ i (ℓ.rep hm i (e i)) * ∏ j ∈ univ.erase i, φ j (e j) := by
      rw [← mul_prod_erase _ _ (mem_univ i), put, update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    have h4 : ‖∏ j ∈ univ.erase i, φ j (e j)‖ = 1 := by
      rw [norm_prod]
      exact prod_eq_one fun j _ => hφ j _
    have h5 : ‖φ i (e i) - φ i (ℓ.rep hm i (e i))‖ = ‖(1 - ∏ j, φ j (ℓ.put hm i e j)) - (1 - ∏ j, φ j (e j))‖ := by
      rw [h3, ← mul_prod_erase _ _ (mem_univ i), sub_sub_sub_cancel_left, ← sub_mul, norm_mul, h4, mul_one]
    rw [h5]
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (1 - ∏ j, φ j (ℓ.put hm i e j)) (1 - ∏ j, φ j (e j))) 2
    nlinarith [sq_nonneg (‖1 - ∏ j, φ j (ℓ.put hm i e j)‖ - ‖1 - ∏ j, φ j (e j)‖)]
  have h3 := sum_le_sum fun e (_ : e ∈ univ) => mul_le_mul_of_nonneg_left (h2 e) (hR.nonneg e)
  rw [h1] at h3
  have h4 := ℓ.sum_put hm hq i (F := fun e => ‖1 - ∏ j, φ j (e j)‖ ^ 2) fun e => sq_nonneg _
  have h5 : ∑ e, (ℓ.law q).weight e * (2 * ‖1 - ∏ j, φ j (e j)‖ ^ 2 + 2 * ‖1 - ∏ j, φ j (ℓ.put hm i e j)‖ ^ 2) =
      2 * energyOf (ℓ.law q).weight φ + 2 * ∑ e, (ℓ.law q).weight e * ‖1 - ∏ j, φ j (ℓ.put hm i e j)‖ ^ 2 := by
    rw [energyOf, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [h5, div_le_iff₀ hm'] at h3
  change _ ≤ 2 * energyOf (ℓ.law q).weight φ at h4
  have h6 := mul_le_mul_of_nonneg_right h4 hm'.le
  linarith

/-- The cost of the phases at the chosen copies. -/
theorem cost_phaseOf (hq : ∀ e, 0 ≤ q e) (hs : Supported L T q) {φ : Vect m} (hφ : ∀ i a, ‖φ i a‖ = 1) :
    ∑ c, q c * ‖cellSum (latin L) (ℓ.phaseOf hm φ) c‖ ^ 2 ≤ 1 / 2 * (m * energyOf (ℓ.law q).weight φ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := ℓ.sum_weight_real hm hs fun x => ‖1 - ∏ i, wave (ℓ.phaseOf hm φ (i, x i))‖ ^ 2
  have h2 : ∑ e, (ℓ.law q).weight e * ‖1 - ∏ i, wave (ℓ.phaseOf hm φ (i, ℓ.vals e i))‖ ^ 2 ≤ 8 * energyOf (ℓ.law q).weight φ := by
    refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) (ℓ.energy_rep hm hq φ)
    congr 4
    exact prod_congr rfl fun i _ => ℓ.wave_phaseOf hm hφ i (e i)
  rw [h1, div_le_iff₀ hm'] at h2
  have h3 : ∀ c, q c * ‖cellSum (latin L) (ℓ.phaseOf hm φ) c‖ ^ 2 ≤
      1 / 16 * (q c * ‖1 - ∏ i, wave (ℓ.phaseOf hm φ (i, labels L c i))‖ ^ 2) := fun c => by
    rw [← wave_cell, norm_sub_rev]
    have h4 := pow_le_pow_left₀ (by positivity) (near_wave (cellSum (latin L) (ℓ.phaseOf hm φ) c)) 2
    have h5 := mul_le_mul_of_nonneg_left h4 (hq c)
    linarith
  refine (sum_le_sum fun c _ => h3 c).trans ?_
  rw [← mul_sum]
  linarith

/-- **Close phases of the letters come from close families.** -/
theorem close_of_near {g J : ℝ} (hR : Regular g J (ℓ.law q).weight) (hq : ∀ e, 0 ≤ q e) {φ ψ : Vect m} (hφ : ∀ i a, ‖φ i a‖ = 1)
    (hψ : ∀ i a, ‖ψ i a‖ = 1) {β : Fin 3 → UnitAddCircle} {B : ℝ}
    (hβ : ∑ v, ‖(ℓ.phaseOf hm φ - ℓ.phaseOf hm ψ) v - β v.1‖ ^ 2 ≤ B) (i : Fin 3) :
    ∑ a, ‖φ i a - wave (β i) * ψ i a‖ ^ 2 ≤
      18 * (m * energyOf (ℓ.law q).weight φ) + 18 * (m * energyOf (ℓ.law q).weight ψ) + 384 * B := by
  set θ := ℓ.phaseOf hm φ with hθ
  set χ := ℓ.phaseOf hm ψ with hχ
  have h1 : ∀ a, ‖φ i a - wave (β i) * ψ i a‖ ^ 2 ≤ 3 * (‖φ i a - φ i (ℓ.rep hm i a)‖ ^ 2 +
      64 * ‖(θ - χ) (i, ℓ.letter i a) - β i‖ ^ 2 + ‖ψ i a - ψ i (ℓ.rep hm i a)‖ ^ 2) := fun a => by
    have h2 : φ i a - wave (β i) * ψ i a = (φ i a - φ i (ℓ.rep hm i a)) - (wave (β i + χ (i, ℓ.letter i a)) - wave (θ (i, ℓ.letter i a))) -
        wave (β i) * (ψ i a - ψ i (ℓ.rep hm i a)) := by
      rw [wave_add, ℓ.wave_phaseOf hm hφ, ℓ.wave_phaseOf hm hψ]
      ring
    rw [h2]
    refine (sq3 _ _ _).trans ?_
    have h3 := chord_le (β i + χ (i, ℓ.letter i a)) (θ (i, ℓ.letter i a))
    have h4 : ‖β i + χ (i, ℓ.letter i a) - θ (i, ℓ.letter i a)‖ = ‖(θ - χ) (i, ℓ.letter i a) - β i‖ := by
      rw [← norm_neg]
      congr 1
      simp only [Pi.sub_apply]
      abel
    rw [h4] at h3
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [norm_mul, wave_norm, one_mul]
    linarith
  have h2 : ∑ a, ‖(θ - χ) (i, ℓ.letter i a) - β i‖ ^ 2 ≤ 2 * B := by
    rw [ℓ.sum_copies i fun b => ‖(θ - χ) (i, b) - β i‖ ^ 2]
    have h3 : ∑ b, ‖(θ - χ) (i, b) - β i‖ ^ 2 ≤ B := by
      refine le_trans ?_ hβ
      rw [Fintype.sum_prod_type]
      exact single_le_sum (f := fun j => ∑ b, ‖(θ - χ) (j, b) - β j‖ ^ 2) (fun j _ => sum_nonneg fun b _ => sq_nonneg _) (mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast cap_le (i, b)
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  linarith [ℓ.distance_rep hm hR hq hφ i, ℓ.distance_rep hm hR hq hψ i]

end Lettering

variable {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Selection.Output K hL E η Q J h F₀ I} {f : Cell n} {ρ : Cell n → ℝ}

/-- The energy `θ` of the analytic part is a small power of the order. -/
theorem order_power (hn : Large η Q n) (hN : 0 < E.N₀) (hnm : n ≤ m) : (m : ℝ) ^ (-(1 / (E.N₀ : ℝ))) ≤ n ^ᵣ (-(100 * E.γ)) := by
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hN' : (0 : ℝ) < E.N₀ := by exact_mod_cast hN
  refine (Real.rpow_le_rpow_of_nonpos hn.n_pos hnm' (by simp)).trans (hn.mono ?_)
  have h1 := E.l_order (a := 10 ^ 6) le_rfl
  have h2 : 10 ^ 6 * E.l ≤ 1 / E.N₀ := by
    rw [le_div_iff₀ hN']
    exact h1.le
  expo E

/-- **Few families.** -/
theorem law_phases (H : Setting K E η Q J h) (W : Transfer.Output O f T ρ q) (ℓ : Lettering L T m) {c : ℝ} (hc : 0 < c)
    (hQ : 10 ^ 22 ≤ Q) (hQc : 10 ^ 12 / c ≤ Q) (hN : 0 < E.N₀) {J' : ℝ} (hR : Regular lawGap J' (ℓ.law q).weight) :
    FewPhases c (4 / 3 * (m : ℝ) ^ (-(1 / (E.N₀ : ℝ)))) (ℓ.law q).weight := by
  intro P hP hsep
  obtain ⟨hnm, hm2, hm⟩ := order_bounds H W ℓ
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hn0 := hn.n_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm2' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm2
  have h0 := W.nonneg H
  have hsup := supported_of_sum h0 W.sum
  set δ := n ^ᵣ (-(E.γ / 3)) with hδ
  have hδ0 : 0 < δ := hn.pos _
  have hen : ∀ φ ∈ P, energyOf (ℓ.law q).weight φ ≤ 4 / 3 * n ^ᵣ (-(100 * E.γ)) := fun φ hφ =>
    (hP φ hφ).2.trans (mul_le_mul_of_nonneg_left (order_power hn hN hnm) (by norm_num))
  have hhot : Hot L K.hot (rest O T) δ := (hot_rest H W).mono subset_rfl (hn.mono (by expo E))
  have hδ1 : 2 * δ ≤ 1 / 10 ^ 12 := by
    have h1 := hn.absorb (C := 10 ^ 13) (a := -(E.γ / 3)) (b := 0) (by linarith) (by expo E)
    rw [Real.rpow_zero] at h1
    linarith
  -- the cost of each phase
  have hcost : ∀ φ ∈ P, cost L (rest O T) (ℓ.phaseOf hm φ) ≤ δ * n ^ 2 := fun φ hφ => by
    have h1 := (ℓ.cost_phaseOf hm h0 hsup (hP φ hφ).1).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hen φ hφ) hm'.le) (by norm_num))
    have h2 : n ^ᵣ (-1 - 9 * E.l) * ∑ e ∈ rest O T, ‖cellSum (latin L) (ℓ.phaseOf hm φ) e‖ ^ 2 ≤ n ^ᵣ (1 - 99 * E.γ) := by
      refine le_trans ?_ (h1.trans ?_)
      · rw [mul_sum]
        refine (sum_le_sum fun e he => mul_le_mul_of_nonneg_right (W.ge e he) (sq_nonneg _)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => mul_nonneg (h0 e) (sq_nonneg _)
      · have h3 := hn.pos (-(100 * E.γ))
        have h4 : (m : ℝ) * (4 / 3 * n ^ᵣ (-(100 * E.γ))) ≤ 2 * n * (4 / 3 * n ^ᵣ (-(100 * E.γ))) :=
          mul_le_mul_of_nonneg_right hm2' (by positivity)
        have h5 := hn.absorb (C := 2) (a := 1 - 100 * E.γ) (b := 1 - 99 * E.γ) (by linarith) (by expo E)
        have h6 : n ^ᵣ (1 - 100 * E.γ) = n * n ^ᵣ (-(100 * E.γ)) := by
          nth_rw 2 [hn.self]
          rw [hn.mul]
          congr 1
        rw [h6] at h5
        have h7 : 0 < (n : ℝ) * n ^ᵣ (-(100 * E.γ)) := by positivity
        linarith
    rw [← le_div_iff₀' (hn.pos _), hn.div] at h2
    rw [hδ, ← power_split hn]
    refine le_of_sq_le_sq ((cost_sq_le _ _).trans ?_) (hn.pos _).le
    rw [hn.pow, hn.npow 2]
    exact hn.le_mul le_rfl h2 (sum_nonneg fun _ _ => sq_nonneg _) (by push_cast; expo E)
  -- separated families give phases which are not close
  have hfar : ∀ φ ψ : {φ // φ ∈ P}, φ ≠ ψ → ¬ Near (ℓ.phaseOf hm φ.1 - ℓ.phaseOf hm ψ.1) := fun φ ψ hne hnear => by
    have h1 : cost L (rest O T) (ℓ.phaseOf hm φ.1 - ℓ.phaseOf hm ψ.1) ≤ 2 * δ * n ^ 2 :=
      (cost_sub_le _ _ _).trans (by linarith [hcost φ.1 φ.2, hcost ψ.1 ψ.2])
    obtain ⟨β, -, hβ⟩ := (hhot.mono subset_rfl (by linarith : δ ≤ 2 * δ)).near_improve hδ1 h1 hnear
    obtain ⟨i, hi⟩ := hsep φ.1 φ.2 ψ.1 ψ.2 (fun he => hne (Subtype.ext he)) (fun i => wave (β i)) fun i => wave_norm _
    have h2 := ℓ.close_of_near hm hR h0 (hP φ.1 φ.2).1 (hP ψ.1 ψ.2).1 hβ i
    have h3 : n ^ᵣ (-(100 * E.γ)) ≤ δ := hn.mono (by expo E)
    have h4 : ∀ χ ∈ P, m * energyOf (ℓ.law q).weight χ ≤ 2 * (m * δ) := fun χ hχ => by
      have h5 := mul_le_mul_of_nonneg_left ((hen χ hχ).trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) hm'.le
      have h6 : 0 < m * δ := by positivity
      linarith
    have h5 : hotC * (2 * δ) * n ≤ 2 * 10 ^ 8 * (m * δ) := by
      rw [hotC]
      have := mul_le_mul_of_nonneg_left hnm' (by positivity : 0 ≤ 10 ^ 8 * (2 * δ))
      linarith
    have h6 : 10 ^ 12 * δ ≤ c := by
      have h7 := hn.le_inv_const (C := 10 ^ 12 / c) (a := -(E.γ / 3)) hQc (by positivity) (by expo E)
      rw [inv_div, le_div_iff₀ (by norm_num)] at h7
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hm'.le
    have h8 : 0 < m * δ := by positivity
    linarith [h4 φ.1 φ.2, h4 ψ.1 ψ.2]
  have hJ : 1 ≤ J * (E.γ / 3 - η) := by
    have h1 := H.steps
    have h2 : E.γ / 4 ≤ E.γ / 3 - η := by expo E
    have h3 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    nlinarith
  have hJ0 : 0 < J := Nat.pos_of_ne_zero fun h1 => by rw [h1] at hJ; norm_num at hJ
  have h1 := hhot.card_le_family (I := {φ // φ ∈ P}) (fun φ => ℓ.phaseOf hm φ.1) (fun φ => hcost φ.1 φ.2) hfar hJ0 (steps_ok hn H.const₁ hJ)
  rw [Fintype.card_coe] at h1
  have h2 : 8 * 12 ^ J ≤ (n : ℝ) := by
    have := hn.const_le (C := 8 * 12 ^ J) (b := 1) H.const₂ (by expo E)
    rwa [← hn.self] at this
  have h3 : (#P : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h4 : (1 : ℝ) ≤ m := hn.one_le.trans hnm'
    calc (#P : ℝ) ≤ n * n := h1.trans (mul_le_mul_of_nonneg_right h2 hn0.le)
      _ ≤ m * m := mul_le_mul hnm' hnm' hn0.le hm'.le
      _ ≤ m * m * m := le_mul_of_one_le_right (by positivity) h4
      _ = _ := by ring
  exact_mod_cast h3

end

end Duplex.Law
