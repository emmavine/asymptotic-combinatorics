module

public import Duplex.Transfer.Approximate
public import Duplex.Transfer.Test

@[expose] public section

/-!
# The final weights

The weights with the remaining degrees satisfy the short tests. A last correction, smaller than all of them by a power of `n`, gives the
congruences for all the phases of the list together.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Duplex.Signature Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- A point of the circle of small norm is close to an integer. -/
theorem exists_int_near {x r : ℝ} (h : ‖(x : UnitAddCircle)‖ ≤ r) : ∃ z : ℤ, |x - z| ≤ r :=
  ⟨round x, by rwa [UnitAddCircle.norm_eq] at h⟩

/-- The number of steps of the transfer, for `p` phases and the grid of order `n ^ 22`. -/
def steps (n p : ℕ) : ℕ := 22 * p * (Nat.log 2 n + 1) + 1

theorem grid_lt (n p : ℕ) : (n ^ 22) ^ p < 2 ^ steps n p := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  calc (n ^ 22) ^ p = n ^ (22 * p) := by rw [← pow_mul]
    _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (22 * p) := Nat.pow_le_pow_left h1.le _
    _ = 2 ^ (22 * p * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

theorem steps_le {η Q : ℝ} (h : Large η Q n) (hQ : 100 ≤ Q) {p : ℕ} (hp : (p : ℝ) ≤ n ^ᵣ (2 * η)) :
    (steps n p : ℝ) ≤ n ^ᵣ (5 * η) := by
  have hη := h.eta
  have h1 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by have := h.one; omega)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h5 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    nlinarith
  have h2 : (Nat.log 2 n : ℝ) + 1 ≤ 2 * n ^ᵣ η := by linarith [h.log]
  have h3 : (p : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ 2 * n ^ᵣ (3 * η) := by
    calc _ ≤ n ^ᵣ (2 * η) * (2 * n ^ᵣ η) := mul_le_mul hp h2 (by positivity) (h.pos _).le
      _ = 2 * n ^ᵣ (3 * η) := by rw [mul_left_comm, h.mul]; congr 2; ring
  have h4 := h.absorb (C := 45) (a := 3 * η) (b := 5 * η) (by linarith) (by linarith)
  have h5 := h.one_le_pow (a := 3 * η) (by linarith)
  rw [steps]
  push_cast
  linarith

variable {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Selection.Output K hL E η Q J h F₀ I} {b : Basis O.layers.last}
  {hQ : E.top + 1000 ≤ Q} {f : Cell n} {T : Finset (Cell n)}

/-- **Weights with the remaining degrees**, for a centre with bounded weights and a patch. -/
theorem exists_first (H : Setting K E η Q J h) (hf : f ∈ O.last.F) (hF : O.Fit f) (ht : Tuning K O.last E h f)
    (hT : Patched O b hQ f T) : ∃ ρ w p : Cell n → ℝ, Density L K.act K.H ρ ∧ (∀ e ∈ K.H, n ^ᵣ (-E.l) ≤ ρ e) ∧
      Tuned K O.last E T ρ w p ∧ ∀ z ∈ O.final.space, |∑ e ∈ dom K O.last, (phi L f e - p e) * z e| ≤
        n ^ᵣ (-1 - E.b / 40) * qnorm L (dom K O.last) z := by
  have hFr : O.final.F = frame K O.last := O.frame_eq
  have hFL : O.final.F.L = L := by rw [hFr, frame_L]
  have hFC : O.final.F.C = dom K O.last := by rw [hFr, frame_C]
  have hV : O.final.space = small K E O.last O.final.δ O.final.p := by
    change O.final.F.plane _ _ _ = _
    rw [hFr]
  have h1 : ∀ z ∈ small K E O.last O.final.δ O.final.p, ∀ x,
      ∑ e ∈ dom K O.last with x ∈ latin L e, |z e| ≤ 3 * qnorm L (dom K O.last) z * b.charge x := fun z hz x => by
    have h2 : ∑ e ∈ O.final.F.C with x ∈ latin O.final.F.L e, |z e| ≤ 3 * qnorm O.final.F.L O.final.F.C z * b.charge x :=
      sum_le_charge b (by rw [← hV] at hz; exact hz) x
    rwa [hFL, hFC] at h2
  have h2 : ∀ z ∈ small K E O.last O.final.δ O.final.p,
      norm₁ (dom K O.last) z ≤ n ^ᵣ (atom E η + η) * qnorm L (dom K O.last) z := fun z hz => by
    have h3 := norm_of_plane O.final (by rw [← hV] at hz; exact hz)
    rwa [hFL, hFC] at h3
  obtain ⟨ρ, w, p, h3, h4, -, h5, h6⟩ := exists_weights O.sizes H hf hF ht O.line (hT.hole H) hT.charge_le h1 h2
  exact ⟨ρ, w, p, h3, h4, h5, fun z hz => h6 z (by rwa [← hV])⟩

/-- **The weights in accordance with the phases.** -/
theorem exists_output (H : Setting K E η Q J h) (hf : f ∈ O.last.F) (hF : O.Fit f) (ht : Tuning K O.last E h f)
    (hT : Patched O b hQ f T) : ∃ ρ q, Output O f T ρ q := by
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hn0 := hn.n_pos
  have hFr : O.final.F = frame K O.last := O.frame_eq
  have hFL : O.final.F.L = L := by rw [hFr, frame_L]
  have hFC : O.final.F.C = dom K O.last := by rw [hFr, frame_C]
  obtain ⟨ρ, w₀, p, hρ, hlow, hp, hpz⟩ := exists_first H hf hF ht hT
  set D := trim L (dom K O.last) (full L O.last.X T) with hD
  have hDC : D ⊆ dom K O.last := filter_subset _ _
  let z (i : Fin O.final.p) : Cell n → ℝ := O.final.F.sect (O.final.δ i)
  let t (i : Fin O.final.p) : UnitAddCircle := ∑ v, cap L T v • O.final.F.corr (O.final.φ i) (O.final.δ i) v -
    ((∑ e ∈ dom K O.last, p e * z i e : ℝ) : UnitAddCircle)
  set l := steps n O.final.p with hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hlen : (O.final.p : ℝ) ≤ n ^ᵣ (2 * η) := O.final.stage.length_power
  have hl1 : (l : ℝ) ≤ n ^ᵣ (5 * η) := steps_le hn (by linarith [H.Q_large]) hlen
  have hl2 : (l : ℝ) ^ 2 ≤ n ^ᵣ (10 * η) := hn.le_pow 2 hl1 hl0 (by push_cast; linarith)
  have hB : 0 < n ^ᵣ (1 + E.γ) := hn.pos _
  obtain ⟨w, h1, h2, h3, h4⟩ := approximateTransfer (Fin O.final.p) (Cell n) (Letter n) (latin L) D (fun i e => z i e)
    (n ^ᵣ (1 + E.γ) / 4) (n ^ᵣ 21) (n ^ 22) l (fun i => rep (t i)) (by positivity) (hn.one_le_pow (by norm_num)) (by
      rw [Fintype.card_fin]
      push_cast
      rw [hn.npow 22]
      refine hn.le_mul (a := 3 * η) (b := 21) (hn.le_const_mul (by linarith [H.Q_large]) hlen (Nat.cast_nonneg _) (by linarith)) le_rfl
        (hn.pos _).le ?_
      push_cast
      expo E)
    (pow_pos (by have := hn.one; omega) _) (by rw [Fintype.card_fin]; exact grid_lt n _) (fun a _ β hβ => by
      have h5 : qnorm L D (icomb O.final.δ O.final.p a) < n ^ᵣ (1 + E.γ) / 4 := by
        have h6 : qnorm L D (icomb O.final.δ O.final.p a) = qnorm L D (∑ i, (a i : ℝ) • z i) := by
          refine qnorm_congr (b := O.final.F.spot (icomb O.final.δ O.final.p a)) fun e he => ?_
          have h7 := Frame.eq_sect_add (F := O.final.F) (by rw [hFC]; exact hDC he) (icomb O.final.δ O.final.p a)
          have h8 : O.final.F.sect (icomb O.final.δ O.final.p a) = ∑ i, (a i : ℝ) • z i := by
            rw [icomb_apply, map_sum]
            exact sum_congr rfl fun i _ => map_smul _ _ _
          rw [h8] at h7
          rw [h7]
          congr 2
          rw [hFL]
        rw [h6]
        refine (qnorm_le _ β).trans_lt (lt_of_eq_of_lt (sum_congr rfl fun e _ => ?_) hβ)
        rw [Pi.sub_apply, Finset.sum_apply, add_apply, cellSum]
        simp only [Pi.smul_apply, smul_eq_mul]
      refine exists_int_near (le_of_eq_of_le ?_ (short_test H hf hT hpz a h5))
      congr 1
      rw [coe_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, coe_rep])
  have hw : ∀ e, |w e| ≤ n ^ᵣ (-1 - E.γ / 2 - η) := fun e => by
    refine (h3 e).trans ?_
    have h5 : 4 * (l : ℝ) ^ 2 ≤ n ^ᵣ (11 * η) := hn.le_const_mul (by linarith [H.Q_large]) hl2 (by positivity) (by linarith)
    have h6 : n ^ᵣ (1 + E.γ - η) ≤ n ^ᵣ (1 + E.γ) / 4 := by
      have := hn.ge_const_mul (C := 1 / 4) (a := 1 + E.γ) (c := 1 + E.γ - η) (by norm_num; linarith [H.Q_large]) (by norm_num) le_rfl
        (by linarith)
      linarith
    exact hn.le_div h5 h6 (by expo E)
  have hpD : ∀ e ∉ dom K O.last, p e = 0 := fun e he => hp.off e fun h => he (hDC h)
  refine ⟨ρ, fun e => p e + w e, ⟨hf, hT.disj, hT.hole H, hT.few, hρ, hlow, fun e he => ?_, fun v => ?_, fun e he => ?_,
    fun e => ?_, fun e he => ?_, fun i hi => ?_⟩⟩
  · simp only [hp.off e he, h1 e he, add_zero]
  · have h5 : ∑ e with v ∈ latin L e, w e = 0 := by
      rw [← h2 v]
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      rw [mem_part, mem_part]
    rw [sum_add_distrib, hp.sum, h5, add_zero]
  · have h5 := hn.ge_sub (c := -1 - 9 * E.l) (hp.ge e he) (le_refl (n ^ᵣ (-1 - E.γ / 2 - η))) (by expo E) (by expo E)
    have h6 := (abs_le.mp (hw e)).1
    change _ ≤ p e + w e
    linarith
  · exact hn.le_add (hp.le e) ((le_abs_self _).trans (hw e)) (by expo E) (by expo E)
  · have h5 := hp.form e he
    have h6 := hw e
    have h7 := abs_add_le (p e - shape L T ρ e) (w e)
    change |p e + w e - _| ≤ _
    rw [show p e + w e - shape L T ρ e = p e - shape L T ρ e + w e by ring]
    refine h7.trans (hn.le_add (a := -1 - E.γ / 2 - η) (h5.trans (hn.mono (by expo E))) h6 (by linarith) (by linarith))
  · obtain ⟨m, hm⟩ := h4 ⟨i, hi⟩
    have h5 : ∑ e, p e * z ⟨i, hi⟩ e = ∑ e ∈ dom K O.last, p e * z ⟨i, hi⟩ e :=
      (sum_subset (subset_univ _) fun e _ he => by rw [hpD e he, zero_mul]).symm
    have h6 : ((∑ e, (p e + w e) * O.final.F.sect (O.final.δ i) e : ℝ) : UnitAddCircle) -
        ∑ v, cap L T v • O.final.F.corr (O.final.φ i) (O.final.δ i) v =
        ((∑ e, w e * z ⟨i, hi⟩ e - rep (t ⟨i, hi⟩) - m : ℝ) : UnitAddCircle) := by
      have h7 : ((m : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp⟩
      have h8 : ∑ e, (p e + w e) * O.final.F.sect (O.final.δ i) e =
          ∑ e ∈ dom K O.last, p e * z ⟨i, hi⟩ e + ∑ e, w e * z ⟨i, hi⟩ e := by
        rw [← h5, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => add_mul _ _ _
      rw [h8, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_sub, h7, coe_rep, sub_zero]
      simp only [t]
      abel
    rw [h6]
    refine ((norm_coe_le _).trans hm).trans ?_
    have h7 : 8 * (l : ℝ) ^ 2 + 1 ≤ n ^ᵣ (12 * η) := by
      have h8 := hn.absorb (C := 9) (a := 10 * η) (b := 12 * η) (by linarith [H.Q_large]) (by linarith)
      have h9 := hn.one_le_pow (a := 10 * η) (by linarith)
      linarith
    exact hn.le_div h7 le_rfl (by expo E)

end

end Duplex.Transfer
