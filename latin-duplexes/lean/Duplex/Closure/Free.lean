module

public import Duplex.Closure.First

@[expose] public section

/-!
# The density when all principal letters are hot

When all principal letters are hot, the domain contains almost all cells. The constant one on the domain has almost the right
sums at the principal letters, and a small additive function corrects them. Hence, if there is no direction, the core satisfies
`Core.Exact`.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {act : Finset (Letter n)} {H : Finset (Cell n)} {ref : Cell n → ℝ} {η Q c σ ω κ : ℝ} {J : ℕ}

theorem abs_cross_le (X : Letter n → ℝ) (e : Cell n) : |cross L X e| ≤ 2 * ∑ v ∈ latin L e, X v ^ 2 := by
  have h1 := sq_cell_le (L := L) X e
  have h2 : 0 ≤ ∑ v ∈ latin L e, X v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [cross, abs_le]
  constructor <;> nlinarith [sq_nonneg (cellSum (latin L) X e)]

/-- A weight close to one at all principal letters has a large spectral gap. -/
theorem gap_of_close {ρ : Cell n → ℝ} {M : ℝ} (h : ∀ v ∈ act, ∑ e with v ∈ latin L e, |ρ e - 1| ≤ M) {X : Letter n → ℝ}
    (hX : ∀ v ∉ act, X v = 0) : |∑ e, (ρ e - 1) * cross L X e| ≤ 2 * M * ∑ v, X v ^ 2 := by
  calc _ ≤ ∑ e, |ρ e - 1| * (2 * ∑ v ∈ latin L e, X v ^ 2) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_cross_le X e) (abs_nonneg _)
    _ = 2 * ∑ e, ∑ v ∈ latin L e, |ρ e - 1| * X v ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [← mul_sum]
        ring
    _ = 2 * ∑ v, X v ^ 2 * ∑ e with v ∈ latin L e, |ρ e - 1| := by
        rw [swap univ fun e v => |ρ e - 1| * X v ^ 2]
        congr 1
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun e _ => mul_comm _ _
    _ ≤ 2 * ∑ v, X v ^ 2 * M := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by norm_num)
        by_cases hv : v ∈ act
        · exact mul_le_mul_of_nonneg_left (h v hv) (sq_nonneg _)
        · rw [hX v hv]
          simp
    _ = _ := by rw [← sum_mul]; ring

/-- **The constant one, corrected.** -/
theorem exists_density (hD : Duplex.Dense L act H ref refGap) (heven : Even act) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10 ^ 10)
    (hloss : ∀ v ∈ act, (#{e | v ∈ latin L e ∧ e ∉ H} : ℝ) ≤ κ * n) (hH : (#Hᶜ : ℝ) ≤ κ * n ^ 2) :
    ∃ ρ, Density L act H ρ ∧ ∀ e ∈ H, |ρ e - 1| ≤ 1 / 20 := by
  have hn := hD.npos
  have hI := hD.square
  obtain ⟨B, hB⟩ := hD.exists_inverse (w := fun _ => 1) hD.low_one fun _ _ => by norm_num
  let ind : Letter n → ℝ := fun v => if v ∈ act then (n : ℝ) else 0
  have hind : ind ∈ balanced act := by
    refine ⟨fun v hv => if_neg hv, fun i j => ?_⟩
    have h1 (i : Fin 3) : ∑ x, ind (i, x) = #{v ∈ act | v.1 = i} * (n : ℝ) := by
      have h2 : #{x | (i, x) ∈ act} = #{v ∈ act | v.1 = i} := by
        refine card_bij (fun x _ => (i, x)) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
          (fun x _ y _ h => (Prod.ext_iff.mp h).2) fun v hv => ?_
        obtain ⟨h3, rfl⟩ := mem_filter.mp hv
        exact ⟨v.2, mem_filter.mpr ⟨mem_univ _, h3⟩, rfl⟩
      simp only [ind]
      rw [← sum_filter, sum_const, nsmul_eq_mul, h2]
    rw [h1, h1, heven i j]
  let y : Letter n → ℝ := ind - sums L H fun _ => 1
  have hy : y ∈ balanced act := Submodule.sub_mem _ hind (hD.sums_balanced _)
  have hyv : ∀ v ∈ act, y v = #{e | v ∈ latin L e ∧ e ∉ H} := fun v hv => by
    have h1 := card_star hI v
    have h2 := card_filter_add_card_filter_not (s := ({e | v ∈ latin L e} : Finset (Cell n))) (· ∈ H)
    rw [filter_filter, filter_filter, h1] at h2
    have h3 : ({e | v ∈ latin L e ∧ e ∈ H} : Finset (Cell n)) = {e ∈ H | v ∈ latin L e} := by
      ext e
      simp [and_comm]
    rw [h3] at h2
    have h4 : (#{e ∈ H | v ∈ latin L e} : ℝ) + #{e | v ∈ latin L e ∧ e ∉ H} = n := by exact_mod_cast h2
    simp only [y, ind, Pi.sub_apply, if_pos hv, sums_apply, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hyb : ∀ v, |y v| ≤ κ * n := fun v => by
    by_cases hv : v ∈ act
    · rw [hyv v hv, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hloss v hv
    · rw [hy.1 v hv, abs_zero]
      positivity
  obtain ⟨-, h1, h2, -⟩ := hB y hy
  have hb : ∀ v, |B y v| ≤ 1 / 100 := fun v => by
    refine (h2 _ hyb v).trans ?_
    have h3 : bound refGap / n * (κ * n) = 70000000 * κ := by
      rw [bound, refGap]
      field_simp
      norm_num
      ring
    rw [h3]
    linarith
  have hcell : ∀ e, |cellSum (latin L) (B y) e| ≤ 1 / 20 := fun e => (abs_cell_le hb e).trans (by norm_num)
  let ρ : Cell n → ℝ := fun e => if e ∈ H then 1 + cellSum (latin L) (B y) e else 0
  have hin : ∀ e ∈ H, ρ e = 1 + cellSum (latin L) (B y) e := fun e he => if_pos he
  have hout : ∀ e ∉ H, ρ e = 0 := fun e he => if_neg he
  have hclose : ∀ e ∈ H, |ρ e - 1| ≤ 1 / 20 := fun e he => by rw [hin e he, add_sub_cancel_left]; exact hcell e
  have hstar : ∀ v ∈ act, ∑ e with v ∈ latin L e, |ρ e - 1| ≤ n / 10 := fun v hv => by
    rw [← sum_filter_add_sum_filter_not _ (· ∈ H), filter_filter, filter_filter]
    have h3 : ∑ e with v ∈ latin L e ∧ e ∈ H, |ρ e - 1| ≤ n * (1 / 20) := by
      refine (sum_le_sum fun e he => hclose e (mem_filter.mp he).2.2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      have h4 := card_le_card (s := ({e | v ∈ latin L e ∧ e ∈ H} : Finset (Cell n))) (t := {e | v ∈ latin L e})
        fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
      rw [card_star hI v] at h4
      exact_mod_cast h4
    have h4 : ∑ e with v ∈ latin L e ∧ e ∉ H, |ρ e - 1| ≤ κ * n := by
      refine le_trans (le_of_eq ?_) (hloss v hv)
      rw [sum_congr rfl fun e he => by rw [hout e (mem_filter.mp he).2.2], sum_const]
      norm_num
    have h5 : κ * n ≤ 1 / 10 ^ 10 * n := by gcongr
    linarith
  refine ⟨ρ, ⟨fun e => ?_, hout, fun v hv => ?_, fun e => ?_, ?_, fun X hX => (gap_of_close hstar hX).trans ?_⟩, hclose⟩
  · by_cases he : e ∈ H
    · have := abs_le.mp (hclose e he)
      linarith
    · rw [hout e he]
  · have h3 : ∑ e with v ∈ latin L e, ρ e = ∑ e ∈ H with v ∈ latin L e, (1 + cellSum (latin L) (B y) e) := by
      simp only [ρ]
      rw [sum_ite, sum_const_zero, add_zero, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      simp [and_comm]
    have h4 := h1 v
    simp only [one_mul] at h4
    rw [h3, sum_add_distrib, h4]
    simp only [y, ind, Pi.sub_apply, if_pos hv, sums_apply]
    ring
  · by_cases he : e ∈ H
    · have := abs_le.mp (hclose e he)
      linarith
    · rw [hout e he]
      norm_num
  · rw [← sum_add_sum_compl H]
    have h3 : ∑ e ∈ H, (ρ e - 1) ^ 2 ≤ (n : ℝ) ^ 2 * (1 / 20) ^ 2 := by
      refine (sum_le_sum fun e he => show (ρ e - 1) ^ 2 ≤ (1 / 20) ^ 2 by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hclose e he) 2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      have h4 := card_le_univ H
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h4
      exact_mod_cast h4
    have h4 : ∑ e ∈ Hᶜ, (ρ e - 1) ^ 2 = (#Hᶜ : ℝ) := by
      rw [sum_congr rfl fun e he => by rw [hout e (mem_compl.mp he)], sum_const]
      norm_num
    have h5 : κ * (n : ℝ) ^ 2 ≤ 1 / 10 ^ 10 * n ^ 2 := by gcongr
    rw [h4]
    have h6 : 0 < (n : ℝ) ^ 2 := by positivity
    linarith
  · have h3 : 0 ≤ ∑ v, X v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ h3
    rw [refGap]
    linarith

/-- The cells outside the domain, when all principal letters are hot. -/
theorem Core.Valid.card_compl {K : Core L} (h : K.Valid σ) (hK : K.hot = K.act) (hL : Large η Q n) :
    (#K.Hᶜ : ℝ) ≤ 4 * n ^ᵣ (1 - σ) * n := by
  have h1 : K.Hᶜ ⊆ ({e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} : Finset (Cell n)) ∪
      ({e | ¬ Disjoint (latin L e) K.actᶜ} : Finset (Cell n)) := fun e he => by
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h2 : ((0, label L 0 e) : Letter n) ∈ K.act
    · exact .inl ⟨not_disjoint_iff.mpr ⟨_, label_mem 0 e, hK ▸ h2⟩, mem_compl.mp he⟩
    · exact .inr (not_disjoint_iff.mpr ⟨_, label_mem 0 e, mem_compl.mpr h2⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch h.dense.square _) _))
  have h3 : (#K.Hᶜ : ℝ) ≤ #{e | ¬ Disjoint (latin L e) K.hot ∧ e ∉ K.H} + #K.actᶜ * n := by exact_mod_cast h2
  have h4 := h.isHot.lost
  have h5 := h.small
  have h6 : n ^ᵣ (-σ) * n = n ^ᵣ (1 - σ) := by
    nth_rw 2 [hL.self]
    rw [hL.mul]
    congr 1
    ring
  have h7 : 3 * n ^ᵣ (-σ) * (n : ℝ) ^ 2 = 3 * n ^ᵣ (1 - σ) * n := by rw [← h6]; ring
  rw [h7] at h4
  have h8 := mul_le_mul_of_nonneg_right h5 hL.n_pos.le
  linarith

/-- **The density of the free case.** -/
theorem Core.Valid.free_density {K : Core L} (h : K.Valid σ) (hK : K.hot = K.act) (hL : Large η Q n) (hQ : 10 ^ 11 ≤ Q)
    (hσ : η ≤ σ) : ∃ ρ, Density L K.act K.H ρ ∧ ∀ e ∈ K.H, |ρ e - 1| ≤ 1 / 20 := by
  have hn := hL.n_pos
  have h1 : 10 ^ 11 * n ^ᵣ (1 - σ) ≤ n := by
    have := hL.absorb (a := 1 - σ) (b := 1) hQ (by linarith)
    rwa [← hL.self] at this
  refine exists_density h.dense h.even (κ := 4 / 10 ^ 11) (by norm_num) (by norm_num) (fun v hv => ?_) ?_
  · refine (Nat.cast_le.mpr (card_le_card fun e he => ?_)).trans ((h.loss v hv).trans (by linarith))
    obtain ⟨h2, h3⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, h2, h3, not_disjoint_iff.mpr ⟨v, h2, hK ▸ hv⟩⟩
  · refine (h.card_compl hK hL).trans ?_
    nlinarith

/-- **The free case**: no direction, all principal letters hot, all cells allowed. -/
theorem Core.Valid.exact_of_free {K : Core L} (h : K.Valid σ) (hK : K.hot = K.act) (hL : Large η Q n) (hQ : 10 ^ 11 ≤ Q)
    (hσ : η ≤ σ) (hc : K.cen = K.H) (h0 : K.NoDirection ω) : K.Exact ω := by
  obtain ⟨ρ, h1, h2⟩ := h.free_density hK hL hQ hσ
  refine ⟨fun e he _ => hc ▸ he, h0, ρ, h1, fun e he => ?_⟩
  have := abs_le.mp (h2 e he)
  norm_num
  linarith

end

end Duplex.Closure
