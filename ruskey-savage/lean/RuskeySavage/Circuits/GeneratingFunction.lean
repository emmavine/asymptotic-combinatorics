module

public import RuskeySavage.Circuits.Kernel
public import RuskeySavage.Statements.Circuits

@[expose] public section

/-!
# Circuits: the generating function of the loop erasure
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Circuits

open Finset Matrix SimpleGraph RuskeySavage Filter Topology Combined.Proofs

section Aux

variable {α : Type} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}

lemma det_pos (h : Sub A) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : 0 < (1 - z • A).det := by
  by_contra hc
  rw [not_lt] at hc
  have hcont : Continuous fun s : ℝ => (1 - s • A).det :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have : (0 : ℝ) ∈ (fun s : ℝ => (1 - s • A).det) '' Set.Icc 0 z :=
    intermediate_value_Icc' hz0 hcont.continuousOn ⟨hc, by simp⟩
  obtain ⟨s, hs, hs0⟩ := this
  exact det_ne h (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt hz1) hs0

lemma summable_logS (h : Sub A) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun k : ℕ => z ^ (k + 1) * (A ^ (k + 1)).trace / (k + 1) := by
  refine Summable.of_nonneg_of_le (fun k => div_nonneg
    (mul_nonneg (pow_nonneg hz0 _) (h.trace_nonneg _)) (by positivity)) (fun k => ?_)
    ((summable_geometric_of_lt_one hz0 hz1).mul_right (Fintype.card α : ℝ))
  refine (div_le_self (mul_nonneg (pow_nonneg hz0 _) (h.trace_nonneg _))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans ?_
  exact mul_le_mul (pow_le_pow_of_le_one hz0 hz1.le (by omega)) (h.trace_le _) (h.trace_nonneg _)
    (pow_nonneg hz0 _)

/-- The truncated traces give the generating function within a factor two. -/
lemma gen_bounds (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {l : List α}
    (hl : l ∈ paths univ u) (J : ℕ) {η : ℝ} (hη : 0 ≤ η) (hηJ : ∀ i, J < i → ∀ x, (A ^ i) x x ≤ η)
    (hsmall : 2 * l.toFinset.card * η * (1 - z)⁻¹ ≤ 1 / 2) :
    Real.exp (Tr J z A - Tr J z (res A l.toFinsetᶜ)) * wl A u z l ≤ gen A u z l univ ∧
      gen A u z l univ ≤ 2 * (Real.exp (Tr J z A - Tr J z (res A l.toFinsetᶜ)) * wl A u z l) := by
  set C := l.toFinset with hC
  set R := res A Cᶜ with hR
  have hRs : Sub R := h.res _
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have dA := det_pos h hz0 hz1
  have dR := det_pos hRs hz0 hz1
  set d : ℕ → ℝ := fun k => z ^ (k + 1) * (A ^ (k + 1)).trace / (k + 1) -
    z ^ (k + 1) * (R ^ (k + 1)).trace / (k + 1) with hd
  have hds : Summable d := (summable_logS h hz0 hz1).sub (summable_logS hRs hz0 hz1)
  set Λ := logS A z - logS R z with hΛ
  have hΛd : Λ = ∑' k, d k := by
    rw [hΛ, logS, logS, ← (summable_logS h hz0 hz1).tsum_sub (summable_logS hRs hz0 hz1)]
  have hgen : gen A u z l univ = wl A u z l * Real.exp Λ := by
    have h1 := gen_eq h u hz0 hz1 l univ u (mem_univ u) hl
    rw [res_univ, ← compl_eq_univ_sdiff, ← hC, ← hR] at h1
    have h2 : (1 - z • R).det = (1 - z • A).det * Real.exp Λ := by
      have e1 := log_det h hz0 hz1
      have e2 := log_det hRs hz0 hz1
      have : Λ = Real.log (1 - z • R).det - Real.log (1 - z • A).det := by
        rw [e1, e2, hΛ]; ring
      rw [this, Real.exp_sub, Real.exp_log dR, Real.exp_log dA]
      field_simp
    rw [h2] at h1
    exact mul_right_cancel₀ dA.ne' (by rw [h1]; ring)
  have hT : Tr J z A - Tr J z R = ∑ k ∈ range J, d k := by
    unfold Tr
    rw [← sum_sub_distrib, range_eq_Ico, show Icc 1 J = Ico (0 + 1) (J + 1) from by
      ext; simp [Nat.lt_succ_iff], ← sum_Ico_add' _ 0 J 1]
    exact sum_congr rfl fun k _ => by simp only [hd]; push_cast; ring
  have hsplit : Λ - (Tr J z A - Tr J z R) = ∑' k, d (k + J) := by
    rw [hT, hΛd, ← hds.sum_add_tsum_nat_add J]; ring
  have htd := fun k => trace_diff h Cᶜ (k + 1) (by omega)
  have hd0 : ∀ k, 0 ≤ d k := fun k => by
    simp only [hd]
    rw [← sub_div, ← mul_sub]
    exact div_nonneg (mul_nonneg (pow_nonneg hz0 _) (htd k).1) (by positivity)
  have hdle : ∀ k, d (k + J) ≤ z ^ k * (2 * C.card * η) := by
    intro k
    have h1 := (htd (k + J)).2
    rw [compl_compl] at h1
    have h2 : ∑ v ∈ C, (A ^ (k + J + 1)) v v ≤ C.card * η := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hηJ _ (by omega) v
    simp only [hd]
    rw [← sub_div, ← mul_sub, div_le_iff₀ (by positivity)]
    have h3 : (A ^ (k + J + 1)).trace - (R ^ (k + J + 1)).trace ≤
        2 * ((k + J + 1 : ℕ) : ℝ) * (C.card * η) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : z ^ (k + J + 1) ≤ z ^ k := pow_le_pow_of_le_one hz0 hz1.le (by omega)
    refine (mul_le_mul h4 h3 (htd (k + J)).1 (pow_nonneg hz0 _)).trans_eq ?_
    push_cast; ring
  have hlow : 0 ≤ ∑' k, d (k + J) := tsum_nonneg fun k => hd0 _
  have hup : ∑' k, d (k + J) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    rw [mul_comm (2 * _ * η), ← tsum_geometric_of_lt_one hz0 hz1, ← tsum_mul_right]
    exact Summable.tsum_le_tsum hdle ((summable_nat_add_iff J).2 hds)
      ((summable_geometric_of_lt_one hz0 hz1).mul_right _)
  have hw := wl_nonneg h u hz0 l
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  rw [hgen, mul_comm (wl A u z l)]
  refine ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hw, ?_⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw
  refine (Real.exp_le_exp.2 (show Λ ≤ 1 / 2 + (Tr J z A - Tr J z R) by linarith)).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

/-- One step of the walk from the first element of a circuit. -/
lemma gen_cons (h : Sub A) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {u r : α} {rest : List α}
    (hl : u :: r :: rest ∈ paths univ u) (hr : r :: rest ∈ paths (univ.erase u) r) :
    gen A u z (u :: r :: rest) univ =
      z * A u r * (gfM A z u u * gen A u z (r :: rest) (univ.erase u)) := by
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have dA := det_pos h hz0 hz1
  have h1 := gen_eq h u hz0 hz1 _ univ u (mem_univ u) hl
  have hr' : r ∈ univ.erase u := (mem_paths.1 hr).2.2 r (by simp)
  have h2 := gen_eq h u hz0 hz1 _ (univ.erase u) r hr' hr
  have e : (univ.erase u) \ (r :: rest).toFinset = univ \ (u :: r :: rest).toFinset := by
    ext x; simp [and_assoc]
  rw [e, cofactor h hz (mem_univ u), res_univ] at h2
  rw [res_univ, wl] at h1
  exact mul_right_cancel₀ dA.ne' (by rw [h1]; linear_combination -(z * A u r) * h2)

end Aux

section Cube

variable {β ρ : Type*} [Fintype β] [DecidableEq β] {n : ℕ} {c₀ : ℝ}

lemma card_nbr_le (p : β → V n) (hf : ∀ x, ((univ.filter fun v => p v = x).card : ℝ) ≤ c₀) (x : V n)
    (s : Finset β) (hs : ∀ v ∈ s, (Q n).Adj x (p v)) : (s.card : ℝ) ≤ n * c₀ := by
  have h1 : s ⊆ (univ : Finset (Fin n)).biUnion fun i => univ.filter fun v => p v = fl i x := by
    intro v hv
    obtain ⟨i, hi⟩ := adj_iff_flip.1 (hs v hv)
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  calc (s.card : ℝ) ≤ ∑ i : Fin n, ((univ.filter fun v => p v = fl i x).card : ℝ) := by
        exact_mod_cast h2
    _ ≤ ∑ _i : Fin n, c₀ := sum_le_sum fun i _ => hf _
    _ = n * c₀ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Cube

section Exc

variable {α : Type*} [Fintype α] [DecidableEq α] {B : Matrix α α ℝ}

/-- Contraction for `j ≤ J`, small entries afterwards. -/
lemma sum_powers_le (h : Dbl B) (S E : Finset α) (J N : ℕ) {η θ : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ j, J ≤ j → ∀ u v, (B ^ j) u v ≤ η)
    (hone : ∑ u, (∑ v ∈ S, B u v) ^ 2 ≤ θ) :
    ∑ j ∈ Icc 1 N, ∑ u ∈ E, ∑ v ∈ S, (B ^ j) u v ≤
      J * Real.sqrt (E.card * θ) + N * (E.card * (S.card * η)) := by
  set s := Real.sqrt (E.card * θ) with hs
  have hbound : ∀ j ∈ Icc 1 N, ∑ u ∈ E, ∑ v ∈ S, (B ^ j) u v ≤
      (if j ≤ J then s else 0) + E.card * (S.card * η) := by
    intro j hj
    have hj1 := (mem_Icc.1 hj).1
    have h0 : 0 ≤ (E.card : ℝ) * (S.card * η) := by positivity
    split_ifs with hjJ
    · refine le_add_of_le_of_nonneg ?_ h0
      set y : α → ℝ := fun u => ∑ v ∈ S, (B ^ j) u v with hy
      have hy2 : ∑ u, y u ^ 2 ≤ θ := by
        have e : ∀ u, y u = ∑ w, (B ^ (j - 1)) u w * ∑ v ∈ S, B w v := by
          intro u
          simp only [hy, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← Matrix.mul_apply, ← pow_succ, Nat.sub_add_cancel hj1]
        simp only [e]
        exact ((h.pow (j - 1)).sq_le _).trans hone
      have hcs := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) y
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
      refine Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun _ _ _ => sq_nonneg _).trans hy2
    · rw [zero_add, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u _ => ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hsmall j (by omega) u v
  refine (sum_le_sum hbound).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (Real.sqrt_nonneg _)
  refine (card_le_card (t := Icc 1 J) fun j hj => ?_).trans (by simp)
  obtain ⟨h1, h2⟩ := mem_filter.1 hj
  exact mem_Icc.2 ⟨(mem_Icc.1 h1).1, h2⟩

end Exc

end Combined.Circuits
