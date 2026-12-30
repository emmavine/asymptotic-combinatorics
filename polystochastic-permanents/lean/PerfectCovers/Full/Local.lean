module

public import PerfectCovers.Full.FixedDegree
public import PerfectCovers.Full.Reduction

@[expose] public section

/-! Uniform summation and the phase of a full sector. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Reveal NearTransversals.Words Real Filter

namespace Full

variable {n j k : ℕ} {u a : Point n} {lam β R : ℝ} {w : Array3 n}
    {p : Parameters} {s : Savings}

open scoped Topology

theorem degree_sum (f : (j : ℕ) → (Fin j → Choice3) → ℂ) {C : ℝ}
    (h : ∀ r, ‖f j r‖ ≤ C * (1/8)^j) :
    ‖∑ r, f j r‖ ≤ (1/2:ℝ)^j * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun r _ => h r)).trans_eq ?_)
  rw [sum_const,card_univ,choice_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm C,← mul_assoc,← mul_pow]
  norm_num

theorem sum_all (f : (j : ℕ) → (Fin j → Choice3) → ℂ) {C δ : ℝ}
    (hc : 0 ≤ C) (hd : 0 < δ) {J : ℕ} (hj : J ≤ n) (ht : (1/2:ℝ)^J * C ≤ δ/4)
    (low : ∀ j ∈ range J, ∀ r, ‖f j r‖ ≤ δ/4 * (1/8)^j)
    (all : ∀ j ≤ n, ∀ r, ‖f j r‖ ≤ C * (1/8)^j) :
    ‖∑ j ∈ range (n+1), ∑ r, f j r‖ ≤ δ := by
  let m := n+1-J
  have he : J+m = n+1 := Nat.add_sub_of_le (hj.trans (Nat.le_succ n))
  have hs : ‖∑ j ∈ range J, ∑ r, f j r‖ ≤ 2*(δ/4) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j hj => degree_sum f (low j hj))).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (half_sum _) (by positivity)
  have hl : ‖∑ i ∈ range m, ∑ r, f (J+i) r‖ ≤ 2*(δ/4) := by
    have hu (i : ℕ) (hi : i ∈ range m) : ‖∑ r, f (J+i) r‖ ≤ (1/2:ℝ)^i * (δ/4) := by
      have hi' := mem_range.mp hi
      refine (degree_sum f (all (J+i) (by omega))).trans ?_
      rw [pow_add,mul_comm ((1/2:ℝ)^J),mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    refine (norm_sum_le _ _).trans ((sum_le_sum hu).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (half_sum _) (by positivity)
  rw [← he,sum_range_add]
  exact (norm_add_le _ _).trans ((add_le_add hs hl).trans_eq (by ring))

theorem eventual_sum (hs : s.Fits p.α p.ε) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Array3 n, Polystochastic w → ∀ u : Point n, UnitBlocks u →
      ∀ lam : ℝ, Frame w (scaled u) lam → 1-p.ε ≤ lam →
      ‖∑ j ∈ range (n+1), ∑ r : Fin j → Choice3, itemDiff w u lam ⌊p.α*n⌋₊ j r‖ ≤ δ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2*s.cost)
  rw [zero_mul] at ht
  obtain ⟨J,hJ⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity))).exists
  have he : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range J, ∀ w : Array3 n, Polystochastic w →
      ∀ u : Point n, UnitBlocks u → ∀ lam : ℝ, Frame w (scaled u) lam → 1-p.ε ≤ lam → j ≤ n →
      ∀ r : Fin j → Choice3, ‖itemDiff w u lam ⌊p.α*n⌋₊ j r‖ ≤ δ/4 * (1/8)^j :=
    (eventually_all_finset _).mpr (fun j _ => eventual_item hs j (by positivity))
  filter_upwards [eventually_ge_atTop J,he] with n hn h
  intro w hw u hu lam hf hl
  have hc := s.cost_pos
  refine sum_all (itemDiff w u lam ⌊p.α*n⌋₊) (by positivity) hd hn hJ.le ?_ ?_
  · intro j hj
    exact h j hj w hw u hu lam hf hl ((mem_range.mp hj).le.trans hn)
  · intro j hj r
    exact (le_mul_of_one_le_left (norm_nonneg _) (inflation_ge hf.le n)).trans
      (inflated_difference hf hw hu hs hl hj r)

theorem compare_identity (hw : Polystochastic w) (hn : 0 < n) (hu : Stationary w u lam)
    (p : Parameters) :
    part w n p.α u - multiplier u lam * part w n p.α (center n) =
      ∑ j ∈ range (n+1), ∑ r : Fin j → Choice3, itemDiff w u lam ⌊p.α*n⌋₊ j r := by
  rw [full_mixed hu hn,full_mixed (Stationary.center hw hn) hn,scaled_center hn]
  simp only [mixedSum,mul_sum,← sum_sub_distrib,itemDiff]

theorem latin_center (hs : s.Fits p.α p.ε) (hn : 0 < n) {L : Square n} (hL : IsLatin L) :
    ‖part (graph L) n p.α (center n) - (exp (-(1:ℝ)/2) : ℂ)‖ ≤ constantCost s p.α / n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : leading (graph L) n = exp (-(1:ℝ)/2) := by
    rw [leading,graph_kappa hn]
    congr 1
    field_simp
  rw [← he]
  exact central_bound hs (graph_polystochastic hL) hn

theorem local_estimate (hs : s.Fits p.α p.ε) : LocalEstimate p := by
  intro δ hd
  have hd' : 0 < δ/2 := by positivity
  have ht := tendsto_const_div_atTop_nhds_zero_nat (constantCost s p.α)
  filter_upwards [eventually_ge_atTop 1,eventual_sum hs hd',ht.eventually (gt_mem_nhds hd')]
    with n hn hm ht
  intro L hL u hu
  have hw := graph_polystochastic hL
  have hf := hu.1.2.frame hn
  have ha := hm _ hw u hu.1.1.1 _ hf hu.1.1.2
  rw [← compare_identity hw hn hu.1.2] at ha
  have hz : ‖multiplier u ‖form (graph L) u‖‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (inflation_ge hf.le n)).trans
      (inflate_mult hn hu.1.1.1 hf.pos.le hf.le)
  rw [phase,mul_comm (exp _ : ℂ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (multiplier u ‖form (graph L) u‖ * part (graph L) n p.α (center n)) _).trans ?_
  change _ + ‖_ - multiplier u ‖form (graph L) u‖ * (exp (-(1:ℝ)/2) : ℂ)‖ ≤ _
  rw [← mul_sub,norm_mul]
  have hb := (mul_le_of_le_one_left (norm_nonneg _) hz).trans (latin_center hs hn hL)
  exact (add_le_add ha (hb.trans ht.le)).trans_eq (by ring)

end Full

end

end PerfectCovers
