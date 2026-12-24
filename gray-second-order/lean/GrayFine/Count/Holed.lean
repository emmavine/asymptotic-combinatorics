module

public import GrayFine.Count.Many
public import GrayFine.Count.Analysis
public import GrayFine.Count.Step

/-!
# Lemma 3.3: subgraphs of the cube with prescribed degrees zero, one and two
-/

@[expose] public section

open Finset SimpleGraph Filter
open Real (log exp log_le_log exp_pos exp_le_exp exp_add)
open Gray3.DegreeModel
open RuskeySavage (V)
open scoped Classical

noncomputable section

namespace GrayFine
namespace Holed

variable {d : ℕ}

/-! ## The free energy of smaller cubes -/

lemma beta_bounds (hd : 2 ≤ d) :
    (log d - 1) / 2 + 1 / (4 * d) - 1 / (4 * (d : ℝ) ^ 2) ≤ beta d ∧
      beta d ≤ (log d - 1) / 2 + 1 / (4 * d) + 3 / (4 * (d : ℝ) ^ 2) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < d - 1 := by linarith
    exact this.ne'
  set x : ℝ := 1 / d with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    linarith
  have h := abs_le.mp (log_one_sub_bounds hx0 hx1)
  have elog : Real.log ((d : ℝ) - 1) = Real.log d + Real.log (1 - x) := by
    have e : (d : ℝ) - 1 = d * (1 - x) := by rw [hx]; field_simp
    have p : 1 - x ≠ 0 := by
      have : (0 : ℝ) < 1 - x := by linarith
      exact this.ne'
    rw [e, Real.log_mul h0 p]
  have eb : beta d = (Real.log d + (d - 1) * Real.log (1 - x)) / 2 := by
    unfold beta
    rw [elog]
    ring
  have hm : (0 : ℝ) ≤ d - 1 := by linarith
  have c3 : ((d : ℝ) - 1) * (x ^ 3 / (1 - x)) = x ^ 2 := by
    rw [hx]
    field_simp
  have c2 : ((d : ℝ) - 1) * (x + x ^ 2 / 2) = 1 - 1 / (2 * d) - 1 / (2 * (d : ℝ) ^ 2) := by
    rw [hx]
    field_simp
    ring
  have u := mul_le_mul_of_nonneg_left h.2 hm
  have l := mul_le_mul_of_nonneg_left h.1 hm
  rw [mul_neg, c3] at l
  rw [c3] at u
  rw [mul_add, c2] at u l
  have e1 : 1 / (4 * (d : ℝ)) = (1 / (2 * d)) / 2 := by ring
  have e2 : 1 / (4 * (d : ℝ) ^ 2) = (1 / (2 * (d : ℝ) ^ 2)) / 2 := by ring
  have e3 : 3 / (4 * (d : ℝ) ^ 2) = 3 * (1 / (2 * (d : ℝ) ^ 2)) / 2 := by ring
  have e4 : x ^ 2 = 2 * (1 / (2 * (d : ℝ) ^ 2)) := by rw [hx]; field_simp
  rw [eb, e1, e2, e3]
  rw [e4] at u l
  constructor <;> linarith only [u, l]

/-- (3.2): the free energy of `Q j` against that of `Q d`. -/
theorem fdiff (hlo : PerfectMatchingLower) (hup : PerfectMatchingUpper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → j ≤ d →
      ((d : ℝ) - j) * (1 / (2 * d) - C * log d / d ^ 2) ≤ freeEnergy d - freeEnergy j := by
  obtain ⟨C1, d1, h1⟩ := hup
  set C2 := max C1 0 with hC2
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have small : ∀ᶠ j : ℕ in atTop, C2 * log j / (j : ℝ) ^ 2 ≤ 1 / 50 := by
    have t : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have t' := t.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have t'' := (t'.const_mul C2).eventually (Iic_mem_nhds (show C2 * 0 < 1 / 50 by norm_num))
    filter_upwards [t'', eventually_ge_atTop 1] with j hj h1j
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1j
    refine le_trans ?_ hj
    simp only [Function.comp]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.log_nonneg hj1) (by positivity) ?_) hC20
    nlinarith
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp small
  set J := max (max J0 d1) 50 with hJ
  set Mx : ℝ := ∑ i ∈ range J, |freeEnergy i| with hMx
  refine ⟨5 + 4 * C2, by positivity, ?_⟩
  have big : ∀ᶠ d : ℕ in atTop, 2 * Mx + 2 ≤ log d :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _)
  filter_upwards [big, eventually_ge_atTop (max J 3)] with d hbig hd j hj hjd
  have hJd : J ≤ d := le_trans (le_max_left _ _) hd
  have hd3 : 3 ≤ d := le_trans (le_max_right _ _) hd
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hD0 : (0 : ℝ) < d := by linarith
  have hL1 : 1 ≤ log d := by
    rw [Real.le_log_iff_exp_le hD0]
    exact le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) hD)
  have hFd : beta d ≤ freeEnergy d := hlo d (by omega)
  rcases hjd.lt_or_eq with hlt | rfl
  swap
  · simp
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hgap : (1 : ℝ) ≤ d - j := by
    have : (j : ℝ) + 1 ≤ d := by exact_mod_cast hlt
    linarith
  have hbd := beta_bounds (d := d) (by omega)
  have hsq : 0 ≤ (5 + 4 * C2) * log d / d ^ 2 := by
    have : 0 ≤ log d := by linarith
    positivity
  rcases lt_or_ge j J with hjJ | hjJ
  · -- small `j`: the free energy of `Q d` alone is enough
    have h2 : freeEnergy j ≤ Mx := by
      refine le_trans (le_abs_self _) ?_
      exact single_le_sum (f := fun i => |freeEnergy i|) (fun i _ => abs_nonneg _) (mem_range.mpr hjJ)
    have h3 : ((d : ℝ) - j) * (1 / (2 * d) - (5 + 4 * C2) * log d / d ^ 2) ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hsq) (by linarith)) ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have h4 : (log d - 1) / 2 ≤ freeEnergy d := by
      refine le_trans ?_ (hbd.1.trans hFd)
      have : 1 / (4 * (d : ℝ) ^ 2) ≤ 1 / (4 * d) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    linarith
  have hj50 : 50 ≤ j := le_trans (le_max_right _ _) hjJ
  have hjJ0 : J0 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hjJ
  have hjd1 : d1 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjJ
  have hjR50 : (50 : ℝ) ≤ j := by exact_mod_cast hj50
  have hj0 : (0 : ℝ) < j := by linarith
  have hlj : 0 ≤ log j := Real.log_nonneg hjR
  have hsm := hJ0 j hjJ0
  have hFj : freeEnergy j ≤ beta j + C2 * log j / (j : ℝ) ^ 2 := by
    refine (h1 j hjd1).trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlj) (sq_nonneg _)
  have hbj := (beta_bounds (d := j) (by omega)).2
  have hlog : ((d : ℝ) - j) / d ≤ log d - log j := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < d / j from div_pos hD0 hj0)
    rw [Real.log_div hD0.ne' hj0.ne', inv_div] at h
    have e : ((d : ℝ) - j) / d = 1 - j / d := by field_simp
    rw [e]
    exact h
  have main : (log d - log j) / 2 + 1 / (4 * d) - 1 / (4 * j) - 3 / (4 * (j : ℝ) ^ 2) - 1 / (4 * (d : ℝ) ^ 2)
      - C2 * log j / (j : ℝ) ^ 2 ≤ freeEnergy d - freeEnergy j := by
    have := hbd.1.trans hFd
    linarith only [this, hFj, hbj]
  have half : ((d : ℝ) - j) / (2 * d) = ((d - j) / d) / 2 := by ring
  rcases le_or_gt d (2 * j) with h2j | h2j
  · -- `j` close to `d`
    have h2jR : (d : ℝ) ≤ 2 * j := by exact_mod_cast h2j
    refine le_trans ?_ main
    have t1 : 1 / (4 * (j : ℝ)) - 1 / (4 * d) ≤ (d - j) * (1 / (2 * (d : ℝ) ^ 2)) := by
      have e : 1 / (4 * (j : ℝ)) - 1 / (4 * d) = (d - j) * (1 / (4 * d * j)) := by
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by linarith)
      nlinarith
    have inv : 1 / (j : ℝ) ^ 2 ≤ 4 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have t2 : 3 / (4 * (j : ℝ) ^ 2) + 1 / (4 * (d : ℝ) ^ 2) ≤ (d - j) * (4 / (d : ℝ) ^ 2) := by
      have e1 : 3 / (4 * (j : ℝ) ^ 2) = 3 / 4 * (1 / (j : ℝ) ^ 2) := by ring
      have e2 : 1 / (4 * (d : ℝ) ^ 2) = 1 / 16 * (4 / (d : ℝ) ^ 2) := by ring
      have p : 0 ≤ 4 / (d : ℝ) ^ 2 := by positivity
      have := le_mul_of_one_le_left p hgap
      rw [e1, e2]
      linarith only [inv, this, p]
    have t3 : C2 * log j / (j : ℝ) ^ 2 ≤ (d - j) * (4 * C2 * log d / d ^ 2) := by
      have h3 : C2 * log j ≤ C2 * log d :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hj0 (by exact_mod_cast hlt.le)) hC20
      have h4 : C2 * log j / (j : ℝ) ^ 2 ≤ C2 * log d * (4 / (d : ℝ) ^ 2) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul h3 inv (by positivity) (mul_nonneg hC20 (by linarith))
      refine h4.trans ?_
      have e : C2 * log d * (4 / (d : ℝ) ^ 2) = 4 * C2 * log d / d ^ 2 := by ring
      rw [e]
      exact le_mul_of_one_le_left (by
        have : 0 ≤ log d := by linarith
        positivity) hgap
    have sum : 1 / (2 * (d : ℝ) ^ 2) + 4 / (d : ℝ) ^ 2 + 4 * C2 * log d / d ^ 2 ≤
        (5 + 4 * C2) * log d / d ^ 2 := by
      have e : 1 / (2 * (d : ℝ) ^ 2) + 4 / (d : ℝ) ^ 2 + 4 * C2 * log d / d ^ 2 =
          (9 / 2 + 4 * C2 * log d) / d ^ 2 := by ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    have := mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ d - j by linarith)
    have e : ((d : ℝ) - j) * (1 / (2 * d) - (5 + 4 * C2) * log d / d ^ 2) =
        (d - j) / (2 * d) - (d - j) * ((5 + 4 * C2) * log d / d ^ 2) := by ring
    rw [e, half]
    rw [mul_add, mul_add] at this
    linarith only [this, t1, t2, t3, hlog]
  · -- `j` far from `d`
    have h2jR : 2 * (j : ℝ) ≤ d := by exact_mod_cast h2j.le
    have far : ((d : ℝ) - j) / d / 2 + 9 / 100 ≤ (log d - log j) / 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < d / j / 2 from div_pos (div_pos hD0 hj0) two_pos)
      rw [Real.log_div (div_pos hD0 hj0).ne' two_ne_zero, Real.log_div hD0.ne' hj0.ne', inv_div, div_div_eq_mul_div] at h
      have e : ((d : ℝ) - j) / d = 1 - j / d := by field_simp
      have e2 : 2 * (j : ℝ) / d = 2 * (j / d) := by ring
      have h3 : (j : ℝ) / d ≤ 1 / 2 := by
        rw [div_le_iff₀ hD0]
        linarith
      have := Real.log_two_gt_d9
      rw [e2] at h
      rw [e]
      linarith only [h, h3, this]
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hsq) (by linarith)) (le_trans ?_ main)
    have e : ((d : ℝ) - j) * (1 / (2 * d)) = (d - j) / d / 2 := by ring
    have a : 1 / (4 * (j : ℝ)) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b : 3 / (4 * (j : ℝ) ^ 2) ≤ 3 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have c : 1 / (4 * (d : ℝ) ^ 2) ≤ 1 / 10000 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have p : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
    rw [e]
    linarith only [far, a, b, c, p, hsm]

/-! ## Matchings of a subgraph of the cube -/

lemma val_eq (G : SimpleGraph (V d)) (v : V d) :
    RuskeySavage.Win.val G v = (univ.filter fun w => G.Adj v w).card := by
  unfold RuskeySavage.Win.val
  congr 1

lemma card_cube (v : V d) : (univ.filter fun w => (Q d).Adj v w).card = d := by
  have h := deg_eq_card (le_refl (Q d)) v
  have e : (univ.filter fun i => (Q d).Adj v (RuskeySavage.flip i v)) = univ :=
    filter_true_of_mem fun i _ => RuskeySavage.adj_flip i v
  have e' : deg (Q d) v = (univ.filter fun w => (Q d).Adj v w).card := by
    unfold deg
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  rw [← e', h]
  refine (congrArg card ?_).trans ((card_univ).trans (Fintype.card_fin d))
  convert e

lemma pm_sum {G : SimpleGraph (V d)} (hG : G ≤ Q d) (T : Finset (V d)) (hp : 0 < (covering G T).card) :
    log (covering G T).card ≤ ∑ v ∈ T, freeEnergy (RuskeySavage.Win.val (restrictTo G T) v) := by
  have hle : restrictTo G T ≤ Q d := le_trans (restrict_sub G T) hG
  have bound : ((covering G T).card : ℝ) ≤
      ∏ v ∈ T, (PM (Gray3.Q (RuskeySavage.Win.val (restrictTo G T) v)) : ℝ) ^
        ((2 : ℝ) ^ (RuskeySavage.Win.val (restrictTo G T) v))⁻¹ := by
    rw [covering_restrict]
    have hh := mass_bound hle (fun v => fix_nonneg (target T v))
    rw [mass_factors, profile] at hh
    apply hh.trans_eq
    conv_rhs =>
      lhs
      rw [← univ_inter T]
    rw [← prod_ite_mem]
    exact prod_congr rfl fun v _ => by
      rw [mass_target]
      split <;> simp
  have h : ∀ v ∈ T, (0 : ℝ) < PM (Gray3.Q (RuskeySavage.Win.val (restrictTo G T) v)) := by
    intro v hv
    exact_mod_cast pm_pos (val_restrict_pos hp hv)
  have he := Real.log_le_log (by exact_mod_cast hp) bound
  rw [Real.log_prod (fun v hv => (Real.rpow_pos_of_pos (h v hv) _).ne')] at he
  exact he.trans_eq (sum_congr rfl fun v hv => Real.log_rpow (h v hv) _)

/-- (3.10), with the losses of directions made explicit. -/
lemma cover_bound {κ : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ d → ((d : ℝ) - j) * κ ≤ freeEnergy d - freeEnergy j)
    {G : SimpleGraph (V d)} (hG : G ≤ Q d) (T : Finset (V d)) (loss : V d → ℝ)
    (hloss : ∀ v ∈ T, loss v ≤ (d : ℝ) - (univ.filter fun w => G.Adj v w ∧ w ∈ T).card) :
    ((covering G T).card : ℝ) ≤ exp ((T.card : ℝ) * freeEnergy d - κ * ∑ v ∈ T, loss v) := by
  rcases Nat.eq_zero_or_pos (covering G T).card with h0 | hp
  · rw [h0, Nat.cast_zero]
    exact (exp_pos _).le
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast hp)]
  refine (pm_sum hG T hp).trans ?_
  have e : (T.card : ℝ) * freeEnergy d - κ * ∑ v ∈ T, loss v = ∑ v ∈ T, (freeEnergy d - κ * loss v) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
  rw [e]
  refine sum_le_sum fun v hv => ?_
  set j := RuskeySavage.Win.val (restrictTo G T) v with hj
  have j1 : 1 ≤ j := val_restrict_pos hp hv
  have ej : j = (univ.filter fun w => G.Adj v w ∧ w ∈ T).card := by
    rw [hj, val_eq]
    congr 1
    refine filter_congr fun w _ => ?_
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩
  have jd : j ≤ d := by
    rw [ej]
    refine le_trans (card_le_card fun w hw => ?_) (card_cube v).le
    exact mem_filter.mpr ⟨mem_univ _, hG (mem_filter.mp hw).2.1⟩
  have h1 := hF j j1 jd
  have h2 := mul_le_mul_of_nonneg_left (hloss v hv) hκ
  rw [← ej] at h2
  linarith only [h1, h2]

/-! ## The edges from a set to its complement -/

lemma boundary_loss (Z : Finset (V d)) :
    (d : ℝ) * Z.card - 2 * inner Z ≤ ∑ v ∈ Zᶜ, ((Z.filter fun w => (Q d).Adj v w).card : ℝ) := by
  have swap : ∑ v ∈ Zᶜ, (Z.filter fun w => (Q d).Adj v w).card =
      ∑ w ∈ Z, (Zᶜ.filter fun v => (Q d).Adj w v).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => if_congr ((Q d).adj_comm _ _) rfl rfl
  have split : ∀ w ∈ Z, (Zᶜ.filter fun v => (Q d).Adj w v).card + (Z.filter fun v => (Q d).Adj w v).card = d := by
    intro w _
    conv_rhs => rw [← card_cube w]
    rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_compl_left)), ← filter_union, union_comm,
      union_compl]
  have hin : ∑ w ∈ Z, (Z.filter fun v => (Q d).Adj w v).card = 2 * inner Z := by
    have h := (restrictTo (Q d) Z).sum_degrees_eq_twice_card_edges
    unfold inner Gray3.WalkCost.edges
    rw [← h, ← sum_subset (subset_univ Z)]
    · refine sum_congr rfl fun w hw => ?_
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext v
      rw [mem_filter, mem_neighborFinset]
      exact ⟨fun h => ⟨h.2, hw, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩
    · intro w _ hw
      rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_neighborFinset] at hv
      exact hw hv.2.1
  have total : ∑ v ∈ Zᶜ, (Z.filter fun w => (Q d).Adj v w).card + 2 * inner Z = d * Z.card := by
    rw [swap, ← hin, ← sum_add_distrib, sum_congr rfl split, sum_const, smul_eq_mul, mul_comm]
  have t : ((∑ v ∈ Zᶜ, (Z.filter fun w => (Q d).Adj v w).card : ℕ) : ℝ) + 2 * inner Z = d * Z.card := by
    exact_mod_cast total
  rw [Nat.cast_sum] at t
  linarith

lemma inner_mono {Z Z' : Finset (V d)} (h : Z ⊆ Z') : inner Z ≤ inner Z' := by
  unfold inner Gray3.WalkCost.edges
  refine card_le_card (edgeFinset_mono fun u v huv => ?_)
  exact ⟨huv.1, h huv.2.1, h huv.2.2⟩

lemma card_compl_real (Z : Finset (V d)) : (Zᶜ.card : ℝ) = 2 ^ d - Z.card := by
  have h : Zᶜ.card + Z.card = 2 ^ d := by
    rw [card_compl_add_card]
    simp [V]
  have : ((Zᶜ.card : ℕ) : ℝ) + Z.card = 2 ^ d := by exact_mod_cast h
  linarith

/-! ## Pairs of matchings -/

def rest (m : Finset (Sym2 (V d))) : SimpleGraph (V d) := Q d \ fromEdgeSet (m : Set (Sym2 (V d)))

def pairs (T1 T2 : Finset (V d)) : Finset (Σ _ : Finset (Sym2 (V d)), Finset (Sym2 (V d))) :=
  (covering (Q d) T1).sigma fun m => covering (rest m) T2

lemma val_matching {m : Finset (Sym2 (V d))} {T : Finset (V d)} (hm : m ∈ covering (Q d) T) (v : V d) :
    (univ.filter fun w => (fromEdgeSet (m : Set (Sym2 (V d)))).Adj v w).card = if v ∈ T then 1 else 0 := by
  obtain ⟨he, hd⟩ := mem_covering.mp hm
  have e : (fromEdgeSet (m : Set (Sym2 (V d)))).edgeFinset = m := by
    ext x
    rw [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_diff, mem_coe]
    exact ⟨And.left, fun h => ⟨h, (Q d).not_isDiag_of_mem_edgeSet (he x h)⟩⟩
  have h := val_deg (fromEdgeSet (m : Set (Sym2 (V d)))) v
  rw [val_eq] at h
  refine Eq.trans ?_ (h.trans ?_)
  · convert rfl
  · refine (?_ : _ = RuskeySavage.deg m v).trans (hd v)
    congr 1
    convert e

lemma pairs_bound {κ : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ d → ((d : ℝ) - j) * κ ≤ freeEnergy d - freeEnergy j)
    (U W W1 : Finset (V d)) (hUW : Disjoint U W) (hW1 : W1 ⊆ W) :
    ((pairs (U ∪ W1)ᶜ (U ∪ (W \ W1))ᶜ).card : ℝ) ≤
      exp ((2 * 2 ^ d - 2 * U.card - W.card) * freeEnergy d
        - κ * (d * (2 * U.card + W.card) - 4 * inner (U ∪ W) + (2 ^ d - U.card - 2 * W.card))) := by
  set W2 := W \ W1 with hW2
  set T1 := (U ∪ W1)ᶜ with hT1
  set T2 := (U ∪ W2)ᶜ with hT2
  have c1 : ((U ∪ W1).card : ℝ) = U.card + W1.card := by
    exact_mod_cast card_union_of_disjoint (hUW.mono_right hW1)
  have c2 : ((U ∪ W2).card : ℝ) = U.card + W2.card := by
    exact_mod_cast card_union_of_disjoint (hUW.mono_right sdiff_subset)
  have c12 : (W2.card : ℝ) + W1.card = W.card := by exact_mod_cast card_sdiff_add_card_eq_card hW1
  -- the first matching
  set l1 : V d → ℝ := fun v => ((U ∪ W1).filter fun w => (Q d).Adj v w).card with hl1
  have loss1 : ∀ v ∈ T1, l1 v ≤ (d : ℝ) - (univ.filter fun w => (Q d).Adj v w ∧ w ∈ T1).card := by
    intro v _
    have h : ((U ∪ W1).filter fun w => (Q d).Adj v w).card +
        (univ.filter fun w => (Q d).Adj v w ∧ w ∈ T1).card ≤ d := by
      rw [← card_union_of_disjoint]
      · refine le_trans (card_le_card fun w hw => ?_) (card_cube v).le
        rw [mem_union] at hw
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hw with h | h
        exacts [(mem_filter.mp h).2, (mem_filter.mp h).2.1]
      · refine disjoint_left.mpr fun w h h' => ?_
        exact mem_compl.mp (mem_filter.mp h').2.2 (mem_filter.mp h).1
    have : (((U ∪ W1).filter fun w => (Q d).Adj v w).card : ℝ) +
        (univ.filter fun w => (Q d).Adj v w ∧ w ∈ T1).card ≤ d := by exact_mod_cast h
    simp only [hl1]
    linarith
  have b1 := cover_bound hκ hF (le_refl (Q d)) T1 l1 (fun v hv => by convert loss1 v hv)
  -- the second matching, in what is left
  have second : ∀ m ∈ covering (Q d) T1, ((covering (rest m) T2).card : ℝ) ≤
      exp ((T2.card : ℝ) * freeEnergy d -
        κ * (d * (U.card + W2.card) - 2 * inner (U ∪ W) + (2 ^ d - U.card - 2 * W.card))) := by
    intro m hm
    set H := fromEdgeSet (m : Set (Sym2 (V d))) with hH
    have hHQ : ∀ v w, H.Adj v w → (Q d).Adj v w := by
      intro v w h
      rw [hH, fromEdgeSet_adj, mem_coe] at h
      exact (mem_covering.mp hm).1 _ h.1
    set l2 : V d → ℝ := fun v => ((U ∪ W2).filter fun w => (Q d).Adj v w).card +
      (T2.filter fun w => H.Adj v w).card with hl2
    have loss2 : ∀ v ∈ T2, l2 v ≤ (d : ℝ) - (univ.filter fun w => (rest m).Adj v w ∧ w ∈ T2).card := by
      intro v _
      have h : ((U ∪ W2).filter fun w => (Q d).Adj v w).card + (T2.filter fun w => H.Adj v w).card +
          (univ.filter fun w => (rest m).Adj v w ∧ w ∈ T2).card ≤ d := by
        rw [← card_union_of_disjoint, ← card_union_of_disjoint]
        · refine le_trans (card_le_card fun w hw => ?_) (card_cube v).le
          rw [mem_union, mem_union] at hw
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases hw with (h | h) | h
          exacts [(mem_filter.mp h).2, hHQ _ _ (mem_filter.mp h).2, (mem_filter.mp h).2.1.1]
        · refine disjoint_left.mpr fun w h h' => ?_
          have r := (mem_filter.mp h').2
          rcases mem_union.mp h with h | h
          · exact mem_compl.mp r.2 (mem_filter.mp h).1
          · exact r.1.2 (mem_filter.mp h).2
        · refine disjoint_left.mpr fun w h h' => ?_
          exact mem_compl.mp (mem_filter.mp h').1 (mem_filter.mp h).1
      have : (((U ∪ W2).filter fun w => (Q d).Adj v w).card : ℝ) + (T2.filter fun w => H.Adj v w).card +
          (univ.filter fun w => (rest m).Adj v w ∧ w ∈ T2).card ≤ d := by exact_mod_cast h
      simp only [hl2]
      linarith
    have b2 := cover_bound hκ hF (show rest m ≤ Q d from sdiff_le) T2 l2 (fun v hv => by convert loss2 v hv)
    refine b2.trans (exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hκ) _))
    have bl := boundary_loss (U ∪ W2)
    rw [← hT2, c2] at bl
    have mono : (inner (U ∪ W2) : ℝ) ≤ inner (U ∪ W) := by
      exact_mod_cast inner_mono (union_subset_union le_rfl sdiff_subset)
    -- the vertices matched inside `T2`
    have inside : (2 : ℝ) ^ d - U.card - 2 * W.card ≤ ∑ v ∈ T2, ((T2.filter fun w => H.Adj v w).card : ℝ) := by
      set Good := T2.filter fun v => 1 ≤ (T2.filter fun w => H.Adj v w).card with hGood
      set Bad := (U ∪ W)ᶜ.filter fun v => ∃ w ∈ W, H.Adj v w with hBad
      have cover : (U ∪ W)ᶜ ⊆ Good ∪ Bad := by
        intro v hv
        rw [mem_compl, mem_union, not_or] at hv
        have hvT1 : v ∈ T1 := by
          rw [hT1, mem_compl, mem_union, not_or]
          exact ⟨hv.1, fun h => hv.2 (hW1 h)⟩
        have hvT2 : v ∈ T2 := by
          rw [hT2, mem_compl, mem_union, not_or]
          exact ⟨hv.1, fun h => hv.2 (sdiff_subset h)⟩
        have one := val_matching hm v
        rw [if_pos hvT1] at one
        obtain ⟨w, hw⟩ := card_eq_one.mp one
        have hvw : H.Adj v w := by
          have : w ∈ univ.filter fun x => H.Adj v x := by
            rw [hw]
            exact mem_singleton_self _
          exact (mem_filter.mp this).2
        rw [mem_union]
        by_cases hwT2 : w ∈ T2
        · exact Or.inl (mem_filter.mpr ⟨hvT2, card_pos.mpr ⟨w, mem_filter.mpr ⟨hwT2, hvw⟩⟩⟩)
        refine Or.inr (mem_filter.mpr ⟨by rw [mem_compl, mem_union, not_or]; exact hv, w, ?_, hvw⟩)
        rw [hT2, mem_compl, not_not, mem_union] at hwT2
        rcases hwT2 with h | h
        swap
        · exact sdiff_subset h
        have back := val_matching hm w
        rw [if_neg (show w ∉ T1 by rw [hT1, mem_compl, not_not]; exact mem_union_left _ h), card_eq_zero] at back
        have : v ∈ univ.filter fun x => H.Adj w x := mem_filter.mpr ⟨mem_univ _, hvw.symm⟩
        rw [back] at this
        exact absurd this (notMem_empty _)
      have bad : Bad.card ≤ W.card := by
        have pick : ∀ v ∈ Bad, ∃ w ∈ W, H.Adj v w := fun v hv => (mem_filter.mp hv).2
        choose! f hfW hfa using pick
        refine card_le_card_of_injOn f hfW fun v hv v' hv' h => ?_
        have a := hfa v hv
        have b := hfa v' hv'
        rw [← h] at b
        have one := val_matching hm (f v)
        have le1 : (univ.filter fun x => H.Adj (f v) x).card ≤ 1 := by
          rw [one]
          split_ifs <;> omega
        exact card_le_one.mp le1 v (mem_filter.mpr ⟨mem_univ _, a.symm⟩) v'
          (mem_filter.mpr ⟨mem_univ _, b.symm⟩)
      have count : (U ∪ W)ᶜ.card ≤ Good.card + W.card :=
        (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left bad _))
      have good : (Good.card : ℝ) ≤ ∑ v ∈ T2, ((T2.filter fun w => H.Adj v w).card : ℝ) := by
        have h : Good.card ≤ ∑ v ∈ T2, (T2.filter fun w => H.Adj v w).card := by
          rw [hGood, card_filter]
          refine sum_le_sum fun v _ => ?_
          split_ifs with h
          · exact h
          · exact Nat.zero_le _
        exact_mod_cast h
      have cR : ((U ∪ W)ᶜ.card : ℝ) ≤ Good.card + W.card := by exact_mod_cast count
      rw [card_compl_real] at cR
      have cU : ((U ∪ W).card : ℝ) = U.card + W.card := by exact_mod_cast card_union_of_disjoint hUW
      linarith
    have split : ∑ v ∈ T2, l2 v = ∑ v ∈ T2, (((U ∪ W2).filter fun w => (Q d).Adj v w).card : ℝ) +
        ∑ v ∈ T2, ((T2.filter fun w => H.Adj v w).card : ℝ) := sum_add_distrib
    rw [split]
    linarith
  have bl1 := boundary_loss (U ∪ W1)
  rw [← hT1, c1] at bl1
  have mono1 : (inner (U ∪ W1) : ℝ) ≤ inner (U ∪ W) := by
    exact_mod_cast inner_mono (union_subset_union le_rfl hW1)
  have b1' : ((covering (Q d) T1).card : ℝ) ≤
      exp ((T1.card : ℝ) * freeEnergy d - κ * (d * (U.card + W1.card) - 2 * inner (U ∪ W))) := by
    refine b1.trans (exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hκ) _))
    simp only [hl1]
    linarith
  have hp : ((pairs T1 T2).card : ℝ) ≤ (covering (Q d) T1).card *
      exp ((T2.card : ℝ) * freeEnergy d -
        κ * (d * (U.card + W2.card) - 2 * inner (U ∪ W) + (2 ^ d - U.card - 2 * W.card))) := by
    rw [pairs, card_sigma, Nat.cast_sum]
    refine (sum_le_sum second).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  refine hp.trans ((mul_le_mul_of_nonneg_right b1' (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1
  have t1 : (T1.card : ℝ) = 2 ^ d - (U.card + W1.card) := by rw [hT1, card_compl_real, c1]
  have t2 : (T2.card : ℝ) = 2 ^ d - (U.card + W2.card) := by rw [hT2, card_compl_real, c2]
  rw [t1, t2, ← c12]
  ring

/-! ## The subgraphs as pairs of matchings -/

lemma deg_card (G : SimpleGraph (V d)) (v : V d) : deg G v = (univ.filter fun w => G.Adj v w).card := by
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma matching_covering {M : SimpleGraph (V d)} {G : SimpleGraph (V d)} (hM : M ≤ G) (T : Finset (V d))
    (hd : ∀ v, (univ.filter fun w => M.Adj v w).card = if v ∈ T then 1 else 0) : M.edgeFinset ∈ covering G T := by
  refine mem_covering.mpr ⟨fun e he => edgeSet_mono hM (mem_edgeFinset.mp he), fun v => ?_⟩
  rw [← val_deg, val_eq, hd]
  rfl

set_option maxHeartbeats 1000000 in
lemma holed_pairs (U W : Finset (V d)) (hUW : Disjoint U W) :
    ∃ k : ℕ, W.card ≤ 2 * k ∧ (holed U W).card * 2 ^ k ≤
      ∑ W1 ∈ W.powerset, (pairs (U ∪ W1)ᶜ (U ∪ (W \ W1))ᶜ).card := by
  obtain ⟨k, hk⟩ : ∃ k, k = (W.card + 1) / 2 := ⟨_, rfl⟩
  refine ⟨k, by omega, ?_⟩
  set F := (holed U W).sigma fun X => univ.filter fun M => Colour.Proper X M with hFdef
  have low : (holed U W).card * 2 ^ k ≤ F.card := by
    rw [hFdef, card_sigma, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨hXQ, hdeg⟩ := (mem_filter.mp hX).2
    have hbip : ∀ x y, X.Adj x y → stepColour x ≠ stepColour y := by
      intro x y h
      obtain ⟨i, rfl⟩ := RuskeySavage.adj_iff_flip.mp (hXQ h)
      exact (stepColour_flip x i).symm
    have h2 : Colour.MaxTwo X := by
      intro x
      have h := hdeg x
      rw [deg_card] at h
      rw [h]
      split_ifs <;> omega
    have leafW : ∀ x ∈ W, Colour.leaf X x := by
      intro x hx
      have h := hdeg x
      rw [deg_card, if_neg (disjoint_right.mp hUW hx), if_pos hx] at h
      exact h
    obtain ⟨k', hk', hp⟩ := Colour.many_proper stepColour hbip h2 W leafW
    have hkk : k ≤ k' := by omega
    exact le_trans (Nat.pow_le_pow_right two_pos hkk) (hp _ fun M hM => mem_filter.mpr ⟨mem_univ _, hM⟩)
  refine low.trans ?_
  have up : F.card ≤ (W.powerset.sigma fun W1 => pairs (U ∪ W1)ᶜ (U ∪ (W \ W1))ᶜ).card := by
    set W1f : SimpleGraph (V d) → Finset (V d) := fun M => W.filter fun x => ∀ y, ¬ M.Adj x y with hW1f
    refine card_le_card_of_injOn (fun p => ⟨W1f p.2, ⟨p.2.edgeFinset, (p.1 \ p.2).edgeFinset⟩⟩) ?_ ?_
    · rintro ⟨X, M⟩ hp
      rw [mem_coe, hFdef, mem_sigma, mem_filter] at hp
      obtain ⟨hX, -, hM⟩ := hp
      obtain ⟨hXQ, hdeg⟩ := (mem_filter.mp hX).2
      have add : ∀ v, (univ.filter fun w => M.Adj v w).card + (univ.filter fun w => (X \ M).Adj v w).card =
          if v ∈ U then 0 else if v ∈ W then 1 else 2 := by
        intro v
        rw [← hdeg v, deg_card, ← card_union_of_disjoint]
        · congr 1
          ext w
          simp only [mem_union, mem_filter, mem_univ, true_and, sdiff_adj]
          refine ⟨fun h => h.elim (fun h => hM.le h) And.left, fun h => ?_⟩
          by_cases hm : M.Adj v w
          exacts [Or.inl hm, Or.inr ⟨h, hm⟩]
        · exact disjoint_left.mpr fun w h h' => (mem_filter.mp h').2.2 (mem_filter.mp h).2
      have le1 : ∀ v, (univ.filter fun w => M.Adj v w).card ≤ 1 := fun v =>
        card_le_one.mpr fun a ha b hb => hM.one v a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
      have le2 : ∀ v, (univ.filter fun w => (X \ M).Adj v w).card ≤ 1 := fun v =>
        card_le_one.mpr fun a ha b hb => hM.two v a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
      have zero : ∀ v, (univ.filter fun w => M.Adj v w).card = 0 ↔ ∀ y, ¬ M.Adj v y := by
        intro v
        rw [card_eq_zero, filter_eq_empty_iff]
        exact ⟨fun h y => h (mem_univ y), fun h y _ => h y⟩
      have main : ∀ v, ((univ.filter fun w => M.Adj v w).card = if v ∈ (U ∪ W1f M)ᶜ then 1 else 0) ∧
          ((univ.filter fun w => (X \ M).Adj v w).card = if v ∈ (U ∪ (W \ W1f M))ᶜ then 1 else 0) := by
        intro v
        have a := add v
        have b := le1 v
        have c := le2 v
        have hW1 : v ∈ W1f M ↔ v ∈ W ∧ (univ.filter fun w => M.Adj v w).card = 0 := by
          rw [zero]
          exact mem_filter
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, hW1]
        by_cases hU : v ∈ U
        · rw [if_pos hU] at a
          simp only [hU, true_or, not_true, if_false]
          omega
        rw [if_neg hU] at a
        by_cases hW : v ∈ W
        · rw [if_pos hW] at a
          by_cases h0 : (univ.filter fun w => M.Adj v w).card = 0
          · simp only [hU, hW, h0, false_or, true_and, not_true, if_false, if_true, not_false_eq_true]
            omega
          · simp only [hU, hW, h0, false_or, true_and, and_false, not_false_eq_true, if_true, not_true, if_false]
            omega
        · rw [if_neg hW] at a
          simp only [hU, hW, false_or, false_and, not_false_eq_true, if_true]
          omega
      rw [mem_coe, mem_sigma]
      refine ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
      dsimp only
      unfold pairs
      rw [mem_sigma]
      have m1 : M.edgeFinset ∈ covering (Q d) (U ∪ W1f M)ᶜ :=
        matching_covering (le_trans hM.le hXQ) (U ∪ W1f M)ᶜ fun v => (main v).1
      have hrest : X \ M ≤ rest M.edgeFinset := by
        intro a b h
        refine ⟨hXQ h.1, fun h' => h.2 ?_⟩
        rw [fromEdgeSet_adj, mem_coe, mem_edgeFinset] at h'
        exact h'.1
      have m2 : (X \ M).edgeFinset ∈ covering (rest M.edgeFinset) (U ∪ (W \ W1f M))ᶜ := by
        have h := matching_covering hrest (U ∪ (W \ W1f M))ᶜ fun v => by convert (main v).2
        convert h
      exact ⟨m1, m2⟩
    · rintro ⟨X, M⟩ hp ⟨X', M'⟩ hp' h
      rw [mem_coe, hFdef, mem_sigma, mem_filter] at hp hp'
      dsimp only at h hp hp' ⊢
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨-, h1, h2⟩ := h
      have e1 : M = M' := edgeFinset_inj.mp h1
      have e2 : X \ M = X' \ M' := edgeFinset_inj.mp h2
      have : X = X' := by
        rw [← sup_sdiff_cancel_right hp.2.2.le, ← sup_sdiff_cancel_right hp'.2.2.le, e2, e1]
      subst this
      subst e1
      rfl
  refine up.trans (card_sigma _ _).le

end Holed

open Holed in
set_option maxHeartbeats 1000000 in
/-- **Lemma 3.3.** -/
theorem holedStep : HoledStep := by
  intro hlo hup
  obtain ⟨Cf, hCf, hdiff⟩ := fdiff hlo hup
  obtain ⟨C1, d1, h1⟩ := hup
  set C2 := max C1 0 with hC2
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have small : ∀ᶠ d : ℕ in atTop, Cf * log d / d ≤ 1 / 2 := by
    have t : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have t' := t.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have t'' := (t'.const_mul Cf).eventually (Iic_mem_nhds (show Cf * 0 < 1 / 2 by norm_num))
    filter_upwards [t''] with d hd
    refine le_trans (le_of_eq ?_) hd
    simp only [Function.comp]
    ring
  have big : ∀ᶠ d : ℕ in atTop, 1 ≤ log d :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _)
  obtain ⟨d0, hd0⟩ := eventually_atTop.mp
    ((hdiff.and (small.and big)).and ((eventually_ge_atTop (max d1 2))))
  refine ⟨4 + 2 * C2 + 4 * Cf, d0, fun d hd U W hUW hne => ?_⟩
  obtain ⟨⟨hF, hsm, hL1⟩, hd12⟩ := hd0 d hd
  have hd1 : d1 ≤ d := le_trans (le_max_left _ _) hd12
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd12
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hD0 : (0 : ℝ) < d := by linarith
  set L := log (d : ℝ) with hL
  set κ : ℝ := 1 / (2 * d) - Cf * L / d ^ 2 with hκdef
  have eκ : κ = (1 / 2 - Cf * L / d) / d := by
    rw [hκdef]
    field_simp
  have hκ : 0 ≤ κ := by
    rw [eκ]
    exact div_nonneg (by linarith) hD0.le
  obtain ⟨k, hk, hcount⟩ := holed_pairs U W hUW
  set V0 : ℝ := 2 ^ d with hV0
  set u : ℝ := (U.card : ℝ) with hu
  set w : ℝ := (W.card : ℝ) with hw
  set e : ℝ := (inner (U ∪ W) : ℝ) with he
  set E : ℝ := (2 * V0 - 2 * u - w) * freeEnergy d - κ * (d * (2 * u + w) - 4 * e + (V0 - u - 2 * w)) with hE
  have hsum : (∑ W1 ∈ W.powerset, ((pairs (U ∪ W1)ᶜ (U ∪ (W \ W1))ᶜ).card : ℝ)) ≤ 2 ^ W.card * exp E := by
    refine (sum_le_sum fun W1 hW1 => pairs_bound hκ hF U W W1 hUW (mem_powerset.mp hW1)).trans_eq ?_
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hc : ((holed U W).card : ℝ) * 2 ^ k ≤ 2 ^ W.card * exp E := by
    refine le_trans ?_ hsum
    exact_mod_cast hcount
  have hpos : (0 : ℝ) < (holed U W).card := by exact_mod_cast card_pos.mpr hne
  have hlog := Real.log_le_log (mul_pos hpos (pow_pos two_pos k)) hc
  rw [Real.log_mul hpos.ne' (pow_ne_zero _ two_ne_zero),
    Real.log_mul (pow_ne_zero _ two_ne_zero) (exp_pos _).ne', Real.log_pow, Real.log_pow, Real.log_exp,
    ← hw] at hlog
  have hkR : w ≤ 2 * (k : ℝ) := by
    rw [hw]
    exact_mod_cast hk
  have l2 : 0 ≤ log (2 : ℝ) := Real.log_nonneg one_le_two
  have half : log ((holed U W).card : ℝ) ≤ w / 2 * log 2 + E := by
    have h := mul_le_mul_of_nonneg_right hkR l2
    linarith only [hlog, h]
  -- the value of the free energy
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have hcount' : u + w ≤ V0 := by
    have h : (U ∪ W).card ≤ 2 ^ d := (card_le_univ _).trans_eq (by simp [V])
    rw [card_union_of_disjoint hUW] at h
    rw [hu, hw, hV0]
    exact_mod_cast h
  have hbd := beta_bounds (d := d) hd2
  set δ : ℝ := 2 * freeEnergy d - (L - 1) with hδ
  set ε : ℝ := 1 / (2 * d) + (3 / 2 + 2 * C2) * L / d ^ 2 with hε
  have δlo : 0 ≤ δ := by
    have h := hbd.1.trans (hlo d hd2)
    have : 1 / (4 * (d : ℝ) ^ 2) ≤ 1 / (4 * d) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [hδ]
    linarith
  have δhi : δ ≤ ε := by
    have h := h1 d hd1
    have h' : freeEnergy d ≤ beta d + C2 * L / d ^ 2 := by
      refine h.trans (add_le_add le_rfl ?_)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (sq_nonneg _)
    have q : 3 / (4 * (d : ℝ) ^ 2) ≤ 3 / 4 * L / d ^ 2 := by
      have e1 : 3 / (4 * (d : ℝ) ^ 2) = 3 / 4 * 1 / d ^ 2 := by ring
      rw [e1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by norm_num)) (sq_nonneg _)
    have e2 : ε = 2 * (1 / (4 * d)) + 2 * (3 / 4 * L / d ^ 2) + 2 * (C2 * L / d ^ 2) := by
      rw [hε]
      ring
    rw [hδ, e2]
    linarith only [h', q, hbd.2]
  have main : (2 * V0 - 2 * u - w) * freeEnergy d ≤ (V0 - u - w / 2) * (L - 1) + V0 * ε := by
    have e1 : (2 * V0 - 2 * u - w) * freeEnergy d = (V0 - u - w / 2) * (L - 1) + (V0 - u - w / 2) * δ := by
      rw [hδ]
      ring
    rw [e1]
    have a : (V0 - u - w / 2) * δ ≤ V0 * δ := mul_le_mul_of_nonneg_right (by linarith) δlo
    have b := mul_le_mul_of_nonneg_left δhi (show 0 ≤ V0 by positivity)
    linarith
  -- the losses
  set X : ℝ := L / d with hX
  have loss : u + w / 2 - (2 * u + w) * Cf * X + V0 / (2 * d) - Cf * (V0 * L / d ^ 2) - 2 * e / d
      - (u + 2 * w) / (2 * d) ≤ κ * (d * (2 * u + w) - 4 * e + (V0 - u - 2 * w)) := by
    have e1 : κ * (d * (2 * u + w) - 4 * e + (V0 - u - 2 * w)) =
        u + w / 2 - (2 * u + w) * Cf * X + V0 / (2 * d) - Cf * (V0 * L / d ^ 2) - 2 * e / d
          - (u + 2 * w) / (2 * d) + (4 * e * (Cf * L / d ^ 2) + (u + 2 * w) * (Cf * L / d ^ 2)) := by
      rw [hκdef, hX]
      field_simp
      ring
    rw [e1]
    refine le_add_of_nonneg_right ?_
    have : 0 ≤ Cf * L / d ^ 2 := by
      have : 0 ≤ L := by linarith
      positivity
    positivity
  have err : V0 * ε - V0 / (2 * d) + (2 * u + w) * Cf * X + 2 * e / d + (u + 2 * w) / (2 * d) + Cf * (V0 * L / d ^ 2)
      ≤ (4 + 2 * C2 + 4 * Cf) * (V0 * L / d ^ 2 + ((u + w) * L + e) / d) := by
    have e1 : V0 * ε - V0 / (2 * d) = (3 / 2 + 2 * C2) * (V0 * L / d ^ 2) := by
      rw [hε]
      ring
    have hL0 : 0 ≤ L := by linarith
    set P := V0 * L / d ^ 2 with hP
    set R := (u + w) * L / d with hR
    set S := e / d with hS
    have hP0 : 0 ≤ P := by positivity
    have hR0 : 0 ≤ R := by positivity
    have hS0 : 0 ≤ S := by positivity
    have t1 : (2 * u + w) * Cf * X ≤ 2 * Cf * R := by
      have h : (2 * u + w) * (Cf * X) ≤ 2 * (u + w) * (Cf * X) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hCf (div_nonneg hL0 hD0.le))
      have e2 : 2 * (u + w) * (Cf * X) = 2 * Cf * R := by
        rw [hR, hX]
        ring
      rw [mul_assoc]
      exact h.trans e2.le
    have t2 : (u + 2 * w) / (2 * d) ≤ R := by
      have h : (u + 2 * w) / (2 * d) ≤ (u + w) / d := by
        rw [div_le_div_iff₀ (by positivity) hD0]
        nlinarith
      refine h.trans ?_
      rw [hR]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) hL1) hD0.le
    have t3 : 2 * e / d = 2 * S := by
      rw [hS]
      ring
    have e3 : ((u + w) * L + e) / d = R + S := by
      rw [hR, hS]
      ring
    rw [e1, e3, t3]
    nlinarith [mul_nonneg hC20 hP0, mul_nonneg hCf hP0, mul_nonneg hC20 hR0, mul_nonneg hCf hR0,
      mul_nonneg hC20 hS0, mul_nonneg hCf hS0]
  have elog : log ((d : ℝ) / 2) = L - log 2 := by rw [Real.log_div hD0.ne' two_ne_zero]
  rw [elog]
  refine half.trans ?_
  have eid : (V0 - u - w / 2) * (L - 1) - (u + w / 2) + w / 2 * log 2 =
      V0 * (L - 1) - u * L - w / 2 * (L - log 2) := by ring
  linarith only [main, loss, err, eid, hE]

end GrayFine
