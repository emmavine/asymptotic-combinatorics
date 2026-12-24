module

public import DenseHost.Existence.Weak

@[expose] public section

/-!
# `Section7aWeak`
-/

namespace DenseHost.Existence

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

variable {N n g j : ℕ} {G : SimpleGraph (Fin N)}

/-- The graph of a set of edges. -/
def wg (W : Finset (Sym2 (Fin N))) : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (W : Set (Sym2 (Fin N)))

lemma wg_adj {W : Finset (Sym2 (Fin N))} (hW : W ⊆ G.edgeFinset) (u v : Fin N) : (wg W).Adj u v ↔ s(u, v) ∈ W := by
  unfold wg
  rw [SimpleGraph.fromEdgeSet_adj, mem_coe]
  refine and_iff_left_of_imp fun h => ?_
  exact (show G.Adj u v by simpa using hW h).ne

lemma wg_le {W : Finset (Sym2 (Fin N))} (hW : W ⊆ G.edgeFinset) : wg W ≤ G := fun u v h => by
  simpa using hW ((wg_adj hW u v).1 h)

/-- The degree in `W` of `v`, restricted to a set of neighbours. -/
lemma card_filter_wg {W : Finset (Sym2 (Fin N))} (hW : W ⊆ G.edgeFinset) (v : Fin N) (A : Finset (Fin N))
    (hA : ∀ u ∈ A, G.Adj v u) :
    (A.filter fun u => (wg W).Adj v u).card = (W ∩ A.image fun u => s(v, u)).card ∧
      (A.image fun u => s(v, u)).card = A.card ∧ (A.image fun u => s(v, u)) ⊆ G.edgeFinset := by
  have hinj : Set.InjOn (fun u => s(v, u)) A := fun a _ b _ h => Sym2.congr_right.1 h
  refine ⟨?_, card_image_of_injOn hinj, fun e he => ?_⟩
  · have e1 : W ∩ A.image (fun u => s(v, u)) = (A.filter fun u => (wg W).Adj v u).image fun u => s(v, u) := by
      ext e
      simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨h, u, hu, rfl⟩
        exact ⟨u, ⟨hu, (wg_adj hW _ _).2 h⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h⟩, rfl⟩
        exact ⟨(wg_adj hW _ _).1 h, u, hu, rfl⟩
    rw [e1, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    simpa using hA u hu

/-- The edges inside `S`. -/
lemma eb_self {W : Finset (Sym2 (Fin N))} (hW : W ⊆ G.edgeFinset) (S : Finset (Fin N)) :
    eb (wg W) S S = 2 * (W ∩ S.sym2).card := by
  unfold eb
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N => s(p.1, p.2)) (t := W ∩ S.sym2)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨heW, heS⟩ := mem_inter.1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := by simpa using hW heW
      obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.1 heS
      have e1 : ((S ×ˢ S).filter fun p => (wg W).Adj p.1 p.2).filter (fun p => s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩
          exact Sym2.eq_iff.1 h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb⟩, (wg_adj hW _ _).2 heW⟩, rfl⟩
          · exact ⟨⟨⟨hb, ha⟩, ((wg_adj hW _ _).2 heW).symm⟩, Sym2.eq_swap⟩
      rw [e1, card_pair]
      exact fun h => hab.ne (Prod.ext_iff.1 h).1
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_inter.2 ⟨(wg_adj hW _ _).1 h2, mk_mem_sym2_iff.2 (mem_product.1 h1)⟩

lemma eb_comm (H : SimpleGraph (Fin N)) (S T : Finset (Fin N)) : eb H S T = eb H T S := by
  rw [eb_eq_sum_left H S T, eb_eq_sum_right H T S]

lemma sum_deg_eq (H : SimpleGraph (Fin N)) (L : Finset (Fin N)) :
    ∑ v ∈ L, (univ.filter (H.Adj v)).card = eb H L L + eb H L Lᶜ := by
  rw [eb_eq_sum_left, eb_eq_sum_left, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]

lemma eb_indicator (H : SimpleGraph (Fin N)) (S T : Finset (Fin N)) :
    ∑ u, ∑ v, (if u ∈ S then (1 : ℝ) else 0) * adj H u v * (if v ∈ T then 1 else 0) = eb H S T := by
  have e : ∀ u v, (if u ∈ S then (1 : ℝ) else 0) * adj H u v * (if v ∈ T then 1 else 0) =
      if u ∈ S then (if v ∈ T then (if H.Adj u v then 1 else 0) else 0) else 0 := by
    intro u v
    unfold adj
    rw [Matrix.of_apply]
    split_ifs <;> simp
  simp only [e]
  rw [eb_eq_sum_left, Nat.cast_sum]
  have e2 : ∀ u, ∑ v, (if u ∈ S then (if v ∈ T then (if H.Adj u v then (1 : ℝ) else 0) else 0) else 0) =
      if u ∈ S then ((T.filter fun v => H.Adj u v).card : ℝ) else 0 := by
    intro u
    split_ifs with h
    · rw [sum_ite_mem, univ_inter, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun v _ => by split_ifs <;> simp
    · exact sum_const_zero
  simp only [e2]
  rw [sum_ite_mem, univ_inter]

lemma abs_ind (S : Finset (Fin N)) (u : Fin N) : |(if u ∈ S then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- Mixing in the host. -/
lemma mix_host {δ : ℝ} (hN : 0 < N) (hg : 0 < g) (hR : opNorm (centred G g) ≤ (N : ℝ) ^ (-δ))
    (S T : Finset (Fin N)) :
    (g : ℝ) / N * S.card * T.card - g * N * (N : ℝ) ^ (-δ) ≤ eb G S T := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have h := (bilin_le (centred G g) (abs_ind S) (abs_ind T)).trans (mul_le_mul_of_nonneg_left hR hNr.le)
  have e : ∑ u, ∑ v, (if u ∈ S then (1 : ℝ) else 0) * centred G g u v * (if v ∈ T then 1 else 0) =
      (eb G S T : ℝ) / g - S.card * T.card / N := by
    have e1 : ∀ u v, (if u ∈ S then (1 : ℝ) else 0) * centred G g u v * (if v ∈ T then 1 else 0) =
        (if u ∈ S then (1 : ℝ) else 0) * adj G u v * (if v ∈ T then 1 else 0) / g -
          (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ T then 1 else 0) / N := by
      intro u v
      unfold centred
      rw [Matrix.of_apply]
      ring
    simp only [e1, sum_sub_distrib, ← sum_div]
    rw [eb_indicator]
    congr 2
    rw [← sum_mul_sum, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, mul_one]
  rw [e] at h
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 hgr.le
  have e2 : (g : ℝ) * ((eb G S T : ℝ) / g - S.card * T.card / N) = eb G S T - g / N * S.card * T.card := by
    field_simp
  rw [e2] at h1
  linarith

/-- Mixing in the random subgraph. -/
lemma mix_W {p τ : ℝ} (hN : 0 < N) {W : Finset (Sym2 (Fin N))} (hW : W ⊆ G.edgeFinset)
    (hR : opNorm (devM G p W) ≤ τ) (S T : Finset (Fin N)) :
    (eb (wg W) S T : ℝ) ≤ p * eb G S T + N * τ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := (bilin_le (devM G p W) (abs_ind S) (abs_ind T)).trans (mul_le_mul_of_nonneg_left hR hNr.le)
  have e : ∑ u, ∑ v, (if u ∈ S then (1 : ℝ) else 0) * devM G p W u v * (if v ∈ T then 1 else 0) =
      (eb (wg W) S T : ℝ) - p * eb G S T := by
    have e1 : ∀ u v, (if u ∈ S then (1 : ℝ) else 0) * devM G p W u v * (if v ∈ T then 1 else 0) =
        (if u ∈ S then (1 : ℝ) else 0) * adj (wg W) u v * (if v ∈ T then 1 else 0) -
          p * ((if u ∈ S then (1 : ℝ) else 0) * adj G u v * (if v ∈ T then 1 else 0)) := by
      intro u v
      have h1 : (if s(u, v) ∈ W then (1 : ℝ) else 0) = adj (wg W) u v := by
        unfold adj
        rw [Matrix.of_apply]
        exact if_congr (wg_adj hW u v).symm rfl rfl
      unfold devM
      rw [Matrix.of_apply, h1]
      ring
    simp only [e1, sum_sub_distrib, ← mul_sum]
    rw [eb_indicator, eb_indicator]
  rw [e] at h
  have := (abs_le.1 h).2
  linarith

/-- The number of small subsets, weighted. -/
lemma sum_small {α : Type*} [DecidableEq α] (X : Finset α) {M : ℝ} (hM : 1 ≤ M) (hX : (X.card : ℝ) ≤ M ^ 2) (D : ℕ) :
    ∑ F ∈ X.powerset.filter (fun F => F.card ≤ D), M ^ F.card ≤ M ^ (3 * D) * Real.exp 1 := by
  have hM0 : (0 : ℝ) < M := by linarith
  have h1 : ∀ F ∈ X.powerset.filter (fun F => F.card ≤ D), M ^ F.card ≤ M ^ (3 * D) * ((M ^ 2)⁻¹) ^ F.card := by
    intro F hF
    have h := (mem_filter.1 hF).2
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hM0 _), ← pow_add]
    exact pow_le_pow_right₀ hM (by omega)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun F _ _ => by positivity).trans ?_
  have h2 : ∑ F ∈ X.powerset, ((M ^ 2)⁻¹) ^ F.card = (1 + (M ^ 2)⁻¹) ^ X.card := by
    have h := sum_pow_mul_eq_add_pow ((M ^ 2)⁻¹) (1 : ℝ) X
    simp only [one_pow, mul_one] at h
    rw [h, add_comm]
  rw [h2]
  rw [add_comm (1 : ℝ)]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact hX

/-- The probability of a bad random subgraph. -/
lemma bad_small {N : ℕ} (h1 : (500 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 100))
    (h2 : (32 * 183 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) (hN : (3 : ℝ) ≤ N) :
    ((N : ℝ) ^ 2 + 1) * (4 * N * Real.exp (-(((N : ℝ) ^ ((53 : ℝ) / 100)) ^ 2 / (4 * N))) +
      (8 * (N : ℝ) + 1) ^ (2 * N) * Real.exp (-(((N : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 / 32))) ≤ 1 / 2 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have e1 : ((N : ℝ) ^ ((53 : ℝ) / 100)) ^ 2 / (4 * N) = (N : ℝ) ^ ((3 : ℝ) / 50) / 4 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((53 : ℝ) / 100)) 2, ← Real.rpow_mul hN0.le,
      show (53 : ℝ) / 100 * ((2 : ℕ) : ℝ) = 3 / 50 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]
    field_simp
  have e2 : ((N : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 = (N : ℝ) ^ ((6 : ℝ) / 5) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 5)) 2, ← Real.rpow_mul hN0.le]
    norm_num
  rw [e1, e2, mul_add]
  have hA : ((N : ℝ) ^ 2 + 1) * (4 * N * Real.exp (-((N : ℝ) ^ ((3 : ℝ) / 50) / 4))) ≤ 1 / 4 := by
    set y : ℝ := (N : ℝ) ^ ((3 : ℝ) / 100) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hN0 _
    have e3 : (N : ℝ) ^ ((3 : ℝ) / 50) = y ^ 2 := by
      rw [hy, ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 100)) 2, ← Real.rpow_mul hN0.le]
      norm_num
    have hlog : Real.log N ≤ y / (3 / 100) := Real.log_le_rpow_div hN0.le (by norm_num)
    have h3 : (N : ℝ) ^ 3 ≤ Real.exp (100 * y) := by
      rw [show (N : ℝ) ^ 3 = Real.exp (3 * Real.log N) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : ((N : ℝ) ^ 2 + 1) * (4 * N) ≤ 8 * (N : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ hN1 (n := 2)) hN0.le
      nlinarith
    rw [e3, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
      (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have h5 : 100 * y + -(y ^ 2 / 4) ≤ -y := by
      have := mul_le_mul_of_nonneg_right h1 hy0.le
      nlinarith
    have h6 : Real.exp (-y) ≤ 1 / 500 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (h1.trans (by have := Real.add_one_le_exp y; linarith))
    have h7 := (Real.exp_le_exp.2 h5).trans h6
    linarith
  have hB : ((N : ℝ) ^ 2 + 1) * ((8 * (N : ℝ) + 1) ^ (2 * N) * Real.exp (-((N : ℝ) ^ ((6 : ℝ) / 5) / 32))) ≤ 1 / 4 := by
    have h3 : (N : ℝ) ^ 2 + 1 ≤ Real.exp (2 * N) := by
      have h4 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * N by positivity)
      nlinarith
    have h5 : (8 * (N : ℝ) + 1) ^ (2 * N) ≤ Real.exp (180 * (N : ℝ) ^ ((11 : ℝ) / 10)) := by
      have e3 : (8 * (N : ℝ) + 1) ^ (2 * N) = Real.exp (((2 * N : ℕ) : ℝ) * Real.log (8 * N + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [e3]
      refine Real.exp_le_exp.2 ?_
      have h6 : Real.log (8 * N + 1) ≤ (8 * N + 1) ^ ((1 : ℝ) / 10) / (1 / 10) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      have h7 : (8 * (N : ℝ) + 1) ^ ((1 : ℝ) / 10) ≤ 9 * (N : ℝ) ^ ((1 : ℝ) / 10) := by
        refine (Real.rpow_le_rpow (by positivity) (show 8 * (N : ℝ) + 1 ≤ 9 * N by linarith) (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num) hN0.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN0.le _)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) / 10 ≤ 1 by norm_num)).trans_eq
          (Real.rpow_one _)
      have h8 : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 10) = (N : ℝ) ^ ((11 : ℝ) / 10) := by
        rw [show (11 : ℝ) / 10 = 1 + 1 / 10 by norm_num, Real.rpow_add hN0, Real.rpow_one]
      have h9 : Real.log (8 * N + 1) ≤ 90 * (N : ℝ) ^ ((1 : ℝ) / 10) := by linarith
      have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ 2 * N by positivity)
      rw [← h8]; push_cast; linarith
    refine (mul_le_mul h3 (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) (by positivity)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    have h11 : (N : ℝ) ^ ((11 : ℝ) / 10) * (32 * 183) ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := by
      rw [show (6 : ℝ) / 5 = 11 / 10 + 1 / 10 by norm_num, Real.rpow_add hN0 ((11 : ℝ) / 10)]
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le _)
    have h12 : (N : ℝ) ≤ (N : ℝ) ^ ((11 : ℝ) / 10) := by
      refine le_trans (Real.rpow_one _).symm.le (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    refine (Real.exp_le_exp.2 (show _ ≤ -(N : ℝ) by linarith)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by linarith) (Real.add_one_le_exp (N : ℝ)))
  linarith

set_option maxHeartbeats 4000000 in
/-- **The weak form of Lemma 7.3.** -/
theorem section7aWeak : Section7aWeak := by
  intro c₀ hc δ hδ hδ'
  refine ⟨200, ?_⟩
  set c1 : ℝ := min c₀ 1 with hc1
  have hc10 : 0 < c1 := lt_min hc one_pos
  have hc11 : c1 ≤ 1 := min_le_right _ _
  -- thresholds
  have ev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 4 * (n : ℝ) * Real.exp 2 * Real.exp (-(c1 ^ 2 * n / 2)) < 1 ∧
      (10000 / c1 ^ 4 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 50) ∧
      (1000000 / c1 ^ 3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((2 : ℝ) / 5) ∧
      (1000000 / c1 ^ 3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ δ ∧
      (500 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 100) ∧ (32 * 183 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 10) := by
    refine (eventually_gt_atTop 0).and (Eventually.and ?_ ((ev_rpow (by norm_num)).and
      ((ev_rpow (by norm_num)).and ((ev_rpow hδ).and ((ev_rpow (by norm_num)).and (ev_rpow (by norm_num)))))))
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c1 ^ 2 / 2) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.eventually_lt_const (show (0 : ℝ) < 1 / (4 * Real.exp 2) by positivity)
    refine h2.mono fun n hn => ?_
    simp only [Function.comp_apply, Real.rpow_one] at hn
    rw [lt_div_iff₀ (by positivity)] at hn
    have e : -(c1 ^ 2 / 2) * (n : ℝ) = -(c1 ^ 2 * n / 2) := by ring
    rw [e] at hn
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, fun n hn g => ?_⟩
  obtain ⟨hnpos, hcut, hB1, hB2, hB3, hB4, hB5⟩ := hn₀ n hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  rw [← hNdef] at hB1 hB2 hB3 hB4 hB5 ⊢
  intro G hG
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hNn : (N : ℝ) = 2 * n := by rw [hNdef]; push_cast; ring
  have hdeg2 : 1 ≤ g ∧ g ≤ N := by
    subst hNdef
    have := host_degree hc hnpos hG
    omega
  have hgN : g ≤ N := hdeg2.2
  have hg1 : 1 ≤ g := hdeg2.1
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
  have hdense : c₀ * N ≤ g := hG.dense
  have hgc : c1 * N ≤ g := le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNr.le) hdense
  -- sizes
  have hbig : (10000 : ℝ) ≤ c1 ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
    rw [div_le_iff₀ (by positivity), mul_comm] at hB1; exact hB1
  have hN3 : (3 : ℝ) ≤ N := by
    have h1 : (10000 : ℝ) ≤ (N : ℝ) := by
      refine hbig.trans ?_
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 50) ≤ N :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hNr.le _) (pow_le_one₀ hc10.le hc11)).trans h2
    linarith
  set x : ℝ := (N : ℝ) ^ ((11 : ℝ) / 20) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  set f0 : ℕ := ⌈x⌉₊ with hf0
  have hf0l : x ≤ f0 := Nat.le_ceil _
  have hf0u : (f0 : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    rw [← hf0] at this; linarith
  set y : ℝ := (N : ℝ) ^ ((53 : ℝ) / 100) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hN1 (by norm_num)
  set d : ℕ := ⌈y⌉₊ with hd
  have hdl : y ≤ d := Nat.le_ceil _
  have hdu : (d : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    rw [← hd] at this; linarith
  -- `10 d ≤ f0`
  have hdf : 10 * d ≤ f0 := by
    have h1 : 20 * y ≤ x := by
      have e : x = (N : ℝ) ^ ((1 : ℝ) / 50) * y := by
        rw [hx, hy, ← Real.rpow_add hNr]; norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have h2 : c1 ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 50) ≤ (N : ℝ) ^ ((1 : ℝ) / 50) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hNr.le _) (pow_le_one₀ hc10.le hc11)
      linarith
    have : (10 : ℝ) * d ≤ f0 := by linarith
    exact_mod_cast this
  -- `x ≤ c1^4 N / 10^4`
  have hxN : x * 10000 ≤ c1 ^ 4 * N := by
    have h1 : x * (N : ℝ) ^ ((1 : ℝ) / 50) ≤ N := by
      rw [hx, ← Real.rpow_add hNr]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
    have h2 := mul_le_mul_of_nonneg_left hbig (show 0 ≤ x by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hc10.le 4)
    nlinarith
  have hc43 : c1 ^ 4 ≤ c1 ^ 3 := pow_le_pow_of_le_one hc10.le hc11 (by norm_num)
  have hc32 : c1 ^ 3 ≤ c1 ^ 2 := pow_le_pow_of_le_one hc10.le hc11 (by norm_num)
  have hc21 : c1 ^ 2 ≤ c1 := pow_le_of_le_one hc10.le hc11 two_ne_zero
  set Δ : ℕ := g / 16 with hΔ
  have hNbig : (10000 : ℝ) ≤ c1 ^ 4 * N := le_trans (by nlinarith) hxN
  have hc4N : c1 ^ 4 * N ≤ c1 * N := mul_le_mul_of_nonneg_right (hc43.trans (hc32.trans hc21)) hNr.le
  have hΔg : (g : ℝ) ≤ 16 * Δ + 16 := by
    exact_mod_cast (show g ≤ 16 * Δ + 16 by omega)
  have hΔg' : (16 : ℝ) * Δ ≤ g := by exact_mod_cast (show 16 * Δ ≤ g by omega)
  have hΔl : c1 * N / 32 ≤ Δ := by linarith
  have h16 : 16 * f0 ≤ Δ := by
    have h1 : x * 10000 ≤ c1 * N := hxN.trans hc4N
    have : (16 : ℝ) * f0 ≤ Δ := by
      have : 0 ≤ x := by linarith
      linarith
    exact_mod_cast this
  set b : ℝ := c1 / 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have h20 : (f0 : ℝ) * 20 ≤ b * Δ := by
    have h1 : x * 10000 ≤ c1 ^ 2 * N := hxN.trans (mul_le_mul_of_nonneg_right (hc43.trans hc32) hNr.le)
    have h2 := mul_le_mul_of_nonneg_left hΔl hb0
    have e : b * (c1 * N / 32) = c1 ^ 2 * N / 64 := by rw [hb]; ring
    rw [e] at h2
    have : 0 ≤ x := by linarith
    linarith
  have hdg : (d : ℝ) * 16 ≤ g := by
    have h1 : (16 : ℝ) * (10 * d) ≤ 16 * f0 := by exact_mod_cast Nat.mul_le_mul_left 16 hdf
    have h2 : (16 : ℝ) * f0 ≤ Δ := by exact_mod_cast h16
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  set E : ℝ := N * N * (N : ℝ) ^ (-δ) + N * (N : ℝ) ^ ((3 : ℝ) / 5) with hE
  have hEb : E * 32 ≤ b * (Δ : ℝ) ^ 2 := by
    have h1 : (N : ℝ) * N * (N : ℝ) ^ (-δ) ≤ c1 ^ 3 * N ^ 2 / 1000000 := by
      have h2 : (N : ℝ) ^ (-δ) ≤ c1 ^ 3 / 1000000 := by
        rw [Real.rpow_neg hNr.le, ← inv_div]
        exact inv_anti₀ (by positivity) hB3
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ N * N by positivity)
      linarith
    have h4 : (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 5) ≤ c1 ^ 3 * N ^ 2 / 1000000 := by
      have e : (N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5) = N := by
        rw [← Real.rpow_add hNr]; norm_num
      have h5 := mul_le_mul_of_nonneg_left hB2 (Real.rpow_nonneg hNr.le ((3 : ℝ) / 5))
      rw [e] at h5
      have h6 : (N : ℝ) ^ ((3 : ℝ) / 5) * 1000000 ≤ c1 ^ 3 * N := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h5
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hNr.le
      linarith
    have h8 : c1 ^ 3 * (N : ℝ) ^ 2 / 2048 ≤ b * (Δ : ℝ) ^ 2 := by
      have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hΔl 2) hb0
      refine le_trans (le_of_eq ?_) h9
      rw [hb]; ring
    have h10 : 0 ≤ c1 ^ 3 * (N : ℝ) ^ 2 := by positivity
    rw [hE]; linarith
  -- the cut
  have hcut' : 4 * (n : ℝ) * Real.exp 2 * Real.exp (-((g : ℝ) ^ 2 / (8 * n))) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)) hcut
    have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
    have h1 : c1 * (2 * n) ≤ g := by rw [← hNn]; exact hgc
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h2
    ring
  obtain ⟨L, hLn, hLc, hcr⟩ : ∃ L : Finset (Fin N), L.card = n ∧ Lᶜ.card = n ∧ ∀ v, g ≤ 4 * cr G L v := by
    subst hNdef
    exact exists_cut hG.regular hnpos hcut'
  have hreg := hG.regular
  have hcrL : ∀ u ∈ L, cr G L u = (Lᶜ.filter fun v => G.Adj u v).card := by
    intro u hu
    unfold cr
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_compl, hu, not_true_eq_false, iff_false]
    exact and_comm
  have hcrR : ∀ u ∈ Lᶜ, cr G L u = (L.filter fun v => G.Adj u v).card := by
    intro u hu
    have hu' := mem_compl.1 hu
    unfold cr
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, hu', not_false_eq_true, iff_true]
    exact and_comm
  have hLL : L.card = Lᶜ.card := by rw [hLn, hLc]
  have hgNr : (g : ℝ) ≤ N := by exact_mod_cast hgN
  have hNδ : 0 ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg hNr.le _
  have hgb : c1 ≤ (g : ℝ) / N := by rw [le_div_iff₀ hNr]; exact hgc
  have hgE : (g : ℝ) * N * (N : ℝ) ^ (-δ) ≤ N * N * (N : ℝ) ^ (-δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgNr hNr.le) hNδ
  set Y : ℝ := (N : ℝ) ^ ((8 : ℝ) / 5) with hY
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 20) with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow hN1 (by norm_num)
  have hlog : Real.log N ≤ 20 * z := by
    have h := Real.log_le_rpow_div hNr.le (ε := 1 / 20) (by norm_num)
    rw [← hz] at h; linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hYe : (N : ℝ) * x * z = Y := by
    rw [hx, hz, hY]
    have e : (N : ℝ) * (N : ℝ) ^ ((11 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) =
        (N : ℝ) ^ (1 + (11 : ℝ) / 20 + 1 / 20) := by
      rw [Real.rpow_add hNr, Real.rpow_add hNr, Real.rpow_one]
    rw [e]; norm_num
  have hx0 : 0 ≤ x := by linarith
  have hNxY : (N : ℝ) * x ≤ Y := by
    rw [← hYe]; exact le_mul_of_one_le_right (mul_nonneg hNr.le hx0) hz1
  have hzY : z ≤ Y := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hY1 : 1 ≤ Y := hz1.trans hzY
  have hmemF : ∀ (A : SimpleGraph (Fin N)) (k : ℕ), A ≤ G → (∀ v, (univ.filter (A.Adj v)).card = k) →
      A ∈ factors G k := by
    intro A k hle hdeg
    refine mem_factors.2 ⟨isRegular_iff.1 fun v => ?_, hle⟩
    convert hdeg v
  -- it is enough to treat `j ≤ g/2`
  suffices key : ∀ j, 2 * j ≤ g → Real.exp (-200 * Y) ≤
      (factors G j).card * (((j : ℝ) / g) ^ (n * j) * (1 - (j : ℝ) / g) ^ (n * (g - j))) by
    intro j hj
    by_cases h2 : 2 * j ≤ g
    · exact key j h2
    rcases hj.lt_or_eq with hlt | heq
    · have h := key (g - j) (by omega)
      have hctx : Ctx G g j (g - j) true := ⟨hreg, by simp, by omega, hlt⟩
      have hc := sum_hm hctx (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at hc
      rw [hc]
      have e1 : ((g - j : ℕ) : ℝ) / g = 1 - (j : ℝ) / g := by
        rw [Nat.cast_sub hj]; field_simp
      rw [e1, sub_sub_cancel, show g - (g - j) = j by omega] at h
      rw [mul_comm (((j : ℝ) / g) ^ (n * j))]
      exact h
    · subst heq
      have hGm : G ∈ factors G j := by
        refine hmemF G j le_rfl fun v => ?_
        convert hreg v
      have h1 : (1 : ℝ) ≤ (factors G j).card := by exact_mod_cast card_pos.2 ⟨G, hGm⟩
      have h2 : (j : ℝ) / j = 1 := div_self hgr.ne'
      rw [h2, one_pow, one_mul, Nat.sub_self, mul_zero, pow_zero, mul_one]
      exact (Real.exp_le_one_iff.2 (by linarith)).trans h1
  intro j h2j
  set p : ℝ := (j : ℝ) / g with hp
  have hp0 : 0 ≤ p := by positivity
  have hp12 : p ≤ 1 / 2 := by
    rw [hp, div_le_div_iff₀ hgr two_pos]
    have : (2 : ℝ) * j ≤ g := by exact_mod_cast h2j
    linarith
  set V : ℝ := p ^ (n * j) * (1 - p) ^ (n * (g - j)) with hV
  have hV0 : 0 ≤ V := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hpN : 0 < j → (N : ℝ)⁻¹ ≤ p := by
    intro hj0
    rw [hp, inv_eq_one_div, div_le_div_iff₀ hNr hgr, one_mul]
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    exact hgNr.trans (le_mul_of_one_le_left hNr.le h1)
  have hnN : (n : ℝ) ≤ N := by rw [hNn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hsmall : j < 2 * f0
  · -- one factor is enough
    obtain ⟨F, hFG, hFd⟩ := dense_factor G L (fun _ => j) (f0 := j) (d := 0) (Δ := Δ) (b := b) (E := E) hLL
      (by rw [sum_const, sum_const, hLL]) (fun _ => ⟨by omega, by omega⟩) (by omega) (by omega)
      (fun u hu => by rw [← hcrL u hu]; have := hcr u; omega)
      (fun u hu => by rw [← hcrR u hu]; have := hcr u; omega) hb0
      (fun S _ T _ => by
        have h1 := mix_host (δ := δ) hN0 (by omega) hG.norm_le S T
        have h2 : b * S.card * T.card ≤ (g : ℝ) / N * S.card * T.card := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          rw [hb]; linarith
        have h3 : 0 ≤ (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 5) := mul_nonneg hNr.le (Real.rpow_nonneg hNr.le _)
        rw [hE]; linarith)
      (by
        have h1 : (j : ℝ) ≤ 2 * f0 := by exact_mod_cast hsmall.le
        linarith) hEb
    have hFm : F ∈ factors G j := hmemF F j hFG hFd
    have h1 : (1 : ℝ) ≤ (factors G j).card := by exact_mod_cast card_pos.2 ⟨F, hFm⟩
    refine le_trans ?_ (le_mul_of_one_le_left hV0 h1)
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · have e : V = 1 := by
        rw [hV, hp, h0]; simp
      rw [e]; exact Real.exp_le_one_iff.2 (by linarith)
    have a1 : Real.exp (-((n * j : ℕ) * Real.log N)) ≤ p ^ (n * j) := by
      have e : Real.exp (-((n * j : ℕ) * Real.log N)) = ((N : ℝ)⁻¹) ^ (n * j) := by
        rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hNr]
      rw [e]
      exact pow_le_pow_left₀ (by positivity) (hpN h0) _
    have a2 : Real.exp (-(2 * (n * j : ℕ))) ≤ (1 - p) ^ (n * (g - j)) := by
      have h3 : Real.exp (-(2 * p)) ≤ 1 - p := by
        have h4 := Real.add_one_le_exp (2 * p)
        rw [Real.exp_neg]
        refine inv_le_of_inv_le₀ (by linarith) ?_
        refine le_trans ?_ h4
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        have h8 := mul_nonneg hp0 (show 0 ≤ 1 - 2 * p by linarith only [hp12])
        linarith only [h8]
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h3 _)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 : ((n * (g - j) : ℕ) : ℝ) ≤ n * g := by exact_mod_cast Nat.mul_le_mul_left n (Nat.sub_le g j)
      have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2 * p by linarith)
      have e : (n : ℝ) * g * (2 * p) = 2 * ((n * j : ℕ) : ℝ) := by
        rw [hp]; push_cast; field_simp
      linarith only [h6, e]
    refine le_trans ?_ (mul_le_mul a1 a2 (Real.exp_pos _).le (pow_nonneg hp0 _))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : ((n * j : ℕ) : ℝ) ≤ N * (4 * x) := by
      push_cast
      refine mul_le_mul hnN ?_ (Nat.cast_nonneg _) hNr.le
      have : (j : ℝ) ≤ 2 * f0 := by exact_mod_cast hsmall.le
      linarith
    have h4 : ((n * j : ℕ) : ℝ) * (Real.log N + 2) ≤ N * (4 * x) * (22 * z) :=
      mul_le_mul h3 (by linarith only [hlog, hz1]) (by linarith only [hlog0]) (mul_nonneg hNr.le (by linarith only [hx0]))
    have e : (N : ℝ) * (4 * x) * (22 * z) = 88 * Y := by rw [← hYe]; ring
    linarith only [h4, e, hY1]
  -- a random subgraph completed by a factor
  rw [not_lt] at hsmall
  have hj0 : 0 < j := by
    have : 0 < f0 := by rw [hf0]; exact Nat.ceil_pos.2 (by linarith)
    omega
  have hf0j : f0 ≤ j := by omega
  set q : ℝ := ((j : ℝ) - f0) / g with hq
  have hq0 : 0 ≤ q := by
    refine div_nonneg (sub_nonneg.2 ?_) hgr.le
    exact_mod_cast hf0j
  have hqp : q ≤ p := by
    rw [hq, hp]
    exact div_le_div_of_nonneg_right (by have := Nat.cast_nonneg (α := ℝ) f0; linarith) hgr.le
  have hq12 : q ≤ 1 / 2 := hqp.trans hp12
  have hq1 : q ≤ 1 := by linarith
  have hqg : q * g = (j : ℝ) - f0 := by rw [hq]; field_simp
  set τ : ℝ := (N : ℝ) ^ ((3 : ℝ) / 5) with hτ
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg hNr.le _
  set Es := G.edgeFinset with hEs
  have hEcard : Es.card = n * g := by
    have h : ∀ (H : SimpleGraph (Fin (2 * n))), IsRegular H g → H.edgeFinset.card = n * g :=
      fun H hH => card_edges_regular hH
    subst hNdef
    exact h G hreg
  set nb : Fin N → Finset (Fin N) := fun v => univ.filter (G.Adj v) with hnb
  set nc : Fin N → Finset (Fin N) := fun v => univ.filter (fun u => G.Adj v u ∧ (u ∈ L ↔ v ∉ L)) with hnc
  have hnbc : ∀ v, (nb v).card = g := fun v => hreg v
  have hncc : ∀ v, (nc v).card = cr G L v := fun v => rfl
  set Z : Fin N → Finset (Sym2 (Fin N)) := fun v => (nb v).image fun u => s(v, u) with hZ
  set Zc : Fin N → Finset (Sym2 (Fin N)) := fun v => (nc v).image fun u => s(v, u) with hZc
  have hZp : ∀ v, (Z v).card = g ∧ Z v ⊆ Es := by
    intro v
    obtain ⟨-, h2, h3⟩ := card_filter_wg (G := G) (W := ∅) (empty_subset _) v (nb v) fun u hu => (mem_filter.1 hu).2
    exact ⟨h2.trans (hnbc v), h3⟩
  have hZcp : ∀ v, (Zc v).card = cr G L v ∧ Zc v ⊆ Es := by
    intro v
    obtain ⟨-, h2, h3⟩ := card_filter_wg (G := G) (W := ∅) (empty_subset _) v (nc v) fun u hu => (mem_filter.1 hu).2.1
    exact ⟨h2, h3⟩
  have hcrN : ∀ v, cr G L v ≤ N := fun v => (card_le_univ _).trans_eq (Fintype.card_fin _)
  set good : Finset (Sym2 (Fin N)) → Prop := fun W => (W ∩ L.sym2).card = (W ∩ Lᶜ.sym2).card ∧
    (∀ v, |((W ∩ Z v).card : ℝ) - q * (Z v).card| ≤ y) ∧ (∀ v, |((W ∩ Zc v).card : ℝ) - q * (Zc v).card| ≤ y) ∧
    opNorm (devM G q W) ≤ τ with hgood
  set Ws := Es.powerset.filter good with hWs
  -- the weight of the good subgraphs
  have hweight : 1 / (2 * ((N : ℝ) ^ 2 + 1)) ≤ ∑ W ∈ Ws, Motifs.wt G q W := by
    have hw0 : ∀ W, 0 ≤ Motifs.wt G q W := Motifs.wt_nonneg G hq0 hq1
    set AL := Es ∩ L.sym2 with hAL
    set AR := Es ∩ Lᶜ.sym2 with hAR
    have hwgG : wg Es = G := by
      unfold wg
      rw [hEs, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    have hdegL : ∀ S : Finset (Fin N), ∑ v ∈ S, (univ.filter (G.Adj v)).card = S.card * g := by
      intro S
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v _ => hreg v
    have hLR : AL.card = AR.card := by
      have h1 := sum_deg_eq G L
      have h2 := sum_deg_eq G Lᶜ
      rw [hdegL] at h1 h2
      rw [compl_compl, eb_comm G Lᶜ L, ← hLL] at h2
      have h3 : eb G L L = eb G Lᶜ Lᶜ := by omega
      have h4 := eb_self (G := G) (W := Es) Subset.rfl L
      have h5 := eb_self (G := G) (W := Es) Subset.rfl Lᶜ
      rw [hwgG] at h4 h5
      rw [hAL, hAR]; omega
    have hdisj : Disjoint AL AR := by
      refine disjoint_left.2 fun e h1 h2 => ?_
      have a1 := (mem_inter.1 h1).2
      have a2 := (mem_inter.1 h2).2
      induction e using Sym2.ind with
      | _ a b => exact mem_compl.1 (mk_mem_sym2_iff.1 a2).1 (mk_mem_sym2_iff.1 a1).1
    have hbal := balanced (E := Es) inter_subset_left inter_subset_left hdisj hLR q
    have hbal' : ∑ W ∈ Es.powerset.filter (fun W => (W ∩ L.sym2).card = (W ∩ Lᶜ.sym2).card), Motifs.wt G q W =
        ∑ W ∈ Es.powerset.filter (fun W => (W ∩ AL).card = (W ∩ AR).card), wX q Es W := by
      refine sum_congr (filter_congr fun W hW => ?_) fun W _ => rfl
      have h := mem_powerset.1 hW
      rw [hAL, hAR, ← inter_assoc, ← inter_assoc, inter_eq_left.2 h]
    rw [← hbal'] at hbal
    set β1 : ℝ := 2 * Real.exp (-(y ^ 2 / (4 * N))) with hβ1
    set β2 : ℝ := (8 * (N : ℝ) + 1) ^ (2 * N) * Real.exp (-(τ ^ 2 / 32)) with hβ2
    have hy0 : 0 ≤ y := by linarith
    have hpt : ∀ W ∈ Es.powerset, (if (W ∩ L.sym2).card = (W ∩ Lᶜ.sym2).card then Motifs.wt G q W else 0) ≤
        (if good W then Motifs.wt G q W else 0) +
          (∑ v, if y < |((W ∩ Z v).card : ℝ) - q * (Z v).card| then Motifs.wt G q W else 0) +
          (∑ v, if y < |((W ∩ Zc v).card : ℝ) - q * (Zc v).card| then Motifs.wt G q W else 0) +
          (if τ < opNorm (devM G q W) then Motifs.wt G q W else 0) := by
      intro W _
      have n1 : ∀ (c : Prop) [Decidable c], 0 ≤ (if c then Motifs.wt G q W else 0) := fun c _ => by
        split_ifs
        · exact hw0 W
        · exact le_rfl
      have s1 : 0 ≤ ∑ v, if y < |((W ∩ Z v).card : ℝ) - q * (Z v).card| then Motifs.wt G q W else 0 :=
        sum_nonneg fun v _ => n1 _
      have s2 : 0 ≤ ∑ v, if y < |((W ∩ Zc v).card : ℝ) - q * (Zc v).card| then Motifs.wt G q W else 0 :=
        sum_nonneg fun v _ => n1 _
      have s3 := n1 (τ < opNorm (devM G q W))
      have s4 := n1 (good W)
      by_cases h : (W ∩ L.sym2).card = (W ∩ Lᶜ.sym2).card
      swap
      · rw [if_neg h]; linarith only [s1, s2, s3, s4]
      rw [if_pos h]
      by_cases h1 : ∀ v, |((W ∩ Z v).card : ℝ) - q * (Z v).card| ≤ y
      swap
      · obtain ⟨v, hv⟩ := not_forall.1 h1
        have := single_le_sum (f := fun v => if y < |((W ∩ Z v).card : ℝ) - q * (Z v).card| then Motifs.wt G q W else 0)
          (fun v _ => n1 _) (mem_univ v)
        rw [if_pos (not_le.1 hv)] at this
        linarith
      by_cases h2 : ∀ v, |((W ∩ Zc v).card : ℝ) - q * (Zc v).card| ≤ y
      swap
      · obtain ⟨v, hv⟩ := not_forall.1 h2
        have := single_le_sum (f := fun v => if y < |((W ∩ Zc v).card : ℝ) - q * (Zc v).card| then Motifs.wt G q W else 0)
          (fun v _ => n1 _) (mem_univ v)
        rw [if_pos (not_le.1 hv)] at this
        linarith
      by_cases h3 : opNorm (devM G q W) ≤ τ
      · rw [if_pos (show good W from ⟨h, h1, h2, h3⟩)]
        linarith
      · rw [if_pos (not_le.1 h3)]
        linarith
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter, sum_comm] at hsum
    have b1 : ∑ v, ∑ W ∈ Es.powerset, (if y < |((W ∩ Z v).card : ℝ) - q * (Z v).card| then Motifs.wt G q W else 0) ≤
        N * β1 := by
      refine (sum_le_sum fun v _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [← sum_filter]
      exact conc G hq0 hq1 hy0 hN0 (hZp v).2 (by rw [(hZp v).1]; exact hgN)
    have b2 : ∑ W ∈ Es.powerset, ∑ v, (if y < |((W ∩ Zc v).card : ℝ) - q * (Zc v).card| then Motifs.wt G q W else 0) ≤
        N * β1 := by
      rw [sum_comm]
      refine (sum_le_sum fun v _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [← sum_filter]
      exact conc G hq0 hq1 hy0 hN0 (hZcp v).2 (by rw [(hZcp v).1]; exact hcrN v)
    have b3 : ∑ W ∈ Es.powerset.filter (fun W => τ < opNorm (devM G q W)), Motifs.wt G q W ≤ β2 :=
      norm_tail hN0 G hq0 hq1 hτ0
    have hbad : ((N : ℝ) ^ 2 + 1) * (N * β1 + N * β1 + β2) ≤ 1 / 2 := by
      have h := bad_small hB4 hB5 hN3
      rw [← hy, ← hτ] at h
      refine le_trans (le_of_eq ?_) h
      rw [hβ1, hβ2]; ring
    have hm : (AL.card : ℝ) + 1 ≤ (N : ℝ) ^ 2 + 1 := by
      have h1 : AL.card ≤ n * g := hEcard ▸ card_le_card inter_subset_left
      have h2 : n * g ≤ N * N := Nat.mul_le_mul (by omega) hgN
      have : (AL.card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast h1.trans h2
      rw [sq]; linarith
    have h1 : 1 / ((N : ℝ) ^ 2 + 1) ≤ (∑ W ∈ Ws, Motifs.wt G q W) + (N * β1 + N * β1 + β2) := by
      refine (one_div_le_one_div_of_le (by positivity) hm).trans (hbal.trans ?_)
      rw [hWs]
      linarith
    have h2 : N * β1 + N * β1 + β2 ≤ 1 / (2 * ((N : ℝ) ^ 2 + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e : 1 / ((N : ℝ) ^ 2 + 1) = 1 / (2 * ((N : ℝ) ^ 2 + 1)) + 1 / (2 * ((N : ℝ) ^ 2 + 1)) := by
      field_simp
      ring
    linarith
  -- each good subgraph is completed
  set D : ℕ := N * f0 with hD
  have hcompl : ∀ W ∈ Ws, ∃ A ∈ factors G j, ∃ Fs ⊆ A.edgeFinset, Fs.card ≤ D ∧ W = A.edgeFinset \ Fs := by
    intro W hW
    obtain ⟨hWE, hbalW, hdegW, hcrW, hnorm⟩ := mem_filter.1 hW
    replace hWE : W ⊆ G.edgeFinset := mem_powerset.1 hWE
    set dg : Fin N → ℕ := fun v => (univ.filter ((wg W).Adj v)).card with hdg'
    have hdgZ : ∀ v, dg v = (W ∩ Z v).card := by
      intro v
      obtain ⟨h1, -, -⟩ := card_filter_wg hWE v (nb v) fun u hu => (mem_filter.1 hu).2
      rw [hZ]; dsimp only
      rw [← h1, hdg']; dsimp only
      congr 1
      ext u
      simp only [hnb, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨wg_le hWE h, h⟩, And.right⟩
    have hdb : ∀ v, dg v + f0 ≤ j + d ∧ j ≤ dg v + f0 + d := by
      intro v
      have h := hdegW v
      rw [(hZp v).1, hqg, ← hdgZ] at h
      obtain ⟨h1, h2⟩ := abs_le.1 h
      constructor
      · have : (dg v : ℝ) + f0 ≤ j + d := by linarith
        exact_mod_cast this
      · have : (j : ℝ) ≤ dg v + f0 + d := by linarith
        exact_mod_cast this
    have hdj : ∀ v, dg v ≤ j := fun v => by have := (hdb v).1; omega
    set f : Fin N → ℕ := fun v => j - dg v with hf
    have hfdg : ∀ v, f v + dg v = j := fun v => Nat.sub_add_cancel (hdj v)
    have hfb : ∀ v, f0 ≤ f v + d ∧ f v ≤ f0 + d := fun v => by
      have h1 := hdb v
      have h2 := hfdg v
      omega
    have hfbal : ∑ v ∈ L, f v = ∑ v ∈ Lᶜ, f v := by
      have h1 := sum_deg_eq (wg W) L
      have h2 := sum_deg_eq (wg W) Lᶜ
      rw [compl_compl, eb_comm (wg W) Lᶜ L] at h2
      have h3 : eb (wg W) L L = eb (wg W) Lᶜ Lᶜ := by rw [eb_self hWE, eb_self hWE, hbalW]
      have h4 : ∀ S : Finset (Fin N), ∑ v ∈ S, f v + ∑ v ∈ S, dg v = S.card * j := by
        intro S
        rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun v _ => hfdg v
      have h5 : ∑ v ∈ L, dg v = ∑ v ∈ Lᶜ, dg v := by
        have a1 : ∑ v ∈ L, dg v = eb (wg W) L L + eb (wg W) L Lᶜ := by
          rw [← h1]
        have a2 : ∑ v ∈ Lᶜ, dg v = eb (wg W) Lᶜ Lᶜ + eb (wg W) L Lᶜ := by
          rw [← h2]
        rw [a1, a2, h3]
      have h6 := h4 L
      have h7 := h4 Lᶜ
      rw [← hLL] at h7
      omega
    obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin N), H = G \ wg W := ⟨_, rfl⟩
    -- cross degrees of the complement
    have hHdeg : ∀ (u : Fin N) (S : Finset (Fin N)), (S.filter fun v => G.Adj u v) = nc u →
        Δ ≤ (S.filter fun v => H.Adj u v).card := by
      intro u S hS
      obtain ⟨h1, -, -⟩ := card_filter_wg hWE u (nc u) fun v hv => (mem_filter.1 hv).2.1
      have e1 : (S.filter fun v => H.Adj u v) = (nc u).filter fun v => ¬(wg W).Adj u v := by
        rw [← hS, filter_filter]
        exact filter_congr fun v _ => by rw [hH, SimpleGraph.sdiff_adj]
      have h2 := card_filter_add_card_filter_not (s := nc u) (fun v => (wg W).Adj u v)
      rw [h1, ← e1] at h2
      change (W ∩ Zc u).card + (S.filter fun v => H.Adj u v).card = (nc u).card at h2
      rw [hncc] at h2
      have h3 := (abs_le.1 (hcrW u)).2
      rw [(hZcp u).1] at h3
      have h4 : (g : ℝ) ≤ 4 * cr G L u := by exact_mod_cast hcr u
      have h5 : q * cr G L u ≤ 1 / 2 * cr G L u := mul_le_mul_of_nonneg_right hq12 (Nat.cast_nonneg _)
      have h6 : ((W ∩ Zc u).card : ℝ) + (S.filter fun v => H.Adj u v).card = cr G L u := by exact_mod_cast h2
      have : (Δ : ℝ) ≤ (S.filter fun v => H.Adj u v).card := by linarith
      exact_mod_cast this
    obtain ⟨F, hFH, hFd⟩ := dense_factor H L f (f0 := f0) (d := d) (Δ := Δ) (b := b) (E := E) hLL hfbal hfb hdf
      (by omega)
      (fun u hu => hHdeg u Lᶜ (by
        ext v
        simp only [hnc, mem_filter, mem_univ, true_and, mem_compl, hu, not_true_eq_false, iff_false]
        exact and_comm))
      (fun u hu => hHdeg u L (by
        ext v
        simp only [hnc, mem_filter, mem_univ, true_and, mem_compl.1 hu, not_false_eq_true, iff_true]
        exact and_comm)) hb0
      (fun S _ T _ => by
        have h1 := mix_host (δ := δ) hN0 (by omega) hG.norm_le S T
        have h2 := mix_W hN0 hWE hnorm S T
        have h3 : eb H S T + eb (wg W) S T = eb G S T := by
          unfold eb
          rw [← card_union_of_disjoint, ← filter_or]
          · congr 1
            refine filter_congr fun a _ => ?_
            rw [hH, SimpleGraph.sdiff_adj]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact wg_le hWE h
            · intro h
              by_cases h' : (wg W).Adj a.1 a.2
              · exact Or.inr h'
              · exact Or.inl ⟨h, h'⟩
          · exact disjoint_filter.2 fun a _ h h' => ((SimpleGraph.sdiff_adj _ _ _ _).1 (hH ▸ h)).2 h'
        have h4 : (eb H S T : ℝ) + eb (wg W) S T = eb G S T := by exact_mod_cast h3
        have h5 : q * eb G S T ≤ 1 / 2 * eb G S T := mul_le_mul_of_nonneg_right hq12 (Nat.cast_nonneg _)
        have h6 : b * S.card * T.card ≤ (g : ℝ) / N * S.card * T.card / 2 := by
          have h7 : b ≤ (g : ℝ) / N / 2 := by rw [hb]; linarith
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)).trans_eq (by ring)
        have h8 : 0 ≤ (N : ℝ) * N * (N : ℝ) ^ (-δ) := mul_nonneg (mul_nonneg hNr.le hNr.le) hNδ
        rw [hE]; linarith only [h2, h4, h5, h6, h8, h1, hgE])
      (by linarith) hEb
    have hFW : ∀ u v, F.Adj u v → G.Adj u v ∧ ¬(wg W).Adj u v := fun u v h =>
      (SimpleGraph.sdiff_adj _ _ _ _).1 ((hH ▸ hFH : F ≤ G \ wg W) h)
    obtain ⟨A, hA⟩ : ∃ A : SimpleGraph (Fin N), A = wg W ⊔ F := ⟨_, rfl⟩
    have hAm : A ∈ factors G j := by
      have hAG : A ≤ G := by
        rw [hA]; exact sup_le (wg_le hWE) fun u v h => (hFW u v h).1
      refine hmemF A j hAG fun v => ?_
      suffices key : (univ.filter (A.Adj v)).card = j by convert key
      have e1 : univ.filter (A.Adj v) = univ.filter ((wg W).Adj v) ∪ univ.filter (F.Adj v) := by
        rw [← filter_or]
        exact filter_congr fun u _ => by rw [hA, SimpleGraph.sup_adj]
      rw [e1, card_union_of_disjoint, hFd]
      · change dg v + f v = j
        rw [add_comm]; exact hfdg v
      · exact disjoint_filter.2 fun u _ h h' => (hFW v u h').2 h
    have hAe : A.edgeFinset = W ∪ F.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a c =>
        rw [mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.mem_edgeSet, hA, SimpleGraph.sup_adj, wg_adj hWE]
    have hdWF : Disjoint W F.edgeFinset := by
      refine disjoint_left.2 fun e h1 h2 => ?_
      induction e using Sym2.ind with
      | _ a c =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h2
        exact (hFW a c h2).2 ((wg_adj hWE a c).2 h1)
    refine ⟨A, hAm, F.edgeFinset, SimpleGraph.edgeFinset_mono (show F ≤ A by rw [hA]; exact le_sup_right), ?_, ?_⟩
    · have h1 := F.sum_degrees_eq_twice_card_edges
      have h2 : ∑ v, F.degree v ≤ ∑ _v : Fin N, 2 * f0 := by
        refine sum_le_sum fun v _ => ?_
        have h3 : F.degree v = f v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hFd v]
          congr 1
          ext u; simp
        have := (hfb v).2
        omega
      rw [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have e : N * (2 * f0) = 2 * D := by rw [hD]; ring
      omega
    · rw [hAe, union_sdiff_cancel_right hdWF]
  -- counting
  set K : ℝ := V * Real.exp (2 * f0 * n) with hK
  have hK0 : 0 ≤ K := mul_nonneg hV0 (Real.exp_pos _).le
  have hwb : ∀ A ∈ factors G j, ∀ Fs ⊆ A.edgeFinset, Fs.card ≤ D →
      Motifs.wt G q (A.edgeFinset \ Fs) ≤ K * (N : ℝ) ^ Fs.card := by
    intro A hAm Fs hFs hFsc
    have hAr : IsRegular A j := isRegular_iff.2 (mem_factors.1 hAm).1
    have hAc : A.edgeFinset.card = n * j := by
      have h : ∀ (H : SimpleGraph (Fin (2 * n))), IsRegular H j → H.edgeFinset.card = n * j :=
        fun H hH => card_edges_regular hH
      subst hNdef
      exact h A hAr
    have hk : Fs.card ≤ n * j := hAc ▸ card_le_card hFs
    have hjg : n * j ≤ n * g := Nat.mul_le_mul_left _ (by omega)
    unfold Motifs.wt
    rw [card_sdiff_of_subset hFs, hAc, ← hEs, hEcard]
    set k := Fs.card with hkd
    have hexp : n * g - (n * j - k) = n * (g - j) + k := by
      rw [Nat.mul_sub]; omega
    rw [hexp]
    have a1 : q ^ (n * j - k) ≤ p ^ (n * j) * (N : ℝ) ^ k := by
      refine (pow_le_pow_left₀ hq0 hqp _).trans ?_
      have h1 : 1 ≤ p * N := by
        have := mul_le_mul_of_nonneg_right (hpN hj0) hNr.le
        rwa [inv_mul_cancel₀ hNr.ne'] at this
      have h2 : p ^ (n * j - k) * 1 ≤ p ^ (n * j - k) * (p * N) ^ k :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (pow_nonneg hp0 _)
      rw [mul_one, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk] at h2
      exact h2
    have a2 : (1 - q) ^ (n * (g - j) + k) ≤ (1 - p) ^ (n * (g - j)) * Real.exp (2 * f0 * n) := by
      have h1 : (1 - q) ^ (n * (g - j) + k) ≤ (1 - q) ^ (n * (g - j)) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_right _ _)
      have h2 : 1 - q ≤ (1 - p) * Real.exp (2 * f0 / g) := by
        have h3 := Real.add_one_le_exp (2 * (f0 : ℝ) / g)
        have h4 : q = p - f0 / g := by rw [hq, hp]; ring
        have h5 : 0 ≤ (f0 : ℝ) / g := by positivity
        have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - p by linarith)
        have h7 : 2 * (f0 : ℝ) / g = 2 * (f0 / g) := by ring
        have h8 : (f0 : ℝ) / g * (1 / 2) ≤ f0 / g * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) h5
        rw [h7] at h6 ⊢
        nlinarith
      refine h1.trans ((pow_le_pow_left₀ (by linarith) h2 _).trans ?_)
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (by linarith) _)
      have h3 : ((n * (g - j) : ℕ) : ℝ) ≤ n * g := by exact_mod_cast Nat.mul_le_mul_left n (Nat.sub_le g j)
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
      field_simp
    refine (mul_le_mul a1 a2 (pow_nonneg (by linarith) _)
      (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hNr.le _))).trans_eq ?_
    rw [hK, hV]; ring
  have hcount : ∑ W ∈ Ws, Motifs.wt G q W ≤ (factors G j).card * (K * ((N : ℝ) ^ (3 * D) * Real.exp 1)) := by
    set img : SimpleGraph (Fin N) → Finset (Finset (Sym2 (Fin N))) := fun A =>
      (A.edgeFinset.powerset.filter (fun F => F.card ≤ D)).image fun F => A.edgeFinset \ F with himg
    have hw0 : ∀ W, 0 ≤ Motifs.wt G q W := Motifs.wt_nonneg G hq0 hq1
    have hsub : Ws ⊆ (factors G j).biUnion img := by
      intro W hW
      obtain ⟨A, hAm, Fs, h1, h2, h3⟩ := hcompl W hW
      exact mem_biUnion.2 ⟨A, hAm, mem_image.2 ⟨Fs, mem_filter.2 ⟨mem_powerset.2 h1, h2⟩, h3.symm⟩⟩
    have hbU : ∀ s : Finset (SimpleGraph (Fin N)), ∑ W ∈ s.biUnion img, Motifs.wt G q W ≤ ∑ A ∈ s, ∑ W ∈ img A, Motifs.wt G q W := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [biUnion_insert, sum_insert ha]
        have h := sum_union_inter (s₁ := img a) (s₂ := s.biUnion img) (f := Motifs.wt G q)
        have h' : 0 ≤ ∑ W ∈ img a ∩ s.biUnion img, Motifs.wt G q W := sum_nonneg fun W _ => hw0 W
        linarith
    refine (sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hw0 W).trans ((hbU _).trans ?_)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun A hAm => ?_
    have h1 : ∑ W ∈ img A, Motifs.wt G q W ≤
        ∑ F ∈ A.edgeFinset.powerset.filter (fun F => F.card ≤ D), Motifs.wt G q (A.edgeFinset \ F) := by
      rw [himg]; dsimp only
      exact sum_image_le_of_nonneg fun W _ => hw0 W
    refine h1.trans ?_
    refine (sum_le_sum fun F hF => hwb A hAm F (mem_powerset.1 (mem_filter.1 hF).1) (mem_filter.1 hF).2).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_small _ hN1 ?_ D) hK0
    have hAr : IsRegular A j := isRegular_iff.2 (mem_factors.1 hAm).1
    have hAc : A.edgeFinset.card = n * j := by
      have h : ∀ (H : SimpleGraph (Fin (2 * n))), IsRegular H j → H.edgeFinset.card = n * j :=
        fun H hH => card_edges_regular hH
      subst hNdef
      exact h A hAr
    have h2 : n * j ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    rw [hAc, sq]; exact_mod_cast h2
  -- conclusion
  set T : ℝ := 2 * ((N : ℝ) ^ 2 + 1) * (Real.exp (2 * f0 * n) * ((N : ℝ) ^ (3 * D) * Real.exp 1)) with hT
  have hT0 : 0 < T := by positivity
  have h1 : 1 ≤ ((factors G j).card * V) * T := by
    have h := hweight.trans hcount
    rw [div_le_iff₀ (by positivity)] at h
    refine h.trans_eq ?_
    rw [hK, hT]; ring
  have h2 : T ≤ Real.exp (200 * Y) := by
    have a1 : 2 * ((N : ℝ) ^ 2 + 1) ≤ Real.exp (2 + 2 * Real.log N) := by
      have h3 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        linarith
      have h4 : (N : ℝ) ^ 2 = Real.exp (2 * Real.log N) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hNr]
      rw [Real.exp_add, ← h4]
      have h5 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
      have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (N : ℝ))
      linarith
    have a2 : (N : ℝ) ^ (3 * D) = Real.exp ((3 * D : ℕ) * Real.log N) := by
      rw [Real.exp_nat_mul, Real.exp_log hNr]
    rw [hT, a2]
    refine (mul_le_mul_of_nonneg_right a1 (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have b1 : (2 : ℝ) * f0 * n ≤ 2 * Y := by
      have e : (2 : ℝ) * f0 * n = f0 * N := by rw [hNn]; ring
      have := mul_le_mul_of_nonneg_right hf0u hNr.le
      linarith
    have b2 : ((3 * D : ℕ) : ℝ) * Real.log N ≤ 120 * Y := by
      have h3 : ((3 * D : ℕ) : ℝ) ≤ 3 * (N * (2 * x)) := by
        rw [hD]; push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf0u hNr.le) (by norm_num)
      have h4 := mul_le_mul h3 hlog hlog0 (by positivity)
      refine h4.trans_eq ?_
      rw [← hYe]; ring
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) hV0))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-200 * Y)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, show 200 * Y + -200 * Y = 0 by ring, Real.exp_zero, mul_one] at h4
  exact h4

end

end DenseHost.Existence
