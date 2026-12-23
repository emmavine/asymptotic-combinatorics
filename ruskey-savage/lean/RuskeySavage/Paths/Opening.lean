module

public import RuskeySavage.Tools.Stars
public import RuskeySavage.Statements.FlowAndPaths

@[expose] public section

/-!
# The opening lemma

One selected incidence is removed at every late double. What remains is a forest of paths (`open_forest`).
The demands grow by `w` times the degree of the removed edges, and `stars_correct` provides the new
weight. A terminal chord either was already the chord of an untouched component (`chord_untouched`), or has
an end that was interior, whose former demand was at most `2 ε`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## Combinatorics -/

section Comb

variable {M G F : Finset (Sym2 (V n))} {T : Finset (V n)}

lemma deg_union_free (hG : G ⊆ freeE M) (v : V n) : deg (M ∪ G) v = deg M v + deg G v :=
  deg_union_of_disjoint (Finset.disjoint_left.2 fun _ he he' => (mem_freeE.1 (hG he')).2 he) v

lemma loopless_union (hM : IsMatchingOf (Q n) M) (hG : G ⊆ freeE M) : IsLoopless (M ∪ G) :=
  fun e he hdiag => by
    have h1 : e ∈ (Q n).edgeSet := (mem_union.1 he).elim (hM.1 e) fun h => (mem_freeE.1 (hG h)).1
    induction e using Sym2.ind with
    | h u v => exact ((Q n).mem_edgeSet.1 h1).ne (Sym2.mk_isDiag_iff.1 hdiag)

variable (hM : IsMatchingOf (Q n) M) (hG : G ⊆ freeE M) (hGd : ∀ v, deg G v ≤ bdem M v)
  (hFG : F ⊆ G) (hT : ∀ t ∈ T, deg F t < deg G t)

include hM hG hGd

lemma deg_union_le_two (v : V n) : deg (M ∪ G) v ≤ 2 := by
  rw [deg_union_free hG]
  have h1 := hGd v
  have h2 := hM.2 v
  unfold bdem at h1; omega

include hFG hT

/-- After the removals no cycle is left. -/
lemma open_forest (hcyc : CyclesHit (M ∪ G) T) : IsLinearForest (M ∪ F) := by
  classical
  have hF : F ⊆ freeE M := hFG.trans hG
  have hloop := loopless_union hM hF
  have hsub : M ∪ F ⊆ M ∪ G := union_subset_union_right hFG
  refine ⟨hloop, fun v => (deg_le_of_subset hsub v).trans (deg_union_le_two hM hG hGd v), ?_⟩
  rw [isAcyc_iff_isAcyclic hloop]
  intro u c hc
  have hle : edgeGraph (M ∪ F) ≤ edgeGraph (M ∪ G) := fromEdgeSet_mono (by exact_mod_cast hsub)
  obtain ⟨t, ht, hts⟩ := hcyc u (c.mapLe hle) (hc.mapLe hle)
  rw [Walk.support_mapLe_eq_support] at hts
  -- `t` has two edges on the cycle
  set P := c.edges.toFinset with hP
  have hPF : P ⊆ M ∪ F := fun e he => by
    have := Walk.edges_subset_edgeSet c (List.mem_toFinset.1 he)
    rw [edgeGraph, edgeSet_fromEdgeSet] at this
    exact this.1
  have hdeg : deg P t = c.edges.countP fun e => t ∈ e := by
    unfold deg
    rw [hP, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hc.isTrail.edges_nodup.filter _)]
    congr 1; ext e; simp
  have heven : Even (deg P t) := by
    rw [hdeg]; exact (hc.isTrail.even_countP_edges_iff t).2 fun h => absurd rfl h
  have hpos : 0 < deg P t := by
    obtain ⟨e, he, hte⟩ : ∃ e ∈ c.edges, t ∈ e := by
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ x _ hadj p =>
        rw [Walk.support_cons, List.mem_cons] at hts
        rcases hts with rfl | hts
        · exact ⟨_, by rw [Walk.edges_cons]; exact List.mem_cons_self .., Sym2.mem_mk_left _ _⟩
        · by_cases htx : t = x
          · exact ⟨_, by rw [Walk.edges_cons]; exact List.mem_cons_self .., by
              rw [htx]; exact Sym2.mem_mk_right _ _⟩
          · have hnil : ¬ p.Nil := fun h => by
              rw [Walk.nil_iff_support_eq] at h
              rw [h, List.mem_singleton] at hts; exact htx hts
            obtain ⟨e, he, hte⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).1 hts
            exact ⟨e, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he, hte⟩
    exact card_pos.2 ⟨e, mem_filter.2 ⟨List.mem_toFinset.2 he, hte⟩⟩
  have h1 : 2 ≤ deg P t := by obtain ⟨k, hk⟩ := heven; omega
  have h2 := deg_le_of_subset hPF t
  have h3 := hT t ht
  have h4 := deg_union_free hF t
  have h5 := deg_union_free hG t
  have h6 := deg_union_le_two hM hG hGd t
  omega

/-- If the ends of a path of `M ∪ F` were already ends in `M ∪ G`, the component is untouched. -/
lemma chord_untouched {u v : V n} (hends : PathEnds (M ∪ F) u v) (hu : deg (M ∪ G) u = 1)
    (hv : deg (M ∪ G) v = 1) : PathEnds (M ∪ G) u v ∧ ∀ t ∈ T, ¬ Reach (M ∪ G) u t := by
  classical
  have hF : F ⊆ freeE M := hFG.trans hG
  have hloop := loopless_union hM hF
  have hsub : M ∪ F ⊆ M ∪ G := union_subset_union_right hFG
  have h2 : ∀ w, deg (M ∪ F) w ≤ 2 := fun w =>
    (deg_le_of_subset hsub w).trans (deg_union_le_two hM hG hGd w)
  obtain ⟨huv, hu1, hv1, hr⟩ := hends
  refine ⟨⟨huv, hu, hv, Reachable.mono (fromEdgeSet_mono (by exact_mod_cast hsub)) hr⟩,
    fun t ht hut => ?_⟩
  -- on the component of `u` in `M ∪ F` the degrees have not changed
  have hsame : ∀ w, Reach (M ∪ F) u w → deg (M ∪ F) w = deg (M ∪ G) w := by
    intro w hw
    by_cases hwu : w = u
    · rw [hwu, hu1, hu]
    by_cases hwv : w = v
    · rw [hwv, hv1, hv]
    have h3 := comp_rr_le hloop h2 u
    have h4 : ({u, v, w} : Finset (V n)) ⊆ univ.filter fun y => Reach (M ∪ F) u y := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hy with rfl | rfl | rfl
      exacts [Reachable.refl _, hr, hw]
    have h5 : ∑ y ∈ ({u, v, w} : Finset (V n)), ForestPieces.rr (M ∪ F) y ≤ 2 :=
      (sum_le_sum_of_subset h4).trans (by convert h3)
    rw [sum_insert (by simp [huv, Ne.symm hwu]), sum_insert (by simp [Ne.symm hwv]),
      sum_singleton] at h5
    unfold ForestPieces.rr at h5
    rw [hu1, hv1] at h5
    have h6 := h2 w
    have h7 := deg_le_of_subset hsub w
    have h8 := deg_union_le_two hM hG hGd w
    omega
  have hclosed : ∀ x y, Reach (M ∪ F) u x → s(x, y) ∈ M ∪ G → Reach (M ∪ F) u y := by
    intro x y hx he
    have h3 : (M ∪ F).filter (fun e => x ∈ e) = (M ∪ G).filter fun e => x ∈ e :=
      eq_of_subset_of_card_le (filter_subset_filter _ hsub) (hsame x hx).symm.le
    have h4 : s(x, y) ∈ (M ∪ F).filter fun e => x ∈ e := by
      rw [h3]; exact mem_filter.2 ⟨he, Sym2.mem_mk_left _ _⟩
    exact hx.trans' (reach_of_mem hloop (mem_filter.1 h4).1 (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_right _ _))
  have htF : Reach (M ∪ F) u t :=
    Components.reach_closed (fun w => Reach (M ∪ F) u w) hclosed hut (Reachable.refl _)
  have h3 := hsame t htF
  rw [deg_union_free hF, deg_union_free hG] at h3
  have := hT t ht
  omega

end Comb

/-! ## Numerical conditions -/

/-- Conditions on `n` for the opening lemma; `ε = 10 δ`. -/
structure OpenNum (a B C p : ℝ) (j n : ℕ) : Prop where
  star : StarNum a B C (10 * deltaP n) p j n
  eps : 10 * deltaP n ≤ 1 / 10
  quot : 2 * (n : ℝ) ^ (-a) + 16 / (n * (10 * deltaP n) ^ 2) ≤ (n : ℝ) ^ (-(a / 2))
  chord : 16 / (n * (10 * deltaP n) ^ 2) ≤ 10 * deltaP n / 2000
  chord' : 8 * (n : ℝ) ^ (-a) ≤ 1 / 2000

lemma eventually_openNum {a B C p : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hp : 2 * B + 3 ≤ p) (j : ℕ) : ∀ᶠ n : ℕ in atTop, OpenNum a B C p j n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) := fun c hc =>
    (tendsto_rpow_neg_atTop hc).comp hcast
  have hb : 0 < 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hm := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 - Real.log 2) hb).comp hcast
  -- comparisons of powers
  have c1 := eventually_rpow_le (c := 1 / 1000000) (α := -(988 / 1000)) (β := -(6 / 1000))
    (by norm_num) (by norm_num)
  have c2 := eventually_rpow_le (c := 1 / 2) (α := -(988 / 1000)) (β := -(a / 2)) (by norm_num)
    (by linarith)
  have c3 := eventually_rpow_le (c := 1 / (18 + 6 * (j : ℝ) + 1)) (α := -(86 / 100)) (β := -(1 / 2))
    (by positivity) (by norm_num)
  have c4 := eventually_rpow_le (c := 1 / 4) (α := -a) (β := -(a / 2)) (by norm_num) (by linarith)
  filter_upwards [eventually_ge_atTop 604, (hz a ha).eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 16000)),
    hcast.eventually_ge_atTop ((8 * j * 8) ^ ((j : ℝ) / 2)),
    (hz (6 / 1000) (by norm_num)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    hm.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)), c1, c2, c3, c4]
    with n g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast g1
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set δ := deltaP n with hδ
  have hδeq : δ = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := deltaP_eq
  have hδ0 : 0 < δ := by rw [hδeq]; exact Real.rpow_pos_of_pos hn0 _
  have hle : ∀ q r : ℝ, q ≤ r → (n : ℝ) ^ q ≤ (n : ℝ) ^ r := fun q r h =>
    Real.rpow_le_rpow_of_exponent_le hn1 h
  -- `16 / (n ε²) = 0.16 n^{-0.988}`
  have e1 : 16 / ((n : ℝ) * (10 * δ) ^ 2) = 16 / 100 * (n : ℝ) ^ (-(988 / 1000 : ℝ)) := by
    have h1 : (n : ℝ) * δ ^ 2 * (n : ℝ) ^ (-(988 / 1000 : ℝ)) = 1 := by
      have h2 : δ ^ 2 = (n : ℝ) ^ (-(12 / 1000 : ℝ)) := by
        rw [hδeq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      rw [h2]
      calc (n : ℝ) * (n : ℝ) ^ (-(12 / 1000 : ℝ)) * (n : ℝ) ^ (-(988 / 1000 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(12 / 1000 : ℝ)) * (n : ℝ) ^ (-(988 / 1000 : ℝ)) := by
            rw [Real.rpow_one]
        _ = 1 := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
    have h3 : (n : ℝ) * (10 * δ) ^ 2 = 100 * ((n : ℝ) * δ ^ 2) := by ring
    have h4 : (n : ℝ) * δ ^ 2 ≠ 0 := by positivity
    rw [h3]; field_simp; linarith
  have hy : 0 < (n : ℝ) ^ (-(988 / 1000 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hstar : StarNum a B C (10 * δ) p j n := by
    set z := (n : ℝ) ^ (-(86 / 100 : ℝ)) with hz'
    have hz0 : 0 < z := Real.rpow_pos_of_pos hn0 _
    have h16 : 16 * (n : ℝ) ^ (-(7 / 8 : ℝ)) / (10 * δ) ≤ 2 * z := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ z * δ := by
        rw [hδeq, hz', ← Real.rpow_add hn0]; exact hle _ _ (by norm_num)
      nlinarith
    have hκ : (n : ℝ) ^ (B - p) ≤ (n : ℝ) ^ (-(B + 3)) := hle _ _ (by linarith)
    have hκz : (n : ℝ) ^ (B - p) ≤ z := hle _ _ (by linarith)
    have hthird : (n : ℝ) ^ (B + 1 + 1) *
        ((n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) + (n : ℝ) ^ (B - p)) ≤ 2 * z := by
      have h1 : (n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) = (n : ℝ) ^ (-(B + 3)) := by
        calc _ = (n : ℝ) ^ (-(B + C + 4)) * (n : ℝ) ^ C * (n : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
      rw [h1]
      calc _ ≤ (n : ℝ) ^ (B + 1 + 1) * (2 * (n : ℝ) ^ (-(B + 3))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (n : ℝ) ^ (-(1 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hn0]; congr 2; ring
        _ ≤ 2 * z := by linarith [hle (-1) (-(86 / 100)) (by norm_num)]
    have hz2 : z ≤ 1 / 2 := by
      have h1 := hle (-(86 / 100)) (-(6 / 1000)) (by norm_num)
      linarith
    refine ⟨g1, by linarith, g3, by positivity, ?_, by linarith, ?_⟩
    · -- `2 · 2^n ≤ e^n ε / 2`
      simp only [Function.comp_apply, Real.rpow_one] at g5
      have e2 : Real.exp (-(1 - Real.log 2) * n) = 2 ^ n * Real.exp (-n) := by
        have : (2 : ℝ) ^ n = Real.exp (Real.log 2 * n) := by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
        rw [this, ← Real.exp_add]; congr 1; ring
      rw [e2] at g5
      have e3 : Real.exp (n : ℝ) * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
      have e4 : (n : ℝ)⁻¹ ≤ δ := by
        rw [hδeq, ← Real.rpow_neg_one]; exact hle _ _ (by norm_num)
      have e5 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
      have hpos : 0 ≤ Real.exp (n : ℝ) * (n : ℝ)⁻¹ := by positivity
      calc (2 : ℝ) * 2 ^ n = (Real.exp n * Real.exp (-n)) * ((n : ℝ)⁻¹ * n) * (2 * 2 ^ n) := by
            rw [e3, e5]; ring
        _ = 2 * (Real.exp n * (n : ℝ)⁻¹) * (n * (2 ^ n * Real.exp (-n))) := by ring
        _ ≤ 2 * (Real.exp n * (n : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left g5 (by positivity)
        _ ≤ 2 * (Real.exp n * δ) := by
            have := mul_le_mul_of_nonneg_left e4 (Real.exp_pos (n : ℝ)).le
            linarith
        _ ≤ Real.exp n * (10 * δ / 2) := by
            have := mul_pos (Real.exp_pos (n : ℝ)) hδ0
            linarith
    · have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : (j : ℝ) * (16 * (n : ℝ) ^ (-(7 / 8 : ℝ)) / (10 * δ) + (n : ℝ) ^ (B - p)) ≤
          j * (3 * z) := mul_le_mul_of_nonneg_left (by linarith) hj0
      have h2 : z * (18 + 6 * (j : ℝ) + 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at g8
        exact g8
      have h3 : (1 + 3) * (n : ℝ) ^ (B + 1 + 1) *
          ((n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) + (n : ℝ) ^ (B - p)) ≤ 8 * z := by
        calc _ = 4 * ((n : ℝ) ^ (B + 1 + 1) *
              ((n : ℝ) ^ (-(B + C + 4)) * 1 * ((n : ℝ) ^ C * n) + (n : ℝ) ^ (B - p))) := by ring
          _ ≤ 4 * (2 * z) := mul_le_mul_of_nonneg_left hthird (by norm_num)
          _ = _ := by ring
      linarith
  refine ⟨hstar, ?_, ?_, ?_, by linarith⟩
  · change 10 * δ ≤ 1 / 10; rw [hδeq]; linarith
  · change 2 * (n : ℝ) ^ (-a) + 16 / (n * (10 * δ) ^ 2) ≤ _
    rw [e1]; linarith
  · change 16 / (n * (10 * δ) ^ 2) ≤ 10 * δ / 2000
    rw [e1]
    rw [← hδeq] at g6
    linarith

/-! ## The opening -/

/-- The opening lemma for a given `n`. -/
theorem open_core {a B C C' p : ℝ} {H R j p₀ : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {G : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ} {T : Finset (V n)}
    (h : OpenHyp a B C (H + 1) p₀ M o G W T) (hN : OpenNum a B C' p j n) (ha : 0 < a) (hB : 0 ≤ B)
    (hC' : 0 ≤ C') (hCC : C + 1 ≤ C') (hp : (p₀ : ℝ) = p)
    (hj : j = ⌊2 * ((B + C' + 4) + 1) / a⌋₊ + 1) (hjH : j + 1 ≤ H) (hRH : R ≤ H)
    (hst : ∀ (S : Finset (V n)) (Al : V n → Finset (V n)),
      (∀ v ∈ S, (∀ u ∈ Al v, (Q n).Adj v u) ∧ 1 / 2 * (n : ℝ) ≤ (Al v).card) →
      (∀ x, ((S ∩ ball x R).card : ℝ) ≤ (n : ℝ) ^ C') →
      ∃ At : V n → Finset (V n), (∀ v ∈ S, At v ⊆ Al v ∧ 1 / 2 * (n : ℝ) / 2 ≤ (At v).card) ∧
        ∀ u, ((S.filter fun v => u ∈ At v).card : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ)) :
    ∃ (F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ), F ⊆ G ∧ (∀ t ∈ T, deg F t < deg G t) ∧
      ForestState (a / 2) (B + 1) (10 * deltaP n) (1 / 1000) M F Y := by
  classical
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hN.star.large
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : 2 ≤ n := by have := hN.star.large; omega
  have hMm : IsMatchingOf (Q n) M := h.maximal.1
  set ε : ℝ := 10 * deltaP n with hε
  have hε0 : 0 < ε := hN.star.nu_pos
  have hε1 : ε ≤ 1 / 10 := hN.eps
  set w : ℝ := 1 - ε with hw
  have hw0 : 0 < w := by linarith
  have hwP : wP n = w := rfl
  -- remove one edge at each late double
  have hex : ∀ t ∈ T, ∃ e ∈ G, t ∈ e := fun t ht => deg_pos_iff.1 (h.late t ht).2
  choose! g hgG hgt using hex
  set R₀ : Finset (Sym2 (V n)) := T.image g with hR₀
  have hR₀G : R₀ ⊆ G := fun e he => by obtain ⟨t, ht, rfl⟩ := mem_image.1 he; exact hgG t ht
  set F := G \ R₀ with hF
  have hFG : F ⊆ G := sdiff_subset
  have hFE : F ⊆ freeE M := hFG.trans h.sel_free
  have hdegR : ∀ v, deg G v = deg F v + deg R₀ v := fun v => by
    unfold deg
    rw [← card_union_of_disjoint, ← filter_union, hF, sdiff_union_of_subset hR₀G]
    exact disjoint_filter_filter disjoint_sdiff_self_left
  have hTd : ∀ t ∈ T, deg F t < deg G t := fun t ht => by
    have h1 : 0 < deg R₀ t := deg_pos_iff.2 ⟨g t, mem_image_of_mem g ht, hgt t ht⟩
    have := hdegR t; omega
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  -- degrees and demands
  have hb1 : ∀ v, (1 : ℝ) ≤ bdem M v ∧ (bdem M v : ℝ) ≤ 2 := fun v => by
    have h1 := hMm.2 v
    have h2 : 1 ≤ bdem M v ∧ bdem M v ≤ 2 := by unfold bdem; omega
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  have hd : ∀ v, wdeg W v = bdem M v - w * deg G v := fun v => by rw [h.deg_eq]; rfl
  have hGb : ∀ v, (deg G v : ℝ) ≤ bdem M v := fun v => by exact_mod_cast h.sel_deg v
  have hdlow : ∀ v, ε ≤ wdeg W v := fun v => by
    rw [hd]
    have h1 := mul_le_mul_of_nonneg_left (hGb v) hw0.le
    have h2 := (hb1 v).1
    nlinarith
  have hdhigh : ∀ v, wdeg W v ≤ 2 := fun v => by
    rw [hd]
    have : 0 ≤ w * deg G v := by positivity
    linarith [(hb1 v).2]
  set t : V n → ℝ := fun v => w * deg R₀ v with ht
  have ht0 : ∀ v, 0 ≤ t v := fun v => by simp only [ht]; positivity
  have ht2 : ∀ v, t v ≤ 2 := fun v => by
    simp only [ht]
    have h1 : (deg R₀ v : ℝ) ≤ deg G v := by exact_mod_cast deg_le_of_subset hR₀G v
    have h2 := hGb v
    have h3 := (hb1 v).2
    have h4 : (0 : ℝ) ≤ deg R₀ v := Nat.cast_nonneg _
    nlinarith
  have htne : ∀ v, t v ≠ 0 → ∃ x ∈ T, v ∈ g x := fun v hv => by
    have h1 : 0 < deg R₀ v := Nat.pos_of_ne_zero fun h0 => hv (by simp only [ht]; rw [h0]; simp)
    obtain ⟨e, he, hve⟩ := deg_pos_iff.1 h1
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    exact ⟨x, hx, hve⟩
  -- centers are dispersed
  have hcent : ∀ x, (((univ.filter fun v => t v ≠ 0) ∩ ball x H).card : ℝ) ≤ (n : ℝ) ^ C' := by
    intro x
    have hsub : (univ.filter fun v => t v ≠ 0) ∩ ball x H ⊆
        (T ∩ ball x (H + 1)).biUnion fun y => univ.filter fun v => v ∈ g y := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      obtain ⟨y, hy, hvy⟩ := htne v (mem_filter.1 hv1).2
      refine mem_biUnion.2 ⟨y, mem_inter.2 ⟨hy, mem_filter.2 ⟨mem_univ _, ?_⟩⟩,
        mem_filter.2 ⟨mem_univ _, hvy⟩⟩
      have h1 : hammingDist x v ≤ H := (mem_filter.1 hv2).2
      have h2 : hammingDist v y ≤ 1 := by
        by_cases hvy' : v = y
        · rw [hvy', hammingDist_self]; omega
        · have h3 : g y = s(v, y) := (Sym2.mem_and_mem_iff hvy').1 ⟨hvy, hgt y hy⟩
          have h4 : s(v, y) ∈ freeE M := by rw [← h3]; exact h.sel_free (hgG y hy)
          exact le_of_eq (freeE_adj h4)
      have h3 := hammingDist_triangle x v y
      omega
    have h1 : (((univ.filter fun v => t v ≠ 0) ∩ ball x H).card : ℝ) ≤
        (T ∩ ball x (H + 1)).card * 2 := by
      have h2 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ 2 fun y _ => ?_)
      · exact_mod_cast h2
      · induction g y using Sym2.ind with
        | h p q =>
          refine (card_le_card (t := {p, q}) fun z hz => ?_).trans card_le_two
          simpa using (mem_filter.1 hz).2
    have h2 := h.late_ball x
    calc _ ≤ ((T ∩ ball x (H + 1)).card : ℝ) * 2 := h1
      _ ≤ (n : ℝ) ^ C * n := mul_le_mul h2 (by linarith) (by norm_num) (by positivity)
      _ = (n : ℝ) ^ (C + 1) := by rw [Real.rpow_add hn0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hCC
  -- balances
  have htind : ∀ v, t v = ∑ u, w * indic R₀ s(v, u) := fun v => by
    simp only [ht]; rw [← mul_sum, ← wdeg_indic]; rfl
  have hRE : R₀ ⊆ freeE M := hR₀G.trans h.sel_free
  have hoff : ∀ e ∉ freeE M, w * indic R₀ e = 0 := fun e he => by
    unfold indic; rw [if_neg fun h => he (hRE h), mul_zero]
  have hbal : ∑ v, sgn v * t v = 0 := by
    simp only [htind]; exact sum_signed_inner hoff hσE univ
  have hreg : ∀ s, o = some s →
      |∑ v ∈ region (some s) false, sgn v * t v| ≤ freeDir M s * (n : ℝ) ^ (-p) := by
    intro s hs
    have h1 : ∑ v ∈ region (some s) false, sgn v * t v =
        ∑ v ∈ region (some s) false, sgn v * ∑ u ∈ region (some s) true, w * indic R₀ s(v, u) := by
      have h2 := sum_signed_inner hoff hσE (region (some s) false)
      rw [← sub_zero (∑ v ∈ _, sgn v * t v), ← h2, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [htind, ← mul_sub]
      congr 1
      have h3 := sum_filter_add_sum_filter_not univ (fun u : V n => u ∈ region (some s) false)
        fun u => w * indic R₀ s(v, u)
      have h4 : (univ.filter fun u : V n => u ∈ region (some s) false) = region (some s) false := by
        ext u; simp
      have h5 : (univ.filter fun u : V n => ¬ u ∈ region (some s) false) = region (some s) true := by
        ext u; simp
      rw [h4, h5] at h3
      linarith
    rw [h1]
    -- crossing removed edges come from late doubles touching a vertical free edge
    set P := (region (some s) false ×ˢ region (some s) true).filter
      fun q : V n × V n => s(q.1, q.2) ∈ R₀ with hP
    have hPc : P.card ≤ (T.filter fun x => 0 < deg (freeVert M o) x).card := by
      have h2 : P.card ≤ ((T.filter fun x => 0 < deg (freeVert M o) x).image g).card := by
        refine card_le_card_of_injOn (fun q => s(q.1, q.2)) (fun q hq => ?_) fun q hq q' hq' hqq => ?_
        · obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
          obtain ⟨hq3, hq4⟩ := mem_product.1 hq1
          rw [mem_region_some] at hq3 hq4
          obtain ⟨x, hx, hxe⟩ := mem_image.1 hq2
          refine mem_coe.2 (mem_image.2 ⟨x, mem_filter.2 ⟨hx, deg_pos_iff.2 ⟨g x, ?_, hgt x hx⟩⟩, hxe⟩)
          have h3 : g x ∈ freeE M := h.sel_free (hgG x hx)
          refine mem_filter.2 ⟨h3, s, hs, ?_⟩
          rw [hxe] at h3 ⊢
          obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj h3)
          have hi' : q.2 = fl i q.1 := hi
          have : s = i := by
            by_contra hne
            rw [hi', fl_other hne, hq3] at hq4; exact Bool.false_ne_true hq4
          rw [this]; exact ⟨q.1, by rw [hi']⟩
        · obtain ⟨h3, h4⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 hq)).1
          obtain ⟨h5, h6⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 hq')).1
          rw [mem_region_some] at h3 h4 h5 h6
          rcases Sym2.eq_iff.1 hqq with ⟨h7, h8⟩ | ⟨h7, h8⟩
          · exact Prod.ext h7 h8
          · rw [h7, h6] at h3; exact absurd h3.symm Bool.false_ne_true
      exact h2.trans card_image_le
    have h2 : |∑ v ∈ region (some s) false, sgn v *
        ∑ u ∈ region (some s) true, w * indic R₀ s(v, u)| ≤ P.card := by
      calc _ ≤ ∑ v ∈ region (some s) false, |sgn v *
            ∑ u ∈ region (some s) true, w * indic R₀ s(v, u)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ region (some s) false, ∑ u ∈ region (some s) true,
              (if s(v, u) ∈ R₀ then (1 : ℝ) else 0) := sum_le_sum fun v _ => by
            have h3 : |sgn v| = 1 := by rcases sgn_eq v with h | h <;> rw [h] <;> norm_num
            rw [abs_mul, h3, one_mul]
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
            unfold indic
            split_ifs
            · rw [mul_one, abs_of_pos hw0]; linarith
            · simp
        _ = P.card := by
            rw [← sum_product', hP, card_filter]; push_cast; rfl
    refine h2.trans ?_
    have h3 := h.late_vert s hs
    rw [hp] at h3
    exact (by exact_mod_cast hPc : (P.card : ℝ) ≤ _).trans h3
  -- the stars
  have hD : StarData a B C' ε p H M o W t :=
    ⟨hMm.2, h.inCase, h.weight, hdlow, hdhigh, h.floor, h.quot, ht0, ht2, hcent, hbal, hreg⟩
  obtain ⟨At, hAt1, hAt2⟩ := hst (univ.filter fun v => t v ≠ 0)
    (fun v => (univ.filter fun i => i ∈ hdirs o ∧ s(v, fl i v) ∈ freeE M).image fun i => fl i v)
    (fun v _ => ⟨fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
      exact freeE_adj (mem_filter.1 hi).2.2, by
      rw [card_image_of_injective _ (line1_injective v)]
      have h1 : (hdirs o).card ≤ (univ.filter fun i => i ∈ hdirs o ∧ s(v, fl i v) ∈ freeE M).card +
          ((hdirs o).filter fun i => s(v, fl i v) ∈ M).card := by
        rw [← card_union_add_card_inter]
        refine le_trans (card_le_card fun i hi => ?_) (Nat.le_add_right _ _)
        by_cases h2 : s(v, fl i v) ∈ M
        · exact mem_union_right _ (mem_filter.2 ⟨hi, h2⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hi, mem_freeE.2 ⟨fl_mem_edge i v, h2⟩⟩)
      have h2 := card_matched_le hMm.2 v (hdirs o)
      have h3 := card_hdirs_ge o
      have h4 : n ≤ (univ.filter fun i => i ∈ hdirs o ∧ s(v, fl i v) ∈ freeE M).card + 2 := by omega
      have h5 : (n : ℝ) ≤
          (univ.filter fun i => i ∈ hdirs o ∧ s(v, fl i v) ∈ freeE M).card + 2 := by
        exact_mod_cast h4
      linarith⟩)
    (fun x => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (hcent x)
      obtain ⟨h1, h2⟩ := mem_inter.1 hv
      exact mem_inter.2 ⟨h1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 h2).2.trans hRH⟩⟩)
  obtain ⟨W₁, Z, hW₁, hZ, hW₁e, hZe, hYd⟩ := stars_correct hD hN.star ha hB hC' hj hjH ⟨At, hAt1, hAt2⟩
  set η : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  have hη2 : η ≤ 1 / 2 := by
    have h1 : η * η = (n : ℝ)⁻¹ := by
      rw [hη, ← Real.rpow_add hn0, ← Real.rpow_neg_one]; norm_num
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hW0 := h.weight.nonneg
  have hW₁hi : ∀ e, W₁ e ≤ 2 * W e := fun e => by
    have h1 := (abs_le.1 (hW₁e e)).2
    have h2 := mul_le_mul_of_nonneg_right hη2 (hW0 e)
    linarith [hW0 e]
  have hW₁lo : ∀ e, 1 / 2 * W e ≤ W₁ e := fun e => by
    have h1 := (abs_le.1 (hW₁e e)).1
    have h2 := mul_le_mul_of_nonneg_right hη2 (hW0 e)
    linarith
  set Y : Sym2 (V n) → ℝ := fun e => W₁ e + Z e with hY
  have hYw : IsWeight (freeE M) Y :=
    ⟨fun e => add_nonneg (hW₁.nonneg e) (hZ.nonneg e), fun e he => by
      simp only [hY]; rw [hW₁.off e he, hZ.off e he, add_zero]⟩
  have hYdeg : ∀ v, wdeg Y v = bdem M v - w * deg F v := fun v => by
    have h1 : wdeg Y v = wdeg W₁ v + wdeg Z v := by
      unfold wdeg; simp only [hY]; rw [sum_add_distrib]
    rw [h1, hYd, hd]
    have h2 : (deg G v : ℝ) = deg F v + deg R₀ v := by exact_mod_cast hdegR v
    simp only [ht]; rw [h2]; ring
  have hdd : ∀ v, wdeg W v ≤ wdeg Y v := fun v => by
    rw [hYdeg, hd]
    have h2 : (deg F v : ℝ) ≤ deg G v := by exact_mod_cast deg_le_of_subset hFG v
    have := mul_le_mul_of_nonneg_left h2 hw0.le
    linarith
  have hYlow : ∀ v, ε ≤ wdeg Y v := fun v => (hdlow v).trans (hdd v)
  have hprod : ∀ u v, wdeg W u * wdeg W v ≤ wdeg Y u * wdeg Y v := fun u v =>
    mul_le_mul (hdd u) (hdd v) (hε0.le.trans (hdlow v)) (hε0.le.trans (hYlow u))
  -- the star part is negligible
  have hZsmall : ∀ u v, Z s(u, v) ≤ 16 / (n * ε ^ 2) * (wdeg Y u * wdeg Y v) := fun u v => by
    have h1 : ε * ε ≤ wdeg Y u * wdeg Y v :=
      mul_le_mul (hYlow u) (hYlow v) hε0.le (hε0.le.trans (hYlow u))
    calc Z s(u, v) ≤ 16 / n := hZe _
      _ = 16 / (n * ε ^ 2) * (ε * ε) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hforest := open_forest hMm h.sel_free h.sel_deg hFG hTd h.cycles
  refine ⟨F, Y, hFG, hTd, ⟨hFE, hforest, hYw, hYdeg, fun e he => ?_, fun u v => ?_, fun u v huv => ?_⟩⟩
  · -- floor
    have h1 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le two_pos (by linarith)
    have h3 := h.floor e he
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (-B) := by positivity
    calc (n : ℝ) ^ (-(B + 1)) ≤ (n : ℝ) ^ (-B) * (1 / 2) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 h4
      _ ≤ W₁ e := by linarith [hW₁lo e]
      _ ≤ Y e := le_add_of_nonneg_right (hZ.nonneg e)
  · -- quotient
    have h1 : W₁ s(u, v) ≤ 2 * (n : ℝ) ^ (-a) * (wdeg Y u * wdeg Y v) := by
      calc _ ≤ 2 * W s(u, v) := hW₁hi _
        _ ≤ 2 * ((n : ℝ) ^ (-a) * (wdeg W u * wdeg W v)) :=
            mul_le_mul_of_nonneg_left (h.quot u v) two_pos.le
        _ ≤ 2 * ((n : ℝ) ^ (-a) * (wdeg Y u * wdeg Y v)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hprod u v) (by positivity)) two_pos.le
        _ = _ := by ring
    have h2 : 0 ≤ wdeg Y u * wdeg Y v :=
      mul_nonneg (hε0.le.trans (hYlow u)) (hε0.le.trans (hYlow v))
    calc Y s(u, v) ≤ (2 * (n : ℝ) ^ (-a) + 16 / (n * ε ^ 2)) * (wdeg Y u * wdeg Y v) := by
          rw [add_mul]; exact add_le_add h1 (hZsmall u v)
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.quot h2
  · -- terminal chords
    obtain ⟨hfree, a', b', heq, hends, ⟨g₀, hg₀, hcomp⟩, -⟩ := mem_chords.1 huv
    have h2 : 0 ≤ wdeg Y a' * wdeg Y b' :=
      mul_nonneg (hε0.le.trans (hYlow a')) (hε0.le.trans (hYlow b'))
    have hZc : Z s(a', b') ≤ ε / 2000 * (wdeg Y a' * wdeg Y b') :=
      (hZsmall a' b').trans (mul_le_mul_of_nonneg_right hN.chord h2)
    have hmain : W s(a', b') ≤ ε / 4000 * (wdeg Y a' * wdeg Y b') := by
      obtain ⟨hne, hda, hdb, hr⟩ := hends
      have hFG' : M ∪ F ⊆ M ∪ G := union_subset_union_right hFG
      have ha2 := deg_union_le_two hMm h.sel_free h.sel_deg a'
      have hb2 := deg_union_le_two hMm h.sel_free h.sel_deg b'
      have ha1' := deg_le_of_subset hFG' a'
      have hb1' := deg_le_of_subset hFG' b'
      by_cases hcase : deg (M ∪ G) a' = 1 ∧ deg (M ∪ G) b' = 1
      · -- untouched component
        obtain ⟨hP, hTn⟩ := chord_untouched hMm h.sel_free h.sel_deg hFG hTd ⟨hne, hda, hdb, hr⟩
          hcase.1 hcase.2
        have hch : s(a', b') ∈ chords M G T := by
          refine mem_chords.2 ⟨by rw [← heq]; exact hfree, a', b', rfl, hP, ⟨g₀, hFG hg₀, ?_⟩, hTn⟩
          obtain ⟨x, hx, hxr⟩ := hcomp
          exact ⟨x, hx, Reachable.mono (fromEdgeSet_mono (by exact_mod_cast hFG')) hxr⟩
        have h3 := h.chord a' b' hch
        have h4 : deltaP n / 1000 ≤ ε / 4000 := by
          rw [hε] at hε0 ⊢; linarith
        have h5 : 0 ≤ wdeg W a' * wdeg W b' :=
          mul_nonneg (hε0.le.trans (hdlow a')) (hε0.le.trans (hdlow b'))
        calc _ ≤ deltaP n / 1000 * (wdeg W a' * wdeg W b') := h3
          _ ≤ ε / 4000 * (wdeg W a' * wdeg W b') := mul_le_mul_of_nonneg_right h4 h5
          _ ≤ _ := mul_le_mul_of_nonneg_left (hprod a' b') (by positivity)
      · -- an end was interior: its former demand is at most `2 ε`
        have hdegF : ∀ x, deg (M ∪ F) x = deg M x + deg F x := deg_union_free hFE
        have hdegG : ∀ x, deg (M ∪ G) x = deg M x + deg G x := deg_union_free h.sel_free
        have hYone : ∀ x, deg (M ∪ F) x = 1 → 1 ≤ wdeg Y x := fun x hx => by
          rw [hdegF] at hx
          have h3 := hMm.2 x
          rw [hYdeg]
          rcases Nat.eq_zero_or_pos (deg M x) with h4 | h4
          · have h5 : deg F x = 1 := by omega
            have h6 : bdem M x = 2 := by unfold bdem; omega
            rw [h5, h6]; push_cast; linarith
          · have h5 : deg F x = 0 := by omega
            have h6 : bdem M x = 1 := by unfold bdem; omega
            rw [h5, h6]; push_cast; linarith
        have hWtwo : ∀ x, deg (M ∪ G) x = 2 → wdeg W x ≤ 2 * ε := fun x hx => by
          rw [hdegG] at hx
          have h3 := hMm.2 x
          have h4 : deg G x = bdem M x := by unfold bdem; omega
          rw [hd, h4]
          have := (hb1 x).2
          have h5 : (bdem M x : ℝ) - w * bdem M x = ε * bdem M x := by rw [hw]; ring
          rw [h5]; nlinarith
        have h3 : wdeg W a' * wdeg W b' ≤ 4 * ε := by
          have h4 : deg (M ∪ G) a' = 2 ∨ deg (M ∪ G) b' = 2 := by
            by_contra hcon
            rw [not_or] at hcon
            exact hcase ⟨by omega, by omega⟩
          have h5 := hε0.le.trans (hdlow a')
          have h6 := hε0.le.trans (hdlow b')
          rcases h4 with h4 | h4
          · calc _ ≤ 2 * ε * 2 := mul_le_mul (hWtwo a' h4) (hdhigh b') h6 (by linarith)
              _ = _ := by ring
          · calc _ ≤ 2 * (2 * ε) := mul_le_mul (hdhigh a') (hWtwo b' h4) h6 (by norm_num)
              _ = _ := by ring
        have h4 : 1 ≤ wdeg Y a' * wdeg Y b' := one_le_mul_of_one_le_of_one_le (hYone a' hda) (hYone b' hdb)
        calc W s(a', b') ≤ (n : ℝ) ^ (-a) * (wdeg W a' * wdeg W b') := h.quot a' b'
          _ ≤ (n : ℝ) ^ (-a) * (4 * ε) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ ε / 4000 * 1 := by
              have := mul_le_mul_of_nonneg_right hN.chord' hε0.le
              linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hfin : Y s(a', b') ≤ ε * (1 / 1000) * (wdeg Y a' * wdeg Y b') := by
      simp only [hY]
      linarith [hW₁hi s(a', b')]
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfin
    · rw [Sym2.eq_swap, mul_comm (wdeg Y u)]; exact hfin

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology Proofs

/-- **The opening lemma**: the hypothesis `StepOpen` of the main proof. -/
theorem stepOpen : StepOpen := by
  intro a B C ha ha1 hB
  set C' : ℝ := max C 0 + 1 with hC'
  have hC'0 : 0 ≤ C' := by have := le_max_right C 0; linarith
  set p₀ : ℕ := ⌈2 * B + 3⌉₊ with hp₀
  set j : ℕ := ⌊2 * ((B + C' + 4) + 1) / a⌋₊ + 1 with hj
  set R : ℕ := ⌈8 * (C' + 2)⌉₊ + 2 with hR
  set H : ℕ := max R (j + 1) with hH
  obtain ⟨n₁, h₁⟩ := Combined.Flow.toolStars (1 / 2) C' (by norm_num) hC'0
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (eventually_openNum (p := (p₀ : ℝ)) ha ha1 hB.le hC'0
    (Nat.le_ceil _) j)
  refine ⟨H + 1, by omega, max n₁ n₂, fun n hn M o G W T h => ?_⟩
  exact open_core h (h₂ n ((le_max_right _ _).trans hn)) ha hB.le hC'0
    (by have := le_max_left C 0; linarith) rfl hj (le_max_right _ _) (le_max_left R (j + 1))
    (h₁ n ((le_max_left _ _).trans hn))

end Combined
