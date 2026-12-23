module

public import SpanningTree.Corollaries

/-!
# The first conjecture in its original form, and Frieze's theorem for complete graphs
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace SpanningTree

universe u

/-- From "for every `e > 0`, eventually `P l e`" to a function tending to `0`. -/
lemma exists_error_fun (P : ℕ → ℝ → Prop) (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ l, P l B)
    (hev : ∀ e : ℝ, 0 < e → ∃ L : ℕ, ∀ l ≥ L, P l e)
    (hcl : ∀ l x, 0 ≤ x → (∀ y > x, ∃ z < y, P l z) → P l x) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ l, P l (ε l) := by
  obtain ⟨B, hB0, hB⟩ := hB
  let S : ℕ → Set ℝ := fun l => {e | 0 ≤ e ∧ P l e}
  have hbdd : ∀ l, BddBelow (S l) := fun l => ⟨0, fun e he => he.1⟩
  have hne : ∀ l, (S l).Nonempty := fun l => ⟨B, hB0, hB l⟩
  have h0 : ∀ l, 0 ≤ sInf (S l) := fun l => le_csInf (hne l) fun e he => he.1
  refine ⟨fun l => sInf (S l), ?_, fun l => hcl l _ (h0 l) fun y hy => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨L, h⟩ := hev (e / 2) (half_pos he)
    filter_upwards [eventually_ge_atTop L] with l hl
    have h2 : sInf (S l) ≤ e / 2 := csInf_le (hbdd _) ⟨by positivity, h l hl⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 l)]; linarith
  · obtain ⟨z, hz, hlt⟩ := exists_lt_of_csInf_lt (hne l) hy
    exact ⟨z, hlt, hz.2⟩

lemma le_of_closed {a x q : ℝ} (hq : 0 ≤ q) (h : ∀ y > x, ∃ z < y, a ≤ z * q) : a ≤ x * q := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨z, hz, haz⟩ := h (x + e / (q + 1)) (by have : 0 < e / (q + 1) := by positivity
                                                 linarith)
  refine haz.trans ((mul_le_mul_of_nonneg_right hz.le hq).trans ?_)
  rw [add_mul]
  refine add_le_add le_rfl ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The statement of the first conjecture for one error value. -/
def ConjOK (C : ℝ) (l : ℕ) (e : ℝ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (r α : ℝ), 0 < r →
    α ≤ C * r ^ (-(1 / 3) : ℝ) → G.Connected → G.IsEdgeConnected l →
    r ≤ G.minDegree → (G.maxDegree : ℝ) ≤ (1 + α) * r →
    |mst G - (Fintype.card V : ℝ) / r * zeta3| ≤ e * ((Fintype.card V : ℝ) / r)

/-- Replacing `δ` by `r`. -/
lemma replace_r {m n d r α e : ℝ} (hn : 0 ≤ n) (hr : 0 < r) (hrd : r ≤ d) (hd : d ≤ (1 + α) * r)
    (he : 0 ≤ e) (h : |m - n / d * zeta3| ≤ e * (n / d)) :
    |m - n / r * zeta3| ≤ (e + α * zeta3) * (n / r) := by
  have hz := zeta3_nonneg
  have hd0 : 0 < d := hr.trans_le hrd
  have h1 : n / d ≤ n / r := div_le_div_of_nonneg_left hn hr hrd
  have h2 : n / r - n / d ≤ α * (n / r) := by
    have e1 : n / r - n / d = n / r * ((d - r) / d) := by field_simp
    have h3 : (d - r) / d ≤ α := by
      have hα : 0 ≤ α := by nlinarith
      rw [div_le_iff₀ hd0]; nlinarith
    rw [e1, mul_comm α]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 he
  have h5 := mul_le_mul_of_nonneg_right h2 hz
  have h6 := mul_le_mul_of_nonneg_right h1 hz
  rw [abs_le] at *
  constructor <;> nlinarith

/-- **The first conjecture of Frieze, Ruszinkó and Thoma.** -/
theorem conjectureOne : ConjectureOne.{u} := by
  intro C
  have hz := zeta3_nonneg
  have key : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ l, ConjOK.{u} C l (ε l) := by
    refine exists_error_fun _ ?_ ?_ ?_
    · obtain ⟨B, hB0, hB⟩ := errOK_exists.{u}
      refine ⟨B + zeta3, by positivity, fun l V _ G r α hr _ hG hGl hrd hD => ?_⟩
      have h1 := hB l ((G.maxDegree : ℝ) / G.minDegree) V G hG hGl (by
        have : (0 : ℝ) < G.minDegree := hr.trans_le hrd
        have h2 : (G.maxDegree : ℝ) / G.minDegree * G.minDegree = G.maxDegree := by field_simp
        rw [add_mul, h2]; linarith)
      have hd0 : (0 : ℝ) < G.minDegree := hr.trans_le hrd
      have h3 : (Fintype.card V : ℝ) / G.minDegree ≤ Fintype.card V / r :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr hrd
      have h4 := mul_le_mul_of_nonneg_left h3 hB0
      have h5 := mul_le_mul_of_nonneg_right h3 hz
      have h6 : 0 ≤ (Fintype.card V : ℝ) / G.minDegree * zeta3 := by positivity
      rw [abs_le] at *
      constructor <;> nlinarith
    · intro e he
      obtain ⟨L, η₀, hη₀, h⟩ := errOK_eventually.{u} (half_pos he)
      -- `R` such that `C * r^(-1/3)` is small for `r ≥ R`
      have h1 : Tendsto (fun r : ℝ => C * r ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul C
      obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually_lt_const
        (show 0 < min η₀ (e / 2 / (zeta3 + 1)) by positivity))
      let R' := max R 1
      refine ⟨max L (⌈R' + |C| * R'⌉₊ + 1), fun l hl V _ G r α hr hα hG hGl hrd hD => ?_⟩
      have hd0 : (0 : ℝ) < G.minDegree := hr.trans_le hrd
      have hd1 : 1 ≤ G.minDegree := by exact_mod_cast hd0
      have hld : (l : ℝ) ≤ G.minDegree := by exact_mod_cast le_minDegree hG hGl hd1
      have hmm : (G.minDegree : ℝ) ≤ G.maxDegree := by exact_mod_cast G.minDegree_le_maxDegree
      have hα0 : 0 ≤ α := by nlinarith
      have hR1 : 1 ≤ R' := le_max_right _ _
      have hrR : R ≤ r := by
        by_contra hlt
        push Not at hlt
        have hlt' : r ≤ R' := hlt.le.trans (le_max_left _ _)
        have a1 : (⌈R' + |C| * R'⌉₊ : ℝ) + 1 ≤ l := by exact_mod_cast (le_max_right _ _).trans hl
        have a2 := Nat.le_ceil (R' + |C| * R')
        -- `α r ≤ |C| r^(2/3) ≤ |C| R'`
        have a3 : α * r ≤ |C| * R' := by
          have b1 : r ^ (-(1 / 3) : ℝ) * r = r ^ (2 / 3 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one r]
            rw [← Real.rpow_add hr]; norm_num
          have b2 : r ^ (2 / 3 : ℝ) ≤ R' := by
            calc r ^ (2 / 3 : ℝ) ≤ R' ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hr.le hlt' (by norm_num)
              _ ≤ R' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
              _ = R' := Real.rpow_one _
          have b3 : 0 ≤ r ^ (2 / 3 : ℝ) := by positivity
          calc α * r ≤ C * r ^ (-(1 / 3) : ℝ) * r := mul_le_mul_of_nonneg_right hα hr.le
            _ = C * r ^ (2 / 3 : ℝ) := by rw [mul_assoc, b1]
            _ ≤ |C| * r ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) b3
            _ ≤ |C| * R' := mul_le_mul_of_nonneg_left b2 (abs_nonneg C)
        nlinarith
      have h2 := hR r hrR
      have h3 : α < η₀ := (hα.trans_lt h2).trans_le (min_le_left _ _)
      have h4 : α < e / 2 / (zeta3 + 1) := (hα.trans_lt h2).trans_le (min_le_right _ _)
      have h5 := h l ((le_max_left _ _).trans hl) α hα0 h3 V G hG hGl
        (hD.trans (mul_le_mul_of_nonneg_left hrd (by linarith)))
      refine (replace_r (Nat.cast_nonneg _) hr hrd (hmm.trans hD) (by positivity) h5).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [lt_div_iff₀ (by linarith)] at h4
      nlinarith
    · intro l x _ h V _ G r α hr hα hG hGl hrd hD
      refine le_of_closed (by positivity) fun y hy => ?_
      obtain ⟨z, hz, hP⟩ := h y hy
      exact ⟨z, hz, hP V G r α hr hα hG hGl hrd hD⟩
  obtain ⟨ε, h1, h2⟩ := key
  exact ⟨ε, h1, fun V _ G l r α hr hα hG hGl hrd hD => h2 l V G r α hr hα hG hGl hrd hD⟩

/-! ## Tests -/

/-- The complete graph with `n` vertices is `(n-1)`-edge-connected. -/
lemma complete_edgeConnected (V : Type u) [Fintype V] :
    (⊤ : SimpleGraph V).IsEdgeConnected (Fintype.card V - 1) := by
  intro v w s hs
  by_contra hn
  have hvw : v ≠ w := fun h => hn (h ▸ SimpleGraph.Reachable.refl _)
  -- for every `x ≠ v`, the edge `vx` or the edge `xw` has been removed
  have h1 : ∀ x, x ≠ v → s(v, x) ∈ s ∨ (x ≠ w ∧ s(x, w) ∈ s) := by
    intro x hx
    by_contra h
    push Not at h
    have a1 : ((⊤ : SimpleGraph V).deleteEdges s).Adj v x := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨hx.symm, h.1⟩
    by_cases hxw : x = w
    · exact hn (hxw ▸ a1.reachable)
    · have a2 : ((⊤ : SimpleGraph V).deleteEdges s).Adj x w := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxw, h.2 hxw⟩
      exact hn (a1.reachable.trans a2.reachable)
  let f : V → Sym2 V := fun x => if s(v, x) ∈ s then s(v, x) else s(x, w)
  have h2 : Set.InjOn f ((Finset.univ.erase v : Finset V) : Set V) := by
    intro x hx y hy hxy
    have hx := (Finset.mem_erase.1 (Finset.mem_coe.1 hx)).1
    have hy := (Finset.mem_erase.1 (Finset.mem_coe.1 hy)).1
    have hx1 := h1 x hx
    have hy1 := h1 y hy
    simp only [f] at hxy
    split_ifs at hxy with a b b
    · rcases Sym2.eq_iff.1 hxy with h | h
      · exact h.2
      · exact absurd h.2 hx
    · rcases Sym2.eq_iff.1 hxy with h | h
      · exact absurd h.1.symm hy
      · exact absurd h.1 hvw
    · rcases Sym2.eq_iff.1 hxy with h | h
      · exact absurd h.1 hx
      · exact absurd h.2.symm hvw
    · rcases Sym2.eq_iff.1 hxy with h | h
      · exact h.1
      · exact absurd h.1 (hx1.resolve_left a).1
  have h3 : f '' ((Finset.univ.erase v : Finset V) : Set V) ⊆ s := by
    rintro _ ⟨x, hx, rfl⟩
    have hx := (Finset.mem_erase.1 (Finset.mem_coe.1 hx)).1
    simp only [f]
    split_ifs with a
    · exact a
    · exact ((h1 x hx).resolve_left a).2
  have h4 := Set.encard_le_encard h3
  rw [h2.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h4
  exact absurd hs (not_lt.2 h4)

/-- Frieze's theorem: `mst K_n → ζ(3)`.  It is a special case of `highConnectivity`, and shows that the
hypotheses there are satisfied by an infinite family of graphs. -/
theorem frieze : Tendsto (fun n : ℕ => mst (⊤ : SimpleGraph (Fin (n + 2)))) atTop (𝓝 zeta3) := by
  obtain ⟨ε, h1, h2⟩ := highConnectivity.{0}
  have hdeg : ∀ (n : ℕ) (_ : DecidableRel (⊤ : SimpleGraph (Fin (n + 2))).Adj),
      (⊤ : SimpleGraph (Fin (n + 2))).minDegree = n + 1 ∧
      (⊤ : SimpleGraph (Fin (n + 2))).maxDegree = n + 1 := by
    intro n inst
    have h := SimpleGraph.IsRegularOfDegree.top (V := Fin (n + 2))
    rw [Fintype.card_fin] at h
    have hi : inst = fun a b => SimpleGraph.Top.adjDecidable (Fin (n + 2)) a b :=
      Subsingleton.elim _ _
    subst hi
    exact ⟨h.minDegree_eq.trans (by omega), h.maxDegree_eq.trans (by omega)⟩
  have h3 : Tendsto (fun n : ℕ => ε (n + 1) 0) atTop (𝓝 0) := by
    refine h1.comp (Tendsto.prodMk (tendsto_add_atTop_nat 1) ?_)
    exact tendsto_const_nhdsWithin (by simp)
  have h4 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have a1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at a1
    refine a1.congr fun n => ?_
    push_cast; field_simp; ring
  have h5 : ∀ n : ℕ, |mst (⊤ : SimpleGraph (Fin (n + 2)))
      - ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * zeta3|
        ≤ ε (n + 1) 0 * (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hc := complete_edgeConnected (Fin (n + 2))
    rw [Fintype.card_fin] at hc
    have := h2 (Fin (n + 2)) ⊤ (n + 1) 0 le_rfl SimpleGraph.connected_top hc
      (by rw [(hdeg n _).1, (hdeg n _).2]; simp)
    rwa [(hdeg n _).1, Fintype.card_fin] at this
  have h34 := h3.mul h4
  rw [zero_mul] at h34
  have h6 := squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact h5 n) h34
  have h7 := h6.add (h4.mul_const zeta3)
  simpa using h7

/-- If `G` is a tree, all its edges are needed: `mst G = (n-1)/2`. -/
theorem mst_of_isTree {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    mst G = ((Fintype.card V : ℝ) - 1) / 2 := by
  have h1 : ∀ c : G.edgeSet → ℝ, minTreeCost G c = ∑ e, c e := by
    intro c
    have huniq : ∀ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, treeCost G c T = ∑ e, c e := by
      rintro ⟨T, hT, hT'⟩
      have : T = G := by
        have a1 := (SimpleGraph.isTree_iff_connected_and_card.1 hT').2
        have a2 := (SimpleGraph.isTree_iff_connected_and_card.1 hG).2
        rw [← SimpleGraph.edgeSet_inj]
        refine Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_subset_edgeSet.2 hT) ?_
          (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; omega
      subst this
      unfold treeCost
      exact Finset.sum_congr rfl fun e _ => if_pos e.2
    have : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨G, le_rfl, hG⟩⟩
    unfold minTreeCost
    simp_rw [huniq]
    exact ciInf_const
  have h2 : ∀ e : G.edgeSet, ∫ c, c e ∂(uniformCosts G) = 1 / 2 := by
    intro e
    have := integral_comp_eval (μ := fun _ : G.edgeSet => volume.restrict (Icc (0 : ℝ) 1)) (i := e)
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    unfold uniformCosts
    rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have h3 : ∀ e : G.edgeSet, Integrable (fun c : G.edgeSet → ℝ => c e) (uniformCosts G) := by
    intro e
    change Integrable _ (unif G.edgeSet)
    refine Integrable.of_bound (measurable_pi_apply e).aestronglyMeasurable 1 ?_
    filter_upwards [ae_unif (E := G.edgeSet)] with c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (hc e).1]; exact (hc e).2
  unfold mst
  simp_rw [h1]
  rw [integral_finsetSum _ fun e _ => h3 e]
  simp_rw [h2]
  have a2 := (SimpleGraph.isTree_iff_connected_and_card.1 hG).2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at a2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← a2]
  push_cast; ring

end SpanningTree
