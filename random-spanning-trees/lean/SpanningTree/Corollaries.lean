module

public import SpanningTree.Bridge
public import SpanningTree.Asymptotic

/-!
# The two conjectures of Frieze, Ruszinkó and Thoma
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace SpanningTree

universe u

lemma zeta3_nonneg : 0 ≤ zeta3 := tsum_nonneg fun k => by positivity

/-- Error coming from the number of blocks. -/
noncomputable def err3 (d : ℕ) : ℝ := (1 / (1 - 2 * (KK d / d : ℝ)) - 1) / 2

lemma tendsto_err3 : Tendsto err3 atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => 1 - 2 * (KK d / d : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_KK_div.const_mul 2).const_sub 1
  have h2 := ((h1.inv₀ one_ne_zero).sub_const 1).div_const 2
  have h3 : Tendsto (fun d : ℕ => ((1 - 2 * (KK d / d : ℝ))⁻¹ - 1) / 2) atTop (𝓝 0) := by
    simpa using h2
  refine h3.congr fun d => ?_
  unfold err3; rw [one_div]

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma minDegree_le (G : SimpleGraph V) (v : V) : G.minDegree ≤ (ofGraph G).deg v := by
  rw [ofGraph_deg]; exact G.minDegree_le_degree v

/-- The bound of `ConjectureTwo` with explicit error terms, for large `δ`. -/
lemma mst_upper (hG : G.Connected) (hg : Good 1 G.minDegree) :
    mst G ≤ (Fintype.card V : ℝ) / G.minDegree *
      (zeta3 + 1 / 2 + (err1 1 G.minDegree + 40 / KK G.minDegree + err3 G.minDegree)) := by
  have := hG.nonempty
  set d := G.minDegree
  obtain ⟨r, hr⟩ := MGraph.exists_blockData (ofGraph G) d
  have hd := minDegree_le G
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hg.1
  have h1 := MGraph.EL_le_main ofGraph_simple hd hg hr
  have h2 := MGraph.EQ_le_half (ofGraph_connected hG) ((ofGraph G).inner r)
  rw [MGraph.cc_inner_of_tight (KK_pos hg.1) hr.tight] at h2
  have h3 := (hr.count hg (MGraph.smallCut_of_deg ofGraph_simple hd)).1
  have hK : 4 * (KK d : ℝ) ≤ d := by exact_mod_cast hg.2.2
  have hy : (0 : ℝ) < 1 - 2 * (KK d / d) := by
    have : (KK d : ℝ) / d ≤ 1 / 4 := by rw [div_le_iff₀ hd0]; linarith
    linarith
  have h4 : (MGraph.ncl r : ℝ) ≤ Fintype.card V / d * (1 / (1 - 2 * (KK d / d))) := by
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    have : (d : ℝ) * (1 - 2 * (KK d / d)) = d - 2 * KK d := by field_simp
    rw [this]; linarith
  rw [mst_eq hG]
  have h5 : (Fintype.card V : ℝ) / d * (1 / 2 + err3 d)
      = Fintype.card V / d * (1 / (1 - 2 * (KK d / d))) / 2 := by unfold err3; ring
  have h6 : (Fintype.card V : ℝ) / d *
      (zeta3 + 1 / 2 + (err1 1 d + 40 / KK d + err3 d))
      = Fintype.card V / d * (zeta3 + err1 1 d + 40 / KK d)
        + Fintype.card V / d * (1 / 2 + err3 d) := by ring
  rw [h6, h5]; linarith

lemma mst_nonneg (hG : G.Connected) : 0 ≤ mst G := by
  have := hG.nonempty
  rw [mst_eq hG]
  have := MGraph.EQ_nonneg (M := ofGraph G) ∅
  rwa [MGraph.EQ_empty] at this

lemma mst_le_half (hG : G.Connected) : mst G ≤ ((Fintype.card V : ℝ) - 1) / 2 := by
  have := hG.nonempty
  rw [mst_eq hG]; exact MGraph.EL_le_half (ofGraph_connected hG)

/-- With one vertex the minimum degree is `0`; otherwise it is positive. -/
lemma minDegree_pos_or (hG : G.Connected) :
    1 ≤ G.minDegree ∨ (G.minDegree = 0 ∧ Fintype.card V = 1) := by
  have := hG.nonempty
  rcases Nat.eq_zero_or_pos G.minDegree with h | h
  · refine Or.inr ⟨h, ?_⟩
    by_contra hne
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1
      (lt_of_le_of_ne Fintype.card_pos (Ne.symm hne))
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have := hG.preconnected.degree_pos_of_nontrivial v
    omega
  · exact Or.inl h

end

/-- **The second conjecture of Frieze, Ruszinkó and Thoma** (Corollary 3 of the article). -/
theorem conjectureTwo : ConjectureTwo.{u} := by
  refine ⟨fun d => if Good 1 d then err1 1 d + 40 / KK d + err3 d else d, ?_, ?_⟩
  · have h1 : Tendsto (fun d => err1 1 d + 40 / KK d + err3 d) atTop (𝓝 0) := by
      simpa using ((tendsto_err1 1).add (tendsto_KK.const_div_atTop 40)).add tendsto_err3
    refine h1.congr' ?_
    filter_upwards [eventually_good 1] with d hd
    rw [if_pos hd]
  · intro V _ G hG
    dsimp only
    split_ifs with hg
    · exact mst_upper hG hg
    · have hz := zeta3_nonneg
      rcases minDegree_pos_or hG with h | ⟨h, hn⟩
      · have hd0 : (0 : ℝ) < G.minDegree := by exact_mod_cast h
        refine (mst_le_half hG).trans ?_
        have h1 : (Fintype.card V : ℝ) = Fintype.card V / G.minDegree * G.minDegree := by
          field_simp
        have h2 : (0 : ℝ) ≤ Fintype.card V / G.minDegree := by positivity
        have h3 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
        calc ((Fintype.card V : ℝ) - 1) / 2 ≤ Fintype.card V := by linarith
          _ = Fintype.card V / G.minDegree * G.minDegree := h1
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2
      · have := mst_le_half hG
        rw [h, hn] at *
        simpa using this

/-- The integral of `phi` up to the separating level. -/
noncomputable def Zd (d : ℕ) : ℝ := ∫ x in (0 : ℝ)..(d * uu 1 d), phi x

lemma tendsto_Zd : Tendsto Zd atTop (𝓝 zeta3) :=
  tendsto_integral_phi.comp (tendsto_mul_uu le_rfl)

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma le_minDegree (hG : G.Connected) {l : ℕ} (hl : G.IsEdgeConnected l) (h1 : 1 ≤ G.minDegree) :
    l ≤ G.minDegree := by
  have := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv, ← ofGraph_deg]
  refine ofGraph_cutBound hl {v} (Finset.singleton_nonempty v) fun h => ?_
  have h2 : Fintype.card V = 1 := by rw [← Finset.card_univ, ← h, Finset.card_singleton]
  have := G.degree_lt_card_verts v
  omega

/-- The bound of `HighConnectivity` with explicit error terms. -/
lemma mst_two_sided (hG : G.Connected) {l : ℕ} (hl1 : 1 ≤ l) (hl : G.IsEdgeConnected l) {η : ℝ}
    (hη : 0 ≤ η) (hD : (G.maxDegree : ℝ) ≤ (1 + η) * G.minDegree) (hg : Good 1 G.minDegree) :
    |mst G - (Fintype.card V : ℝ) / G.minDegree * zeta3|
      ≤ (err1 1 G.minDegree + 40 / KK G.minDegree + 4 / l + (zeta3 - Zd G.minDegree)
          + (uu 1 G.minDegree + η) * zeta3 + uu 1 G.minDegree)
        * ((Fintype.card V : ℝ) / G.minDegree) := by
  have := hG.nonempty
  have hd := minDegree_le G
  have hmm : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hD' : ∀ v, (ofGraph G).deg v ≤ G.maxDegree := fun v => by
    rw [ofGraph_deg]; exact G.degree_le_maxDegree v
  set d := G.minDegree
  set D := G.maxDegree
  have hS := MGraph.smallCut_of_deg ofGraph_simple hd
  have hn : (d : ℝ) ≤ Fintype.card V := by exact_mod_cast (MGraph.card_gt hg.1 hS).le
  obtain ⟨r, hr⟩ := MGraph.exists_blockData (ofGraph G) d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hg.1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have h1 := MGraph.EL_le_main ofGraph_simple hd hg hr
  have h2 := MGraph.EQ_le_cut hl1 (ofGraph_cutBound hl) ((ofGraph G).inner r)
  rw [MGraph.cc_inner_of_tight (KK_pos hg.1) hr.tight] at h2
  have h3 := (hr.count hg hS).2.1
  rw [mst_eq hG]
  set n : ℝ := (Fintype.card V : ℝ)
  have hnd : 1 ≤ n / d := (one_le_div hd0).2 hn
  have hnd0 : 0 ≤ n / d := by linarith
  have hz := zeta3_nonneg
  have hu := uu_nonneg 1 d
  have hZ0 : 0 ≤ Zd d := intervalIntegral.integral_nonneg (by positivity) fun x hx => phi_nonneg hx.1
  have hZ1 : Zd d ≤ zeta3 := integral_phi_le (by positivity)
  have he1 := err1_nonneg 1 d
  have hE : 0 ≤ err1 1 d + 40 / KK d + 4 / l := by positivity
  have hE2 : 0 ≤ (uu 1 d + η) * zeta3 + uu 1 d := by positivity
  rw [abs_le]
  constructor
  · -- lower bound
    have hD0 : 1 ≤ D := hg.1.trans hmm
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
    have h4 := MGraph.EL_lower (M := ofGraph G) hu hg.2.1.le
    have h5 := MGraph.small_lower hD0 hD' hu hg.2.1
    have h6 : Zd d ≤ ∫ x in (0 : ℝ)..(D * uu 1 d), phi x := by
      have a1 : (0 : ℝ) ≤ d * uu 1 d := by positivity
      have a2 : (d : ℝ) * uu 1 d ≤ D * uu 1 d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmm) hu
      unfold Zd
      rw [← intervalIntegral.integral_add_adjacent_intervals (phi_intervalIntegrable le_rfl a1)
        (phi_intervalIntegrable a1 (a1.trans a2))]
      have := intervalIntegral.integral_nonneg (μ := volume) (f := phi) a2 fun x hx =>
        phi_nonneg (a1.trans hx.1)
      linarith
    have h1u : 0 ≤ 1 - uu 1 d := by linarith [hg.2.1]
    have h7 : n / d * (1 - η) ≤ n / D := by
      rcases le_or_gt η 1 with hη1 | hη1
      · rw [div_mul_eq_mul_div, div_le_div_iff₀ hd0 hDr]
        have b1 : (1 - η) * D ≤ d := by
          calc (1 - η) * D ≤ (1 - η) * ((1 + η) * d) :=
                mul_le_mul_of_nonneg_left hD (by linarith)
            _ = d - η ^ 2 * d := by ring
            _ ≤ d := by have : 0 ≤ η ^ 2 * d := by positivity
                        linarith
        have hn0 : 0 ≤ n := Nat.cast_nonneg _
        nlinarith
      · have : n / d * (1 - η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnd0 (by linarith)
        exact this.trans (by positivity)
    have h8 : n / d * (1 - η) * ((1 - uu 1 d) * Zd d) ≤ (ofGraph G).EL + uu 1 d := by
      have b1 : 0 ≤ (1 - uu 1 d) * Zd d := by positivity
      calc n / d * (1 - η) * ((1 - uu 1 d) * Zd d) ≤ n / D * ((1 - uu 1 d) * Zd d) :=
            mul_le_mul_of_nonneg_right h7 b1
        _ ≤ n / D * ((1 - uu 1 d) * ∫ x in (0 : ℝ)..(D * uu 1 d), phi x) := by gcongr
        _ ≤ _ := by linarith
    have h9 : uu 1 d ≤ uu 1 d * (n / d) := le_mul_of_one_le_right hu hnd
    -- `(1-η)(1-u) Z ≥ Z - (u+η) ζ(3)`
    have h10 : Zd d - (uu 1 d + η) * zeta3 ≤ (1 - η) * ((1 - uu 1 d) * Zd d) := by
      have b1 : (uu 1 d + η) * Zd d ≤ (uu 1 d + η) * zeta3 := by gcongr
      have b2 : 0 ≤ η * uu 1 d * Zd d := by positivity
      nlinarith
    have h11 := mul_le_mul_of_nonneg_left h10 hnd0
    have h12 : 0 ≤ (err1 1 d + 40 / KK d + 4 / l) * (n / d) := mul_nonneg hE hnd0
    nlinarith
  · -- upper bound
    have h4 : (MGraph.ncl r : ℝ) ≤ 2 * (n / d) := by
      rw [← mul_div_assoc, le_div_iff₀ hd0]; linarith
    have h5 : 2 / (l : ℝ) * ((MGraph.ncl r : ℝ) - 1) ≤ 2 / l * (2 * (n / d)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : 2 / (l : ℝ) * (2 * (n / d)) = 4 / l * (n / d) := by ring
    have h7 : 0 ≤ ((zeta3 - Zd d) + ((uu 1 d + η) * zeta3 + uu 1 d)) * (n / d) :=
      mul_nonneg (by linarith) hnd0
    nlinarith

end

/-- The error as a function of `δ` alone. -/
lemma tendsto_errd : Tendsto (fun d => err1 1 d + 40 / KK d + (zeta3 - Zd d)
    + uu 1 d * zeta3 + uu 1 d) atTop (𝓝 0) := by
  have h := (((tendsto_err1 1).add (tendsto_KK.const_div_atTop 40)).add
    (tendsto_Zd.const_sub zeta3)).add ((tendsto_uu 1).mul_const zeta3) |>.add (tendsto_uu 1)
  simpa using h

/-- The statement of `HighConnectivity` for one error value. -/
def ErrOK (l : ℕ) (η e : ℝ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected → G.IsEdgeConnected l →
    (G.maxDegree : ℝ) ≤ (1 + η) * G.minDegree →
    |mst G - (Fintype.card V : ℝ) / G.minDegree * zeta3|
      ≤ e * ((Fintype.card V : ℝ) / G.minDegree)

lemma errOK_exists : ∃ B : ℝ, 0 ≤ B ∧ ∀ l η, ErrOK.{u} l η B := by
  obtain ⟨ε, hε, h⟩ := conjectureTwo.{u}
  obtain ⟨C, hC⟩ := hε.bddAbove_range
  have hz := zeta3_nonneg
  refine ⟨zeta3 + 1 / 2 + max C 0, by positivity, fun l η V _ G hG _ _ => ?_⟩
  have h1 := h V G hG
  have h2 := mst_nonneg hG
  have h3 : ε G.minDegree ≤ max C 0 := (hC ⟨_, rfl⟩).trans (le_max_left _ _)
  have h4 : (0 : ℝ) ≤ (Fintype.card V : ℝ) / G.minDegree := by positivity
  have h5 : 0 ≤ max C 0 := le_max_right _ _
  have h6 := mul_le_mul_of_nonneg_left h3 h4
  have h7 := mul_nonneg h4 hz
  have h8 := mul_nonneg h4 h5
  rw [abs_le]
  constructor <;> nlinarith

lemma errOK_eventually {e : ℝ} (he : 0 < e) :
    ∃ L : ℕ, ∃ η₀ > (0 : ℝ), ∀ l ≥ L, ∀ η, 0 ≤ η → η < η₀ → ErrOK.{u} l η e := by
  have hz := zeta3_nonneg
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((eventually_good 1).and
    ((tendsto_errd.eventually_le_const (show 0 < e / 3 by positivity)).and
      ((tendsto_const_div_atTop_nhds_zero_nat 4).eventually_le_const
        (show 0 < e / 3 by positivity))))
  refine ⟨max L 1, e / 3 / (zeta3 + 1), by positivity, fun l hl η hη0 hη V _ G hG hGl hD => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  rcases minDegree_pos_or hG with h1 | ⟨h1, hn⟩
  · have hld := le_minDegree hG hGl h1
    obtain ⟨hg, a1, -⟩ := hL G.minDegree (((le_max_left _ _).trans hl).trans hld)
    have a2 := (hL l ((le_max_left _ _).trans hl)).2.2
    refine (mst_two_sided hG hl1 hGl hη0 hD hg).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have a3 : η * zeta3 ≤ e / 3 := by
      rw [lt_div_iff₀ (by linarith)] at hη; nlinarith
    linarith
  · have h2 := mst_le_half hG
    have h3 := mst_nonneg hG
    rw [hn] at h2
    have h4 : mst G = 0 := by norm_num at h2; linarith
    rw [h1, h4]; simp

/-- **High edge connectivity** (Corollary 2 of the article). -/
theorem highConnectivity : HighConnectivity.{u} := by
  obtain ⟨B, hB0, hB⟩ := errOK_exists.{u}
  let S : ℕ → ℝ → Set ℝ := fun l η => {e | 0 ≤ e ∧ ErrOK.{u} l η e}
  have hbdd : ∀ l η, BddBelow (S l η) := fun l η => ⟨0, fun e he => he.1⟩
  have hne : ∀ l η, (S l η).Nonempty := fun l η => ⟨B, hB0, hB l η⟩
  refine ⟨fun l η => sInf (S l η), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨L, η₀, hη₀, h⟩ := errOK_eventually.{u} (half_pos he)
    have h1 : ∀ᶠ η in 𝓝[≥] (0 : ℝ), 0 ≤ η ∧ η < η₀ :=
      (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη₀))
    filter_upwards [(eventually_ge_atTop L).prod_mk h1] with q hq
    have h2 : sInf (S q.1 q.2) ≤ e / 2 :=
      csInf_le (hbdd _ _) ⟨by positivity, h q.1 hq.1 q.2 hq.2.1 hq.2.2⟩
    have h3 : 0 ≤ sInf (S q.1 q.2) := le_csInf (hne _ _) fun e he => he.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]; linarith
  · intro V _ G l η _ hG hGl hD
    have h4 : (0 : ℝ) ≤ (Fintype.card V : ℝ) / G.minDegree := by positivity
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨e', he', hlt⟩ := exists_lt_of_csInf_lt (hne l η)
      (show sInf (S l η) < sInf (S l η) + e / ((Fintype.card V : ℝ) / G.minDegree + 1) by
        have : 0 < e / ((Fintype.card V : ℝ) / G.minDegree + 1) := by positivity
        linarith)
    refine (he'.2 V G hG hGl hD).trans ((mul_le_mul_of_nonneg_right hlt.le h4).trans ?_)
    rw [add_mul]
    refine add_le_add le_rfl ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end SpanningTree
