module

public import HamiltonDecompositions.Skeleton

/-!
# Checks of the hypotheses of the skeleton

The steps are closed propositions about concrete objects: they have no free parameter, so they can only contradict each
other if one of them is false. These checks exclude the usual accidents (empty ranges, averages over an empty set, wrong
normalization):

* the ranges of `j` and `k` are eventually not empty, and the averages are over non-empty sets;
* `Wpoly_eval_one`: `W_G(1) = Z(G) / (m₂ p^N)` for every graph `G`;
* at the degree `j = n` (the complete graph) every estimate of the steps holds, with error zero.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open OneFactorizations.Sequential (inj Cyc)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

variable {N n k m L : ℕ}

/-! ## Ranges -/

/-- For large `n`: `3 ≤ b`, `2 b ≤ n`, hence `k = 3` and `k = 2b` are in all the ranges `3 ≤ k ≤ 2b`, and `j = n` is in all
the ranges `b ≤ j ≤ n`. -/
theorem ranges_nonempty : ∀ᶠ n in atTop, 3 ≤ bsize n ∧ 2 * bsize n ≤ n ∧ bsize n < n := by
  filter_upwards [tendsto_bsize.eventually_ge_atTop 3, mul_bsize_le 2] with n h1 h2
  exact ⟨h1, h2, by omega⟩

/-- There are `k` disjoint Hamilton cycles of `K_{2n+1}` for all `k ≤ n`. -/
theorem facts_nonempty' (hk : k ≤ n) : (facts (2 * n + 1) k).Nonempty :=
  ⟨_, mem_facts.2 (isPartial_comp (wal_isPartial n) _ (Fin.castLE_injective hk))⟩

/-- `E_{μ_{2j}} 1 = 1`. -/
theorem Emu_const {j : ℕ} (hj : j ≤ n) (c : ℝ) : Emu (2 * n + 1) (2 * j) (fun _ => c) = c := by
  unfold Emu
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (card_pos.2 (regs_nonempty hj)).ne'

/-- `E_{μ_{2j}} f_{2j} = C_j / (#(regs N 2j) P_{2j})`. -/
theorem sum_Col (j : ℕ) : ∑ G ∈ regs N (2 * j), (Col j G : ℝ) = (facts N j).card := by
  have h : (facts N j).card = ∑ G ∈ regs N (2 * j), Col j G := by
    have hm : ∀ F ∈ facts N j, union F ∈ regs N (2 * j) := fun F hF => union_mem_regs (mem_facts.1 hF).two
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun G _ => ?_
    unfold Col facts
    rw [filter_filter]
  rw [h]; push_cast; rfl

/-! ## Normalization of `W` -/

theorem card_edgePairs {r : ℕ} {F : SimpleGraph (Fin N)} (hF : F ∈ regs N r) :
    2 * (edgePairs F).card = N * r := by
  have h1 : (univ.filter fun q : Fin N × Fin N => F.Adj q.1 q.2).card = N * r := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [← card_filter]
    rw [sum_congr rfl fun v _ => mem_regs.1 hF v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : (univ.filter fun q : Fin N × Fin N => F.Adj q.1 q.2) =
      edgePairs F ∪ (edgePairs F).map (Equiv.prodComm _ _).toEmbedding := by
    ext ⟨u, v⟩
    simp only [edgePairs, mem_filter, mem_univ, true_and, mem_union, Finset.mem_map, Equiv.coe_toEmbedding,
      Prod.exists, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.ne with h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨v, u, ⟨h', h.symm⟩, rfl, rfl⟩
    · rintro (h | ⟨a, b, ⟨_, h⟩, rfl, rfl⟩)
      · exact h.2
      · exact h.symm
  have h3 : Disjoint (edgePairs F) ((edgePairs F).map (Equiv.prodComm _ _).toEmbedding) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h h'
    simp only [edgePairs, mem_filter, mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding,
      Prod.exists, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq] at h h'
    obtain ⟨a, b, ⟨hab, _⟩, rfl, rfl⟩ := h'
    exact absurd h.1 (not_lt.2 hab.le)
  rw [← h1, h2, card_union_of_disjoint h3, card_map]
  ring

/-- `W_G(1) = Z(G) / (m₂ p^N)`. -/
theorem Wpoly_eval_one (G : SimpleGraph (Fin N)) {p : ℝ} (hp : p ≠ 0) :
    (Wpoly G p).eval 1 = (Z G : ℝ) / ((hams N).card * p ^ N) := by
  have key : ∀ F ∈ hams N, ∏ q ∈ edgePairs F, (1 + Ymat G p q.1 q.2) =
      if F ≤ G then (p ^ N)⁻¹ else 0 := by
    intro F hF
    have hc : (edgePairs F).card = N := by have := card_edgePairs (hams_sub hF); omega
    have hfac : ∀ q ∈ edgePairs F, 1 + Ymat G p q.1 q.2 = if G.Adj q.1 q.2 then p⁻¹ else 0 := by
      intro q hq
      have hne : q.1 ≠ q.2 := ((mem_filter.1 hq).2.1).ne
      unfold OneFactorizations.Ymat
      rw [if_neg hne]; ring
    rw [prod_congr rfl hfac]
    split
    · rename_i h
      rw [prod_congr rfl fun q hq => if_pos (h (mem_filter.1 hq).2.2), prod_const, hc, inv_pow]
    · rename_i h
      have : ∃ u v, F.Adj u v ∧ ¬G.Adj u v := by
        by_contra hcon
        push Not at hcon
        exact h fun u v huv => hcon u v huv
      obtain ⟨u, v, huv, hG⟩ := this
      rcases lt_or_gt_of_ne huv.ne with h' | h'
      · exact prod_eq_zero (i := (u, v)) (mem_filter.2 ⟨mem_univ _, h', huv⟩) (if_neg hG)
      · exact prod_eq_zero (i := (v, u)) (mem_filter.2 ⟨mem_univ _, h', huv.symm⟩)
          (if_neg fun h => hG h.symm)
  unfold Wpoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have : ∀ F ∈ hams N, (∏ q ∈ edgePairs F, (1 + Polynomial.C (Ymat G p q.1 q.2) * Polynomial.X)).eval 1 =
      if F ≤ G then (p ^ N)⁻¹ else 0 := by
    intro F hF
    rw [← key F hF, Polynomial.eval_prod]
    exact prod_congr rfl fun q _ => by simp
  rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold Z
  rw [div_eq_mul_inv, mul_inv]
  ring

/-! ## The degree `j = n`: the complete graph -/

theorem regs_top (n : ℕ) : regs (2 * n + 1) (2 * n) = {⊤} := by
  ext G
  rw [mem_singleton]
  refine ⟨eq_top_of_mem_regs, ?_⟩
  rintro rfl
  obtain ⟨G, hG⟩ := regs_nonempty (n := n) (j := n) le_rfl
  rwa [← eq_top_of_mem_regs hG]

theorem Emu_top (n : ℕ) (g : SimpleGraph (Fin (2 * n + 1)) → ℝ) : Emu (2 * n + 1) (2 * n) g = g ⊤ := by
  unfold Emu; rw [regs_top]; simp

theorem pdens_self (hn : 0 < n) : pdens n n = 1 := by
  unfold pdens; exact div_self (by positivity)

theorem Ymat_top (u v : Fin N) : Ymat (⊤ : SimpleGraph (Fin N)) 1 u v = 0 := by
  unfold OneFactorizations.Ymat
  split
  · rfl
  · rename_i h; simp [h]

theorem zbar_top (n : ℕ) : zbar (2 * n + 1) n = (hams (2 * n + 1)).card := by
  unfold zbar; rw [Emu_top]; unfold Z; simp

/-- The norm bound holds for the complete graph, with every constant. -/
theorem normBound_top (c : ℝ) (hn : 0 < n) : NormBound c n n ⊤ := by
  intro x
  rw [pdens_self hn]
  simp only [Ymat_top, zero_div, zero_mul, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  positivity

/-- `W = 1` for the complete graph. -/
theorem Wpoly_top (hn : 0 < n) : Wpoly (⊤ : SimpleGraph (Fin (2 * n + 1))) (pdens n n) = 1 := by
  unfold Wpoly
  rw [pdens_self hn]
  simp only [Ymat_top, map_zero, zero_mul, add_zero, prod_const_one, sum_const, nsmul_eq_mul, mul_one]
  rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, inv_mul_cancel₀, Polynomial.C_1]
  exact_mod_cast (card_pos.2 (hams_nonempty hn)).ne'

theorem Ptaylor_top (L : ℕ) (hn : 0 < n) : Ptaylor L n n ⊤ = 0 := by
  unfold Ptaylor
  refine sum_eq_zero fun i hi => ?_
  rw [Wpoly_top hn]
  have : (fun t : ℝ => Real.log ((1 : Polynomial ℝ).eval t)) = fun _ => 0 := by funext t; simp
  rw [this, iteratedDeriv_const]
  have : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
  simp [this]

/-- `InclusionExpansion` at `j = n`: the error is zero. -/
theorem inclusion_top (hn : 0 < n) {v : ℕ} (H : SimpleGraph (Fin v)) (φ : Fin v ↪ Fin (2 * n + 1)) :
    Emu (2 * n + 1) (2 * n) (fun G => if H.map φ ≤ G then 1 else 0) / pdens n n ^ H.edgeFinset.card -
      (1 - (∑ x, ((H.degree x).choose 2 : ℝ)) * (1 / (2 * n) - 1 / (2 * n))) = 0 := by
  rw [Emu_top, pdens_self hn]
  simp

/-- `DenseExpansion` at `j = n`: the error is zero. -/
theorem dense_top (hn : 0 < n) :
    let p := pdens n n
    let κ := (1 - p) / p
    Real.log (zbar (2 * n + 1) n) -
        (Real.log (((hams (2 * n + 1)).card : ℝ) * p ^ (2 * n + 1)) +
          (2 * κ + κ ^ 2) / (6 * (2 * n + 1 : ℕ))) = 0 := by
  rw [zbar_top, pdens_self hn]
  simp

/-- `ZeroFree` at `j = n`: `W` has no zero and its Taylor polynomial is exact. -/
theorem zeroFree_top (L : ℕ) (hn : 0 < n) :
    (∀ t : ℂ, Polynomial.aeval t (Wpoly (⊤ : SimpleGraph (Fin (2 * n + 1))) (pdens n n)) ≠ 0) ∧
      Real.log ((Wpoly (⊤ : SimpleGraph (Fin (2 * n + 1))) (pdens n n)).eval 1) - Ptaylor L n n ⊤ = 0 := by
  rw [Ptaylor_top L hn, Wpoly_top hn]
  simp

/-- `Concentration`, the term `j = n`. -/
theorem concentration_top (hn : 0 < n) :
    Emu (2 * n + 1) (2 * n) (fun G => |(Z G : ℝ) / zbar (2 * n + 1) n - 1|) = 0 := by
  rw [Emu_top]
  have h : (Z (⊤ : SimpleGraph (Fin (2 * n + 1))) : ℝ) = zbar (2 * n + 1) n := by
    unfold zbar; rw [Emu_top]
  rw [h, div_self (zbar_pos hn le_rfl).ne', sub_self, abs_zero]

/-- `Comparison`, the term `j = n`: all the colours together are the complete graph. -/
theorem comparison_top {F : Fin n → SimpleGraph (Fin (2 * n + 1))} (hF : F ∈ facts (2 * n + 1) n) :
    avgSub n F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) n) = 0 := by
  unfold avgSub
  have h : powersetCard n (univ : Finset (Fin n)) = {univ} := by
    have := powersetCard_self (univ : Finset (Fin n))
    rwa [card_univ, Fintype.card_fin] at this
  rw [h, sum_singleton, card_singleton, Nat.cast_one, div_one]
  have : unionOn F univ = ⊤ := union_eq_top (mem_facts.1 hF).two
  rw [this]
  unfold zbar
  rw [Emu_top, sub_self]

/-- A 2-regular graph contains at most one Hamilton cycle, itself. -/
theorem Z_two {G : SimpleGraph (Fin N)} (hG : G ∈ regs N 2) : Z G = if G ∈ hams N then 1 else 0 := by
  have h : (hams N).filter (fun F => F ≤ G) = if G ∈ hams N then {G} else ∅ := by
    ext F
    rw [mem_filter]
    have key : F ∈ hams N → F ≤ G → F = G := by
      intro hF hle
      ext u v
      have hs : univ.filter (F.Adj u) ⊆ univ.filter (G.Adj u) := fun w hw =>
        mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hw).2⟩
      have he := eq_of_subset_of_card_le hs (by rw [mem_regs.1 hG u, mem_regs.1 (hams_sub hF) u])
      have : v ∈ univ.filter (F.Adj u) ↔ v ∈ univ.filter (G.Adj u) := by rw [he]
      simpa using this
    split
    · rename_i h
      rw [mem_singleton]
      exact ⟨fun h' => key h'.1 h'.2, by rintro rfl; exact ⟨h, le_rfl⟩⟩
    · rename_i h
      refine ⟨fun h' => absurd (key h'.1 h'.2 ▸ h'.1) h, fun h' => absurd h' (notMem_empty _)⟩
  unfold Z
  rw [h]
  split <;> simp

/-- `SmallDegrees` at `k = 1`: both errors are zero. -/
theorem smallDegrees_one (hn : 0 < n) :
    Real.log (((facts (2 * n + 1) 1).card : ℝ) / ((hams (2 * n + 1)).card : ℝ) ^ 1) = 0 ∧
      Real.log (((regs (2 * n + 1) (2 * 1)).card : ℝ) * Pz (2 * n + 1) 1 / (facts (2 * n + 1) 1).card) = 0 := by
  have hf : (facts (2 * n + 1) 1).card = (hams (2 * n + 1)).card := by
    refine card_nbij' (fun F => F 0) (fun G _ => G) (fun F hF => (mem_facts.1 hF).1 0)
      (fun G hG => mem_facts.2 ⟨fun _ => hG, fun i j hij => absurd (Subsingleton.elim i j) hij⟩)
      (fun F _ => funext fun i => by rw [Subsingleton.elim i 0]) (fun G _ => rfl)
  have hr : (0 : ℝ) < (hams (2 * n + 1)).card := by exact_mod_cast card_pos.2 (hams_nonempty hn)
  have hR : (0 : ℝ) < (regs (2 * n + 1) (2 * 1)).card := by exact_mod_cast card_pos.2 (regs_nonempty (n := n) (j := 1) hn)
  have hz : ((regs (2 * n + 1) (2 * 1)).card : ℝ) * zbar (2 * n + 1) 1 = (hams (2 * n + 1)).card := by
    unfold zbar Emu
    rw [mul_div_cancel₀ _ hR.ne', sum_congr rfl fun G hG => congrArg (Nat.cast : ℕ → ℝ) (Z_two hG)]
    have hsub : (regs (2 * n + 1) (2 * 1)).filter (fun G => G ∈ hams (2 * n + 1)) = hams (2 * n + 1) := by
      ext G
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hams_sub h, h⟩⟩
    push_cast
    rw [← sum_filter, hsub]
    simp
  constructor
  · rw [hf, pow_one, div_self hr.ne', Real.log_one]
  · unfold Pz
    rw [Icc_self, prod_singleton, hz, hf, div_self hr.ne', Real.log_one]

end

end HamiltonDecompositions
