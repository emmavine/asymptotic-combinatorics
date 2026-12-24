module

public import HamiltonDecompositions.TwoBlocks

/-!
# The sequential process, seen on graphs

`T ρ` is the image of the weight `ρ` under "remove a uniform Hamilton cycle". Port of `Sequential/Chain.lean` of the project
`oneFactorizations`; a colour is here a graph, so the graph of a matching disappears.
-/

@[expose] public section

namespace HamiltonDecompositions.Low

open Finset
open OneFactorizations (regs Emu)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical

noncomputable section

variable {N n j k : ℕ}

/-- The Hamilton cycles of `G`. -/
def PM (G : SimpleGraph (Fin N)) : Finset (SimpleGraph (Fin N)) := (hams N).filter fun F => F ≤ G

lemma card_PM (G : SimpleGraph (Fin N)) : (PM G).card = Z G := rfl

lemma mem_PM {G F : SimpleGraph (Fin N)} : F ∈ PM G ↔ F ∈ hams N ∧ F ≤ G := by simp [PM]

lemma mem_PM_compl {K F : SimpleGraph (Fin N)} : F ∈ PM Kᶜ ↔ F ∈ hams N ∧ Disjoint K F := by
  rw [mem_PM, le_compl_iff_disjoint_left]

/-- Degrees in `K ⊔ F`, when `F` avoids `K`. -/
lemma card_nbr_sup {K F H : SimpleGraph (Fin N)} (hF : F ∈ PM Kᶜ) (hH : H = K ⊔ F) (v : Fin N) :
    (univ.filter (H.Adj v)).card = (univ.filter (K.Adj v)).card + 2 := by
  rw [mem_PM_compl] at hF
  have h1 : univ.filter (H.Adj v) = univ.filter (K.Adj v) ∪ univ.filter (F.Adj v) := by
    ext w; simp [hH, SimpleGraph.sup_adj]
  have h2 : Disjoint (univ.filter (K.Adj v)) (univ.filter (F.Adj v)) := by
    refine Finset.disjoint_left.2 fun w hw hw' => ?_
    exact SimpleGraph.disjoint_left.1 hF.2 v w (mem_filter.1 hw).2 (mem_filter.1 hw').2
  rw [h1, card_union_of_disjoint h2, mem_regs.1 (hams_sub hF.1) v]

lemma sdiff_mem {G F : SimpleGraph (Fin N)} (hF : F ∈ PM G) : F ∈ PM (G \ F)ᶜ ∧ (G \ F) ⊔ F = G := by
  rw [mem_PM] at hF
  exact ⟨mem_PM_compl.2 ⟨hF.1, disjoint_sdiff_self_left⟩, sdiff_sup_cancel hF.2⟩

lemma sup_sdiff_mem {K F : SimpleGraph (Fin N)} (hF : F ∈ PM Kᶜ) : F ∈ PM (K ⊔ F) ∧ (K ⊔ F) \ F = K := by
  rw [mem_PM_compl] at hF
  exact ⟨mem_PM.2 ⟨hF.1, le_sup_right⟩, by rw [sup_sdiff_right_self]; exact sdiff_eq_left.2 hF.2⟩

lemma sup_regs {K F : SimpleGraph (Fin N)} (hK : K ∈ regs N (2 * j)) (hF : F ∈ PM Kᶜ) :
    K ⊔ F ∈ regs N (2 * (j + 1)) := by
  obtain ⟨H, hH⟩ : ∃ H, H = K ⊔ F := ⟨_, rfl⟩
  rw [← hH, mem_regs]
  intro v
  rw [card_nbr_sup hF hH, mem_regs.1 hK v]; ring

lemma sdiff_regs {G F : SimpleGraph (Fin N)} (hG : G ∈ regs N (2 * (j + 1))) (hF : F ∈ PM G) :
    G \ F ∈ regs N (2 * j) := by
  obtain ⟨h1, h2⟩ := sdiff_mem hF
  rw [mem_regs]
  intro v
  have h := card_nbr_sup h1 h2.symm v
  rw [mem_regs.1 hG v] at h
  omega

/-- The pairs `(G, F)` with `G \ F = K` are the Hamilton cycles of the complement of `K`. -/
lemma sum_fiber (K : SimpleGraph (Fin N)) (f : SimpleGraph (Fin N) → ℝ) :
    ∑ G, ∑ F ∈ PM G, (if G \ F = K then f G else 0) = ∑ F ∈ PM Kᶜ, f (K ⊔ F) := by
  rw [sum_comm' (s' := fun F => univ.filter fun G => F ∈ PM G) (t' := hams N)]
  swap
  · intro G F
    simp only [mem_univ, true_and, mem_filter]
    exact ⟨fun h => ⟨h, (mem_PM.1 h).1⟩, fun h => h.1⟩
  have e : ∑ F ∈ PM Kᶜ, f (K ⊔ F) = ∑ F ∈ hams N, if F ∈ PM Kᶜ then f (K ⊔ F) else 0 := by
    rw [sum_ite_mem, inter_eq_right.2]
    exact fun F h => (mem_PM.1 h).1
  rw [e]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter, filter_filter]
  split
  · rename_i h
    have : univ.filter (fun G => F ∈ PM G ∧ G \ F = K) = {K ⊔ F} := by
      ext G
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, rfl⟩
        exact (sdiff_mem h1).2.symm
      · rintro rfl
        exact sup_sdiff_mem h
    rw [this, sum_singleton]
  · rename_i h
    refine sum_eq_zero fun G hG => absurd ?_ h
    obtain ⟨-, h1, rfl⟩ := mem_filter.1 hG
    exact (sdiff_mem h1).1

/-- Remove a uniform Hamilton cycle. -/
def T (ρ : SimpleGraph (Fin N) → ℝ) (K : SimpleGraph (Fin N)) : ℝ :=
  ∑ G, ∑ F ∈ PM G, if G \ F = K then ρ G / Z G else 0

lemma T_eq_sum (ρ : SimpleGraph (Fin N) → ℝ) (K : SimpleGraph (Fin N)) :
    T ρ K = ∑ F ∈ PM Kᶜ, ρ (K ⊔ F) / Z (K ⊔ F) :=
  sum_fiber K fun G => ρ G / Z G

lemma sum_T_mul (ρ g : SimpleGraph (Fin N) → ℝ) :
    ∑ K, T ρ K * g K = ∑ G, ρ G / Z G * ∑ F ∈ PM G, g (G \ F) := by
  simp only [T, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_ite_eq univ, if_pos (mem_univ _)]

lemma T_mono {ρ ρ' : SimpleGraph (Fin N) → ℝ} (h : ∀ G, ρ G ≤ ρ' G) (K : SimpleGraph (Fin N)) :
    T ρ K ≤ T ρ' K := by
  unfold T
  refine sum_le_sum fun G _ => sum_le_sum fun F _ => ?_
  split
  · exact div_le_div_of_nonneg_right (h G) (Nat.cast_nonneg _)
  · exact le_rfl

lemma T_nonneg {ρ : SimpleGraph (Fin N) → ℝ} (h : ∀ G, 0 ≤ ρ G) (K : SimpleGraph (Fin N)) :
    0 ≤ T ρ K := by
  unfold T
  refine sum_nonneg fun G _ => sum_nonneg fun F _ => ?_
  split
  · exact div_nonneg (h G) (Nat.cast_nonneg _)
  · exact le_rfl

lemma T_add (ρ ρ' : SimpleGraph (Fin N) → ℝ) (K : SimpleGraph (Fin N)) :
    T (fun G => ρ G + ρ' G) K = T ρ K + T ρ' K := by
  simp only [T_eq_sum, add_div, sum_add_distrib]

/-- `T` does not increase the mass. -/
lemma sum_T_le {ρ : SimpleGraph (Fin N) → ℝ} (h : ∀ G, 0 ≤ ρ G) : ∑ K, T ρ K ≤ ∑ G, ρ G := by
  have e := sum_T_mul ρ (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, card_PM] at e
  rw [e]
  refine sum_le_sum fun G _ => ?_
  rcases eq_or_ne (Z G : ℝ) 0 with h0 | h0
  · simp [h0, h G]
  · rw [div_mul_cancel₀ _ h0]

lemma sum_T_eq {ρ : SimpleGraph (Fin N) → ℝ} (h : ∀ G, Z G = 0 → ρ G = 0) :
    ∑ K, T ρ K = ∑ G, ρ G := by
  have e := sum_T_mul ρ (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, card_PM] at e
  rw [e]
  refine sum_congr rfl fun G _ => ?_
  rcases eq_or_ne (Z G) 0 with h0 | h0
  · simp [h G h0]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast h0)]

lemma T_support {ρ : SimpleGraph (Fin N) → ℝ} (h : ∀ G, G ∉ regs N (2 * (j + 1)) → ρ G = 0)
    {K : SimpleGraph (Fin N)} (hK : K ∉ regs N (2 * j)) : T ρ K = 0 := by
  refine sum_eq_zero fun G _ => sum_eq_zero fun F hF => ?_
  split
  · rename_i e
    by_cases hG : G ∈ regs N (2 * (j + 1))
    · exact absurd (e ▸ sdiff_regs hG hF) hK
    · rw [h G hG, zero_div]
  · rfl

/-! ## The recursion for `Col` -/

lemma union_snoc (F' : Fin k → SimpleGraph (Fin N)) (F : SimpleGraph (Fin N)) :
    union (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) F' F) = union F' ⊔ F := by
  ext u v
  rw [union_adj, SimpleGraph.sup_adj, union_adj, Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma Col_succ (G : SimpleGraph (Fin N)) : Col (k + 1) G = ∑ F ∈ PM G, Col k (G \ F) := by
  set A := univ.filter fun F : Fin (k + 1) → SimpleGraph (Fin N) => IsPartial F ∧ union F = G with hA
  have hmem : ∀ (F' : Fin k → SimpleGraph (Fin N)) (F : SimpleGraph (Fin N)),
      Fin.snoc (α := fun _ => SimpleGraph (Fin N)) F' F ∈ A ↔ F ∈ PM G ∧
        (IsPartial F' ∧ union F' = G \ F) := by
    intro F' F
    simp only [hA, mem_filter, mem_univ, true_and, isPartial_snoc, union_snoc, mem_PM]
    have hdis : (∀ i, Disjoint (F' i) F) ↔ Disjoint (union F') F := by
      constructor
      · intro h
        refine SimpleGraph.disjoint_left.2 fun u v h1 h2 => ?_
        obtain ⟨i, hi⟩ := (union_adj F' u v).1 h1
        exact SimpleGraph.disjoint_left.1 (h i) u v hi h2
      · exact fun h i => h.mono_left (le_unionOn F' (mem_univ i))
    rw [hdis]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h2, le_sup_right⟩, h1, by rw [sup_sdiff_right_self]; exact (sdiff_eq_left.2 h3).symm⟩
    · rintro ⟨⟨h2, hG⟩, h1, h4⟩
      rw [h4]
      exact ⟨⟨h1, h2, disjoint_sdiff_self_left⟩, sdiff_sup_cancel hG⟩
  have hcol : Col (k + 1) G = A.card := rfl
  have hcard : A.card = ∑ F : SimpleGraph (Fin N), ∑ F' : Fin k → SimpleGraph (Fin N),
      if Fin.snoc (α := fun _ => SimpleGraph (Fin N)) F' F ∈ A then 1 else 0 := by
    have e : A.card = ∑ F, if F ∈ A then 1 else 0 := by
      rw [sum_boole]; simp [filter_mem_eq_inter]
    rw [e, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.snocEquiv fun _ => SimpleGraph (Fin N)) _ _ fun x => ?_).symm
    rfl
  rw [hcol, hcard]
  symm
  rw [← sum_subset (subset_univ (PM G))]
  · refine sum_congr rfl fun F hF => ?_
    unfold Col
    rw [card_filter]
    refine sum_congr rfl fun F' _ => ?_
    simp only [hmem, hF, true_and]
  · intro F _ hF
    refine sum_eq_zero fun F' _ => ?_
    rw [if_neg]
    rw [hmem]
    exact fun h => hF h.1

/-! ## Complements -/

lemma compl_mem {K : SimpleGraph (Fin (2 * n + 1))} (hj : j ≤ n) (hK : K ∈ regs (2 * n + 1) (2 * j)) :
    Kᶜ ∈ regs (2 * n + 1) (2 * (n - j)) := by
  have h := OneFactorizations.Entropy.compl_mem_regs hK
  rwa [show 2 * n + 1 - 1 - 2 * j = 2 * (n - j) by omega] at h

lemma sum_compl (hj : j ≤ n) (g : SimpleGraph (Fin (2 * n + 1)) → ℝ) :
    ∑ K ∈ regs (2 * n + 1) (2 * j), g Kᶜ = ∑ H ∈ regs (2 * n + 1) (2 * (n - j)), g H := by
  refine sum_nbij' (fun K => Kᶜ) (fun H => Hᶜ) (fun K hK => compl_mem hj hK)
    (fun H hH => ?_) (fun K _ => compl_compl K) (fun H _ => compl_compl H) fun _ _ => rfl
  have h := compl_mem (j := n - j) (Nat.sub_le _ _) hH
  rwa [show n - (n - j) = j by omega] at h

lemma card_compl (hj : j ≤ n) :
    (regs (2 * n + 1) (2 * j)).card = (regs (2 * n + 1) (2 * (n - j))).card := by
  have h := sum_compl hj (fun _ => (1 : ℝ))
  simpa using h

end

end HamiltonDecompositions.Low
