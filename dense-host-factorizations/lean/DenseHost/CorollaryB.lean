module

public import DenseHost.Norm.Upper
public import DenseHost.Blocks.FieldRemFinal
public import DenseHost.Templates.Final

@[expose] public section

/-!
# Corollary B

The union of the colours of a set `J` in a uniform ordered one-factorization of a host is close, in relative
entropy, to a uniform `|J|`-regular spanning subgraph of the host. The statement is in `Statement.lean`.
-/

namespace DenseHost

open Finset
open scoped Classical

noncomputable section

open OneFactorizations DenseHost.Host Equiv in
/-- The law of the union of the colours in `J` is `Host.wm`, which depends on `|J|` only. -/
lemma unionLaw_eq {N g : ℕ} (G : SimpleGraph (Fin N)) (hG : IsRegular G g) (J : Finset (Fin g))
    (H : SimpleGraph (Fin N)) (hH : H ∈ factors G J.card) : unionLaw G J H = wm G g J.card H := by
  unfold unionLaw wm
  rw [numOrdered_eq]
  congr 1
  rw [← Nat.cast_mul, ← card_split hG J hH]
  congr 1
  have hsup : ∀ (F : Fin g → SimpleGraph (Fin N)) (σ : Fin g → Perm (Fin N)), IsPartial σ →
      (∀ i u v, σ i u = v ↔ (F i).Adj u v) → J.sup F = colourGraphOn σ J := by
    intro F σ hσ h
    ext u v
    rw [colourGraphOn_adj hσ]
    have e : ∀ s : Finset (Fin g), (s.sup F).Adj u v ↔ ∃ i ∈ s, (F i).Adj u v := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih => simp [sup_insert, ih]
    rw [e]
    simp only [h]
  have e : Nat.card {F : Fin g → SimpleGraph (Fin N) //
        ((∀ i, IsPerfectMatchingGraph (F i) ∧ F i ≤ G) ∧ ∀ u v, G.Adj u v → ∃! i, (F i).Adj u v) ∧ J.sup F = H} =
      Nat.card {σ : Fin g → Perm (Fin N) //
        (IsPartial σ ∧ ∀ u v, G.Adj u v ↔ ∃ i, σ i u = v) ∧ colourGraphOn σ J = H} := by
    have fwd : ∀ F : Fin g → SimpleGraph (Fin N), ((∀ i, IsPerfectMatchingGraph (F i) ∧ F i ≤ G) ∧
        ∀ u v, G.Adj u v → ∃! i, (F i).Adj u v) → ∀ h : ∀ i, IsPerfectMatchingGraph (F i),
        IsPartial (fun i => permOf (F i) (h i)) ∧ ∀ u v, G.Adj u v ↔ ∃ i, permOf (F i) (h i) u = v := by
      intro F hF h
      refine ⟨⟨fun i => permOf_matching _ _, fun i j hij v he => ?_⟩, fun u v => ?_⟩
      · have h1 : (F i).Adj v (permOf (F i) (h i) v) := (permOf_adj _ _ _ _).1 rfl
        have h2 : (F j).Adj v (permOf (F i) (h i) v) := (permOf_adj _ (h j) _ _).1 he.symm
        exact hij ((hF.2 v _ ((hF.1 i).2 h1)).unique h1 h2)
      · simp only [permOf_adj]
        exact ⟨fun k => (hF.2 u v k).exists, fun ⟨i, hi⟩ => (hF.1 i).2 hi⟩
    have bwd : ∀ σ : Fin g → Perm (Fin N), (IsPartial σ ∧ ∀ u v, G.Adj u v ↔ ∃ i, σ i u = v) →
        ∀ h : ∀ i, OneFactorizations.IsMatching (σ i),
        (∀ i, IsPerfectMatchingGraph (graphOf (σ i) (h i)) ∧ graphOf (σ i) (h i) ≤ G) ∧
          ∀ u v, G.Adj u v → ∃! i, (graphOf (σ i) (h i)).Adj u v := by
      intro σ hσ h
      refine ⟨fun i => ⟨graphOf_pm _ _, (graphOf_le (h i) G).2 fun v => (hσ.2 v _).2 ⟨i, rfl⟩⟩, fun u v k => ?_⟩
      obtain ⟨i, hi⟩ := (hσ.2 u v).1 k
      refine ⟨i, hi, fun j hj => ?_⟩
      by_contra hij
      exact hσ.1.2 hij u (Eq.trans hj hi.symm)
    refine Nat.card_congr
      { toFun := fun F => ⟨fun i => permOf (F.1 i) (F.2.1.1 i).1, fwd F.1 F.2.1 fun i => (F.2.1.1 i).1, ?_⟩
        invFun := fun σ => ⟨fun i => graphOf (σ.1 i) (σ.2.1.1.1 i), bwd σ.1 σ.2.1 σ.2.1.1.1, ?_⟩
        left_inv := fun F => Subtype.ext (funext fun i => graphOf_permOf (F.2.1.1 i).1)
        right_inv := fun σ => Subtype.ext (funext fun i => permOf_graphOf (σ.2.1.1.1 i)) }
    · rw [← hsup F.1 _ (fwd F.1 F.2.1 fun i => (F.2.1.1 i).1).1 fun i u v => permOf_adj _ _ _ _]
      exact F.2.2
    · rw [hsup _ σ.1 σ.2.1.1 fun i u v => Iff.rfl]
      exact σ.2.2
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold fz
  rw [filter_filter]

open OneFactorizations DenseHost.Host in
/-- **Corollary B.** -/
theorem corollaryB : CorollaryB := by
  intro c₀ hc δ hδ hδ'
  refine ⟨δ / 10 ^ 7, by positivity, fun κ hκ hκ₀ ε hε => ?_⟩
  obtain ⟨δ', hδ'def⟩ : ∃ d : ℝ, d = κ * 10 ^ 7 := ⟨_, rfl⟩
  have h0 : 0 < δ' := by rw [hδ'def]; positivity
  have hle : δ' ≤ δ := by
    rw [hδ'def]
    have := mul_le_mul_of_nonneg_right hκ₀ (show (0 : ℝ) ≤ 10 ^ 7 by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hblk : ∀ n, blk δ' n = ⌈((2 * n : ℕ) : ℝ) ^ κ⌉₊ := fun n => by
    have e : kap δ' = κ := by
      unfold kap; rw [hδ'def, mul_div_cancel_right₀ _ (by positivity)]
    unfold blk
    rw [e]
  obtain ⟨n1, h1⟩ := upperHost_entropy Templates.section4b Blocks.section5 ε hε c₀ hc δ' h0 (lt_of_le_of_lt hle hδ')
  obtain ⟨n2, h2⟩ := lowerHost Templates.section4b Blocks.section5 (1 / 2) (by norm_num) c₀ hc δ hδ hδ'
  obtain ⟨n3, h3⟩ := section10 Blocks.section5
    (Reference.step9'_of_prop93 (Reference.prop93 Templates.section4b Blocks.section5) section4a Templates.section4b)
    1 one_pos c₀ hc δ hδ hδ'
  refine ⟨max (max n1 n2) (max n3 1), fun n hn g G hG J hJ1 hJ2 => ?_⟩
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnpos : 0 < n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hG' : IsHost c₀ δ' G g := hG.mono (by omega) le_rfl hle
  have hJg : J.card ≤ g := hJ2.trans (Nat.sub_le _ _)
  have hC : 0 < Col g G := by
    have h := h2 n hn2 g G hG
    dsimp only at h
    have hR : 0 < Rstar n g G := Rstar_pos hnpos (by
      have := (host_degree hc hnpos hG).2
      omega) G
    refine Nat.pos_of_ne_zero fun h0' => ?_
    rw [h0', Nat.cast_zero, zero_div] at h
    linarith
  have hne := (h3 n hn3 g G hG).1 J.card hJg
  have hlaw : ∀ H ∈ factors G J.card, unionLaw G J H = wm G g J.card H := fun H hH =>
    unionLaw_eq G hG.regular J H hH
  have hS : spanningRegular G J.card = factors G J.card := by
    unfold spanningRegular factors
    rw [regularGraphs_eq]
  have hKL : unionKL G J = Dv G g J.card := by
    unfold unionKL Dv
    rw [hS]
    refine sum_congr rfl fun H hH => ?_
    rw [hlaw H hH, div_inv_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hS, sum_congr rfl hlaw, sum_wm hG.regular hJg hC]
  · have hD := (h1 n hn1 g G hG').2 J.card (by rw [hblk]; exact hJ1) (by rw [hblk]; exact hJ2)
    rw [hKL, abs_of_nonneg (Dv_nonneg hG.regular hJg hC hne)]
    exact hD

end

end DenseHost
