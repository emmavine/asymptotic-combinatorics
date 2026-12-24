module

public import OneFactorizations.SmallBlocks.Moments

@[expose] public section

/-!
# The sequential process, seen on graphs

`T ρ` is the image of the weight `ρ` under "remove a uniform perfect matching".
-/

namespace OneFactorizations.Sequential

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N j k : ℕ}

/-- The perfect matchings of `G`. -/
def PM (G : SimpleGraph (Fin N)) : Finset (Perm (Fin N)) :=
  (matchings N).filter fun σ => ∀ v, G.Adj v (σ v)

lemma card_PM (G : SimpleGraph (Fin N)) : (PM G).card = Z G := rfl

/-- The graph of a matching. -/
def mg (σ : Perm (Fin N)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => σ u = v

lemma mem_PM {G : SimpleGraph (Fin N)} {σ : Perm (Fin N)} :
    σ ∈ PM G ↔ IsMatching σ ∧ ∀ v, G.Adj v (σ v) := by
  simp [PM, matchings]

lemma mg_adj {σ : Perm (Fin N)} (h : IsMatching σ) (u v : Fin N) :
    (mg σ).Adj u v ↔ σ u = v := by
  simp only [mg, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h1 | h1⟩
    · exact h1
    · rw [← h1, h.2]
  · rintro rfl
    exact ⟨(h.1 u).symm, Or.inl rfl⟩

lemma mem_regs {G : SimpleGraph (Fin N)} :
    G ∈ regs N j ↔ ∀ v, (univ.filter (G.Adj v)).card = j := by
  simp [regs]

/-- Degrees in `K ⊔ σ`, when `σ` avoids `K`. -/
lemma card_nbr_sup {K H : SimpleGraph (Fin N)} {σ : Perm (Fin N)} (hσ : σ ∈ PM Kᶜ)
    (hH : H = K ⊔ mg σ) (v : Fin N) :
    (univ.filter (H.Adj v)).card = (univ.filter (K.Adj v)).card + 1 := by
  rw [mem_PM] at hσ
  have e : univ.filter (H.Adj v) = insert (σ v) (univ.filter (K.Adj v)) := by
    ext w
    simp only [hH, mem_filter, mem_univ, true_and, mem_insert, SimpleGraph.sup_adj, mg_adj hσ.1]
    rw [or_comm, eq_comm]
  rw [e, card_insert_of_notMem]
  rw [mem_filter]
  exact fun h => (hσ.2 v).2 h.2

lemma sdiff_mg_mem {G : SimpleGraph (Fin N)} {σ : Perm (Fin N)} (hσ : σ ∈ PM G) :
    σ ∈ PM (G \ mg σ)ᶜ ∧ (G \ mg σ) ⊔ mg σ = G := by
  rw [mem_PM] at hσ
  have hle : mg σ ≤ G := by
    intro u v h
    rw [mg_adj hσ.1] at h
    exact h ▸ hσ.2 u
  refine ⟨mem_PM.2 ⟨hσ.1, fun v => ?_⟩, sdiff_sup_cancel hle⟩
  rw [SimpleGraph.compl_adj, SimpleGraph.sdiff_adj]
  exact ⟨(hσ.1.1 v).symm, fun h => h.2 ((mg_adj hσ.1 _ _).2 rfl)⟩

lemma sup_sdiff_mg {K : SimpleGraph (Fin N)} {σ : Perm (Fin N)} (hσ : σ ∈ PM Kᶜ) :
    σ ∈ PM (K ⊔ mg σ) ∧ (K ⊔ mg σ) \ mg σ = K := by
  rw [mem_PM] at hσ
  refine ⟨mem_PM.2 ⟨hσ.1, fun v => Or.inr ((mg_adj hσ.1 _ _).2 rfl)⟩, ?_⟩
  rw [sup_sdiff_right_self]
  refine sdiff_eq_left.2 (disjoint_iff_inf_le.2 ?_)
  rintro u v ⟨h1, h2⟩
  rw [mg_adj hσ.1] at h2
  subst h2
  exact (hσ.2 u).2 h1

lemma sdiff_regs {G : SimpleGraph (Fin N)} {σ : Perm (Fin N)} (hG : G ∈ regs N (j + 1))
    (hσ : σ ∈ PM G) : G \ mg σ ∈ regs N j := by
  obtain ⟨h1, h2⟩ := sdiff_mg_mem hσ
  rw [mem_regs] at hG ⊢
  intro v
  have h := card_nbr_sup h1 h2.symm v
  have := hG v
  omega

/-- The pairs `(G, σ)` with `G \ σ = K` are the matchings of the complement of `K`. -/
lemma sum_fiber (K : SimpleGraph (Fin N)) (f : SimpleGraph (Fin N) → ℝ) :
    ∑ G, ∑ σ ∈ PM G, (if G \ mg σ = K then f G else 0) = ∑ σ ∈ PM Kᶜ, f (K ⊔ mg σ) := by
  rw [sum_comm' (s' := fun σ => univ.filter fun G => σ ∈ PM G) (t' := matchings N)]
  swap
  · intro G σ
    simp only [mem_univ, true_and, mem_filter]
    exact ⟨fun h => ⟨h, by simp [matchings, (mem_PM.1 h).1]⟩, fun h => h.1⟩
  have e : ∑ σ ∈ PM Kᶜ, f (K ⊔ mg σ) =
      ∑ σ ∈ matchings N, if σ ∈ PM Kᶜ then f (K ⊔ mg σ) else 0 := by
    rw [sum_ite_mem, inter_eq_right.2]
    exact fun σ h => by simp [matchings, (mem_PM.1 h).1]
  rw [e]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_filter, filter_filter]
  split
  · rename_i h
    have : univ.filter (fun G => σ ∈ PM G ∧ G \ mg σ = K) = {K ⊔ mg σ} := by
      ext G
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, rfl⟩
        exact (sdiff_mg_mem h1).2.symm
      · rintro rfl
        exact sup_sdiff_mg h
    rw [this, sum_singleton]
  · rename_i h
    refine sum_eq_zero fun G hG => absurd ?_ h
    obtain ⟨-, h1, rfl⟩ := mem_filter.1 hG
    exact (sdiff_mg_mem h1).1

/-- Remove a uniform perfect matching. -/
def T (ρ : SimpleGraph (Fin N) → ℝ) (K : SimpleGraph (Fin N)) : ℝ :=
  ∑ G, ∑ σ ∈ PM G, if G \ mg σ = K then ρ G / Z G else 0

lemma T_eq_sum (ρ : SimpleGraph (Fin N) → ℝ) (K : SimpleGraph (Fin N)) :
    T ρ K = ∑ σ ∈ PM Kᶜ, ρ (K ⊔ mg σ) / Z (K ⊔ mg σ) :=
  sum_fiber K fun G => ρ G / Z G

lemma sum_T_mul (ρ g : SimpleGraph (Fin N) → ℝ) :
    ∑ K, T ρ K * g K = ∑ G, ρ G / Z G * ∑ σ ∈ PM G, g (G \ mg σ) := by
  simp only [T, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq univ, if_pos (mem_univ _)]

lemma T_mono {ρ ρ' : SimpleGraph (Fin N) → ℝ} (h : ∀ G, ρ G ≤ ρ' G) (K : SimpleGraph (Fin N)) :
    T ρ K ≤ T ρ' K := by
  unfold T
  refine sum_le_sum fun G _ => sum_le_sum fun σ _ => ?_
  split
  · exact div_le_div_of_nonneg_right (h G) (Nat.cast_nonneg _)
  · exact le_rfl

lemma T_nonneg {ρ : SimpleGraph (Fin N) → ℝ} (h : ∀ G, 0 ≤ ρ G) (K : SimpleGraph (Fin N)) :
    0 ≤ T ρ K := by
  unfold T
  refine sum_nonneg fun G _ => sum_nonneg fun σ _ => ?_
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

lemma T_support {ρ : SimpleGraph (Fin N) → ℝ} (h : ∀ G, G ∉ regs N (j + 1) → ρ G = 0)
    {K : SimpleGraph (Fin N)} (hK : K ∉ regs N j) : T ρ K = 0 := by
  refine sum_eq_zero fun G _ => sum_eq_zero fun σ hσ => ?_
  split
  · rename_i e
    by_cases hG : G ∈ regs N (j + 1)
    · exact absurd (e ▸ sdiff_regs hG hσ) hK
    · rw [h G hG, zero_div]
  · rfl

/-! ## The recursion for `Col` -/

lemma Col_succ (G : SimpleGraph (Fin N)) : Col (k + 1) G = ∑ σ ∈ PM G, Col k (G \ mg σ) := by
  set A := univ.filter fun F : Fin (k + 1) → Perm (Fin N) =>
    IsPartial F ∧ ∀ u v, G.Adj u v ↔ ∃ i, F i u = v with hA
  have hmem : ∀ (F' : Fin k → Perm (Fin N)) (σ : Perm (Fin N)),
      Fin.snoc (α := fun _ => Perm (Fin N)) F' σ ∈ A ↔ σ ∈ PM G ∧
        (IsPartial F' ∧ ∀ u v, (G \ mg σ).Adj u v ↔ ∃ i, F' i u = v) := by
    intro F' σ
    have hex : ∀ u v, (∃ i, Fin.snoc (α := fun _ => Perm (Fin N)) F' σ i u = v) ↔
        (∃ i, F' i u = v) ∨ σ u = v := by
      intro u v
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [hA, mem_filter, mem_univ, true_and, isPartial_snoc, hex, mem_PM,
      SimpleGraph.sdiff_adj]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h2, fun v => (h4 _ _).2 (Or.inr rfl)⟩, h1, fun u v => ?_⟩
      rw [mg_adj h2, h4]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact h
        · exact absurd h hn
      · rintro ⟨i, hi⟩
        refine ⟨Or.inl ⟨i, hi⟩, fun h => h3 i u (hi.trans h.symm)⟩
    · rintro ⟨⟨h2, hG⟩, h1, h4⟩
      refine ⟨⟨h1, h2, fun i v h => ?_⟩, fun u v => ?_⟩
      · have := (h4 v (F' i v)).2 ⟨i, rfl⟩
        rw [mg_adj h2] at this
        exact this.2 h.symm
      · constructor
        · intro h
          by_cases hs : σ u = v
          · exact Or.inr hs
          · exact Or.inl ((h4 u v).1 ⟨h, by rwa [mg_adj h2]⟩)
        · rintro (h | h)
          · exact ((h4 u v).2 h).1
          · exact h ▸ hG u
  have hcol : Col (k + 1) G = A.card := rfl
  have hcard : A.card = ∑ σ : Perm (Fin N), ∑ F' : Fin k → Perm (Fin N),
      if Fin.snoc (α := fun _ => Perm (Fin N)) F' σ ∈ A then 1 else 0 := by
    have e : A.card = ∑ F, if F ∈ A then 1 else 0 := by
      rw [sum_boole]; simp [filter_mem_eq_inter]
    rw [e, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.snocEquiv fun _ => Perm (Fin N)) _ _ fun x => ?_).symm
    rfl
  rw [hcol, hcard]
  symm
  rw [← sum_subset (subset_univ (PM G))]
  · refine sum_congr rfl fun σ hσ => ?_
    unfold Col
    rw [card_filter]
    refine sum_congr rfl fun F' _ => ?_
    simp only [hmem, hσ, true_and]
    congr
  · intro σ _ hσ
    refine sum_eq_zero fun F' _ => ?_
    rw [if_neg]
    rw [hmem]
    exact fun h => hσ h.1

/-! ## Complements -/

lemma compl_mem_regs {K : SimpleGraph (Fin N)} (hj : j ≤ N - 1) (hK : K ∈ regs N j) :
    Kᶜ ∈ regs N (N - 1 - j) := by
  rw [mem_regs] at hK ⊢
  intro v
  refine (congrArg card (show _ = (univ.filter (K.Adj v))ᶜ.erase v from ?_)).trans ?_
  · ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_compl, SimpleGraph.compl_adj]
    rw [ne_comm]
  rw [card_erase_of_mem, card_compl, Fintype.card_fin, hK v]
  · omega
  · simp

lemma sum_compl_regs (hj : j ≤ N - 1) (g : SimpleGraph (Fin N) → ℝ) :
    ∑ K ∈ regs N j, g Kᶜ = ∑ H ∈ regs N (N - 1 - j), g H := by
  refine sum_nbij' (fun K => Kᶜ) (fun H => Hᶜ) (fun K hK => compl_mem_regs hj hK)
    (fun H hH => ?_) (fun K _ => compl_compl K) (fun H _ => compl_compl H) fun _ _ => rfl
  have h := compl_mem_regs (j := N - 1 - j) (Nat.sub_le _ _) hH
  rwa [show N - 1 - (N - 1 - j) = j by omega] at h

lemma card_compl_regs (hj : j ≤ N - 1) : (regs N j).card = (regs N (N - 1 - j)).card := by
  have h := sum_compl_regs hj (fun _ => (1 : ℝ))
  simpa using h

end

end OneFactorizations.Sequential
