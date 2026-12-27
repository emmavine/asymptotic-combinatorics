module

public import LatinSeq.Counting.Few

@[expose] public section

/-!
# The sequential process, seen on graphs

`T ρ` is the image of the weight `ρ` under "remove a uniform perfect matching".

Origin. The comparison of consecutive degrees along the construction is in Mira, preprint hexagon:2612.02237v1, Appendix B
and Section 5.2; the losses at each degree are the same, here without a coupling.
-/

namespace LatinSeq.Lower

open Finset Equiv LatinSeq LatinSeq.Counting
open OneFactorizations (Apart)
open scoped Classical

noncomputable section

variable {n j k : ℕ}

/-- The perfect matchings of `G`. -/
def PM (G : Bip n) : Finset (Perm (Fin n)) := univ.filter fun σ => ∀ v, G v (σ v)

lemma card_PM (G : Bip n) : (PM G).card = Z G := rfl

lemma mem_PM {G : Bip n} {σ : Perm (Fin n)} : σ ∈ PM G ↔ ∀ v, G v (σ v) := by simp [PM]

lemma sdiff_apply (G H : Bip n) (u v : Fin n) : (G \ H) u v ↔ G u v ∧ ¬ H u v := Iff.rfl

lemma sup_apply (G H : Bip n) (u v : Fin n) : (G ⊔ H) u v ↔ G u v ∨ H u v := Iff.rfl

lemma compl_apply (G : Bip n) (u v : Fin n) : Gᶜ u v ↔ ¬ G u v := Iff.rfl

lemma bip_ext {G H : Bip n} (h : ∀ u v, G u v ↔ H u v) : G = H := funext fun u => funext fun v => propext (h u v)

lemma sdiff_mg_mem {G : Bip n} {σ : Perm (Fin n)} (hσ : σ ∈ PM G) :
    σ ∈ PM (G \ mg σ)ᶜ ∧ (G \ mg σ) ⊔ mg σ = G := by
  rw [mem_PM] at hσ
  refine ⟨mem_PM.2 fun v h => h.2 rfl, bip_ext fun u v => ?_⟩
  rw [sup_apply, sdiff_apply]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact (show σ u = v from h) ▸ hσ u
  · intro h
    by_cases e : σ u = v
    · exact Or.inr e
    · exact Or.inl ⟨h, e⟩

lemma sup_sdiff_mg {K : Bip n} {σ : Perm (Fin n)} (hσ : σ ∈ PM Kᶜ) :
    σ ∈ PM (K ⊔ mg σ) ∧ (K ⊔ mg σ) \ mg σ = K := by
  rw [mem_PM] at hσ
  refine ⟨mem_PM.2 fun v => Or.inr rfl, bip_ext fun u v => ?_⟩
  rw [sdiff_apply, sup_apply]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h h'
  · intro h
    exact ⟨Or.inl h, fun e => hσ u ((show σ u = v from e).symm ▸ h)⟩

lemma sup_regs {K : Bip n} {σ : Perm (Fin n)} (hK : K ∈ regs n j) (hσ : σ ∈ PM Kᶜ) : K ⊔ mg σ ∈ regs n (j + 1) :=
  sup_mg_mem_regs hK (mem_PM.1 hσ)

lemma sdiff_regs {G : Bip n} {σ : Perm (Fin n)} (hG : G ∈ regs n (j + 1)) (hσ : σ ∈ PM G) : G \ mg σ ∈ regs n j := by
  have h := (sdiff_mg_mem hσ).1
  have hσ' := mem_PM.1 hσ
  rw [mem_regs] at hG ⊢
  constructor
  · intro c
    have e : univ.filter ((G \ mg σ) c) = (univ.filter (G c)).erase (σ c) := by
      ext s
      rw [mem_filter, mem_erase, mem_filter, sdiff_apply]
      change _ ∧ G c s ∧ ¬ σ c = s ↔ _
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun e => h3 e.symm, h1, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, fun e => h1 e.symm⟩
    rw [e, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hσ' c⟩), hG.1 c, Nat.add_sub_cancel]
  · intro s
    have e : (univ.filter fun c => (G \ mg σ) c s) = (univ.filter fun c => G c s).erase (σ.symm s) := by
      ext c
      rw [mem_filter, mem_erase, mem_filter, sdiff_apply]
      change _ ∧ G c s ∧ ¬ σ c = s ↔ _
      rw [ne_eq, Equiv.eq_symm_apply]
      tauto
    rw [e, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩), hG.2 s, Nat.add_sub_cancel]
    have := hσ' (σ.symm s)
    rwa [apply_symm_apply] at this

/-- The pairs `(G, σ)` with `G \ σ = K` are the matchings of the complement of `K`. -/
lemma sum_fiber (K : Bip n) (f : Bip n → ℝ) :
    ∑ G, ∑ σ ∈ PM G, (if G \ mg σ = K then f G else 0) = ∑ σ ∈ PM Kᶜ, f (K ⊔ mg σ) := by
  rw [sum_comm' (s' := fun σ => univ.filter fun G => σ ∈ PM G) (t' := univ)]
  swap
  · intro G σ
    simp only [mem_univ, true_and, mem_filter, and_true]
  have e : ∑ σ ∈ PM Kᶜ, f (K ⊔ mg σ) = ∑ σ, if σ ∈ PM Kᶜ then f (K ⊔ mg σ) else 0 := by
    rw [sum_ite_mem, univ_inter]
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
def T (ρ : Bip n → ℝ) (K : Bip n) : ℝ := ∑ G, ∑ σ ∈ PM G, if G \ mg σ = K then ρ G / Z G else 0

lemma T_eq_sum (ρ : Bip n → ℝ) (K : Bip n) : T ρ K = ∑ σ ∈ PM Kᶜ, ρ (K ⊔ mg σ) / Z (K ⊔ mg σ) :=
  sum_fiber K fun G => ρ G / Z G

lemma sum_T_mul (ρ g : Bip n → ℝ) : ∑ K, T ρ K * g K = ∑ G, ρ G / Z G * ∑ σ ∈ PM G, g (G \ mg σ) := by
  simp only [T, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq univ, if_pos (mem_univ _)]

lemma T_mono {ρ ρ' : Bip n → ℝ} (h : ∀ G, ρ G ≤ ρ' G) (K : Bip n) : T ρ K ≤ T ρ' K := by
  unfold T
  refine sum_le_sum fun G _ => sum_le_sum fun σ _ => ?_
  split
  · exact div_le_div_of_nonneg_right (h G) (Nat.cast_nonneg _)
  · exact le_rfl

lemma T_nonneg {ρ : Bip n → ℝ} (h : ∀ G, 0 ≤ ρ G) (K : Bip n) : 0 ≤ T ρ K := by
  unfold T
  refine sum_nonneg fun G _ => sum_nonneg fun σ _ => ?_
  split
  · exact div_nonneg (h G) (Nat.cast_nonneg _)
  · exact le_rfl

lemma T_add (ρ ρ' : Bip n → ℝ) (K : Bip n) : T (fun G => ρ G + ρ' G) K = T ρ K + T ρ' K := by
  simp only [T_eq_sum, add_div, sum_add_distrib]

/-- `T` does not increase the mass. -/
lemma sum_T_le {ρ : Bip n → ℝ} (h : ∀ G, 0 ≤ ρ G) : ∑ K, T ρ K ≤ ∑ G, ρ G := by
  have e := sum_T_mul ρ (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, card_PM] at e
  rw [e]
  refine sum_le_sum fun G _ => ?_
  rcases eq_or_ne (Z G : ℝ) 0 with h0 | h0
  · simp [h0, h G]
  · rw [div_mul_cancel₀ _ h0]

lemma sum_T_eq {ρ : Bip n → ℝ} (h : ∀ G, Z G = 0 → ρ G = 0) : ∑ K, T ρ K = ∑ G, ρ G := by
  have e := sum_T_mul ρ (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, card_PM] at e
  rw [e]
  refine sum_congr rfl fun G _ => ?_
  rcases eq_or_ne (Z G) 0 with h0 | h0
  · simp [h G h0]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast h0)]

lemma T_support {ρ : Bip n → ℝ} (h : ∀ G, G ∉ regs n (j + 1) → ρ G = 0) {K : Bip n} (hK : K ∉ regs n j) :
    T ρ K = 0 := by
  refine sum_eq_zero fun G _ => sum_eq_zero fun σ hσ => ?_
  split
  · rename_i e
    by_cases hG : G ∈ regs n (j + 1)
    · exact absurd (e ▸ sdiff_regs hG hσ) hK
    · rw [h G hG, zero_div]
  · rfl

/-! ## The recursion for `Col` -/

lemma Col_succ (G : Bip n) : Col (k + 1) G = ∑ σ ∈ PM G, Col k (G \ mg σ) := by
  set A := univ.filter fun F : Fin (k + 1) → Perm (Fin n) => IsPartial F ∧ ∀ u v, G u v ↔ ∃ i, F i u = v with hA
  have hmem : ∀ (F' : Fin k → Perm (Fin n)) (σ : Perm (Fin n)),
      Fin.snoc (α := fun _ => Perm (Fin n)) F' σ ∈ A ↔ σ ∈ PM G ∧
        (IsPartial F' ∧ ∀ u v, (G \ mg σ) u v ↔ ∃ i, F' i u = v) := by
    intro F' σ
    have hex : ∀ u v, (∃ i, Fin.snoc (α := fun _ => Perm (Fin n)) F' σ i u = v) ↔ (∃ i, F' i u = v) ∨ σ u = v := by
      intro u v
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [hA, mem_filter, mem_univ, true_and, isPartial_snoc, hex, mem_PM]
    constructor
    · rintro ⟨⟨h1, h3⟩, h4⟩
      refine ⟨fun v => (h4 _ _).2 (Or.inr rfl), h1, fun u v => ?_⟩
      rw [sdiff_apply, h4]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact h
        · exact absurd h hn
      · rintro ⟨i, hi⟩
        exact ⟨Or.inl ⟨i, hi⟩, fun h => h3 i u (hi.trans (show σ u = v from h).symm)⟩
    · rintro ⟨hG, h1, h4⟩
      refine ⟨⟨h1, fun i v h => ?_⟩, fun u v => ?_⟩
      · exact ((h4 v (F' i v)).2 ⟨i, rfl⟩).2 h.symm
      · constructor
        · intro h
          by_cases hs : σ u = v
          · exact Or.inr hs
          · exact Or.inl ((h4 u v).1 ⟨h, hs⟩)
        · rintro (h | h)
          · exact ((h4 u v).2 h).1
          · exact h ▸ hG u
  have hcol : Col (k + 1) G = A.card := rfl
  have hcard : A.card = ∑ σ : Perm (Fin n), ∑ F' : Fin k → Perm (Fin n),
      if Fin.snoc (α := fun _ => Perm (Fin n)) F' σ ∈ A then 1 else 0 := by
    have e : A.card = ∑ F, if F ∈ A then 1 else 0 := by rw [sum_boole]; simp [filter_mem_eq_inter]
    rw [e, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.snocEquiv fun _ => Perm (Fin n)) _ _ fun x => ?_).symm
    rfl
  rw [hcol, hcard]
  symm
  rw [← sum_subset (subset_univ (PM G))]
  · refine sum_congr rfl fun σ hσ => ?_
    unfold Col
    rw [card_filter]
    refine sum_congr rfl fun F' _ => ?_
    simp only [hmem, hσ, true_and]
  · intro σ _ hσ
    refine sum_eq_zero fun F' _ => ?_
    rw [if_neg]
    rw [hmem]
    exact fun h => hσ h.1

/-! ## Complements -/

lemma sum_compl_regs (hj : j ≤ n) (g : Bip n → ℝ) : ∑ K ∈ regs n j, g Kᶜ = ∑ H ∈ regs n (n - j), g H := by
  refine sum_nbij' (fun K => Kᶜ) (fun H => Hᶜ) (fun K hK => compl_mem_regs hK) (fun H hH => ?_)
    (fun K _ => compl_compl K) (fun H _ => compl_compl H) fun _ _ => rfl
  have h := compl_mem_regs hH
  rwa [show n - (n - j) = j by omega] at h

end

end LatinSeq.Lower
