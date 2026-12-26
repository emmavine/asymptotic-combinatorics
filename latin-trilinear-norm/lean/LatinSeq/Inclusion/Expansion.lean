module

public import LatinSeq.Inclusion.Repeated

@[expose] public section

/-!
# Prescribed edges

`stepInclusion : CentredMoments → InclusionExpansion`. The indicator of a copy is expanded in the centred variables;
the terms with two edges are computed exactly, the others are `O (j^{-2})`.
-/

namespace LatinSeq.Moments

open Finset Equiv Filter
open scoped Classical Topology

noncomputable section

variable {n j v w : ℕ}

/-! ## Adjacent pairs -/

/-- The pairs of edges with a common end. -/
def adjs (H : Pat v w) : Finset (Finset (Fin v × Fin w)) :=
  (univ.biUnion fun x => powersetCard 2 (H.filter fun e => e.1 = x)) ∪
    univ.biUnion fun y => powersetCard 2 (H.filter fun e => e.2 = y)

lemma mem_adjs {H : Pat v w} {S : Finset (Fin v × Fin w)} : S ∈ adjs H ↔
    (S ⊆ H ∧ S.card = 2) ∧ ((∃ x, ∀ e ∈ S, e.1 = x) ∨ ∃ y, ∀ e ∈ S, e.2 = y) := by
  simp only [adjs, mem_union, mem_biUnion, mem_univ, true_and, mem_powersetCard, subset_iff, mem_filter]
  constructor
  · rintro (⟨x, h, c⟩ | ⟨y, h, c⟩)
    · exact ⟨⟨fun e he => (h he).1, c⟩, Or.inl ⟨x, fun e he => (h he).2⟩⟩
    · exact ⟨⟨fun e he => (h he).1, c⟩, Or.inr ⟨y, fun e he => (h he).2⟩⟩
  · rintro ⟨⟨h, c⟩, ⟨x, hx⟩ | ⟨y, hy⟩⟩
    · exact Or.inl ⟨x, fun e he => ⟨h he, hx e he⟩, c⟩
    · exact Or.inr ⟨y, fun e he => ⟨h he, hy e he⟩, c⟩

lemma card_adjs (H : Pat v w) : (adjs H).card = cherries H := by
  rw [adjs, card_union_of_disjoint, card_biUnion, card_biUnion, cherries]
  · simp only [card_powersetCard]
  · intro y _ y' _ hne
    refine disjoint_left.2 fun S h1 h2 => hne ?_
    rw [mem_powersetCard] at h1 h2
    obtain ⟨e, he⟩ : S.Nonempty := card_pos.1 (by omega)
    rw [← (mem_filter.1 (h1.1 he)).2, (mem_filter.1 (h2.1 he)).2]
  · intro y _ y' _ hne
    refine disjoint_left.2 fun S h1 h2 => hne ?_
    rw [mem_powersetCard] at h1 h2
    obtain ⟨e, he⟩ : S.Nonempty := card_pos.1 (by omega)
    rw [← (mem_filter.1 (h1.1 he)).2, (mem_filter.1 (h2.1 he)).2]
  · refine disjoint_left.2 fun S h1 h2 => ?_
    obtain ⟨x, -, h1⟩ := mem_biUnion.1 h1
    obtain ⟨y, -, h2⟩ := mem_biUnion.1 h2
    rw [mem_powersetCard] at h1 h2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h1.2
    have q : ∀ e ∈ ({a, b} : Finset (Fin v × Fin w)), e = (x, y) := fun e he =>
      Prod.ext (mem_filter.1 (h1.1 he)).2 (mem_filter.1 (h2.1 he)).2
    exact hab ((q a (by simp)).trans (q b (by simp)).symm)

/-! ## The expansion of the indicator of a copy -/

/-- The embedding of the edges. -/
def em (φ : Fin v ↪ Fin n) (ψ : Fin w ↪ Fin n) : Fin v × Fin w ↪ Fin n × Fin n := φ.prodMap ψ

lemma copy_expand (H : Pat v w) (φ : Fin v ↪ Fin n) (ψ : Fin w ↪ Fin n) (G : Bip n) :
    (if IsCopy H φ ψ G then (1 : ℝ) else 0) =
      ∑ S ∈ H.powerset, pdens n j ^ (H.card - S.card) * aH j (S.map (em φ ψ)) G := by
  have e : (if IsCopy H φ ψ G then (1 : ℝ) else 0) = ∏ e ∈ H, (cen j G (em φ ψ e) + pdens n j) := by
    have : ∀ e ∈ H, cen j G (em φ ψ e) + pdens n j = if G (φ e.1) (ψ e.2) then 1 else 0 := fun e _ => by
      unfold cen; rw [sub_add_cancel]; rfl
    rw [prod_congr rfl this, prod_ite_zero, prod_const_one]
    by_cases h : IsCopy H φ ψ G
    · rw [if_pos h, if_pos (show ∀ e ∈ H, G (φ e.1) (ψ e.2) from h)]
    · rw [if_neg h, if_neg (show ¬∀ e ∈ H, G (φ e.1) (ψ e.2) from h)]
  rw [e, prod_add]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_const, aH, prod_map, card_sdiff_of_subset (mem_powerset.1 hS), mul_comm]

lemma aH_pair {a b : Fin n × Fin n} (h : a ≠ b) : aH j {a, b} = fun G => cen j G a * cen j G b := by
  ext G; rw [aH, prod_pair h]

/-- The moment of two distinct edges, for every invariant functional. -/
lemma Exch.pair {P : (Bip n → ℝ) →ₗ[ℝ] ℝ} (hP : Exch n j P) (one : P (fun _ => 1) = 1) (hn : 2 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : S.card = 2) :
    (((∃ x, ∀ e ∈ S, e.1 = x) ∨ ∃ y, ∀ e ∈ S, e.2 = y) →
      P (aH j S) = -(pdens n j * (1 - pdens n j)) / (n - 1)) ∧
    (¬((∃ x, ∀ e ∈ S, e.1 = x) ∨ ∃ y, ∀ e ∈ S, e.2 = y) →
      P (aH j S) = pdens n j * (1 - pdens n j) / (n - 1) ^ 2) := by
  obtain ⟨⟨x, y⟩, ⟨z, t⟩, hab, rfl⟩ := card_eq_two.1 hS
  rw [aH_pair hab]
  constructor
  · rintro (⟨x', h⟩ | ⟨y', h⟩)
    · obtain rfl : x = z := (h (x, y) (by simp)).trans (h (z, t) (by simp)).symm
      exact hP.row one hn x fun e => hab (by rw [e])
    · obtain rfl : y = t := (h (x, y) (by simp)).trans (h (z, t) (by simp)).symm
      exact hP.col one hn y fun e => hab (by rw [e])
  · intro h
    push Not at h
    refine hP.disj one hn (fun e => ?_) fun e => ?_
    · obtain ⟨e', he', h'⟩ := h.1 z
      simp only [mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl
      exacts [h' e.symm, h' rfl]
    · obtain ⟨e', he', h'⟩ := h.2 t
      simp only [mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl
      exacts [h' e.symm, h' rfl]

theorem stepInclusion : StepInclusion := by
  intro cm v w H
  obtain ⟨C, A, hC, hm⟩ := mom_all cm H.card
  refine ⟨2 ^ H.card * (C + 8), ?_⟩
  filter_upwards [tendsto_bsize.eventually_ge_atTop 2, eventually_ge_atTop (max A 2)] with n hb hn j hbj hjn φ ψ
  have hj1 : 1 ≤ j := by omega
  have hnA : A ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have mom := hm n j hnA hj1 hjn
  have hp := pdens_pos hj1 hjn
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hjnr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set δ : ℝ := 1 / j - 1 / n with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le hj0 hjnr)
  have hδ1 : δ ≤ 1 / j := by rw [hδ]; have : 0 < 1 / (n : ℝ) := by positivity
                             linarith
  set t : Finset (Fin v × Fin w) → ℝ := fun S => (if S = ∅ then 1 else 0) - if S ∈ adjs H then δ else 0 with ht
  -- the sum of the main terms
  have st : ∑ S ∈ H.powerset, t S = 1 - (cherries H : ℝ) * δ := by
    have sub : adjs H ⊆ H.powerset := fun S hS => mem_powerset.2 (mem_adjs.1 hS).1.1
    simp only [ht]
    rw [sum_sub_distrib, sum_ite_eq' H.powerset ∅, if_pos (empty_mem_powerset _), sum_ite_mem,
      inter_eq_right.2 sub, sum_const, card_adjs, nsmul_eq_mul]
  have ind : Emu n j (fun G => if IsCopy H φ ψ G then 1 else 0) =
      ∑ S ∈ H.powerset, pdens n j ^ (H.card - S.card) * EL n j (aH j (S.map (em φ ψ))) := by
    rw [← EL_apply]
    simp only [copy_expand (j := j)]
    rw [P_sum]
    exact sum_congr rfl fun S _ => P_mul _ _ _
  rw [ind, ← st, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((C + 8) * ((j : ℝ) ^ 2)⁻¹) fun S hS => ?_).trans_eq
    (by rw [card_powerset, nsmul_eq_mul]; push_cast; ring))
  have hsub := mem_powerset.1 hS
  have hc := card_le_card hsub
  set X := EL n j (aH j (S.map (em φ ψ))) with hX
  have e1 : pdens n j ^ (H.card - S.card) * X / pdens n j ^ H.card = X / pdens n j ^ S.card := by
    have : pdens n j ^ H.card = pdens n j ^ (H.card - S.card) * pdens n j ^ S.card := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [e1]
  have cm' : (S.map (em φ ψ)).card = S.card := card_map _
  have J2 : (0 : ℝ) < ((j : ℝ) ^ 2)⁻¹ := by positivity
  have T0 : 0 ≤ (C + 8) * ((j : ℝ) ^ 2)⁻¹ := by positivity
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with h | h | h | h
  · obtain rfl := card_eq_zero.1 h
    have q : (∅ : Finset (Fin v × Fin w)) ∉ adjs H := fun h => by simpa using (mem_adjs.1 h).1.2
    have : X = 1 := by
      rw [hX, map_empty]
      exact (congrArg _ (funext fun G => aH_empty G)).trans (EL_const hjn 1)
    simp only [ht, this, card_empty, pow_zero, if_true, if_neg q]
    simpa using T0
  · obtain ⟨e, rfl⟩ := card_eq_one.1 h
    have q : ({e} : Finset (Fin v × Fin w)) ∉ adjs H := fun h => by simpa using (mem_adjs.1 h).1.2
    have : X = 0 := by
      rw [hX, map_singleton]
      exact (congrArg _ (funext fun G => prod_singleton _ _)).trans (exch_EL.one _)
    simp only [ht, this, if_neg q, if_neg (singleton_ne_empty e)]
    simpa using T0
  · have pm := (exch_EL (n := n) (j := j)).pair (EL_const hjn 1) hn2 (S := S.map (em φ ψ)) (by rw [cm', h])
    rw [← hX] at pm
    have hS0 : S ≠ ∅ := fun e => by simp [e] at h
    -- `q / p = n δ`
    have hq : 1 - pdens n j = pdens n j * (n * δ) := by
      rw [pdens, hδ]; field_simp
    have conv : ((∃ x, ∀ e ∈ S.map (em φ ψ), e.1 = x) ∨ ∃ y, ∀ e ∈ S.map (em φ ψ), e.2 = y) ↔ S ∈ adjs H := by
      rw [mem_adjs]
      have hne : S.Nonempty := card_pos.1 (by omega)
      obtain ⟨e0, he0⟩ := hne
      constructor
      · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · refine ⟨⟨hsub, h⟩, Or.inl ⟨e0.1, fun e he => φ.injective ?_⟩⟩
          exact (hx _ (mem_map_of_mem _ he)).trans (hx _ (mem_map_of_mem _ he0)).symm
        · refine ⟨⟨hsub, h⟩, Or.inr ⟨e0.2, fun e he => ψ.injective ?_⟩⟩
          exact (hy _ (mem_map_of_mem _ he)).trans (hy _ (mem_map_of_mem _ he0)).symm
      · rintro ⟨-, ⟨x, hx⟩ | ⟨y, hy⟩⟩
        · refine Or.inl ⟨φ x, fun e he => ?_⟩
          obtain ⟨e', he', rfl⟩ := mem_map.1 he
          exact congrArg φ (hx e' he')
        · refine Or.inr ⟨ψ y, fun e he => ?_⟩
          obtain ⟨e', he', rfl⟩ := mem_map.1 he
          exact congrArg ψ (hy e' he')
    rw [conv] at pm
    have small : δ / (n - 1) ≤ 2 * ((j : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ hn1]
      refine hδ1.trans ?_
      rw [one_div, sq, mul_inv, ← sub_nonneg]
      have : 2 * ((j : ℝ)⁻¹ * (j : ℝ)⁻¹) * (n - 1) - (j : ℝ)⁻¹ = (j : ℝ)⁻¹ * (j : ℝ)⁻¹ * (2 * (n - 1) - j) := by
        field_simp
      rw [this]
      exact mul_nonneg (by positivity) (by linarith)
    by_cases hS2 : S ∈ adjs H
    · have e2 : X / pdens n j ^ 2 - -δ = -(δ / (n - 1)) := by
        rw [pm.1 hS2, hq]; field_simp; ring
      simp only [ht, if_neg hS0, if_pos hS2, zero_sub, h]
      rw [e2, abs_neg, abs_of_nonneg (by positivity)]
      refine small.trans (mul_le_mul_of_nonneg_right ?_ J2.le)
      linarith
    · have e2 : X / pdens n j ^ 2 = n / (n - 1) * (δ / (n - 1)) := by
        rw [pm.2 hS2, hq]; field_simp
      simp only [ht, if_neg hS0, if_neg hS2, sub_zero, h]
      rw [e2, abs_of_nonneg (by positivity)]
      have : (n : ℝ) / (n - 1) ≤ 2 := by rw [div_le_iff₀ hn1]; linarith
      refine (mul_le_mul this small (by positivity) zero_le_two).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) J2.le
  · have hS0 : S ≠ ∅ := fun e => by simp [e] at h
    have q : S ∉ adjs H := fun h' => by have := (mem_adjs.1 h').1.2; omega
    simp only [ht, if_neg q, if_neg hS0, sub_zero]
    rw [abs_div, abs_of_pos (pow_pos hp S.card), div_le_iff₀ (pow_pos hp _)]
    have b := mom (S.map (em φ ψ)) (by omega)
    rw [cm'] at b
    have r2 : ((j : ℝ)⁻¹) ^ ((S.card + 1) / 2) ≤ ((j : ℝ) ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hj1r) (by omega)
    refine b.trans ?_
    calc C * (pdens n j ^ S.card * ((j : ℝ)⁻¹) ^ ((S.card + 1) / 2))
        ≤ C * (pdens n j ^ S.card * ((j : ℝ) ^ 2)⁻¹) := by gcongr
      _ ≤ (C + 8) * (pdens n j ^ S.card * ((j : ℝ) ^ 2)⁻¹) := by gcongr; linarith
      _ = _ := by ring

end

end LatinSeq.Moments
