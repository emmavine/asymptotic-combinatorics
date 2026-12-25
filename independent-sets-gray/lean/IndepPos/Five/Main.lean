module

public import IndepPos.Five.Gap
public import IndepPos.Pair.Main
public import IndepPos.Transport

/-!
# Maximum degree six and seven

* `partGap_five` : if the graph induced on the complement of `R` has maximum degree at most five, then `PartGap` holds with
  a polynomial constant;
* `degree_six : DegreeStatement 6` and `degree_seven : DegreeStatement 7`.
-/

@[expose] public section


namespace IndepPos.Five

open Finset IndepGray

/-- **Polynomial gap for maximum degree five.** -/
theorem partGap_five : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V), n₀ ≤ Fintype.card V →
    (∀ v ∉ R, (univ.filter fun w => w ∉ R ∧ H.Adj v w).card ≤ 5) → PartGap H R ((Fintype.card V : ℝ) ^ 1001) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 1000 := ⟨_, rfl⟩
  have hexp : (1001 : ℕ) = L + 1 := by omega
  refine ⟨max (L * 2 ^ L) L, fun V _ _ H _ R hn hdeg => ?_⟩
  rw [hexp]
  intro f
  set G := outG H R with hG
  have hd : ∀ (S : Finset {v : V // v ∉ R}), ∀ u ∈ S, (Nb G S u).card ≤ 5 := by
    intro S u _
    rw [← card_map (inc R)]
    refine (card_le_card fun w hw => ?_).trans (hdeg u.1 u.2)
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    exact mem_filter.2 ⟨mem_univ _, w'.2, (mem_filter.1 hw').2⟩
  have hrow : ∀ S : Finset {v : V // v ∉ R}, ∀ u ∈ S, row G S u ≤ (L : ℝ) := by
    intro S u hu
    refine (row_sum (hd S) hu).trans_eq ?_
    rw [hL]; norm_num
  set g : Finset {v : V // v ∉ R} → ℝ := fun S => f (S.map (inc R)) with hg
  obtain ⟨c, hc⟩ := gap (G := G) hrow univ g
  refine ⟨c, ?_⟩
  rw [sum_transport fun X => (f X - c) ^ 2, sum_transport fun X => ∑ v ∈ X, (f X - f (X.erase v)) ^ 2]
  have hF : F G univ = fam G := by
    ext X; simp [mem_F, mem_fam]
  have hE : En G univ g = ∑ S ∈ fam G, ∑ v ∈ S.map (inc R), (f (S.map (inc R)) - f ((S.map (inc R)).erase v)) ^ 2 := by
    unfold En
    rw [hF]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_map]
    exact sum_congr rfl fun v _ => by simp only [hg]; rw [map_erase]
  rw [hF] at hc
  rw [← hE]
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg _ _))
  set N := Fintype.card {v : V // v ∉ R} with hN
  have hNn : N ≤ Fintype.card V := Fintype.card_le_of_injective _ Subtype.val_injective
  rw [card_univ, ← hN]
  have h1 : L * 2 ^ L * (max N L).choose L ≤ Fintype.card V ^ (L + 1) := by
    rw [pow_succ']
    refine Nat.mul_le_mul ((le_max_left _ _).trans hn) ?_
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (max_le hNn ((le_max_right _ _).trans hn)) _)
  exact_mod_cast h1

end IndepPos.Five

namespace IndepPos

open Finset IndepGray

/-- **Maximum degree at most six.** -/
theorem degree_six : DegreeStatement 6 := by
  obtain ⟨n₀, h⟩ := partStatement 6 1001 (1 / 7) (by norm_num)
  obtain ⟨n₁, h1⟩ := Five.partGap_five
  refine ⟨max n₀ n₁, fun V _ _ H _ hn hdeg => ?_⟩
  obtain ⟨R, hR, hdom, hcard⟩ := exists_max_indep H (filter_card_le hdeg)
  refine h V H R ((le_max_left _ _).trans hn) hdeg hR ?_ (h1 V H R ((le_max_right _ _).trans hn) fun v hv => ?_)
  · have : (Fintype.card V : ℝ) ≤ (6 + 1) * R.card := by exact_mod_cast hcard
    linarith
  · obtain ⟨b, hb, hadj⟩ := hdom v hv
    have h2 : insert b (univ.filter fun w => w ∉ R ∧ H.Adj v w) ⊆ univ.filter fun w => H.Adj v w := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨mem_univ _, hadj⟩
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
    have h3 := card_le_card h2
    rw [card_insert_of_notMem (by simp [hb])] at h3
    have := filter_card_le hdeg v
    omega

/-- **Maximum degree at most seven.** -/
theorem degree_seven : DegreeStatement 7 := by
  obtain ⟨n₀, h⟩ := pairStatement 7 1001 (1 / 8) (by norm_num)
  obtain ⟨n₁, h1⟩ := Five.partGap_five
  refine ⟨max n₀ n₁, fun V _ _ H _ hn hdeg => ?_⟩
  obtain ⟨R, hR, hA, hcard⟩ := exists_partition (H := H) (d := 5) (by norm_num) (filter_card_le hdeg)
  refine h V H R ((le_max_left _ _).trans hn) hdeg hR ?_ (h1 V H R ((le_max_right _ _).trans hn) hA)
  have : (Fintype.card V : ℝ) ≤ (5 + 3) * R.card := by exact_mod_cast hcard
  linarith

end IndepPos
