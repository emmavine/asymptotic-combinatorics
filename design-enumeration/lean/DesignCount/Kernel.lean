module

public import DesignCount.Basis

@[expose] public section

/-!
# Functions with zero block sums

The block sums of a function on `t`-sets are read off from its coefficients in the standard
basis. A function all of whose block sums vanish is a sum of torsion terms. If only the
blocks inside `U ∪ a` are known to have sum zero, where `U` is an initial set of points, the
value at `a` still agrees with that of a fixed function with zero block sums.
-/

namespace DesignCount

open Finset

variable {α : Type*} [LinearOrder α] {G : Type*} [AddCommGroup G]

/-- The sum of `u` over the `t`-subsets of `B`. -/
def blockSum (t : ℕ) (u : Finset α → G) (B : Finset α) : G := ∑ a ∈ B.powersetCard t, u a

/-- The coefficients of the block sums. -/
def weigh (t q : ℕ) (θ : Finset α → G) (S : Finset α) : G :=
  (q - S.card).choose (t - S.card) • θ S

/-- Number of `t`-subsets of `B` above a subset `S`. -/
theorem card_between {S B : Finset α} (hS : S ⊆ B) {t : ℕ} (ht : S.card ≤ t) :
    ((B.powersetCard t).filter (S ⊆ ·)).card = (B.card - S.card).choose (t - S.card) := by
  rw [← card_sdiff_of_subset hS, ← card_powersetCard]
  refine card_bij' (fun a _ => a \ S) (fun c _ => c ∪ S) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hSa⟩ := mem_filter.mp ha
    obtain ⟨haB, hat⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff haB subset_rfl, by
      rw [card_sdiff_of_subset hSa, hat]⟩
  · intro c hc
    obtain ⟨hcB, hct⟩ := mem_powersetCard.mp hc
    have hd : Disjoint c S := disjoint_of_subset_left hcB sdiff_disjoint
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hcB.trans sdiff_subset) hS, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hct]
    omega
  · intro a ha
    exact sdiff_union_of_subset (mem_filter.mp ha).2
  · intro c hc
    have hd : Disjoint c S :=
      disjoint_of_subset_left (mem_powersetCard.mp hc).1 sdiff_disjoint
    change (c ∪ S) \ S = c
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd]

theorem blockSum_spread {t q : ℕ} {θ : Finset α → G} (hθ : ∀ S, t < S.card → θ S = 0)
    {B : Finset α} (hB : B.card = q) :
    blockSum t (spread θ) B = spread (weigh t q θ) B := by
  have h : ∀ a ∈ B.powersetCard t, spread θ a =
      ∑ S ∈ B.powerset, if S ⊆ a then θ S else 0 := fun a ha => by
    rw [spread, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_powerset, mem_filter]
    exact ⟨fun hS => ⟨hS.trans (mem_powersetCard.mp ha).1, hS⟩, fun hS => hS.2⟩
  rw [blockSum, sum_congr rfl h, sum_comm, spread]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_filter, sum_const, weigh]
  rcases le_or_gt S.card t with ht | ht
  · rw [card_between (mem_powerset.mp hS) ht, hB]
  · rw [hθ S ht, smul_zero, smul_zero]

theorem blockSum_congr {t : ℕ} {u u' : Finset α → G} {V B : Finset α}
    (h : ∀ a ∈ V.powersetCard t, u a = u' a) (hB : B ⊆ V) :
    blockSum t u B = blockSum t u' B :=
  sum_congr rfl fun a ha => h a (powersetCard_mono hB ha)

section Coefficients

variable {V : Finset α} {t q : ℕ} {u θ : Finset α → G}

/-- A function has zero block sums on `V` exactly when all its weighted coefficients vanish. -/
theorem zero_sums_iff (htq : t < q) (hV : q + t ≤ V.card)
    (hθ : ∀ S, S ∉ standards V t → θ S = 0) (hu : ∀ a ∈ V.powersetCard t, spread θ a = u a) :
    (∀ B ∈ V.powersetCard q, blockSum t u B = 0) ↔ weigh t q θ = 0 := by
  have big : ∀ S, t < S.card → θ S = 0 := fun S hS => hθ S fun h => by
    have := (mem_standards.mp h).2.1
    omega
  have key : ∀ B ∈ V.powersetCard q, blockSum t u B = spread (weigh t q θ) B := fun B hB => by
    obtain ⟨hBV, hBq⟩ := mem_powersetCard.mp hB
    rw [← blockSum_spread big hBq]
    exact (blockSum_congr hu hBV).symm
  constructor
  · intro h
    refine (basis V q (by omega)).2 _ (fun S hS => ?_) fun B hB => by rw [← key B hB, h B hB]
    rw [weigh, hθ S, smul_zero]
    intro hS'
    rw [mem_standards] at hS hS'
    exact hS ⟨hS'.1, by have := hS'.2.1; omega, hS'.2.2⟩
  · intro h B hB
    rw [key B hB, h]
    exact sum_const_zero

end Coefficients

section Initial

variable {V U a : Finset α} {t : ℕ}

/-- Small standard sets inside `U ∪ a` do not depend on the other points. -/
theorem standards_initial (hUV : U ⊆ V) (ha : a ⊆ V) (hU : ∀ x ∈ U, ∀ y ∈ V, y ∉ U → x < y)
    (hc : 2 * t ≤ U.card) {S : Finset α} (hS : S ⊆ U ∪ a) :
    S ∈ standards (U ∪ a) t ↔ S ∈ standards V t := by
  have hW : U ∪ a ⊆ V := union_subset hUV ha
  rw [mem_standards, mem_standards]
  refine ⟨fun ⟨_, h, h'⟩ => ⟨hS.trans hW, h, fun s hs => (h' s hs).trans
    (card_le_card (filter_subset_filter _ hW))⟩, fun ⟨_, h, h'⟩ => ⟨hS, h, fun s hs => ?_⟩⟩
  by_cases hsU : s ∈ U
  · refine (h' s hs).trans (card_le_card fun x hx => ?_)
    obtain ⟨hxV, hxs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_union_left _ ?_, hxs⟩
    by_contra hxU
    exact absurd (hU s hsU x hxV hxU) (not_lt.mpr hxs)
  · have h₁ : U ⊆ (U ∪ a).filter (· ≤ s) := fun x hx =>
      mem_filter.mpr ⟨mem_union_left _ hx, (hU x hx s (hW (hS hs)) hsU).le⟩
    have h₂ := card_le_card h₁
    have h₃ := card_le_card (filter_subset (· ≤ s) S)
    omega

end Initial

/-- The part of the coefficients killed by the weights. -/
def torsionPart [DecidableEq G] (t q : ℕ) (θ : Finset α → G) (S : Finset α) : G :=
  if weigh t q θ S = 0 then θ S else 0

/-- **Repair.** For every function `u` on the `t`-subsets of `V` there is a function `ζ` with
zero block sums such that `ζ a = u a` as soon as no block inside `U ∪ a` has a nonzero sum. -/
theorem exists_repair {V U : Finset α} {t q : ℕ} (htq : t < q) (hUV : U ⊆ V)
    (hU : ∀ x ∈ U, ∀ y ∈ V, y ∉ U → x < y) (hc : q + t ≤ U.card) (u : Finset α → G) :
    ∃ ζ : Finset α → G, (∀ B ∈ V.powersetCard q, blockSum t ζ B = 0) ∧
      ∀ a ∈ V.powersetCard t, (∀ B ∈ (U ∪ a).powersetCard q, blockSum t u B = 0) →
        ζ a = u a := by
  classical
  have hVc := card_le_card hUV
  have hmin : min t (V.card - t) = t := by omega
  obtain ⟨θ, hθ, hu⟩ := (basis V t (by omega)).1 u
  rw [hmin] at hθ
  refine ⟨spread (torsionPart t q θ), ?_, fun a ha hz => ?_⟩
  · refine (zero_sums_iff htq (by omega) (θ := torsionPart t q θ) (fun S hS => ?_)
      fun _ _ => rfl).mpr ?_
    · rw [torsionPart, hθ S hS, ite_self]
    · funext S
      by_cases h : weigh t q θ S = 0
      · rw [weigh, torsionPart, if_pos h]
        exact h
      · rw [weigh, torsionPart, if_neg h, smul_zero]
        rfl
  · obtain ⟨haV, hat⟩ := mem_powersetCard.mp ha
    have hW : U ∪ a ⊆ V := union_subset hUV haV
    have hWc := card_le_card (subset_union_left : U ⊆ U ∪ a)
    let η : Finset α → G := fun S => if S ⊆ U ∪ a then θ S else 0
    have hη : ∀ S, S ∉ standards (U ∪ a) t → η S = 0 := fun S hS => by
      by_cases h : S ⊆ U ∪ a
      · simp only [η, if_pos h]
        exact hθ S fun h' => hS ((standards_initial hUV haV hU (by omega) h).mpr h')
      · simp only [η, if_neg h]
    have hηu : ∀ c ∈ (U ∪ a).powersetCard t, spread η c = u c := fun c hc => by
      rw [← hu c (powersetCard_mono hW hc)]
      exact sum_congr rfl fun S hS =>
        if_pos ((mem_powerset.mp hS).trans (mem_powersetCard.mp hc).1)
    have h₀ := (zero_sums_iff htq (by omega) hη hηu).mp hz
    rw [← hu a ha]
    refine sum_congr rfl fun S hS => if_pos ?_
    have h₁ := congrFun h₀ S
    have h₂ : S ⊆ U ∪ a := (mem_powerset.mp hS).trans subset_union_right
    simpa only [weigh, η, if_pos h₂, Pi.zero_apply] using h₁

end DesignCount
