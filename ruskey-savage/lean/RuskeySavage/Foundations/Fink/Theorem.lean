module

public import RuskeySavage.Foundations.Components
public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets
public import RuskeySavage.Foundations.Fink.Companions
public import RuskeySavage.Foundations.Fink.Crossing
public import RuskeySavage.Foundations.KnownTheorems
public import RuskeySavage.Foundations.Subcubes

@[expose] public section

/-!
# Fink's theorem on perfect matchings

Reference: J. Fink, *Perfect matchings extend to Hamilton cycles in hypercubes*, J. Combin. Theory Ser. B 97 (2007),
1074–1076. The induction is on the free directions of a subcube: a coordinate in which the ends of some pair differ gives
the cut.
-/

open SimpleGraph Finset

namespace RuskeySavage

open Pairing

namespace Fink

variable {n : ℕ}

/-- Subcube through `x` with free directions `D`. -/
def region (D : Finset (Fin n)) (x : V n) : Finset (V n) :=
  univ.filter (fun v => proj D v = proj D x)

lemma card_region (D : Finset (Fin n)) (x : V n) :
    (region D x).card = 2 ^ D.card :=
  Subcubes.card_fiber (show IsIndex D (proj D x) from fun i hi => by simp [proj, hi])

lemma mem_region {D : Finset (Fin n)} {x v : V n} :
    v ∈ region D x ↔ ∀ i ∉ D, v i = x i := by
  simp only [region, mem_filter, mem_univ, true_and, funext_iff, proj]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ D <;> simp [hi, h]

lemma center (D : Finset (Fin n)) (x : V n) : x ∈ region D x :=
  mem_region.mpr fun _ _ => rfl

lemma section_iff {D : Finset (Fin n)} {x a : V n} (ha : a ∈ region D x)
    (j : Fin n) (v : V n) : v ∈ region (D.erase j) a ↔ v ∈ region D x ∧ v j = a j := by
  rw [mem_region, mem_region]
  rw [mem_region] at ha
  constructor
  · intro h
    exact ⟨fun i hi => (h _ (fun h => hi (mem_erase.mp h).2)).trans (ha i hi),
      h _ (notMem_erase _ _)⟩
  · rintro ⟨h, he⟩ i hi
    by_cases hij : i = j
    · rwa [hij]
    have hn : i ∉ D := fun hh => hi (mem_erase.mpr ⟨hij, hh⟩)
    exact (h i hn).trans (ha i hn).symm

lemma cut {D : Finset (Fin n)} {x a b : V n} (ha : a ∈ region D x) (hb : b ∈ region D x)
    {j : Fin n} (hj : a j ≠ b j) :
    Disjoint (region (D.erase j) a) (region (D.erase j) b) ∧
    region (D.erase j) a ∪ region (D.erase j) b = region D x := by
  constructor
  · exact disjoint_left.mpr fun v h k =>
      hj (((section_iff ha j v).mp h).2.symm.trans ((section_iff hb j v).mp k).2)
  · ext v
    rw [mem_union, section_iff ha, section_iff hb, ← and_or_left]
    have : v j = a j ∨ v j = b j := by
      cases h : a j <;> cases h' : b j <;> cases h'' : v j <;> simp_all
    simp [this]

lemma edge_patch (j : Fin n) (x : V n) : Patch (Q n) (region {j} x) := by
  have hc : (region {j} x).card = 2 := by simp [card_region]
  refine ⟨by rw [hc]; exact even_two, fun P hP => ⟨P, ⟨⟨?_, hP.1.2⟩, hP.2⟩, ?_⟩⟩
  · intro e he
    obtain ⟨ht, h⟩ := hP.1.1 e he
    refine ⟨?_, h⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hne := (show (⊤ : SimpleGraph (V n)).Adj u v from ht).ne
      have hh (i : Fin n) (hi : i ≠ j) : v i = u i := by
        have hn : i ∉ ({j} : Finset (Fin n)) := by simpa
        exact (mem_region.mp (h v (Sym2.mem_mk_right _ _)) i hn).trans
          (mem_region.mp (h u (Sym2.mem_mk_left _ _)) i hn).symm
      refine adj_iff_flip.mpr ⟨j, funext fun i => ?_⟩
      by_cases hi : i = j
      · subst i
        rw [flip_apply_self]
        refine Bool.eq_not_of_ne fun he' => hne (funext fun k => ?_)
        by_cases hk : k = j
        · rwa [hk, eq_comm]
        · exact (hh k hk).symm
      rw [flip_apply_ne hi]
      exact hh i hi
  · intro u hu v hv
    obtain ⟨w, hw, hne, hw'⟩ := exists_mate hP hu
    have he : ({u,w} : Finset (V n)) = region {j} x :=
      eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hw'))
        (by rw [hc, card_pair hne])
    rw [← he, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Reachable.refl _
    · exact Components.reach_of_pair_mem (mem_union_left _ hw)

/-- **Fink's theorem** for every subcube of dimension at least one. -/
theorem patch (D : Finset (Fin n)) (hd : 1 ≤ D.card) (x : V n) :
    Patch (Q n) (region D x) := by
  induction D using Finset.strongInductionOn generalizing x with
  | _ D ih =>
    rcases hd.eq_or_lt with h | h
    · obtain ⟨j, rfl⟩ := card_eq_one.mp h.symm
      exact edge_patch j x
    refine ⟨by rw [card_region]; exact even_two.pow_of_ne_zero (by omega), fun P hP => ?_⟩
    obtain ⟨y, he, hne, hy⟩ := exists_mate hP (center D x)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hm : j ∈ D := by_contra fun hn => hj (mem_region.mp hy j hn).symm
    have hc : 1 ≤ (D.erase j).card := by rw [card_erase_of_mem hm]; omega
    obtain ⟨hdj, hu⟩ := cut (center D x) hy hj
    rw [← hu] at hP ⊢
    exact crossing hdj (ih _ (erase_ssubset hm) hc x) (ih _ (erase_ssubset hm) hc y)
      hP (center _ x) (center _ y) he

theorem cube (hn : 2 ≤ n) : IsPHGraph (Q n) := by
  have h := patch (n := n) univ (by rw [card_univ, Fintype.card_fin]; omega) (fun _ => false)
  have he : region (univ : Finset (Fin n)) (fun _ => false) = univ := by ext; simp [mem_region]
  apply to_ph (he ▸ h)
  rw [← he, card_region, card_univ, Fintype.card_fin]
  exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)

end Fink

/-- **Fink's theorem.** -/
theorem finkThm : FinkThm := fun _ h => (Fink.cube h).2

end RuskeySavage
