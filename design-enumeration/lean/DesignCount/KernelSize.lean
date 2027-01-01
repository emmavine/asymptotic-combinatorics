module

public import DesignCount.Skeleton

@[expose] public section

/-!
# The number of peaks

The functions on `t`-sets with values in the group of `h`-th roots of unity, written additively as
`ZMod h`, whose sums over all blocks vanish are as many as `kernelSize` says. Here `h` is any
positive common multiple of the numbers `C(q-i, t-i)`.
-/

namespace DesignCount

open Finset

variable {n t q h : ℕ}

theorem card_torsion {m : ℕ} [NeZero h] (hm : m ∣ h) :
    Fintype.card {x : ZMod h // m • x = 0} = m := by
  have h₁ := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod h) m
  rw [Nat.card_zmod, Nat.gcd_eq_right hm] at h₁
  have h₂ : Nat.card {x : ZMod h // m • x = 0} = Nat.card (nsmulAddMonoidHom (α := ZMod h) m).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [AddMonoidHom.mem_ker])
  rw [← Nat.card_eq_fintype_card, h₂, h₁]

/-- The functions with zero block sums. -/
abbrev Peaks (t q n h : ℕ) : Type :=
  {ζ : Blocks t n → ZMod h // ∀ B : Blocks q n, (∑ a, if a.1 ⊆ B.1 then ζ a else 0) = 0}

theorem blockSum_blocks {G : Type*} [AddCommGroup G] (u : Finset (Fin n) → G) (B : Blocks q n) :
    blockSum t u B.1 = ∑ a : Blocks t n, if a.1 ⊆ B.1 then u a.1 else 0 := by
  rw [← sum_subtype (univ.powersetCard t) (fun a => by simp [mem_powersetCard])
    (fun a => if a ⊆ B.1 then u a else 0), ← sum_filter, blockSum]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp [mem_powersetCard, and_comm]

/-- **The number of peaks.** -/
theorem card_peaks (htq : t < q) (hn : 2 * q ≤ n) [NeZero h]
    (hh : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    Fintype.card (Peaks t q n h) =
      ∏ i ∈ range (t + 1), (q - i).choose (t - i) ^ mult n i := by
  classical
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have hmin : min t ((univ : Finset (Fin n)).card - t) = t := by rw [hc]; omega
  obtain ⟨hs, hi⟩ := basis (G := ZMod h) (univ : Finset (Fin n)) t (by omega)
  rw [Spans, hmin] at hs
  rw [Independent, hmin] at hi
  let V := standards (univ : Finset (Fin n)) t
  let X : V → Type := fun S =>
    {x : ZMod h // (q - S.1.card).choose (t - S.1.card) • x = 0}
  let ext : ((S : V) → X S) → Finset (Fin n) → ZMod h := fun θ S =>
    if hS : S ∈ V then (θ ⟨S, hS⟩).1 else 0
  have ext_off : ∀ θ S, S ∉ V → ext θ S = 0 := fun θ S hS => dif_neg hS
  have iff₀ : ∀ θ : Finset (Fin n) → ZMod h, (∀ S, S ∉ V → θ S = 0) →
      ((∀ B : Blocks q n, (∑ a : Blocks t n, if a.1 ⊆ B.1 then spread θ a.1 else 0) = 0) ↔
        weigh t q θ = 0) := fun θ hθ => by
    rw [← zero_sums_iff htq (by omega) hθ fun _ _ => rfl]
    exact ⟨fun h B hB => by
        rw [blockSum_blocks (spread θ) ⟨B, (mem_powersetCard.mp hB).2⟩]
        exact h ⟨B, (mem_powersetCard.mp hB).2⟩,
      fun h B => by
        rw [← blockSum_blocks]
        exact h B.1 (mem_powersetCard.mpr ⟨subset_univ _, B.2⟩)⟩
  let Φ : ((S : V) → X S) → Peaks t q n h := fun θ =>
    ⟨fun a => spread (ext θ) a.1, (iff₀ _ (ext_off θ)).mpr (funext fun S => by
      by_cases hS : S ∈ V
      · simp only [weigh, ext, dif_pos hS]
        exact (θ ⟨S, hS⟩).2
      · rw [weigh, ext_off θ S hS, smul_zero]; rfl)⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · intro θ θ' hθ
      have h₀ := hi (fun S => ext θ S - ext θ' S)
        (fun S hS => by rw [ext_off θ S hS, ext_off θ' S hS, sub_zero]) fun R hR => by
          have := congrFun (congrArg Subtype.val hθ) ⟨R, (mem_powersetCard.mp hR).2⟩
          simp only [Φ, spread] at this ⊢
          rw [sum_sub_distrib, this, sub_self]
      funext S
      have h₁ := congrFun h₀ S.1
      simp only [ext, V, dif_pos S.2, Pi.zero_apply, sub_eq_zero] at h₁
      exact Subtype.ext h₁
    · rintro ⟨ζ, hζ⟩
      obtain ⟨θ, hθ, hu⟩ := hs fun R => if hR : R.card = t then ζ ⟨R, hR⟩ else 0
      have hu' : ∀ a : Blocks t n, spread θ a.1 = ζ a := fun a => by
        rw [hu a.1 (mem_powersetCard.mpr ⟨subset_univ _, a.2⟩), dif_pos a.2]
      have hw := (iff₀ θ hθ).mp fun B => by
        simp only [hu']
        exact hζ B
      have hw' : ∀ S : V, (q - S.1.card).choose (t - S.1.card) • θ S.1 = 0 := fun S =>
        congrFun hw S.1
      refine ⟨fun S => ⟨θ S.1, hw' S⟩, Subtype.ext (funext fun a => ?_)⟩
      refine Eq.trans ?_ (hu' a)
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ V
      · simp only [ext, dif_pos hS]
      · simp only [ext, dif_neg hS]
        exact (hθ S hS).symm
  rw [← Fintype.card_of_bijective hbij, Fintype.card_pi]
  have hX : ∀ S : V, Fintype.card (X S) = (q - S.1.card).choose (t - S.1.card) := fun S =>
    card_torsion (hh _ (mem_standards.mp S.2).2.1)
  rw [prod_congr rfl fun S _ => hX S,
    prod_coe_sort V fun S => (q - S.card).choose (t - S.card),
    ← prod_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card) (t := range (t + 1))
      fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_standards.mp hS).2.1)]
  refine prod_congr rfl fun i hi => ?_
  rw [prod_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], prod_const,
    card_standards_size (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi))]

theorem card_peaks_real (htq : t < q) (hn : 2 * q ≤ n) [NeZero h]
    (hh : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    (Fintype.card (Peaks t q n h) : ℝ) = kernelSize t q n := by
  rw [card_peaks htq hn hh, kernelSize]
  push_cast
  rfl

end DesignCount
