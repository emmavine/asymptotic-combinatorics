module

public import Mathlib

@[expose] public section

/-!
# A basis of the functions on `k`-subsets

Let `V` be a finite set of points in a linear order. A set `S ⊆ V` is standard if every
initial part of `V` ending at a point of `S` has at least twice as many points as its
trace on `S`. Every function on the `k`-subsets of `V`, with values in any commutative
group, is in a unique way `R ↦ ∑_{S ⊆ R} θ S` with `θ` supported on the standard sets
of size at most `min k (|V| - k)`. For integer functions this is a theorem of Bier.
-/

namespace DesignCount

open Finset

variable {α : Type*} [LinearOrder α] {G : Type*} [AddCommGroup G]

/-- Standard sets, by ranks in `V`. -/
def Standard (V S : Finset α) : Prop :=
  ∀ s ∈ S, 2 * (S.filter (· ≤ s)).card ≤ (V.filter (· ≤ s)).card

instance (V S : Finset α) : Decidable (Standard V S) :=
  inferInstanceAs (Decidable (∀ s ∈ S, _))

/-- The standard subsets of `V` with at most `j` elements. -/
def standards (V : Finset α) (j : ℕ) : Finset (Finset α) :=
  V.powerset.filter fun S => S.card ≤ j ∧ Standard V S

theorem mem_standards {V S : Finset α} {j : ℕ} :
    S ∈ standards V j ↔ S ⊆ V ∧ S.card ≤ j ∧ Standard V S := by
  simp [standards]

theorem Standard.subset {V S T : Finset α} (h : Standard V S) (hT : T ⊆ S) : Standard V T := by
  intro s hs
  have := h s (hT hs)
  have h' : (T.filter (· ≤ s)).card ≤ (S.filter (· ≤ s)).card :=
    card_le_card (filter_subset_filter _ hT)
  omega

theorem standards_down {V S T : Finset α} {j : ℕ} (h : S ∈ standards V j) (hT : T ⊆ S) :
    T ∈ standards V j := by
  rw [mem_standards] at h ⊢
  exact ⟨hT.trans h.1, (card_le_card hT).trans h.2.1, h.2.2.subset hT⟩

theorem Standard.card_le {V S : Finset α} (h : Standard V S) : 2 * S.card ≤ V.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have h₁ := h _ (S.max'_mem hS)
    rw [filter_true_of_mem fun x hx => S.le_max' x hx] at h₁
    exact h₁.trans (card_le_card (filter_subset _ _))

section Top

variable {V S : Finset α} {m : α}

theorem standard_insert_left (hm : ∀ x ∈ V, x < m) (hS : S ⊆ V) :
    Standard (insert m V) S ↔ Standard V S := by
  refine forall₂_congr fun s hs => ?_
  rw [filter_insert, if_neg (not_le.mpr (hm s (hS hs)))]

theorem standard_insert_both (hm : ∀ x ∈ V, x < m) (hS : S ⊆ V) :
    Standard (insert m V) (insert m S) ↔ Standard V S ∧ 2 * (S.card + 1) ≤ V.card + 1 := by
  have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
  have hmS : m ∉ S := fun h => hmV (hS h)
  have key : ∀ s ∈ S, (insert m S).filter (· ≤ s) = S.filter (· ≤ s) := fun s hs => by
    rw [filter_insert, if_neg (not_le.mpr (hm s (hS hs)))]
  have top : (insert m S).filter (· ≤ m) = insert m S :=
    filter_true_of_mem fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hm x (hS hx)).le
  have topV : (insert m V).filter (· ≤ m) = insert m V :=
    filter_true_of_mem fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hm x hx).le
  constructor
  · intro h
    refine ⟨fun s hs => ?_, ?_⟩
    · have := h s (mem_insert_of_mem hs)
      rwa [key s hs, filter_insert, if_neg (not_le.mpr (hm s (hS hs)))] at this
    · have := h m (mem_insert_self _ _)
      rwa [top, topV, card_insert_of_notMem hmS, card_insert_of_notMem hmV] at this
  · rintro ⟨h, h'⟩ s hs
    rcases mem_insert.mp hs with rfl | hs
    · rwa [top, topV, card_insert_of_notMem hmS, card_insert_of_notMem hmV]
    · rw [key s hs, filter_insert, if_neg (not_le.mpr (hm s (hS hs)))]
      exact h s hs

end Top

/-- The sum of `θ` over the subsets of `R`. -/
def spread (θ : Finset α → G) (R : Finset α) : G := ∑ S ∈ R.powerset, θ S

theorem spread_insert {θ : Finset α → G} {R : Finset α} {m : α} (hm : m ∉ R) :
    spread θ (insert m R) = spread θ R + spread (fun S => θ (insert m S)) R :=
  sum_powerset_insert hm θ

/-- Representation on the `k`-subsets of `V`. -/
def Spans (G : Type*) [AddCommGroup G] (V : Finset α) (k : ℕ) : Prop :=
  ∀ f : Finset α → G, ∃ θ : Finset α → G,
    (∀ S, S ∉ standards V (min k (V.card - k)) → θ S = 0) ∧
      ∀ R ∈ V.powersetCard k, spread θ R = f R

/-- Uniqueness of the representation. -/
def Independent (G : Type*) [AddCommGroup G] (V : Finset α) (k : ℕ) : Prop :=
  ∀ θ : Finset α → G, (∀ S, S ∉ standards V (min k (V.card - k)) → θ S = 0) →
    (∀ R ∈ V.powersetCard k, spread θ R = 0) → θ = 0

section Step

variable {V : Finset α} {m : α} {k : ℕ}

theorem standards_insert_left (hm : ∀ x ∈ V, x < m) (hk : 2 * (k + 1) ≤ V.card + 1)
    {S : Finset α} (hS : S ⊆ V) :
    S ∈ standards (insert m V) (min (k + 1) ((insert m V).card - (k + 1))) ↔
      S ∈ standards V (min (k + 1) (V.card - (k + 1))) := by
  have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
  rw [mem_standards, mem_standards, standard_insert_left hm hS, card_insert_of_notMem hmV]
  constructor
  · rintro ⟨-, h, h'⟩
    have := h'.card_le
    exact ⟨hS, by omega, h'⟩
  · rintro ⟨-, h, h'⟩
    exact ⟨hS.trans (subset_insert _ _), by omega, h'⟩

theorem standards_insert_both (hm : ∀ x ∈ V, x < m) (hk : 2 * (k + 1) ≤ V.card + 1)
    {S : Finset α} (hS : S ⊆ V) :
    insert m S ∈ standards (insert m V) (min (k + 1) ((insert m V).card - (k + 1))) ↔
      S ∈ standards V (min k (V.card - k)) := by
  have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
  have hmS : m ∉ S := fun h => hmV (hS h)
  rw [mem_standards, mem_standards, standard_insert_both hm hS, card_insert_of_notMem hmV,
    card_insert_of_notMem hmS]
  constructor
  · rintro ⟨-, h, h', -⟩
    exact ⟨hS, by omega, h'⟩
  · rintro ⟨-, h, h'⟩
    exact ⟨insert_subset_insert _ hS, by omega, h', by omega⟩

theorem spans_step (hm : ∀ x ∈ V, x < m) (hk : 2 * (k + 1) ≤ V.card + 1)
    (h₀ : Spans G V (k + 1)) (h₁ : Spans G V k) : Spans G (insert m V) (k + 1) := by
  have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
  intro f
  obtain ⟨a, ha, ha'⟩ := h₀ f
  obtain ⟨c, hc, hc'⟩ := h₁ fun R => f (insert m R) - spread a R
  refine ⟨fun S => if m ∈ S then c (S.erase m) else a S, fun S hS => ?_, fun R hR => ?_⟩
  · by_cases h : m ∈ S
    · simp only [if_pos h]
      by_contra hne
      have h' : S.erase m ∈ standards V (min k (V.card - k)) := by
        by_contra h''
        exact hne (hc _ h'')
      have hs := (mem_standards.mp h').1
      rw [← standards_insert_both hm hk hs, insert_erase h] at h'
      exact hS h'
    · simp only [if_neg h]
      by_contra hne
      have h' : S ∈ standards V (min (k + 1) (V.card - (k + 1))) := by
        by_contra h''
        exact hne (ha _ h'')
      have hs := (mem_standards.mp h').1
      exact hS ((standards_insert_left hm hk hs).mpr h')
  · have low : ∀ Q : Finset α, m ∉ Q →
        spread (fun S => if m ∈ S then c (S.erase m) else a S) Q = spread a Q := fun Q hQ =>
      sum_congr rfl fun S hS => if_neg fun h => hQ (mem_powerset.mp hS h)
    obtain ⟨hRV, hRc⟩ := mem_powersetCard.mp hR
    by_cases h : m ∈ R
    · have hsub : R.erase m ⊆ V := by
        intro x hx
        rcases mem_insert.mp (hRV (mem_of_mem_erase hx)) with rfl | hx'
        · exact absurd hx (notMem_erase _ _)
        · exact hx'
      have hcard : (R.erase m).card = k := by rw [card_erase_of_mem h, hRc]; rfl
      rw [← insert_erase h, spread_insert (notMem_erase _ _), low _ (notMem_erase _ _)]
      have : spread (fun S => if m ∈ insert m S then c ((insert m S).erase m)
          else a (insert m S)) (R.erase m) = spread c (R.erase m) :=
        sum_congr rfl fun S hS => by
          beta_reduce
          rw [if_pos (mem_insert_self _ _),
            erase_insert fun h' => notMem_erase m R (mem_powerset.mp hS h')]
      rw [this, hc' _ (mem_powersetCard.mpr ⟨hsub, hcard⟩)]
      abel
    · have hsub : R ⊆ V := (subset_insert_iff_of_notMem h).mp hRV
      rw [low _ h, ha' _ (mem_powersetCard.mpr ⟨hsub, hRc⟩)]

theorem independent_step (hm : ∀ x ∈ V, x < m) (hk : 2 * (k + 1) ≤ V.card + 1)
    (h₀ : Independent G V (k + 1)) (h₁ : Independent G V k) :
    Independent G (insert m V) (k + 1) := by
  have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
  intro θ hθ hz
  have out : ∀ S, ¬ S ⊆ insert m V → θ S = 0 := fun S hS =>
    hθ S fun h => hS (mem_standards.mp h).1
  have ha : (fun S => if m ∈ S then 0 else θ S) = 0 := by
    apply h₀
    · intro S hS
      by_cases h : m ∈ S
      · simp [h]
      · simp only [if_neg h]
        by_cases hs : S ⊆ V
        · exact hθ S fun h' => hS ((standards_insert_left hm hk hs).mp h')
        · exact out S fun h' => hs ((subset_insert_iff_of_notMem h).mp h')
    · intro R hR
      obtain ⟨hRV, hRc⟩ := mem_powersetCard.mp hR
      have hmR : m ∉ R := fun h => hmV (hRV h)
      rw [← hz R (mem_powersetCard.mpr ⟨hRV.trans (subset_insert _ _), hRc⟩)]
      exact sum_congr rfl fun S hS => if_neg fun h => hmR (mem_powerset.mp hS h)
  have ha' : ∀ S, m ∉ S → θ S = 0 := fun S hS => by
    have := congrFun ha S
    simpa [hS] using this
  have hc : (fun S => if m ∈ S then 0 else θ (insert m S)) = 0 := by
    apply h₁
    · intro S hS
      by_cases h : m ∈ S
      · simp [h]
      · simp only [if_neg h]
        by_cases hs : S ⊆ V
        · exact hθ _ fun h' => hS ((standards_insert_both hm hk hs).mp h')
        · refine out _ fun h' => hs fun x hx => ?_
          rcases mem_insert.mp (h' (mem_insert_of_mem hx)) with rfl | hx'
          · exact absurd hx h
          · exact hx'
    · intro R hR
      obtain ⟨hRV, hRc⟩ := mem_powersetCard.mp hR
      have hmR : m ∉ R := fun h => hmV (hRV h)
      have := hz (insert m R) (mem_powersetCard.mpr
        ⟨insert_subset_insert _ hRV, by rw [card_insert_of_notMem hmR, hRc]⟩)
      rw [spread_insert hmR, show spread θ R = 0 from
        sum_eq_zero fun S hS => ha' S fun h => hmR (mem_powerset.mp hS h), zero_add] at this
      rw [← this]
      exact sum_congr rfl fun S hS => if_neg fun h => hmR (mem_powerset.mp hS h)
  funext S
  by_cases h : m ∈ S
  · have := congrFun hc (S.erase m)
    simpa [insert_erase h] using this
  · exact ha' S h

end Step

section Complement

variable {V : Finset α} {k : ℕ}

/-- The change of coefficients under complementation. -/
def flip (V : Finset α) (θ : Finset α → G) (S : Finset α) : G :=
  (-1 : ℤ) ^ S.card • ∑ T ∈ V.powerset.filter (S ⊆ ·), θ T

theorem spread_flip {R : Finset α} (hR : R ⊆ V) (θ : Finset α → G)
    (hθ : ∀ S, ¬ S ⊆ V → θ S = 0) : spread (flip V θ) R = spread θ (V \ R) := by
  have h₁ : spread (flip V θ) R =
      ∑ T ∈ V.powerset, (∑ S ∈ (T ∩ R).powerset, (-1 : ℤ) ^ S.card) • θ T := by
    simp only [spread, flip, sum_filter, smul_sum, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    have : (T ∩ R).powerset = R.powerset.filter (· ⊆ T) := by
      ext S; simp [subset_inter_iff, and_comm]
    rw [this, sum_filter]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [h₁]
  have h₂ : (V \ R).powerset = V.powerset.filter fun T => T ∩ R = ∅ := by
    ext T; simp [subset_sdiff, disjoint_iff_inter_eq_empty]
  rw [spread, h₂, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_powerset_neg_one_pow_card]
  split_ifs <;> simp

theorem flip_support {j : ℕ} {θ : Finset α → G} (hθ : ∀ S, S ∉ standards V j → θ S = 0) :
    ∀ S, S ∉ standards V j → flip V θ S = 0 := by
  intro S hS
  rw [flip, sum_eq_zero, smul_zero]
  intro T hT
  exact hθ T fun h => hS (standards_down h (mem_filter.mp hT).2)

theorem flip_injective {θ : Finset α → G} (hθ : ∀ S, ¬ S ⊆ V → θ S = 0) (h : flip V θ = 0) :
    θ = 0 := by
  have h' : ∀ S, ∑ T ∈ V.powerset.filter (S ⊆ ·), θ T = 0 := fun S => by
    have := congrFun h S
    rw [flip, Pi.zero_apply] at this
    rcases neg_one_pow_eq_or ℤ S.card with e | e <;> simpa [e] using this
  have main : ∀ n : ℕ, ∀ S, V.card - S.card ≤ n → θ S = 0 := by
    intro n
    induction n with
    | zero =>
      intro S hS
      by_cases hs : S ⊆ V
      · have hSV : S = V := eq_of_subset_of_card_le hs (by omega)
        have := h' S
        rwa [show V.powerset.filter (S ⊆ ·) = {S} by
          ext T; simp only [mem_filter, mem_powerset, mem_singleton]
          exact ⟨fun hT => (hT.1.trans hSV.ge).antisymm hT.2, fun hT => by subst hT; exact ⟨hs, subset_rfl⟩⟩,
          sum_singleton] at this
      · exact hθ S hs
    | succ n ih =>
      intro S hS
      by_cases hs : S ⊆ V
      · have := h' S
        rw [sum_eq_single_of_mem S (by simp [hs]) fun T hT hne => ?_] at this
        · exact this
        · obtain ⟨hTV, hST⟩ := mem_filter.mp hT
          have h₁ := card_lt_card (hST.ssubset_of_ne hne.symm)
          have h₂ := card_le_card (mem_powerset.mp hTV)
          exact ih T (by omega)
      · exact hθ S hs
  exact funext fun S => main _ S le_rfl

theorem min_swap (hk : k ≤ V.card) :
    min (V.card - k) (V.card - (V.card - k)) = min k (V.card - k) := by omega

theorem spans_compl (hk : k ≤ V.card) (h : Spans G V (V.card - k)) : Spans G V k := by
  intro f
  obtain ⟨θ, hθ, hf⟩ := h fun Q => f (V \ Q)
  rw [min_swap hk] at hθ
  have out : ∀ S, ¬ S ⊆ V → θ S = 0 := fun S hS => hθ S fun h => hS (mem_standards.mp h).1
  refine ⟨flip V θ, flip_support hθ, fun R hR => ?_⟩
  obtain ⟨hRV, hRc⟩ := mem_powersetCard.mp hR
  rw [spread_flip hRV θ out, hf _ (mem_powersetCard.mpr ⟨sdiff_subset, by
    rw [card_sdiff_of_subset hRV, hRc]⟩), Finset.sdiff_sdiff_eq_self hRV]

theorem independent_compl (hk : k ≤ V.card) (h : Independent G V (V.card - k)) :
    Independent G V k := by
  intro θ hθ hz
  have out : ∀ S, ¬ S ⊆ V → θ S = 0 := fun S hS => hθ S fun h => hS (mem_standards.mp h).1
  refine flip_injective out (h _ ?_ fun Q hQ => ?_)
  · rw [min_swap hk]
    exact flip_support hθ
  · obtain ⟨hQV, hQc⟩ := mem_powersetCard.mp hQ
    rw [spread_flip hQV θ out]
    exact hz _ (mem_powersetCard.mpr ⟨sdiff_subset, by
      rw [card_sdiff_of_subset hQV, hQc]; omega⟩)

end Complement

theorem spans_zero (V : Finset α) : Spans G V 0 := by
  intro f
  refine ⟨fun S => if S = ∅ then f ∅ else 0, fun S hS => ?_, fun R hR => ?_⟩
  · refine if_neg fun h => hS ?_
    subst h
    simp [mem_standards, Standard]
  · have : R = ∅ := by simpa using hR
    subst this
    simp [spread]

theorem independent_zero (V : Finset α) : Independent G V 0 := by
  intro θ hθ hz
  funext S
  by_cases h : S = ∅
  · subst h
    simpa [spread] using hz ∅ (by simp)
  · exact hθ S fun h' => h (by simpa using (mem_standards.mp h').2.1)

/-- Existence and uniqueness for all sizes. -/
theorem basis (V : Finset α) : ∀ k ≤ V.card, Spans G V k ∧ Independent G V k := by
  induction V using Finset.induction_on_max with
  | empty =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨spans_zero _, independent_zero _⟩
  | insert m V hm ih =>
    have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
    have hc := card_insert_of_notMem hmV
    have half : ∀ k, 2 * k ≤ (insert m V).card →
        Spans G (insert m V) k ∧ Independent G (insert m V) k := by
      rintro (_ | k) hk
      · exact ⟨spans_zero _, independent_zero _⟩
      · rw [hc] at hk
        have h₀ := ih (k + 1) (by omega)
        have h₁ := ih k (by omega)
        exact ⟨spans_step hm hk h₀.1 h₁.1, independent_step hm hk h₀.2 h₁.2⟩
    intro k hk
    rcases le_total (2 * k) (insert m V).card with h | h
    · exact half k h
    · have := half ((insert m V).card - k) (by omega)
      exact ⟨spans_compl hk this.1, independent_compl hk this.2⟩

/-- There are as many standard sets as `k`-subsets. -/
theorem card_standards (V : Finset α) {k : ℕ} (hk : 2 * k ≤ V.card) :
    (standards V k).card = V.card.choose k := by
  have hmin : min k (V.card - k) = k := by omega
  obtain ⟨hs, hi⟩ := basis (G := ZMod 2) V k (by omega)
  rw [Spans, hmin] at hs
  rw [Independent, hmin] at hi
  let Φ : (standards V k → ZMod 2) → (V.powersetCard k → ZMod 2) := fun θ R =>
    spread (fun S => if h : S ∈ standards V k then θ ⟨S, h⟩ else 0) R.1
  have hbij : Function.Bijective Φ := by
    constructor
    · intro θ θ' h
      have h₀ := hi (fun S => if h : S ∈ standards V k then θ ⟨S, h⟩ - θ' ⟨S, h⟩ else 0)
        (fun S hS => dif_neg hS) fun R hR => by
          have h₁ := congrFun h ⟨R, hR⟩
          simp only [Φ, spread] at h₁ ⊢
          rw [← sub_eq_zero, ← sum_sub_distrib] at h₁
          refine Eq.trans (sum_congr rfl fun S _ => ?_) h₁
          by_cases hS : S ∈ standards V k
          · simp only [dif_pos hS]
          · simp only [dif_neg hS, sub_zero]
      funext S
      have := congrFun h₀ S.1
      simpa [sub_eq_zero] using this
    · intro f
      obtain ⟨θ, hθ, hf⟩ := hs fun R => if h : R ∈ V.powersetCard k then f ⟨R, h⟩ else 0
      refine ⟨fun S => θ S.1, funext fun R => ?_⟩
      have := hf R.1 R.2
      rw [dif_pos R.2] at this
      rw [← this]
      exact sum_congr rfl fun S _ => by
        by_cases h : S ∈ standards V k
        · simp [h]
        · simp [h, hθ S h]
  have := Fintype.card_of_bijective hbij
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_coe,
    card_powersetCard] at this
  exact Nat.pow_right_injective le_rfl this

end DesignCount
