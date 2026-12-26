module

public import Mathlib

/-!
# Perfect matchings of a dense host graph: switchings

`pm G A` is the set of perfect matchings of the graph induced by `G` on `A`, written as involutions of the whole vertex
type which fix every vertex outside `A`.
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Perfect matchings of `G` induced on `A`. -/
def pm (A : Finset V) : Finset (Perm V) :=
  univ.filter fun σ => (∀ v, σ (σ v) = v) ∧ (∀ v ∉ A, σ v = v) ∧ ∀ v ∈ A, G.Adj v (σ v)

/-- Perfect matchings containing the edge `uv`. -/
def pmE (A : Finset V) (u v : V) : Finset (Perm V) := (pm G A).filter fun σ => σ u = v

/-- Neighbours of `a` in `A`. -/
def nbr (A : Finset V) (a : V) : Finset V := A.filter (G.Adj a)

/-- Non-neighbours of `a` in `A`, other than `a`. -/
def miss (A : Finset V) (a : V) : Finset V := A.filter fun b => b ≠ a ∧ ¬G.Adj a b

variable {G} {A : Finset V} {σ : Perm V} {u v w x : V}

theorem mem_pm : σ ∈ pm G A ↔ (∀ v, σ (σ v) = v) ∧ (∀ v ∉ A, σ v = v) ∧ ∀ v ∈ A, G.Adj v (σ v) := by
  simp [pm]

theorem pm_apply_mem (h : σ ∈ pm G A) (hv : v ∈ A) : σ v ∈ A := by
  obtain ⟨h1, h2, h3⟩ := mem_pm.1 h
  by_contra hn
  have e : σ v = v := (h2 _ hn).symm.trans (h1 v)
  rw [e] at hn; exact hn hv

theorem nbr_card_add_miss (ha : u ∈ A) : (nbr G A u).card + (miss G A u).card + 1 = A.card := by
  have e : miss G A u = (A.erase u).filter fun b => ¬G.Adj u b := by
    ext b; simp [miss, and_assoc, and_left_comm]
  have e' : nbr G A u = (A.erase u).filter fun b => G.Adj u b := by
    ext b
    simp only [nbr, mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [e, e', card_filter_add_card_filter_not, card_erase_add_one ha]

/-! ## Removing an edge -/

theorem card_pmE (hu : u ∈ A) (hv : v ∈ A) (h : G.Adj u v) : (pmE G A u v).card = (pm G (A \ {u, v})).card := by
  have huv : u ≠ v := h.ne
  refine card_nbij' (fun σ => swap u v * σ) (fun τ => swap u v * τ) (fun σ hσ => ?_) (fun τ hτ => ?_)
    (fun σ _ => swap_mul_self_mul _ _ _) (fun τ _ => swap_mul_self_mul _ _ _)
  · obtain ⟨hp, hs⟩ := mem_filter.1 hσ
    obtain ⟨h1, h2, h3⟩ := mem_pm.1 hp
    have hsv : σ v = u := by rw [← hs, h1]
    have fu : (swap u v * σ) u = u := by rw [Perm.mul_apply, hs, swap_apply_right]
    have fv : (swap u v * σ) v = v := by rw [Perm.mul_apply, hsv, swap_apply_left]
    have fo : ∀ z, z ≠ u → z ≠ v → (swap u v * σ) z = σ z ∧ σ z ≠ u ∧ σ z ≠ v := by
      intro z zu zv
      have a : σ z ≠ u := fun e => zv (by rw [← h1 z, e, hs])
      have b : σ z ≠ v := fun e => zu (by rw [← h1 z, e, hsv])
      exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b], a, b⟩
    refine mem_pm.2 ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · by_cases zu : z = u
      · rw [zu, fu, fu]
      by_cases zv : z = v
      · rw [zv, fv, fv]
      obtain ⟨e, a, b⟩ := fo z zu zv
      rw [e, (fo _ a b).1, h1]
    · by_cases zu : z = u
      · rw [zu, fu]
      by_cases zv : z = v
      · rw [zv, fv]
      rw [(fo z zu zv).1]
      exact h2 z fun hzA => hz (mem_sdiff.2 ⟨hzA, by simp [zu, zv]⟩)
    · obtain ⟨hzA, hz2⟩ := mem_sdiff.1 hz
      rw [mem_insert, mem_singleton, not_or] at hz2
      rw [(fo z hz2.1 hz2.2).1]
      exact h3 z hzA
  · obtain ⟨h1, h2, h3⟩ := mem_pm.1 hτ
    have tu : τ u = u := h2 u (by simp)
    have tv : τ v = v := h2 v (by simp)
    have fu : (swap u v * τ) u = v := by rw [Perm.mul_apply, tu, swap_apply_left]
    have fv : (swap u v * τ) v = u := by rw [Perm.mul_apply, tv, swap_apply_right]
    have fo : ∀ z, z ≠ u → z ≠ v → (swap u v * τ) z = τ z ∧ τ z ≠ u ∧ τ z ≠ v := by
      intro z zu zv
      have a : τ z ≠ u := fun e => zu (by rw [← h1 z, e, tu])
      have b : τ z ≠ v := fun e => zv (by rw [← h1 z, e, tv])
      exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne a b], a, b⟩
    refine mem_filter.2 ⟨mem_pm.2 ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, fu⟩
    · by_cases zu : z = u
      · rw [zu, fu, fv]
      by_cases zv : z = v
      · rw [zv, fv, fu]
      obtain ⟨e, a, b⟩ := fo z zu zv
      rw [e, (fo _ a b).1, h1]
    · have zu : z ≠ u := fun e => hz (e ▸ hu)
      have zv : z ≠ v := fun e => hz (e ▸ hv)
      rw [(fo z zu zv).1]
      exact h2 z fun hm => hz (mem_sdiff.1 hm).1
    · by_cases zu : z = u
      · rw [zu, fu]; exact h
      by_cases zv : z = v
      · rw [zv, fv]; exact h.symm
      rw [(fo z zu zv).1]
      exact h3 z (mem_sdiff.2 ⟨hz, by simp [zu, zv]⟩)

/-! ## Conjugating by a transposition -/

/-- `swap a b * σ * swap a b`: the matching in which `a` and `b` have exchanged their partners. -/
def cj (a b : V) (σ : Perm V) : Perm V := swap a b * σ * swap a b

theorem cj_apply (a b z : V) : cj a b σ z = swap a b (σ (swap a b z)) := rfl

theorem cj_cj (a b : V) (σ : Perm V) : cj a b (cj a b σ) = σ := by
  unfold cj
  simp only [mul_assoc, swap_mul_self, mul_one, swap_mul_self_mul]

theorem cj_invol (a b : V) (h : ∀ z, σ (σ z) = z) (z : V) : cj a b σ (cj a b σ z) = z := by
  rw [cj_apply, cj_apply, swap_apply_self, h, swap_apply_self]

/-! ## Existence -/

/-- A graph with few missing edges has a perfect matching. -/
theorem pm_nonempty {d : ℕ} (hA : Even A.card) (hd : ∀ a ∈ A, (miss G A a).card ≤ d)
    (h3 : 3 * d + 1 < A.card) : (pm G A).Nonempty := by
  classical
  let P : Finset (Perm V) := univ.filter fun σ =>
    (∀ v, σ (σ v) = v) ∧ (∀ v ∉ A, σ v = v) ∧ ∀ v, σ v ≠ v → G.Adj v (σ v)
  have hP : P.Nonempty := ⟨1, by simp [P]⟩
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image P (fun σ => σ.support.card) hP
  obtain ⟨-, h1, h2, h4⟩ := mem_filter.1 hσ
  have hsub : σ.support ⊆ A := fun z hz => by
    by_contra hn
    exact Perm.mem_support.1 hz (h2 z hn)
  by_cases hfull : σ.support = A
  · exact ⟨σ, mem_pm.2 ⟨h1, h2, fun z hz => h4 z (Perm.mem_support.1 (hfull ▸ hz))⟩⟩
  exfalso
  have hev : Even σ.support.card := by
    rw [even_iff_two_dvd]
    refine Perm.two_dvd_card_support (Perm.ext fun z => ?_)
    rw [pow_two, Perm.mul_apply, h1, Perm.one_apply]
  have h2card : 1 < (A \ σ.support).card := by
    have hlt : σ.support.card < A.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hfull⟩)
    rw [card_sdiff_of_subset hsub]
    obtain ⟨p, hp⟩ := hA
    obtain ⟨q, hq⟩ := hev
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h2card
  obtain ⟨huA, hus⟩ := mem_sdiff.1 hu
  obtain ⟨hvA, hvs⟩ := mem_sdiff.1 hv
  have su : σ u = u := Perm.notMem_support.1 hus
  have sv : σ v = v := Perm.notMem_support.1 hvs
  have ne_of : ∀ z, z ≠ u → z ≠ v → σ z ≠ u ∧ σ z ≠ v := fun z zu zv =>
    ⟨fun e => zu (by rw [← h1 z, e, su]), fun e => zv (by rw [← h1 z, e, sv])⟩
  -- adding the edge `ab` between two free vertices gives a bigger partial matching
  have extend : ∀ a b : V, a ∈ A → b ∈ A → σ a = a → σ b = b → G.Adj a b → False := by
    intro a b ha hb sa sb hab
    have fa : (swap a b * σ) a = b := by rw [Perm.mul_apply, sa, swap_apply_left]
    have fb : (swap a b * σ) b = a := by rw [Perm.mul_apply, sb, swap_apply_right]
    have fo : ∀ z, z ≠ a → z ≠ b → (swap a b * σ) z = σ z ∧ σ z ≠ a ∧ σ z ≠ b := by
      intro z za zb
      have p : σ z ≠ a := fun e => za (by rw [← h1 z, e, sa])
      have q : σ z ≠ b := fun e => zb (by rw [← h1 z, e, sb])
      exact ⟨by rw [Perm.mul_apply, swap_apply_of_ne_of_ne p q], p, q⟩
    have hmem : swap a b * σ ∈ P := by
      refine mem_filter.2 ⟨mem_univ _, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
      · by_cases za : z = a
        · rw [za, fa, fb]
        by_cases zb : z = b
        · rw [zb, fb, fa]
        obtain ⟨e, p, q⟩ := fo z za zb
        rw [e, (fo _ p q).1, h1]
      · have za : z ≠ a := fun e => hz (e ▸ ha)
        have zb : z ≠ b := fun e => hz (e ▸ hb)
        rw [(fo z za zb).1, h2 z hz]
      · by_cases za : z = a
        · rw [za, fa]; exact hab
        by_cases zb : z = b
        · rw [zb, fb]; exact hab.symm
        rw [(fo z za zb).1] at hz ⊢
        exact h4 z hz
    have hbig : σ.support ⊂ (swap a b * σ).support := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun e => ?_⟩
      · have za : z ≠ a := fun e => Perm.mem_support.1 hz (e ▸ sa)
        have zb : z ≠ b := fun e => Perm.mem_support.1 hz (e ▸ sb)
        rw [Perm.mem_support, (fo z za zb).1]
        exact Perm.mem_support.1 hz
      · have : a ∈ (swap a b * σ).support := by rw [Perm.mem_support, fa]; exact hab.ne'
        exact Perm.mem_support.1 (e ▸ this) sa
    exact absurd (hmax _ hmem) (not_le.2 (card_lt_card hbig))
  have nadj : ¬G.Adj u v := fun h => extend u v huA hvA su sv h
  -- otherwise augment along a matched edge
  have hfree : ∀ z ∈ A \ σ.support, z ≠ u → z ∈ miss G A u := by
    intro z hz zu
    obtain ⟨hzA, hzs⟩ := mem_sdiff.1 hz
    exact mem_filter.2 ⟨hzA, zu, fun h => extend u z huA hzA su (Perm.notMem_support.1 hzs) h⟩
  have hgood : (σ.support.filter fun z => G.Adj u z ∧ G.Adj v (σ z)).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hnone
    have hc : A.erase u ⊆ miss G A u ∪ (miss G A v).image σ := by
      intro z hz
      obtain ⟨zu, hzA⟩ := mem_erase.1 hz
      rw [mem_union]
      by_cases hzs : z ∈ σ.support
      · have := hnone hzs
        by_cases ha : G.Adj u z
        · refine Or.inr (mem_image.2 ⟨σ z, mem_filter.2 ⟨?_, ?_, fun h => this ⟨ha, h⟩⟩, h1 z⟩)
          · exact hsub (Perm.apply_mem_support.2 hzs)
          · exact fun e => Perm.mem_support.1 (Perm.apply_mem_support.2 hzs) (e ▸ sv)
        · exact Or.inl (mem_filter.2 ⟨hzA, zu, ha⟩)
      · exact Or.inl (hfree z (mem_sdiff.2 ⟨hzA, hzs⟩) zu)
    have := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    rw [card_erase_of_mem huA] at this
    have := hd u huA
    have := hd v hvA
    have : miss G A u ∪ (miss G A v).image σ ⊆ A := by
      refine union_subset (filter_subset _ _) fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      have hyA : y ∈ A := (mem_filter.1 hy).1
      by_cases hys : y ∈ σ.support
      · exact hsub (Perm.apply_mem_support.2 hys)
      · rwa [Perm.notMem_support.1 hys]
    omega
  obtain ⟨z, hz⟩ := hgood
  obtain ⟨hzs, huz, hvz⟩ := mem_filter.1 hz
  have zu : z ≠ u := fun e => hus (e ▸ hzs)
  have zv : z ≠ v := fun e => hvs (e ▸ hzs)
  have zA : z ∈ A := hsub hzs
  have yA : σ z ∈ A := hsub (Perm.apply_mem_support.2 hzs)
  obtain ⟨yu, yv⟩ := ne_of z zu zv
  have yz : σ z ≠ z := Perm.mem_support.1 hzs
  have mu : (swap u v * σ) u = v := by rw [Perm.mul_apply, su, swap_apply_left]
  have mv : (swap u v * σ) v = u := by rw [Perm.mul_apply, sv, swap_apply_right]
  have mo : ∀ t, t ≠ u → t ≠ v → (swap u v * σ) t = σ t := fun t tu tv => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of t tu tv).1 (ne_of t tu tv).2]
  have minv : ∀ t, (swap u v * σ) ((swap u v * σ) t) = t := by
    intro t
    by_cases tu : t = u
    · rw [tu, mu, mv]
    by_cases tv : t = v
    · rw [tv, mv, mu]
    rw [mo t tu tv, mo _ (ne_of t tu tv).1 (ne_of t tu tv).2, h1]
  set τ := cj v z (swap u v * σ) with hτ
  have c1 : τ u = z := by
    rw [hτ, cj_apply, swap_apply_of_ne_of_ne huv zu.symm, mu, swap_apply_left]
  have c2 : τ z = u := by
    rw [hτ, cj_apply, swap_apply_right, mv, swap_apply_of_ne_of_ne huv zu.symm]
  have c3 : τ v = σ z := by
    rw [hτ, cj_apply, swap_apply_left, mo z zu zv, swap_apply_of_ne_of_ne yv yz]
  have c4 : τ (σ z) = v := by
    rw [hτ, cj_apply, swap_apply_of_ne_of_ne yv yz, mo _ yu yv, h1, swap_apply_right]
  have c5 : ∀ t, t ≠ u → t ≠ v → t ≠ z → t ≠ σ z → τ t = σ t := by
    intro t tu tv tz ty
    have a : σ t ≠ v := (ne_of t tu tv).2
    have b : σ t ≠ z := fun e => ty (by rw [← e, h1])
    rw [hτ, cj_apply, swap_apply_of_ne_of_ne tv tz, mo t tu tv, swap_apply_of_ne_of_ne a b]
  have hmem : τ ∈ P := by
    refine mem_filter.2 ⟨mem_univ _, cj_invol _ _ minv, fun t ht => ?_, fun t ht => ?_⟩
    · have tu : t ≠ u := fun e => ht (e ▸ huA)
      have tv : t ≠ v := fun e => ht (e ▸ hvA)
      have tz : t ≠ z := fun e => ht (e ▸ zA)
      have ty : t ≠ σ z := fun e => ht (e ▸ yA)
      rw [c5 t tu tv tz ty, h2 t ht]
    · by_cases tu : t = u
      · rw [tu, c1]; exact huz
      by_cases tz : t = z
      · rw [tz, c2]; exact huz.symm
      by_cases tv : t = v
      · rw [tv, c3]; exact hvz
      by_cases ty : t = σ z
      · rw [ty, c4]; exact hvz.symm
      rw [c5 t tu tv tz ty] at ht ⊢
      exact h4 t ht
  have hbig : σ.support ⊂ τ.support := by
    have hu' : u ∈ τ.support := by rw [Perm.mem_support, c1]; exact zu
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun e => hus (e ▸ hu')⟩
    have tu : t ≠ u := fun e => hus (e ▸ ht)
    have tv : t ≠ v := fun e => hvs (e ▸ ht)
    rw [Perm.mem_support]
    by_cases tz : t = z
    · rw [tz, c2]; exact zu.symm
    by_cases ty : t = σ z
    · rw [ty, c4]; exact yv.symm
    rw [c5 t tu tv tz ty]
    exact Perm.mem_support.1 ht
  exact absurd (hmax _ hmem) (not_le.2 (card_lt_card hbig))

end Schedules
