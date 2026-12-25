module

public import Mathlib

@[expose] public section

/-!
# Cumulants of a set function

`cum M s` is the cumulant of the "moments" `M` over the finite set `s`, defined by the pointed recursion
`M s = ∑_{i ∈ B ⊆ s} cum M B * M (s \ B)` (`cum_rec`, for every `i ∈ s`, when `M ∅ = 1`).
-/

namespace BoundedDegree.Cum

open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The blocks of `s` which contain `i`. -/
def pt (s : Finset ι) (i : ι) : Finset (Finset ι) := s.powerset.filter fun B => i ∈ B

lemma mem_pt {s B : Finset ι} {i : ι} : B ∈ pt s i ↔ B ⊆ s ∧ i ∈ B := by
  simp [pt]

noncomputable def cum (M : Finset ι → ℂ) (s : Finset ι) : ℂ :=
  if h : s.Nonempty then
    M s - ∑ B ∈ ((pt s h.choose).erase s).attach, cum M B.1 * M (s \ B.1)
  else 0
termination_by s.card
decreasing_by
  have hB := mem_erase.1 B.2
  exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(mem_pt.1 hB.2).1, hB.1⟩)

lemma cum_empty (M : Finset ι → ℂ) : cum M ∅ = 0 := by
  rw [cum]; simp

lemma cum_choose (M : Finset ι → ℂ) (s : Finset ι) (h : s.Nonempty) :
    cum M s = M s - ∑ B ∈ (pt s h.choose).erase s, cum M B * M (s \ B) := by
  rw [cum, dif_pos h, sum_attach _ fun B => cum M B * M (s \ B)]

lemma ssub_of_mem_erase {s B : Finset ι} {i : ι} (hB : B ∈ (pt s i).erase s) : B.card < s.card := by
  have h := mem_erase.1 hB
  exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(mem_pt.1 h.2).1, h.1⟩)

/-- The pointed recursion, valid for every point. -/
theorem cum_rec (M : Finset ι → ℂ) (h0 : M ∅ = 1) (s : Finset ι) :
    ∀ i ∈ s, M s = ∑ B ∈ pt s i, cum M B * M (s \ B) := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro i hi
    have hne : s.Nonempty := ⟨i, hi⟩
    -- the proper part of the sum does not depend on the point
    have key : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
        ∑ B ∈ (pt s i).erase s, cum M B * M (s \ B)
          = ∑ B ∈ ((pt s i).erase s).filter (fun B => k ∈ B), cum M B * M (s \ B)
            + ∑ p ∈ (s.powerset ×ˢ s.powerset).filter (fun p => i ∈ p.1 ∧ k ∈ p.2 ∧ Disjoint p.1 p.2),
                cum M p.1 * cum M p.2 * M ((s \ p.1) \ p.2) := by
      intro i hi k hk hik
      rw [← sum_filter_add_sum_filter_not ((pt s i).erase s) (fun B => k ∈ B)]
      congr 1
      have hstep : ∀ B ∈ ((pt s i).erase s).filter (fun B => ¬k ∈ B),
          cum M B * M (s \ B) = ∑ C ∈ pt (s \ B) k, cum M B * cum M C * M ((s \ B) \ C) := by
        intro B hB
        rw [mem_filter, mem_erase, mem_pt] at hB
        have hss : s \ B ⊂ s := sdiff_ssubset hB.1.2.1 ⟨i, hB.1.2.2⟩
        rw [ih _ hss k (mem_sdiff.2 ⟨hk, hB.2⟩), mul_sum]
        simp only [mul_assoc]
      rw [sum_congr rfl hstep, sum_sigma']
      refine sum_bij' (fun x _ => (x.1, x.2)) (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl)
      · rintro ⟨B, C⟩ h
        rw [mem_sigma, mem_filter, mem_erase, mem_pt, mem_pt] at h
        obtain ⟨⟨⟨_, hBs, hiB⟩, _⟩, hC, hkC⟩ := h
        rw [mem_filter, mem_product, mem_powerset, mem_powerset]
        exact ⟨⟨hBs, hC.trans sdiff_subset⟩, hiB, hkC,
          disjoint_of_subset_right hC disjoint_sdiff⟩
      · rintro ⟨B, C⟩ h
        rw [mem_filter, mem_product, mem_powerset, mem_powerset] at h
        obtain ⟨⟨hBs, hCs⟩, hiB, hkC, hd⟩ := h
        rw [mem_sigma, mem_filter, mem_erase, mem_pt, mem_pt]
        have hkB : k ∉ B := fun h => disjoint_left.1 hd h hkC
        refine ⟨⟨⟨?_, hBs, hiB⟩, hkB⟩, subset_sdiff.2 ⟨hCs, hd.symm⟩, hkC⟩
        rintro rfl
        exact hkB hk
    have indep : ∀ i ∈ s, ∀ k ∈ s,
        ∑ B ∈ (pt s i).erase s, cum M B * M (s \ B) = ∑ B ∈ (pt s k).erase s, cum M B * M (s \ B) := by
      intro i hi k hk
      rcases eq_or_ne i k with rfl | hik
      · rfl
      rw [key i hi k hk hik, key k hk i hi hik.symm]
      congr 1
      · refine sum_congr ?_ fun _ _ => rfl
        ext B
        simp only [mem_filter, mem_erase, mem_pt]
        tauto
      · refine sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl)
          (fun _ _ => rfl) fun p hp => ?_
        · intro p hp
          simp only [mem_filter, mem_product] at hp ⊢
          exact ⟨hp.1.symm, hp.2.2.1, hp.2.1, hp.2.2.2.symm⟩
        · intro p hp
          simp only [mem_filter, mem_product] at hp ⊢
          exact ⟨hp.1.symm, hp.2.2.1, hp.2.1, hp.2.2.2.symm⟩
        · change _ = cum M p.2 * cum M p.1 * M ((s \ p.2) \ p.1)
          rw [sdiff_sdiff_left, sdiff_sdiff_left, union_comm, mul_comm (cum M p.1)]
    have hs : s ∈ pt s i := mem_pt.2 ⟨subset_rfl, hi⟩
    rw [← add_sum_erase _ _ hs, sdiff_self, bot_eq_empty, h0, mul_one, cum_choose M s hne,
      indep _ hne.choose_spec i hi]
    ring

/-- `cum` is determined by the recursion. -/
theorem cum_unique (M K : Finset ι → ℂ) (h0 : M ∅ = 1) (s : Finset ι)
    (hK : ∀ t ⊆ s, t.Nonempty → ∃ i ∈ t, M t = ∑ B ∈ pt t i, K B * M (t \ B)) :
    s.Nonempty → K s = cum M s := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro hs
    obtain ⟨i, hi, h1⟩ := hK s subset_rfl hs
    have h2 := cum_rec M h0 s i hi
    have hmem : s ∈ pt s i := mem_pt.2 ⟨subset_rfl, hi⟩
    rw [h1, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem, sdiff_self, bot_eq_empty, h0,
      mul_one, mul_one] at h2
    have h3 : ∑ B ∈ (pt s i).erase s, K B * M (s \ B) = ∑ B ∈ (pt s i).erase s, cum M B * M (s \ B) := by
      refine sum_congr rfl fun B hB => ?_
      have hB' := mem_erase.1 hB
      have hBs := (mem_pt.1 hB'.2).1
      rw [ih B (Finset.ssubset_iff_subset_ne.2 ⟨hBs, hB'.1⟩) (fun t ht => hK t (ht.trans hBs))
        ⟨i, (mem_pt.1 hB'.2).2⟩]
    rw [h3] at h2
    exact add_right_cancel h2

/-- Transport along an embedding. -/
theorem cum_map (M : Finset κ → ℂ) (h0 : M ∅ = 1) (e : ι ↪ κ) (s : Finset ι) :
    cum (fun B => M (B.map e)) s = cum M (s.map e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [cum_empty]
  refine (cum_unique (fun B => M (B.map e)) (fun B => cum M (B.map e)) (by simpa) s
    (fun t _ ht => ?_) hs).symm
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, hi, ?_⟩
  have himg : pt (t.map e) (e i) = (pt t i).image fun B => B.map e := by
    ext C
    simp only [mem_pt, mem_image]
    constructor
    · rintro ⟨hC, hiC⟩
      obtain ⟨B, hB, rfl⟩ := subset_map_iff.1 hC
      exact ⟨B, ⟨hB, (mem_map' e).1 hiC⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hiB⟩, rfl⟩
      exact ⟨map_subset_map.2 hB, mem_map_of_mem e hiB⟩
  have h := cum_rec M h0 (t.map e) (e i) (mem_map_of_mem e hi)
  rw [himg, sum_image (fun _ _ _ _ h => map_injective e h)] at h
  rw [h]
  refine sum_congr rfl fun B _ => ?_
  congr 2
  ext x
  simp only [mem_sdiff, mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, ⟨ha, fun h => hb ⟨a, h, rfl⟩⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb', hab⟩ => hb (e.injective hab ▸ hb')⟩

lemma cum_congr {M M' : Finset ι → ℂ} (h0 : M ∅ = 1) (h0' : M' ∅ = 1) (s : Finset ι)
    (h : ∀ B ⊆ s, M B = M' B) : cum M s = cum M' s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [cum_empty]
  refine cum_unique M' (cum M) h0' s (fun t ht htn => ?_) hs
  obtain ⟨i, hi⟩ := htn
  refine ⟨i, hi, ?_⟩
  rw [← h t ht, cum_rec M h0 t i hi]
  exact sum_congr rfl fun B _ => by rw [h _ (sdiff_subset.trans ht)]

/-- A non-zero cumulant comes from a partition into blocks with non-zero moments. -/
theorem of_cum_ne_zero (M : Finset ι → ℂ) (φ : Finset ι → Prop) (hM : ∀ B, M B ≠ 0 → φ B)
    (hu : ∀ B C, Disjoint B C → φ B → φ C → φ (B ∪ C)) (s : Finset ι) : cum M s ≠ 0 → φ s := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact absurd (cum_empty M) h
    rw [cum_choose M s hs] at h
    by_cases hMs : M s = 0
    · rw [hMs, zero_sub, neg_ne_zero] at h
      obtain ⟨B, hB, hne⟩ := exists_ne_zero_of_sum_ne_zero h
      have hB' := mem_erase.1 hB
      have hBs := (mem_pt.1 hB'.2).1
      have h1 := ih B (Finset.ssubset_iff_subset_ne.2 ⟨hBs, hB'.1⟩) (left_ne_zero_of_mul hne)
      have h2 := hu B (s \ B) disjoint_sdiff h1 (hM _ (right_ne_zero_of_mul hne))
      rwa [union_sdiff_of_subset hBs] at h2
    · exact hM _ hMs

/-- If no proper decomposition contributes, the cumulant is the moment. -/
theorem cum_eq_moment (M : Finset ι → ℂ) (s : Finset ι) (hs : s.Nonempty)
    (h : ∀ B ⊆ s, B.Nonempty → B ≠ s → cum M B * M (s \ B) = 0) : cum M s = M s := by
  rw [cum_choose M s hs, sum_eq_zero, sub_zero]
  intro B hB
  have hB' := mem_erase.1 hB
  exact h B (mem_pt.1 hB'.2).1 ⟨_, (mem_pt.1 hB'.2).2⟩ hB'.1

/-- The cumulant of a factorising moment function vanishes. -/
theorem cum_eq_zero_of_factor (M : Finset ι → ℂ) (h0 : M ∅ = 1) (P : ι → Prop) [DecidablePred P]
    (s : Finset ι) (hfac : ∀ B ⊆ s, M B = M (B.filter P) * M (B.filter fun x => ¬P x))
    (h1 : (s.filter P).Nonempty) (h2 : (s.filter fun x => ¬P x).Nonempty) : cum M s = 0 := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    obtain ⟨i, hi⟩ := h1
    obtain ⟨k, hk⟩ := h2
    rw [mem_filter] at hi hk
    have hrec := cum_rec M h0 s i hi.1
    have hmem : s ∈ pt s i := mem_pt.2 ⟨subset_rfl, hi.1⟩
    rw [← add_sum_erase _ _ hmem, sdiff_self, bot_eq_empty, h0, mul_one] at hrec
    have hsum : ∑ B ∈ (pt s i).erase s, cum M B * M (s \ B)
        = ∑ B ∈ pt (s.filter P) i, cum M B * M (s \ B) := by
      symm
      refine sum_subset (fun B hB => ?_) fun B hB hB' => ?_
      · rw [mem_pt] at hB
        rw [mem_erase, mem_pt]
        refine ⟨?_, hB.1.trans (filter_subset _ _), hB.2⟩
        rintro rfl
        exact hk.2 (mem_filter.1 (hB.1 hk.1)).2
      · have hB1 := mem_erase.1 hB
        have hB2 := mem_pt.1 hB1.2
        have hmix : ¬B ⊆ s.filter P := fun h => hB' (mem_pt.2 ⟨h, hB2.2⟩)
        obtain ⟨x, hx, hxP⟩ := not_subset.1 hmix
        have hxP' : ¬P x := fun h => hxP (mem_filter.2 ⟨hB2.1 hx, h⟩)
        rw [ih B (Finset.ssubset_iff_subset_ne.2 ⟨hB2.1, hB1.1⟩) (fun C hC => hfac C (hC.trans hB2.1))
          ⟨i, mem_filter.2 ⟨hB2.2, hi.2⟩⟩ ⟨x, mem_filter.2 ⟨hx, hxP'⟩⟩, zero_mul]
    have hsum2 : ∑ B ∈ pt (s.filter P) i, cum M B * M (s \ B)
        = (∑ B ∈ pt (s.filter P) i, cum M B * M (s.filter P \ B)) * M (s.filter fun x => ¬P x) := by
      rw [sum_mul]
      refine sum_congr rfl fun B hB => ?_
      have hB1 := (mem_pt.1 hB).1
      have e1 : (s \ B).filter P = s.filter P \ B := by
        ext x; simp only [mem_filter, mem_sdiff]; tauto
      have e2 : (s \ B).filter (fun x => ¬P x) = s.filter fun x => ¬P x := by
        ext x
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          exact ⟨⟨h, fun hx => h' (mem_filter.1 (hB1 hx)).2⟩, h'⟩
      rw [hfac (s \ B) sdiff_subset, e1, e2, mul_assoc]
    rw [hsum, hsum2, ← cum_rec M h0 _ i (mem_filter.2 ⟨hi.1, hi.2⟩), ← hfac s subset_rfl] at hrec
    have := congrArg (fun z => z - M s) hrec
    simpa using this.symm

/-- Summing over a two-valued type of every item commutes with taking cumulants. -/
theorem cum_sum_types (M : Finset ι → Finset ι → ℂ) (w : Finset ι → Finset ι → ℂ)
    (h0 : M ∅ ∅ = 1) (w0 : w ∅ ∅ = 1)
    (hM : ∀ T B, M T B = M (T ∩ B) B)
    (hw : ∀ B s T1 T2, B ⊆ s → T1 ⊆ B → T2 ⊆ s \ B → w (T1 ∪ T2) s = w T1 B * w T2 (s \ B))
    (s : Finset ι) (hs : s.Nonempty) :
    ∑ T ∈ s.powerset, w T s * cum (M T) s
      = cum (fun B => ∑ T ∈ B.powerset, w T B * M T B) s := by
  have h0' : ∀ T, M T ∅ = 1 := fun T => by rw [hM, inter_empty, h0]
  refine cum_unique (fun B => ∑ T ∈ B.powerset, w T B * M T B)
    (fun B => ∑ T ∈ B.powerset, w T B * cum (M T) B) (by simp [w0, h0]) s (fun t _ ht => ?_) hs
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, hi, ?_⟩
  have hsplit : ∀ B ∈ pt t i,
      (∑ T ∈ B.powerset, w T B * cum (M T) B) * (∑ T ∈ (t \ B).powerset, w T (t \ B) * M T (t \ B))
        = ∑ T ∈ t.powerset, w T t * (cum (M T) B * M T (t \ B)) := by
    intro B hB
    have hBt := (mem_pt.1 hB).1
    rw [sum_mul_sum, ← sum_product']
    refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun T _ => (T ∩ B, T ∩ (t \ B))) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      exact mem_powerset.2 (union_subset (hp.1.trans hBt) (hp.2.trans sdiff_subset))
    · intro T _
      rw [mem_product, mem_powerset, mem_powerset]
      exact ⟨inter_subset_right, inter_subset_right⟩
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      have h1 : Disjoint p.2 B := disjoint_of_subset_left hp.2 sdiff_disjoint
      have h2 : Disjoint p.1 (t \ B) := disjoint_of_subset_left hp.1 disjoint_sdiff
      refine Prod.ext ?_ ?_
      · simp only
        rw [union_inter_distrib_right, inter_eq_left.2 hp.1, disjoint_iff_inter_eq_empty.1 h1,
          union_empty]
      · simp only
        rw [union_inter_distrib_right, inter_eq_left.2 hp.2, disjoint_iff_inter_eq_empty.1 h2,
          empty_union]
    · intro T hT
      rw [mem_powerset] at hT
      simp only
      rw [← inter_union_distrib_left, union_sdiff_of_subset hBt, inter_eq_left.2 hT]
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      have h1 : Disjoint p.2 B := disjoint_of_subset_left hp.2 sdiff_disjoint
      have h2 : Disjoint p.1 (t \ B) := disjoint_of_subset_left hp.1 disjoint_sdiff
      have e1 : (p.1 ∪ p.2) ∩ B = p.1 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hp.1, disjoint_iff_inter_eq_empty.1 h1,
          union_empty]
      have e2 : (p.1 ∪ p.2) ∩ (t \ B) = p.2 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hp.2, disjoint_iff_inter_eq_empty.1 h2,
          empty_union]
      have c1 : cum (M (p.1 ∪ p.2)) B = cum (M p.1) B := by
        refine cum_congr (h0' _) (h0' _) B fun C hC => ?_
        rw [hM (p.1 ∪ p.2), hM p.1 C]
        congr 1
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_right hC h1),
          union_empty]
      have c2 : M (p.1 ∪ p.2) (t \ B) = M p.2 (t \ B) := by
        rw [hM, e2]
      rw [hw B t p.1 p.2 hBt hp.1 hp.2, c1, c2]
      ring
  rw [sum_congr rfl hsplit, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum, ← cum_rec (M T) (h0' T) t i hi]

end BoundedDegree.Cum
