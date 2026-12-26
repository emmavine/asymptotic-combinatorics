module

public import Resolutions.Wide.First

/-!
# The two kinds of rectangles generate all matrices
-/

@[expose] public section

namespace Resolutions.WideP

open Finset
open scoped Classical
open Groups (Rect Signs Forbidden Carried ZeroMargins Gen Clean uses Lr)

variable {J X A : Type} [Fintype J] [Fintype X] [Fintype A] [DecidableEq J] [DecidableEq X] [DecidableEq A]
variable {sg : J × X → ℤ} {Φ : Finset (J × X)} {s t : A → J} {π : X → Fin 4} {f : Fin 3 × A × Bool → X}

theorem generate (H : First sg Φ s t π f) (hsval : ∀ p, sg p = -1 ∨ sg p = 0 ∨ sg p = 1) {B : ℕ}
    (hsrow : ∀ i, (univ.filter fun x => sg (i, x) ≠ 0).card ≤ B)
    (real : ∀ c : J → ℤ, (∀ i, |c i| ≤ B) → ∑ i, c i = 0 →
      ∃ Q : Finset A, ∀ i, ∑ e ∈ Q, ((if i = s e then (1 : ℤ) else 0) - if i = t e then 1 else 0) = c i)
    (L : ∀ a : Fin 4, Finset (Rect J {x // π x = a}))
    (Lgen : ∀ a D, Carried (fun p => sg1 sg s t f (p.1, p.2.1)) D → ZeroMargins D → Gen (L a) D)
    (sign2 : ∀ r ∈ T2 L, ∀ p, (r.Pos p → sg1 sg s t f p ≠ -1) ∧ (r.Neg p → sg1 sg s t f p ≠ 1))
    (D : J × X → ℤ) (hD : Carried sg D) (zm : ZeroMargins D) : Gen (univ.image (R1 s t f) ∪ T2 L) D := by
  set sm : Fin 3 → J → ℤ := fun a i => ∑ x ∈ univ.filter (fun x => π x = a.succ), D (i, x) with hsm
  have sm_le : ∀ a i, |sm a i| ≤ B := by
    intro a i
    have h : |sm a i| ≤ ((univ.filter fun x => sg (i, x) ≠ 0).card : ℤ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← sum_boole]
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans
        (sum_le_sum fun x _ => ?_)
      rcases hD (i, x) with h | h
      · rw [h, abs_zero]; split_ifs <;> norm_num
      · rw [h]
        rcases hsval (i, x) with v | v | v <;> rw [v] <;> norm_num
    exact h.trans (by exact_mod_cast hsrow i)
  have sm0 : ∀ a, ∑ i, sm a i = 0 := by
    intro a
    simp only [hsm]
    rw [sum_comm]
    exact sum_eq_zero fun x _ => zm.2 x
  choose Q hQ using fun a => real (sm a) (sm_le a) (sm0 a)
  set W1 : Finset (Fin 3 × A) := univ.filter fun q => q.2 ∈ Q q.1 with hW1
  set S1 := W1.image (R1 s t f) with hS1
  have R1inj : Function.Injective (R1 s t f) := fun q q' h =>
    H.uniq q q' (R1 s t f q).1 (Or.inl (Or.inl rfl)) (Or.inl (h ▸ Or.inl rfl))
  set D' : J × X → ℤ := fun p => D p - ∑ q ∈ W1, (R1 s t f q).ent p with hD'
  have car : Carried (sg1 sg s t f) D' := by
    intro p
    by_cases u : ∃ q, (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p
    · obtain ⟨q, u⟩ := u
      have Dp : D p = 0 := by
        rcases hD p with h | h
        · exact h
        · exact h.trans (H.free q p u).1
      simp only [hD']
      rw [H.sumT W1 q p u, Dp, H.at_used q p u, zero_sub]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl neg_zero
    · have u' : ∀ q, ¬((R1 s t f q).Pos p ∨ (R1 s t f q).Neg p) := fun q c => u ⟨q, c⟩
      simp only [hD']
      rw [First.sum0 W1 p u', sub_zero, First.at_free p u']
      exact hD p
  have ent_sum : ∀ (q : Fin 3 × A) (i : J) (b : Fin 4), ∑ x ∈ univ.filter (fun x => π x = b), (R1 s t f q).ent (i, x) =
      ((if i = s q.2 then 1 else 0) - if i = t q.2 then 1 else 0) *
        ((if b = q.1.succ then 1 else 0) - if b = 0 then 1 else 0) := by
    intro q i b
    simp only [R1_ent]
    rw [← Finset.mul_sum]
    rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    congr 2
    · congr 1
      simp only [mem_filter, mem_univ, true_and, H.col q false, Bool.false_eq_true, if_false, eq_comm]
    · simp only [mem_filter, mem_univ, true_and, H.col q true, if_true, eq_comm]
  have rowsum : ∀ i (b : Fin 4), ∑ x ∈ univ.filter (fun x => π x = b), D' (i, x) =
      ∑ x ∈ univ.filter (fun x => π x = b), D (i, x) - ∑ q ∈ W1,
        ((if i = s q.2 then 1 else 0) - if i = t q.2 then 1 else 0) *
          ((if b = q.1.succ then 1 else 0) - if b = 0 then 1 else 0) := by
    intro i b
    simp only [hD']
    rw [sum_sub_distrib, sum_comm]
    exact congrArg _ (sum_congr rfl fun q _ => ent_sum q i b)
  have r1 : ∀ i (c : Fin 3), ∑ x ∈ univ.filter (fun x => π x = c.succ), D' (i, x) = 0 := by
    intro i c
    rw [rowsum, sub_eq_zero]
    have e : ∑ q ∈ W1, ((if i = s q.2 then (1 : ℤ) else 0) - if i = t q.2 then 1 else 0) *
        ((if c.succ = q.1.succ then 1 else 0) - if c.succ = 0 then 1 else 0) =
        ∑ e ∈ Q c, ((if i = s e then (1 : ℤ) else 0) - if i = t e then 1 else 0) := by
      have z : ∀ q : Fin 3 × A, ((if i = s q.2 then (1 : ℤ) else 0) - if i = t q.2 then 1 else 0) *
          ((if c.succ = q.1.succ then 1 else 0) - if c.succ = 0 then 1 else 0) =
          if q.1 = c then ((if i = s q.2 then (1 : ℤ) else 0) - if i = t q.2 then 1 else 0) else 0 := by
        intro q
        rw [if_neg (Fin.succ_ne_zero c), sub_zero]
        by_cases h : q.1 = c
        · rw [if_pos h, h, if_pos rfl, mul_one]
        · rw [if_neg h, if_neg fun z => h (Fin.succ_injective _ z).symm, mul_zero]
      simp only [z]
      rw [← sum_filter]
      refine (sum_bij (fun e _ => (c, e)) (fun e he => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2) (fun q hq => ?_) fun _ _ => rfl).symm
      obtain ⟨hW, h1⟩ := mem_filter.1 hq
      refine ⟨q.2, h1 ▸ (mem_filter.1 hW).2, Prod.ext h1.symm rfl⟩
    rw [e, hQ c i]
  have total : ∀ i, ∑ x, D' (i, x) = 0 := by
    intro i
    simp only [hD']
    rw [sum_sub_distrib, zm.1 i, zero_sub, neg_eq_zero, sum_comm]
    refine sum_eq_zero fun q _ => ?_
    simp only [R1_ent]
    rw [← Finset.mul_sum, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), sub_self,
      mul_zero]
  have rows : ∀ i (b : Fin 4), ∑ x ∈ univ.filter (fun x => π x = b), D' (i, x) = 0 := by
    intro i b
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨c, rfl⟩
    · have h := sum_fiberwise (univ : Finset X) π fun x => D' (i, x)
      rw [total i, Fin.sum_univ_succ] at h
      rw [sum_eq_zero fun c _ => r1 i c, add_zero] at h
      exact h
    · exact r1 i c
  have cols : ∀ x, ∑ i, D' (i, x) = 0 := by
    intro x
    simp only [hD']
    rw [sum_sub_distrib, zm.2 x, zero_sub, neg_eq_zero, sum_comm]
    refine sum_eq_zero fun q _ => ?_
    simp only [R1_ent]
    rw [← Finset.sum_mul, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), sub_self,
      zero_mul]
  have gen : ∀ a : Fin 4, Gen (L a) fun p => D' (p.1, p.2.1) := by
    intro a
    refine Lgen a _ (fun p => car (p.1, p.2.1)) ⟨fun i => ?_, fun x => cols x.1⟩
    rw [← rows i a]
    exact (sum_subtype (univ.filter fun x => π x = a) (p := fun x => π x = a)
      (fun x => by simp) (fun x => D' (i, x))).symm
  choose S Sl Sclean Ssum using gen
  set S2 := T2 S with hS2
  have S1T : S1 ⊆ univ.image (R1 s t f) := image_subset_image (subset_univ _)
  have S2T : S2 ⊆ T2 L := biUnion_mono fun a _ => image_subset_image (Sl a)
  have cols2 : ∀ a, ∀ r ∈ (S a).image emb, π r.1.2 = a ∧ π r.2.2 = a := by
    intro a r hr
    obtain ⟨r', -, rfl⟩ := mem_image.1 hr
    exact ⟨r'.1.2.2, r'.2.2.2⟩
  have d12 : Disjoint S1 S2 := by
    refine disjoint_left.2 fun r h1 h2 => ?_
    obtain ⟨q, -, rfl⟩ := mem_image.1 h1
    obtain ⟨a, -, h⟩ := mem_biUnion.1 (show R1 s t f q ∈ univ.biUnion fun a => (S a).image emb from h2)
    obtain ⟨c1, c2⟩ := cols2 a _ h
    have x := H.col q false
    have y := H.col q true
    change π (f (q.1, q.2, false)) = a at c1
    change π (f (q.1, q.2, true)) = a at c2
    rw [c1] at x
    rw [c2] at y
    simp only [Bool.false_eq_true, if_false, if_true] at x y
    exact Fin.succ_ne_zero q.1 (x.symm.trans y)
  refine ⟨S1 ∪ S2, union_subset_union S1T S2T, fun p => ?_, fun p => ?_⟩
  · have part : ∀ r ∈ S2, r.Pos p ∨ r.Neg p → ∃ r' ∈ S (π p.2), emb r' = r ∧
        (r'.Pos (p.1, ⟨p.2, rfl⟩) → r.Pos p) ∧ (r'.Neg (p.1, ⟨p.2, rfl⟩) → r.Neg p) ∧
        (r.Pos p → r'.Pos (p.1, ⟨p.2, rfl⟩)) ∧ (r.Neg p → r'.Neg (p.1, ⟨p.2, rfl⟩)) := by
      intro r hr h
      obtain ⟨a, -, m⟩ := mem_biUnion.1 (show r ∈ univ.biUnion fun a => (S a).image emb from hr)
      obtain ⟨r', r'S, rfl⟩ := mem_image.1 m
      have e : π p.2 = a := by
        rcases h with h | h
        · exact ((emb_pos r' p).1 h).1
        · exact ((emb_neg r' p).1 h).1
      subst e
      refine ⟨r', r'S, rfl, fun c => (emb_pos r' p).2 ⟨rfl, c⟩, fun c => (emb_neg r' p).2 ⟨rfl, c⟩,
        fun c => ((emb_pos r' p).1 c).2, fun c => ((emb_neg r' p).1 c).2⟩
    constructor
    · by_cases h : ∃ q, (R1 s t f q).Pos p
      · obtain ⟨q, h⟩ := h
        refine H.one1 p _ fun r hr => ?_
        obtain ⟨rS, rp⟩ := mem_filter.1 hr
        refine ⟨S1T ((mem_union.1 rS).resolve_right fun r2 => ?_), Or.inl rp⟩
        exact (sign2 r (S2T r2) p).1 rp (by rw [H.at_used q p (Or.inl h), ent_pos (H.ok1 q) h])
      · refine le_trans (card_le_card (t := ((S (π p.2)).filter fun r => r.Pos (p.1, ⟨p.2, rfl⟩)).image emb)
          fun r hr => ?_) (card_image_le.trans (Sclean _ _).1)
        obtain ⟨rS, rp⟩ := mem_filter.1 hr
        rcases mem_union.1 rS with r1' | r2
        · obtain ⟨q, -, rfl⟩ := mem_image.1 (S1T r1')
          exact absurd ⟨q, rp⟩ h
        · obtain ⟨r', a, e, -, -, c, -⟩ := part r r2 (Or.inl rp)
          exact mem_image.2 ⟨r', mem_filter.2 ⟨a, c rp⟩, e⟩
    · by_cases h : ∃ q, (R1 s t f q).Neg p
      · obtain ⟨q, h⟩ := h
        refine H.one1 p _ fun r hr => ?_
        obtain ⟨rS, rp⟩ := mem_filter.1 hr
        refine ⟨S1T ((mem_union.1 rS).resolve_right fun r2 => ?_), Or.inr rp⟩
        exact (sign2 r (S2T r2) p).2 rp (by rw [H.at_used q p (Or.inr h), ent_neg (H.ok1 q) h]; rfl)
      · refine le_trans (card_le_card (t := ((S (π p.2)).filter fun r => r.Neg (p.1, ⟨p.2, rfl⟩)).image emb)
          fun r hr => ?_) (card_image_le.trans (Sclean _ _).2)
        obtain ⟨rS, rp⟩ := mem_filter.1 hr
        rcases mem_union.1 rS with r1' | r2
        · obtain ⟨q, -, rfl⟩ := mem_image.1 (S1T r1')
          exact absurd ⟨q, rp⟩ h
        · obtain ⟨r', a, e, -, -, -, c⟩ := part r r2 (Or.inr rp)
          exact mem_image.2 ⟨r', mem_filter.2 ⟨a, c rp⟩, e⟩
  · have s1 : ∑ r ∈ S1, r.ent p = ∑ q ∈ W1, (R1 s t f q).ent p := sum_image fun a _ b _ h => R1inj h
    have s2 : ∑ r ∈ S2, r.ent p = D' p := by
      rw [hS2]
      unfold T2
      rw [sum_biUnion]
      swap
      · intro a _ b _ ne
        refine disjoint_left.2 fun r ha hb => ne ?_
        exact (cols2 a r ha).1.symm.trans (cols2 b r hb).1
      rw [sum_eq_single (π p.2)]
      · rw [sum_image fun a _ b _ h => emb_inj h]
        refine (sum_congr rfl fun r _ => ?_).trans (Ssum (π p.2) (p.1, ⟨p.2, rfl⟩))
        exact emb_ent r p.1 p.2 rfl
      · intro a _ ne
        refine sum_eq_zero fun r hr => ?_
        obtain ⟨r', -, rfl⟩ := mem_image.1 hr
        exact emb_ent_out r' p.1 p.2 fun h => ne h.symm
      · exact fun h => absurd (mem_univ _) h
    rw [sum_union d12, s1, s2]
    simp only [hD']
    ring

end Resolutions.WideP
