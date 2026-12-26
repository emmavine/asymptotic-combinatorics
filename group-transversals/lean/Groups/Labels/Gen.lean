module

public import Groups.Labels.Count

/-!
# Lists of balanced operations, third part: every table of defects is generated

The rectangles of `A` give the defects; the carries cancel the digits in each row; what remains on the pairs has zero margins for
each digit, and is removed by the last rectangles.
-/

@[expose] public section

namespace Groups.Labels

open Finset

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Base M ι} (T : Attach B)

theorem Base.sum_rs (ω : B.Fo) : ∑ i, B.rs ω i = 0 := by simp [Base.rs]

/-- The digits of `ω`, in the row `i`. -/
theorem sum_pent_row (ω : B.Fo) (i : ι) (s : B.S) : ∑ m, pent T ω (i, (s, m)) = B.f ω s * B.rs ω i := by
  unfold pent
  rw [sum_comm]
  have e : ∀ u : B.Un ω, ∑ m, (if T.pr ⟨ω, u⟩ = (s, m) then B.sn ⟨ω, u⟩ i else 0) =
      (B.f ω u.1).sign • if u.1 = s then B.rs ω i else 0 := by
    intro u
    by_cases h : u.1 = s
    · rw [if_pos h, sum_eq_single (T.g ⟨ω, u⟩)]
      · rw [if_pos (show T.pr ⟨ω, u⟩ = (s, T.g ⟨ω, u⟩) from Prod.ext h rfl)]; rfl
      · intro m _ ne
        exact if_neg fun e => ne (congrArg Prod.snd e).symm
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg h, smul_zero]
      exact sum_eq_zero fun m _ => if_neg fun e => h (congrArg Prod.fst e)
  rw [sum_congr rfl fun u _ => e u, sum_units ω fun s' => if s' = s then B.rs ω i else 0]
  simp

theorem sum_pent_col (ω : B.Fo) (P : B.Pr) : ∑ i, pent T ω (i, P) = 0 := by
  unfold pent
  rw [sum_comm]
  refine sum_eq_zero fun u _ => ?_
  dsimp only
  split_ifs
  · unfold Base.sn
    rw [← mul_sum, B.sum_rs, mul_zero]
  · exact sum_const_zero

theorem sum_sub_type {X R : Type} [DecidableEq X] [AddCommMonoid R] {A S : Finset X} (h : S ⊆ A) (F : X → R) :
    ∑ r ∈ univ.filter (fun r : {r // r ∈ A} => r.1 ∈ S), F r.1 = ∑ r ∈ S, F r :=
  sum_bij (fun r _ => r.1) (fun r hr => (mem_filter.1 hr).2) (fun _ _ _ _ e => Subtype.ext e)
    (fun r hr => ⟨⟨r, h hr⟩, mem_filter.2 ⟨mem_univ _, hr⟩, rfl⟩) fun _ _ => rfl

theorem ent_label (r : {r // r ∈ B.A}) (i : ι) : ∑ v : M.Nam, r.1.ent (i, v) • M.π v.2 =
    B.rs (.inl r) i • (M.π r.1.1.2.2 - M.π r.1.2.2.2) := by
  have e : ∀ v : M.Nam, r.1.ent (i, v) • M.π v.2 = B.rs (.inl r) i • ((if v = r.1.1.2 then M.π v.2 else 0) -
      if v = r.1.2.2 then M.π v.2 else 0) := by
    intro v
    change (B.rs (.inl r) i * ((if v = r.1.1.2 then 1 else 0) - if v = r.1.2.2 then 1 else 0)) • M.π v.2 = _
    rw [mul_smul, sub_smul, ite_smul, ite_smul, one_smul, zero_smul]
  rw [sum_congr rfl fun v _ => e v, ← smul_sum, sum_sub_distrib, sum_ite_eq' univ, sum_ite_eq' univ, if_pos (mem_univ _),
    if_pos (mem_univ _)]

variable {T}

theorem generate {sg : ι × M.Nam → ℤ} {L₀ : ℤ} (hs : Esg T) (hGA : ∀ D, Defect sg D → Gen B.A D)
    (hL : ∀ i, (rowUses B.A i : ℤ) ≤ L₀)
    (hW : ∀ w : ι → B.S → ℤ, (∀ i, ∑ s, w i s • B.val s = 0) → (∀ s, ∑ i, w i s = 0) → (∀ i s, |w i s| ≤ L₀) →
      ∃ Q : Finset B.W, ∀ i s, ∑ e ∈ Q, B.f (.inr e) s * B.rs (.inr e) i = -w i s)
    (hGE : ∀ Z : ι × B.Pr → ℤ, Carried (sgP T) Z → (∀ i s, ∑ m, Z (i, (s, m)) = 0) → (∀ P, ∑ i, Z (i, P) = 0) → Gen T.E Z)
    {D : ι × M.Nam → ℤ} (hD : Defect sg D) :
    ∃ Q : Finset (Al T), (∀ p, ∀ x ∈ Q, ∀ y ∈ Q, (op T x).Pos p → (op T y).Pos p → x = y) ∧
      (∀ p, ∀ x ∈ Q, ∀ y ∈ Q, (op T x).Neg p → (op T y).Neg p → x = y) ∧ ∀ p, ∑ x ∈ Q, (op T x).ent p = D p := by
  classical
  obtain ⟨SA, subA, clA, sumA⟩ := hGA D hD
  set QA : Finset {r // r ∈ B.A} := univ.filter fun r => r.1 ∈ SA with hQA
  set w : ι → B.S → ℤ := fun i s => ∑ r ∈ QA, B.f (.inl r) s * B.rs (.inl r) i with hw
  have w1 : ∀ i, ∑ s, w i s • B.val s = 0 := by
    intro i
    have a : ∑ s, w i s • B.val s = -∑ r ∈ QA, B.rs (.inl r) i • (M.π r.1.1.2.2 - M.π r.1.2.2.2) := by
      simp only [hw, sum_smul]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun r _ => ?_
      have l := first_label (B := B) (.inl r)
      have l' : M.π r.1.1.2.2 - M.π r.1.2.2.2 + ∑ s, B.f (.inl r) s • B.val s = 0 := by simpa [first] using l
      rw [eq_neg_of_add_eq_zero_left l', smul_neg, neg_neg, smul_sum]
      exact sum_congr rfl fun s _ => by rw [mul_comm, mul_smul]
    have b : ∑ r ∈ QA, B.rs (.inl r) i • (M.π r.1.1.2.2 - M.π r.1.2.2.2) = ∑ v : M.Nam, D (i, v) • M.π v.2 := by
      rw [sum_congr rfl fun r _ => (ent_label r i).symm, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sumA (i, v), sum_smul]
      exact sum_sub_type subA fun r => r.ent (i, v) • M.π v.2
    rw [a, b, hD.label i, neg_zero]
  have w2 : ∀ s, ∑ i, w i s = 0 := by
    intro s
    simp only [hw]
    rw [sum_comm]
    exact sum_eq_zero fun r _ => by rw [← mul_sum, B.sum_rs, mul_zero]
  have w3 : ∀ i s, |w i s| ≤ L₀ := by
    intro i s
    refine le_trans ?_ (hL i)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e : ∀ r ∈ QA, |B.f (.inl r) s * B.rs (.inl r) i| ≤ if r.1.1.1 = i ∨ r.1.2.1 = i then 1 else 0 := by
      intro r _
      have f1 : |B.f (.inl r) s| ≤ 1 := by unfold Base.f; dsimp only; split_ifs <;> simp
      rw [abs_mul]
      split_ifs with h
      · have f2 : |B.rs (.inl r) i| ≤ 1 := by unfold Base.rs; split_ifs <;> simp
        exact mul_le_one₀ f1 (abs_nonneg _) f2
      · rw [show B.rs (.inl r) i = 0 by
          by_contra q
          exact h ((B.rs_ne_zero.1 q).imp Eq.symm Eq.symm), abs_zero, mul_zero]
    refine (sum_le_sum e).trans ?_
    rw [hQA, sum_sub_type subA fun r : Rect ι M.Nam => if r.1.1 = i ∨ r.2.1 = i then (1 : ℤ) else 0, sum_boole]
    exact_mod_cast card_le_card (filter_subset_filter _ subA)
  obtain ⟨QW, hQW⟩ := hW w w1 w2 w3
  set Q0 : Finset B.Fo := QA.disjSum QW with hQ0
  set Z : ι × B.Pr → ℤ := fun q => -∑ ω ∈ Q0, pent T ω q with hZ
  have z1 : Carried (sgP T) Z := by
    intro q
    rcases sgP_cases T q with h | ⟨ω, s, hs, h⟩
    · exact Or.inl (by simp only [hZ]; rw [sum_eq_zero fun ω _ => h ω, neg_zero])
    · have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
      simp only [hZ]
      rw [sum_pent_of_puse T Q0 s0 h, sgP_of_puse T s0 h]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl neg_zero
  have z2 : ∀ i s, ∑ m, Z (i, (s, m)) = 0 := by
    intro i s
    simp only [hZ, sum_neg_distrib]
    rw [sum_comm, sum_congr rfl fun ω _ => sum_pent_row T ω i s, hQ0, sum_disjSum, hQW i s]
    simp [hw]
  have z3 : ∀ P, ∑ i, Z (i, P) = 0 := by
    intro P
    simp only [hZ, sum_neg_distrib]
    rw [sum_comm, sum_eq_zero fun ω _ => sum_pent_col T ω P, neg_zero]
  obtain ⟨SE, subE, clE, sumE⟩ := hGE Z z1 z2 z3
  set QE : Finset {r // r ∈ T.E} := univ.filter fun r => r.1 ∈ SE with hQE
  set Q : Finset (Al T) := Q0.disjSum QE with hQ
  have memA : ∀ {r}, (.inl (.inl r) : Al T) ∈ Q → r.1 ∈ SA := by
    intro r h
    exact (mem_filter.1 (inl_mem_disjSum.1 (inl_mem_disjSum.1 h))).2
  have memE : ∀ {r}, (.inr r : Al T) ∈ Q → r.1 ∈ SE := by
    intro r h
    exact (mem_filter.1 (inr_mem_disjSum.1 h)).2
  have ep : ∀ (i : ι) (P : B.Pr) (r r' : {r // r ∈ T.E}), (.inr r : Al T) ∈ Q → (.inr r' : Al T) ∈ Q → r.1.Pos (i, P) →
      r'.1.Pos (i, P) → r = r' := fun i P r r' h h' p p' =>
    Subtype.ext (card_le_one.1 (clE (i, P)).1 _ (mem_filter.2 ⟨memE h, p⟩) _ (mem_filter.2 ⟨memE h', p'⟩))
  have en : ∀ (i : ι) (P : B.Pr) (r r' : {r // r ∈ T.E}), (.inr r : Al T) ∈ Q → (.inr r' : Al T) ∈ Q → r.1.Neg (i, P) →
      r'.1.Neg (i, P) → r = r' := fun i P r r' h h' p p' =>
    Subtype.ext (card_le_one.1 (clE (i, P)).2 _ (mem_filter.2 ⟨memE h, p⟩) _ (mem_filter.2 ⟨memE h', p'⟩))
  refine ⟨Q, fun ⟨i, v⟩ x hx y hy => ?_, fun ⟨i, v⟩ x hx y hy => ?_, fun p => ?_⟩
  · exact pos_unique hs Q (fun r r' h h' p p' => Subtype.ext (card_le_one.1 (clA (i, v)).1 _ (mem_filter.2 ⟨memA h, p⟩) _
      (mem_filter.2 ⟨memA h', p'⟩))) (ep i) (en i) hx hy
  · exact neg_unique hs Q (fun r r' h h' p p' => Subtype.ext (card_le_one.1 (clA (i, v)).2 _ (mem_filter.2 ⟨memA h, p⟩) _
      (mem_filter.2 ⟨memA h', p'⟩))) (ep i) (en i) hx hy
  · have e1 : ∑ ω ∈ Q0, (op T (.inl ω)).ent p = D p + B.lift (fun q => ∑ ω ∈ Q0, pent T ω q) p := by
      have e : ∀ ω, (op T (.inl ω)).ent p = aent ω p + B.lift (pent T ω) p := fun ω => opF_ent T ω p
      rw [sum_congr rfl fun ω _ => e ω, sum_add_distrib, ← B.lift_sum]
      congr 1
      rw [hQ0, sum_disjSum, sum_eq_zero (s := QW) fun e _ => (rfl : aent (B := B) (.inr e) p = 0), add_zero, ← sumA p]
      exact sum_sub_type subA fun r => r.ent p
    have e2 : ∑ r ∈ QE, (op T (.inr r)).ent p = B.lift Z p := by
      have e : ∀ r : {r // r ∈ T.E}, (op T (.inr r)).ent p = B.lift r.1.ent p := fun r => opE_ent r.1 p
      rw [sum_congr rfl fun r _ => e r, sum_sub_type subE fun r => B.lift r.ent p,
        ← B.lift_sum]
      congr 1
      exact funext fun q => sumE q
    rw [hQ, sum_disjSum, e1, e2, add_assoc, ← B.lift_add]
    simp only [hZ, add_neg_cancel]
    rw [B.lift_zero, add_zero]

/-- The list, as a set of operations. -/
def lst (T : Attach B) : Finset (Op M ι) := univ.image (op T)

theorem opGen_of {D : ι × M.Nam → ℤ} (Q : Finset (Al T))
    (hp : ∀ p, ∀ x ∈ Q, ∀ y ∈ Q, (op T x).Pos p → (op T y).Pos p → x = y)
    (hn : ∀ p, ∀ x ∈ Q, ∀ y ∈ Q, (op T x).Neg p → (op T y).Neg p → x = y) (h : ∀ p, ∑ x ∈ Q, (op T x).ent p = D p) :
    OpGen (lst T) D := by
  classical
  set Q' := Q.filter fun x => (op T x).2.Nonempty with hQ'
  have sub : ∀ {x}, x ∈ Q' → x ∈ Q := fun h => (mem_filter.1 h).1
  refine ⟨Q'.image (op T), fun o ho => ?_, fun p => ⟨?_, ?_⟩, fun p => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    exact mem_image_of_mem _ (mem_univ _)
  · refine card_le_one.2 fun o ho o' ho' => ?_
    obtain ⟨ho, a⟩ := mem_filter.1 ho
    obtain ⟨ho', a'⟩ := mem_filter.1 ho'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ho'
    rw [hp p x (sub hx) y (sub hy) a a']
  · refine card_le_one.2 fun o ho o' ho' => ?_
    obtain ⟨ho, a⟩ := mem_filter.1 ho
    obtain ⟨ho', a'⟩ := mem_filter.1 ho'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ho'
    rw [hn p x (sub hx) y (sub hy) a a']
  · rw [sum_image, ← h p, hQ', sum_filter]
    · refine sum_congr rfl fun x _ => ?_
      split_ifs with ne
      · rfl
      · unfold Op.ent
        rw [not_nonempty_iff_eq_empty.1 ne, sum_empty, mul_zero]
    · intro x hx y hy e
      obtain ⟨hx, q, hq⟩ := mem_filter.1 (mem_coe.1 hx)
      refine hp ((op T x).1.1, q.1) x hx y (sub (mem_coe.1 hy)) ⟨q, hq, Or.inl rfl⟩ ?_
      rw [← e]
      exact ⟨q, hq, Or.inl rfl⟩

end Groups.Labels
