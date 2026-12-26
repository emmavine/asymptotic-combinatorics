module

public import Schedules.Host
public import Schedules.LotBPoisson

/-!
# Lot B, second part: cycles of a pair of perfect matchings

`ty A g`: multiset of the half-lengths of the bicoloured cycles, read on the permutation `g = σ * τ` of `A`.
`sum_pairs`: the sum over all pairs of perfect matchings of `A` of a function of the cycle type is `urn n f`, `|A| = 2 n`
(a pair on `2 n + 2` points is obtained from a pair on `2 n` points by one insertion).
-/

@[expose] public section


namespace Schedules

open Finset Equiv Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset V} {g : Perm V} {a b v w x y z : V}

/-! ## Orbits -/

theorem sameCycle_ind {R : V → V → Prop} (hR : Equivalence R) (h : ∀ w, R w (g w)) (hxy : SameCycle g x y) : R x y := by
  obtain ⟨i, -, -, rfl⟩ := hxy.exists_pow_eq'
  clear hxy
  induction i with
  | zero => exact hR.refl x
  | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hR.trans ih (h _)

theorem sc_apply (g : Perm V) (w : V) : SameCycle g w (g w) := sameCycle_apply_right.2 (SameCycle.refl _ _)

/-- A fixed point `v` is inserted before `b`: it joins the orbit of `b`. -/
theorem sameCycle_insert (hv : g v = v) (hb : b ≠ v) :
    SameCycle (swap v b * g) x y ↔ SameCycle g (if x = v then b else x) (if y = v then b else y) := by
  set P : V → V := fun z => if z = v then b else z with hP
  have hPb : P b = b := if_neg hb
  have hPv : P v = b := if_pos rfl
  have hPo : ∀ z, z ≠ v → P z = z := fun z hz => if_neg hz
  -- values of the new permutation
  have gv : (swap v b * g) v = b := by rw [Perm.mul_apply, hv, swap_apply_left]
  have gb : ∀ w, g w = b → (swap v b * g) w = v := fun w hw => by rw [Perm.mul_apply, hw, swap_apply_right]
  have go : ∀ w, w ≠ v → g w ≠ b → (swap v b * g) w = g w := fun w hw hw' => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => hw (g.injective (e.trans hv.symm))) hw']
  constructor
  · refine fun h => sameCycle_ind (R := fun x y => SameCycle g (P x) (P y))
      ⟨fun _ => SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun w => ?_) h
    by_cases hw : w = v
    · subst hw; simp only [gv, hPb, hPv]; exact SameCycle.refl _ _
    by_cases hw' : g w = b
    · simp only [gb w hw', hPv, hPo w hw]; rw [← hw']; exact sc_apply g w
    · have : g w ≠ v := fun e => hw (g.injective (e.trans hv.symm))
      simp only [go w hw hw', hPo w hw, hPo _ this]; exact sc_apply g w
  · intro h
    have h1 : ∀ {x y}, SameCycle g x y → SameCycle (swap v b * g) x y := fun h => by
      refine sameCycle_ind (R := fun x y => SameCycle (swap v b * g) x y)
        ⟨fun _ => SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun w => ?_) h
      by_cases hw : w = v
      · rw [hw, hv]
      by_cases hw' : g w = b
      · have e1 := sc_apply (swap v b * g) w
        have e2 := sc_apply (swap v b * g) v
        rw [gb w hw'] at e1
        rw [gv] at e2
        rw [hw']; exact e1.trans e2
      · have e1 := sc_apply (swap v b * g) w
        rwa [go w hw hw'] at e1
    have h2 : ∀ x, SameCycle (swap v b * g) x (P x) := fun x => by
      by_cases hx : x = v
      · have e2 := sc_apply (swap v b * g) v
        rw [gv] at e2
        rw [hx, hPv]; exact e2
      · rw [hPo x hx]
    exact (h2 x).trans ((h1 h).trans (h2 y).symm)

open scoped Classical in
/-- Size of the orbit. -/
noncomputable def orb (g : Perm V) (w : V) : ℕ := (univ.filter fun z => SameCycle g w z).card

theorem orb_pos (g : Perm V) (w : V) : 0 < orb g w := by
  classical
  exact card_pos.2 ⟨w, mem_filter.2 ⟨mem_univ _, SameCycle.refl _ _⟩⟩

theorem orb_congr (h : SameCycle g x y) : orb g x = orb g y := by
  classical
  unfold orb
  congr 1
  exact filter_congr fun z _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-! ## Two matchings on `A` -/

/-- `g` moves only points of `A`. -/
def On (A : Finset V) (g : Perm V) : Prop := ∀ w ∉ A, g w = w

theorem On.mem_iff (h : On A g) (hxy : SameCycle g x y) : x ∈ A ↔ y ∈ A := by
  refine sameCycle_ind (R := fun x y => x ∈ A ↔ y ∈ A) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun w => ?_) hxy
  constructor
  · intro hw
    by_contra hn
    have e : g w = w := g.injective (h _ hn)
    rw [e] at hn; exact hn hw
  · intro hw
    by_contra hn
    rw [h w hn] at hw; exact hn hw

theorem orb_le (h : On A g) (hw : w ∈ A) : orb g w ≤ A.card := by
  classical
  exact card_le_card fun z hz => (h.mem_iff (mem_filter.1 hz).2).1 hw

abbrev pmT (A : Finset V) : Finset (Perm V) := pm (⊤ : SimpleGraph V) A

theorem mem_pmT {σ : Perm V} : σ ∈ pmT A ↔ (∀ v, σ (σ v) = v) ∧ (∀ v ∉ A, σ v = v) ∧ ∀ v ∈ A, v ≠ σ v := by
  rw [mem_pm]; rfl

theorem on_mul {σ τ : Perm V} (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) : On A (σ * τ) := fun w hw => by
  rw [Perm.mul_apply, (mem_pmT.1 hτ).2.1 w hw, (mem_pmT.1 hσ).2.1 w hw]

theorem conj_eq_inv {σ τ : Perm V} (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) : σ * (σ * τ) * σ⁻¹ = (σ * τ)⁻¹ := by
  have h1 : σ * σ = 1 := Perm.ext (mem_pmT.1 hσ).1
  have h2 : τ * τ = 1 := Perm.ext (mem_pmT.1 hτ).1
  have h3 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left h1
  have h4 : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left h2
  rw [mul_inv_rev, h3, h4, ← mul_assoc, h1, one_mul]

/-- The two ends of an edge are in two different orbits of the product. -/
theorem not_sameCycle {σ τ : Perm V} (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) (hx : x ∈ A) : ¬ SameCycle (σ * τ) x (σ x) := by
  rintro ⟨k, hk⟩
  have hpow : ∀ (j : ℤ) (y : V), σ (((σ * τ) ^ j) y) = ((σ * τ) ^ (-j)) (σ y) := by
    intro j y
    have h1 : σ * (σ * τ) ^ j * σ⁻¹ = (σ * τ) ^ (-j) := by rw [← conj_zpow, conj_eq_inv hσ hτ, inv_zpow, zpow_neg]
    rw [← h1]; simp
  have hmem : ∀ j : ℤ, ((σ * τ) ^ j) x ∈ A := fun j => ((on_mul hσ hτ).mem_iff ⟨j, rfl⟩).1 hx
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h1 := hpow j x
    have e : ((σ * τ) ^ (-j)) (((σ * τ) ^ (2 * j)) x) = ((σ * τ) ^ j) x := by
      rw [← Perm.mul_apply, ← zpow_add, show -j + 2 * j = j by ring]
    rw [← hk, e] at h1
    exact (mem_pmT.1 hσ).2.2 _ (hmem j) h1.symm
  · have h1 := hpow j x
    have e : ((σ * τ) ^ (-j)) (((σ * τ) ^ (2 * j + 1)) x) = σ (τ (((σ * τ) ^ j) x)) := by
      rw [← Perm.mul_apply, ← zpow_add, show -j + (2 * j + 1) = 1 + j by ring, zpow_add, zpow_one, Perm.mul_apply,
        Perm.mul_apply]
    rw [← hk, e] at h1
    exact (mem_pmT.1 hτ).2.2 _ (hmem j) (σ.injective h1)

theorem orb_apply {σ τ : Perm V} (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) (x : V) : orb (σ * τ) (σ x) = orb (σ * τ) x := by
  classical
  symm
  refine card_bij (fun z _ => σ z) (fun z hz => ?_) (fun _ _ _ _ h => σ.injective h) fun z hz => ?_
  · have h1 : SameCycle (σ * (σ * τ) * σ⁻¹) (σ x) (σ z) := by
      rw [sameCycle_conj]; simpa using (mem_filter.1 hz).2
    rw [conj_eq_inv hσ hτ, sameCycle_inv] at h1
    exact mem_filter.2 ⟨mem_univ _, h1⟩
  · refine ⟨σ z, mem_filter.2 ⟨mem_univ _, ?_⟩, (mem_pmT.1 hσ).1 z⟩
    have h1 : SameCycle (σ * (σ * τ) * σ⁻¹) (σ x) z := by
      rw [conj_eq_inv hσ hτ, sameCycle_inv]; exact (mem_filter.1 hz).2
    rw [sameCycle_conj] at h1
    have h3 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left (Perm.ext (mem_pmT.1 hσ).1)
    simpa [h3, (mem_pmT.1 hσ).1] using h1

/-! ## The cycle type -/

/-- Number of points of `A` whose orbit has `l` elements. -/
noncomputable def cnt (A : Finset V) (g : Perm V) (l : ℕ) : ℕ := (A.filter fun w => orb g w = l).card

/-- Half-lengths of the cycles of the pair. -/
noncomputable def ty (A : Finset V) (g : Perm V) : Multiset ℕ :=
  ∑ l ∈ Icc 1 A.card, Multiset.replicate (cnt A g l / (2 * l)) l

theorem cnt_eq_zero (h : On A g) {l : ℕ} (hl : l ∉ Icc 1 A.card) : cnt A g l = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w hw e
  exact hl (mem_Icc.2 ⟨e ▸ orb_pos g w, e ▸ orb_le h hw⟩)

theorem count_ty (h : On A g) (l : ℕ) : (ty A g).count l = cnt A g l / (2 * l) := by
  unfold ty
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [sum_ite_eq' (Icc 1 A.card) l]
  split_ifs with hl
  · rfl
  · rw [cnt_eq_zero h hl, Nat.zero_div]

/-- One insertion, on the numbers of points. -/
theorem cnt_insert {σ τ : Perm V} (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) (hx : x ∈ A)
    (l : ℕ) :
    cnt (insert v (insert a A)) (swap a x * (swap v (σ x) * (σ * τ))) l + (if l = orb (σ * τ) x then 2 * orb (σ * τ) x else 0) =
      cnt A (σ * τ) l + if l = orb (σ * τ) x + 1 then 2 * (orb (σ * τ) x + 1) else 0 := by
  classical
  set g := σ * τ with hg
  set b := σ x with hb
  set L := orb g x with hL
  have hon : On A g := on_mul hσ hτ
  have hbA : b ∈ A := pm_apply_mem hσ hx
  have hxb : ¬ SameCycle g x b := not_sameCycle hσ hτ hx
  have hLb : orb g b = L := orb_apply hσ hτ x
  have gv : g v = v := hon v hv
  have ga : g a = a := hon a ha
  have bv : b ≠ v := fun e => hv (e ▸ hbA)
  have ba : b ≠ a := fun e => ha (e ▸ hbA)
  have xv : x ≠ v := fun e => hv (e ▸ hx)
  have xa : x ≠ a := fun e => ha (e ▸ hx)
  set g₂ := swap a x * (swap v b * g) with hg₂
  let P : V → V := fun z => if z = a then x else if z = v then b else z
  have Pa : P a = x := if_pos rfl
  have Pv : P v = b := by
    show (if v = a then x else if v = v then b else v) = b
    rw [if_neg hav.symm, if_pos rfl]
  have Po : ∀ z, z ≠ a → z ≠ v → P z = z := fun z h1 h2 => by
    show (if z = a then x else if z = v then b else z) = z
    rw [if_neg h1, if_neg h2]
  have hPA : ∀ z ∈ A, P z = z := fun z hz => Po z (fun e => ha (e ▸ hz)) fun e => hv (e ▸ hz)
  have key : ∀ y z, SameCycle g₂ y z ↔ SameCycle g (P y) (P z) := by
    intro y z
    have g₁a : (swap v b * g) a = a := by rw [Perm.mul_apply, ga, swap_apply_of_ne_of_ne hav ba.symm]
    rw [hg₂, sameCycle_insert g₁a xa, sameCycle_insert gv bv]
    have e : ∀ z, (if (if z = a then x else z) = v then b else if z = a then x else z) = P z := by
      intro z
      simp only [P]
      by_cases hz : z = a
      · simp [hz, xv]
      · simp [hz]
    rw [e, e]
  -- new orbits
  have horb : ∀ y ∈ A, ∀ w, P w = y → orb g₂ w = orb g y + (if SameCycle g y b then 1 else 0) + if SameCycle g y x then 1 else 0 := by
    intro y hy w hw
    have e1 : (univ.filter fun z => SameCycle g₂ w z) = (univ.filter fun z => SameCycle g y z) ∪
        ((if SameCycle g y b then {v} else ∅) ∪ if SameCycle g y x then {a} else ∅) := by
      ext z
      rw [mem_filter, key, hw, mem_union, mem_filter, mem_union]
      have hz : ∀ z ∉ A, ¬ SameCycle g y z := fun z hz h => hz ((hon.mem_iff h).1 hy)
      by_cases hza : z = a
      · rw [hza, Pa]
        have h1 : ¬ SameCycle g y a := hz a ha
        by_cases h2 : SameCycle g y x <;> by_cases h3 : SameCycle g y b <;> simp [h1, h2, h3, hav]
      by_cases hzv : z = v
      · rw [hzv, Pv]
        have h1 : ¬ SameCycle g y v := hz v hv
        by_cases h2 : SameCycle g y x <;> by_cases h3 : SameCycle g y b <;> simp [h1, h2, h3, hav.symm]
      · rw [Po z hza hzv]
        by_cases h2 : SameCycle g y x <;> by_cases h3 : SameCycle g y b <;> simp [h2, h3, hza, hzv]
    have hvn : ¬ SameCycle g y v := fun h => hv ((hon.mem_iff h).1 hy)
    have han : ¬ SameCycle g y a := fun h => ha ((hon.mem_iff h).1 hy)
    unfold orb
    rw [e1, card_union_of_disjoint, card_union_of_disjoint, ← add_assoc]
    · congr 1
      · congr 1; split_ifs <;> simp
      · split_ifs <;> simp
    · split_ifs <;> simp [hav.symm]
    · split_ifs <;> simp [hvn, han]
  have oA : ∀ w ∈ A, orb g₂ w = orb g w + (if SameCycle g w b then 1 else 0) + if SameCycle g w x then 1 else 0 :=
    fun w hw => horb w hw w (hPA w hw)
  have ov : orb g₂ v = L + 1 := by
    rw [horb b hbA v Pv, hLb, if_pos (SameCycle.refl _ _), if_neg fun h => hxb h.symm]
  have oa : orb g₂ a = L + 1 := by
    rw [horb x hx a Pa, if_neg hxb, if_pos (SameCycle.refl _ _)]
  -- the orbits of `b` and `x`
  have cb : (A.filter fun w => SameCycle g w b).card = L := by
    rw [← hLb]; unfold orb; congr 1; ext z
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h.2.symm⟩, fun h => ⟨(hon.mem_iff h.2).1 hbA, h.2.symm⟩⟩
  have cx : (A.filter fun w => SameCycle g w x).card = L := by
    rw [hL]; unfold orb; congr 1; ext z
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h.2.symm⟩, fun h => ⟨(hon.mem_iff h.2).1 hx, h.2.symm⟩⟩
  -- count
  have hvi : v ∉ insert a A := by simp [hav.symm, hv]
  have c1 : cnt (insert v (insert a A)) g₂ l = (if l = L + 1 then 2 else 0) + ∑ w ∈ A, if orb g₂ w = l then 1 else 0 := by
    unfold cnt
    rw [card_filter, sum_insert hvi, sum_insert ha, ov, oa]
    by_cases h : L + 1 = l
    · simp [h]; ring
    · simp [h, Ne.symm h]
  have c2 : ∑ w ∈ A, (if orb g₂ w = l then 1 else 0) + ∑ w ∈ A, ((if SameCycle g w b then (if l = L then 1 else 0) else 0) +
      if SameCycle g w x then (if l = L then 1 else 0) else 0) = cnt A g l +
      ∑ w ∈ A, ((if SameCycle g w b then (if l = L + 1 then 1 else 0) else 0) +
      if SameCycle g w x then (if l = L + 1 then 1 else 0) else 0) := by
    unfold cnt
    rw [card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [oA w hw]
    by_cases h1 : SameCycle g w b
    · have h2 : ¬ SameCycle g w x := fun h => hxb (h.symm.trans h1)
      have h3 : orb g w = L := (orb_congr h1).trans hLb
      simp only [h1, h2, h3, if_true, if_false]
      split_ifs <;> omega
    · by_cases h2 : SameCycle g w x
      · have h3 : orb g w = L := orb_congr h2
        simp only [h1, h2, h3, if_true, if_false]
        split_ifs <;> omega
      · simp [h1, h2]
  have c3 : ∀ c : ℕ, ∑ w ∈ A, ((if SameCycle g w b then c else 0) + if SameCycle g w x then c else 0) = 2 * L * c := by
    intro c
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, cb, cx]; simp; ring
  rw [c3, c3] at c2
  rw [c1]
  split_ifs at c2 ⊢ <;> omega

/-- Adding a common edge. -/
theorem cnt_edge {σ τ : Perm V} (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) (l : ℕ) :
    cnt (insert v (insert a A)) (σ * τ) l = cnt A (σ * τ) l + if l = 1 then 2 else 0 := by
  classical
  have hon : On A (σ * τ) := on_mul hσ hτ
  have h1 : ∀ w ∉ A, orb (σ * τ) w = 1 := by
    intro w hw
    unfold orb
    rw [card_eq_one]
    refine ⟨w, ?_⟩
    ext z
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact (h.eq_of_left (hon w hw)).symm
    · rintro rfl; exact ⟨mem_univ _, SameCycle.refl _ _⟩
  have hvi : v ∉ insert a A := by simp [hav.symm, hv]
  unfold cnt
  rw [card_filter, sum_insert hvi, sum_insert ha, h1 v hv, h1 a ha, card_filter]
  by_cases h : l = 1
  · simp [h]; ring
  · simp [h, Ne.symm h]

/-! ## Sums over the matchings -/

theorem swap_mul_mem {σ : Perm V} (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (hσ : σ ∈ pmT A) :
    swap v a * σ ∈ pmT (insert v (insert a A)) ∧ (swap v a * σ) v = a := by
  obtain ⟨h1, h2, h3⟩ := mem_pmT.1 hσ
  have ev : (swap v a * σ) v = a := by rw [Perm.mul_apply, h2 v hv, swap_apply_left]
  have ea : (swap v a * σ) a = v := by rw [Perm.mul_apply, h2 a ha, swap_apply_right]
  have eo : ∀ z ∈ A, (swap v a * σ) z = σ z := fun z hz => by
    have h := pm_apply_mem hσ hz
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem h hv) (ne_of_mem_of_not_mem h ha)]
  refine ⟨mem_pmT.2 ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, ev⟩
  · by_cases hzv : z = v
    · rw [hzv, ev, ea]
    by_cases hza : z = a
    · rw [hza, ea, ev]
    by_cases hz : z ∈ A
    · rw [eo z hz, eo _ (pm_apply_mem hσ hz), h1]
    · have e : (swap v a * σ) z = z := by rw [Perm.mul_apply, h2 z hz, swap_apply_of_ne_of_ne hzv hza]
      rw [e, e]
  · simp only [mem_insert, not_or] at hz
    rw [Perm.mul_apply, h2 z hz.2.2, swap_apply_of_ne_of_ne hz.1 hz.2.1]
  · rcases mem_insert.1 hz with rfl | hz
    · rw [ev]; exact hav.symm
    rcases mem_insert.1 hz with rfl | hz
    · rw [ea]; exact hav
    · rw [eo z hz]; exact h3 z hz

/-- Matchings with a given edge. -/
theorem sum_pmT_edge {E : Type*} [AddCommMonoid E] (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (F : Perm V → E) :
    ∑ σ ∈ (pmT (insert v (insert a A))).filter (fun σ => σ v = a), F σ = ∑ σ ∈ pmT A, F (swap v a * σ) := by
  symm
  refine sum_bij (fun σ _ => swap v a * σ) (fun σ hσ => ?_) (fun _ _ _ _ h => mul_left_cancel h) (fun σ hσ => ?_)
    fun _ _ => rfl
  · exact mem_filter.2 (swap_mul_mem ha hv hav hσ)
  · obtain ⟨hσ, hs⟩ := mem_filter.1 hσ
    have hc := card_pmE (G := (⊤ : SimpleGraph V)) (A := insert v (insert a A)) (u := v) (v := a) (by simp) (by simp)
      hav.symm
    have hA : (insert v (insert a A)) \ {v, a} = A := by
      ext z
      simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨h1 | h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact absurd h1 h3
        · exact h1
      · exact fun h => ⟨Or.inr (Or.inr h), fun e => hv (e ▸ h), fun e => ha (e ▸ h)⟩
    rw [hA] at hc
    have himg : (pmT A).image (fun σ => swap v a * σ) = pmE (⊤ : SimpleGraph V) (insert v (insert a A)) v a := by
      refine eq_of_subset_of_card_le (fun τ hτ => ?_) ?_
      · obtain ⟨σ', hσ', rfl⟩ := mem_image.1 hτ
        exact mem_filter.2 (swap_mul_mem ha hv hav hσ')
      · rw [hc, card_image_of_injective _ (mul_right_injective _)]
    have : σ ∈ (pmT A).image (fun σ => swap v a * σ) := by rw [himg]; exact mem_filter.2 ⟨hσ, hs⟩
    obtain ⟨σ', hσ', e⟩ := mem_image.1 this
    exact ⟨σ', hσ', e⟩

theorem cj_mem {σ : Perm V} (ha : a ∈ A) (hx : x ∈ A) (hσ : σ ∈ pmT A) : cj a x σ ∈ pmT A := by
  obtain ⟨h1, h2, h3⟩ := mem_pmT.1 hσ
  have hs : ∀ z, swap a x z ∈ A ↔ z ∈ A := fun z => by
    by_cases h : z = a
    · rw [h, swap_apply_left]; exact iff_of_true hx ha
    by_cases h' : z = x
    · rw [h', swap_apply_right]; exact iff_of_true ha hx
    · rw [swap_apply_of_ne_of_ne h h']
  refine mem_pmT.2 ⟨cj_invol a x h1, fun z hz => ?_, fun z hz e => ?_⟩
  · rw [cj_apply, h2 _ fun h => hz ((hs z).1 h), swap_apply_self]
  · rw [cj_apply] at e
    have := h3 _ ((hs z).2 hz)
    exact this (by conv_lhs => rw [e, swap_apply_self])

/-- All matchings, from those with the edge `v a`, by exchanging partners. -/
theorem sum_pmT_partner {E : Type*} [AddCommMonoid E] (hv : v ∈ A) (ha : a ∈ A) (hav : a ≠ v) (F : Perm V → E) :
    ∑ σ ∈ pmT A, F σ = ∑ x ∈ A.erase v, ∑ σ ∈ (pmT A).filter (fun σ => σ v = a), F (cj a x σ) := by
  rw [← sum_fiberwise_of_maps_to (s := pmT A) (t := A.erase v) (g := fun σ => σ v) fun σ hσ =>
    mem_erase.2 ⟨((mem_pmT.1 hσ).2.2 v hv).symm, pm_apply_mem hσ hv⟩]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hxv, hxA⟩ := mem_erase.1 hx
  have e : ∀ σ : Perm V, (cj a x σ) v = swap a x (σ v) := fun σ => by
    rw [cj_apply, swap_apply_of_ne_of_ne hav.symm hxv.symm]
  refine sum_nbij' (cj a x) (cj a x) (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ _ => cj_cj a x σ) (fun σ _ => cj_cj a x σ)
    fun σ _ => by rw [cj_cj]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨cj_mem ha hxA h1, by rw [e, h2, swap_apply_right]⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨cj_mem ha hxA h1, by rw [e, h2, swap_apply_left]⟩

/-- The product after an insertion. -/
theorem insert_mul {σ τ : Perm V} (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) (hx : x ∈ A) :
    cj a x (swap v a * σ) * (swap v a * τ) = swap a x * (swap v (σ x) * (σ * τ)) := by
  have hs : swap v a * σ * (swap v a * τ) = σ * τ := by
    have h : swap v a * σ = σ * swap v a := by
      rw [Equiv.mul_swap_eq_swap_mul, (mem_pmT.1 hσ).2.1 v hv, (mem_pmT.1 hσ).2.1 a ha]
    rw [h, mul_assoc, ← mul_assoc (swap v a), swap_mul_self, one_mul]
  have hi := (swap_mul_mem ha hv hav hτ)
  have h1 : (swap v a * τ) * swap v (τ x) = swap a x * (swap v a * τ) := by
    rw [Equiv.mul_swap_eq_swap_mul, hi.2]
    congr 2
    have hxA := pm_apply_mem hτ hx
    rw [Perm.mul_apply, (mem_pmT.1 hτ).1, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hv) (ne_of_mem_of_not_mem hx ha)]
  have h2 : (σ * τ) * swap v (τ x) = swap v (σ x) * (σ * τ) := by
    rw [Equiv.mul_swap_eq_swap_mul, on_mul hσ hτ v hv, Perm.mul_apply, (mem_pmT.1 hτ).1]
  unfold cj
  rw [mul_assoc, ← h1, mul_assoc, ← mul_assoc (swap v a * σ), hs, h2]

/-! ## The recursion -/

/-- The numbers of points on cycles of half-length `l` are multiples of `2 l`. -/
theorem dvd_cnt : ∀ (n : ℕ) (A : Finset V), A.card = 2 * n → ∀ σ ∈ pmT A, ∀ τ ∈ pmT A, ∀ l, 2 * l ∣ cnt A (σ * τ) l := by
  intro n
  induction n with
  | zero =>
    intro A hA σ _ τ _ l
    have : A = ∅ := card_eq_zero.1 (by omega)
    subst this; simp [cnt]
  | succ n ih =>
    intro A hA σ hσ τ hτ l
    obtain ⟨v, hv⟩ : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha⟩ : ∃ a, τ v = a := ⟨_, rfl⟩
    have haA : a ∈ A := ha ▸ pm_apply_mem hτ hv
    have hav : a ≠ v := fun e => (mem_pmT.1 hτ).2.2 v hv (ha.trans e).symm
    set A' := (A.erase v).erase a with hA'
    have ha' : a ∉ A' := by simp [A']
    have hv' : v ∉ A' := by simp [A']
    have hAA : insert v (insert a A') = A := by
      rw [hA', insert_erase (mem_erase.2 ⟨hav, haA⟩), insert_erase hv]
    have hc : A'.card = 2 * n := by
      rw [hA', card_erase_of_mem (mem_erase.2 ⟨hav, haA⟩), card_erase_of_mem hv]; omega
    -- `τ` and `σ` come from matchings of `A'`
    have key : ∀ σ ∈ pmT A, σ v = a → ∃ σ' ∈ pmT A', σ = swap v a * σ' := by
      intro σ hσ hs
      by_contra hcon
      push Not at hcon
      have h1 := sum_pmT_edge (E := ℕ) ha' hv' hav fun ρ => if ρ = σ then 1 else 0
      rw [hAA, sum_eq_zero (s := pmT A') fun σ' hσ' => if_neg fun e => hcon σ' hσ' e.symm,
        sum_ite_eq' _ σ, if_pos (mem_filter.2 ⟨hσ, hs⟩)] at h1
      exact one_ne_zero h1
    obtain ⟨τ', hτ', rfl⟩ := key τ hτ ha
    set x := σ v with hx
    have hxA : x ∈ A := pm_apply_mem hσ hv
    have hxv : x ≠ v := ((mem_pmT.1 hσ).2.2 v hv).symm
    have h0 : (cj a x σ) v = a := by
      rw [cj_apply, swap_apply_of_ne_of_ne hav.symm hxv.symm, ← hx, swap_apply_right]
    obtain ⟨σ', hσ', e⟩ := key _ (cj_mem haA hxA hσ) h0
    have e' : σ = cj a x (swap v a * σ') := by rw [← e, cj_cj]
    have hd := ih A' hc σ' hσ' τ' hτ'
    by_cases hxa : x = a
    · have e2 : σ * (swap v a * τ') = σ' * τ' := by
        have h : swap v a * σ' = σ' * swap v a := by
          rw [Equiv.mul_swap_eq_swap_mul, (mem_pmT.1 hσ').2.1 v hv', (mem_pmT.1 hσ').2.1 a ha']
        rw [e', hxa]; unfold cj
        rw [swap_self, ← Perm.one_def, one_mul, mul_one, h, mul_assoc, ← mul_assoc (swap v a), swap_mul_self, one_mul]
      rw [e2, ← hAA, cnt_edge ha' hv' hav hσ' hτ']
      refine dvd_add (hd l) ?_
      split_ifs with h
      · subst h; norm_num
      · exact dvd_zero _
    · have hxA' : x ∈ A' := mem_erase.2 ⟨hxa, mem_erase.2 ⟨hxv, hxA⟩⟩
      rw [e', insert_mul ha' hv' hav hσ' hτ' hxA', ← hAA]
      have h1 := cnt_insert ha' hv' hav hσ' hτ' hxA' l
      refine (Nat.dvd_add_left ?_).1 (h1 ▸ dvd_add (hd l) ?_)
      · split_ifs with h
        · rw [h]
        · exact dvd_zero _
      · split_ifs with h
        · rw [h]
        · exact dvd_zero _

theorem ty_edge {n : ℕ} (hA : A.card = 2 * n) {σ τ : Perm V} (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (hσ : σ ∈ pmT A)
    (hτ : τ ∈ pmT A) : ty (insert v (insert a A)) (σ * τ) = 1 ::ₘ ty A (σ * τ) := by
  have hon : On A (σ * τ) := on_mul hσ hτ
  have hon' : On (insert v (insert a A)) (σ * τ) := fun w hw => hon w fun h => hw (mem_insert_of_mem (mem_insert_of_mem h))
  ext l
  rw [count_ty hon', cnt_edge ha hv hav hσ hτ, Multiset.count_cons, count_ty hon]
  split_ifs with h
  · subst h; omega
  · simp

theorem ty_insert {n : ℕ} (hA : A.card = 2 * n) {σ τ : Perm V} (ha : a ∉ A) (hv : v ∉ A) (hav : a ≠ v) (hσ : σ ∈ pmT A)
    (hτ : τ ∈ pmT A) (hx : x ∈ A) (hg : On (insert v (insert a A)) (swap a x * (swap v (σ x) * (σ * τ)))) :
    ty (insert v (insert a A)) (swap a x * (swap v (σ x) * (σ * τ))) =
      (orb (σ * τ) x + 1) ::ₘ (ty A (σ * τ)).erase (orb (σ * τ) x) := by
  have hon : On A (σ * τ) := on_mul hσ hτ
  set L := orb (σ * τ) x with hL
  have hL0 : 0 < L := orb_pos _ _
  ext l
  have h1 := cnt_insert ha hv hav hσ hτ hx l
  have h2 := dvd_cnt n A hA σ hσ τ hτ l
  rw [← hL] at h1
  rw [count_ty hg, Multiset.count_cons]
  by_cases hl : l = L
  · subst hl
    rw [Multiset.count_erase_self, count_ty hon, if_neg (by omega)]
    rw [if_pos rfl, if_neg (by omega)] at h1
    obtain ⟨q, hq⟩ := h2
    rw [hq] at h1 ⊢
    rw [Nat.mul_div_cancel_left _ (by omega), add_zero]
    have h3 : cnt (insert v (insert a A)) (swap a x * (swap v (σ x) * (σ * τ))) L + 2 * L = 2 * L * q := by omega
    have h4 : cnt (insert v (insert a A)) (swap a x * (swap v (σ x) * (σ * τ))) L = 2 * L * (q - 1) := by
      rw [Nat.mul_sub, mul_one]; omega
    rw [h4, Nat.mul_div_cancel_left _ (by omega)]
  · rw [Multiset.count_erase_of_ne hl, count_ty hon]
    rw [if_neg hl, add_zero] at h1
    rw [h1]
    split_ifs with h3
    · subst h3
      obtain ⟨q, hq⟩ := h2
      rw [hq, ← mul_add_one, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    · simp

/-- A sum over the points, as a sum over the cycles. -/
theorem sum_orb {n : ℕ} (hA : A.card = 2 * n) {σ τ : Perm V} (hσ : σ ∈ pmT A) (hτ : τ ∈ pmT A) (F : ℕ → ℝ) :
    ∑ x ∈ A, F (orb (σ * τ) x) = ((ty A (σ * τ)).map fun j : ℕ => 2 * (j : ℝ) * F j).sum := by
  have hon : On A (σ * τ) := on_mul hσ hτ
  rw [← sum_fiberwise_of_maps_to (s := A) (t := Icc 1 A.card) (g := fun x => orb (σ * τ) x) fun x hx =>
    mem_Icc.2 ⟨orb_pos _ _, orb_le hon hx⟩]
  have hmap : ∀ (s : Finset ℕ) (c : ℕ → ℕ), ((∑ l ∈ s, Multiset.replicate (c l) l).map fun j : ℕ => 2 * (j : ℝ) * F j).sum =
      ∑ l ∈ s, (c l : ℝ) * (2 * l * F l) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | insert l s hl ih => rw [sum_insert hl, sum_insert hl, Multiset.map_add, Multiset.sum_add, ih]; simp
  unfold ty
  rw [hmap]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  have h1 : (cnt A (σ * τ) l : ℝ) = (cnt A (σ * τ) l / (2 * l) : ℕ) * (2 * l) := by
    exact_mod_cast (Nat.div_mul_cancel (dvd_cnt n A hA σ hσ τ hτ l)).symm
  change (cnt A (σ * τ) l : ℝ) * F l = _
  rw [h1]; ring

/-- **The insertion process describes the pairs of matchings.** -/
theorem sum_pairs : ∀ (n : ℕ) (A : Finset V), A.card = 2 * n → ∀ f : Multiset ℕ → ℝ,
    ∑ τ ∈ pmT A, ∑ σ ∈ pmT A, f (ty A (σ * τ)) = urn n f := by
  intro n
  induction n with
  | zero =>
    intro A hA f
    have h0 : A = ∅ := card_eq_zero.1 (by omega)
    subst h0
    have h1 : pmT (∅ : Finset V) = {1} := by
      ext σ
      rw [mem_pmT, mem_singleton]
      constructor
      · rintro ⟨-, h, -⟩; exact Perm.ext fun v => h v (by simp)
      · rintro rfl; simp
    rw [h1]; simp [ty, urn]
  | succ n ih =>
    intro A hA f
    obtain ⟨v, hv⟩ : A.Nonempty := card_pos.1 (by omega)
    rw [← sum_fiberwise_of_maps_to (s := pmT A) (t := A.erase v) (g := fun τ => τ v) fun τ hτ =>
      mem_erase.2 ⟨((mem_pmT.1 hτ).2.2 v hv).symm, pm_apply_mem hτ hv⟩]
    have key : ∀ a ∈ A.erase v, ∑ τ ∈ (pmT A).filter (fun τ => τ v = a), ∑ σ ∈ pmT A, f (ty A (σ * τ)) =
        urn n (ins f) := by
      intro a ha
      obtain ⟨hav, haA⟩ := mem_erase.1 ha
      set A' := (A.erase v).erase a with hA'
      have ha' : a ∉ A' := by simp [A']
      have hv' : v ∉ A' := by simp [A']
      have hAe : insert a A' = A.erase v := insert_erase ha
      have hAA : insert v (insert a A') = A := by rw [hAe, insert_erase hv]
      have hc : A'.card = 2 * n := by
        rw [hA', card_erase_of_mem ha, card_erase_of_mem hv]; omega
      rw [← ih A' hc (ins f)]
      have e1 := sum_pmT_edge ha' hv' hav fun τ => ∑ σ ∈ pmT A, f (ty A (σ * τ))
      rw [hAA] at e1
      rw [e1]
      refine sum_congr rfl fun τ hτ => ?_
      rw [sum_pmT_partner hv haA hav, ← hAe, sum_insert ha']
      have e2 : ∀ F : Perm V → ℝ, ∑ σ ∈ (pmT A).filter (fun σ => σ v = a), F σ = ∑ σ ∈ pmT A', F (swap v a * σ) := by
        intro F
        have := sum_pmT_edge ha' hv' hav F
        rwa [hAA] at this
      simp only [e2]
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun σ hσ => ?_
      have hon : On A' (σ * τ) := on_mul hσ hτ
      unfold ins
      congr 1
      · have e3 : cj a a (swap v a * σ) * (swap v a * τ) = σ * τ := by
          have h : swap v a * σ = σ * swap v a := by
            rw [Equiv.mul_swap_eq_swap_mul, (mem_pmT.1 hσ).2.1 v hv', (mem_pmT.1 hσ).2.1 a ha']
          unfold cj
          rw [swap_self, ← Perm.one_def, one_mul, mul_one, h, mul_assoc, ← mul_assoc (swap v a), swap_mul_self, one_mul]
        rw [e3, ← hAA, ty_edge hc ha' hv' hav hσ hτ]
      · rw [← sum_orb hc hσ hτ fun j => f ((j + 1) ::ₘ (ty A' (σ * τ)).erase j)]
        refine sum_congr rfl fun x hx => ?_
        have hxA : x ∈ A := mem_of_mem_erase (mem_of_mem_erase hx)
        have hmem1 := (swap_mul_mem ha' hv' hav hσ).1
        have hmem2 := (swap_mul_mem ha' hv' hav hτ).1
        rw [hAA] at hmem1 hmem2
        have hg := on_mul (cj_mem haA hxA hmem1) hmem2
        rw [insert_mul ha' hv' hav hσ hτ hx] at hg ⊢
        rw [← hAA] at hg ⊢
        rw [ty_insert hc ha' hv' hav hσ hτ hx hg]
    rw [sum_congr rfl key, sum_const, card_erase_of_mem hv, hA, urn, nsmul_eq_mul]
    congr 1
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; push_cast; ring

end Schedules
