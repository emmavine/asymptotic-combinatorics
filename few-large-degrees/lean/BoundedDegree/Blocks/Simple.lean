module

public import BoundedDegree.Blocks.Typical
public import BoundedDegree.Blocks.Pairs
public import BoundedDegree.Small.Product

@[expose] public section

/-!
# Typical families and the probability of being simple (Propositions XI.3 and XI.5)

The statistics of one vertex are the numbers `n(γ)` of places with label `γ` and `c(γ, γ')` of ordered pairs of
distinct places with labels `γ`, `γ'`. A family is typical if the sums over the vertices are within `1 ± η` of their
means; then the probability that a configuration is simple is at most `exp (- A + o(1))`.
-/

namespace BoundedDegree.Blocks

open Finset Equiv BoundedDegree.Small
open scoped Classical Nat

noncomputable section

variable {N t k σ : ℕ}

/-! ## Statistics of one vertex -/

/-- The places of a vertex. -/
abbrev Pl (t k σ : ℕ) := Fin t × (Fin k × Fin σ)

/-- The permutations of one vertex. -/
abbrev Om (t k σ : ℕ) := Fin t → Perm (Fin k × Fin σ)

/-- The labels of the cells. -/
abbrev Lb (t k : ℕ) := Fin t × (Fin k × Fin k)

/-- The label of a place. -/
def lab (τ : Om t k σ) (p : Pl t k σ) : Lb t k := (p.1, (p.2.1, (τ p.1 p.2).1))

lemma cm_eq (π : Fam N t k σ) (h : Half N t k σ) : cm π h = lab (π h.1) h.2 := rfl

/-- The places with label `c`. -/
def nset (τ : Om t k σ) (c : Lb t k) : Finset (Pl t k σ) := univ.filter fun p => lab τ p = c

/-- The pairs of distinct places with labels `c`, `c'`. -/
def cpairs (τ : Om t k σ) (c c' : Lb t k) : Finset (Pl t k σ × Pl t k σ) :=
  univ.filter fun x => x.1 ≠ x.2 ∧ lab τ x.1 = c ∧ lab τ x.2 = c'

lemma card_nset_le (τ : Om t k σ) (c : Lb t k) : (nset τ c).card ≤ σ := by
  have : nset τ c ⊆ (univ : Finset (Fin σ)).image fun x => (c.1, (c.2.1, x)) := by
    intro p hp
    have h := (mem_filter.1 hp).2
    refine mem_image.2 ⟨p.2.2, mem_univ _, ?_⟩
    subst h
    rfl
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_fin]

lemma card_cpairs_le (τ : Om t k σ) (c c' : Lb t k) : (cpairs τ c c').card ≤ σ * σ := by
  have : cpairs τ c c' ⊆ nset τ c ×ˢ nset τ c' := by
    intro x hx
    obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hx
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
  refine (card_le_card this).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (card_nset_le _ _) (card_nset_le _ _)

/-! ## Means -/

lemma card_one (hs : 0 < k * σ) (a b : Fin k × Fin σ) :
    (univ.filter fun π : Perm (Fin k × Fin σ) => π a = b).card * (k * σ) = (k * σ)! := by
  have h := OneFactorizations.GaussEstimate.card_one_value (pe k σ a) (pe k σ b)
  have e : (univ.filter fun π : Perm (Fin k × Fin σ) => π a = b).card
      = (univ.filter fun π : Perm (Fin (k * σ)) => π (pe k σ a) = pe k σ b).card := by
    refine card_equiv (pe k σ).permCongr fun π => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      (pe k σ).injective.eq_iff]
  rw [e]; exact h

lemma card_two {a b c d : Fin k × Fin σ} (hab : a ≠ b) (hcd : c ≠ d) :
    (univ.filter fun π : Perm (Fin k × Fin σ) => π a = c ∧ π b = d).card * (k * σ * (k * σ - 1)) = (k * σ)! := by
  have h := OneFactorizations.GaussEstimate.card_two_values (k := k * σ) (i := pe k σ a) (i' := pe k σ b)
    (j := pe k σ c) (j' := pe k σ d) (fun h => hab ((pe k σ).injective h)) (fun h => hcd ((pe k σ).injective h))
  have e : (univ.filter fun π : Perm (Fin k × Fin σ) => π a = c ∧ π b = d).card
      = (univ.filter fun π : Perm (Fin (k * σ)) => π (pe k σ a) = pe k σ c ∧ π (pe k σ b) = pe k σ d).card := by
    refine card_equiv (pe k σ).permCongr fun π => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      (pe k σ).injective.eq_iff]
  rw [e]; exact h

/-- The places of the class `l`. -/
def cls (σ : ℕ) (l : Fin k) : Finset (Fin k × Fin σ) := univ.filter fun p => p.1 = l

lemma cls_eq (l : Fin k) : cls σ l = (univ : Finset (Fin σ)).image fun x => (l, x) := by
  ext ⟨i, x⟩
  simp [cls, eq_comm]

lemma card_cls (l : Fin k) : (cls σ l).card = σ := by
  rw [cls_eq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, Fintype.card_fin]

lemma prob_one (hs : 0 < k * σ) (a : Fin k × Fin σ) (l : Fin k) :
    ((univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l).card : ℝ) = (k * σ)! * σ / (k * σ : ℕ) := by
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l)
    (t := cls σ l) (f := fun π => π a) (fun π hπ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hπ).2⟩)
  have e : ∀ b ∈ cls σ l, ((((univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l).filter
      fun π => π a = b).card : ℕ) : ℝ) = (k * σ)! / (k * σ : ℕ) := by
    intro b hb
    have : ((univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l).filter fun π => π a = b)
        = univ.filter fun π : Perm (Fin k × Fin σ) => π a = b := by
      rw [filter_filter]
      refine filter_congr fun π _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [h]; exact (mem_filter.1 hb).2
    rw [this, eq_div_iff (by exact_mod_cast hs.ne')]
    exact_mod_cast card_one hs a b
  rw [h, Nat.cast_sum, sum_congr rfl e, sum_const, card_cls, nsmul_eq_mul]
  ring

lemma prob_two (hs : 2 ≤ k * σ) {a b : Fin k × Fin σ} (hab : a ≠ b) (l l' : Fin k) :
    ((univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l ∧ (π b).1 = l').card : ℝ)
      = (k * σ)! * (σ * (σ - if l = l' then 1 else 0)) / ((k * σ : ℕ) * ((k * σ : ℕ) - 1)) := by
  set S := (cls σ l ×ˢ cls σ l').filter fun x => x.1 ≠ x.2 with hS
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l ∧ (π b).1 = l')
    (t := S) (f := fun π => (π a, π b)) (fun π hπ => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hπ
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩,
        fun h => hab (π.injective h)⟩)
  have s2 : (2 : ℝ) ≤ (k * σ : ℕ) := by exact_mod_cast hs
  have den : ((k * σ : ℕ) : ℝ) * ((k * σ : ℕ) - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have e : ∀ x ∈ S, ((((univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l ∧ (π b).1 = l').filter
      fun π => (π a, π b) = x).card : ℕ) : ℝ) = (k * σ)! / ((k * σ : ℕ) * ((k * σ : ℕ) - 1)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨c1, c2⟩ := mem_product.1 hx1
    have : ((univ.filter fun π : Perm (Fin k × Fin σ) => (π a).1 = l ∧ (π b).1 = l').filter
        fun π => (π a, π b) = x) = univ.filter fun π : Perm (Fin k × Fin σ) => π a = x.1 ∧ π b = x.2 := by
      rw [filter_filter]
      refine filter_congr fun π _ => ?_
      rw [Prod.ext_iff]
      refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
      · rw [h.1]; exact (mem_filter.1 c1).2
      · rw [h.2]; exact (mem_filter.1 c2).2
    rw [this, eq_div_iff den]
    have c := card_two hab hx2
    have c' := congrArg (Nat.cast (R := ℝ)) c
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at c'
    exact c'
  have cS : (S.card : ℝ) = σ * (σ - if l = l' then 1 else 0) := by
    have h1 := card_filter_add_card_filter_not (s := cls σ l ×ˢ cls σ l') (fun x => x.1 = x.2)
    have h2 : ((cls σ l ×ˢ cls σ l').filter fun x => x.1 = x.2).card = if l = l' then σ else 0 := by
      split_ifs with hl
      · subst hl
        have : ((cls σ l ×ˢ cls σ l).filter fun x => x.1 = x.2) = (cls σ l).image fun p => (p, p) := by
          ext ⟨p, q⟩
          simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨h1, -⟩, rfl⟩; exact ⟨p, h1, rfl, rfl⟩
          · rintro ⟨r, hr, rfl, rfl⟩; exact ⟨⟨hr, hr⟩, rfl⟩
        rw [this, card_image_of_injective _ (fun p q h => (Prod.mk.inj h).1), card_cls]
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro ⟨p, q⟩ hp (rfl : p = q)
        obtain ⟨c1, c2⟩ := mem_product.1 hp
        exact hl ((mem_filter.1 c1).2.symm.trans (mem_filter.1 c2).2)
    have h3 : ((cls σ l ×ˢ cls σ l').filter fun x => ¬ x.1 = x.2) = S := rfl
    rw [h2, h3, card_product, card_cls, card_cls] at h1
    have h4 := congrArg (Nat.cast (R := ℝ)) h1
    rw [Nat.cast_add, Nat.cast_mul] at h4
    split_ifs with hl
    · rw [if_pos hl] at h4; linear_combination h4
    · rw [if_neg hl, Nat.cast_zero] at h4; linear_combination h4
  rw [h, Nat.cast_sum, sum_congr rfl e, sum_const, nsmul_eq_mul, cS]
  ring

/-- Sums over `Om` of a function of one block. -/
lemma sum_Om_one (ι : Fin t) (f : Perm (Fin k × Fin σ) → ℝ) :
    ∑ τ : Om t k σ, f (τ ι) = ((k * σ)! : ℝ) ^ (t - 1) * ∑ π, f π := by
  set g : Fin t → Perm (Fin k × Fin σ) → ℝ := fun j π => if j = ι then f π else 1 with hg
  have e : ∀ τ : Om t k σ, f (τ ι) = ∏ j, g j (τ j) := fun τ => by
    rw [hg]
    simp only
    rw [prod_ite_eq' univ ι (fun j => f (τ j)), if_pos (mem_univ _)]
  simp_rw [e]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ ι)]
  have a : ∑ π, g ι π = ∑ π, f π := by simp [hg]
  have b : ∏ j ∈ univ.erase ι, ∑ π, g j π = ((k * σ)! : ℝ) ^ (t - 1) := by
    have : ∀ j ∈ univ.erase ι, ∑ π, g j π = ((k * σ)! : ℝ) := by
      intro j hj
      simp [hg, (mem_erase.1 hj).1, Fintype.card_perm]
    rw [prod_congr rfl this, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [a, b, mul_comm]

lemma sum_Om_two {ι ι' : Fin t} (h : ι ≠ ι') (f f' : Perm (Fin k × Fin σ) → ℝ) :
    ∑ τ : Om t k σ, f (τ ι) * f' (τ ι') = ((k * σ)! : ℝ) ^ (t - 2) * ((∑ π, f π) * ∑ π, f' π) := by
  set g : Fin t → Perm (Fin k × Fin σ) → ℝ := fun j π => if j = ι then f π else if j = ι' then f' π else 1 with hg
  have m : ι' ∈ univ.erase ι := mem_erase.2 ⟨h.symm, mem_univ _⟩
  have split : ∀ F : Fin t → ℝ, ∏ j, F j = F ι * (F ι' * ∏ j ∈ (univ.erase ι).erase ι', F j) := fun F => by
    rw [mul_prod_erase (univ.erase ι) F m, mul_prod_erase univ F (mem_univ _)]
  have e : ∀ τ : Om t k σ, f (τ ι) * f' (τ ι') = ∏ j, g j (τ j) := fun τ => by
    rw [split fun j => g j (τ j)]
    have : ∏ j ∈ (univ.erase ι).erase ι', g j (τ j) = 1 := prod_eq_one fun j hj => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hj
      simp [hg, (mem_erase.1 h2).1, h1]
    rw [this, mul_one]
    simp [hg, h.symm]
  simp_rw [e]
  rw [← Fintype.prod_sum, split]
  have b : ∏ j ∈ (univ.erase ι).erase ι', ∑ π, g j π = ((k * σ)! : ℝ) ^ (t - 2) := by
    have : ∀ j ∈ (univ.erase ι).erase ι', ∑ π, g j π = ((k * σ)! : ℝ) := by
      intro j hj
      obtain ⟨h1, h2⟩ := mem_erase.1 hj
      simp [hg, (mem_erase.1 h2).1, h1, Fintype.card_perm]
    rw [prod_congr rfl this, prod_const, card_erase_of_mem m, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    congr 1
  have a1 : ∑ π, g ι π = ∑ π, f π := by simp [hg]
  have a2 : ∑ π, g ι' π = ∑ π, f' π := by simp [hg, h.symm]
  rw [a1, a2, b]
  ring

lemma card_Om : (Fintype.card (Om t k σ) : ℝ) = ((k * σ)! : ℝ) ^ t := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]

/-- The mean of `c(γ, γ')`. -/
def gm (k σ : ℕ) (c c' : Lb t k) : ℝ :=
  if c.1 = c'.1 then
    σ * (σ - if c.2.1 = c'.2.1 then 1 else 0) * (σ * (σ - if c.2.2 = c'.2.2 then 1 else 0))
      / ((k * σ : ℕ) * ((k * σ : ℕ) - 1))
  else (σ / k) ^ 2

lemma sum_nset (hs : 0 < k * σ) (c : Lb t k) :
    ∑ τ : Om t k σ, ((nset τ c).card : ℝ) = ((k * σ)! : ℝ) ^ t * (σ / k) := by
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hs).ne'
  have σR : (σ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hs).ne'
  have e : ∀ τ : Om t k σ, ((nset τ c).card : ℝ)
      = ∑ x ∈ cls σ c.2.1, if (τ c.1 x).1 = c.2.2 then (1 : ℝ) else 0 := by
    intro τ
    have : nset τ c = ((cls σ c.2.1).filter fun x => (τ c.1 x).1 = c.2.2).image fun x => (c.1, x) := by
      ext ⟨ι, x⟩
      simp only [nset, cls, lab, mem_filter, mem_univ, true_and, mem_image, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        subst h1
        exact ⟨x, ⟨h2, h3⟩, rfl, rfl, rfl⟩
      · rintro ⟨y, ⟨h2, h3⟩, h1, h4, h5⟩
        have : y = x := Prod.ext h4 h5
        subst this h1
        exact ⟨rfl, h2, h3⟩
    rw [this, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_filter, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  simp_rw [e]
  rw [sum_comm]
  have one : ∀ x ∈ cls σ c.2.1, ∑ τ : Om t k σ, (if (τ c.1 x).1 = c.2.2 then (1 : ℝ) else 0)
      = ((k * σ)! : ℝ) ^ t / k := by
    intro x _
    rw [sum_Om_one c.1 (fun π => if (π x).1 = c.2.2 then (1 : ℝ) else 0), sum_boole, prob_one hs]
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by have := c.1.pos; omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
  rw [sum_congr rfl one, sum_const, card_cls, nsmul_eq_mul]
  ring

lemma card_cpairs_eq (τ : Om t k σ) (c c' : Lb t k) :
    ((cpairs τ c c').card : ℝ)
      = ∑ x ∈ cls σ c.2.1, ∑ y ∈ cls σ c'.2.1,
          if (c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2 then (1 : ℝ) else 0 := by
  have : cpairs τ c c' = ((cls σ c.2.1 ×ˢ cls σ c'.2.1).filter fun q =>
      (c.1, q.1) ≠ (c'.1, q.2) ∧ (τ c.1 q.1).1 = c.2.2 ∧ (τ c'.1 q.2).1 = c'.2.2).image
        fun q => ((c.1, q.1), (c'.1, q.2)) := by
    refine Finset.ext fun z => ?_
    obtain ⟨⟨ι, x⟩, ⟨ι', y⟩⟩ := z
    unfold cpairs cls
    rw [mem_filter, mem_image]
    simp only [lab, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨a1, A⟩ := Prod.ext_iff.1 h1
      obtain ⟨b1, B⟩ := Prod.ext_iff.1 h2
      obtain ⟨a2, a3⟩ := Prod.ext_iff.1 A
      obtain ⟨b2, b3⟩ := Prod.ext_iff.1 B
      simp only at a1 a2 a3 b1 b2 b3
      subst a1 b1
      exact ⟨(x, y), ⟨⟨a2, b2⟩, h0, a3, b3⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨a2, b2⟩, h0, a3, b3⟩, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2 h0 a2 b2 a3 b3
      obtain ⟨q1, q2⟩ := Prod.ext_iff.1 h1
      obtain ⟨q3, q4⟩ := Prod.ext_iff.1 h2
      simp only at q1 q2 q3 q4
      subst q1 q2 q3 q4
      refine ⟨h0, ?_, ?_⟩
      · rw [a2, a3]
      · rw [b2, b3]
  rw [this, card_image_of_injective, card_filter, Nat.cast_sum, sum_product]
  · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> simp
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2

lemma sum_cpairs (hs : 2 ≤ k * σ) (c c' : Lb t k) :
    ∑ τ : Om t k σ, ((cpairs τ c c').card : ℝ) = ((k * σ)! : ℝ) ^ t * gm k σ c c' := by
  have s0 : 0 < k * σ := by omega
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right s0).ne'
  have σR : (σ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left s0).ne'
  have s2 : (2 : ℝ) ≤ (k * σ : ℕ) := by exact_mod_cast hs
  simp_rw [card_cpairs_eq]
  rw [sum_comm]
  simp_rw [fun x => sum_comm (s := (univ : Finset (Om t k σ))) (t := cls σ c'.2.1)
    (f := fun τ y => if (c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2 then (1 : ℝ) else 0)]
  unfold gm
  by_cases hι : c.1 = c'.1
  swap
  · rw [if_neg hι]
    have two : ∀ x ∈ cls σ c.2.1, ∀ y ∈ cls σ c'.2.1,
        ∑ τ : Om t k σ, (if (c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2 then (1 : ℝ) else 0)
          = ((k * σ)! : ℝ) ^ t / k ^ 2 := by
      intro x _ y _
      have ne : (c.1, x) ≠ (c'.1, y) := fun h => hι (Prod.mk.inj h).1
      have e : ∀ τ : Om t k σ, (if (c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2
          then (1 : ℝ) else 0)
          = (fun π : Perm (Fin k × Fin σ) => if (π x).1 = c.2.2 then (1 : ℝ) else 0) (τ c.1)
            * (fun π : Perm (Fin k × Fin σ) => if (π y).1 = c'.2.2 then (1 : ℝ) else 0) (τ c'.1) := by
        intro τ
        simp only [ne, ne_eq, not_false_eq_true, true_and, ite_zero_mul_ite_zero, mul_one]
      rw [sum_congr rfl fun τ _ => e τ]
      refine (sum_Om_two hι (fun π => if (π x).1 = c.2.2 then (1 : ℝ) else 0)
        (fun π => if (π y).1 = c'.2.2 then (1 : ℝ) else 0)).trans ?_
      rw [sum_boole, sum_boole, prob_one s0, prob_one s0]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by
        have := c.1.isLt; have := c'.1.isLt
        have := Fin.val_ne_of_ne hι; omega⟩
      rw [Nat.add_sub_cancel, pow_add]
      push_cast
      field_simp
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => two x hx y hy]
    simp only [sum_const, card_cls, nsmul_eq_mul]
    field_simp
  · rw [if_pos hι]
    have two : ∀ x ∈ cls σ c.2.1, ∀ y ∈ cls σ c'.2.1,
        ∑ τ : Om t k σ, (if (c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2 then (1 : ℝ) else 0)
          = if x ≠ y then ((k * σ)! : ℝ) ^ t * (σ * (σ - if c.2.2 = c'.2.2 then 1 else 0))
              / ((k * σ : ℕ) * ((k * σ : ℕ) - 1)) else 0 := by
      intro x _ y _
      have ne : (c.1, x) ≠ (c'.1, y) ↔ x ≠ y := by
        rw [← hι, ne_eq, Prod.mk.injEq]; simp
      split_ifs with hxy
      all_goals first
        | (have : ∀ τ : Om t k σ, ¬((c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2) :=
             fun τ h => hxy (ne.1 h.1)
           exact sum_eq_zero fun τ _ => if_neg (this τ))
        | (have e : ∀ τ : Om t k σ, (if (c.1, x) ≠ (c'.1, y) ∧ (τ c.1 x).1 = c.2.2 ∧ (τ c'.1 y).1 = c'.2.2
               then (1 : ℝ) else 0)
               = (fun π : Perm (Fin k × Fin σ) => if (π x).1 = c.2.2 ∧ (π y).1 = c'.2.2 then (1 : ℝ) else 0) (τ c.1) := by
             intro τ
             have n1 : (c.1, x) ≠ (c'.1, y) := ne.2 (by assumption)
             rw [← hι] at n1
             simp only [n1, ne_eq, not_false_eq_true, true_and, ← hι]
           rw [sum_congr rfl fun τ _ => e τ,
             sum_Om_one c.1 (fun π => if (π x).1 = c.2.2 ∧ (π y).1 = c'.2.2 then (1 : ℝ) else 0),
             sum_boole, prob_two hs (by assumption)]
           obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by have := c.1.pos; omega⟩
           rw [Nat.add_sub_cancel, pow_succ]
           split_ifs <;> ring)
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => two x hx y hy]
    have cnt : ∀ (V : ℝ), ∑ x ∈ cls σ c.2.1, ∑ y ∈ cls σ c'.2.1, (if x ≠ y then V else 0)
        = σ * (σ - if c.2.1 = c'.2.1 then 1 else 0) * V := by
      intro V
      have : ∀ x ∈ cls σ c.2.1, ∑ y ∈ cls σ c'.2.1, (if x ≠ y then V else 0)
          = (σ - if c.2.1 = c'.2.1 then 1 else 0) * V := by
        intro x hx
        have e : ∀ y ∈ cls σ c'.2.1, (if x ≠ y then V else 0) = V - if x = y then V else 0 := by
          intro y _
          by_cases h : x = y
          · simp [h]
          · simp [h]
        have m : x ∈ cls σ c'.2.1 ↔ c.2.1 = c'.2.1 := by
          rw [cls, mem_filter]
          simp [(mem_filter.1 hx).2]
        rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_cls, sum_ite_eq (cls σ c'.2.1) x (fun _ => V),
          nsmul_eq_mul, sub_mul]
        congr 1
        by_cases h : c.2.1 = c'.2.1
        · rw [if_pos (m.2 h), if_pos h, one_mul]
        · rw [if_neg (fun hx => h (m.1 hx)), if_neg h, zero_mul]
      rw [sum_congr rfl this, sum_const, card_cls, nsmul_eq_mul, mul_assoc]
    rw [cnt]
    ring

/-! ## Typical families -/

/-- All cells and all pairs of cells are close to their means. -/
def Typ (η : ℝ) (π : Fam N t k σ) : Prop :=
  (∀ c : Lb t k, |∑ v, ((nset (π v) c).card : ℝ) - N * (σ / k)| ≤ η * (N * (σ / k))) ∧
    ∀ c c' : Lb t k, |∑ v, ((cpairs (π v) c c').card : ℝ) - N * gm k σ c c'| ≤ η * (N * gm k σ c c')

lemma gm_nonneg (hs : 2 ≤ k * σ) (c c' : Lb t k) : 0 ≤ gm k σ c c' := by
  have s0 : 0 < k * σ := by omega
  have h := sum_cpairs (t := t) hs c c'
  have F : (0 : ℝ) < ((k * σ)! : ℝ) ^ t := pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  have : 0 ≤ ((k * σ)! : ℝ) ^ t * gm k σ c c' := h ▸ sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_right this F

/-- A statistic whose mean is `0` or at least `1 / s²` deviates rarely. -/
lemma card_dev (hs : 2 ≤ k * σ) {f : Om t k σ → ℝ} {μ η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hN : 0 < N)
    (hf0 : ∀ τ, 0 ≤ f τ) (hfB : ∀ τ, f τ ≤ ((k * σ : ℕ) : ℝ) ^ 2) (hm : ∑ τ, f τ = ((k * σ)! : ℝ) ^ t * μ)
    (hμ : μ = 0 ∨ 1 / ((k * σ : ℕ) : ℝ) ^ 2 ≤ μ) :
    ((univ.filter fun π : Fam N t k σ => ¬ |∑ v, f (π v) - N * μ| ≤ η * (N * μ)).card : ℝ)
      ≤ ((k * σ)! : ℝ) ^ (t * N) * (2 * Real.exp (-(η ^ 2 * N / (4 * ((k * σ : ℕ) : ℝ) ^ 8)))) := by
  have F : (0 : ℝ) < ((k * σ)! : ℝ) ^ t := pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k * σ by omega)
  rcases hμ with h0 | h1
  · have z : ∀ τ, f τ = 0 := by
      intro τ
      rw [h0, mul_zero] at hm
      exact (sum_eq_zero_iff_of_nonneg fun τ _ => hf0 τ).1 hm τ (mem_univ _)
    have : (univ.filter fun π : Fam N t k σ => ¬ |∑ v, f (π v) - N * μ| ≤ η * (N * μ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro π _
      simp [z, h0]
    rw [this, card_empty, Nat.cast_zero]
    positivity
  · have me : mean f = μ := by
      unfold mean
      rw [hm, card_Om, mul_div_cancel_left₀ _ F.ne']
    have h := card_dev_le N f (B := ((k * σ : ℕ) : ℝ) ^ 2) (η := η) (by positivity) hη hη1 hf0 hfB hN
    rw [me, card_Om, ← pow_mul] at h
    simp only [not_le]
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
      (pow_nonneg (Nat.cast_nonneg _) _))
    rw [neg_le_neg_iff]
    have e : η ^ 2 * N / (4 * ((k * σ : ℕ) : ℝ) ^ 8)
        = η ^ 2 * N * (1 / ((k * σ : ℕ) : ℝ) ^ 2) ^ 2 / (4 * (((k * σ : ℕ) : ℝ) ^ 2) ^ 2) := by
      field_simp
    rw [e]
    have : (0 : ℝ) ≤ 1 / ((k * σ : ℕ) : ℝ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this h1 2) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      (by positivity)

lemma gm_zero_or (hs : 2 ≤ k * σ) (c c' : Lb t k) :
    gm k σ c c' = 0 ∨ 1 / ((k * σ : ℕ) : ℝ) ^ 2 ≤ gm k σ c c' := by
  have s0 : 0 < k * σ := by omega
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_mul_pos_right s0
  have σR : (1 : ℝ) ≤ σ := by exact_mod_cast Nat.pos_of_mul_pos_left s0
  have s2 : (2 : ℝ) ≤ (k * σ : ℕ) := by exact_mod_cast hs
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by linarith
  unfold gm
  by_cases h : c.1 = c'.1
  swap
  · rw [if_neg h]
    right
    have e : ((σ : ℝ) / k) ^ 2 = (σ : ℝ) ^ 4 / ((k * σ : ℕ) : ℝ) ^ 2 := by
      push_cast; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (one_le_pow₀ σR) (sq_nonneg _)
  · rw [if_pos h]
    have pos : ∀ (b : Prop) [Decidable b], (σ : ℝ) * (σ - if b then 1 else 0) = 0
        ∨ 1 ≤ (σ : ℝ) * (σ - if b then 1 else 0) := by
      intro b _
      split_ifs
      · rcases eq_or_lt_of_le (show 1 ≤ σ from Nat.pos_of_mul_pos_left s0) with h1 | h1
        · left; rw [← h1]; norm_num
        · right
          have : (2 : ℝ) ≤ σ := by exact_mod_cast h1
          nlinarith
      · right; rw [sub_zero]; nlinarith
    have den : (0 : ℝ) < ((k * σ : ℕ) : ℝ) * (((k * σ : ℕ) : ℝ) - 1) := mul_pos sR (by linarith)
    have dle : ((k * σ : ℕ) : ℝ) * (((k * σ : ℕ) : ℝ) - 1) ≤ ((k * σ : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) sR.le
    rcases pos (c.2.1 = c'.2.1) with a | a
    · left; rw [a, zero_mul, zero_div]
    rcases pos (c.2.2 = c'.2.2) with b | b
    · left; rw [b, mul_zero, zero_div]
    right
    exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (one_le_mul_of_one_le_of_one_le a b) den dle

/-- The atypical families are few. -/
lemma card_atypical (hs : 2 ≤ k * σ) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hN : 0 < N) :
    ((univ.filter fun π : Fam N t k σ => ¬ Typ η π).card : ℝ)
      ≤ (Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ) *
        (((k * σ)! : ℝ) ^ (t * N) * (2 * Real.exp (-(η ^ 2 * N / (4 * ((k * σ : ℕ) : ℝ) ^ 8))))) := by
  have s0 : 0 < k * σ := by omega
  set W := ((k * σ)! : ℝ) ^ (t * N) * (2 * Real.exp (-(η ^ 2 * N / (4 * ((k * σ : ℕ) : ℝ) ^ 8)))) with hW
  have sR : (1 : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast s0
  have σs : σ ≤ k * σ := Nat.le_mul_of_pos_left σ (Nat.pos_of_mul_pos_right s0)
  have A : ∀ c : Lb t k, ((univ.filter fun π : Fam N t k σ =>
      ¬ |∑ v, ((nset (π v) c).card : ℝ) - N * (σ / k)| ≤ η * (N * (σ / k))).card : ℝ) ≤ W := by
    intro c
    refine card_dev (f := fun τ => ((nset τ c).card : ℝ)) hs hη hη1 hN (fun _ => Nat.cast_nonneg _)
      (fun τ => ?_) (sum_nset s0 c) (Or.inr ?_)
    · have h : (nset τ c).card ≤ (k * σ) ^ 2 :=
        (card_nset_le τ c).trans (σs.trans (Nat.le_self_pow two_ne_zero _))
      exact_mod_cast h
    · have kR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_mul_pos_right s0
      have σR : (1 : ℝ) ≤ σ := by exact_mod_cast Nat.pos_of_mul_pos_left s0
      rw [div_le_div_iff₀ (by positivity) kR, one_mul]
      push_cast
      have k1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_mul_pos_right s0
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (σ : ℝ) ^ 3 := one_le_pow₀ σR
      have := mul_le_mul h1 h2 zero_le_one (sq_nonneg _)
      calc (k : ℝ) = k * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ 2 * (σ : ℝ) ^ 3 := this
        _ = σ * ((k : ℝ) * σ) ^ 2 := by ring
  have B : ∀ cc : Lb t k × Lb t k, ((univ.filter fun π : Fam N t k σ =>
      ¬ |∑ v, ((cpairs (π v) cc.1 cc.2).card : ℝ) - N * gm k σ cc.1 cc.2| ≤ η * (N * gm k σ cc.1 cc.2)).card : ℝ)
        ≤ W := by
    intro cc
    refine card_dev (f := fun τ => ((cpairs τ cc.1 cc.2).card : ℝ)) hs hη hη1 hN (fun _ => Nat.cast_nonneg _)
      (fun τ => ?_) (sum_cpairs hs _ _) (gm_zero_or hs _ _)
    have h : (cpairs τ cc.1 cc.2).card ≤ (k * σ) ^ 2 := by
      rw [sq]; exact (card_cpairs_le τ _ _).trans (Nat.mul_le_mul σs σs)
    exact_mod_cast h
  have sub : (univ.filter fun π : Fam N t k σ => ¬ Typ η π)
      ⊆ (univ.biUnion fun c : Lb t k => univ.filter fun π : Fam N t k σ =>
          ¬ |∑ v, ((nset (π v) c).card : ℝ) - N * (σ / k)| ≤ η * (N * (σ / k)))
        ∪ (univ.biUnion fun cc : Lb t k × Lb t k => univ.filter fun π : Fam N t k σ =>
          ¬ |∑ v, ((cpairs (π v) cc.1 cc.2).card : ℝ) - N * gm k σ cc.1 cc.2| ≤ η * (N * gm k σ cc.1 cc.2)) := by
    intro π hπ
    have h := (mem_filter.1 hπ).2
    unfold Typ at h
    rw [not_and_or, not_forall, not_forall] at h
    rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact mem_union_left _ (mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩)
    · obtain ⟨c', hc'⟩ := not_forall.1 hc
      exact mem_union_right _ (mem_biUnion.2 ⟨(c, c'), mem_univ _, mem_filter.2 ⟨mem_univ _, hc'⟩⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  refine ((Nat.cast_le (α := ℝ)).2 le).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  refine (add_le_add (sum_le_sum fun c _ => A c) (sum_le_sum fun cc _ => B cc)).trans_eq ?_
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_prod (Lb t k) (Lb t k), nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end

end BoundedDegree.Blocks
