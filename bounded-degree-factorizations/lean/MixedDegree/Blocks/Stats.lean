module

public import MixedDegree.Blocks.Family

@[expose] public section

/-!
# Statistics of one vertex and typical families (XI.5) with mixed degrees
-/

namespace MixedDegree.Blocks

open Finset Equiv
open scoped Classical Nat

noncomputable section

variable {N t : ℕ} {m : Fin t → ℕ} {a : (ι : Fin t) → Fin (m ι) → ℕ}

/-- The places of a vertex. -/
abbrev Vp (a : (ι : Fin t) → Fin (m ι) → ℕ) := Σ ι, Pl (a ι)

/-- The permutations of one vertex. -/
abbrev Om (a : (ι : Fin t) → Fin (m ι) → ℕ) := (ι : Fin t) → Perm (Pl (a ι))

/-- The size of the block `ι`. -/
abbrev sz (a : (ι : Fin t) → Fin (m ι) → ℕ) (ι : Fin t) : ℕ := ∑ i, a ι i

/-- The total size. -/
abbrev tz (a : (ι : Fin t) → Fin (m ι) → ℕ) : ℕ := ∑ ι, sz a ι

/-- The label of a place. -/
def lab (τ : Om a) (p : Vp a) : Lb m := ⟨p.1, (p.2.1, (τ p.1 p.2).1)⟩

lemma cm_eq (π : Fam N a) (h : Half N a) : cm π h = lab (π h.1) h.2 := rfl

/-- The places with label `c`. -/
def nset (τ : Om a) (c : Lb m) : Finset (Vp a) := univ.filter fun p => lab τ p = c

/-- The pairs of distinct places with labels `c`, `c'`. -/
def cpairs (τ : Om a) (c c' : Lb m) : Finset (Vp a × Vp a) :=
  univ.filter fun x => x.1 ≠ x.2 ∧ lab τ x.1 = c ∧ lab τ x.2 = c'

/-! ## One block -/

section One

variable {k : ℕ} {b : Fin k → ℕ}

lemma card_one (x y : Pl b) :
    (univ.filter fun π : Perm (Pl b) => π x = y).card * (∑ i, b i) = (∑ i, b i)! := by
  have h := OneFactorizations.GaussEstimate.card_one_value (pe b x) (pe b y)
  have e : (univ.filter fun π : Perm (Pl b) => π x = y).card
      = (univ.filter fun π : Perm (Fin (∑ i, b i)) => π (pe b x) = pe b y).card := by
    refine card_equiv (pe b).permCongr fun π => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      (pe b).injective.eq_iff]
  rw [e]; exact h

lemma card_two {x y z w : Pl b} (hxy : x ≠ y) (hzw : z ≠ w) :
    (univ.filter fun π : Perm (Pl b) => π x = z ∧ π y = w).card * ((∑ i, b i) * ((∑ i, b i) - 1))
      = (∑ i, b i)! := by
  have h := OneFactorizations.GaussEstimate.card_two_values (k := ∑ i, b i) (i := pe b x) (i' := pe b y)
    (j := pe b z) (j' := pe b w) (fun h => hxy ((pe b).injective h)) (fun h => hzw ((pe b).injective h))
  have e : (univ.filter fun π : Perm (Pl b) => π x = z ∧ π y = w).card
      = (univ.filter fun π : Perm (Fin (∑ i, b i)) => π (pe b x) = pe b z ∧ π (pe b y) = pe b w).card := by
    refine card_equiv (pe b).permCongr fun π => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      (pe b).injective.eq_iff]
  rw [e]; exact h

/-- The places of the class `l`. -/
def cls (b : Fin k → ℕ) (l : Fin k) : Finset (Pl b) := univ.filter fun p => p.1 = l

lemma cls_eq (l : Fin k) : cls b l = (univ : Finset (Fin (b l))).image fun x => ⟨l, x⟩ := by
  ext ⟨i, x⟩
  simp only [cls, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro rfl
    exact ⟨x, rfl⟩
  · rintro ⟨y, h⟩
    exact (congrArg Sigma.fst h).symm

lemma card_cls (l : Fin k) : (cls b l).card = b l := by
  rw [cls_eq, card_image_of_injective _ sigma_mk_injective, card_univ, Fintype.card_fin]

lemma prob_one (hs : 0 < ∑ i, b i) (x : Pl b) (l : Fin k) :
    ((univ.filter fun π : Perm (Pl b) => (π x).1 = l).card : ℝ) = (∑ i, b i)! * b l / (∑ i, b i : ℕ) := by
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun π : Perm (Pl b) => (π x).1 = l)
    (t := cls b l) (f := fun π => π x) (fun π hπ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hπ).2⟩)
  have e : ∀ y ∈ cls b l, ((((univ.filter fun π : Perm (Pl b) => (π x).1 = l).filter
      fun π => π x = y).card : ℕ) : ℝ) = (∑ i, b i)! / (∑ i, b i : ℕ) := by
    intro y hy
    have : ((univ.filter fun π : Perm (Pl b) => (π x).1 = l).filter fun π => π x = y)
        = univ.filter fun π : Perm (Pl b) => π x = y := by
      rw [filter_filter]
      refine filter_congr fun π _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [h]; exact (mem_filter.1 hy).2
    rw [this, eq_div_iff (by exact_mod_cast hs.ne')]
    exact_mod_cast card_one x y
  rw [h, Nat.cast_sum, sum_congr rfl e, sum_const, card_cls, nsmul_eq_mul]
  ring

lemma prob_two (hs : 2 ≤ ∑ i, b i) {x y : Pl b} (hxy : x ≠ y) (l l' : Fin k) :
    ((univ.filter fun π : Perm (Pl b) => (π x).1 = l ∧ (π y).1 = l').card : ℝ)
      = (∑ i, b i)! * (b l * ((b l' : ℝ) - if l = l' then 1 else 0))
        / ((∑ i, b i : ℕ) * ((∑ i, b i : ℕ) - 1)) := by
  set S := (cls b l ×ˢ cls b l').filter fun z => z.1 ≠ z.2 with hS
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun π : Perm (Pl b) => (π x).1 = l ∧ (π y).1 = l')
    (t := S) (f := fun π => (π x, π y)) (fun π hπ => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hπ
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩,
        fun h => hxy (π.injective h)⟩)
  have s2 : (2 : ℝ) ≤ (∑ i, b i : ℕ) := by exact_mod_cast hs
  have den : ((∑ i, b i : ℕ) : ℝ) * ((∑ i, b i : ℕ) - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have e : ∀ z ∈ S, ((((univ.filter fun π : Perm (Pl b) => (π x).1 = l ∧ (π y).1 = l').filter
      fun π => (π x, π y) = z).card : ℕ) : ℝ) = (∑ i, b i)! / ((∑ i, b i : ℕ) * ((∑ i, b i : ℕ) - 1)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨c1, c2⟩ := mem_product.1 hz1
    have : ((univ.filter fun π : Perm (Pl b) => (π x).1 = l ∧ (π y).1 = l').filter
        fun π => (π x, π y) = z) = univ.filter fun π : Perm (Pl b) => π x = z.1 ∧ π y = z.2 := by
      rw [filter_filter]
      refine filter_congr fun π _ => ?_
      rw [Prod.ext_iff]
      refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
      · rw [h.1]; exact (mem_filter.1 c1).2
      · rw [h.2]; exact (mem_filter.1 c2).2
    rw [this, eq_div_iff den]
    have c := card_two hxy hz2
    have c' := congrArg (Nat.cast (R := ℝ)) c
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at c'
    exact c'
  have cS : (S.card : ℝ) = b l * ((b l' : ℝ) - if l = l' then 1 else 0) := by
    have h1 := card_filter_add_card_filter_not (s := cls b l ×ˢ cls b l') (fun z => z.1 = z.2)
    have h2 : ((cls b l ×ˢ cls b l').filter fun z => z.1 = z.2).card = if l = l' then b l else 0 := by
      split_ifs with hl
      · subst hl
        have : ((cls b l ×ˢ cls b l).filter fun z => z.1 = z.2) = (cls b l).image fun p => (p, p) := by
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
    have h3 : ((cls b l ×ˢ cls b l').filter fun z => ¬ z.1 = z.2) = S := rfl
    rw [h2, h3, card_product, card_cls, card_cls] at h1
    have h4 := congrArg (Nat.cast (R := ℝ)) h1
    rw [Nat.cast_add, Nat.cast_mul] at h4
    split_ifs with hl
    · rw [if_pos hl, hl] at h4
      rw [hl]; linear_combination h4
    · rw [if_neg hl, Nat.cast_zero] at h4; linear_combination h4
  rw [h, Nat.cast_sum, sum_congr rfl e, sum_const, nsmul_eq_mul, cS]
  ring

end One

/-! ## Sums over the permutations of a vertex -/

lemma card_Om : (Fintype.card (Om a) : ℝ) = ∏ ι, ((sz a ι)! : ℝ) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  exact prod_congr rfl fun ι _ => by rw [Fintype.card_perm, card_Pl]

lemma card_Om_pos : (0 : ℝ) < Fintype.card (Om a) := by exact_mod_cast Fintype.card_pos

/-- Sums over `Om` of a function of one block. -/
lemma sum_Om_one (ι : Fin t) (f : Perm (Pl (a ι)) → ℝ) :
    ∑ τ : Om a, f (τ ι) = Fintype.card (Om a) * ((∑ π, f π) / (sz a ι)!) := by
  set g : (j : Fin t) → Perm (Pl (a j)) → ℝ := Function.update (fun j _ => 1) ι f with hg
  have gι : g ι = f := Function.update_self _ _ _
  have gj : ∀ j ≠ ι, g j = fun _ => 1 := fun j hj => Function.update_of_ne hj _ _
  have e : ∀ τ : Om a, f (τ ι) = ∏ j, g j (τ j) := fun τ => by
    rw [← mul_prod_erase univ _ (mem_univ ι), gι, prod_eq_one, mul_one]
    intro j hj
    rw [gj j (mem_erase.1 hj).1]
  simp_rw [e]
  rw [← Fintype.prod_sum, card_Om, ← mul_prod_erase univ (fun j => ∑ π, g j π) (mem_univ ι),
    ← mul_prod_erase univ (fun j => ((sz a j)! : ℝ)) (mem_univ ι), gι]
  have b : ∏ j ∈ univ.erase ι, ∑ π, g j π = ∏ j ∈ univ.erase ι, ((sz a j)! : ℝ) := by
    refine prod_congr rfl fun j hj => ?_
    rw [gj j (mem_erase.1 hj).1]
    simp [Fintype.card_perm, card_Pl]
  rw [b]
  have F : ((sz a ι)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

lemma sum_Om_two {ι ι' : Fin t} (h : ι ≠ ι') (f : Perm (Pl (a ι)) → ℝ) (f' : Perm (Pl (a ι')) → ℝ) :
    ∑ τ : Om a, f (τ ι) * f' (τ ι')
      = Fintype.card (Om a) * ((∑ π, f π) / (sz a ι)!) * ((∑ π, f' π) / (sz a ι')!) := by
  set g : (j : Fin t) → Perm (Pl (a j)) → ℝ :=
    Function.update (Function.update (fun j _ => 1) ι f) ι' f' with hg
  have gι' : g ι' = f' := Function.update_self _ _ _
  have gι : g ι = f := by rw [hg, Function.update_of_ne h, Function.update_self]
  have gj : ∀ j ≠ ι, j ≠ ι' → g j = fun _ => 1 := fun j h1 h2 => by
    rw [hg, Function.update_of_ne h2, Function.update_of_ne h1]
  have m' : ι' ∈ univ.erase ι := mem_erase.2 ⟨h.symm, mem_univ _⟩
  have split : ∀ F : Fin t → ℝ, ∏ j, F j = F ι * (F ι' * ∏ j ∈ (univ.erase ι).erase ι', F j) := fun F => by
    rw [mul_prod_erase (univ.erase ι) F m', mul_prod_erase univ F (mem_univ _)]
  have e : ∀ τ : Om a, f (τ ι) * f' (τ ι') = ∏ j, g j (τ j) := fun τ => by
    rw [split fun j => g j (τ j), gι, gι', prod_eq_one, mul_one]
    intro j hj
    obtain ⟨h1, h2⟩ := mem_erase.1 hj
    rw [gj j (mem_erase.1 h2).1 h1]
  simp_rw [e]
  rw [← Fintype.prod_sum, card_Om, split (fun j => ∑ π, g j π), split (fun j => ((sz a j)! : ℝ)), gι, gι']
  have b : ∏ j ∈ (univ.erase ι).erase ι', ∑ π, g j π = ∏ j ∈ (univ.erase ι).erase ι', ((sz a j)! : ℝ) := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hj
    rw [gj j (mem_erase.1 h2).1 h1]
    simp [Fintype.card_perm, card_Pl]
  rw [b]
  have F : ((sz a ι)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have F' : ((sz a ι')! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-! ## Means -/

/-- The mean of `n(γ)`. -/
def lm (a : (ι : Fin t) → Fin (m ι) → ℕ) (c : Lb m) : ℝ := (a c.1 c.2.1 : ℝ) * a c.1 c.2.2 / (sz a c.1 : ℕ)

/-- The mean of `c(γ, γ')`. -/
def gm (a : (ι : Fin t) → Fin (m ι) → ℕ) (c c' : Lb m) : ℝ :=
  if c.1 = c'.1 then
    (a c.1 c.2.1 : ℝ) * ((a c'.1 c'.2.1 : ℝ) - if (⟨c.1, c.2.1⟩ : Σ ι, Fin (m ι)) = ⟨c'.1, c'.2.1⟩ then 1 else 0)
      * ((a c.1 c.2.2 : ℝ) * ((a c'.1 c'.2.2 : ℝ)
          - if (⟨c.1, c.2.2⟩ : Σ ι, Fin (m ι)) = ⟨c'.1, c'.2.2⟩ then 1 else 0))
      / ((sz a c.1 : ℕ) * ((sz a c.1 : ℕ) - 1))
  else lm a c * lm a c'

lemma sum_nset (hs : ∀ ι, 0 < sz a ι) (c : Lb m) :
    ∑ τ : Om a, ((nset τ c).card : ℝ) = Fintype.card (Om a) * lm a c := by
  obtain ⟨ι, i, l⟩ := c
  have e : ∀ τ : Om a, ((nset τ ⟨ι, (i, l)⟩).card : ℝ)
      = ∑ x ∈ cls (a ι) i, if (τ ι x).1 = l then (1 : ℝ) else 0 := by
    intro τ
    have : nset τ ⟨ι, (i, l)⟩ = ((cls (a ι) i).filter fun x => (τ ι x).1 = l).image fun x => ⟨ι, x⟩ := by
      refine Finset.ext fun z => ?_
      obtain ⟨κ, x⟩ := z
      unfold nset cls
      rw [mem_filter, mem_image]
      simp only [lab, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        subst h1
        obtain ⟨h3, h4⟩ := Prod.mk.inj (eq_of_heq h2)
        exact ⟨x, ⟨h3, h4⟩, rfl⟩
      · rintro ⟨y, ⟨h3, h4⟩, h⟩
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        subst h1
        obtain rfl := eq_of_heq h2
        rw [h3, h4]
    rw [this, card_image_of_injective _ sigma_mk_injective, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  simp_rw [e]
  rw [sum_comm]
  have F : ((sz a ι)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have one : ∀ x ∈ cls (a ι) i, ∑ τ : Om a, (if (τ ι x).1 = l then (1 : ℝ) else 0)
      = Fintype.card (Om a) * ((a ι l : ℝ) / (sz a ι : ℕ)) := by
    intro x _
    rw [sum_Om_one ι (fun π => if (π x).1 = l then (1 : ℝ) else 0), sum_boole, prob_one (hs ι)]
    field_simp
  rw [sum_congr rfl one, sum_const, card_cls, nsmul_eq_mul]
  unfold lm
  ring

lemma card_cpairs_eq (τ : Om a) (ι ι' : Fin t) (i l : Fin (m ι)) (i' l' : Fin (m ι')) :
    ((cpairs τ ⟨ι, (i, l)⟩ ⟨ι', (i', l')⟩).card : ℝ)
      = ∑ x ∈ cls (a ι) i, ∑ y ∈ cls (a ι') i',
          if (⟨ι, x⟩ : Vp a) ≠ ⟨ι', y⟩ ∧ (τ ι x).1 = l ∧ (τ ι' y).1 = l' then (1 : ℝ) else 0 := by
  have : cpairs τ ⟨ι, (i, l)⟩ ⟨ι', (i', l')⟩ = ((cls (a ι) i ×ˢ cls (a ι') i').filter fun q =>
      (⟨ι, q.1⟩ : Vp a) ≠ ⟨ι', q.2⟩ ∧ (τ ι q.1).1 = l ∧ (τ ι' q.2).1 = l').image
        fun q => (⟨ι, q.1⟩, ⟨ι', q.2⟩) := by
    refine Finset.ext fun z => ?_
    obtain ⟨⟨κ, x⟩, ⟨κ', y⟩⟩ := z
    unfold cpairs cls
    rw [mem_filter, mem_image]
    simp only [lab, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨a1, A⟩ := Sigma.mk.inj_iff.1 h1
      obtain ⟨b1, B⟩ := Sigma.mk.inj_iff.1 h2
      subst a1 b1
      obtain ⟨a2, a3⟩ := Prod.mk.inj (eq_of_heq A)
      obtain ⟨b2, b3⟩ := Prod.mk.inj (eq_of_heq B)
      exact ⟨(x, y), ⟨⟨a2, b2⟩, h0, a3, b3⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨a2, b2⟩, h0, a3, b3⟩, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨q1, q2⟩ := Sigma.mk.inj_iff.1 h1
      obtain ⟨q3, q4⟩ := Sigma.mk.inj_iff.1 h2
      subst q1 q3
      obtain rfl := eq_of_heq q2
      obtain rfl := eq_of_heq q4
      exact ⟨h0, by rw [a2, a3], by rw [b2, b3]⟩
  rw [this, card_image_of_injective, card_filter, Nat.cast_sum, sum_product]
  · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> simp
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 h1).2) (eq_of_heq (Sigma.mk.inj_iff.1 h2).2)

lemma sum_cpairs (hs : ∀ ι, 2 ≤ sz a ι) (c c' : Lb m) :
    ∑ τ : Om a, ((cpairs τ c c').card : ℝ) = Fintype.card (Om a) * gm a c c' := by
  obtain ⟨ι, i, l⟩ := c
  obtain ⟨ι', i', l'⟩ := c'
  simp_rw [card_cpairs_eq]
  rw [sum_comm]
  simp_rw [fun x => sum_comm (s := (univ : Finset (Om a))) (t := cls (a ι') i')
    (f := fun τ y => if (⟨ι, x⟩ : Vp a) ≠ ⟨ι', y⟩ ∧ (τ ι x).1 = l ∧ (τ ι' y).1 = l' then (1 : ℝ) else 0)]
  unfold gm
  simp only
  by_cases hι : ι = ι'
  swap
  · rw [if_neg hι]
    have two : ∀ x ∈ cls (a ι) i, ∀ y ∈ cls (a ι') i',
        ∑ τ : Om a, (if (⟨ι, x⟩ : Vp a) ≠ ⟨ι', y⟩ ∧ (τ ι x).1 = l ∧ (τ ι' y).1 = l' then (1 : ℝ) else 0)
          = Fintype.card (Om a) * ((a ι l : ℝ) / (sz a ι : ℕ)) * ((a ι' l' : ℝ) / (sz a ι' : ℕ)) := by
      intro x _ y _
      have ne : (⟨ι, x⟩ : Vp a) ≠ ⟨ι', y⟩ := fun h => hι (congrArg Sigma.fst h)
      have e : ∀ τ : Om a, (if (⟨ι, x⟩ : Vp a) ≠ ⟨ι', y⟩ ∧ (τ ι x).1 = l ∧ (τ ι' y).1 = l'
          then (1 : ℝ) else 0)
          = (fun π : Perm (Pl (a ι)) => if (π x).1 = l then (1 : ℝ) else 0) (τ ι)
            * (fun π : Perm (Pl (a ι')) => if (π y).1 = l' then (1 : ℝ) else 0) (τ ι') := by
        intro τ
        simp only [ne, ne_eq, not_false_eq_true, true_and, ite_zero_mul_ite_zero, mul_one]
      rw [sum_congr rfl fun τ _ => e τ]
      refine (sum_Om_two hι (fun π => if (π x).1 = l then (1 : ℝ) else 0)
        (fun π => if (π y).1 = l' then (1 : ℝ) else 0)).trans ?_
      have s1 : 0 < sz a ι := by have := hs ι; omega
      have s2 : 0 < sz a ι' := by have := hs ι'; omega
      rw [sum_boole, sum_boole, prob_one s1, prob_one s2]
      have F : ((sz a ι)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have F' : ((sz a ι')! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => two x hx y hy]
    simp only [sum_const, card_cls, nsmul_eq_mul]
    unfold lm
    simp only
    ring
  · subst hι
    rw [if_pos rfl]
    have sg : ∀ u v : Fin (m ι), ((⟨ι, u⟩ : Σ ι, Fin (m ι)) = ⟨ι, v⟩) ↔ u = v := fun u v =>
      ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun h => by rw [h]⟩
    simp only [sg]
    have s2 := hs ι
    have two : ∀ x ∈ cls (a ι) i, ∀ y ∈ cls (a ι) i',
        ∑ τ : Om a, (if (⟨ι, x⟩ : Vp a) ≠ ⟨ι, y⟩ ∧ (τ ι x).1 = l ∧ (τ ι y).1 = l' then (1 : ℝ) else 0)
          = if x ≠ y then Fintype.card (Om a) * ((a ι l : ℝ) * ((a ι l' : ℝ) - if l = l' then 1 else 0)
              / ((sz a ι : ℕ) * ((sz a ι : ℕ) - 1))) else 0 := by
      intro x _ y _
      have ne : (⟨ι, x⟩ : Vp a) ≠ ⟨ι, y⟩ ↔ x ≠ y := not_congr ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun h => by rw [h]⟩
      by_cases hxy : x ≠ y
      · rw [if_pos hxy]
        have e : ∀ τ : Om a, (if (⟨ι, x⟩ : Vp a) ≠ ⟨ι, y⟩ ∧ (τ ι x).1 = l ∧ (τ ι y).1 = l' then (1 : ℝ) else 0)
            = (fun π : Perm (Pl (a ι)) => if (π x).1 = l ∧ (π y).1 = l' then (1 : ℝ) else 0) (τ ι) := by
          intro τ
          simp only [ne.2 hxy, ne_eq, not_false_eq_true, true_and]
        rw [sum_congr rfl fun τ _ => e τ,
          sum_Om_one ι (fun π => if (π x).1 = l ∧ (π y).1 = l' then (1 : ℝ) else 0),
          sum_boole, prob_two s2 hxy]
        have F : ((sz a ι)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        field_simp
      · rw [if_neg hxy]
        exact sum_eq_zero fun τ _ => if_neg fun h => hxy (ne.1 h.1)
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => two x hx y hy]
    have cnt : ∀ (V : ℝ), ∑ x ∈ cls (a ι) i, ∑ y ∈ cls (a ι) i', (if x ≠ y then V else 0)
        = a ι i * ((a ι i' : ℝ) - if i = i' then 1 else 0) * V := by
      intro V
      have : ∀ x ∈ cls (a ι) i, ∑ y ∈ cls (a ι) i', (if x ≠ y then V else 0)
          = ((a ι i' : ℝ) - if i = i' then 1 else 0) * V := by
        intro x hx
        have e : ∀ y ∈ cls (a ι) i', (if x ≠ y then V else 0) = V - if x = y then V else 0 := by
          intro y _
          by_cases h : x = y
          · simp [h]
          · simp [h]
        have mm : x ∈ cls (a ι) i' ↔ i = i' := by
          rw [cls, mem_filter]
          simp [(mem_filter.1 hx).2]
        rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_cls, sum_ite_eq (cls (a ι) i') x (fun _ => V),
          nsmul_eq_mul, sub_mul]
        congr 1
        by_cases h : i = i'
        · rw [if_pos (mm.2 h), if_pos h, one_mul]
        · rw [if_neg (fun hx => h (mm.1 hx)), if_neg h, zero_mul]
      rw [sum_congr rfl this, sum_const, card_cls, nsmul_eq_mul, mul_assoc]
    rw [cnt]
    ring

/-! ## Typical families -/

/-- All cells and all pairs of cells are close to their means. -/
def Typ (η : ℝ) (π : Fam N a) : Prop :=
  (∀ c : Lb m, |∑ v, ((nset (π v) c).card : ℝ) - N * lm a c| ≤ η * (N * lm a c)) ∧
    ∀ c c' : Lb m, |∑ v, ((cpairs (π v) c c').card : ℝ) - N * gm a c c'| ≤ η * (N * gm a c c')

lemma gm_nonneg (hs : ∀ ι, 2 ≤ sz a ι) (c c' : Lb m) : 0 ≤ gm a c c' := by
  have h := sum_cpairs hs c c'
  have : 0 ≤ (Fintype.card (Om a) : ℝ) * gm a c c' := h ▸ sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_right this card_Om_pos

/-- A statistic whose mean is `0` or at least `1 / s²` deviates rarely. -/
lemma card_dev {B : ℕ} (hB : 0 < B) {f : Om a → ℝ} {μ η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hN : 0 < N)
    (hf0 : ∀ τ, 0 ≤ f τ) (hfB : ∀ τ, f τ ≤ (B : ℝ) ^ 2) (hm : ∑ τ, f τ = Fintype.card (Om a) * μ)
    (hμ : μ = 0 ∨ 1 / (B : ℝ) ^ 2 ≤ μ) :
    ((univ.filter fun π : Fam N a => ¬ |∑ v, f (π v) - N * μ| ≤ η * (N * μ)).card : ℝ)
      ≤ (Fintype.card (Om a) : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * N / (4 * (B : ℝ) ^ 8)))) := by
  have F := card_Om_pos (a := a)
  have sR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rcases hμ with h0 | h1
  · have z : ∀ τ, f τ = 0 := by
      intro τ
      rw [h0, mul_zero] at hm
      exact (sum_eq_zero_iff_of_nonneg fun τ _ => hf0 τ).1 hm τ (mem_univ _)
    have : (univ.filter fun π : Fam N a => ¬ |∑ v, f (π v) - N * μ| ≤ η * (N * μ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro π _
      simp [z, h0]
    rw [this, card_empty, Nat.cast_zero]
    positivity
  · have me : BoundedDegree.Blocks.mean f = μ := by
      unfold BoundedDegree.Blocks.mean
      rw [hm, mul_div_cancel_left₀ _ F.ne']
    have h := BoundedDegree.Blocks.card_dev_le N f (B := (B : ℝ) ^ 2) (η := η) (by positivity) hη hη1 hf0 hfB hN
    rw [me] at h
    simp only [not_le]
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
      (pow_nonneg (Nat.cast_nonneg _) _))
    rw [neg_le_neg_iff]
    have e : η ^ 2 * N / (4 * (B : ℝ) ^ 8)
        = η ^ 2 * N * (1 / (B : ℝ) ^ 2) ^ 2 / (4 * ((B : ℝ) ^ 2) ^ 2) := by
      field_simp
    rw [e]
    have : (0 : ℝ) ≤ 1 / (B : ℝ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this h1 2) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      (by positivity)

lemma sz_le_tz (ι : Fin t) : sz a ι ≤ tz a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ι)

lemma a_le_sz (ι : Fin t) (i : Fin (m ι)) : a ι i ≤ sz a ι := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma lm_ge (ha : ∀ ι i, 0 < a ι i) (c : Lb m) : 1 / (sz a c.1 : ℝ) ≤ lm a c := by
  unfold lm
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha _ _) (by exact_mod_cast ha _ _)

lemma gm_zero_or (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) (c c' : Lb m) :
    gm a c c' = 0 ∨ 1 / (tz a : ℝ) ^ 2 ≤ gm a c c' := by
  have sR : ∀ ι, (2 : ℝ) ≤ (sz a ι : ℕ) := fun ι => by exact_mod_cast hs ι
  have sT : ∀ ι, ((sz a ι : ℕ) : ℝ) ≤ (tz a : ℕ) := fun ι => by exact_mod_cast sz_le_tz ι
  have T0 : (0 : ℝ) < (tz a : ℕ) := lt_of_lt_of_le (by linarith [sR c.1]) (sT c.1)
  unfold gm
  by_cases h : c.1 = c'.1
  swap
  · rw [if_neg h]
    right
    have h1 := lm_ge ha c
    have h2 := lm_ge ha c'
    have i1 : 1 / (tz a : ℝ) ≤ 1 / (sz a c.1 : ℝ) := one_div_le_one_div_of_le (by linarith [sR c.1]) (sT _)
    have i2 : 1 / (tz a : ℝ) ≤ 1 / (sz a c'.1 : ℝ) := one_div_le_one_div_of_le (by linarith [sR c'.1]) (sT _)
    have p : (0 : ℝ) ≤ 1 / (tz a : ℝ) := by positivity
    have := mul_le_mul (i1.trans h1) (i2.trans h2) p (le_trans p (i1.trans h1))
    refine le_trans (le_of_eq ?_) this
    rw [sq, one_div_mul_one_div]
  · rw [if_pos h]
    have pos : ∀ (x y : ℕ) (b : Prop) [Decidable b], 0 < x → 0 < y → (x : ℝ) * ((y : ℝ) - if b then 1 else 0) = 0
        ∨ 1 ≤ (x : ℝ) * ((y : ℝ) - if b then 1 else 0) := by
      intro x y b _ hx hy
      have x1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      have y1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
      split_ifs
      · rcases eq_or_lt_of_le (show 1 ≤ y from hy) with h1 | h1
        · left; rw [← h1]; norm_num
        · right
          have : (2 : ℝ) ≤ y := by exact_mod_cast h1
          exact one_le_mul_of_one_le_of_one_le x1 (by linarith)
      · right; rw [sub_zero]; exact one_le_mul_of_one_le_of_one_le x1 y1
    have den : (0 : ℝ) < ((sz a c.1 : ℕ) : ℝ) * (((sz a c.1 : ℕ) : ℝ) - 1) :=
      mul_pos (by linarith [sR c.1]) (by linarith [sR c.1])
    have dle : ((sz a c.1 : ℕ) : ℝ) * (((sz a c.1 : ℕ) : ℝ) - 1) ≤ (tz a : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (sT _) (by linarith [sT c.1]) (by linarith [sR c.1]) T0.le
    rcases pos (a c.1 c.2.1) (a c'.1 c'.2.1) ((⟨c.1, c.2.1⟩ : Σ ι, Fin (m ι)) = ⟨c'.1, c'.2.1⟩) (ha _ _) (ha _ _)
      with u | u
    · left; rw [u, zero_mul, zero_div]
    rcases pos (a c.1 c.2.2) (a c'.1 c'.2.2) ((⟨c.1, c.2.2⟩ : Σ ι, Fin (m ι)) = ⟨c'.1, c'.2.2⟩) (ha _ _) (ha _ _)
      with v | v
    · left; rw [v, mul_zero, zero_div]
    right
    exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (one_le_mul_of_one_le_of_one_le u v) den dle

lemma card_nset_le (τ : Om a) (c : Lb m) : (nset τ c).card ≤ tz a := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun ι _ => card_Pl

/-- The atypical families are few. -/
lemma card_atypical (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) (hT : 0 < tz a) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hN : 0 < N) :
    ((univ.filter fun π : Fam N a => ¬ Typ η π).card : ℝ)
      ≤ (Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ) *
        ((Fintype.card (Om a) : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * N / (4 * (tz a : ℝ) ^ 8))))) := by
  set W := (Fintype.card (Om a) : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * N / (4 * (tz a : ℝ) ^ 8)))) with hW
  have T2 : tz a ≤ tz a ^ 2 := Nat.le_self_pow two_ne_zero _
  have s0 : ∀ ι, 0 < sz a ι := fun ι => by have := hs ι; omega
  have A : ∀ c : Lb m, ((univ.filter fun π : Fam N a =>
      ¬ |∑ v, ((nset (π v) c).card : ℝ) - N * lm a c| ≤ η * (N * lm a c)).card : ℝ) ≤ W := by
    intro c
    refine card_dev (f := fun τ => ((nset τ c).card : ℝ)) hT hη hη1 hN (fun _ => Nat.cast_nonneg _)
      (fun τ => ?_) (sum_nset s0 c) (Or.inr ?_)
    · exact_mod_cast (card_nset_le τ c).trans T2
    · refine le_trans ?_ (lm_ge ha c)
      have s1 : (0 : ℝ) < (sz a c.1 : ℕ) := by exact_mod_cast s0 c.1
      refine one_div_le_one_div_of_le s1 ?_
      exact_mod_cast (sz_le_tz c.1).trans T2
  have B : ∀ cc : Lb m × Lb m, ((univ.filter fun π : Fam N a =>
      ¬ |∑ v, ((cpairs (π v) cc.1 cc.2).card : ℝ) - N * gm a cc.1 cc.2| ≤ η * (N * gm a cc.1 cc.2)).card : ℝ)
        ≤ W := by
    intro cc
    refine card_dev (f := fun τ => ((cpairs τ cc.1 cc.2).card : ℝ)) hT hη hη1 hN (fun _ => Nat.cast_nonneg _)
      (fun τ => ?_) (sum_cpairs hs _ _) (gm_zero_or ha hs _ _)
    have h : (cpairs τ cc.1 cc.2).card ≤ tz a ^ 2 := by
      have : cpairs τ cc.1 cc.2 ⊆ nset τ cc.1 ×ˢ nset τ cc.2 := by
        intro x hx
        obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hx
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
      refine (card_le_card this).trans ?_
      rw [card_product, sq]
      exact Nat.mul_le_mul (card_nset_le _ _) (card_nset_le _ _)
    exact_mod_cast h
  have sub : (univ.filter fun π : Fam N a => ¬ Typ η π)
      ⊆ (univ.biUnion fun c : Lb m => univ.filter fun π : Fam N a =>
          ¬ |∑ v, ((nset (π v) c).card : ℝ) - N * lm a c| ≤ η * (N * lm a c))
        ∪ (univ.biUnion fun cc : Lb m × Lb m => univ.filter fun π : Fam N a =>
          ¬ |∑ v, ((cpairs (π v) cc.1 cc.2).card : ℝ) - N * gm a cc.1 cc.2| ≤ η * (N * gm a cc.1 cc.2)) := by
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
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_prod (Lb m) (Lb m), nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end

end MixedDegree.Blocks
