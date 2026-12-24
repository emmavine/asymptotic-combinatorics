module

public import Mathlib

@[expose] public section

/-!
# Set functions: convolution ring, inverse, derivations and cumulants
-/

namespace OneFactorizations.Cumulants

open Finset

/-- Real valued set functions. -/
def SF (α : Type*) := Finset α → ℝ

namespace SF

variable {α : Type*} [DecidableEq α]

instance : AddCommGroup (SF α) := inferInstanceAs (AddCommGroup (Finset α → ℝ))
instance : Mul (SF α) := ⟨fun f g S => ∑ T ∈ S.powerset, f T * g (S \ T)⟩
instance : One (SF α) := ⟨fun S => if S = ∅ then 1 else 0⟩

lemma ext {f g : SF α} (h : ∀ S, f S = g S) : f = g := funext h
@[simp] lemma add_apply (f g : SF α) (S) : (f + g) S = f S + g S := rfl
@[simp] lemma sub_apply (f g : SF α) (S) : (f - g) S = f S - g S := rfl
lemma mul_apply (f g : SF α) (S) : (f * g) S = ∑ T ∈ S.powerset, f T * g (S \ T) := rfl
lemma one_apply (S : Finset α) : (1 : SF α) S = if S = ∅ then 1 else 0 := rfl

protected lemma mul_comm' (f g : SF α) : f * g = g * f := by
  refine ext fun S => ?_
  rw [mul_apply, mul_apply]
  refine sum_nbij' (fun T => S \ T) (fun T => S \ T) ?_ ?_ ?_ ?_ ?_
  · intro T _; exact mem_powerset.2 sdiff_subset
  · intro T _; exact mem_powerset.2 sdiff_subset
  · intro T hT; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT)
  · intro T hT; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT)
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT), mul_comm]

protected lemma mul_assoc' (f g h : SF α) : f * g * h = f * (g * h) := by
  refine ext fun S => ?_
  simp only [mul_apply, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, U⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, sdiff_subset_sdiff hp.1 subset_rfl⟩
  · rintro ⟨U, V⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨union_subset hp.1 (hp.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨T, U⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    simp only [union_sdiff_of_subset hp.2]
  · rintro ⟨U, V⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    have hd : Disjoint U V := disjoint_of_subset_right hp.2 disjoint_sdiff
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨T, U⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    have e : (S \ U) \ (T \ U) = S \ T := by
      ext x
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h => h2 (hp.2 h)⟩, fun h => h2 h.1⟩
    simp only [e, mul_assoc]

protected lemma one_mul' (f : SF α) : 1 * f = f := by
  refine ext fun S => ?_
  rw [mul_apply, sum_eq_single ∅]
  · simp [one_apply]
  · intro T _ hT; simp [one_apply, hT]
  · simp

protected lemma left_distrib' (f g h : SF α) : f * (g + h) = f * g + f * h := by
  refine ext fun S => ?_
  simp only [mul_apply, add_apply, mul_add, sum_add_distrib]

instance : CommRing (SF α) :=
  { (inferInstance : AddCommGroup (SF α)) with
    mul_assoc := SF.mul_assoc'
    mul_comm := SF.mul_comm'
    one_mul := SF.one_mul'
    mul_one := fun f => (SF.mul_comm' f 1).trans (SF.one_mul' f)
    left_distrib := SF.left_distrib'
    right_distrib := fun f g h => by
      rw [SF.mul_comm', SF.left_distrib', SF.mul_comm' h f, SF.mul_comm' h g]
    zero_mul := fun f => ext fun S => by
      rw [mul_apply]
      exact sum_eq_zero fun T _ => zero_mul _
    mul_zero := fun f => ext fun S => by
      rw [mul_apply]
      exact sum_eq_zero fun T _ => mul_zero _ }

/-- The derivation in the variable `c`. -/
def D (c : α) (f : SF α) : SF α := fun S => if c ∈ S then f S else 0

lemma D_apply (c : α) (f : SF α) (S) : D c f S = if c ∈ S then f S else 0 := rfl

lemma D_mul (c : α) (f g : SF α) : D c (f * g) = D c f * g + f * D c g := by
  refine ext fun S => ?_
  rw [add_apply, D_apply, mul_apply, mul_apply, mul_apply, ← sum_add_distrib]
  split_ifs with h
  · refine sum_congr rfl fun T _ => ?_
    rw [D_apply, D_apply]
    by_cases hT : c ∈ T
    · simp [hT]
    · simp [hT, h]
  · symm
    refine sum_eq_zero fun T hT => ?_
    have h1 : c ∉ T := fun h' => h (mem_powerset.1 hT h')
    simp [D_apply, h1, h]

lemma D_comm (c d : α) (f : SF α) : D c (D d f) = D d (D c f) := by
  refine ext fun S => ?_
  simp only [D_apply]
  split_ifs <;> rfl

/-- The inverse of a set function with value `1` at the empty set. -/
def inv (f : SF α) : SF α := fun S =>
  if S = ∅ then 1 else
    -∑ T ∈ (S.powerset.erase ∅).attach, f T.1 * inv f (S \ T.1)
  termination_by S => S.card
  decreasing_by
    obtain ⟨h1, h2⟩ := mem_erase.1 T.2
    rw [mem_powerset] at h2
    have h3 := card_pos.2 (nonempty_iff_ne_empty.2 h1)
    have h4 := card_le_card h2
    have h5 := card_sdiff_of_subset h2
    omega

lemma inv_apply (f : SF α) (S) : inv f S =
    if S = ∅ then 1 else -∑ T ∈ S.powerset.erase ∅, f T * inv f (S \ T) := by
  rw [inv]
  split_ifs
  · rfl
  · rw [sum_attach (S.powerset.erase ∅) (fun T => f T * inv f (S \ T))]

lemma inv_empty (f : SF α) : inv f ∅ = 1 := by rw [inv_apply, if_pos rfl]

lemma mul_inv {f : SF α} (h : f ∅ = 1) : f * inv f = 1 := by
  refine ext fun S => ?_
  rw [mul_apply, ← add_sum_erase _ _ (empty_mem_powerset S), sdiff_empty, h, one_mul, one_apply,
    inv_apply]
  split_ifs with hS
  · subst hS; simp
  · ring

lemma inv_unique {f g : SF α} (h : f ∅ = 1) (hg : f * g = 1) : g = inv f := by
  calc g = (f * inv f) * g := by rw [mul_inv h, one_mul]
    _ = (f * g) * inv f := by ring
    _ = inv f := by rw [hg, one_mul]

/-- The logarithmic derivative. -/
def om (c : α) (f : SF α) : SF α := inv f * D c f

lemma mul_om {f : SF α} (h : f ∅ = 1) (c : α) : f * om c f = D c f := by
  rw [om, ← mul_assoc, mul_inv h, one_mul]

lemma om_eq_zero {f : SF α} {c : α} {S : Finset α} (hc : c ∉ S) : om c f S = 0 := by
  rw [om, mul_apply]
  refine sum_eq_zero fun T _ => ?_
  rw [D_apply, if_neg (fun h => hc (sdiff_subset h)), mul_zero]

lemma om_symm {f : SF α} (h : f ∅ = 1) (c d : α) : D d (om c f) = D c (om d f) := by
  have h1 := congrArg (D d) (mul_om h c)
  have h2 := congrArg (D c) (mul_om h d)
  rw [D_mul, ← mul_om h d] at h1
  rw [D_mul, ← mul_om h c, D_comm c d, ← h1] at h2
  have h3 : f * D c (om d f) = f * D d (om c f) := by linear_combination h2
  have h4 := congrArg (inv f * ·) h3
  simp only [← mul_assoc, mul_comm (inv f) f, mul_inv h, one_mul] at h4
  exact h4.symm

/-- The joint cumulant. -/
noncomputable def cum (f : SF α) : SF α := fun S =>
  if h : S.Nonempty then om h.choose f S else 0

lemma cum_eq {f : SF α} (h : f ∅ = 1) {c : α} {S : Finset α} (hc : c ∈ S) : cum f S = om c f S := by
  have hS : S.Nonempty := ⟨c, hc⟩
  rw [cum, dif_pos hS]
  have := congrFun (om_symm h c hS.choose) S
  rw [D_apply, D_apply, if_pos hS.choose_spec, if_pos hc] at this
  exact this.symm

lemma D_cum {f : SF α} (h : f ∅ = 1) (c : α) : D c (cum f) = om c f := by
  refine ext fun S => ?_
  rw [D_apply]
  split_ifs with hc
  · exact cum_eq h hc
  · exact (om_eq_zero hc).symm

/-- `D_c f = f * D_c (cum f)`. -/
lemma mul_D_cum {f : SF α} (h : f ∅ = 1) (c : α) : f * D c (cum f) = D c f := by
  rw [D_cum h, mul_om h]

lemma cum_unique {f K : SF α} (h : f ∅ = 1) {c : α} {S : Finset α} (hc : c ∈ S)
    (hK : f * D c K = D c f) : K S = cum f S := by
  have h1 : D c K = om c f := by
    calc D c K = (inv f * f) * D c K := by rw [mul_comm (inv f), mul_inv h, one_mul]
      _ = om c f := by rw [mul_assoc, hK, om]
  have := congrFun h1 S
  rwa [D_apply, if_pos hc, ← cum_eq h hc] at this

/-- Scaling by `a ^ |S|`. -/
def scale (a : ℝ) (f : SF α) : SF α := fun S => a ^ S.card * f S

lemma scale_mul (a : ℝ) (f g : SF α) : scale a f * scale a g = scale a (f * g) := by
  refine ext fun S => ?_
  show ∑ T ∈ S.powerset, (a ^ T.card * f T) * (a ^ (S \ T).card * g (S \ T))
    = a ^ S.card * ∑ T ∈ S.powerset, f T * g (S \ T)
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have h := mem_powerset.1 hT
  have e : S.card = T.card + (S \ T).card := by
    rw [card_sdiff_of_subset h]; have := card_le_card h; omega
  rw [e, pow_add]; ring

lemma cum_scale {f : SF α} (h : f ∅ = 1) (a : ℝ) {S : Finset α} (hS : S.Nonempty) :
    cum (scale a f) S = a ^ S.card * cum f S := by
  obtain ⟨c, hc⟩ := hS
  have h' : scale a f ∅ = 1 := by simp [scale, h]
  have hD : ∀ g : SF α, D c (scale a g) = scale a (D c g) := by
    intro g
    refine ext fun U => ?_
    simp only [D_apply, scale]
    split_ifs <;> simp
  refine (cum_unique (K := scale a (cum f)) h' hc ?_).symm
  rw [hD, hD, scale_mul, mul_D_cum h]

/-! ## Locality -/

lemma mul_congr {f f' g g' : SF α} {S : Finset α} (hf : ∀ T ⊆ S, f T = f' T)
    (hg : ∀ T ⊆ S, g T = g' T) : (f * g) S = (f' * g') S := by
  rw [mul_apply, mul_apply]
  refine sum_congr rfl fun T hT => ?_
  rw [hf T (mem_powerset.1 hT), hg _ sdiff_subset]

lemma inv_congr {f f' : SF α} {S : Finset α} (hf : ∀ T ⊆ S, f T = f' T) : inv f S = inv f' S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rw [inv_apply, inv_apply]
    split_ifs with h
    · rfl
    congr 1
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hT
    rw [mem_powerset] at h2
    rw [hf T h2]
    have h3 : S \ T ⊂ S := sdiff_ssubset h2 (nonempty_iff_ne_empty.2 h1)
    rw [ih _ h3 fun U hU => hf U (hU.trans sdiff_subset)]

lemma om_congr {f f' : SF α} {S : Finset α} (hf : ∀ T ⊆ S, f T = f' T) (c : α) :
    om c f S = om c f' S := by
  refine mul_congr (fun T hT => inv_congr fun U hU => hf U (hU.trans hT)) fun T hT => ?_
  rw [D_apply, D_apply, hf T hT]

end SF

end OneFactorizations.Cumulants
