module

public import Spectrum.Small.OddBase

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

theorem odd_case3 (Sq : Square J F) (n5 : 5 ≤ n)
    (con : ∀ t a b : Fin n, t ≠ a → t ≠ b → a ≠ b → ∀ I : Finset (Fin n), I.Nonempty → (∀ x ∈ I, Pm F t a x ∈ I) →
      (∀ x ∈ I, Pm F t b x ∈ I) → I = univ)
    {m : ℕ} (least : ∀ t d : Fin n, t ≠ d → ∀ x, 3 ≤ Function.minimalPeriod (Pm F t d) x →
      m ≤ Function.minimalPeriod (Pm F t d) x)
    {t d : Fin n} (td : t ≠ d) {V : Finset (Fin n)} (C : CycleAt F t d V m) (x0 : Fin n) (x0V : x0 ∈ V)
    (c1 : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → a0 J F t x y ≠ d → Pm F t (a0 J F t x y) y ≠ x)
    (c2 : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → a0 J F t x y ≠ d → Pm F t (a0 J F t x y) y ∈ V) :
    ∀ a, a ≠ t → Ham F t a := by
  have n0 : 0 < n := by omega
  obtain ⟨m3, cV, QV, QVo, fromx, period, per0⟩ := C
  set Q := Pm F t d with hQ
  have QQ : ∀ x ∈ V, Q (Q x) ≠ x := fun x hx => period x hx 2 (by norm_num) (by omega)
  have a0c : ∀ x y, F (a0 J F t x y) x = F t y := a0_cell Sq t
  have a0t : ∀ x y, x ≠ y → a0 J F t x y ≠ t := fun x y h => a0_ne Sq h
  have PofA : ∀ x y, Pm F t (a0 J F t x y) x = y := a0_Pm Sq t
  have dmem : ∀ x y, a0 J F t x y = d → y = Q x := by
    intro x y e
    rw [← PofA x y, e]
  have cell_eq : ∀ x, F t (Q x) = F d x := fun x => Pm_spec F t d x
  have stay : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Pm F t (a0 J F t x y) y ∈ V ∧ Pm F t (a0 J F t x y) y ≠ x := by
    intro x xV y yV xy
    by_cases ad : a0 J F t x y = d
    · have yq := dmem x y ad
      rw [ad, yq]
      exact ⟨QV _ (QV x xV), QQ x xV⟩
    · exact ⟨c2 x xV y yV xy ad, c1 x xV y yV xy ad⟩
  have closed : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ k, (Pm F t (a0 J F t x y))^[k] x ∈ V := by
    intro x xV y yV xy k
    set P := Pm F t (a0 J F t x y) with hP
    have a0e : ∀ u, a0 J F t u (P u) = a0 J F t x y := by
      intro u
      have h1 : F (a0 J F t u (P u)) u = F (a0 J F t x y) u := by rw [a0c, hP, Pm_spec]
      by_contra q
      exact cells_ne Sq q u h1
    have nf : ∀ u, P u ≠ u := fun u => no_fix Sq (a0t x y xy).symm u
    have both : ∀ k, P^[k] x ∈ V ∧ P^[k + 1] x ∈ V := by
      intro k
      induction k with
      | zero => exact ⟨xV, by rw [zero_add, Function.iterate_one, hP, PofA]; exact yV⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have e : P^[k + 1] x = P (P^[k] x) := Function.iterate_succ_apply' _ _ _
        have h := (stay _ ih.1 _ ih.2 (by rw [e]; exact (nf _).symm)).1
        rw [e, a0e, ← hP] at h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact h
    exact (both k).1
  have full : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → V.image (Pm F t (a0 J F t x y)) = V := by
    intro x xV y yV xy
    set P := Pm F t (a0 J F t x y) with hP
    have Px : P x = y := PofA x y
    have PPx : P (P x) ≠ x := by rw [Px]; exact (stay x xV y yV xy).2
    have per3 : 3 ≤ Function.minimalPeriod P x := by
      have p0 : 0 < Function.minimalPeriod P x := by
        refine Function.minimalPeriod_pos_of_mem_periodicPts
          (Function.mk_mem_periodicPts (n := orderOf P) (orderOf_pos P) ?_)
        change P^[orderOf P] x = x
        rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
      have pm : P^[Function.minimalPeriod P x] x = x := Function.iterate_minimalPeriod
      by_contra q
      rcases (show Function.minimalPeriod P x = 1 ∨ Function.minimalPeriod P x = 2 by omega) with h | h
      · rw [h, Function.iterate_one, Px] at pm
        exact xy pm.symm
      · rw [h] at pm
        exact PPx pm
    have ml := least t (a0 J F t x y) (a0t x y xy).symm x per3
    rw [← hP] at ml
    set O := (range (Function.minimalPeriod P x)).image fun k => P^[k] x with hO
    have OV : O ⊆ V := by
      intro u hu
      obtain ⟨k, -, rfl⟩ := mem_image.1 hu
      exact closed x xV y yV xy k
    have cO : O.card = Function.minimalPeriod P x := by
      rw [hO, card_image_of_injOn (by rw [coe_range]; exact Function.iterate_injOn_Iio_minimalPeriod),
        card_range]
    have OeV : O = V := eq_of_subset_of_card_le OV (by rw [cO, cV]; exact ml)
    refine eq_of_subset_of_card_le (fun u hu => ?_) (card_image_of_injective _ P.injective).ge
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    rw [← OeV] at hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    rw [← Function.iterate_succ_apply' P]
    exact closed x xV y yV xy _
  have Vu : V = univ := by
    have two : 1 < (V.erase x0).card := by rw [card_erase_of_mem x0V, cV]; omega
    obtain ⟨y, hy, y', hy', ne⟩ := one_lt_card.1 two
    obtain ⟨yx, yV⟩ := mem_erase.1 hy
    obtain ⟨yx', yV'⟩ := mem_erase.1 hy'
    refine con t (a0 J F t x0 y) (a0 J F t x0 y') (a0t _ _ yx.symm).symm (a0t _ _ yx'.symm).symm (fun e => ne ?_) V ⟨x0, x0V⟩
      (fun u hu => ?_) fun u hu => ?_
    · have h1 := a0c x0 y
      rw [e, a0c] at h1
      exact ((F t).injective h1).symm
    · rw [← full x0 x0V y yV yx.symm]; exact mem_image_of_mem _ hu
    · rw [← full x0 x0V y' yV' yx'.symm]; exact mem_image_of_mem _ hu
  have mn : m = n := by rw [← cV, Vu, card_univ, Fintype.card_fin]
  intro a at'
  -- the symbol `a` is `a0 J F t x0 y` for some `y`
  set y := Pm F t a x0 with hy
  have xy : x0 ≠ y := (no_fix Sq at'.symm x0).symm
  have ae : a0 J F t x0 y = a := by
    have h1 : F (a0 J F t x0 y) x0 = F a x0 := by rw [a0c, hy, Pm_spec]
    by_contra q
    exact cells_ne Sq q x0 h1
  have yV : y ∈ V := Vu ▸ mem_univ y
  have x0V' := x0V
  intro I ne inv
  have cl := closed x0 x0V y yV xy
  -- the orbit of `x0` under this pair is everything
  set P := Pm F t a with hP
  have allV : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → True := fun _ _ _ _ _ => trivial
  have orb : ∀ u : Fin n, ∃ k, P^[k] x0 = u := by
    intro u
    have PPx : P (P x0) ≠ x0 := by
      have := (stay x0 x0V y yV xy).2
      rw [ae] at this
      exact this
    have per3 : 3 ≤ Function.minimalPeriod P x0 := by
      have p0 : 0 < Function.minimalPeriod P x0 := by
        refine Function.minimalPeriod_pos_of_mem_periodicPts
          (Function.mk_mem_periodicPts (n := orderOf P) (orderOf_pos P) ?_)
        change P^[orderOf P] x0 = x0
        rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
      have pm : P^[Function.minimalPeriod P x0] x0 = x0 := Function.iterate_minimalPeriod
      by_contra q
      rcases (show Function.minimalPeriod P x0 = 1 ∨ Function.minimalPeriod P x0 = 2 by omega) with h | h
      · rw [h, Function.iterate_one] at pm
        exact xy (hy ▸ pm).symm
      · rw [h] at pm
        exact PPx pm
    have ml := least t a at'.symm x0 per3
    rw [← hP, mn] at ml
    set O := (range (Function.minimalPeriod P x0)).image fun k => P^[k] x0 with hO
    have cO : O.card = Function.minimalPeriod P x0 := by
      rw [hO, card_image_of_injOn (by rw [coe_range]; exact Function.iterate_injOn_Iio_minimalPeriod),
        card_range]
    have Ou : O = univ := eq_univ_of_card O (le_antisymm (card_le_univ _) (by
      rw [Fintype.card_fin, cO]; exact ml))
    have : u ∈ O := Ou ▸ mem_univ u
    obtain ⟨k, -, e⟩ := mem_image.1 this
    exact ⟨k, e⟩
  obtain ⟨v, hv⟩ := ne
  have it : ∀ k, ∀ u ∈ I, P^[k] u ∈ I := by
    intro k
    induction k with
    | zero => exact fun u hu => hu
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact inv _ (ih u hu)
  refine eq_univ_of_forall fun u => ?_
  obtain ⟨k, hk⟩ := orb v
  obtain ⟨l, hl⟩ := orb u
  set p := orderOf P with hp
  have p0 : 0 < p := orderOf_pos P
  have pid : ∀ j w, P^[j * p] w = w := by
    intro j w
    rw [← Perm.coe_pow, mul_comm, pow_mul, hp, pow_orderOf_eq_one, one_pow]; rfl
  have back : P^[l + k * p - k] v = u := by
    have le : k ≤ k * p := Nat.le_mul_of_pos_right _ p0
    rw [← hk, ← Function.iterate_add_apply, show l + k * p - k + k = l + k * p by omega,
      Function.iterate_add_apply, pid, hl]
  exact back ▸ it _ v hv

end Spectrum
