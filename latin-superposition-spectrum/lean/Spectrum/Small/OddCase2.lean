module

public import Spectrum.Small.OddBase

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

theorem odd_case2 (Sq : Square J F) (n5 : 5 ≤ n) {t d : Fin n} (td : t ≠ d) {V : Finset (Fin n)} {m : ℕ}
    (C : CycleAt F t d V m) {x y : Fin n} (xV : x ∈ V) (yV : y ∈ V) (xy : x ≠ y) (ad : a0 J F t x y ≠ d)
    (zV : Pm F t (a0 J F t x y) y ∉ V) : OddSmall J F := by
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
  set a := a0 J F t x y with ha
  set z := Pm F t a y with hz
  have at' : a ≠ t := a0t x y xy
  have ax : F a x = F t y := a0c x y
  have zx : z ≠ x := fun e => zV (e ▸ xV)
  have zy : z ≠ y := fun e => zV (e ▸ yV)
  set b := J z (F t x) with hb
  have bz : F b z = F t x := ((sym_iff Sq _ _ _).1 rfl).symm
  have bt : b ≠ t := by
    intro e
    rw [e] at bz
    exact zx ((F t).injective bz)
  have bd : b ≠ d := by
    intro e
    rw [e, ← cell_eq] at bz
    have : Q z = x := (F t).injective bz
    exact QVo z zV (this ▸ xV)
  set N : Perm (Fin n) := F t * cyc x y z with hN
  have Nx : N x = F a x := by rw [hN, Perm.mul_apply, cyc_x xy (Ne.symm zx) (Ne.symm zy), ax]
  have Ny : N y = F a y := by rw [hN, Perm.mul_apply, cyc_y xy (Ne.symm zx) (Ne.symm zy), hz, Pm_spec]
  have Nz : N z = F b z := by rw [hN, Perm.mul_apply, cyc_z xy (Ne.symm zx) (Ne.symm zy), bz]
  have No : ∀ r, r ≠ x → r ≠ y → r ≠ z → N r = F t r := fun r h1 h2 h3 => by
    rw [hN, Perm.mul_apply, cyc_other h1 h2 h3]
  set S : Finset (Fin n) := {t, a, b} with hS
  have tS : t ∈ S := by simp [hS]
  have aS : a ∈ S := by simp [hS]
  have bS : b ∈ S := by simp [hS]
  have subN : syms J N ⊆ S := by
    refine (syms_sub Sq N S).2 fun r => ?_
    by_cases h1 : r = x
    · exact ⟨a, aS, by rw [h1, Nx]⟩
    by_cases h2 : r = y
    · exact ⟨a, aS, by rw [h2, Ny]⟩
    by_cases h3 : r = z
    · exact ⟨b, bS, by rw [h3, Nz]⟩
    exact ⟨t, tS, No r h1 h2 h3⟩
  obtain ⟨G, fz, Gt⟩ := Fz.of_factor Sq S tS N subN
  have cS : S.card ≤ 3 := card_le_three
  have dS : d ∉ S := by
    simp only [hS, mem_insert, mem_singleton, not_or]
    exact ⟨td.symm, ad.symm, bd.symm⟩
  set U : Finset (Fin n) := {t, a, b, d} with hU
  have SU : S ⊆ U := by
    intro u hu
    simp only [hS, mem_insert, mem_singleton] at hu
    rcases hu with h | h | h <;> simp [hU, h]
  have cU : U.card ≤ 4 := card_le_four
  have six : exc J G ≤ 6 := by
    rw [fz.exc Sq n0]
    have each : ∀ c ∈ S, nsym J (G c) - 1 ≤ 2 := by
      intro c hc
      have h : nsym J (G c) ≤ 3 := (card_le_card (fz.syms Sq hc)).trans cS
      omega
    have s := sum_le_sum each
    rw [sum_const, smul_eq_mul] at s
    omega
  rcases Nat.mod_two_eq_zero_or_one (exc J G) with ev | od
  swap
  · exact ⟨exc J G, od, by omega, Few.mk' (fz.mono SU) cU rfl⟩
  refine ⟨exc J G + 3, by omega, by omega, ?_⟩
  have Gd : G d = F d := fz.out d dS
  obtain ⟨i, im, hi⟩ := fromx x xV y yV
  have i0 : i ≠ 0 := fun h => xy (by rw [h] at hi; exact hi)
  have i1 : i ≠ 1 := by
    intro h
    rw [h, Function.iterate_one] at hi
    apply ad
    have h1 : F d x = F a x := by rw [← cell_eq, hi, ax]
    by_contra q
    exact cells_ne Sq q x h1.symm
  set I := arc Q x 0 i with hI
  have sub : ∀ r ∈ I, r ∈ V := by
    intro r hr
    obtain ⟨k, -, rfl⟩ := mem_image.1 hr
    clear hr
    induction k with
    | zero => exact xV
    | succ k ih => rw [Function.iterate_succ_apply']; exact QV _ ih
  have pts : ∀ k, 0 < k → k < i → Q^[k] x ≠ x ∧ Q^[k] x ≠ y ∧ Q^[k] x ≠ z := by
    intro k k0 ki
    refine ⟨period x xV k k0 (by omega), fun e => ?_, fun e => ?_⟩
    · have xk : Q^[k] x ∈ V := by
        clear e k0 ki
        induction k with
        | zero => exact xV
        | succ k ih => rw [Function.iterate_succ_apply']; exact QV _ ih
      have : Q^[i - k] (Q^[k] x) = Q^[k] x := by
        rw [← Function.iterate_add_apply, show i - k + k = i by omega, hi, e]
      exact period _ xk _ (by omega) (by omega) this
    · have : Q^[k] x ∈ I := mem_image.2 ⟨k, mem_Ico.2 ⟨Nat.zero_le _, ki⟩, rfl⟩
      exact zV (e ▸ sub _ this)
  have ai : I.image (cyc x y z) = I.image Q := by
    refine arc_image' Q (cyc x y z) x (Nat.pos_of_ne_zero i0) (fun k k0 ki => ?_) ?_
    · obtain ⟨p1, p2, p3⟩ := pts k k0 ki
      exact cyc_other p1 p2 p3
    · rw [hi]; exact cyc_x xy (Ne.symm zx) (Ne.symm zy)
  have img2 : I.image (G t) = I.image (G d) := by
    have e1 : I.image (G t) = (I.image (cyc x y z)).image (F t) := by
      rw [image_image, Gt]; rfl
    have e2' : I.image (G d) = (I.image Q).image (F t) := by
      rw [image_image, Gd]
      exact image_congr fun r _ => (cell_eq r).symm
    rw [e1, e2', ai]
  have xI : x ∈ I := mem_image.2 ⟨0, mem_Ico.2 ⟨le_rfl, Nat.pos_of_ne_zero i0⟩, rfl⟩
  have yI : y ∈ Iᶜ := mem_compl.2 fun h => by
    obtain ⟨k, hk, e⟩ := mem_image.1 h
    have ki := (mem_Ico.1 hk).2
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at e; exact xy e
    · exact (pts k h0 ki).2.1 e
  have zI : z ∈ Iᶜ := mem_compl.2 fun h => zV (sub _ h)
  have val : ∀ r, r ≠ x → r ≠ y → r ≠ z → J r (G t r) = t := fun r h1 h2 h3 => by
    rw [Gt, No r h1 h2 h3, Sq.cell]
  have vx : J x (G t x) = a := by rw [Gt, Nx, Sq.cell]
  have vy : J y (G t y) = a := by rw [Gt, Ny, Sq.cell]
  have vz : J z (G t z) = b := by rw [Gt, Nz, Sq.cell]
  have dn : d ∉ syms J (G t) := fun h => dS (subN (Gt ▸ h))
  have ex := exchange Sq n0 G td Gd dn I img2 ⟨x, xI⟩ ⟨y, yI⟩
  have inter : ((I.image fun r => J r (G t r)) ∩ (Iᶜ.image fun r => J r (G t r))) = {a, t} := by
    obtain ⟨p1, p2, p3⟩ := pts 1 (by omega) (by omega)
    have q1I : Q^[1] x ∈ I := mem_image.2 ⟨1, mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, rfl⟩
    have q1 := val _ p1 p2 p3
    have qzV := QVo z zV
    have qz : Q z ≠ z := by
      intro e
      have h1 : F d z = F t z := by rw [← cell_eq, e]
      exact cells_ne Sq td.symm z h1
    have qzI : Q z ∈ Iᶜ := mem_compl.2 fun h => qzV (sub _ h)
    have q2 := val (Q z) (fun e => qzV (e ▸ xV)) (fun e => qzV (e ▸ yV)) qz
    refine Subset.antisymm (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨r, rI, e⟩ := mem_image.1 (mem_inter.1 hs).1
      by_cases h1 : r = x
      · rw [h1, vx] at e; rw [← e]; simp
      have h2 : r ≠ y := fun h => mem_compl.1 yI (h ▸ rI)
      have h3 : r ≠ z := fun h => mem_compl.1 zI (h ▸ rI)
      rw [val r h1 h2 h3] at e; rw [← e]; simp
    · rw [mem_inter]
      rcases mem_insert.1 hs with h | h
      · rw [h]; exact ⟨mem_image.2 ⟨x, xI, vx⟩, mem_image.2 ⟨y, yI, vy⟩⟩
      · rw [mem_singleton] at h
        rw [h]; exact ⟨mem_image.2 ⟨_, q1I, q1⟩, mem_image.2 ⟨_, qzI, q2⟩⟩
  rw [inter, card_pair at'] at ex
  exact Few.mk' ((fz.mono SU).swap td (by simp [hU]) (by simp [hU]) I img2) cU (by omega)

end Spectrum
