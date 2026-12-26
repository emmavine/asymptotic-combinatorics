module

public import Spectrum.Small.OddBase

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

theorem odd_case1 (Sq : Square J F) (n5 : 5 ≤ n) {t d : Fin n} (td : t ≠ d) {V : Finset (Fin n)} {m : ℕ}
    (C : CycleAt F t d V m) {x y : Fin n} (xV : x ∈ V) (yV : y ∈ V) (xy : x ≠ y) (ad : a0 J F t x y ≠ d)
    (Pyx : Pm F t (a0 J F t x y) y = x) : OddSmall J F := by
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
  refine ⟨5, by norm_num, by norm_num, ?_⟩
  set a := a0 J F t x y with ha
  have at' : a ≠ t := a0t x y xy
  have ax : F a x = F t y := a0c x y
  have ay : F a y = F t x := by
    have := Pm_spec F t a y
    rw [Pyx] at this
    exact this.symm
  have img : ({x, y} : Finset (Fin n)).image (F t) = ({x, y} : Finset (Fin n)).image (F a) := by
    rw [image_insert, image_singleton, image_insert, image_singleton, ax, ay, pair_comm]
  set U : Finset (Fin n) := {t, a, d} with hU
  have tU : t ∈ U := by simp [hU]
  have aU : a ∈ U := by simp [hU]
  have dU : d ∈ U := by simp [hU]
  set G := swapRows F t a {x, y} img with hG
  have fz : Fz F U G := (Fz.self U).swap at'.symm tU aU _ img
  have Gt : ∀ r, G t r = if r = x ∨ r = y then F a r else F t r := by
    intro r
    rw [hG, swap_p F at'.symm]
    simp
  have Ga : ∀ r, G a r = if r = x ∨ r = y then F t r else F a r := by
    intro r
    rw [hG, swap_q F at'.symm]
    simp
  have Gd : G d = F d := swap_other F _ img td.symm ad.symm
  have Gtx : G t x = F a x := by rw [Gt, if_pos (Or.inl rfl)]
  have Gty : G t y = F a y := by rw [Gt, if_pos (Or.inr rfl)]
  have Gto : ∀ r, r ≠ x → r ≠ y → G t r = F t r := fun r h1 h2 => by rw [Gt, if_neg (by tauto)]
  obtain ⟨w, -, wx, wy, -⟩ : ∃ w, w ∈ (univ : Finset (Fin n)) ∧ w ≠ x ∧ w ≠ y ∧ True := by
    obtain ⟨w, h1, h2, -⟩ := exists_fourth (by omega) x y y
    exact ⟨w, mem_univ _, h1, h2, trivial⟩
  have val : ∀ r, r ≠ x → r ≠ y → J r (G t r) = t := fun r h1 h2 => by rw [Gto r h1 h2, Sq.cell]
  have vx : J x (G t x) = a := by rw [Gtx, Sq.cell]
  have vy : J y (G t y) = a := by rw [Gty, Sq.cell]
  have sG : syms J (G t) = {a, t} := by
    refine syms_of (fun r => ?_) fun s hs => ?_
    · by_cases h1 : r = x
      · rw [h1, vx]; simp
      by_cases h2 : r = y
      · rw [h2, vy]; simp
      rw [val r h1 h2]; simp
    · rcases mem_insert.1 hs with h | h
      · exact ⟨x, by rw [vx, h]⟩
      · rw [mem_singleton] at h; exact ⟨w, by rw [val w wx wy, h]⟩
  have Ga2 : syms J (G a) = {t, a} := by
    have vx' : J x (G a x) = t := by rw [Ga, if_pos (Or.inl rfl), Sq.cell]
    have vo : ∀ r, r ≠ x → r ≠ y → J r (G a r) = a := fun r h1 h2 => by rw [Ga, if_neg (by tauto), Sq.cell]
    refine syms_of (fun r => ?_) fun s hs => ?_
    · by_cases h : r = x ∨ r = y
      · rw [Ga, if_pos h, Sq.cell]; simp
      · push Not at h
        rw [vo r h.1 h.2]; simp
    · rcases mem_insert.1 hs with h | h
      · exact ⟨x, by rw [vx', h]⟩
      · rw [mem_singleton] at h; exact ⟨w, by rw [vo w wx wy, h]⟩
  have Gdn : nsym J (G d) = 1 := by rw [Gd, nsym_eq, syms_F Sq n0, card_singleton]
  have e2 : exc J G = 2 := by
    rw [fz.exc Sq n0, sum_insert (by simp [at'.symm, td]), sum_pair ad, nsym_eq, nsym_eq, sG, Ga2, Gdn,
      card_pair at', card_pair at'.symm]
    norm_num
  -- exchange with `d`
  obtain ⟨i, im, hi⟩ := fromx x xV y yV
  have i0 : i ≠ 0 := fun h => xy (by rw [h] at hi; exact hi)
  have i1 : i ≠ 1 := by
    intro h
    rw [h, Function.iterate_one] at hi
    apply ad
    have h1 : F d x = F a x := by rw [← cell_eq, hi, ax]
    by_contra q
    exact cells_ne Sq q x h1.symm
  have im1 : i ≠ m - 1 := by
    intro h
    have h1 : Q y = x := by
      rw [← hi, ← Function.iterate_succ_apply' Q, show i.succ = m by omega]
      exact per0 x xV
    apply ad
    have h2 : F d y = F a y := by rw [← cell_eq, h1, ay]
    by_contra q
    exact cells_ne Sq q y h2.symm
  set I := arc Q x 0 i with hI
  have ij : ∀ k l, k < m → l < m → Q^[k] x = Q^[l] x → k = l := by
    intro k l km lm e
    rcases lt_trichotomy k l with h | h | h
    · have : Q^[l - k] (Q^[k] x) = Q^[k] x := by
        rw [← Function.iterate_add_apply, show l - k + k = l by omega, e]
      have xk : Q^[k] x ∈ V := by
        clear e this
        induction k with
        | zero => exact xV
        | succ k ih => rw [Function.iterate_succ_apply']; exact QV _ (ih (by omega) (by omega))
      exact absurd this (period _ xk _ (by omega) (by omega))
    · exact h
    · have : Q^[k - l] (Q^[l] x) = Q^[l] x := by
        rw [← Function.iterate_add_apply, show k - l + l = k by omega, e]
      have xl : Q^[l] x ∈ V := by
        clear e this
        induction l with
        | zero => exact xV
        | succ l ih => rw [Function.iterate_succ_apply']; exact QV _ (ih (by omega) (by omega))
      exact absurd this (period _ xl _ (by omega) (by omega))
  have inI : ∀ k, k < m → (Q^[k] x ∈ I ↔ k < i) := by
    intro k km
    rw [hI]
    unfold arc
    rw [mem_image]
    constructor
    · rintro ⟨l, hl, e⟩
      have li := (mem_Ico.1 hl).2
      have := ij l k (by omega) km e
      omega
    · exact fun h => ⟨k, mem_Ico.2 ⟨Nat.zero_le _, h⟩, rfl⟩
  have Osw : Orbit (1 : Perm (Fin n)) x → True := fun _ => trivial
  have ai : I.image (Equiv.swap x y) = I.image Q := by
    have turn : (Equiv.swap x y : Perm (Fin n)) (Q^[0] x) = Q^[i] x := by
      rw [hi]; exact Equiv.swap_apply_left _ _
    have fix : ∀ k, 0 < k → k < i → (Equiv.swap x y : Perm (Fin n)) (Q^[k] x) = Q^[k] x := by
      intro k k0 ki
      refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ?_)
      · have := ij k 0 (by omega) (by omega) e
        omega
      · have := ij k i (by omega) im (e.trans hi.symm)
        omega
    exact arc_image' Q (Equiv.swap x y) x (Nat.pos_of_ne_zero i0) fix turn
  have img2 : I.image (G t) = I.image (G d) := by
    have e1 : I.image (G t) = (I.image (Equiv.swap x y)).image (F t) := by
      rw [image_image]
      refine image_congr fun r _ => ?_
      rw [Function.comp_apply]
      by_cases h1 : r = x
      · rw [h1, Gtx, Equiv.swap_apply_left, ax]
      by_cases h2 : r = y
      · rw [h2, Gty, Equiv.swap_apply_right, ay]
      rw [Gto r h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have e2' : I.image (G d) = (I.image Q).image (F t) := by
      rw [image_image, Gd]
      exact image_congr fun r _ => (cell_eq r).symm
    rw [e1, e2', ai]
  have xI : x ∈ I := (inI 0 (by omega)).2 (Nat.pos_of_ne_zero i0)
  have yI : y ∈ Iᶜ := mem_compl.2 fun h => by
    rw [← hi, inI i im] at h; exact lt_irrefl _ h
  have dn : d ∉ syms J (G t) := by
    rw [sG]; simp [ad.symm, td.symm]
  have ex := exchange Sq n0 G td Gd dn I img2 ⟨x, xI⟩ ⟨y, yI⟩
  have inter : ((I.image fun r => J r (G t r)) ∩ (Iᶜ.image fun r => J r (G t r))) = {a, t} := by
    have q1I : Q^[1] x ∈ I := (inI 1 (by omega)).2 (by omega)
    have q1x : Q^[1] x ≠ x := fun e => by have := ij 1 0 (by omega) (by omega) e; omega
    have q1y : Q^[1] x ≠ y := fun e => by have := ij 1 i (by omega) im (e.trans hi.symm); omega
    have qI : Q^[i + 1] x ∈ Iᶜ := mem_compl.2 fun h => by
      rw [inI _ (by omega)] at h; omega
    have qx : Q^[i + 1] x ≠ x := fun e => by have := ij (i + 1) 0 (by omega) (by omega) e; omega
    have qy : Q^[i + 1] x ≠ y := fun e => by have := ij (i + 1) i (by omega) im (e.trans hi.symm); omega
    refine Subset.antisymm (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨r, -, e⟩ := mem_image.1 (mem_inter.1 hs).1
      rw [← sG, ← e]
      exact mem_image.2 ⟨r, mem_univ _, rfl⟩
    · rw [mem_inter]
      rcases mem_insert.1 hs with h | h
      · rw [h]; exact ⟨mem_image.2 ⟨x, xI, vx⟩, mem_image.2 ⟨y, yI, vy⟩⟩
      · rw [mem_singleton] at h
        rw [h]; exact ⟨mem_image.2 ⟨_, q1I, val _ q1x q1y⟩, mem_image.2 ⟨_, qI, val _ qx qy⟩⟩
  rw [inter, card_pair at'] at ex
  exact Few.mk' (fz.swap td tU dU I img2) (card_le_three.trans (by norm_num)) (by omega)

end Spectrum
