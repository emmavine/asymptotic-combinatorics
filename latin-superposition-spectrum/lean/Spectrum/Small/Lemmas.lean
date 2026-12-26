module

public import Spectrum.Small.Local

/-!
# Lemmas `direct`, `two`, `favourable`
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- The data `(t, a, x)` of the basic constructions: `y = P x`, `z = P y`, `b = J(z, T x)`, `c = J(x, T z)`. -/
structure Data (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (t a x y z b c : Fin n) : Prop where
  ta : t ≠ a
  ham : Ham F t a
  y_def : F t y = F a x
  z_def : F t z = F a y
  b_def : F b z = F t x
  c_def : F c x = F t z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  bt : b ≠ t
  ba : b ≠ a
  ct : c ≠ t
  ca : c ≠ a

theorem exists_data (Sq : Square J F) (n4 : 4 ≤ n) {t a : Fin n} (ta : t ≠ a) (H : Ham F t a) (x : Fin n) :
    ∃ b c, Data J F t a x (Pm F t a x) (Pm F t a (Pm F t a x)) b c := by
  set P := Pm F t a with hP
  have O : Orbit P x := orbit H x
  set y := P x with hy
  set z := P y with hz
  have ne : ∀ i j, i < 4 → j < 4 → i ≠ j → P^[i] x ≠ P^[j] x := fun i j hi hj ij e =>
    ij (O.inj i j (by omega) (by omega) e)
  have xy : x ≠ y := ne 0 1 (by omega) (by omega) (by omega)
  have xz : x ≠ z := ne 0 2 (by omega) (by omega) (by omega)
  have yz : y ≠ z := ne 1 2 (by omega) (by omega) (by omega)
  have x3 : x ≠ P z := ne 0 3 (by omega) (by omega) (by omega)
  have yd : F t y = F a x := Pm_spec F t a x
  have zd : F t z = F a y := Pm_spec F t a y
  have bd : F (J z (F t x)) z = F t x := ((sym_iff Sq _ _ _).1 rfl).symm
  have cd : F (J x (F t z)) x = F t z := ((sym_iff Sq _ _ _).1 rfl).symm
  refine ⟨J z (F t x), J x (F t z), ta, H, yd, zd, bd, cd, xy, xz, yz, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [e] at bd
    exact xz ((F t).injective bd).symm
  · intro e
    rw [e] at bd
    have : F t (P z) = F t x := (Pm_spec F t a z).trans bd
    exact x3 ((F t).injective this).symm
  · intro e
    rw [e] at cd
    exact xz ((F t).injective cd)
  · intro e
    rw [e] at cd
    exact yz ((F t).injective (yd.trans cd))

/-- The cycle `x → y → z → x`. -/
def cyc (x y z : Fin n) : Perm (Fin n) := Equiv.swap x y * Equiv.swap y z

section Cyc
variable {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
include xy xz yz

theorem cyc_x : cyc x y z x = y := by
  rw [cyc, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne xy xz, Equiv.swap_apply_left]

theorem cyc_y : cyc x y z y = z := by
  rw [cyc, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne xz.symm yz.symm]

theorem cyc_z : cyc x y z z = x := by
  rw [cyc, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]

omit xy xz yz in
theorem cyc_other {r : Fin n} (rx : r ≠ x) (ry : r ≠ y) (rz : r ≠ z) : cyc x y z r = r := by
  rw [cyc, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ry rz, Equiv.swap_apply_of_ne_of_ne rx ry]

end Cyc

theorem exists_fourth (n4 : 4 ≤ n) (x y z : Fin n) : ∃ w : Fin n, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra c
  push Not at c
  have : (univ : Finset (Fin n)) ⊆ {x, y, z} := fun w _ => by
    simp only [mem_insert, mem_singleton]
    by_cases a : w = x
    · exact Or.inl a
    by_cases b : w = y
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (c w a b))
  have h := card_le_card this
  rw [card_univ, Fintype.card_fin] at h
  have := card_le_three (a := x) (b := y) (c := z)
  omega

/-- `N₁ = T (x y z)`. -/
def N1 (F : Fin n → Perm (Fin n)) (t x y z : Fin n) : Perm (Fin n) := F t * cyc x y z

section
variable {t a x y z b c : Fin n} (Sq : Square J F) (D : Data J F t a x y z b c) (n4 : 4 ≤ n)
include D

theorem N1_x : N1 F t x y z x = F a x := by
  rw [N1, Perm.mul_apply, cyc_x D.xy D.xz D.yz, D.y_def]

theorem N1_y : N1 F t x y z y = F a y := by
  rw [N1, Perm.mul_apply, cyc_y D.xy D.xz D.yz, D.z_def]

theorem N1_z : N1 F t x y z z = F b z := by
  rw [N1, Perm.mul_apply, cyc_z D.xy D.xz D.yz, D.b_def]

omit D in
theorem N1_other {r : Fin n} (rx : r ≠ x) (ry : r ≠ y) (rz : r ≠ z) : N1 F t x y z r = F t r := by
  rw [N1, Perm.mul_apply, cyc_other rx ry rz]

include Sq n4

theorem syms_N1 : syms J (N1 F t x y z) = {t, a, b} := by
  obtain ⟨w, wx, wy, wz⟩ := exists_fourth n4 x y z
  refine syms_of (fun r => ?_) fun s hs => ?_
  · simp only [mem_insert, mem_singleton]
    by_cases rx : r = x
    · rw [rx, N1_x D, Sq.cell]; exact Or.inr (Or.inl rfl)
    by_cases ry : r = y
    · rw [ry, N1_y D, Sq.cell]; exact Or.inr (Or.inl rfl)
    by_cases rz : r = z
    · rw [rz, N1_z D, Sq.cell]; exact Or.inr (Or.inr rfl)
    rw [N1_other rx ry rz, Sq.cell]; exact Or.inl rfl
  · simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h | h <;> subst h
    · exact ⟨w, by rw [N1_other wx wy wz, Sq.cell]⟩
    · exact ⟨x, by rw [N1_x D, Sq.cell]⟩
    · exact ⟨z, by rw [N1_z D, Sq.cell]⟩

/-- Lemma `direct`. -/
theorem direct : ∃ G, Fz F {t, a, b} G ∧ G t = N1 F t x y z ∧ 4 ≤ exc J G ∧ exc J G ≤ 6 ∧
    (exc J G < 6 → Ham F t c → ¬Ham F a b) := by
  have n0 : 0 < n := by omega
  have tS : t ∈ ({t, a, b} : Finset (Fin n)) := mem_insert_self _ _
  have c3 : ({t, a, b} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [D.ta, D.bt.symm]), card_pair D.ba.symm]
  have sN := syms_N1 Sq D n4
  obtain ⟨G, fz, Gt⟩ := Fz.of_factor Sq {t, a, b} tS (N1 F t x y z) sN.subset
  -- the other factors lose a cell of each of the three symbols
  have nf : ∀ c' ∈ ({t, a, b} : Finset (Fin n)), c' ≠ t → ∀ u ∈ ({t, a, b} : Finset (Fin n)), G c' ≠ F u := by
    intro c' _ ne u hu
    obtain ⟨r, hr⟩ := (mem_syms Sq _ _).1 (sN.symm ▸ hu : u ∈ syms J (N1 F t x y z))
    exact fz.not_full Sq (Ne.symm ne) (x := r) (s := u) (by rw [Gt]; exact hr)
  have two : ∀ c' ∈ ({t, a, b} : Finset (Fin n)), c' ≠ t → 2 ≤ nsym J (G c') := by
    intro c' hc ne
    have pos := nsym_pos (J := J) (G c') n0
    by_contra q
    obtain ⟨u, hu⟩ := card_eq_one.1 (show (syms J (G c')).card = 1 by rw [← nsym_eq]; omega)
    refine nf c' hc ne u (fz.syms Sq hc (hu ▸ mem_singleton_self u)) (eq_of_syms Sq fun r => ?_)
    have : J r (G c' r) ∈ syms J (G c') := mem_image.2 ⟨r, mem_univ _, rfl⟩
    rw [hu] at this
    exact mem_singleton.1 this
  have three : ∀ c' ∈ ({t, a, b} : Finset (Fin n)), nsym J (G c') ≤ 3 := fun c' hc =>
    c3 ▸ card_le_card (fz.syms Sq hc)
  have nt : nsym J (G t) = 3 := by rw [Gt, nsym_eq, sN, c3]
  have E : exc J G = (nsym J (G t) - 1) + ((nsym J (G a) - 1) + (nsym J (G b) - 1)) := by
    rw [fz.exc Sq n0, sum_insert (by simp [D.ta, D.bt.symm]), sum_pair D.ba.symm]
  have aS : a ∈ ({t, a, b} : Finset (Fin n)) := by simp
  have bS : b ∈ ({t, a, b} : Finset (Fin n)) := by simp
  have a2 := two a aS D.ta.symm
  have b2 := two b bS D.bt
  have a3 := three a aS
  have b3 := three b bS
  refine ⟨G, fz, Gt, by omega, by omega, fun lt Htc Hab => ?_⟩
  obtain ⟨c', hc, ne, c2⟩ : ∃ c' ∈ ({t, a, b} : Finset (Fin n)), c' ≠ t ∧ nsym J (G c') = 2 := by
    by_cases h : nsym J (G a) = 2
    · exact ⟨a, aS, D.ta.symm, h⟩
    · exact ⟨b, bS, D.bt, by omega⟩
  obtain ⟨u, v, uv, e⟩ := card_eq_two.1 (show (syms J (G c')).card = 2 from c2)
  have us : u ∈ ({t, a, b} : Finset (Fin n)) := fz.syms Sq hc (e ▸ mem_insert_self _ _)
  have vs : v ∈ ({t, a, b} : Finset (Fin n)) := fz.syms Sq hc (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have notHam : ¬Ham F u v := fun H => by
    rcases nsym_two Sq n0 uv H (G c') e.subset with q | q
    exacts [nf c' hc ne u us q, nf c' hc ne v vs q]
  -- the two symbols are not `t` and `b`
  have tb : syms J (G c') ≠ {t, b} := by
    intro e'
    have vals : ∀ r, G c' r = F t r ∨ G c' r = F b r := by
      intro r
      obtain ⟨s, hs, q⟩ := (syms_sub Sq (G c') _).1 e'.subset r
      rcases mem_insert.1 hs with rfl | hs
      · exact Or.inl q
      · rw [mem_singleton] at hs; subst hs; exact Or.inr q
    have inv := two_invariant Sq D.bt.symm (G c') vals
    have inI : ∀ r, G c' r = F t r → r = x ∨ r = y ∨ r = z := by
      intro r hr
      by_contra q
      push Not at q
      have : G c' r = G t r := by rw [Gt, N1_other q.1 q.2.1 q.2.2, hr]
      exact ne (fz.distinct Sq this)
    have zI : G c' z = F t z := by
      refine (vals z).resolve_right fun q => ?_
      have : G c' z = G t z := by rw [Gt, N1_z D, q]
      exact ne (fz.distinct Sq this)
    have zx : Pm F t b z = x := (F t).injective (by rw [Pm_spec, D.b_def])
    have xI := inv z zI
    rw [zx] at xI
    have x' := inv x xI
    rcases inI _ x' with q | q | q
    · exact no_fix Sq D.bt.symm x q
    · have h1 : F t y = F b x := by rw [← q]; exact Pm_spec F t b x
      rw [D.y_def] at h1
      exact cells_ne Sq D.ba.symm x h1
    · have h1 : F t z = F b x := by rw [← q]; exact Pm_spec F t b x
      have cb : c = b := by
        by_contra w
        exact cells_ne Sq w x (D.c_def.trans h1)
      rw [cb] at Htc
      have closed : ∀ r ∈ ({x, z} : Finset (Fin n)), Pm F t b r ∈ ({x, z} : Finset (Fin n)) := by
        intro r hr
        rcases mem_insert.1 hr with h | h
        · rw [h, q]; simp
        · rw [mem_singleton] at h; rw [h, zx]; simp
      have all := Htc {x, z} ⟨x, mem_insert_self _ _⟩ closed
      have : y ∈ ({x, z} : Finset (Fin n)) := all ▸ mem_univ y
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      exacts [D.xy h.symm, D.yz h]
  have pair : ({u, v} : Finset (Fin n)) = {a, b} := by
    simp only [mem_insert, mem_singleton] at us vs
    rcases us with h1 | h1 | h1 <;> rcases vs with h2 | h2 | h2 <;> rw [h1, h2] at uv notHam e ⊢
    all_goals first
      | exact absurd rfl uv
      | rfl
      | exact pair_comm _ _
      | exact absurd D.ham notHam
      | exact absurd (Ham.symm D.ham) notHam
      | exact absurd e tb
      | exact absurd (e.trans (pair_comm _ _)) tb
  have : syms J (G c') = {a, b} := e.trans pair
  rcases nsym_two Sq n0 D.ba.symm Hab (G c') this.subset with q | q
  exacts [nf c' hc ne a aS q, nf c' hc ne b bS q]

end

end Spectrum
