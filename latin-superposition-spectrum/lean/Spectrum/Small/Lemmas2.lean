module

public import Spectrum.Small.Lemmas
public import Spectrum.Main

/-!
# Lemmas `two` and `favourable`
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

section
variable {t a x y z b c : Fin n} (Sq : Square J F) (D : Data J F t a x y z b c) (n4 : 4 ≤ n)
include Sq D n4

theorem bc_ne (Htc : Ham F t c) : b ≠ c := by
  intro e
  have h1 : F c z = F t x := e ▸ D.b_def
  have h2 : F t z = F c x := D.c_def.symm
  have p1 : Pm F t c z = x := (F t).injective (by rw [Pm_spec, h1])
  have p2 : Pm F t c x = z := (F t).injective (by rw [Pm_spec, h2])
  have closed : ∀ r ∈ ({x, z} : Finset (Fin n)), Pm F t c r ∈ ({x, z} : Finset (Fin n)) := by
    intro r hr
    rcases mem_insert.1 hr with h | h
    · rw [h, p2]; simp
    · rw [mem_singleton] at h; rw [h, p1]; simp
  have all := Htc {x, z} ⟨x, mem_insert_self _ _⟩ closed
  have : y ∈ ({x, z} : Finset (Fin n)) := all ▸ mem_univ y
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h
  exacts [D.xy h.symm, D.yz h]

/-- Lemma `two`: the factorization with `N₀ = T (x z)`, and after the exchange with `a`. -/
theorem two (Htc : Ham F t c) : ∃ G G' : Fin n → Perm (Fin n), Fz F {t, a, b, c} G ∧ Fz F {t, a, b, c} G' ∧
    (exc J G = 5 ∨ exc J G = 6) ∧ (Ham F t b → Ham F b c → exc J G = 6) ∧ exc J G' = exc J G + 2 ∧
    G' t = N1 F t x y z ∧ G' a = F a * Equiv.swap x y ∧ (∀ d ∉ ({t, a, b, c} : Finset (Fin n)), G' d = F d) := by
  have n0 : 0 < n := by omega
  have bc := bc_ne Sq D n4 Htc
  have tc := D.ct.symm
  have tb := D.bt.symm
  set S : Finset (Fin n) := {t, b, c} with hS
  have tS : t ∈ S := by simp [hS]
  have bS : b ∈ S := by simp [hS]
  have cS : c ∈ S := by simp [hS]
  have c3 : S.card = 3 := by
    rw [hS, card_insert_of_notMem (by simp [tb, tc]), card_pair bc]
  set N0 : Perm (Fin n) := F t * Equiv.swap x z with hN0
  have Nx : N0 x = F c x := by rw [hN0, Perm.mul_apply, Equiv.swap_apply_left, D.c_def]
  have Nz : N0 z = F b z := by rw [hN0, Perm.mul_apply, Equiv.swap_apply_right, D.b_def]
  have No : ∀ r, r ≠ x → r ≠ z → N0 r = F t r := fun r h1 h2 => by
    rw [hN0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have Ny : N0 y = F t y := No y D.xy.symm D.yz
  have sN : syms J N0 = S := by
    refine syms_of (fun r => ?_) fun s hs => ?_
    · simp only [hS, mem_insert, mem_singleton]
      by_cases rx : r = x
      · rw [rx, Nx, Sq.cell]; exact Or.inr (Or.inr rfl)
      by_cases rz : r = z
      · rw [rz, Nz, Sq.cell]; exact Or.inr (Or.inl rfl)
      rw [No r rx rz, Sq.cell]; exact Or.inl rfl
    · simp only [hS, mem_insert, mem_singleton] at hs
      rcases hs with h | h | h <;> subst h
      · exact ⟨y, by rw [Ny, Sq.cell]⟩
      · exact ⟨z, by rw [Nz, Sq.cell]⟩
      · exact ⟨x, by rw [Nx, Sq.cell]⟩
  obtain ⟨G, fz, Gt⟩ := Fz.of_factor Sq S tS N0 sN.subset
  have nf : ∀ c' ∈ S, c' ≠ t → ∀ u ∈ S, G c' ≠ F u := by
    intro c' _ ne u hu
    obtain ⟨r, hr⟩ := (mem_syms Sq _ _).1 (sN.symm ▸ hu : u ∈ syms J N0)
    exact fz.not_full Sq (Ne.symm ne) (x := r) (s := u) (by rw [Gt]; exact hr)
  have two : ∀ c' ∈ S, c' ≠ t → 2 ≤ nsym J (G c') := by
    intro c' hc ne
    have pos := nsym_pos (J := J) (G c') n0
    by_contra q
    obtain ⟨u, hu⟩ := card_eq_one.1 (show (syms J (G c')).card = 1 by rw [← nsym_eq]; omega)
    refine nf c' hc ne u (fz.syms Sq hc (hu ▸ mem_singleton_self u)) (eq_of_syms Sq fun r => ?_)
    have : J r (G c' r) ∈ syms J (G c') := mem_image.2 ⟨r, mem_univ _, rfl⟩
    rw [hu] at this
    exact mem_singleton.1 this
  have three : ∀ c' ∈ S, nsym J (G c') ≤ 3 := fun c' hc => c3 ▸ card_le_card (fz.syms Sq hc)
  have nt : nsym J (G t) = 3 := by rw [Gt, nsym_eq, sN, c3]
  have E : exc J G = (nsym J (G t) - 1) + ((nsym J (G b) - 1) + (nsym J (G c) - 1)) := by
    rw [fz.exc Sq n0, sum_insert (by simp [tb, tc]), sum_pair bc]
  -- the factor with the cell of `t` in the row `x` has three symbols
  have big : ∃ c' ∈ S, c' ≠ t ∧ nsym J (G c') = 3 := by
    have cell : ∃ c' ∈ S, G c' x = F t x := by
      have m := fz.mult x (F t x)
      rw [mult_square Sq] at m
      unfold mult at m
      obtain ⟨d, hd⟩ := card_eq_one.1 m
      have dm : d ∈ univ.filter fun i => G i x = F t x := hd ▸ mem_singleton_self d
      have dx := (mem_filter.1 dm).2
      refine ⟨d, by_contra fun q => ?_, dx⟩
      rw [fz.out d q] at dx
      have : d = t := by
        have h1 := Sq.cell d x
        rw [dx, Sq.cell] at h1
        exact h1.symm
      exact q (this ▸ tS)
    obtain ⟨c', hc, cx⟩ := cell
    have ne : c' ≠ t := by
      intro e
      rw [e, Gt, Nx] at cx
      exact cells_ne Sq D.ct x cx
    refine ⟨c', hc, ne, le_antisymm (three c' hc) ?_⟩
    by_contra q
    have two' := two c' hc ne
    obtain ⟨u, v, uv, e⟩ := card_eq_two.1 (show (syms J (G c')).card = 2 by rw [← nsym_eq]; omega)
    have tin : t ∈ syms J (G c') := (mem_syms Sq _ _).2 ⟨x, cx⟩
    obtain ⟨s, st, es⟩ : ∃ s, s ≠ t ∧ syms J (G c') = {t, s} := by
      rw [e, mem_insert, mem_singleton] at tin
      rcases tin with h | h
      · exact ⟨v, fun q => uv (h.symm.trans q.symm), by rw [e, h]⟩
      · exact ⟨u, fun q => uv (q.trans h), by rw [e, h, pair_comm]⟩
    have vals : ∀ r, G c' r = F t r ∨ G c' r = F s r := by
      intro r
      obtain ⟨w, hw, q⟩ := (syms_sub Sq (G c') _).1 es.subset r
      rcases mem_insert.1 hw with h | h
      · exact Or.inl (h ▸ q)
      · rw [mem_singleton] at h; exact Or.inr (h ▸ q)
    have inv := two_invariant Sq st.symm (G c') vals
    have inI : ∀ r, G c' r = F t r → r = x ∨ r = z := by
      intro r hr
      by_contra w
      push Not at w
      have : G c' r = G t r := by rw [Gt, No r w.1 w.2, hr]
      exact ne (fz.distinct Sq this)
    have x' := inv x cx
    have pz : Pm F t s x = z := by
      rcases inI _ x' with h | h
      · exact absurd h (no_fix Sq st.symm x)
      · exact h
    have sc : s = c := by
      by_contra w
      have h1 : F t z = F s x := by rw [← pz]; exact Pm_spec F t s x
      exact cells_ne Sq w x (h1.symm.trans D.c_def.symm)
    have zc : G c' z = F t z := pz ▸ x'
    have z' := inv z zc
    have px : Pm F t s z = x := by
      rcases inI _ z' with h | h
      · exact h
      · exact absurd h (no_fix Sq st.symm z)
    have sb : s = b := by
      by_contra w
      have h1 : F t x = F s z := by rw [← px]; exact Pm_spec F t s z
      exact cells_ne Sq w z (h1.symm.trans D.b_def.symm)
    exact bc (sb.symm.trans sc)
  have bT := two b bS D.bt
  have cT := two c cS D.ct
  have b3 := three b bS
  have c3' := three c cS
  have val : exc J G = 5 ∨ exc J G = 6 := by
    obtain ⟨c', hc, ne, h3⟩ := big
    simp only [hS, mem_insert, mem_singleton] at hc
    rcases hc with h | h | h
    · exact absurd h ne
    · rw [h] at h3; omega
    · rw [h] at h3; omega
  -- pairwise Hamiltonian symbols
  have six : Ham F t b → Ham F b c → exc J G = 6 := by
    intro Htb Hbc
    have H : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Ham F u v := by
      intro u hu v hv uv
      simp only [hS, mem_insert, mem_singleton] at hu hv
      rcases hu with h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 <;> rw [h1, h2] at uv ⊢
      all_goals first
        | exact absurd rfl uv
        | assumption
        | exact Ham.symm (by assumption)
    have h3 : ∀ c' ∈ S, c' ≠ t → nsym J (G c') = 3 := fun c' hc ne =>
      le_antisymm (three c' hc) (three_of_ne Sq n0 H _ (fz.syms Sq hc) (nf c' hc ne))
    rw [E, nt, h3 b bS D.bt, h3 c cS D.ct]
  -- the exchange with `a`
  set U : Finset (Fin n) := {t, a, b, c} with hU
  have SU : S ⊆ U := by
    intro w hw
    simp only [hS, mem_insert, mem_singleton] at hw
    rcases hw with h | h | h <;> simp [hU, h]
  have fzU : Fz F U G := ⟨fun w hw => fz.out w fun q => hw (SU q), fz.mult⟩
  have aS : a ∉ S := by simp [hS, D.ta.symm, D.ba.symm, D.ca.symm]
  have Ga : G a = F a := fz.out a aS
  have img : ({x, y} : Finset (Fin n)).image (G t) = ({x, y} : Finset (Fin n)).image (G a) := by
    rw [image_insert, image_singleton, image_insert, image_singleton, Gt, Ga, Nx, Ny, D.c_def, D.y_def, ← D.z_def,
      pair_comm]
  set G' := swapRows G t a {x, y} img with hG'
  have fz' : Fz F U G' := fzU.swap D.ta (by simp [hU]) (by simp [hU]) _ img
  have G't : G' t = N1 F t x y z := by
    refine Equiv.ext fun r => ?_
    rw [hG', swap_p G D.ta]
    by_cases rx : r = x
    · rw [rx, if_pos (mem_insert_self _ _), Ga, N1_x D]
    by_cases ry : r = y
    · rw [ry, if_pos (mem_insert_of_mem (mem_singleton_self _)), Ga, N1_y D]
    rw [if_neg (by simp [rx, ry]), Gt]
    by_cases rz : r = z
    · rw [rz, Nz, N1_z D]
    rw [No r rx rz, N1_other rx ry rz]
  have G'a : G' a = F a * Equiv.swap x y := by
    refine Equiv.ext fun r => ?_
    rw [hG', swap_q G D.ta, Perm.mul_apply]
    by_cases rx : r = x
    · rw [rx, if_pos (mem_insert_self _ _), Equiv.swap_apply_left, Gt, Nx, D.c_def, D.z_def]
    by_cases ry : r = y
    · rw [ry, if_pos (mem_insert_of_mem (mem_singleton_self _)), Equiv.swap_apply_right, Gt, Ny, D.y_def]
    rw [if_neg (by simp [rx, ry]), Ga, Equiv.swap_apply_of_ne_of_ne rx ry]
  have sM : syms J (F a * Equiv.swap x y) = {a, c, t} := by
    obtain ⟨w, wx, wy, -⟩ := exists_fourth n4 x y z
    have Mx : (F a * Equiv.swap x y) x = F c x := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, D.c_def, D.z_def]
    have My : (F a * Equiv.swap x y) y = F t y := by rw [Perm.mul_apply, Equiv.swap_apply_right, D.y_def]
    have Mo : ∀ r, r ≠ x → r ≠ y → (F a * Equiv.swap x y) r = F a r := fun r h1 h2 => by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine syms_of (fun r => ?_) fun s hs => ?_
    · simp only [mem_insert, mem_singleton]
      by_cases rx : r = x
      · rw [rx, Mx, Sq.cell]; exact Or.inr (Or.inl rfl)
      by_cases ry : r = y
      · rw [ry, My, Sq.cell]; exact Or.inr (Or.inr rfl)
      rw [Mo r rx ry, Sq.cell]; exact Or.inl rfl
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with h | h | h <;> subst h
      · exact ⟨w, by rw [Mo w wx wy, Sq.cell]⟩
      · exact ⟨x, by rw [Mx, Sq.cell]⟩
      · exact ⟨y, by rw [My, Sq.cell]⟩
  have e := swap_exc G D.ta {x, y} img J n0
  rw [← hG'] at e
  have nM : nsym J (G' a) = 3 := by
    rw [G'a, nsym_eq, sM, card_insert_of_notMem (by simp [D.ca.symm, D.ta.symm]), card_pair D.ct]
  have nN : nsym J (G' t) = 3 := by
    rw [G't, nsym_eq, syms_N1 Sq D n4, card_insert_of_notMem (by simp [D.ta, D.bt.symm]), card_pair D.ba.symm]
  have na : nsym J (G a) = 1 := by rw [Ga, nsym_eq, syms_F Sq n0, card_singleton]
  rw [nM, nN, na, nt] at e
  refine ⟨G, G', fzU, fz', val, six, by omega, G't, G'a, fun d hd => fz'.out d hd⟩

/-- The last statement of lemma `two`: an exchange between `M` and `f` increases the excess by `2`. -/
theorem two_more {G : Fin n → Perm (Fin n)} {U : Finset (Fin n)} (fz : Fz F U G) (Ga : G a = F a * Equiv.swap x y)
    {f : Fin n} (fU : f ∈ U) (aU : a ∈ U) (Gf : G f = F f) (ft : f ≠ t) (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c)
    (Haf : Ham F a f) : ∃ G', Fz F U G' ∧ exc J G' = exc J G + 2 := by
  have n0 : 0 < n := by omega
  set P := Pm F a f with hP
  have O : Orbit P x := orbit Haf x
  obtain ⟨m, mn, hm⟩ := O.surj y
  have m0 : m ≠ 0 := fun h => D.xy (by rw [← hm, h]; rfl)
  have m1 : m ≠ 1 := by
    intro h
    rw [h] at hm
    have h1 : F f x = F a y := by rw [← hm]; exact (Pm_spec F a f x).symm
    rw [← D.z_def] at h1
    exact cells_ne Sq fc x (h1.trans D.c_def.symm)
  set I := arc P x 0 m with hI
  have inI : ∀ k, k < n → (P^[k] x ∈ I ↔ k < m) := fun k kn => by
    rw [hI, mem_arc O (by omega) kn]; omega
  have turn : (Equiv.swap x y : Perm (Fin n)) (P^[0] x) = P^[m] x := by
    rw [hm]; exact Equiv.swap_apply_left _ _
  have fix : ∀ k, 0 < k → k < m → (Equiv.swap x y : Perm (Fin n)) (P^[k] x) = P^[k] x := by
    intro k k0 km
    refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ?_)
    · have := O.inj k 0 (by omega) n0 e
      omega
    · have := O.inj k m (by omega) mn (e.trans hm.symm)
      omega
  have ai := arc_image P (Equiv.swap x y) x (Nat.pos_of_ne_zero m0) (by omega) O fix turn
  have img : I.image (G a) = I.image (G f) := by
    have e1 : I.image (G a) = (I.image (Equiv.swap x y)).image (F a) := by
      rw [image_image, Ga]; rfl
    have e2 : I.image (G f) = (I.image P).image (F a) := by
      rw [image_image, Gf]
      exact image_congr fun w _ => (Pm_spec F a f w).symm
    rw [e1, e2, hI, ai]
  have xI : P^[0] x ∈ I := (inI 0 n0).2 (Nat.pos_of_ne_zero m0)
  have yI : y ∈ Iᶜ := mem_compl.2 fun h => by
    rw [← hm, inI m mn] at h
    exact lt_irrefl _ h
  have nd : f ∉ syms J (G a) := by
    intro h
    obtain ⟨r, hr⟩ := (mem_syms Sq _ _).1 h
    have : G a r = G f r := by rw [Gf, hr]
    exact fa (fz.distinct Sq this).symm
  have af : a ≠ f := fa.symm
  have ex := exchange Sq n0 G af Gf nd I img ⟨_, xI⟩ ⟨_, yI⟩
  have inter : ((I.image fun r => J r (G a r)) ∩ (Iᶜ.image fun r => J r (G a r))) = {a} := by
    have val : ∀ r, r ≠ x → r ≠ y → J r (G a r) = a := by
      intro r h1 h2
      rw [Ga, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Sq.cell]
    have vx : J x (G a x) = c := by
      rw [Ga, Perm.mul_apply, Equiv.swap_apply_left, ← D.z_def, ← D.c_def, Sq.cell]
    have vy : J y (G a y) = t := by
      rw [Ga, Perm.mul_apply, Equiv.swap_apply_right, ← D.y_def, Sq.cell]
    ext s
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, rI, hr⟩ := mem_image.1 h1
      obtain ⟨r', rI', hr'⟩ := mem_image.1 h2
      by_contra sa
      have rxy : r = x ∨ r = y := by
        by_contra w
        push Not at w
        exact sa (hr.symm.trans (val r w.1 w.2))
      have rxy' : r' = x ∨ r' = y := by
        by_contra w
        push Not at w
        exact sa (hr'.symm.trans (val r' w.1 w.2))
      have rx : r = x := rxy.resolve_right fun h => mem_compl.1 yI (h ▸ rI)
      have ry : r' = y := rxy'.resolve_left fun h => mem_compl.1 rI' (h ▸ xI)
      rw [rx, vx] at hr
      rw [ry, vy] at hr'
      exact D.ct (hr.trans hr'.symm)
    · intro h
      have p1I : P^[1] x ∈ I := (inI 1 (by omega)).2 (by omega)
      have p1x : P^[1] x ≠ x := fun e => by
        have := O.inj 1 0 (by omega) n0 e
        omega
      have p1y : P^[1] x ≠ y := fun e => m1 (O.inj 1 m (by omega) mn (e.trans hm.symm)).symm
      -- the row after `y`
      have q1 : P y ≠ x := by
        intro e
        have h1 : F f y = F a x := by rw [← e]; exact (Pm_spec F a f y).symm
        rw [← D.y_def] at h1
        exact cells_ne Sq ft y h1
      have q2 : P y ≠ y := no_fix Sq af y
      have qI : P y ∈ Iᶜ := by
        refine mem_compl.2 fun hq => ?_
        rcases Nat.lt_or_ge (m + 1) n with w | w
        · have e : P y = P^[m + 1] x := by rw [← hm, Function.iterate_succ_apply']
          rw [e, inI _ w] at hq
          omega
        · have e : P y = x := by
            rw [← hm, ← Function.iterate_succ_apply' P, show m.succ = n by omega, O.per]
          exact q1 e
      rw [h]
      exact ⟨mem_image.2 ⟨_, p1I, val _ p1x p1y⟩, mem_image.2 ⟨_, qI, val _ q1 q2⟩⟩
  rw [inter, card_singleton] at ex
  exact ⟨_, fz.swap af aU fU I img, ex⟩

/-- Lemma `favourable`. -/
theorem favourable {G : Fin n → Perm (Fin n)} {U : Finset (Fin n)} (fz : Fz F U G) (Gt : G t = N1 F t x y z)
    {d : Fin n} (tU : t ∈ U) (dU : d ∈ U) (Gd : G d = F d) (dt : d ≠ t) (da : d ≠ a) (db : d ≠ b) (Htd : Ham F t d)
    {i j : ℕ} (i0 : 0 < i) (ij : i < j) (jn : j < n) (hy : (Pm F t d)^[i] x = y) (hz : (Pm F t d)^[j] x = z) :
    (∃ G', Fz F U G' ∧ exc J G' = exc J G + 3 ∧ ∀ e, e ≠ t → e ≠ d → G' e = G e) ∧
      ∃ G', Fz F U G' ∧ exc J G' = exc J G + 2 := by
  have n0 : 0 < n := by omega
  set Q := Pm F t d with hQ
  have O : Orbit Q x := orbit Htd x
  have td : t ≠ d := dt.symm
  have i1 : i ≠ 1 := by
    intro h
    rw [h] at hy
    have h1 : F d x = F t y := by rw [← hy]; exact (Pm_spec F t d x).symm
    exact cells_ne Sq da x (h1.trans D.y_def)
  have ij1 : j ≠ i + 1 := by
    intro h
    have h1 : Q y = z := by rw [← hz, h, ← hy, Function.iterate_succ_apply']
    have h2 : F d y = F t z := by rw [← h1]; exact (Pm_spec F t d y).symm
    exact cells_ne Sq da y (h2.trans D.z_def)
  have jn1 : j ≠ n - 1 := by
    intro h
    have h1 : Q z = x := by
      rw [← hz, ← Function.iterate_succ_apply' Q, show j.succ = n by omega, O.per]
    have h2 : F d z = F t x := by rw [← h1]; exact (Pm_spec F t d z).symm
    exact cells_ne Sq db z (h2.trans D.b_def.symm)
  have nd : d ∉ syms J (G t) := by
    rw [Gt, syms_N1 Sq D n4]
    simp [dt, da, db]
  have val : ∀ r, r ≠ x → r ≠ y → r ≠ z → J r (G t r) = t := fun r h1 h2 h3 => by
    rw [Gt, N1_other h1 h2 h3, Sq.cell]
  have vx : J x (G t x) = a := by rw [Gt, N1_x D, Sq.cell]
  have vy : J y (G t y) = a := by rw [Gt, N1_y D, Sq.cell]
  have vz : J z (G t z) = b := by rw [Gt, N1_z D, Sq.cell]
  have pit : ∀ k, k < n → k ≠ 0 → k ≠ i → k ≠ j → J (Q^[k] x) (G t (Q^[k] x)) = t := by
    intro k kn k0 ki kj
    refine val _ (fun e => k0 (O.inj k 0 kn n0 e)) (fun e => ki (O.inj k i kn (by omega) (e.trans hy.symm)))
      (fun e => kj (O.inj k j kn jn (e.trans hz.symm)))
  -- the images of an arc
  have img : ∀ I : Finset (Fin n), I.image (cyc x y z) = I.image Q → I.image (G t) = I.image (G d) := by
    intro I h
    have e1 : I.image (G t) = (I.image (cyc x y z)).image (F t) := by
      rw [image_image, Gt]; rfl
    have e2 : I.image (G d) = (I.image Q).image (F t) := by
      rw [image_image, Gd]
      exact image_congr fun w _ => (Pm_spec F t d w).symm
    rw [e1, e2, h]
  have other : ∀ k, k < n → k ≠ 0 → k ≠ i → k ≠ j → cyc x y z (Q^[k] x) = Q^[k] x := by
    intro k kn k0 ki kj
    exact cyc_other (fun e => k0 (O.inj k 0 kn n0 e)) (fun e => ki (O.inj k i kn (by omega) (e.trans hy.symm)))
      (fun e => kj (O.inj k j kn jn (e.trans hz.symm)))
  have mem : ∀ u v k, v ≤ n → k < n → (Q^[k] x ∈ arc Q x u v ↔ u ≤ k ∧ k < v) := fun u v k h1 h2 => mem_arc O h1 h2
  constructor
  · -- the arc from `x`
    set I := arc Q x 0 i with hI
    have ai : I.image (cyc x y z) = I.image Q :=
      arc_image Q (cyc x y z) x i0 (by omega) O (fun k h1 h2 => other k (by omega) (by omega) (by omega) (by omega))
        (by rw [hy]; exact cyc_x D.xy D.xz D.yz)
    have xI : x ∈ I := (mem 0 i 0 (by omega) n0).2 ⟨le_rfl, i0⟩
    have yI : y ∈ Iᶜ := mem_compl.2 fun h => by
      rw [← hy, hI, mem 0 i i (by omega) (by omega)] at h; omega
    have zI : z ∈ Iᶜ := mem_compl.2 fun h => by
      rw [← hz, hI, mem 0 i j (by omega) jn] at h; omega
    have ex := exchange Sq n0 G td Gd nd I (img I ai) ⟨x, xI⟩ ⟨y, yI⟩
    have inter : ((I.image fun r => J r (G t r)) ∩ (Iᶜ.image fun r => J r (G t r))) = {a, t} := by
      have q1I : Q^[1] x ∈ I := (mem 0 i 1 (by omega) (by omega)).2 ⟨by omega, by omega⟩
      have q1 := pit 1 (by omega) (by omega) (Ne.symm i1) (by omega)
      have kI : Q^[i + 1] x ∈ Iᶜ := mem_compl.2 fun h => by
        rw [hI, mem 0 i _ (by omega) (by omega)] at h; omega
      have q2 := pit (i + 1) (by omega) (by omega) (by omega) (by omega)
      ext s
      rw [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, -⟩
        obtain ⟨r, rI, hr⟩ := mem_image.1 h1
        by_cases e : r = x
        · rw [e, vx] at hr; exact Or.inl hr.symm
        have ry : r ≠ y := fun h => mem_compl.1 yI (h ▸ rI)
        have rz : r ≠ z := fun h => mem_compl.1 zI (h ▸ rI)
        rw [val r e ry rz] at hr; exact Or.inr hr.symm
      · rintro (h | h) <;> rw [h]
        · exact ⟨mem_image.2 ⟨x, xI, vx⟩, mem_image.2 ⟨y, yI, vy⟩⟩
        · exact ⟨mem_image.2 ⟨_, q1I, q1⟩, mem_image.2 ⟨_, kI, q2⟩⟩
    rw [inter, card_pair D.ta.symm] at ex
    exact ⟨_, fz.swap td tU dU I (img I ai), ex, fun e h1 h2 => swap_other G I (img I ai) h1 h2⟩
  · -- the arc from `z`
    set I := arc Q x j n with hI
    have ai : I.image (cyc x y z) = I.image Q :=
      arc_image Q (cyc x y z) x jn le_rfl O (fun k h1 h2 => other k h2 (by omega) (by omega) (by omega))
        (by rw [hz, O.per]; exact cyc_z D.xy D.xz D.yz)
    have zI : z ∈ I := by
      rw [← hz, hI, mem j n j le_rfl jn]; omega
    have xI : x ∈ Iᶜ := mem_compl.2 fun h => by
      have := (mem j n 0 le_rfl n0).1 (hI ▸ h); omega
    have yI : y ∈ Iᶜ := mem_compl.2 fun h => by
      rw [← hy, hI, mem j n i le_rfl (by omega)] at h; omega
    have ex := exchange Sq n0 G td Gd nd I (img I ai) ⟨z, zI⟩ ⟨x, xI⟩
    have inter : ((I.image fun r => J r (G t r)) ∩ (Iᶜ.image fun r => J r (G t r))) = {t} := by
      have q1I : Q^[j + 1] x ∈ I := (mem j n _ le_rfl (by omega)).2 ⟨by omega, by omega⟩
      have q1 := pit (j + 1) (by omega) (by omega) (by omega) (by omega)
      have kI : Q^[1] x ∈ Iᶜ := mem_compl.2 fun h => by
        rw [hI, mem j n 1 le_rfl (by omega)] at h; omega
      have q2 := pit 1 (by omega) (by omega) (Ne.symm i1) (by omega)
      ext s
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨r, rI, hr⟩ := mem_image.1 h1
        obtain ⟨r', rI', hr'⟩ := mem_image.1 h2
        have rx : r ≠ x := fun h => mem_compl.1 xI (h ▸ rI)
        have ry : r ≠ y := fun h => mem_compl.1 yI (h ▸ rI)
        have rz' : r' ≠ z := fun h => mem_compl.1 rI' (h ▸ zI)
        by_cases e : r = z
        · rw [e, vz] at hr
          by_cases e1 : r' = x
          · rw [e1, vx] at hr'
            exact absurd (hr.trans hr'.symm) D.ba
          by_cases e2 : r' = y
          · rw [e2, vy] at hr'
            exact absurd (hr.trans hr'.symm) D.ba
          rw [val r' e1 e2 rz'] at hr'
          exact hr'.symm
        · rw [val r rx ry e] at hr; exact hr.symm
      · intro h
        rw [h]
        exact ⟨mem_image.2 ⟨_, q1I, q1⟩, mem_image.2 ⟨_, kI, q2⟩⟩
    rw [inter, card_singleton] at ex
    exact ⟨_, fz.swap td tU dU I (img I ai), ex⟩

end

end Spectrum
