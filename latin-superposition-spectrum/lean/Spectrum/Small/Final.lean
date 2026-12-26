module

public import Spectrum.Small.Quad

/-!
# The small excesses (proposition 3.1): `SmallExcess`
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- A bounded number of symbols realises `e`. -/
def Few (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (m e : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ m ∧ Realises J F S e

theorem Few.mk' {S : Finset (Fin n)} {G : Fin n → Perm (Fin n)} {m e : ℕ} (h : Fz F S G) (c : S.card ≤ m)
    (x : exc J G = e) : Few J F m e := ⟨S, c, h.realises x⟩

theorem card5 {α : Type*} [DecidableEq α] (a b c d e : α) : ({a, b, c, d, e} : Finset α).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ card_le_four)

theorem card6 {α : Type*} [DecidableEq α] (a b c d e f : α) : ({a, b, c, d, e, f} : Finset α).card ≤ 6 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card5 _ _ _ _ _))

/-- Lemma `oddH`, the values `11` and `13`. -/
theorem eleven (Sq : Square J F) {H : Finset (Fin n)} {μ : ℕ} (A : Almost F H μ) (big : (100 * μ + 101) ^ 3 < n) :
    Few J F 12 11 ∧ Few J F 12 13 := by
  have nb : 100 * μ + 101 ≤ (100 * μ + 101) ^ 3 := Nat.le_self_pow (by norm_num) _
  have n4 : 4 ≤ n := by omega
  have n0 : 0 < n := by omega
  obtain ⟨W, cW, good⟩ := quad Sq H A big
  obtain ⟨⟨t, a, x⟩, qW⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) cW)
  obtain ⟨d, g⟩ := good _ qW
  have D := exists_data' Sq n4 g.ta (A.ham t g.tH a g.aH g.ta) x
  have cH := g.cH
  have db := g.db
  obtain ⟨i, j, i0, ij, jn, hy, hz⟩ := g.before
  dsimp only at D cH db hy hz i j
  generalize bsym J F t a x = b at D db
  generalize csym J F t a x = c at D cH
  generalize Pm F t a (Pm F t a x) = z at D hz
  generalize Pm F t a x = y at D hy
  have Htc := A.ham t g.tH c cH D.ct.symm
  have Htd := A.ham t g.tH d g.dH g.dt.symm
  obtain ⟨G, G', fz, fz', val, -, e2, G't, G'a, G'o⟩ := two Sq D n4 Htc
  rcases val with e0 | e0
  · have T4 : ({t, a, b, c} : Finset (Fin n)).card ≤ 4 := card_le_four
    have add : ∀ e ∈ ({6, 8, 10, 12} : Finset ℕ), Few J F 12 (5 + e) := by
      intro e he
      have h4 : (μ + 4) ^ 2 + 6 * (μ + 4) + 10 < n := by
        have : (μ + 4) ^ 2 + 6 * (μ + 4) + 10 ≤ (100 * μ + 101) ^ 3 := by
          have a1 : (μ + 4) ^ 2 + 6 * (μ + 4) + 10 ≤ (100 * μ + 101) ^ 2 := by nlinarith
          exact a1.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        omega
      obtain ⟨S, cS, dS, r⟩ := even_values Sq A T4 h4 he
      refine ⟨{t, a, b, c} ∪ S, (card_union_le _ _).trans (by omega), ?_⟩
      exact Realises.add Sq n0 dS.symm (fz.realises e0) r
    exact ⟨add 6 (by simp), add 8 (by simp)⟩
  · have dc : d ≠ c := by
      intro e
      have h1 : Pm F t c x = z := (F t).injective (by rw [Pm_spec, D.c_def])
      have O : Orbit (Pm F t d) x := orbit Htd x
      have : j = 1 := O.inj j 1 jn (by omega) (by rw [hz, e, Function.iterate_one, h1])
      omega
    have other : (univ.filter fun f : Fin n => f ∈ H ∧ f ∉ ({t, a, b, c, d} : Finset (Fin n))).Nonempty := by
      have hH : 6 ≤ H.card := by
        have := card_add_card_compl H
        rw [Fintype.card_fin] at this
        have := A.few
        omega
      obtain ⟨f, fH, fn⟩ := exists_avoiding H {t, a, b, c, d} (lt_of_le_of_lt (card5 _ _ _ _ _) (by omega))
      exact ⟨f, mem_filter.2 ⟨mem_univ _, fH, fn⟩⟩
    obtain ⟨f, hf⟩ := other
    obtain ⟨fH, fn⟩ := (mem_filter.1 hf).2
    simp only [mem_insert, mem_singleton, not_or] at fn
    obtain ⟨ft, fa, fb, fc, fd⟩ := fn
    set U : Finset (Fin n) := {t, a, b, c, d, f} with hU
    have cU : U.card ≤ 12 := (card6 _ _ _ _ _ _).trans (by norm_num)
    have sub : ({t, a, b, c} : Finset (Fin n)) ⊆ U := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h | h <;> simp [hU, h]
    have Gd : G' d = F d := G'o d (by simp [g.dt, g.da, db, dc])
    obtain ⟨⟨G3, fz3, e3, o3⟩, -⟩ := favourable Sq D n4 (fz'.mono sub) G't (d := d) (by simp [hU]) (by simp [hU]) Gd
      g.dt g.da db Htd i0 ij jn hy hz
    have G3a : G3 a = F a * Equiv.swap x y := by rw [o3 a g.ta.symm (Ne.symm g.da), G'a]
    have G3f : G3 f = F f := by rw [o3 f ft fd, G'o f (by simp [ft, fa, fb, fc])]
    obtain ⟨G4, fz4, e4⟩ := two_more Sq D n4 fz3 G3a (f := f) (by simp [hU]) (by simp [hU]) G3f ft fa fb fc
      (A.ham a g.aH f fH (Ne.symm fa))
    exact ⟨Few.mk' fz3 cU (by omega), Few.mk' fz4 cU (by omega)⟩

/-- Lemma `oddH`, the value `9`. -/
theorem nine (Sq : Square J F) {H : Finset (Fin n)} {μ : ℕ} (A : Almost F H μ) (big : (100 * μ + 101) ^ 3 < n) :
    Few J F 6 9 := by
  have nb : 100 * μ + 101 ≤ (100 * μ + 101) ^ 3 := Nat.le_self_pow (by norm_num) _
  have n4 : 4 ≤ n := by omega
  have n0 : 0 < n := by omega
  by_contra no
  obtain ⟨W, cW, good⟩ := quad Sq H A big
  -- every triple has a non-Hamiltonian pair `(a, b)`
  have key : ∀ q ∈ W, bsym J F q.1 q.2.1 q.2.2 ∉ H ∧ ¬Ham F q.2.1 (bsym J F q.1 q.2.1 q.2.2) := by
    rintro ⟨t, a, x⟩ qW
    obtain ⟨d, g⟩ := good _ qW
    have D := exists_data' Sq n4 g.ta (A.ham t g.tH a g.aH g.ta) x
    have cH := g.cH
    have db := g.db
    obtain ⟨i, j, i0, ij, jn, hy, hz⟩ := g.before
    dsimp only at D cH db hy hz i j ⊢
    generalize bsym J F t a x = b at D db ⊢
    generalize csym J F t a x = c at D cH
    generalize Pm F t a (Pm F t a x) = z at D hz
    generalize Pm F t a x = y at D hy
    have Htc := A.ham t g.tH c cH D.ct.symm
    have Htd := A.ham t g.tH d g.dH g.dt.symm
    obtain ⟨G, fz, Gt, -, e6, nH⟩ := direct Sq D n4
    have lt : exc J G < 6 := by
      refine lt_of_le_of_ne e6 fun e => no ?_
      set U : Finset (Fin n) := {t, a, b, d} with hU
      have sub : ({t, a, b} : Finset (Fin n)) ⊆ U := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h <;> simp [hU, h]
      have Gd : G d = F d := fz.out d (by simp [g.dt, g.da, db])
      obtain ⟨⟨G3, fz3, e3, -⟩, -⟩ := favourable Sq D n4 (fz.mono sub) Gt (d := d) (by simp [hU]) (by simp [hU]) Gd
        g.dt g.da db Htd i0 ij jn hy hz
      exact Few.mk' fz3 (card_le_four.trans (by norm_num)) (by omega)
    have nab := nH lt Htc
    refine ⟨fun bH => nab (A.ham a g.aH b bH D.ba.symm), nab⟩
  -- four symbols with the same `(t, x, b)`
  set φ : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n :=
    fun q => (q.1, q.2.2, bsym J F q.1 q.2.1 q.2.2) with hφ
  set T : Finset (Fin n × Fin n × Fin n) := univ ×ˢ (univ ×ˢ Hᶜ) with hT
  have cT : T.card ≤ μ * n ^ 2 := by
    rw [hT, card_product, card_product, card_univ, Fintype.card_fin]
    have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n A.few)
    exact this.trans_eq (by ring)
  obtain ⟨v, -, fib⟩ : ∃ v ∈ T, 3 < (W.filter fun q => φ q = v).card := by
    refine exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun q qW => ?_) (lt_of_le_of_lt ?_ cW)
    · exact mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _, mem_compl.2 (key q qW).1⟩⟩
    · have := Nat.mul_le_mul_right 3 cT
      exact this.trans_eq (by ring)
  obtain ⟨t, x, b⟩ := v
  set 𝒜 : Finset (Fin n) := (W.filter fun q => φ q = (t, x, b)).image fun q => q.2.1 with h𝒜
  have c𝒜 : 3 < 𝒜.card := by
    rw [h𝒜, card_image_of_injOn]
    · exact fib
    intro q hq q' hq' e
    have h1 := (mem_filter.1 (mem_coe.1 hq)).2
    have h2 := (mem_filter.1 (mem_coe.1 hq')).2
    obtain ⟨u, a, y⟩ := q
    obtain ⟨u', a', y'⟩ := q'
    simp only [hφ, Prod.mk.injEq] at h1 h2 e ⊢
    exact ⟨h1.1.trans h2.1.symm, e, h1.2.1.trans h2.2.1.symm⟩
  have mem𝒜 : ∀ a ∈ 𝒜, (t, a, x) ∈ W ∧ bsym J F t a x = b := by
    intro a ha
    obtain ⟨q, hq, e⟩ := mem_image.1 ha
    obtain ⟨qW, h⟩ := mem_filter.1 hq
    obtain ⟨u, a', y⟩ := q
    simp only [hφ, Prod.mk.injEq] at h e
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 e
    exact ⟨qW, h3⟩
  obtain ⟨a1, ha1⟩ := card_pos.1 (lt_trans (by norm_num) c𝒜)
  obtain ⟨q1, b1⟩ := mem𝒜 a1 ha1
  obtain ⟨d1, g1⟩ := good _ q1
  have D1 := exists_data' Sq n4 g1.ta (A.ham t g1.tH a1 g1.aH g1.ta) x
  have c1H := g1.cH
  dsimp only at D1 c1H
  rw [b1] at D1
  generalize hc : csym J F t a1 x = c at D1 c1H
  generalize hz : Pm F t a1 (Pm F t a1 x) = z at D1
  have tH : t ∈ H := g1.tH
  have Htc := A.ham t tH c c1H D1.ct.symm
  have bH : b ∉ H := b1 ▸ (key _ q1).1
  -- the data of `(t, c, x)`
  have Qx : Pm F t c x = z := (F t).injective (by rw [Pm_spec, D1.c_def])
  have D' := exists_data' Sq n4 D1.ct.symm Htc x
  rw [Qx] at D'
  generalize hw : Pm F t c z = w at D'
  generalize bsym J F t c x = b' at D'
  generalize csym J F t c x = c' at D'
  have bb : b' ≠ b := by
    intro e
    have h1 := D'.b_def
    rw [e, ← D1.b_def] at h1
    exact D'.yz ((F b).injective h1).symm
  -- the symbol `a*`
  have inj : ∀ (u : Fin n) (a a' : Fin n), Pm F t a u = Pm F t a' u → a = a' := by
    intro u a a' e
    have h1 : F a u = F a' u := by rw [← Pm_spec F t a u, ← Pm_spec F t a' u, e]
    have s1 := Sq.cell a u
    rw [h1, Sq.cell] at s1
    exact s1.symm
  obtain ⟨s, sA, s1, s2⟩ : ∃ s ∈ 𝒜, Pm F t s x ≠ w ∧ Pm F t s w ≠ x := by
    set B1 := 𝒜.filter fun a => Pm F t a x = w with hB1
    set B2 := 𝒜.filter fun a => Pm F t a w = x with hB2
    have c1 : B1.card ≤ 1 := card_le_one.2 fun a ha a' ha' =>
      inj x a a' ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)
    have c2 : B2.card ≤ 1 := card_le_one.2 fun a ha a' ha' =>
      inj w a a' ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)
    obtain ⟨s, sA, sn⟩ := exists_avoiding 𝒜 (B1 ∪ B2)
      (lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add c1 c2)) (by omega))
    rw [mem_union, not_or] at sn
    exact ⟨s, sA, fun e => sn.1 (mem_filter.2 ⟨sA, e⟩), fun e => sn.2 (mem_filter.2 ⟨sA, e⟩)⟩
  obtain ⟨qs, bs⟩ := mem𝒜 s sA
  obtain ⟨ds, gs⟩ := good _ qs
  have Ds := exists_data' Sq n4 gs.ta (A.ham t tH s gs.aH gs.ta) x
  dsimp only at Ds bs
  rw [bs] at Ds
  have zs : Pm F t s (Pm F t s x) = z := (F b).injective (Ds.b_def.trans D1.b_def.symm)
  have sc : s ≠ c := by
    intro e
    -- `c` is the same for all symbols of the fibre
    have h1 := Ds.c_def
    rw [zs] at h1
    have : csym J F t s x = c := by
      by_contra ne
      exact cells_ne Sq ne x (h1.trans D1.c_def.symm)
    exact Ds.ca (this.trans e.symm)
  have sb' : s ≠ b' := by
    intro e
    apply s2
    exact (F t).injective (by rw [Pm_spec, e, D'.b_def])
  have st : s ≠ t := gs.ta.symm
  have Hts := A.ham t tH s gs.aH gs.ta
  -- `a*` is favourable for `(t, c, x)`
  have Os : Orbit (Pm F t s) x := orbit Hts x
  obtain ⟨j, jn, hj⟩ := Os.surj w
  have j2 : 2 < j := by
    by_contra q
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h
    · rw [h] at hj; exact D'.xz hj
    · rw [h] at hj; exact s1 hj
    · rw [h] at hj; exact D'.yz (zs.symm.trans hj)
  obtain ⟨G1, fz1, G1t, e4, e6, -⟩ := direct Sq D' n4
  set U : Finset (Fin n) := {t, c, b', s} with hU
  have sub : ({t, c, b'} : Finset (Fin n)) ⊆ U := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h | h <;> simp [hU, h]
  have G1s : G1 s = F s := fz1.out s (by simp [st, sc, sb'])
  obtain ⟨⟨G3, fz3, e3, -⟩, ⟨G2, fz2, e2⟩⟩ := favourable Sq D' n4 (fz1.mono sub) G1t (d := s) (by simp [hU])
    (by simp [hU]) G1s st sc sb' Hts (i := 2) (j := j) (by norm_num) j2 jn zs hj
  have cU : U.card ≤ 4 := card_le_four
  have seven : ∃ G, Fz F U G ∧ exc J G = 7 := by
    rcases (show exc J G1 = 4 ∨ exc J G1 = 5 ∨ exc J G1 = 6 by omega) with h | h | h
    · exact ⟨G3, fz3, by omega⟩
    · exact ⟨G2, fz2, by omega⟩
    · exact absurd (Few.mk' fz3 (cU.trans (by norm_num)) (by omega : exc J G3 = 9)) no
  obtain ⟨G7, fz7, e7⟩ := seven
  obtain ⟨a0, a0A, a0n⟩ := exists_avoiding 𝒜 {s, b'} (lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert, mem_singleton, not_or] at a0n
  obtain ⟨q0, b0⟩ := mem𝒜 a0 a0A
  obtain ⟨d0, g0⟩ := good _ q0
  have nab : ¬Ham F a0 b := b0 ▸ (key _ q0).2
  have D0 := exists_data' Sq n4 g0.ta (A.ham t tH a0 g0.aH g0.ta) x
  dsimp only at D0 b0
  rw [b0] at D0
  have a0c : a0 ≠ c := by
    intro e
    have z0 : Pm F t a0 (Pm F t a0 x) = z := (F b).injective (D0.b_def.trans D1.b_def.symm)
    have h1 := D0.c_def
    rw [z0] at h1
    have q : csym J F t a0 x = c := by
      by_contra ne
      exact cells_ne Sq ne x (h1.trans D1.c_def.symm)
    exact D0.ca (q.trans e.symm)
  have a0b : a0 ≠ b := D0.ba.symm
  have two' := ham_two Sq n0 a0b nab
  have dis : Disjoint U {a0, b} := by
    have bt : b ≠ t := fun e => bH (e ▸ tH)
    have bc' : b ≠ c := fun e => bH (e ▸ c1H)
    have bs' : b ≠ s := fun e => bH (e ▸ gs.aH)
    refine disjoint_left.2 fun u hu h => ?_
    simp only [hU, mem_insert, mem_singleton] at hu h
    rcases h with h | h <;> subst h <;> rcases hu with h | h | h | h
    exacts [g0.ta h.symm, a0c h, a0n.2 h, a0n.1 h, bt h, bc' h, bb h.symm, bs' h]
  refine no ⟨U ∪ {a0, b}, (card_union_le _ _).trans (Nat.add_le_add cU card_le_two), ?_⟩
  exact Realises.add Sq n0 dis (fz7.realises e7) two'

end Spectrum
