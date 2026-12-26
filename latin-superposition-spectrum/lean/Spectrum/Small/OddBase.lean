module

public import Spectrum.Small.Final

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- An odd excess at most `9` from at most four symbols. -/
def OddSmall (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) : Prop := ∃ e, e % 2 = 1 ∧ e ≤ 9 ∧ Few J F 4 e

/-- A disconnected graph of three symbols gives the excess `3`. -/
theorem three_disconnected (Sq : Square J F) (n0 : 0 < n) {t a b : Fin n} (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b)
    (I : Finset (Fin n)) (ne : I.Nonempty) (nu : I ≠ univ) (Ia : ∀ x ∈ I, Pm F t a x ∈ I)
    (Ib : ∀ x ∈ I, Pm F t b x ∈ I) : Few J F 4 3 := by
  have img : ∀ d, (∀ x ∈ I, Pm F t d x ∈ I) → I.image (F d) = I.image (F t) := by
    intro d inv
    have im : I.image (Pm F t d) = I := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injective _ (Pm F t d).injective).ge
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      exact inv z hz
    conv_rhs => rw [← im]
    rw [image_image]
    exact image_congr fun x _ => (Pm_spec F t d x).symm
  obtain ⟨x, hx⟩ := ne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ I := by
    by_contra c
    push Not at c
    exact nu (eq_univ_of_forall c)
  set U : Finset (Fin n) := {t, a, b} with hU
  have tU : t ∈ U := by simp [hU]
  have aU : a ∈ U := by simp [hU]
  have bU : b ∈ U := by simp [hU]
  have c1 : I.image (F t) = I.image (F a) := (img a Ia).symm
  set G := swapRows F t a I c1 with hG
  have fz : Fz F U G := (Fz.self U).swap ta tU aU I c1
  have Gt : ∀ v, G t v = if v ∈ I then F a v else F t v := swap_p F ta I c1
  have Ga : ∀ v, G a v = if v ∈ I then F t v else F a v := swap_q F ta I c1
  have Gb : G b = F b := swap_other F I c1 tb.symm ab.symm
  have c2 : I.image (G a) = I.image (G b) := by
    rw [image_congr (g := F t) fun v hv => by rw [Ga, if_pos (mem_coe.1 hv)], Gb, img b Ib]
  set G' := swapRows G a b I c2 with hG'
  have fz' : Fz F U G' := fz.swap ab aU bU I c2
  have G't : G' t = G t := swap_other G I c2 ta tb
  have G'a : ∀ v, G' a v = if v ∈ I then F b v else F a v := by
    intro v
    rw [hG', swap_p G ab, Gb, Ga]
    split_ifs <;> rfl
  have G'b : ∀ v, G' b v = if v ∈ I then F t v else F b v := by
    intro v
    rw [hG', swap_q G ab, Gb, Ga]
    split_ifs <;> rfl
  have two : ∀ (c u v : Fin n), u ≠ v → (∀ r, G' c r = if r ∈ I then F u r else F v r) → nsym J (G' c) = 2 := by
    intro c u v uv g
    have s : syms J (G' c) = {u, v} := by
      refine syms_of (fun r => ?_) fun s hs => ?_
      · rw [g]; split_ifs <;> rw [Sq.cell] <;> simp
      · rcases mem_insert.1 hs with h | h
        · exact ⟨x, by rw [g, if_pos hx, Sq.cell, h]⟩
        · rw [mem_singleton] at h
          exact ⟨w, by rw [g, if_neg hw, Sq.cell, h]⟩
    rw [nsym_eq, s, card_pair uv]
  have e1 := two t a t ta.symm (fun r => by rw [G't, Gt])
  have e2 := two a b a ab.symm G'a
  have e3 := two b t b tb G'b
  refine Few.mk' fz' (card_le_three.trans (by norm_num)) ?_
  rw [fz'.exc Sq n0, sum_insert (by simp [ta, tb]), sum_pair ab, e1, e2, e3]
  norm_num

/-- A cycle `V` of the pair `(t, d)`, of length `m ≥ 3`. -/
structure CycleAt (F : Fin n → Perm (Fin n)) (t d : Fin n) (V : Finset (Fin n)) (m : ℕ) : Prop where
  m3 : 3 ≤ m
  card : V.card = m
  inv : ∀ x ∈ V, Pm F t d x ∈ V
  out : ∀ x ∉ V, Pm F t d x ∉ V
  reach : ∀ x ∈ V, ∀ y ∈ V, ∃ i < m, (Pm F t d)^[i] x = y
  period : ∀ x ∈ V, ∀ i, 0 < i → i < m → (Pm F t d)^[i] x ≠ x
  per : ∀ x ∈ V, (Pm F t d)^[m] x = x

theorem exists_cycle {t d : Fin n} {m : ℕ} (m3 : 3 ≤ m) (x0 : Fin n)
    (len : Function.minimalPeriod (Pm F t d) x0 = m) : ∃ V, CycleAt F t d V m ∧ x0 ∈ V := by
  set Q := Pm F t d with hQ
  set V := (range m).image (fun k => Q^[k] x0) with hV
  have per : Q^[m] x0 = x0 := len ▸ Function.iterate_minimalPeriod
  have inj : Set.InjOn (fun k => Q^[k] x0) (range m) := by
    rw [coe_range, ← len]; exact Function.iterate_injOn_Iio_minimalPeriod
  have cV : V.card = m := by rw [hV, card_image_of_injOn inj, card_range]
  have mem : ∀ k, Q^[k] x0 ∈ V := by
    intro k
    refine mem_image.2 ⟨k % m, mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    exact Function.IsPeriodicPt.iterate_mod_apply per k
  have QV : ∀ x ∈ V, Q x ∈ V := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    rw [← Function.iterate_succ_apply' Q]
    exact mem _
  have QVo : ∀ x ∉ V, Q x ∉ V := by
    intro x hx h
    have im : V.image Q = V := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injective _ Q.injective).ge
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      exact QV z hz
    rw [← im] at h
    obtain ⟨z, hz, e⟩ := mem_image.1 h
    exact hx (Q.injective e ▸ hz)
  have fromx : ∀ x ∈ V, ∀ y ∈ V, ∃ i < m, Q^[i] x = y := by
    intro x hx y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    have km := mem_range.1 hk
    have lm := mem_range.1 hl
    refine ⟨(l + m - k) % m, Nat.mod_lt _ (by omega), ?_⟩
    rw [← Function.iterate_add_apply]
    have e : ((l + m - k) % m + k) % m = l := by
      rw [Nat.mod_add_mod, show l + m - k + k = l + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lm]
    rw [← Function.IsPeriodicPt.iterate_mod_apply per, e]
  have period : ∀ x ∈ V, ∀ i, 0 < i → i < m → Q^[i] x ≠ x := by
    intro x hx i i0 im e
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    have h1 : Q^[k] (Q^[i] x0) = Q^[k] x0 := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact e
    have h2 := (Q.injective.iterate k) h1
    have := inj (mem_coe.2 (mem_range.2 im)) (mem_coe.2 (mem_range.2 (show 0 < m by omega))) h2
    omega
  have QQ : ∀ x ∈ V, Q (Q x) ≠ x := fun x hx => period x hx 2 (by norm_num) (by omega)
  refine ⟨V, ⟨m3, cV, QV, QVo, fromx, period, fun x hx => ?_⟩, by simpa using mem 0⟩
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx
  change Q^[m] (Q^[k] x0) = Q^[k] x0
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, per]

/-- The symbol `a` with `(F t)⁻¹ (F a) x = y`. -/
def a0 (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (t x y : Fin n) : Fin n := J x (F t y)

theorem a0_cell (Sq : Square J F) (t x y : Fin n) : F (a0 J F t x y) x = F t y := ((sym_iff Sq _ _ _).1 rfl).symm

theorem a0_ne (Sq : Square J F) {t x y : Fin n} (ne : x ≠ y) : a0 J F t x y ≠ t := by
  intro e
  have h := a0_cell Sq t x y
  rw [e] at h
  exact ne ((F t).injective h)

theorem a0_Pm (Sq : Square J F) (t x y : Fin n) : Pm F t (a0 J F t x y) x = y :=
  (F t).injective (by rw [Pm_spec, a0_cell Sq])

end Spectrum
