module

public import Spectrum.Small.Ham

/-!
# Orbits of Hamiltonian pairs; lemma `ham` (b), (c)
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- The rows along the cycle of a Hamiltonian pair. -/
structure Orbit (P : Perm (Fin n)) (x : Fin n) : Prop where
  inj : ∀ i j, i < n → j < n → P^[i] x = P^[j] x → i = j
  surj : ∀ y, ∃ i < n, P^[i] x = y
  per : P^[n] x = x

theorem orbit {t a : Fin n} (H : Ham F t a) (x : Fin n) : Orbit (Pm F t a) x := by
  set P := Pm F t a with hP
  set m := Function.minimalPeriod P x with hm
  have m0 : 0 < m := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts (n := orderOf P) (orderOf_pos P) ?_)
    change P^[orderOf P] x = x
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have per : P^[m] x = x := Function.iterate_minimalPeriod
  have inj : Set.InjOn (fun i => P^[i] x) (range m) := by
    rw [coe_range]
    exact Function.iterate_injOn_Iio_minimalPeriod
  set I := (range m).image fun i => P^[i] x with hI
  have all : I = univ := by
    refine H I ⟨x, mem_image.2 ⟨0, mem_range.2 m0, rfl⟩⟩ fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have im := mem_range.1 hi
    change P (P^[i] x) ∈ I
    rw [← Function.iterate_succ_apply' P]
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · exact mem_image.2 ⟨i + 1, mem_range.2 h, rfl⟩
    · refine mem_image.2 ⟨0, mem_range.2 m0, ?_⟩
      have : i.succ = m := by omega
      rw [this, per]; rfl
  have mn : m = n := by
    have c := card_image_of_injOn inj
    rw [← hI, all, card_univ, Fintype.card_fin, card_range] at c
    exact c.symm
  refine ⟨fun i j hi hj e => inj (mem_coe.2 (mem_range.2 (by omega))) (mem_coe.2 (mem_range.2 (by omega))) e,
    fun y => ?_, (congrArg (fun k => P^[k] x) mn).symm.trans per⟩
  have : y ∈ I := all ▸ mem_univ y
  obtain ⟨i, hi, e⟩ := mem_image.1 this
  exact ⟨i, mn ▸ mem_range.1 hi, e⟩

/-- A part of the cycle of `P`. -/
def arc (P : Perm (Fin n)) (x : Fin n) (i j : ℕ) : Finset (Fin n) := (Ico i j).image fun k => P^[k] x

theorem mem_arc {P : Perm (Fin n)} {x : Fin n} (O : Orbit P x) {i j k : ℕ} (jn : j ≤ n) (kn : k < n) :
    P^[k] x ∈ arc P x i j ↔ i ≤ k ∧ k < j := by
  unfold arc
  rw [mem_image]
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨a, b⟩ := mem_Ico.1 hl
    have : l = k := O.inj l k (by omega) kn e
    omega
  · exact fun h => ⟨k, mem_Ico.2 h, rfl⟩

theorem image_arc (P : Perm (Fin n)) (x : Fin n) (i j : ℕ) : (arc P x i j).image P = arc P x (i + 1) (j + 1) := by
  unfold arc
  rw [image_image]
  have : (Ico (i + 1) (j + 1)) = (Ico i j).image (· + 1) := by
    rw [image_add_right_Ico]
  rw [this, image_image]
  refine image_congr fun k _ => ?_
  simp [Function.iterate_succ_apply']

/-- The exchange condition: a permutation of rows `c` which sends the last row of an arc to its first row. -/
theorem arc_image' (P c : Perm (Fin n)) (x : Fin n) {i j : ℕ} (ij : i < j)
    (fix : ∀ k, i < k → k < j → c (P^[k] x) = P^[k] x) (turn : c (P^[i] x) = P^[j] x) :
    (arc P x i j).image c = (arc P x i j).image P := by
  rw [image_arc]
  have e1 : Ico i j = insert i (Ico (i + 1) j) := by
    ext k; simp only [mem_insert, mem_Ico]; omega
  have e2 : Ico (i + 1) (j + 1) = insert j (Ico (i + 1) j) := by
    ext k; simp only [mem_insert, mem_Ico]; omega
  unfold arc
  rw [e1, e2, image_insert, image_insert, image_insert, turn]
  refine congrArg _ (((image_congr (g := id) fun w hw => ?_).trans image_id))
  obtain ⟨k, hk, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  obtain ⟨h1, h2⟩ := mem_Ico.1 hk
  exact fix k (by omega) h2

theorem arc_image (P c : Perm (Fin n)) (x : Fin n) {i j : ℕ} (ij : i < j) (jn : j ≤ n) (O : Orbit P x)
    (fix : ∀ k, i < k → k < j → c (P^[k] x) = P^[k] x) (turn : c (P^[i] x) = P^[j] x) :
    (arc P x i j).image c = (arc P x i j).image P := arc_image' P c x ij fix turn

/-! ## Lemma `ham` (b) -/

theorem syms_of {N : Perm (Fin n)} {S : Finset (Fin n)} (sub : ∀ x, J x (N x) ∈ S) (sur : ∀ s ∈ S, ∃ x, J x (N x) = s) :
    syms J N = S := by
  ext a
  unfold syms
  rw [mem_image]
  constructor
  · rintro ⟨x, -, rfl⟩; exact sub x
  · intro h
    obtain ⟨x, e⟩ := sur a h
    exact ⟨x, mem_univ _, e⟩

theorem ham_two (Sq : Square J F) (n0 : 0 < n) {t a : Fin n} (ta : t ≠ a) (H : ¬Ham F t a) :
    Realises J F {t, a} 2 := by
  unfold Ham at H
  push Not at H
  obtain ⟨I, ne, inv, nu⟩ := H
  set P := Pm F t a with hP
  have im : I.image P = I := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injective _ P.injective).ge
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact inv z hz
  have cond : I.image (F t) = I.image (F a) := by
    conv_lhs => rw [← im]
    rw [image_image]
    exact image_congr fun x _ => Pm_spec F t a x
  have S : ({t, a} : Finset (Fin n)) = {t, a} := rfl
  have fz := (Fz.self (F := F) {t, a}).swap ta (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) I cond
  obtain ⟨x, hx⟩ := ne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ I := by
    by_contra c
    push Not at c
    exact nu (eq_univ_of_forall c)
  set G := swapRows F t a I cond with hG
  have gt : ∀ v, G t v = if v ∈ I then F a v else F t v := swap_p F ta I cond
  have ga : ∀ v, G a v = if v ∈ I then F t v else F a v := swap_q F ta I cond
  have both : ∀ c ∈ ({t, a} : Finset (Fin n)), syms J (G c) = {t, a} := by
    intro c hc
    have key : ∀ (u v : Fin n), (∀ r, G c r = if r ∈ I then F u r else F v r) → syms J (G c) = {u, v} := by
      intro u v g
      refine syms_of (fun r => ?_) fun s hs => ?_
      · rw [g]; split_ifs <;> rw [Sq.cell] <;> simp
      · rcases mem_insert.1 hs with rfl | hs
        · exact ⟨x, by rw [g, if_pos hx, Sq.cell]⟩
        · rw [mem_singleton] at hs
          exact ⟨w, by rw [g, if_neg hw, Sq.cell, hs]⟩
    rcases mem_insert.1 hc with rfl | hc
    · rw [key a c gt, pair_comm]
    · rw [mem_singleton] at hc; subst hc; exact key t c ga
  refine fz.realises ?_
  rw [fz.exc Sq n0, sum_pair ta, nsym_eq, nsym_eq, both t (mem_insert_self _ _),
    both a (mem_insert_of_mem (mem_singleton_self _)), card_pair ta]

/-! ## Lemma `ham` (c) -/

/-- A factor of the graph of pairwise Hamiltonian symbols which is not one of them has three symbols. -/
theorem three_of_ne (Sq : Square J F) (n0 : 0 < n) {S : Finset (Fin n)}
    (H : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Ham F u v) (N : Perm (Fin n)) (sub : syms J N ⊆ S) (ne : ∀ u ∈ S, N ≠ F u) :
    3 ≤ nsym J N := by
  have pos := nsym_pos (J := J) N n0
  rw [nsym_eq] at pos ⊢
  by_contra c
  rcases (show (syms J N).card = 1 ∨ (syms J N).card = 2 by omega) with h | h
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    refine ne a (sub (ha ▸ mem_singleton_self a)) (eq_of_syms Sq fun x => ?_)
    have : J x (N x) ∈ syms J N := mem_image.2 ⟨x, mem_univ _, rfl⟩
    rw [ha] at this
    exact mem_singleton.1 this
  · obtain ⟨u, v, uv, e⟩ := card_eq_two.1 h
    have us : u ∈ S := sub (e ▸ mem_insert_self _ _)
    have vs : v ∈ S := sub (e ▸ mem_insert_of_mem (mem_singleton_self _))
    rcases nsym_two Sq n0 uv (H u us v vs uv) N e.subset with q | q
    exacts [ne u us q, ne v vs q]

/-- The factor which meets three pairwise Hamiltonian symbols. -/
theorem ham_three (Sq : Square J F) (n2 : 2 ≤ n) {t a g : Fin n} (ta : t ≠ a) (tg : t ≠ g) (ag : a ≠ g)
    (Hta : Ham F t a) (Htg : Ham F t g) (Hag : Ham F a g) : Realises J F {t, a, g} 6 := by
  have n0 : 0 < n := by omega
  set x0 : Fin n := ⟨0, n0⟩ with hx0
  set P := Pm F t a with hP
  have O : Orbit P x0 := orbit Hta x0
  set y := Pm F t g x0 with hy
  have yx : y ≠ x0 := no_fix Sq tg x0
  obtain ⟨j, jn, hj⟩ := O.surj y
  have j0 : j ≠ 0 := fun h => yx (by rw [← hj, h]; rfl)
  set A := arc P x0 j n with hA
  have x0A : x0 ∉ A := by
    have : P^[0] x0 ∉ A := by
      rw [hA, mem_arc O le_rfl n0]; omega
    exact this
  set τ : Fin n → Fin n := fun r => if r = x0 then y else if r ∈ A then P r else r with hτ
  have τA : ∀ k, j ≤ k → k < n → τ (P^[k] x0) = P^[k + 1] x0 := by
    intro k a b
    have m : P^[k] x0 ∈ A := by rw [hA, mem_arc O le_rfl b]; exact ⟨a, b⟩
    have ne : P^[k] x0 ≠ x0 := fun e => x0A (e ▸ m)
    simp only [hτ, if_neg ne, if_pos m, Function.iterate_succ_apply']
  have τB : ∀ k, 0 < k → k < j → τ (P^[k] x0) = P^[k] x0 := by
    intro k a b
    have m : P^[k] x0 ∉ A := by rw [hA, mem_arc O le_rfl (by omega)]; omega
    have ne : P^[k] x0 ≠ x0 := fun e => by
      have := O.inj k 0 (by omega) n0 e
      omega
    simp only [hτ, if_neg ne, if_neg m]
  have τ0 : τ x0 = y := if_pos rfl
  have sur : Function.Surjective τ := by
    intro w
    obtain ⟨m, mn, rfl⟩ := O.surj w
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · refine ⟨P^[n - 1] x0, ?_⟩
      rw [τA (n - 1) (by omega) (by omega), show n - 1 + 1 = n by omega, O.per]; rfl
    rcases lt_trichotomy m j with h | rfl | h
    · exact ⟨_, τB m m0 h⟩
    · exact ⟨x0, τ0.trans hj.symm⟩
    · refine ⟨P^[m - 1] x0, ?_⟩
      rw [τA (m - 1) (by omega) (by omega), show m - 1 + 1 = m by omega]
  set N : Perm (Fin n) := F t * Equiv.ofBijective τ (Finite.surjective_iff_bijective.1 sur) with hN
  have Nv : ∀ r, N r = F t (τ r) := fun r => rfl
  have N0 : N x0 = F g x0 := by rw [Nv, τ0]; exact Pm_spec F t g x0
  have NA : ∀ k, j ≤ k → k < n → N (P^[k] x0) = F a (P^[k] x0) := by
    intro k h1 h2
    rw [Nv, τA k h1 h2, Function.iterate_succ_apply']
    exact Pm_spec F t a _
  set S : Finset (Fin n) := {t, a, g} with hS
  have tS : t ∈ S := by simp [hS]
  have aS : a ∈ S := by simp [hS]
  have gS : g ∈ S := by simp [hS]
  have sub : syms J N ⊆ S := by
    refine (syms_sub Sq N S).2 fun r => ?_
    by_cases r0 : r = x0
    · exact ⟨g, gS, by rw [r0, N0]⟩
    by_cases rA : r ∈ A
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 rA
      obtain ⟨h1, h2⟩ := mem_Ico.1 hk
      exact ⟨a, aS, NA k h1 h2⟩
    · refine ⟨t, tS, ?_⟩
      rw [Nv]; simp only [hτ, if_neg r0, if_neg rA]
  have hg : g ∈ syms J N := (mem_syms Sq _ _).2 ⟨x0, N0⟩
  have ha : a ∈ syms J N := (mem_syms Sq _ _).2 ⟨_, NA (n - 1) (by omega) (by omega)⟩
  have H : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Ham F u v := by
    intro u hu v hv uv
    simp only [hS, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl uv
      | assumption
      | exact Ham.symm (by assumption)
  have Nne : ∀ u ∈ S, N ≠ F u := by
    intro u _ e
    have h1 := (sym_iff Sq x0 (N x0) g).2 N0
    have h2 := (sym_iff Sq _ _ a).2 (NA (n - 1) (by omega) (by omega))
    rw [e, Sq.cell] at h1 h2
    exact ag (h2.symm.trans h1)
  have full : syms J N = S := by
    refine eq_of_subset_of_card_le sub ?_
    have c3 : S.card = 3 := by
      rw [hS, card_insert_of_notMem (by simp [ta, tg]), card_pair ag]
    rw [c3]; exact three_of_ne Sq n0 H N sub Nne
  obtain ⟨G, fz, Gt⟩ := Fz.of_factor Sq S tS N sub
  have each : ∀ c ∈ S, nsym J (G c) = 3 := by
    intro c hc
    have c3 : S.card = 3 := by
      rw [hS, card_insert_of_notMem (by simp [ta, tg]), card_pair ag]
    refine le_antisymm (c3 ▸ card_le_card (fz.syms Sq hc)) ?_
    by_cases ct : c = t
    · rw [ct, Gt, nsym_eq, full, c3]
    refine three_of_ne Sq n0 H _ (fz.syms Sq hc) fun u hu => ?_
    obtain ⟨r, hr⟩ := (mem_syms Sq _ _).1 (full.symm ▸ hu : u ∈ syms J N)
    exact fz.not_full Sq (Ne.symm ct) (x := r) (s := u) (by rw [Gt]; exact hr)
  refine fz.realises ?_
  rw [fz.exc Sq n0, sum_congr rfl fun c hc => by rw [each c hc], sum_const, smul_eq_mul]
  rw [hS, card_insert_of_notMem (by simp [ta, tg]), card_pair ag]

end Spectrum
