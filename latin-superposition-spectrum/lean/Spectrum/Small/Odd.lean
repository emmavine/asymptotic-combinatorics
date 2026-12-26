module

public import Spectrum.Small.OddCase1
public import Spectrum.Small.OddCase2
public import Spectrum.Small.OddCase3

/-!
# Lemma `odd` and proposition 3.1: `SmallExcess`
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- A Hamiltonian pair has a single cycle of length `n`. -/
theorem period_ham {t a : Fin n} (H : Ham F t a) (x : Fin n) : Function.minimalPeriod (Pm F t a) x = n := by
  have O : Orbit (Pm F t a) x := orbit H x
  set m := Function.minimalPeriod (Pm F t a) x with hm
  have n0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have le : m ≤ n := Function.IsPeriodicPt.minimalPeriod_le n0 O.per
  have pos : 0 < m := Function.IsPeriodicPt.minimalPeriod_pos n0 O.per
  refine le_antisymm le (not_lt.1 fun lt => ?_)
  have := O.inj m 0 lt n0 (show (Pm F t a)^[m] x = x from Function.iterate_minimalPeriod)
  omega

theorem odd_small (Sq : Square J F) (big : 101 ^ 3 < n) : OddSmall J F := by
  have nb : 101 ≤ 101 ^ 3 := by norm_num
  have n5 : 5 ≤ n := by omega
  have n0 : 0 < n := by omega
  by_cases con : ∀ t a b : Fin n, t ≠ a → t ≠ b → a ≠ b → ∀ I : Finset (Fin n), I.Nonempty →
      (∀ x ∈ I, Pm F t a x ∈ I) → (∀ x ∈ I, Pm F t b x ∈ I) → I = univ
  swap
  · push Not at con
    obtain ⟨t, a, b, ta, tb, ab, I, ne, Ia, Ib, nu⟩ := con
    exact ⟨3, by norm_num, by norm_num, three_disconnected Sq n0 ta tb ab I ne nu Ia Ib⟩
  -- there is a cycle of length at least `3`
  have long : ∃ m t d x, t ≠ d ∧ 3 ≤ Function.minimalPeriod (Pm F t d) x ∧ Function.minimalPeriod (Pm F t d) x = m := by
    by_contra no
    have inv2 : ∀ t d : Fin n, t ≠ d → ∀ x, Pm F t d (Pm F t d x) = x := by
      intro t d td x
      have lt : Function.minimalPeriod (Pm F t d) x < 3 :=
        not_le.1 fun h => no ⟨_, t, d, x, td, h, rfl⟩
      have pos : 0 < Function.minimalPeriod (Pm F t d) x := by
        refine Function.minimalPeriod_pos_of_mem_periodicPts
          (Function.mk_mem_periodicPts (n := orderOf (Pm F t d)) (orderOf_pos _) ?_)
        change (Pm F t d)^[orderOf (Pm F t d)] x = x
        rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
      have per : (Pm F t d)^[Function.minimalPeriod (Pm F t d) x] x = x := Function.iterate_minimalPeriod
      rcases (show Function.minimalPeriod (Pm F t d) x = 1 ∨ Function.minimalPeriod (Pm F t d) x = 2 by omega) with h | h
      · rw [h, Function.iterate_one] at per
        rw [per, per]
      · rw [h] at per
        exact per
    set t : Fin n := ⟨0, by omega⟩ with ht
    set a : Fin n := ⟨1, by omega⟩ with ha
    set b : Fin n := ⟨2, by omega⟩ with hb
    have ta : t ≠ a := by simp [ht, ha, Fin.ext_iff]
    have tb : t ≠ b := by simp [ht, hb, Fin.ext_iff]
    have ab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
    set P := Pm F t a with hP
    set Q := Pm F t b with hQ
    have PP : ∀ x, P (P x) = x := inv2 t a ta
    have QQ : ∀ x, Q (Q x) = x := inv2 t b tb
    have comm : ∀ x, P (Q x) = Q (P x) := by
      intro x
      have e : Pm F a b = P⁻¹ * Q := by simp [hP, hQ, Pm, mul_inv_rev, mul_assoc]
      have h := inv2 a b ab
      rw [e] at h
      have Pinv : ∀ y, P⁻¹ y = P y := fun y => by
        rw [Perm.inv_eq_iff_eq, PP]
      have h' := h (Q (P x))
      simp only [Perm.mul_apply, Pinv] at h'
      rw [QQ, PP] at h'
      exact h'
    set x : Fin n := t with hx
    set I : Finset (Fin n) := {x, P x, Q x, P (Q x)} with hI
    have closedP : ∀ y ∈ I, P y ∈ I := by
      intro y hy
      simp only [hI, mem_insert, mem_singleton] at hy ⊢
      rcases hy with h | h | h | h <;> rw [h]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (PP x)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (PP (Q x))))
    have closedQ : ∀ y ∈ I, Q y ∈ I := by
      intro y hy
      simp only [hI, mem_insert, mem_singleton] at hy ⊢
      rcases hy with h | h | h | h <;> rw [h]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (comm x).symm))
      · exact Or.inl (QQ x)
      · exact Or.inr (Or.inl (by rw [comm, QQ]))
    have all := con t a b ta tb ab I ⟨x, by simp [hI]⟩ closedP closedQ
    have c : I.card ≤ 4 := card_le_four
    rw [all, card_univ, Fintype.card_fin] at c
    omega
  set m := Nat.find long with hm
  obtain ⟨t, d, x, td, m3', len⟩ := Nat.find_spec long
  rw [← hm] at len
  have m3 : 3 ≤ m := len ▸ m3'
  have least : ∀ t d : Fin n, t ≠ d → ∀ x, 3 ≤ Function.minimalPeriod (Pm F t d) x →
      m ≤ Function.minimalPeriod (Pm F t d) x := fun t d td x h => Nat.find_min' long ⟨t, d, x, td, h, rfl⟩
  have step : ∀ t d : Fin n, t ≠ d → ∀ x, Function.minimalPeriod (Pm F t d) x = m →
      OddSmall J F ∨ ∀ a, a ≠ t → Ham F t a := by
    intro t d td x len
    obtain ⟨V, C, xV⟩ := exists_cycle m3 x len
    by_cases c1 : ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ a0 J F t u v ≠ d ∧ Pm F t (a0 J F t u v) v = u
    · obtain ⟨u, uV, v, vV, uv, ad, h⟩ := c1
      exact Or.inl (odd_case1 Sq n5 td C uV vV uv ad h)
    by_cases c2 : ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ a0 J F t u v ≠ d ∧ Pm F t (a0 J F t u v) v ∉ V
    · obtain ⟨u, uV, v, vV, uv, ad, h⟩ := c2
      exact Or.inl (odd_case2 Sq n5 td C uV vV uv ad h)
    push Not at c1 c2
    exact Or.inr (odd_case3 Sq n5 con least td C x xV c1 c2)
  rcases step t d td x len with h | first
  · exact h
  have mn : m = n := len.symm.trans (period_ham (first d td.symm) x)
  by_cases h : OddSmall J F
  · exact h
  have allHam : ∀ u v : Fin n, u ≠ v → Ham F u v := by
    intro u v uv
    by_cases ut : u = t
    · rw [ut]; exact first v (fun e => uv (ut.trans e.symm))
    have H : Ham F u t := (first u ut).symm
    have len' : Function.minimalPeriod (Pm F u t) x = m := by rw [period_ham H, mn]
    exact (step u t ut x len').resolve_left h v uv.symm
  -- all pairs are Hamiltonian
  have A : Almost F univ 0 := ⟨fun u _ v _ uv => allHam u v uv, by simp⟩
  obtain ⟨W, cW, good⟩ := quad Sq univ A (by simpa using big)
  obtain ⟨⟨t, a, x⟩, qW⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) cW)
  obtain ⟨d, g⟩ := good _ qW
  have n4 : 4 ≤ n := by omega
  have D := exists_data' Sq n4 g.ta (allHam t a g.ta) x
  have db := g.db
  obtain ⟨i, j, i0, ij, jn, hy, hz⟩ := g.before
  dsimp only at D db hy hz i j
  generalize bsym J F t a x = b at D db
  generalize csym J F t a x = c at D
  generalize Pm F t a (Pm F t a x) = z at D hz
  generalize Pm F t a x = y at D hy
  have Htc := allHam t c D.ct.symm
  obtain ⟨G, fz, Gt, -, e6, nH⟩ := direct Sq D n4
  have six : exc J G = 6 := by
    refine le_antisymm e6 (not_lt.1 fun lt => ?_)
    exact nH lt Htc (allHam a b D.ba.symm)
  set U : Finset (Fin n) := {t, a, b, d} with hU
  have sub : ({t, a, b} : Finset (Fin n)) ⊆ U := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h | h | h <;> simp [hU, h]
  have Gd : G d = F d := fz.out d (by simp [g.dt, g.da, db])
  obtain ⟨⟨G3, fz3, e3, -⟩, -⟩ := favourable Sq D n4 (fz.mono sub) Gt (d := d) (by simp [hU]) (by simp [hU]) Gd
    g.dt g.da db (allHam t d g.dt.symm) i0 ij jn hy hz
  exact ⟨9, by norm_num, le_rfl, Few.mk' fz3 card_le_four (by omega)⟩

/-- Disjoint pairs which are not Hamiltonian realise even numbers. -/
theorem pairs_even (Sq : Square J F) (n0 : 0 < n) (M : Finset (Finset (Fin n)))
    (two : ∀ p ∈ M, ∃ u v, u ≠ v ∧ ¬Ham F u v ∧ p = {u, v})
    (disj : (M : Set (Finset (Fin n))).PairwiseDisjoint id) : Realises J F (M.biUnion id) (2 * M.card) := by
  induction M using Finset.induction_on with
  | empty =>
    refine (Fz.self (F := F) _).realises ?_
    refine sum_eq_zero fun c _ => ?_
    simp [nsym_eq, syms_F Sq n0]
  | insert p M hp ih =>
    have r := ih (fun q hq => two q (mem_insert_of_mem hq))
      (disj.subset (coe_subset.2 (subset_insert _ _)))
    obtain ⟨u, v, uv, nh, e⟩ := two p (mem_insert_self _ _)
    have d : Disjoint p (M.biUnion id) := by
      refine (disjoint_biUnion_right _ _ _).2 fun q hq => ?_
      exact disj (mem_insert_self _ _) (mem_insert_of_mem hq) fun h => hp (h ▸ hq)
    rw [biUnion_insert, card_insert_of_notMem hp, mul_add, add_comm]
    change Realises J F (p ∪ M.biUnion id) (2 * 1 + 2 * M.card)
    refine Realises.add Sq n0 d ?_ r
    rw [e]
    exact ham_two Sq n0 uv nh

theorem smallExcess : SmallExcess := by
  refine ⟨400, (100 * 38 + 101) ^ 3 + 1, fun n hn J F Sq => ?_⟩
  have nb : 100 * 38 + 101 ≤ (100 * 38 + 101) ^ 3 := Nat.le_self_pow (by norm_num) _
  have big : (100 * 38 + 101) ^ 3 < n := by omega
  have n0 : 0 < n := by omega
  have n2 : 2 ≤ n := by omega
  have each : ∀ e ∈ ({6, 8, 9, 10, 11, 12, 13} : Finset ℕ), Few J F 44 e := by
    set Good : Finset (Finset (Fin n)) → Prop := fun M =>
      (∀ p ∈ M, ∃ u v, u ≠ v ∧ ¬Ham F u v ∧ p = {u, v}) ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id
      with hG
    have ne : (univ.filter Good).Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [hG]⟩⟩
    obtain ⟨M, hM, mx⟩ := exists_max_image _ card ne
    have gM : Good M := (mem_filter.1 hM).2
    have pc : ∀ p ∈ M, p.card = 2 := by
      intro p hp
      obtain ⟨u, v, uv, -, e⟩ := gM.1 p hp
      rw [e, card_pair uv]
    have cu : ∀ N ⊆ M, (N.biUnion id).card = 2 * N.card := by
      intro N sub
      rw [card_biUnion (gM.2.subset (coe_subset.2 sub)), sum_congr rfl fun p hp => show (id p).card = 2 from
        pc p (sub hp), sum_const, smul_eq_mul, mul_comm]
    by_cases many : 20 ≤ M.card
    · obtain ⟨o, odd, le9, S, cS, rS⟩ := odd_small Sq (n := n) (by
        have : 101 ^ 3 ≤ (100 * 38 + 101) ^ 3 := Nat.pow_le_pow_left (by norm_num) _
        omega)
      -- the pairs which do not meet `S`
      set M' := M.filter fun p => Disjoint p S with hM'
      have c' : 16 ≤ M'.card := by
        have bad : (M.filter fun p => ¬Disjoint p S).card ≤ S.card := by
          have ch : ∀ p ∈ M.filter fun p => ¬Disjoint p S, ∃ s ∈ S, s ∈ p := by
            intro p hp
            obtain ⟨s, a, b⟩ := not_disjoint_iff.1 (mem_filter.1 hp).2
            exact ⟨s, b, a⟩
          choose f fS fp using ch
          refine card_le_card_of_injOn (fun p => if h : p ∈ M.filter fun p => ¬Disjoint p S then f p h else ⟨0, n0⟩)
            (fun p hp => ?_) fun p hp q hq e => ?_
          · have hp' := mem_coe.1 hp
            simp only [dif_pos hp']
            exact mem_coe.2 (fS p hp')
          · have hp' := mem_coe.1 hp
            have hq' := mem_coe.1 hq
            simp only [dif_pos hp', dif_pos hq'] at e
            by_contra ne
            exact disjoint_left.1 (gM.2 (mem_coe.2 (mem_filter.1 hp').1) (mem_coe.2 (mem_filter.1 hq').1) ne)
              (fp p hp') (e ▸ fp q hq')
        have s := card_filter_add_card_filter_not (s := M) (fun p => Disjoint p S)
        rw [← hM'] at s
        omega
      have even : ∀ k ≤ 16, ∃ T : Finset (Fin n), T.card ≤ 32 ∧ Disjoint T S ∧ Realises J F T (2 * k) := by
        intro k hk
        obtain ⟨N, sub, cN⟩ := exists_subset_card_eq (show k ≤ M'.card by omega)
        have NM : N ⊆ M := sub.trans (filter_subset _ _)
        refine ⟨N.biUnion id, by rw [cu N NM]; omega, ?_, ?_⟩
        · exact (disjoint_biUnion_left _ _ _).2 fun p hp => (mem_filter.1 (sub hp)).2
        · have := pairs_even Sq n0 N (fun p hp => gM.1 p (NM hp)) (gM.2.subset (coe_subset.2 NM))
          rwa [cN] at this
      intro e he
      have ev : ∀ k ≤ 16, Few J F 44 (2 * k) := by
        intro k hk
        obtain ⟨T, cT, -, r⟩ := even k hk
        exact ⟨T, by omega, r⟩
      have od : ∀ k ≤ 16, Few J F 44 (o + 2 * k) := by
        intro k hk
        obtain ⟨T, cT, d, r⟩ := even k hk
        exact ⟨S ∪ T, (card_union_le _ _).trans (by omega), Realises.add Sq n0 d.symm rS r⟩
      simp only [mem_insert, mem_singleton] at he
      have odds : ∀ v, v % 2 = 1 → o ≤ v → v ≤ 13 → Few J F 44 v := by
        intro v v1 v2 v3
        have h := od ((v - o) / 2) (by omega)
        rwa [show o + 2 * ((v - o) / 2) = v by omega] at h
      rcases he with h | h | h | h | h | h | h <;> subst h
      · exact ev 3 (by norm_num)
      · exact ev 4 (by norm_num)
      · exact odds 9 (by norm_num) le9 (by norm_num)
      · exact ev 5 (by norm_num)
      · exact odds 11 (by norm_num) (by omega) (by norm_num)
      · exact ev 6 (by norm_num)
      · exact odds 13 (by norm_num) (by omega) le_rfl
    · set H := (M.biUnion id)ᶜ with hH
      have A : Almost F H 38 := by
        refine ⟨fun u hu v hv uv => ?_, ?_⟩
        · by_contra nh
          have fresh : ∀ p ∈ M, Disjoint {u, v} p := by
            intro p hp
            refine disjoint_left.2 fun w hw hw' => ?_
            have wU : w ∈ M.biUnion id := mem_biUnion.2 ⟨p, hp, hw'⟩
            rcases mem_insert.1 hw with h | h
            · exact mem_compl.1 hu (h ▸ wU)
            · exact mem_compl.1 hv (mem_singleton.1 h ▸ wU)
          have new : ({u, v} : Finset (Fin n)) ∉ M := fun h => by
            have d := disjoint_self.1 (fresh _ h)
            exact insert_ne_empty _ _ d
          have g : Good (insert {u, v} M) := by
            refine ⟨fun p hp => ?_, ?_⟩
            · rcases mem_insert.1 hp with h | h
              · exact ⟨u, v, uv, nh, h⟩
              · exact gM.1 p h
            · rw [coe_insert]
              refine gM.2.insert fun p hp _ => fresh p (mem_coe.1 hp)
          have := mx _ (mem_filter.2 ⟨mem_univ _, g⟩)
          rw [card_insert_of_notMem new] at this
          omega
        · rw [hH, compl_compl, cu M Subset.rfl]; omega
      intro e he
      simp only [mem_insert, mem_singleton] at he
      have ev : ∀ v ∈ ({6, 8, 10, 12} : Finset ℕ), Few J F 44 v := by
        intro v hv
        obtain ⟨S, cS, -, r⟩ := even_values Sq A (T := ∅) (ν := 0) (by simp)
          (by rw [Nat.add_zero]; exact lt_of_le_of_lt (le_trans (by norm_num) nb) big) hv
        exact ⟨S, by omega, r⟩
      have big' : (100 * 38 + 101) ^ 3 < n := big
      obtain ⟨S9, c9, r9⟩ := nine Sq A big'
      obtain ⟨⟨S11, c11, r11⟩, ⟨S13, c13, r13⟩⟩ := eleven Sq A big'
      rcases he with h | h | h | h | h | h | h <;> subst h
      · exact ev 6 (by simp)
      · exact ev 8 (by simp)
      · exact ⟨S9, by omega, r9⟩
      · exact ev 10 (by simp)
      · exact ⟨S11, by omega, r11⟩
      · exact ev 12 (by simp)
      · exact ⟨S13, by omega, r13⟩
  obtain ⟨values, hv⟩ : ∃ values : Finset ℕ, values = {6, 8, 9, 10, 11, 12, 13} := ⟨_, rfl⟩
  rw [← hv] at each ⊢
  choose S cS rS using each
  refine ⟨values.attach.biUnion fun e => S e.1 e.2, ?_, fun e he =>
    (rS e he).mono (subset_biUnion_of_mem (fun e : {x // x ∈ values} => S e.1 e.2) (mem_attach _ ⟨e, he⟩))⟩
  have s := (card_biUnion_le (s := values.attach) (t := fun e => S e.1 e.2)).trans
    (sum_le_sum fun e _ => cS e.1 e.2)
  rw [sum_const, smul_eq_mul, card_attach] at s
  have c7 : values.card ≤ 7 := by
    rw [hv]
    exact le_of_eq (by decide)
  exact s.trans ((Nat.mul_le_mul_right _ c7).trans (by norm_num))

end Spectrum
