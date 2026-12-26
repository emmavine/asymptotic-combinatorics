module

public import DiscrepancyKN.Matching

/-!
# Lemma 1 (ii): the probability of an edge in a regular graph

`G` is `j`-regular with `j = N - 1 - d`. For every set `A` of at least about `N / 2` vertices and every edge `uv` in `A`,
`j P(uv)` is close to `1`, by switching `v` and `v'` and induction on `A`.
-/

@[expose] public section


namespace DiscrepancyKN

open Finset Equiv

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G] {A : Finset (Fin N)} {d : ℕ}

theorem pms_pos (D : Graph G d) (even : Even A.card) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (size : N ≤ 3 * A.card) :
    (0 : ℝ) < (pms G A).card := by
  exact_mod_cast card_pos.2 (nonempty_pms D even (by omega))

noncomputable def pe (G : Fin N → Fin N → Prop) [DecidableRel G] (A : Finset (Fin N)) (u v : Fin N) : ℝ :=
  (fib G A u v).card / (pms G A).card

theorem pe_nonneg (A : Finset (Fin N)) (u v : Fin N) : 0 ≤ pe G A u v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pe_le (D : Graph G d) (even : Even A.card) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (size : N ≤ 3 * A.card)
    {u v : Fin N} (hu : u ∈ A) (hv : v ∈ A) (g : G u v) : pe G A u v ≤ 4 / N := by
  unfold pe
  rw [div_le_iff₀ (pms_pos D even hN hd size)]
  exact card_fib_le D hu hv g hN hd size

theorem sum_pe (D : Graph G d) (even : Even A.card) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (size : N ≤ 3 * A.card)
    {u : Fin N} (hu : u ∈ A) : ∑ v ∈ A.filter (G u), pe G A u v = 1 := by
  have h := sum_partner (G := G) hu (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  unfold pe
  rw [← sum_div, ← h, div_self (pms_pos D even hN hd size).ne']

/-- The neighbours of `v` which are not neighbours of `v'`. -/
def sw (G : Fin N → Fin N → Prop) [DecidableRel G] (A : Finset (Fin N)) (u v v' : Fin N) : Finset (Fin N) :=
  A.filter fun w => w ≠ u ∧ w ≠ v ∧ w ≠ v' ∧ G v w ∧ ¬G v' w

def common (G : Fin N → Fin N → Prop) [DecidableRel G] (A : Finset (Fin N)) (u v v' : Fin N) : Finset (Fin N) :=
  A.filter fun w => w ≠ u ∧ w ≠ v ∧ w ≠ v' ∧ G v w ∧ G v' w

theorem common_symm (u v v' : Fin N) : common G A u v v' = common G A u v' v := by
  unfold common
  exact filter_congr fun w _ => by tauto

/-- Exchanging `v` and `v'`. -/
theorem swap_mem (D : Graph G d) {u v v' : Fin N} (hv : v ∈ A) (hv' : v' ∈ A) (uv : u ≠ v) (uv' : u ≠ v')
    (vv' : v ≠ v') (g' : G u v') {σ : Perm (Fin N)}
    (hσ : σ ∈ (fib G A u v).filter fun σ => σ v' ∈ common G A u v v') :
    swap v v' * σ * swap v v' ∈ (fib G A u v').filter fun σ => σ v ∈ common G A u v' v := by
  obtain ⟨h, c⟩ := mem_filter.1 hσ
  obtain ⟨hσ, e⟩ := mem_filter.1 h
  obtain ⟨wA, wu, wv, wv', gvw, gv'w⟩ := mem_filter.1 c
  set w := σ v' with hw
  have ev : σ v = u := by rw [← e, invol hσ]
  have ew : σ w = v' := by rw [hw, invol hσ]
  have val : ∀ x, (swap v v' * σ * swap v v') x = swap v v' (σ (swap v v' x)) := fun x => rfl
  have t1 : (swap v v' * σ * swap v v') u = v' := by
    rw [val, swap_apply_of_ne_of_ne uv uv', e, swap_apply_left]
  have t2 : (swap v v' * σ * swap v v') v = w := by
    rw [val, swap_apply_left, ← hw, swap_apply_of_ne_of_ne wv wv']
  have t3 : (swap v v' * σ * swap v v') v' = u := by
    rw [val, swap_apply_right, ev, swap_apply_of_ne_of_ne uv uv']
  have t4 : (swap v v' * σ * swap v v') w = v := by
    rw [val, swap_apply_of_ne_of_ne wv wv', ew, swap_apply_right]
  have t5 : ∀ x, x ≠ u → x ≠ v → x ≠ v' → x ≠ w → (swap v v' * σ * swap v v') x = σ x ∧
      σ x ≠ u ∧ σ x ≠ v ∧ σ x ≠ v' ∧ σ x ≠ w := by
    intro x x1 x2 x3 x4
    have s1 : σ x ≠ u := fun q => x2 (by rw [← invol hσ x, q, e])
    have s2 : σ x ≠ v := fun q => x1 (by rw [← invol hσ x, q, ev])
    have s3 : σ x ≠ v' := fun q => x4 (by rw [← invol hσ x, q])
    have s4 : σ x ≠ w := fun q => x3 (by rw [← invol hσ x, q, ew])
    exact ⟨by rw [val, swap_apply_of_ne_of_ne x2 x3, swap_apply_of_ne_of_ne s2 s3], s1, s2, s3, s4⟩
  have uA : u ∈ A := by
    have := ((mem_pms.1 hσ).2 v hv).1
    rwa [ev] at this
  have mem : swap v v' * σ * swap v v' ∈ pms G A := by
    refine mem_pms.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have n1 : x ≠ v := fun q => hx (q ▸ hv)
      have n2 : x ≠ v' := fun q => hx (q ▸ hv')
      have fx := (mem_pms.1 hσ).1 x hx
      rw [val, swap_apply_of_ne_of_ne n1 n2, fx, swap_apply_of_ne_of_ne n1 n2]
    · by_cases x1 : x = u
      · rw [x1, t1]; exact ⟨hv', t3, g'⟩
      by_cases x2 : x = v
      · rw [x2, t2]; exact ⟨wA, t4, gvw⟩
      by_cases x3 : x = v'
      · rw [x3, t3]; exact ⟨uA, t1, D.symm _ _ g'⟩
      by_cases x4 : x = w
      · rw [x4, t4]; exact ⟨hv, t2, D.symm _ _ gvw⟩
      obtain ⟨o, s1, s2, s3, s4⟩ := t5 x x1 x2 x3 x4
      have h := (mem_pms.1 hσ).2 x hx
      rw [o]
      refine ⟨h.1, ?_, h.2.2⟩
      rw [(t5 _ s1 s2 s3 s4).1, invol hσ]
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem, t1⟩, ?_⟩
  rw [t2]
  exact mem_filter.2 ⟨wA, wu, wv', wv, gv'w, gvw⟩

theorem card_common (D : Graph G d) {u v v' : Fin N} (hv : v ∈ A) (hv' : v' ∈ A) (uv : u ≠ v) (uv' : u ≠ v')
    (vv' : v ≠ v') (g : G u v) (g' : G u v') :
    ((fib G A u v).filter fun σ => σ v' ∈ common G A u v v').card =
      ((fib G A u v').filter fun σ => σ v ∈ common G A u v' v).card := by
  have inv : ∀ σ : Perm (Fin N), swap v v' * (swap v v' * σ * swap v v') * swap v v' = σ := by
    intro σ
    rw [← mul_assoc, ← mul_assoc, swap_mul_self, one_mul, mul_swap_mul_self]
  refine card_bij' (fun σ _ => swap v v' * σ * swap v v') (fun σ _ => swap v v' * σ * swap v v')
    (fun σ h => swap_mem D hv hv' uv uv' vv' g' h) (fun σ h => ?_) (fun σ _ => inv σ) (fun σ _ => inv σ)
  have := swap_mem D hv' hv uv' uv vv'.symm g h
  rwa [swap_comm v' v] at this

/-- The switching identity. -/
theorem switch_eq (D : Graph G d) {u v v' : Fin N} (hu : u ∈ A) (hv : v ∈ A) (hv' : v' ∈ A) (vv' : v ≠ v')
    (g : G u v) (g' : G u v') (T0 : (0 : ℝ) < (pms G ((A.erase u).erase v)).card)
    (T0' : (0 : ℝ) < (pms G ((A.erase u).erase v')).card) :
    ((fib G A u v).card : ℝ) * (1 - ∑ w ∈ sw G A u v' v, pe G ((A.erase u).erase v) v' w) =
      ((fib G A u v').card : ℝ) * (1 - ∑ w ∈ sw G A u v v', pe G ((A.erase u).erase v') v w) := by
  have uv : u ≠ v := fun e => D.loop u (e ▸ g)
  have uv' : u ≠ v' := fun e => D.loop u (e ▸ g')
  have side : ∀ a b : Fin N, a ∈ A → b ∈ A → a ≠ b → G u a → G u b → u ≠ b →
      (0 : ℝ) < (pms G ((A.erase u).erase a)).card →
      ((fib G A u a).card : ℝ) * (1 - ∑ w ∈ sw G A u b a, pe G ((A.erase u).erase a) b w) =
        (((fib G A u a).filter fun σ => σ b ∈ common G A u a b).card : ℝ) := by
    intro a b ha hb ab ga gb ub P
    have each : ∀ w ∈ sw G A u b a, (((fib G A u a).filter fun σ => σ b = w).card : ℝ) =
        (fib G A u a).card * pe G ((A.erase u).erase a) b w := by
      intro w _
      have r := sum_remove hu ha ga D (fun σ => if σ b = w then (1 : ℝ) else 0) (fun σ τ h => by
        rw [h b ((two _ _ _ _).2 ⟨ab.symm, ub.symm, hb⟩)])
      rw [sum_boole, sum_boole] at r
      have e : (pms G ((A.erase u).erase a)).filter (fun σ => σ b = w) = fib G ((A.erase u).erase a) b w := rfl
      rw [e] at r
      rw [r, pe, card_remove hu ha ga D]
      field_simp
    have split : ((fib G A u a).card : ℝ) =
        (((fib G A u a).filter fun σ => σ b ∈ common G A u a b).card : ℝ) +
          ∑ w ∈ sw G A u b a, (((fib G A u a).filter fun σ => σ b = w).card : ℝ) := by
      have out : (fib G A u a).filter (fun σ => ¬σ b ∈ common G A u a b) =
          (fib G A u a).filter (fun σ => σ b ∈ sw G A u b a) := by
        refine filter_congr fun σ hσ => ?_
        obtain ⟨hσ, e⟩ := mem_filter.1 hσ
        obtain ⟨m1, m2, m3⟩ := (mem_pms.1 hσ).2 b hb
        have n1 : σ b ≠ u := fun q => ab (by rw [← e, ← q, invol hσ])
        have n2 : σ b ≠ a := fun q => ub (by rw [← invol hσ b, q, ← e, invol hσ])
        have n3 : σ b ≠ b := fun q => D.loop b (by rw [q] at m3; exact m3)
        have m3' : G b (σ b) := m3
        constructor
        · intro nc
          refine mem_filter.2 ⟨m1, n1, n3, n2, m3', fun ga' => nc (mem_filter.2 ⟨m1, n1, n2, n3, ga', m3'⟩)⟩
        · intro s c
          exact (mem_filter.1 s).2.2.2.2.2 (mem_filter.1 c).2.2.2.2.1
      have c := card_filter_add_card_filter_not (s := fib G A u a) (fun σ => σ b ∈ common G A u a b)
      rw [out] at c
      have f : ((fib G A u a).filter fun σ => σ b ∈ sw G A u b a).card =
          ∑ w ∈ sw G A u b a, ((fib G A u a).filter fun σ => σ b = w).card := by
        have h := card_eq_sum_card_fiberwise (s := (fib G A u a).filter fun σ => σ b ∈ sw G A u b a)
          (f := fun σ : Perm (Fin N) => σ b) (t := sw G A u b a) (fun σ h => (mem_filter.1 h).2)
        refine h.trans (sum_congr rfl fun w hw => ?_)
        rw [filter_filter]
        congr 1
        exact filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
      rw [f] at c
      exact_mod_cast c.symm
    rw [mul_sub, mul_one, mul_sum, ← sum_congr rfl each]
    linarith
  rw [side v v' hv hv' vv' g g' uv' T0, side v' v hv' hv vv'.symm g' g uv T0']
  exact_mod_cast card_common D hv hv' uv uv' vv' g g'

/-- Every vertex has exactly `d` non-neighbours. -/
def Reg (G : Fin N → Fin N → Prop) [DecidableRel G] (d : ℕ) : Prop :=
  ∀ a, (univ.filter fun b => b ≠ a ∧ ¬G a b).card = d

theorem degA (D : Graph G d) (R : Reg G d) (A : Finset (Fin N)) (a : Fin N) :
    (A.filter (G a)).card ≤ N - 1 - d ∧ N - 1 - d ≤ (A.filter (G a)).card + (N - A.card) := by
  have all : (univ.filter (G a)).card + d + 1 = N := by
    have h := card_filter_add_card_filter_not (s := univ) (G a)
    rw [card_univ, Fintype.card_fin] at h
    have e : (univ.filter fun b => ¬G a b) = insert a (univ.filter fun b => b ≠ a ∧ ¬G a b) := by
      ext b
      rw [mem_insert, mem_filter, mem_filter]
      by_cases ba : b = a
      · rw [ba]; exact iff_of_true ⟨mem_univ _, D.loop a⟩ (Or.inl rfl)
      · simp [ba]
    rw [e, card_insert_of_notMem (by simp), R a] at h
    omega
  have le : (A.filter (G a)).card ≤ (univ.filter (G a)).card := card_le_card (filter_subset_filter _ (subset_univ _))
  have rest : (univ.filter (G a)).card ≤ (A.filter (G a)).card + (univ \ A).card := by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    rw [mem_union, mem_sdiff]
    by_cases bA : b ∈ A
    · exact Or.inl (mem_filter.2 ⟨bA, (mem_filter.1 hb).2⟩)
    · exact Or.inr ⟨mem_univ _, bA⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at rest
  omega

/-- The bound at depth `k`. -/
def RegBound (G : Fin N → Fin N → Prop) [DecidableRel G] (d k : ℕ) : Prop :=
  ∀ A : Finset (Fin N), Even A.card → N + 4 * k ≤ 2 * A.card → ∀ u ∈ A, ∀ v ∈ A, G u v →
    |((N - 1 - d : ℕ) : ℝ) * pe G A u v - 1| ≤ 10 * (((N - A.card : ℕ) : ℝ) + 1) / N + N * (1 / 2) ^ k

theorem reg_all (D : Graph G d) (R : Reg G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) : ∀ k, RegBound G d k := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have n1 : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro A even size u hu v hv g
    have s3 : N ≤ 3 * A.card := by omega
    have p4 := pe_le D even hN hd s3 hu hv g
    have p0 := pe_nonneg (G := G) A u v
    have j : ((N - 1 - d : ℕ) : ℝ) ≤ N := by exact_mod_cast (show N - 1 - d ≤ N by omega)
    have h : ((N - 1 - d : ℕ) : ℝ) * pe G A u v ≤ 4 := by
      refine (mul_le_mul j p4 p0 n0.le).trans (le_of_eq ?_)
      field_simp
    have h0 : (0 : ℝ) ≤ ((N - 1 - d : ℕ) : ℝ) * pe G A u v := mul_nonneg (Nat.cast_nonneg _) p0
    have r : (0 : ℝ) ≤ 10 * (((N - A.card : ℕ) : ℝ) + 1) / N := by positivity
    rw [pow_zero, mul_one, abs_le]
    constructor <;> linarith
  | succ k ih =>
    intro A even size u hu v hv g
    have s3 : N ≤ 3 * A.card := by omega
    set m : ℝ := ((N - A.card : ℕ) : ℝ) with hm
    have m0 : 0 ≤ m := Nat.cast_nonneg _
    set e : ℝ := N * (1 / 2) ^ k with he
    have e0 : 0 ≤ e := by positivity
    set η : ℝ := 10 * (m + 3) / N + e with hη
    have η0 : 0 ≤ η := by positivity
    set j : ℝ := ((N - 1 - d : ℕ) : ℝ) with hj
    have j99 : (99 : ℝ) / 100 * N ≤ j := by
      have : 99 * N ≤ 100 * (N - 1 - d) := by omega
      have h : (99 : ℝ) * N ≤ 100 * j := by rw [hj]; exact_mod_cast this
      linarith
    have j0 : 0 < j := lt_of_lt_of_le (by positivity) j99
    have dN : (d : ℝ) * 1000 ≤ N := by exact_mod_cast (show d * 1000 ≤ N by omega)
    -- the smaller sets
    have small : ∀ a ∈ A, G u a → Even ((A.erase u).erase a).card ∧ N ≤ 3 * ((A.erase u).erase a).card ∧
        N + 4 * k ≤ 2 * ((A.erase u).erase a).card ∧ ((N - ((A.erase u).erase a).card : ℕ) : ℝ) = m + 2 := by
      intro a ha g
      have c := card_two hu ha (fun q => D.loop u (q ▸ g))
      have le := card_le_univ A
      rw [Fintype.card_fin] at le
      refine ⟨?_, by omega, by omega, ?_⟩
      · obtain ⟨p, hp⟩ := even
        exact ⟨p - 1, by omega⟩
      · rw [hm]
        exact_mod_cast (show N - ((A.erase u).erase a).card = N - A.card + 2 by omega)
    have step : ∀ v' ∈ A.filter (G u), |pe G A u v - pe G A u v'| ≤ 5 / N * ((m + 2 * d * η) / j) := by
      intro v' hv'
      obtain ⟨v'A, g'⟩ := mem_filter.1 hv'
      by_cases vv : v = v'
      · rw [← vv, sub_self, abs_zero]; positivity
      obtain ⟨ev, s, sk, c⟩ := small v hv g
      obtain ⟨ev', s', sk', c'⟩ := small v' v'A g'
      have id := switch_eq D hu hv v'A vv g g' (pms_pos D ev hN hd s) (pms_pos D ev' hN hd s')
      set S1 := ∑ w ∈ sw G A u v' v, pe G ((A.erase u).erase v) v' w with hS1
      set S2 := ∑ w ∈ sw G A u v v', pe G ((A.erase u).erase v') v w with hS2
      have P : (0 : ℝ) < (pms G A).card := pms_pos D even hN hd s3
      have id' : pe G A u v * (1 - S1) = pe G A u v' * (1 - S2) := by
        unfold pe
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, id]
      -- each sum is close to its size divided by `j`
      have close : ∀ a b : Fin N, a ∈ A → b ∈ A → G u a → G u b → a ≠ b →
          (∀ w ∈ sw G A u b a, w ∈ (A.erase u).erase a ∧ b ∈ (A.erase u).erase a ∧ G b w) →
          let S := ∑ w ∈ sw G A u b a, pe G ((A.erase u).erase a) b w
          |S - (sw G A u b a).card / j| ≤ (sw G A u b a).card * (η / j) ∧ 0 ≤ S ∧ S ≤ 1 / 100 ∧
            (sw G A u b a).card ≤ d := by
        intro a b ha hb ga gb ab mem S
        obtain ⟨ea, sa, ska, ca⟩ := small a ha ga
        have cd : (sw G A u b a).card ≤ d := by
          refine (card_le_card fun w hw => ?_).trans (D.deg a)
          obtain ⟨-, -, h2, h3, -, h5⟩ := mem_filter.1 hw
          exact mem_filter.2 ⟨mem_univ _, h3, h5⟩
        refine ⟨?_, sum_nonneg fun w _ => pe_nonneg _ _ _, ?_, cd⟩
        · have each : ∀ w ∈ sw G A u b a, |pe G ((A.erase u).erase a) b w - 1 / j| ≤ η / j := by
            intro w hw
            obtain ⟨wm, bm, gbw⟩ := mem w hw
            have h := ih _ ea ska b bm w wm gbw
            rw [ca, ← hj, ← he] at h
            have h' : |j * pe G ((A.erase u).erase a) b w - 1| ≤ η := by
              refine h.trans (le_of_eq ?_); rw [hη]; ring
            have e1 : pe G ((A.erase u).erase a) b w - 1 / j = (j * pe G ((A.erase u).erase a) b w - 1) / j := by
              field_simp
            rw [e1, abs_div, abs_of_pos j0]
            exact div_le_div_of_nonneg_right h' j0.le
          have e2 : ((sw G A u b a).card : ℝ) / j = ∑ _w ∈ sw G A u b a, 1 / j := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
          rw [e2, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans_eq ?_)
          rw [sum_const, nsmul_eq_mul]
        · have h : S ≤ ∑ _w ∈ sw G A u b a, 4 / (N : ℝ) := by
            refine sum_le_sum fun w hw => ?_
            obtain ⟨wm, bm, gbw⟩ := mem w hw
            exact pe_le D ea hN hd sa bm wm gbw
          rw [sum_const, nsmul_eq_mul] at h
          refine h.trans ?_
          have c1 : ((sw G A u b a).card : ℝ) ≤ d := by exact_mod_cast cd
          rw [mul_div_assoc', div_le_div_iff₀ n0 (by norm_num)]
          linarith
      have uv : u ≠ v := fun q => D.loop u (q ▸ g)
      have uv' : u ≠ v' := fun q => D.loop u (q ▸ g')
      have mem : ∀ a b : Fin N, b ∈ A → G u b →
          ∀ w ∈ sw G A u b a, w ∈ (A.erase u).erase a ∧ (a ≠ b → b ∈ (A.erase u).erase a) ∧ G b w := by
        intro a b hb gb w hw
        obtain ⟨wA, h1, h2, h3, h4, -⟩ := mem_filter.1 hw
        exact ⟨(two _ _ _ _).2 ⟨h3, h1, wA⟩,
          fun ab => (two _ _ _ _).2 ⟨ab.symm, fun q => D.loop u (q ▸ gb), hb⟩, h4⟩
      obtain ⟨a1, b1, c1, d1⟩ := close v v' hv v'A g g' vv fun w hw =>
        ⟨(mem v v' v'A g' w hw).1, (mem v v' v'A g' w hw).2.1 vv, (mem v v' v'A g' w hw).2.2⟩
      obtain ⟨a2, b2, c2, d2⟩ := close v' v v'A hv g' g (Ne.symm vv) fun w hw =>
        ⟨(mem v' v hv g w hw).1, (mem v' v hv g w hw).2.1 (Ne.symm vv), (mem v' v hv g w hw).2.2⟩
      rw [← hS1] at a1 b1 c1
      rw [← hS2] at a2 b2 c2
      -- the sizes of the two sets
      have sizes : |((sw G A u v' v).card : ℝ) - (sw G A u v v').card| ≤ m := by
        have dec : ∀ a b : Fin N, a ∈ A → b ∈ A → G u a → G u b →
            (A.filter (G b)).card = (sw G A u b a).card + (common G A u b a).card + 1 +
              (if G b a then 1 else 0) := by
          intro a b ha hb ga gb
          have bu : G b u := D.symm _ _ gb
          have e1 : A.filter (G b) = insert u ((sw G A u b a ∪ common G A u b a) ∪ (if G b a then {a} else ∅)) := by
            ext w
            rw [mem_filter, mem_insert, mem_union, mem_union]
            unfold sw common
            rw [mem_filter, mem_filter]
            constructor
            · rintro ⟨wA, gw⟩
              by_cases h1 : w = u
              · exact Or.inl h1
              by_cases h2 : w = a
              · refine Or.inr (Or.inr ?_)
                rw [if_pos (h2 ▸ gw)]; exact mem_singleton.2 h2
              have h3 : w ≠ b := fun q => D.loop b (q ▸ gw)
              by_cases h4 : G a w
              · exact Or.inr (Or.inl (Or.inr ⟨wA, h1, h3, h2, gw, h4⟩))
              · exact Or.inr (Or.inl (Or.inl ⟨wA, h1, h3, h2, gw, h4⟩))
            · rintro (h | (⟨wA, -, -, -, gw, -⟩ | ⟨wA, -, -, -, gw, -⟩) | h)
              · rw [h]; exact ⟨hu, bu⟩
              · exact ⟨wA, gw⟩
              · exact ⟨wA, gw⟩
              · split_ifs at h with q
                · rw [mem_singleton.1 h]; exact ⟨ha, q⟩
                · exact absurd h (notMem_empty _)
          have au : a ≠ u := fun q => D.loop u (q ▸ ga)
          have n1 : u ∉ (sw G A u b a ∪ common G A u b a) ∪ (if G b a then {a} else ∅) := by
            unfold sw common
            rw [mem_union, mem_union, mem_filter, mem_filter]
            rintro ((⟨-, h, -⟩ | ⟨-, h, -⟩) | h)
            · exact h rfl
            · exact h rfl
            · split_ifs at h
              · exact au (mem_singleton.1 h).symm
              · exact notMem_empty _ h
          have d1 : Disjoint (sw G A u b a) (common G A u b a) := by
            refine disjoint_left.2 fun w h1 h2 => ?_
            exact (mem_filter.1 h1).2.2.2.2.2 (mem_filter.1 h2).2.2.2.2.2
          have d2 : Disjoint (sw G A u b a ∪ common G A u b a) (if G b a then {a} else ∅) := by
            split_ifs
            swap
            · exact disjoint_empty_right _
            refine disjoint_singleton_right.2 fun h => ?_
            unfold sw common at h
            rw [mem_union, mem_filter, mem_filter] at h
            rcases h with ⟨-, -, -, h, -⟩ | ⟨-, -, -, h, -⟩ <;> exact h rfl
          rw [e1, card_insert_of_notMem n1, card_union_of_disjoint d2, card_union_of_disjoint d1]
          have : (if G b a then ({a} : Finset (Fin N)) else ∅).card = if G b a then 1 else 0 := by
            split_ifs <;> simp
          rw [this]; omega
        have h1 := dec v v' hv v'A g g'
        have h2 := dec v' v v'A hv g' g
        have sym : (if G v' v then 1 else 0) = if G v v' then 1 else 0 :=
          if_congr ⟨D.symm _ _, D.symm _ _⟩ rfl rfl
        rw [common_symm, sym] at h1
        have q1 := degA D R A v
        have q2 := degA D R A v'
        have le1 : (sw G A u v' v).card ≤ (sw G A u v v').card + (N - A.card) := by omega
        have le2 : (sw G A u v v').card ≤ (sw G A u v' v).card + (N - A.card) := by omega
        have r1 : ((sw G A u v' v).card : ℝ) ≤ (sw G A u v v').card + m := by rw [hm]; exact_mod_cast le1
        have r2 : ((sw G A u v v').card : ℝ) ≤ (sw G A u v' v).card + m := by rw [hm]; exact_mod_cast le2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have diff : |S1 - S2| ≤ (m + 2 * d * η) / j := by
        have t : |((sw G A u v' v).card : ℝ) / j - (sw G A u v v').card / j| ≤ m / j := by
          rw [div_sub_div_same, abs_div, abs_of_pos j0]
          exact div_le_div_of_nonneg_right sizes j0.le
        have s1 : ((sw G A u v' v).card : ℝ) * (η / j) ≤ d * (η / j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast d1) (by positivity)
        have s2 : ((sw G A u v v').card : ℝ) * (η / j) ≤ d * (η / j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast d2) (by positivity)
        have e3 : (m + 2 * d * η) / j = m / j + d * (η / j) + d * (η / j) := by ring
        rw [e3]
        have x1 := abs_le.1 (a1.trans s1)
        have x2 := abs_le.1 (a2.trans s2)
        have x3 := abs_le.1 t
        exact abs_le.2 ⟨by linarith [x1.1, x2.2, x3.1], by linarith [x1.2, x2.1, x3.2]⟩
      have p4 := pe_le D even hN hd s3 hu hv g
      have p0 := pe_nonneg (G := G) A u v
      have eq : (pe G A u v - pe G A u v') * (1 - S2) = pe G A u v * (S1 - S2) := by linear_combination id'
      have h1 : |pe G A u v - pe G A u v'| * (99 / 100) ≤ 4 / N * ((m + 2 * d * η) / j) := by
        have a : |pe G A u v - pe G A u v'| * (1 - S2) = pe G A u v * |S1 - S2| := by
          have q := congrArg abs eq
          rwa [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (show (0 : ℝ) ≤ 1 - S2 by linarith)] at q
        have b : |pe G A u v - pe G A u v'| * (99 / 100) ≤ |pe G A u v - pe G A u v'| * (1 - S2) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        refine b.trans (a.le.trans ?_)
        exact mul_le_mul p4 diff (abs_nonneg _) (by positivity)
      have pos : (0 : ℝ) ≤ 1 / N * ((m + 2 * d * η) / j) := by positivity
      have e4 : (4 : ℝ) / N * ((m + 2 * d * η) / j) = 4 * (1 / N * ((m + 2 * d * η) / j)) := by ring
      have e5 : (5 : ℝ) / N * ((m + 2 * d * η) / j) = 5 * (1 / N * ((m + 2 * d * η) / j)) := by ring
      rw [e5]
      rw [e4] at h1
      linarith
    -- sum over the partners of `u`
    set deg : ℝ := ((A.filter (G u)).card : ℝ) with hdeg
    have q := degA D R A u
    have degj : deg ≤ j := by rw [hdeg, hj]; exact_mod_cast q.1
    have jdeg : j ≤ deg + m := by rw [hdeg, hj, hm]; exact_mod_cast q.2
    have deg0 : 0 ≤ deg := Nat.cast_nonneg _
    have one : |deg * pe G A u v - 1| ≤ 5 / N * (m + 2 * d * η) := by
      have e1 : deg * pe G A u v - 1 = ∑ v' ∈ A.filter (G u), (pe G A u v - pe G A u v') := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_pe D even hN hd s3 hu]
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans ?_)
      rw [sum_const, nsmul_eq_mul, ← hdeg]
      have e2 : deg * (5 / N * ((m + 2 * d * η) / j)) = 5 / N * (m + 2 * d * η) * (deg / j) := by ring
      rw [e2]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one j0).2 degj)
    have p4 := pe_le D even hN hd s3 hu hv g
    have p0 := pe_nonneg (G := G) A u v
    have two' : |j * pe G A u v - 1| ≤ 5 / N * (m + 2 * d * η) + 4 * m / N := by
      have e1 : j * pe G A u v - 1 = (deg * pe G A u v - 1) + (j - deg) * pe G A u v := by ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add one ?_)
      rw [abs_of_nonneg (mul_nonneg (by linarith) p0)]
      refine (mul_le_mul (show j - deg ≤ m by linarith) p4 p0 m0).trans (le_of_eq ?_)
      ring
    refine two'.trans ?_
    have half : (N : ℝ) * (1 / 2) ^ (k + 1) = e / 2 := by rw [he, pow_succ]; ring
    rw [half]
    have a : 5 / (N : ℝ) * (2 * d * η) ≤ η / 100 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ n0 (by norm_num)]
      have := mul_le_mul_of_nonneg_right dN η0
      linarith
    have e6 : 5 / (N : ℝ) * (m + 2 * d * η) + 4 * m / N = 9 * (m / N) + 5 / N * (2 * d * η) := by ring
    have e7 : 10 * (m + 1) / (N : ℝ) = 10 * (m / N) + 10 * (1 / N) := by ring
    have e8 : η = 10 * (m / N) + 30 * (1 / N) + e := by rw [hη]; ring
    have mN : 0 ≤ m / N := by positivity
    have oN : (0 : ℝ) ≤ 1 / N := by positivity
    rw [e6, e7]
    linarith

/-- **Lemma 1 (ii).** -/
theorem regular_edge (D : Graph G d) (R : Reg G d) (hN : 1000 ≤ N) (hd : 1000 * d ≤ N) (even : Even N)
    (hlog : 8 * Nat.clog 2 (N ^ 3) ≤ N) {u v : Fin N} (g : G u v) :
    |((N - 1 - d : ℕ) : ℝ) * pe G univ u v - 1| ≤ 11 / N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have c : (univ : Finset (Fin N)).card = N := by rw [card_univ, Fintype.card_fin]
  have h := reg_all D R hN hd (Nat.clog 2 (N ^ 3)) univ (c.symm ▸ even) (by rw [c]; omega) u (mem_univ _) v
    (mem_univ _) g
  rw [c, Nat.sub_self, Nat.cast_zero, zero_add, mul_one] at h
  refine h.trans ?_
  have p : (N : ℝ) ^ 3 ≤ 2 ^ Nat.clog 2 (N ^ 3) := by exact_mod_cast Nat.le_pow_clog one_lt_two (N ^ 3)
  have small : (N : ℝ) * (1 / 2) ^ Nat.clog 2 (N ^ 3) ≤ 1 / N := by
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) n0, one_mul]
    refine le_trans ?_ p
    have n1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    rw [show (N : ℝ) * N = (N : ℝ) ^ 2 by ring]
    exact pow_le_pow_right₀ n1 (by norm_num)
  have e : (11 : ℝ) / N = 10 / N + 1 / N := by ring
  rw [e]
  linarith

end DiscrepancyKN
