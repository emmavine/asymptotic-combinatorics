module

public import Schedules.LotD

/-!
# Lot D: theorem 4, second part
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter
open scoped Topology

variable {N T : ℕ}

theorem card_pattern_le (res : Fin T → ℕ) (J : Finset ℕ) : (patI N T 4 3 (CK res J)).card ≤ T ^ 3 * N ^ 4 := by
  unfold patI
  rw [card_product]
  refine Nat.mul_le_mul ?_ ?_
  · exact (card_le_univ _).trans (by simp)
  · exact (card_le_univ _).trans (by simp)

theorem mem_injective {res : Fin T → ℕ} {J : Finset ℕ} {p : (Fin 3 → Fin T) × (Fin 4 → Fin N)}
    (hp : p ∈ patI N T 4 3 (CK res J)) : CK res J p.1 ∧ Function.Injective p.2 := by
  unfold patI at hp; rw [mem_product, mem_filter, mem_filter] at hp; exact ⟨hp.1.2, hp.2.2⟩

/-- At most `4^4` copies have the same constraints. -/
theorem card_same (res : Fin T → ℕ) (J : Finset ℕ) {i : (Fin 3 → Fin T) × (Fin 4 → Fin N)}
    (hi : i ∈ patI N T 4 3 (CK res J)) :
    ((patI N T 4 3 (CK res J)).filter fun i' => patH (t := T) EK χK i' = patH (t := T) EK χK i).card ≤ 256 := by
  classical
  have m := motif_K (N := N) (T := T) res J
  set S := (patI N T 4 3 (CK res J)).filter fun i' => patH (t := T) EK χK i' = patH (t := T) EK χK i with hS
  set V := univ.image i.2 with hV
  have maps : ∀ i' ∈ S, i'.2 ∈ Fintype.piFinset (fun _ : Fin 4 => V) := by
    intro i' hi'
    obtain ⟨-, q⟩ := mem_filter.1 hi'
    refine Fintype.mem_piFinset.2 fun j => ?_
    have dec : ∀ j : Fin 4, ∃ e, (EK e).1 = j ∨ (EK e).2 = j := by decide
    obtain ⟨e, he⟩ := dec j
    have c' : ((i'.1 (χK e) : ℕ), nrm (i'.2 (EK e).1) (i'.2 (EK e).2)) ∈ patH (t := T) EK χK i' :=
      mem_patH_K.2 ⟨e, rfl⟩
    rw [q] at c'
    obtain ⟨d, hd⟩ := mem_patH_K.1 c'
    have x : i'.2 j ∈ verts (nrm (i'.2 (EK e).1) (i'.2 (EK e).2)) := by
      rw [verts_nrm, mem_insert, mem_singleton]
      rcases he with r | r <;> rw [r]
      exacts [Or.inl rfl, Or.inr rfl]
    rw [← show nrm (i.2 (EK d).1) (i.2 (EK d).2) = nrm (i'.2 (EK e).1) (i'.2 (EK e).2) from (Prod.ext_iff.1 hd).2,
      verts_nrm, mem_insert, mem_singleton] at x
    rcases x with r | r <;> exact mem_image.2 ⟨_, mem_univ _, r.symm⟩
  have inj : Set.InjOn (fun i' : (Fin 3 → Fin T) × (Fin 4 → Fin N) => i'.2) S := by
    intro a ha b hb (e : a.2 = b.2)
    obtain ⟨-, qa⟩ := mem_filter.1 ha
    obtain ⟨-, qb⟩ := mem_filter.1 hb
    refine Prod.ext (funext fun mc => ?_) e
    have dec : ∀ mc : Fin 3, ∃ e, χK e = mc := by decide
    obtain ⟨d, hd⟩ := dec mc
    have ca : ((a.1 (χK d) : ℕ), nrm (a.2 (EK d).1) (a.2 (EK d).2)) ∈ patH (t := T) EK χK i := by
      rw [← qa]; exact mem_patH_K.2 ⟨d, rfl⟩
    have cb : ((b.1 (χK d) : ℕ), nrm (b.2 (EK d).1) (b.2 (EK d).2)) ∈ patH (t := T) EK χK i := by
      rw [← qb]; exact mem_patH_K.2 ⟨d, rfl⟩
    rw [hd] at ca cb
    by_contra ne
    have := ((m.compat i hi).2 _ ca _ cb fun q => ne (Fin.ext (congrArg Prod.fst q))).1
    exact this (by simp only [e])
  have := card_le_card_of_injOn (fun i' : (Fin 3 → Fin T) × (Fin 4 → Fin N) => i'.2) maps inj
  refine this.trans ?_
  have V4 : V.card ≤ 4 := card_image_le.trans (by simp)
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left V4 4)

theorem card_share_K (res : Fin T → ℕ) (J : Finset ℕ) {i : (Fin 3 → Fin T) × (Fin 4 → Fin N)}
    (hi : i ∈ patI N T 4 3 (CK res J)) :
    ((patI N T 4 3 (CK res J)).filter fun i' => ∃ c ∈ patH (t := T) EK χK i, c ∈ patH (t := T) EK χK i').card ≤
      144 * N ^ 2 * T ^ 2 := by
  classical
  have m := motif_K (N := N) (T := T) res J
  set I := patI N T 4 3 (CK res J) with hI
  set H := patH (N := N) (t := T) EK χK with hH
  set F : Cons N → Fin 6 → Finset ((Fin 3 → Fin T) × (Fin 4 → Fin N)) := fun c e =>
    I.filter fun i' => (i'.1 (χK e) : ℕ) = c.1 ∧ nrm (i'.2 (EK e).1) (i'.2 (EK e).2) = c.2 with hF
  have sub : (I.filter fun i' => ∃ c ∈ H i, c ∈ H i') ⊆ (H i).biUnion fun c => univ.biUnion (F c) := by
    intro i' hi'
    obtain ⟨m', c, c1, c2⟩ := mem_filter.1 hi'
    obtain ⟨e, he⟩ := mem_patH_K.1 c2
    exact mem_biUnion.2 ⟨c, c1, mem_biUnion.2 ⟨e, mem_univ _, mem_filter.2
      ⟨m', (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩⟩⟩
  have one : ∀ c ∈ H i, ∀ e : Fin 6, (F c e).card ≤ T ^ 2 * (4 * N ^ 2) := by
    intro c _ e
    set K := Fintype.piFinset (fun mc : Fin 3 =>
      if mc = χK e then univ.filter (fun x : Fin T => (x : ℕ) = c.1) else univ) with hK
    set W := Fintype.piFinset (fun j : Fin 4 =>
      if j = (EK e).1 ∨ j = (EK e).2 then verts c.2 else univ) with hW
    have s2 : F c e ⊆ K ×ˢ W := by
      intro i' hi'
      obtain ⟨-, r1, r2⟩ := mem_filter.1 hi'
      refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun mc => ?_, Fintype.mem_piFinset.2 fun j => ?_⟩
      · split_ifs with q
        · exact mem_filter.2 ⟨mem_univ _, q ▸ r1⟩
        · exact mem_univ _
      · split_ifs with q
        · rw [← r2, verts_nrm, mem_insert, mem_singleton]
          rcases q with q | q <;> rw [q]
          exacts [Or.inl rfl, Or.inr rfl]
        · exact mem_univ _
    have kc : K.card ≤ T ^ 2 := by
      rw [hK, Fintype.card_piFinset]
      refine le_trans (prod_le_prod' (g := fun mc => if mc = χK e then 1 else T) fun mc _ => ?_) (le_of_eq ?_)
      · split_ifs
        · exact card_le_one.2 fun a ha b hb => Fin.ext
            ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
        · simp
      · have dec : ∀ m0 : Fin 3, ∏ mc : Fin 3, (if mc = m0 then 1 else T) = T ^ 2 := by
          intro m0
          fin_cases m0 <;> simp [Fin.prod_univ_three, sq]
        exact dec _
    have wc : W.card ≤ 4 * N ^ 2 := by
      rw [hW, Fintype.card_piFinset]
      refine le_trans (prod_le_prod' (g := fun j => if j = (EK e).1 ∨ j = (EK e).2 then 2 else N)
        fun j _ => ?_) (le_of_eq ?_)
      · split_ifs
        · exact card_le_two
        · simp
      · have dec : ∀ e : Fin 6, ∏ j : Fin 4, (if j = (EK e).1 ∨ j = (EK e).2 then 2 else N) = 4 * N ^ 2 := by
          intro e
          have ne : (EK e).1 ≠ (EK e).2 := by revert e; decide
          have e1 : univ.filter (fun j => j = (EK e).1 ∨ j = (EK e).2) = {(EK e).1, (EK e).2} := by
            ext j; simp
          rw [prod_ite, prod_const, prod_const, filter_not, e1, card_pair ne,
            card_sdiff_of_subset (subset_univ _), card_pair ne, card_univ, Fintype.card_fin]
          norm_num
        exact dec e
    refine (card_le_card s2).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul kc wc
  have each : ∀ c ∈ H i, (univ.biUnion (F c)).card ≤ 6 * (T ^ 2 * (4 * N ^ 2)) := fun c hc => by
    refine (card_biUnion_le_card_mul _ _ _ fun e _ => one c hc e).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin]
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ each).trans (le_of_eq ?_))
  rw [show (H i).card = 6 from m.card i hi]
  ring

set_option maxHeartbeats 1600000 in
/-- The variance of the number of copies of `K_4` with colours in a given set of classes. -/
theorem var_K (s : Sizes N T) (hev : Even N) (res : Fin T → ℕ) (J : Finset ℕ) :
    (qKern N).E T (fun h => ((motif (patI N T 4 3 (CK res J)) (patH (N := N) (t := T) EK χK) h : ℝ) -
      (patI N T 4 3 (CK res J)).card / (N : ℝ) ^ 6) ^ 2) [] ≤ 2 * N := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  set I := patI N T 4 3 (CK res J) with hI
  set H := patH (N := N) (t := T) EK χK with hH
  have m : Motif T 6 I H := motif_K res J
  set δ : ℝ := 100000000 / N with hδ
  have δ1 : δ ≤ 1 := by rw [hδ, div_le_one hN0]; linarith
  set μ : ℝ := (I.card : ℝ) / (N : ℝ) ^ 6 with hμ
  have prb : ∀ G : Finset (Cons N), Compat G → G.card ≤ 12 → (∀ k, (G.filter fun c => c.1 = k).card ≤ 4) →
      (∀ c ∈ G, c.1 < T) → prH T G ≤ 2 / (N : ℝ) ^ G.card := by
    intro G co c12 per rounds
    have a := (abs_le.1 (abs_prH_sub_le s hev co c12 per rounds)).2
    rw [← hδ] at a
    rw [le_div_iff₀ (pow_pos hN0 _), mul_comm]; linarith
  have near : ∑ i ∈ I, ∑ i' ∈ I, (if Disjoint (H i) (H i') then 0 else prH T (H i ∪ H i')) ≤
      I.card * (512 / (N : ℝ) ^ 6 + 288 * (N : ℝ) ^ 2 * (T : ℝ) ^ 2 / (N : ℝ) ^ 11) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    set S1 := I.filter fun i' => H i' = H i with hS1
    set S2 := I.filter fun i' => ∃ c ∈ H i, c ∈ H i' with hS2
    have each : ∀ i' ∈ I, (if Disjoint (H i) (H i') then 0 else prH T (H i ∪ H i')) ≤
        (if H i' = H i then 2 / (N : ℝ) ^ 6 else 0) +
          (if ∃ c ∈ H i, c ∈ H i' then 2 / (N : ℝ) ^ 11 else 0) := by
      intro i' hi'
      have z1 : (0 : ℝ) ≤ (if H i' = H i then 2 / (N : ℝ) ^ 6 else 0) := by
        split_ifs <;> [positivity; exact le_rfl]
      have z2 : (0 : ℝ) ≤ (if ∃ c ∈ H i, c ∈ H i' then 2 / (N : ℝ) ^ 11 else 0) := by
        split_ifs <;> [positivity; exact le_rfl]
      by_cases d : Disjoint (H i) (H i')
      · rw [if_pos d]; exact add_nonneg z1 z2
      rw [if_neg d]
      have rounds : ∀ c ∈ H i ∪ H i', c.1 < T := fun c hc =>
        (mem_union.1 hc).elim (m.rounds i hi c) (m.rounds i' hi' c)
      by_cases co : Compat (H i ∪ H i')
      swap
      · rw [prH_of_not_compat s hev (m.compat i hi) (m.compat i' hi') rounds co]; exact add_nonneg z1 z2
      have per : ∀ k, ((H i ∪ H i').filter fun c => c.1 = k).card ≤ 4 := fun k => by
        rw [filter_union]
        refine (card_union_le _ _).trans ?_
        have := m.per i hi k; have := m.per i' hi' k; omega
      have c12 : (H i ∪ H i').card ≤ 12 := by
        refine (card_union_le _ _).trans ?_
        rw [m.card i hi, m.card i' hi']
      have pb := prb _ co c12 per rounds
      rcases overlap_K hi hi' co d with q | q
      · change H i' = H i at q
        have u : H i ∪ H i' = H i := by rw [q, union_self]
        rw [u, m.card i hi] at pb
        rw [u, if_pos q]
        exact pb.trans (le_add_of_nonneg_right z2)
      · change (H i ∪ H i').card = 11 at q
        rw [q] at pb
        have shares : ∃ c ∈ H i, c ∈ H i' := by
          obtain ⟨c, a, b⟩ := not_disjoint_iff.1 d
          exact ⟨c, a, b⟩
        rw [if_pos shares]
        exact pb.trans (le_add_of_nonneg_left z1)
    have c1 : S1.card ≤ 256 := card_same res J hi
    have c2 : S2.card ≤ 144 * N ^ 2 * T ^ 2 := card_share_K res J hi
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hS1, ← hS2]
    have d1 : (S1.card : ℝ) ≤ 256 := by exact_mod_cast c1
    have d2 : (S2.card : ℝ) ≤ 144 * (N : ℝ) ^ 2 * (T : ℝ) ^ 2 := by exact_mod_cast c2
    have m1 := mul_le_mul_of_nonneg_right d1 (show (0 : ℝ) ≤ 2 / (N : ℝ) ^ 6 by positivity)
    have m2 := mul_le_mul_of_nonneg_right d2 (show (0 : ℝ) ≤ 2 / (N : ℝ) ^ 11 by positivity)
    refine (add_le_add m1 m2).trans (le_of_eq ?_)
    ring
  have main := E_motif_sq_near s hev m le_rfl near
  rw [← hμ] at main
  refine main.trans ?_
  have Ic : (I.card : ℝ) ≤ (T : ℝ) ^ 3 * (N : ℝ) ^ 4 := by exact_mod_cast card_pattern_le res J
  have Tb : (T : ℝ) ≤ N / 1000 := by linarith
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have μ0 : 0 ≤ μ := by positivity
  have T3 := pow_le_pow_left₀ T0 Tb 3
  have T5 := pow_le_pow_left₀ T0 Tb 5
  have μN : μ ≤ N / 1000000000 := by
    rw [hμ, div_le_iff₀ (pow_pos hN0 6)]
    refine Ic.trans ((mul_le_mul_of_nonneg_right T3 (by positivity)).trans (le_of_eq (by ring)))
  have first : 400000000 / (N : ℝ) * μ ^ 2 ≤ N := by
    have p := pow_le_pow_left₀ μ0 μN 2
    refine (mul_le_mul_of_nonneg_left p (by positivity)).trans ?_
    have e : 400000000 / (N : ℝ) * (N / 1000000000) ^ 2 = N / 2500000000 := by field_simp; ring
    rw [e]; linarith
  have second : (I.card : ℝ) * (512 / (N : ℝ) ^ 6 + 288 * (N : ℝ) ^ 2 * (T : ℝ) ^ 2 / (N : ℝ) ^ 11) ≤ N := by
    have e : (I.card : ℝ) * (512 / (N : ℝ) ^ 6 + 288 * (N : ℝ) ^ 2 * (T : ℝ) ^ 2 / (N : ℝ) ^ 11) =
        512 * μ + 288 * ((I.card : ℝ) * (T : ℝ) ^ 2) / (N : ℝ) ^ 9 := by
      rw [hμ]; field_simp
    rw [e]
    have b : 288 * ((I.card : ℝ) * (T : ℝ) ^ 2) / (N : ℝ) ^ 9 ≤ 1 := by
      rw [div_le_one (pow_pos hN0 9)]
      have a := mul_le_mul_of_nonneg_right Ic (sq_nonneg (T : ℝ))
      have a2 := mul_le_mul_of_nonneg_right T5 (show (0 : ℝ) ≤ (N : ℝ) ^ 4 by positivity)
      have e1 : (T : ℝ) ^ 3 * (N : ℝ) ^ 4 * (T : ℝ) ^ 2 = (T : ℝ) ^ 5 * (N : ℝ) ^ 4 := by ring
      have e2 : ((N : ℝ) / 1000) ^ 5 * (N : ℝ) ^ 4 = (N : ℝ) ^ 9 / 1000000000000000 := by ring
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 9 := by positivity
      linarith
    linarith
  linarith

end Schedules
