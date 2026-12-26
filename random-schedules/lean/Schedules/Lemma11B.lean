module

public import Schedules.Lemma11A

/-!
# Lemma 11 (a)
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N t : ℕ}

theorem card_CT_le (A : Finset ℕ) : ((univ.filter (CT (t := t) A)).card : ℝ) ≤ aA A t * (t : ℝ) ^ 3 := by
  have sub : (univ.filter (CT (t := t) A)) ⊆
      Fintype.piFinset (Fin.cons (univ.filter fun i : Fin t => (i : ℕ) ∈ A) fun _ => univ) := by
    intro κ hκ
    have c := (mem_filter.1 hκ).2
    refine Fintype.mem_piFinset.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero]; exact mem_filter.2 ⟨mem_univ _, c.1⟩
    · rw [Fin.cons_succ]; exact mem_univ _
  have card := card_le_card sub
  rw [Fintype.card_piFinset, Fin.prod_univ_succ] at card
  simp only [Fin.cons_zero, Fin.cons_succ, card_univ, Fintype.card_fin, prod_const] at card
  have e : (univ.filter fun i : Fin t => (i : ℕ) ∈ A).card = ((range t).filter (· ∈ A)).card := by
    have := sum_range_A (t := t) A (fun _ => 1)
    rw [sum_const, nsmul_eq_mul, mul_one, sum_boole] at this
    exact_mod_cast this.symm
  rw [e] at card
  unfold aA
  exact_mod_cast card

/-- Present `T`-motifs containing a given coloured edge. -/
theorem card_T_containing {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (hl : h.length = t) (c : Cons N)
    (tN : t ≤ N) :
    ((IT N t A).filter fun p => (∀ d ∈ patH ET χT p, Holds d h) ∧ c ∈ patH ET χT p).card ≤ 12 * N := by
  set S := (IT N t A).filter fun p => (∀ d ∈ patH ET χT p, Holds d h) ∧ c ∈ patH ET χT p with hS
  set e : (Fin 4 → Fin t) × (Fin 4 → Fin N) → ℕ × Fin N × Fin N := fun p => ((p.1 0 : ℕ), p.2 0, p.2 1) with he
  have M : ∀ i < t, Sequential.IsMatching (rnd h i) := fun i hi => rnd_matching hh (hl ▸ hi)
  have facts : ∀ p ∈ S, rnd h (p.1 0) (p.2 0) = p.2 2 ∧ rnd h (p.1 0) (p.2 1) = p.2 3 ∧
      rnd h (p.1 1) (p.2 0) = p.2 1 ∧ rnd h (p.1 2) (p.2 0) = p.2 3 ∧ rnd h (p.1 3) (p.2 2) = p.2 1 := by
    intro p hp
    have q := (present_pat hh hl p).1 (mem_filter.1 hp).2.1
    exact ⟨q 0, q 1, q 2, q 3, q 4⟩
  have inj : Set.InjOn e (S : Set _) := by
    intro p hp p' hp' q
    simp only [he, Prod.mk.injEq] at q
    obtain ⟨q0, q1, q2⟩ := q
    obtain ⟨a0, a1, a2, a3, a4⟩ := facts p hp
    obtain ⟨b0, b1, b2, b3, b4⟩ := facts p' hp'
    have k0 : p.1 0 = p'.1 0 := Fin.ext q0
    have v2 : p.2 2 = p'.2 2 := by rw [← a0, ← b0, q0, q1]
    have v3 : p.2 3 = p'.2 3 := by rw [← a1, ← b1, q0, q2]
    have rd : ∀ (k k' : Fin t) (x : Fin N), rnd h k x = rnd h k' x → k = k' := by
      intro k k' x w
      by_contra ne
      exact rnd_ne hh (hl ▸ k.2) (hl ▸ k'.2) (fun c => ne (Fin.ext c)) x w
    have k1 : p.1 1 = p'.1 1 := rd _ _ (p.2 0) (by rw [a2, q1, b2, q2])
    have k2 : p.1 2 = p'.1 2 := rd _ _ (p.2 0) (by rw [a3, v3, q1, b3])
    have k3 : p.1 3 = p'.1 3 := rd _ _ (p.2 2) (by rw [a4, q2, v2, b4])
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      exacts [k0, k1, k2, k3]
    · fin_cases i
      exacts [q1, q2, v2, v3]
  obtain ⟨r, u, v⟩ := c
  set P : Finset (Fin N) := {u, v} with hP
  set R : Finset ℕ := {r} with hR
  -- the five roles of the common edge
  set F1 : Finset (ℕ × Fin N × Fin N) := R ×ˢ (P ×ˢ univ) with h1
  set F2 : Finset (ℕ × Fin N × Fin N) := R ×ˢ (univ ×ˢ P) with h2
  set F3 : Finset (ℕ × Fin N × Fin N) := range t ×ˢ (P ×ˢ P) with h3
  set F4 : Finset (ℕ × Fin N × Fin N) := (range t ×ˢ P).image fun z =>
    (z.1, z.2, (rnd h z.1).symm (if z.2 = u then v else u)) with h4
  set F5 : Finset (ℕ × Fin N × Fin N) := (range t ×ˢ P).image fun z =>
    (z.1, (rnd h z.1).symm (if z.2 = u then v else u), z.2) with h5
  have image : S.image e ⊆ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨a0, a1, a2, a3, a4⟩ := facts p hp
    have cm := (mem_filter.1 hp).2.2
    obtain ⟨d, -, q⟩ := mem_image.1 cm
    simp only [Prod.mk.injEq] at q
    obtain ⟨qr, qe⟩ := q
    have dist : u ≠ v := by
      have m := (motif_T (N := N) (t := t) A).compat p (mem_filter.1 hp).1
      exact ne_of_lt (m.1 _ cm)
    have pick : ∀ a b : Fin N, nrm a b = (u, v) → (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b w
      unfold nrm at w
      split_ifs at w <;> simp only [Prod.mk.injEq] at w <;> tauto
    have mem_P : ∀ a b : Fin N, nrm a b = (u, v) → a ∈ P ∧ b ∈ P ∧ b = (if a = u then v else u) ∧
        a = (if b = u then v else u) := by
      intro a b w
      rcases pick a b w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hP, dist, dist.symm]
      · simp [hP, dist, dist.symm]
    have i0 : (p.1 0 : ℕ) ∈ range t := mem_range.2 (p.1 0).2
    simp only [mem_union, he]
    fin_cases d
    · replace qe : nrm (p.2 0) (p.2 2) = (u, v) := qe
      refine Or.inl (Or.inl (Or.inl (Or.inl (mem_product.2 ⟨mem_singleton.2 qr, mem_product.2 ⟨?_, mem_univ _⟩⟩))))
      exact (mem_P _ _ qe).1
    · replace qe : nrm (p.2 1) (p.2 3) = (u, v) := qe
      refine Or.inl (Or.inl (Or.inl (Or.inr (mem_product.2 ⟨mem_singleton.2 qr, mem_product.2 ⟨mem_univ _, ?_⟩⟩))))
      exact (mem_P _ _ qe).1
    · replace qe : nrm (p.2 0) (p.2 1) = (u, v) := qe
      exact Or.inl (Or.inl (Or.inr (mem_product.2 ⟨i0, mem_product.2 ⟨(mem_P _ _ qe).1, (mem_P _ _ qe).2.1⟩⟩)))
    · replace qe : nrm (p.2 0) (p.2 3) = (u, v) := qe
      refine Or.inl (Or.inr (mem_image.2 ⟨((p.1 0 : ℕ), p.2 0), mem_product.2 ⟨i0, (mem_P _ _ qe).1⟩, ?_⟩))
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show (rnd h (p.1 0)).symm (if p.2 0 = u then v else u) = p.2 1
      rw [← (mem_P _ _ qe).2.2.1, ← a1, symm_apply_apply]
    · replace qe : nrm (p.2 2) (p.2 1) = (u, v) := qe
      refine Or.inr (mem_image.2 ⟨((p.1 0 : ℕ), p.2 1), mem_product.2 ⟨i0, (mem_P _ _ qe).2.1⟩, ?_⟩)
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show (rnd h (p.1 0)).symm (if p.2 1 = u then v else u) = p.2 0
      rw [← (mem_P _ _ qe).2.2.2, ← a0, symm_apply_apply]
  have cP : P.card ≤ 2 := card_le_two
  have c1 : F1.card ≤ 2 * N := by
    rw [h1, card_product, card_product, hR, card_singleton, card_univ, Fintype.card_fin, one_mul]
    exact Nat.mul_le_mul_right _ cP
  have c2 : F2.card ≤ 2 * N := by
    rw [h2, card_product, card_product, hR, card_singleton, card_univ, Fintype.card_fin, one_mul, mul_comm]
    exact Nat.mul_le_mul_right _ cP
  have c3 : F3.card ≤ 4 * t := by
    rw [h3, card_product, card_product, card_range, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul cP cP)
  have c45 : (range t ×ˢ P).card ≤ 2 * t := by
    rw [card_product, card_range, mul_comm]
    exact Nat.mul_le_mul_right _ cP
  have c4 : F4.card ≤ 2 * t := card_image_le.trans c45
  have c5 : F5.card ≤ 2 * t := card_image_le.trans c45
  rw [← card_image_of_injOn inj]
  have := (card_le_card image).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)) le_rfl)) le_rfl))
  omega

theorem share_T {A : Finset ℕ} {h : List (Perm (Fin N))} (hl : h.length = t) (hh : Sched h) (tN : t ≤ N)
    (p : (Fin 4 → Fin t) × (Fin 4 → Fin N)) (hp : p ∈ IT N t A) :
    ((((IT N t A).filter fun p' => (∀ c ∈ patH ET χT p', Holds c h) ∧
      ¬Disjoint (patH ET χT p) (patH ET χT p')).card : ℕ) : ℝ) ≤ 60 * N := by
  have sub : ((IT N t A).filter fun p' => (∀ c ∈ patH ET χT p', Holds c h) ∧
      ¬Disjoint (patH ET χT p) (patH ET χT p')) ⊆ (patH ET χT p).biUnion fun c =>
        (IT N t A).filter fun p' => (∀ d ∈ patH ET χT p', Holds d h) ∧ c ∈ patH ET χT p' := by
    intro p' hp'
    obtain ⟨m, s, nd⟩ := mem_filter.1 hp'
    obtain ⟨c, c1, c2⟩ := not_disjoint_iff.1 nd
    exact mem_biUnion.2 ⟨c, c1, mem_filter.2 ⟨m, s, c2⟩⟩
  have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun c _ => card_T_containing hh hl c tN)
  rw [(motif_T (N := N) (t := t) A).card p hp] at this
  have e : 5 * (12 * N) = 60 * N := by ring
  rw [e] at this
  exact_mod_cast this

noncomputable def muT (N : ℕ) (A : Finset ℕ) (t : ℕ) : ℝ := (IT N t A).card / (N : ℝ) ^ 5

theorem muT_bounds (A : Finset ℕ) (N0 : 0 < N) :
    0 ≤ muT N A t ∧ muT N A t ≤ aA A t * (t : ℝ) ^ 3 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast N0
  refine ⟨div_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0.le _), ?_⟩
  unfold muT
  rw [div_le_div_iff₀ (pow_pos hN0 5) hN0, card_patI]
  have d : (N.descFactorial 4 : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast Nat.descFactorial_le_pow N 4
  have := mul_le_mul_of_nonneg_right (mul_le_mul (card_CT_le (t := t) A) d (Nat.cast_nonneg _)
    (mul_nonneg (aA_bounds A t).1 (pow_nonneg (Nat.cast_nonneg _) _))) hN0.le
  push_cast
  refine this.trans (le_of_eq (by ring))

/-- `E |T^A - μ| = O(N^{5/2})`. -/
theorem E_T_le (A : Finset ℕ) (s : Sizes N t) (hev : Even N) :
    (qKern N).E t (fun h => |(motif (IT N t A) (patH (N := N) (t := t) ET χT) h : ℝ) - muT N A t|) [] ≤
      (N : ℝ) ^ 2 * Real.sqrt N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have tN : t ≤ N := by have := s.small; omega
  have N0 : 0 < N := by have := s.large; omega
  have v := E_motif_sq_le (T := t) (r := 5) s hev (motif_T (N := N) (t := t) A) (by norm_num) (M := 60 * N)
    (by positivity) (fun h hl hh p hp _ => share_T hl hh tN p hp)
  change _ ≤ 400000000 / N * (muT N A t) ^ 2 + 60 * N * (2 * muT N A t) at v
  change (qKern N).E t (fun h => ((motif (IT N t A) (patH (N := N) (t := t) ET χT) h : ℝ) - muT N A t) ^ 2) [] ≤ _ at v
  obtain ⟨m0, m1⟩ := muT_bounds (t := t) A N0
  have m2 : muT N A t ≤ (N : ℝ) ^ 3 / 1000000000000 := by
    refine m1.trans ?_
    have a := (aA_bounds A t).2
    have q : (t : ℝ) ≤ N / 1000 := by linarith
    have p := pow_le_pow_left₀ t0 q 4
    rw [div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right a (pow_nonneg t0 3)
    have e : (t : ℝ) * (t : ℝ) ^ 3 = (t : ℝ) ^ 4 := by ring
    have e2 : ((N : ℝ) / 1000) ^ 4 = (N : ℝ) ^ 3 / 1000000000000 * N := by ring
    linarith
  set X := fun h : List (Perm (Fin N)) =>
    (motif (IT N t A) (patH (N := N) (t := t) ET χT) h : ℝ) - muT N A t with hX
  set S := (N : ℝ) ^ 2 * Real.sqrt N with hS
  have S0 : 0 < S := mul_pos (pow_pos hN0 2) (Real.sqrt_pos.2 hN0)
  have S2 : S ^ 2 = (N : ℝ) ^ 5 := by
    rw [hS, mul_pow, Real.sq_sqrt hN0.le]; ring
  have var : (qKern N).E t (fun h => X h ^ 2) [] ≤ S ^ 2 := by
    refine v.trans ?_
    rw [S2]
    have m3 := pow_le_pow_left₀ m0 m2 2
    have a := mul_le_mul_of_nonneg_left m3 (show (0 : ℝ) ≤ 400000000 / N by positivity)
    have e : 400000000 / (N : ℝ) * ((N : ℝ) ^ 3 / 1000000000000) ^ 2 = 4 / 10000000000000000 * (N : ℝ) ^ 5 := by
      field_simp; ring
    have b := mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ 120 * N by positivity)
    have N4 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e2 : 120 * (N : ℝ) * ((N : ℝ) ^ 3 / 1000000000000) = 12 / 100000000000 * (N : ℝ) ^ 4 := by ring
    have N50 : (0 : ℝ) ≤ (N : ℝ) ^ 5 := by positivity
    linarith
  have abs_le' : ∀ x : ℝ, |x| ≤ 1 / (2 * S) * x ^ 2 + S / 2 := by
    intro x
    have e : 1 / (2 * S) * x ^ 2 + S / 2 - |x| = (|x| - S) ^ 2 / (2 * S) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    have : 0 ≤ (|x| - S) ^ 2 / (2 * S) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  refine ((qKern N).E_mono fun h _ => abs_le' (X h)).trans ?_
  rw [(qKern N).E_add, (qKern N).E_mul, (qKern N).E_const]
  refine (add_le_add (mul_le_mul_of_nonneg_left var (by positivity)) le_rfl).trans (le_of_eq ?_)
  field_simp; ring

/-- `E V^A_t = a t^2 + O(a (t+1))`. -/
theorem abs_E_Vst (A : Finset ℕ) (s : Sizes N t) (hev : Even N) :
    |(qKern N).E t (Vst A) [] - aA A t * (t : ℝ) ^ 2| ≤ 200000 * (aA A t * ((t : ℝ) + 1)) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have a0 := (aA_bounds A t).1
  have e : (qKern N).E t (Vst A) [] =
      (qKern N).E t (fun h => (motif (IV N t A) (patH (N := N) (t := t) EV χV) h : ℝ)) [] := by
    refine E_congr_sched s hev t [] sched_nil (by simp) fun l hl sl => ?_
    exact (motif_V_eq (by simpa using sl) (by simpa using hl)).symm
  have m := abs_E_motif_sub_le (T := t) (r := 4) s hev (motif_V (N := N) (t := t) A) (by norm_num)
  rw [← e] at m
  have card : ((IV N t A).card : ℝ) = aA A t * ((t : ℝ) - 1) ^ 2 * (N.descFactorial 4 : ℝ) := by
    rw [card_patI, Nat.cast_mul]
    congr 1
    have c : ((univ.filter (CV (t := t) A)).card : ℝ) = ∑ κ : Fin 3 → Fin t, if CV A κ then (1 : ℝ) else 0 := by
      rw [sum_boole]
    rw [c, ← (Fin.consEquiv fun _ : Fin 3 => Fin t).sum_comp, Fintype.sum_prod_type]
    have inner : ∀ i : Fin t, ∑ κ' : Fin 2 → Fin t,
        (if CV A ((Fin.consEquiv fun _ : Fin 3 => Fin t) (i, κ')) then (1 : ℝ) else 0) =
        if (i : ℕ) ∈ A then ((t : ℝ) - 1) ^ 2 else 0 := by
      intro i
      have c0 : ∀ κ' : Fin 2 → Fin t, (Fin.consEquiv fun _ : Fin 3 => Fin t) (i, κ') = Fin.cons i κ' := fun _ => rfl
      have ne : ∑ k : Fin t, (if k ≠ i then (1 : ℝ) else 0) = (t : ℝ) - 1 := by
        rw [sum_boole, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          Nat.cast_sub (by have := i.2; omega), Nat.cast_one]
      have split : ∀ κ' : Fin 2 → Fin t, (if CV A (Fin.cons i κ' : Fin 3 → Fin t) then (1 : ℝ) else 0) =
          (if (i : ℕ) ∈ A then 1 else 0) * ((if κ' 0 ≠ i then 1 else 0) * (if κ' 1 ≠ i then 1 else 0)) := by
        intro κ'
        have : CV A (Fin.cons i κ' : Fin 3 → Fin t) ↔ (i : ℕ) ∈ A ∧ κ' 0 ≠ i ∧ κ' 1 ≠ i := Iff.rfl
        rw [if_congr this rfl rfl, ite_and, ite_and]
        split_ifs <;> ring
      simp only [c0, split]
      rw [← mul_sum, ← (finTwoArrowEquiv (Fin t)).symm.sum_comp, Fintype.sum_prod_type]
      have v : ∀ k l : Fin t, (if (finTwoArrowEquiv (Fin t)).symm (k, l) 0 ≠ i then (1 : ℝ) else 0) *
          (if (finTwoArrowEquiv (Fin t)).symm (k, l) 1 ≠ i then 1 else 0) =
          (if k ≠ i then 1 else 0) * (if l ≠ i then 1 else 0) := fun k l => rfl
      simp only [v]
      rw [← sum_mul_sum, ne]
      split_ifs <;> ring
    simp only [inner]
    unfold aA
    have := sum_range_A (t := t) A (fun _ => ((t : ℝ) - 1) ^ 2)
    rw [sum_const, nsmul_eq_mul] at this
    exact this.symm
  set a := aA A t with ha
  set μ := ((IV N t A).card : ℝ) / (N : ℝ) ^ 4 with hμ
  have d1 : (N.descFactorial 4 : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast Nat.descFactorial_le_pow N 4
  have d2 : (N : ℝ) ^ 4 - 10 * (N : ℝ) ^ 3 ≤ (N.descFactorial 4 : ℝ) := by
    have f : (N.descFactorial 4 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
      have h3 : 3 ≤ N := by have := s.large; omega
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub (show 2 ≤ N by omega), Nat.cast_sub h3,
        Nat.cast_sub (show 0 ≤ N by omega)]
      ring
    rw [f]
    have : (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) - ((N : ℝ) ^ 4 - 10 * (N : ℝ) ^ 3) =
        4 * (N : ℝ) ^ 3 + 11 * (N : ℝ) ^ 2 - 6 * N := by ring
    have z : 6 * (N : ℝ) ≤ 11 * (N : ℝ) ^ 2 := by nlinarith
    have z3 : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 3 := by positivity
    linarith
  have μu : μ ≤ a * ((t : ℝ) - 1) ^ 2 := by
    rw [hμ, card, div_le_iff₀ (pow_pos hN0 4)]
    exact mul_le_mul_of_nonneg_left d1 (mul_nonneg a0 (sq_nonneg _))
  have μl : a * ((t : ℝ) - 1) ^ 2 * (1 - 10 / N) ≤ μ := by
    rw [hμ, card, le_div_iff₀ (pow_pos hN0 4)]
    have e : a * ((t : ℝ) - 1) ^ 2 * (1 - 10 / N) * (N : ℝ) ^ 4 =
        a * ((t : ℝ) - 1) ^ 2 * ((N : ℝ) ^ 4 - 10 * (N : ℝ) ^ 3) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left d2 (mul_nonneg a0 (sq_nonneg _))
  have μ0 : 0 ≤ μ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0.le _)
  rcases Nat.eq_zero_or_pos t with tz | tp
  · have az : a = 0 := by rw [ha, tz]; unfold aA; simp
    have μz : μ = 0 := le_antisymm (by rw [az] at μu; simpa using μu) μ0
    rw [μz] at m
    simp only [mul_zero] at m
    rw [az]
    simpa using m
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast tp
  have sq1 : ((t : ℝ) - 1) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have B : a * ((t : ℝ) - 1) ^ 2 ≤ a * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_left sq1 a0
  have err : 100000000 / (N : ℝ) * μ ≤ 100000 * (a * t) := by
    have c := mul_le_mul_of_nonneg_left (μu.trans B) (show (0 : ℝ) ≤ 100000000 / N by positivity)
    refine c.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left htN (show 0 ≤ 100000 * (a * t) by positivity)
    nlinarith
  have low : a * (t : ℝ) ^ 2 - μ ≤ 3 * (a * ((t : ℝ) + 1)) := by
    have s1 : a * ((t : ℝ) - 1) ^ 2 * (10 / N) ≤ a * t := by
      refine (mul_le_mul_of_nonneg_right B (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ hN0]
      have := mul_le_mul_of_nonneg_left htN (show 0 ≤ a * t by positivity)
      have z : 0 ≤ a * t * N := by positivity
      nlinarith
    have s2 : a * ((t : ℝ) - 1) ^ 2 = a * (t : ℝ) ^ 2 - 2 * (a * t) + a := by ring
    rw [mul_sub, mul_one] at μl
    have z : 0 ≤ a * t := mul_nonneg a0 t0
    nlinarith
  have up : μ - a * (t : ℝ) ^ 2 ≤ 0 := by linarith
  have z : 0 ≤ a * ((t : ℝ) + 1) := mul_nonneg a0 (by linarith)
  have z' : a * t ≤ a * ((t : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) a0
  have tri := abs_add_le ((qKern N).E t (Vst A) [] - μ) (μ - a * (t : ℝ) ^ 2)
  rw [sub_add_sub_cancel] at tri
  have c2 : |μ - a * (t : ℝ) ^ 2| ≤ 3 * (a * ((t : ℝ) + 1)) := by
    rw [abs_le]; constructor <;> linarith
  linarith

end Schedules
