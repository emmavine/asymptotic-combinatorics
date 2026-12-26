module

public import Groups.Closing.Defs
public import Groups.Weights.Main

/-!
# The exceptions are assigned greedily (`FirstPart`)

Three steps: the cells outside the reserve, then the free vertices, then the free symbols.
-/

@[expose] public section

namespace Groups.ClosingProof

open Finset Filter
open scoped Classical

/-! ## A greedy choice -/

theorem greedy_choice {α β : Type} [DecidableEq α] [DecidableEq β] [Nonempty β] (C : α → Finset β)
    (OK : α → β → α → β → Prop) (symm : ∀ a x b y, OK a x b y → OK b y a x) (Q : Finset α)
    (room : ∀ r ∈ Q, ∀ Q' ⊆ Q, r ∉ Q' → ∀ f : α → β, (∀ r' ∈ Q', f r' ∈ C r') →
      ((C r).filter fun c => ∃ r' ∈ Q', ¬OK r c r' (f r')).card < (C r).card) :
    ∃ f : α → β, (∀ r ∈ Q, f r ∈ C r) ∧ ∀ r ∈ Q, ∀ r' ∈ Q, r ≠ r' → OK r (f r) r' (f r') := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | insert a Q ha ih =>
    obtain ⟨f, mem, ok⟩ := ih fun r hr Q' sub => room r (mem_insert_of_mem hr) Q' (sub.trans (subset_insert _ _))
    have h := room a (mem_insert_self _ _) Q (subset_insert _ _) ha f mem
    obtain ⟨x, hx⟩ : ∃ x ∈ C a, ∀ r' ∈ Q, OK a x r' (f r') := by
      by_contra none
      apply lt_irrefl (C a).card
      refine lt_of_le_of_lt (card_le_card fun c hc => ?_) h
      refine mem_filter.2 ⟨hc, ?_⟩
      by_contra c'
      exact none ⟨c, hc, fun r' hr' => by
        by_contra bad
        exact c' ⟨r', hr', bad⟩⟩
    refine ⟨Function.update f a x, fun r hr => ?_, fun r hr r' hr' ne => ?_⟩
    · rcases mem_insert.1 hr with rfl | hr
      · rw [Function.update_self]; exact hx.1
      · rw [Function.update_of_ne (show r ≠ a from fun e => ha (e ▸ hr))]; exact mem r hr
    · rcases mem_insert.1 hr with h1 | h1 <;> rcases mem_insert.1 hr' with h2 | h2
      · exact absurd (h1.trans h2.symm) ne
      · rw [h1, Function.update_self, Function.update_of_ne (show r' ≠ a from fun e => ha (e ▸ h2))]
        exact hx.2 r' h2
      · rw [h2, Function.update_self, Function.update_of_ne (show r ≠ a from fun e => ha (e ▸ h1))]
        exact symm _ _ _ _ (hx.2 r h1)
      · rw [Function.update_of_ne (show r ≠ a from fun e => ha (e ▸ h1)), Function.update_of_ne (show r' ≠ a from fun e => ha (e ▸ h2))]
        exact ok r h1 r' h2 ne

/-! ## Two names of different kinds determine a cell -/

theorem cell_two (M : Model) {k k' : Fin 3} (ne : k ≠ k') (x y : M.α) :
    (univ.filter fun e : M.Cell => M.na e k = x ∧ M.na e k' = y).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => (WeightsProof.bij M ne).injective ?_
  obtain ⟨a1, a2⟩ := (mem_filter.1 ha).2
  obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
  simp only [a1, a2, b1, b2]

/-! ## The estimates for large `n` -/

theorem large (a : ℝ) (ha : Small a) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    0 < n ∧ 2 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ bb a n * n ∧ 0 < bb a n * n ∧
    2000 * (bb a n * n) < pp a n * rr a n ^ 2 * n ∧ 2000 * (bb a n * n) < pp a n ^ 2 * rr a n * n := by
  obtain ⟨a0, a1⟩ := ha
  have t0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop a0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have g : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 - 20 * a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n1, h1⟩ := eventually_atTop.1 ((t0.eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)).and
    ((g.eventually_ge_atTop 2).and (eventually_ge_atTop 1)))
  refine ⟨n1, fun n hn => ?_⟩
  obtain ⟨small, big, n1'⟩ := h1 n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set t := tt a n with ht
  have tp : 0 < t := Real.rpow_pos_of_pos n0 _
  have tl : t < 1 / 2000 := small
  have t1 : t ≤ 1 := by linarith
  have eb : bb a n = t ^ 20 := rfl
  have ep : pp a n = t ^ 4 := rfl
  have er : rr a n = t + t ^ 4 := rfl
  have rt : t ≤ rr a n := by rw [er]; linarith [pow_pos tp 4]
  have small1 : ∀ k : ℕ, k + 1 ≤ 20 → 2000 * t ^ 20 < t ^ k := by
    intro k hk
    have h : t ^ 20 ≤ t ^ (k + 1) := pow_le_pow_of_le_one tp.le t1 hk
    have h2 : 2000 * t ^ (k + 1) < t ^ k := by
      rw [pow_succ]
      have := mul_lt_mul_of_pos_left tl (pow_pos tp k)
      linarith
    linarith
  refine ⟨by omega, ?_, by rw [eb]; positivity, ?_, ?_⟩
  · have e : bb a n * n = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 - 20 * a) := by
      have b : bb a n = (n : ℝ) ^ (-a * 20) := by
        rw [eb, ht]; unfold tt
        rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
      have c : (n : ℝ) ^ (-a * 20) * n = (n : ℝ) ^ (-a * 20 + 1) := by
        rw [Real.rpow_add n0, Real.rpow_one]
      rw [b, c, ← Real.rpow_add n0]
      congr 1; ring
    rw [e, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left big (by positivity)
  · have h := small1 6 (by norm_num)
    have q : t ^ 6 ≤ pp a n * rr a n ^ 2 := by
      have e : t ^ 6 = t ^ 4 * t ^ 2 := by rw [← pow_add]
      rw [e, ep]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le rt 2) (by positivity)
    rw [eb, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le h q) n0
  · have h := small1 9 (by norm_num)
    have q : t ^ 9 ≤ pp a n ^ 2 * rr a n := by
      have e : t ^ 9 = (t ^ 4) ^ 2 * t := by rw [← pow_mul, ← pow_succ]
      rw [e, ep]
      exact mul_le_mul_of_nonneg_left rt (by positivity)
    rw [eb, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le h q) n0

/-! ## The three steps -/

theorem firstPart : FirstPart := by
  intro a ha K
  obtain ⟨n0, big⟩ := large a ha
  refine ⟨n0, fun M ι _ _ E U hn set S T Eh Vh rest => ?_⟩
  obtain ⟨npos, err, bpos, room1, room2⟩ := big M.n hn
  have xa : Nonempty M.α := Fintype.card_pos_iff.1 npos
  have ni : Nonempty ι := Fintype.card_pos_iff.1 (by rw [set.card]; exact npos)
  have nc : Nonempty M.Cell := inferInstance
  set B : ℝ := bb a M.n * M.n with hB
  set ex : M.Nam → Finset ι := fun v => univ.filter fun i => v ∈ Vh i \ S.draw.R i with hex
  have exn : ∀ v, ((ex v).card : ℝ) ≤ B := fun v => rest.excess_name v
  have exc : ∀ i, ((Vh i \ S.draw.R i).card : ℝ) ≤ 2 * B := fun i => rest.excess_class i
  have inR : ∀ i v, v ∈ S.draw.R i ↔ 2 ≤ S.lab (i, v) := fun i v => by
    show v ∈ univ.filter _ ↔ _
    rw [mem_filter]; simp
  -- the cells outside the reserve
  set Q1 := Eh.filter fun c => S.cl c = 0 with hQ1
  have few : ∀ v : M.Nam, ((Q1.filter fun e => M.na e v.1 = v.2).card : ℝ) ≤ 2 * B := by
    intro v
    have deg : ((Q1.filter fun e => M.na e v.1 = v.2).card : ℝ) + M.deg S.draw.E₀ v ≤ M.deg Eh v := by
      have d : Disjoint (Q1.filter fun e => M.na e v.1 = v.2) (S.draw.E₀.filter fun e => M.na e v.1 = v.2) := by
        refine disjoint_left.2 fun e he he' => ?_
        have a := (mem_filter.1 (mem_filter.1 he).1).2
        have b : e ∈ univ.filter fun c => S.cl c ≠ 0 := (mem_filter.1 he').1
        exact (mem_filter.1 b).2 a
      have s : (Q1.filter fun e => M.na e v.1 = v.2) ∪ (S.draw.E₀.filter fun e => M.na e v.1 = v.2) ⊆
          Eh.filter fun e => M.na e v.1 = v.2 := by
        intro e he
        rcases mem_union.1 he with h | h
        · obtain ⟨h1, h2⟩ := mem_filter.1 h
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 h
          exact mem_filter.2 ⟨rest.cells.1 h1, h2⟩
      have := card_le_card s
      rw [card_union_of_disjoint d] at this
      unfold Model.deg
      exact_mod_cast this
    have ex' := rest.exact v
    have sizeE := (abs_le.1 (T.sizes.cells v)).1
    have sizeN := (abs_le.1 (T.sizes.names v)).2
    have split : ((univ.filter fun i => v ∈ Vh i).card : ℝ) ≤
        (univ.filter fun i => v ∈ S.draw.R i).card + (ex v).card := by
      have s : (univ.filter fun i => v ∈ Vh i) ⊆ (univ.filter fun i => v ∈ S.draw.R i) ∪ ex v := by
        intro i hi
        rw [mem_union]
        by_cases q : v ∈ S.draw.R i
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, q⟩)
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, mem_sdiff.2 ⟨(mem_filter.1 hi).2, q⟩⟩)
      exact_mod_cast (card_le_card s).trans (card_union_le _ _)
    have exR : (M.deg Eh v : ℝ) = (univ.filter fun i => v ∈ Vh i).card - (univ.filter fun i => v ∈ S.draw.T i).card := by
      exact_mod_cast ex'
    have := exn v
    linarith
  have meet : ∀ (c : M.Cell), ((Q1.filter fun e => ∃ k, M.na e k = M.na c k).card : ℝ) ≤ 6 * B := by
    intro c
    have s : (Q1.filter fun e => ∃ k, M.na e k = M.na c k) ⊆
        univ.biUnion fun k : Fin 3 => Q1.filter fun e => M.na e k = M.na c k := by
      intro e he
      obtain ⟨h1, k, h2⟩ := mem_filter.1 he
      exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨h1, h2⟩⟩
    have h := (card_le_card s).trans card_biUnion_le
    have h' : ((Q1.filter fun e => ∃ k, M.na e k = M.na c k).card : ℝ) ≤
        ∑ k : Fin 3, ((Q1.filter fun e => M.na e k = M.na c k).card : ℝ) := by exact_mod_cast h
    refine h'.trans ((sum_le_sum fun k _ => few (k, M.na c k)).trans (le_of_eq ?_))
    simp; ring
  -- step 1
  obtain ⟨f1, mem1, ok1⟩ : ∃ f : M.Cell → ι,
      (∀ e ∈ Q1, f e ∈ univ.filter fun i => S.both 2 i e ∧ S.lab (i, (2, M.na e 2)) = 2) ∧
      ∀ e ∈ Q1, ∀ e' ∈ Q1, e ≠ e' → (f e = f e' → ∀ k, M.na e k ≠ M.na e' k) := by
    refine greedy_choice _ (fun e i e' i' => i = i' → ∀ k, M.na e k ≠ M.na e' k)
      (fun e i e' i' h q k p => h q.symm k p.symm) Q1 fun e he Q' sub _ f _ => ?_
    have cE : e ∈ E := rest.cells.2 (mem_filter.1 he).1
    set C := univ.filter fun i => S.both 2 i e ∧ S.lab (i, (2, M.na e 2)) = 2
    have bad : (C.filter fun i => ∃ e' ∈ Q', ¬(i = f e' → ∀ k, M.na e k ≠ M.na e' k)) ⊆
        (Q1.filter fun e' => ∃ k, M.na e' k = M.na e k).image f := by
      intro i hi
      obtain ⟨-, e', he', h⟩ := mem_filter.1 hi
      simp only [Classical.not_imp, not_forall, not_not] at h
      obtain ⟨q, k, p⟩ := h
      exact mem_image.2 ⟨e', mem_filter.2 ⟨sub he', k, p.symm⟩, q.symm⟩
    have b : ((C.filter fun i => ∃ e' ∈ Q', ¬(i = f e' → ∀ k, M.na e k ≠ M.na e' k)).card : ℝ) ≤ 6 * B :=
      (show (_ : ℝ) ≤ ((Q1.filter fun e' => ∃ k, M.na e' k = M.na e k).card : ℝ) by
        exact_mod_cast (card_le_card bad).trans card_image_le).trans (meet e)
    have c := T.c e cE
    have : ((C.filter fun i => ∃ e' ∈ Q', ¬(i = f e' → ∀ k, M.na e k ≠ M.na e' k)).card : ℝ) < C.card := by
      linarith
    exact_mod_cast this
  -- step 2: the free vertices
  set Q2 : Finset (ι × M.Nam) := univ.filter fun r => r.2.1 ≠ 2 ∧ r.2 ∈ Vh r.1 ∧ r.2 ∉ S.draw.R r.1 with hQ2
  set C2 : ι × M.Nam → Finset M.Cell := fun r => univ.filter fun e => S.cl e = side r.2.1 ∧ M.na e r.2.1 = r.2.2 ∧
    S.lab (r.1, (other r.2.1, M.na e (other r.2.1))) = 3 ∧ S.lab (r.1, (2, M.na e 2)) = 3 with hC2
  have perclass : ∀ i, ((Q2.filter fun r => r.1 = i).card : ℝ) ≤ 2 * B := by
    intro i
    refine le_trans ?_ (exc i)
    have : (Q2.filter fun r => r.1 = i).card ≤ (Vh i \ S.draw.R i).card := by
      refine card_le_card_of_injOn Prod.snd (fun r hr => ?_) fun r hr r' hr' h => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hr
        obtain ⟨-, -, h3, h4⟩ := mem_filter.1 h1
        rw [h2] at h3 h4
        exact mem_sdiff.2 ⟨h3, h4⟩
      · exact Prod.ext ((mem_filter.1 hr).2.trans (mem_filter.1 hr').2.symm) h
    exact_mod_cast this
  have kinds : ∀ k k' : Fin 3, k ≠ 2 → k' ≠ 2 → side k = side k' → k = k' := by decide
  have oth : ∀ k k' : Fin 3, k ≠ 2 → k' ≠ 2 → k' ≠ k → k' = other k := by decide
  have othne : ∀ k : Fin 3, k ≠ 2 → other k ≠ k ∧ other k ≠ 2 := by decide
  obtain ⟨f2, mem2, ok2⟩ : ∃ f : ι × M.Nam → M.Cell, (∀ r ∈ Q2, f r ∈ C2 r) ∧
      ∀ r ∈ Q2, ∀ r' ∈ Q2, r ≠ r' → (f r ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na (f r) k ≠ M.na (f r') k)) := by
    refine greedy_choice C2 (fun r e r' e' => e ≠ e' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na e' k))
      (fun r e r' e' h => ⟨h.1.symm, fun q k p => h.2 q.symm k p.symm⟩) Q2 fun r hr Q' sub rQ f fm => ?_
    obtain ⟨-, r2, rV, rR⟩ := mem_filter.1 hr
    have vU : r.2 ∉ U r.1 := disjoint_left.1 (rest.names r.1).2 rV
    set bad1 := (ex r.2).image fun j => f (j, r.2) with hb1
    set bad2 := (Q'.filter fun r' => r'.1 = r.1).biUnion fun r' =>
      (univ.filter fun k : Fin 3 => k ≠ r.2.1).biUnion fun k =>
        univ.filter fun e => M.na e r.2.1 = r.2.2 ∧ M.na e k = M.na (f r') k with hb2
    have sub' : ((C2 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))) ⊆
        bad1 ∪ bad2 := by
      intro e he
      obtain ⟨eC, r', r'Q, h⟩ := mem_filter.1 he
      obtain ⟨-, ecl, ev, eo, ec⟩ := mem_filter.1 eC
      obtain ⟨-, r2', rV', rR'⟩ := mem_filter.1 (sub r'Q)
      obtain ⟨-, fcl, fv, fo, fc⟩ := mem_filter.1 (fm r' r'Q)
      have ne : r' ≠ r := fun q => rQ (q ▸ r'Q)
      rw [mem_union]
      by_cases same : e = f r'
      · left
        have kk : r.2.1 = r'.2.1 := kinds _ _ r2 r2' (ecl.symm.trans ((congrArg S.cl same).trans fcl))
        have vv : r.2 = r'.2 := by
          refine Prod.ext kk ?_
          rw [← ev, same, kk, fv]
        refine mem_image.2 ⟨r'.1, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [vv]; exact mem_sdiff.2 ⟨rV', rR'⟩
        · rw [vv, same]
      right
      have h' : r.1 = r'.1 ∧ ∃ k, M.na e k = M.na (f r') k := by
        by_contra c
        exact h ⟨same, fun q k p => c ⟨q, k, p⟩⟩
      obtain ⟨cl, k, p⟩ := h'
      have kv : k ≠ r.2.1 := by
        intro q
        rw [q] at p
        by_cases kk : r'.2.1 = r.2.1
        · have : r'.2 = r.2 := by
            refine Prod.ext kk ?_
            rw [← fv, kk, ← p, ev]
          exact ne (Prod.ext cl.symm this)
        · have o : r.2.1 = other r'.2.1 := oth _ _ r2' r2 (Ne.symm kk)
          rw [← o, ← p, ev, ← cl] at fo
          exact rR ((inR _ _).2 (by rw [show r.2 = (r.2.1, r.2.2) from rfl, fo]; decide))
      exact mem_biUnion.2 ⟨r', mem_filter.2 ⟨r'Q, cl.symm⟩, mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, kv⟩,
        mem_filter.2 ⟨mem_univ _, ev, p⟩⟩⟩
    have c1 : (bad1.card : ℝ) ≤ B := (show (_ : ℝ) ≤ ((ex r.2).card : ℝ) by
      exact_mod_cast card_image_le).trans (exn _)
    have c2 : (bad2.card : ℝ) ≤ 4 * B := by
      have one : ∀ r' ∈ Q'.filter (fun r' => r'.1 = r.1),
          ((univ.filter fun k : Fin 3 => k ≠ r.2.1).biUnion fun k =>
            univ.filter fun e => M.na e r.2.1 = r.2.2 ∧ M.na e k = M.na (f r') k).card ≤ 2 := by
        intro r' _
        refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) fun k hk =>
          cell_two M (Ne.symm (mem_filter.1 hk).2) _ _).trans ?_)
        rw [sum_const, smul_eq_mul, mul_one]
        have : ∀ j : Fin 3, (univ.filter fun k : Fin 3 => k ≠ j).card = 2 := by decide
        exact (this _).le
      have h := card_biUnion_le.trans (sum_le_sum one)
      rw [sum_const, smul_eq_mul] at h
      have h' : (bad2.card : ℝ) ≤ (Q'.filter fun r' => r'.1 = r.1).card * 2 := by exact_mod_cast h
      have q : ((Q'.filter fun r' => r'.1 = r.1).card : ℝ) ≤ 2 * B := by
        refine le_trans ?_ (perclass r.1)
        exact_mod_cast card_le_card (filter_subset_filter _ sub)
      linarith
    have d := T.d r.1 r.2 r2 vU
    have tot : (((C2 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))).card : ℝ)
        ≤ 5 * B := by
      have h := (card_le_card sub').trans (card_union_le _ _)
      have h' : (((C2 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))).card : ℝ)
          ≤ bad1.card + bad2.card := by exact_mod_cast h
      linarith
    have d' : pp a M.n ^ 2 * rr a M.n * M.n / 100 ≤ ((C2 r).card : ℝ) := d
    have : (((C2 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))).card : ℝ)
        < (C2 r).card := by linarith
    exact_mod_cast this
  -- step 3: the free symbols
  set Q3 : Finset (ι × M.α) := univ.filter fun r => ((2 : Fin 3), r.2) ∈ Vh r.1 ∧ ((2 : Fin 3), r.2) ∉ S.draw.R r.1
    with hQ3
  set C3 : ι × M.α → Finset M.Cell := fun r => univ.filter fun e => S.cl e = 3 ∧ M.na e 2 = r.2 ∧ S.both 4 r.1 e with hC3
  obtain ⟨f3, mem3, ok3⟩ : ∃ f : ι × M.α → M.Cell, (∀ r ∈ Q3, f r ∈ C3 r) ∧
      ∀ r ∈ Q3, ∀ r' ∈ Q3, r ≠ r' → (f r ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na (f r) k ≠ M.na (f r') k)) := by
    refine greedy_choice C3 (fun r e r' e' => e ≠ e' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na e' k))
      (fun r e r' e' h => ⟨h.1.symm, fun q k p => h.2 q.symm k p.symm⟩) Q3 fun r hr Q' sub rQ f fm => ?_
    obtain ⟨-, rV, rR⟩ := mem_filter.1 hr
    have vU : ((2 : Fin 3), r.2) ∉ U r.1 := disjoint_left.1 (rest.names r.1).2 rV
    set bad1 := (ex (2, r.2)).image fun j => f (j, r.2) with hb1
    set bad2 := (Q'.filter fun r' => r'.1 = r.1).biUnion fun r' =>
      (univ.filter fun k : Fin 3 => k ≠ 2).biUnion fun k =>
        univ.filter fun e => M.na e 2 = r.2 ∧ M.na e k = M.na (f r') k with hb2
    have sub' : ((C3 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))) ⊆
        bad1 ∪ bad2 := by
      intro e he
      obtain ⟨eC, r', r'Q, h⟩ := mem_filter.1 he
      obtain ⟨-, ecl, ez, eb⟩ := mem_filter.1 eC
      obtain ⟨-, rV', rR'⟩ := mem_filter.1 (sub r'Q)
      obtain ⟨-, fcl, fz, fb⟩ := mem_filter.1 (fm r' r'Q)
      have ne : r' ≠ r := fun q => rQ (q ▸ r'Q)
      rw [mem_union]
      by_cases same : e = f r'
      · left
        have zz : r.2 = r'.2 := by rw [← ez, same, fz]
        refine mem_image.2 ⟨r'.1, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [zz]; exact mem_sdiff.2 ⟨rV', rR'⟩
        · rw [zz, same]
      right
      have h' : r.1 = r'.1 ∧ ∃ k, M.na e k = M.na (f r') k := by
        by_contra c
        exact h ⟨same, fun q k p => c ⟨q, k, p⟩⟩
      obtain ⟨cl, k, p⟩ := h'
      have kv : k ≠ 2 := by
        intro q
        rw [q, ez, fz] at p
        exact ne (Prod.ext cl.symm p.symm)
      exact mem_biUnion.2 ⟨r', mem_filter.2 ⟨r'Q, cl.symm⟩, mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, kv⟩,
        mem_filter.2 ⟨mem_univ _, ez, p⟩⟩⟩
    have c1 : (bad1.card : ℝ) ≤ B := (show (_ : ℝ) ≤ ((ex (2, r.2)).card : ℝ) by
      exact_mod_cast card_image_le).trans (exn _)
    have percl : ((Q'.filter fun r' => r'.1 = r.1).card : ℝ) ≤ 2 * B := by
      refine le_trans ?_ (exc r.1)
      have : (Q'.filter fun r' => r'.1 = r.1).card ≤ (Vh r.1 \ S.draw.R r.1).card := by
        refine card_le_card_of_injOn (fun r' => ((2 : Fin 3), r'.2)) (fun r' hr' => ?_) fun x hx y hy h => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hr'
          obtain ⟨-, h3, h4⟩ := mem_filter.1 (sub h1)
          rw [h2] at h3 h4
          exact mem_sdiff.2 ⟨h3, h4⟩
        · exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) (Prod.mk.inj h).2
      exact_mod_cast this
    have c2 : (bad2.card : ℝ) ≤ 4 * B := by
      have one : ∀ r' ∈ Q'.filter (fun r' => r'.1 = r.1),
          ((univ.filter fun k : Fin 3 => k ≠ 2).biUnion fun k =>
            univ.filter fun e => M.na e 2 = r.2 ∧ M.na e k = M.na (f r') k).card ≤ 2 := by
        intro r' _
        refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) fun k hk =>
          cell_two M (Ne.symm (mem_filter.1 hk).2) _ _).trans ?_)
        rw [sum_const, smul_eq_mul, mul_one]
        have : (univ.filter fun k : Fin 3 => k ≠ 2).card = 2 := by decide
        exact this.le
      have h := card_biUnion_le.trans (sum_le_sum one)
      rw [sum_const, smul_eq_mul] at h
      have h' : (bad2.card : ℝ) ≤ (Q'.filter fun r' => r'.1 = r.1).card * 2 := by exact_mod_cast h
      linarith
    have d := T.e r.1 r.2 vU
    have d' : pp a M.n * rr a M.n ^ 2 * M.n / 200 ≤ ((C3 r).card : ℝ) := d
    have h := (card_le_card sub').trans (card_union_le _ _)
    have h' : (((C3 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))).card : ℝ)
        ≤ bad1.card + bad2.card := by exact_mod_cast h
    have : (((C3 r).filter fun e => ∃ r' ∈ Q', ¬(e ≠ f r' ∧ (r.1 = r'.1 → ∀ k, M.na e k ≠ M.na (f r') k))).card : ℝ)
        < (C3 r).card := by linarith
    exact_mod_cast this
  -- the classes
  set F1 : ι → Finset M.Cell := fun i => Q1.filter fun e => f1 e = i with hF1
  set F2 : ι → Finset M.Cell := fun i => (Q2.filter fun r => r.1 = i).image f2 with hF2
  set F3 : ι → Finset M.Cell := fun i => (Q3.filter fun r => r.1 = i).image f3 with hF3
  set F0 : ι → Finset M.Cell := fun i => F1 i ∪ F2 i ∪ F3 i with hF0
  have d1 : ∀ i c, c ∈ F1 i → c ∈ Eh ∧ S.cl c = 0 ∧ f1 c = i ∧ ∀ k, S.lab (i, (k, M.na c k)) = 2 := by
    intro i c h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have m := (mem_filter.1 (mem1 c h1)).2
    rw [h2] at m
    refine ⟨h3, h4, h2, fun k => ?_⟩
    fin_cases k
    · exact m.1.1
    · exact m.1.2
    · exact m.2
  have d2 : ∀ i c, c ∈ F2 i → ∃ r ∈ Q2, r.1 = i ∧ f2 r = c ∧ (S.cl c = 1 ∨ S.cl c = 2) ∧ M.na c r.2.1 = r.2.2 ∧
      S.lab (i, (other r.2.1, M.na c (other r.2.1))) = 3 ∧ S.lab (i, (2, M.na c 2)) = 3 := by
    intro i c h
    obtain ⟨r, hr, q⟩ := mem_image.1 h
    obtain ⟨rQ, ri⟩ := mem_filter.1 hr
    obtain ⟨-, m1, m2, m3, m4⟩ := mem_filter.1 (mem2 r rQ)
    rw [q] at m1 m2 m3 m4
    rw [ri] at m3 m4
    have r2 := (mem_filter.1 rQ).2.1
    refine ⟨r, rQ, ri, q, ?_, m2, m3, m4⟩
    rw [m1]
    unfold side
    split_ifs <;> simp
  have d3 : ∀ i c, c ∈ F3 i → ∃ r ∈ Q3, r.1 = i ∧ f3 r = c ∧ S.cl c = 3 ∧ M.na c 2 = r.2 ∧ S.both 4 i c := by
    intro i c h
    obtain ⟨r, hr, q⟩ := mem_image.1 h
    obtain ⟨rQ, ri⟩ := mem_filter.1 hr
    obtain ⟨-, m1, m2, m3⟩ := mem_filter.1 (mem3 r rQ)
    rw [q] at m1 m2 m3
    rw [ri] at m3
    exact ⟨r, rQ, ri, q, m1, m2, m3⟩
  have lowsym : ∀ i z, ((2 : Fin 3), z) ∉ S.draw.R i → S.lab (i, (2, z)) ≠ 2 ∧ S.lab (i, (2, z)) ≠ 3 ∧
      S.lab (i, (2, z)) ≠ 4 ∧ S.lab (i, (2, z)) ≠ 5 := by
    intro i z h
    have : ¬2 ≤ S.lab (i, (2, z)) := fun q => h ((inR _ _).2 q)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro q <;> rw [q] at this <;> exact this (by decide)
  have low : ∀ i v, v ∉ S.draw.R i → S.lab (i, v) ≠ 2 ∧ S.lab (i, v) ≠ 3 ∧ S.lab (i, v) ≠ 4 ∧ S.lab (i, v) ≠ 5 := by
    intro i v h
    have : ¬2 ≤ S.lab (i, v) := fun q => h ((inR _ _).2 q)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro q <;> rw [q] at this <;> exact this (by decide)
  -- the labels of the names of a cell of the second and of the third step
  have l2 : ∀ i c, c ∈ F2 i → ∀ k, S.lab (i, (k, M.na c k)) ≠ 2 ∧ S.lab (i, (k, M.na c k)) ≠ 4 ∧
      S.lab (i, (k, M.na c k)) ≠ 5 ∧ (k = 2 → S.lab (i, (k, M.na c k)) = 3) := by
    intro i c h k
    obtain ⟨r, rQ, ri, -, -, ev, eo, ec⟩ := d2 i c h
    obtain ⟨-, r2, -, rR⟩ := mem_filter.1 rQ
    have three : S.lab (i, (k, M.na c k)) = 3 → S.lab (i, (k, M.na c k)) ≠ 2 ∧ S.lab (i, (k, M.na c k)) ≠ 4 ∧
        S.lab (i, (k, M.na c k)) ≠ 5 ∧ (k = 2 → S.lab (i, (k, M.na c k)) = 3) := fun q =>
      ⟨by rw [q]; decide, by rw [q]; decide, by rw [q]; decide, fun _ => q⟩
    by_cases k2 : k = 2
    · subst k2; exact three ec
    by_cases kv : k = r.2.1
    · have nm : ((k, M.na c k) : M.Nam) = r.2 := by rw [kv, ev]
      have h := low i r.2 (ri ▸ rR)
      rw [nm]
      exact ⟨h.1, h.2.2.1, h.2.2.2, fun q => absurd q k2⟩
    · have o := oth _ _ r2 k2 kv
      exact three (o ▸ eo)
  have l3 : ∀ i c, c ∈ F3 i → (∀ k, k ≠ 2 → S.lab (i, (k, M.na c k)) = 4) ∧
      (S.lab (i, (2, M.na c 2)) ≠ 2 ∧ S.lab (i, (2, M.na c 2)) ≠ 3 ∧ S.lab (i, (2, M.na c 2)) ≠ 4 ∧
        S.lab (i, (2, M.na c 2)) ≠ 5) := by
    intro i c h
    obtain ⟨r, rQ, ri, -, -, ez, eb⟩ := d3 i c h
    obtain ⟨-, -, rR⟩ := mem_filter.1 rQ
    refine ⟨fun k hk => ?_, ?_⟩
    · fin_cases k
      · exact eb.1
      · exact eb.2
      · exact absurd rfl hk
    · rw [ez]; exact lowsym i r.2 (ri ▸ rR)
  have cross12 : ∀ i c c', c ∈ F1 i → c' ∈ F2 i → ∀ k, M.na c k ≠ M.na c' k := by
    intro i c c' h h' k p
    have a := (d1 i c h).2.2.2 k
    rw [p] at a
    exact (l2 i c' h' k).1 a
  have cross13 : ∀ i c c', c ∈ F1 i → c' ∈ F3 i → ∀ k, M.na c k ≠ M.na c' k := by
    intro i c c' h h' k p
    have a := (d1 i c h).2.2.2 k
    rw [p] at a
    by_cases k2 : k = 2
    · subst k2; exact (l3 i c' h').2.1 a
    · rw [(l3 i c' h').1 k k2] at a; exact absurd a (by decide)
  have cross23 : ∀ i c c', c ∈ F2 i → c' ∈ F3 i → ∀ k, M.na c k ≠ M.na c' k := by
    intro i c c' h h' k p
    by_cases k2 : k = 2
    · subst k2
      have a := (l2 i c h 2).2.2.2 rfl
      rw [p] at a
      exact (l3 i c' h').2.2.1 a
    · have a := (l3 i c' h').1 k k2
      rw [← p] at a
      exact (l2 i c h k).2.1 a
  have apart : ∀ i, ∀ c ∈ F0 i, ∀ c' ∈ F0 i, ∀ k, M.na c k = M.na c' k → c = c' := by
    intro i c hc c' hc' k p
    simp only [hF0, mem_union] at hc hc'
    rcases hc with (h | h) | h <;> rcases hc' with (h' | h') | h'
    · by_contra ne
      obtain ⟨a1, -⟩ := mem_filter.1 h
      obtain ⟨b1, -⟩ := mem_filter.1 h'
      exact ok1 c a1 c' b1 ne ((d1 i c h).2.2.1.trans (d1 i c' h').2.2.1.symm) k p
    · exact absurd p (cross12 i c c' h h' k)
    · exact absurd p (cross13 i c c' h h' k)
    · exact absurd p.symm (cross12 i c' c h' h k)
    · obtain ⟨r, hr, q⟩ := mem_image.1 h
      obtain ⟨r', hr', q'⟩ := mem_image.1 h'
      obtain ⟨rQ, ri⟩ := mem_filter.1 hr
      obtain ⟨rQ', ri'⟩ := mem_filter.1 hr'
      by_cases e : r = r'
      · rw [← q, ← q', e]
      exact absurd (q ▸ q' ▸ p) ((ok2 r rQ r' rQ' e).2 (ri.trans ri'.symm) k)
    · exact absurd p (cross23 i c c' h h' k)
    · exact absurd p.symm (cross13 i c' c h' h k)
    · exact absurd p.symm (cross23 i c' c h' h k)
    · obtain ⟨r, hr, q⟩ := mem_image.1 h
      obtain ⟨r', hr', q'⟩ := mem_image.1 h'
      obtain ⟨rQ, ri⟩ := mem_filter.1 hr
      obtain ⟨rQ', ri'⟩ := mem_filter.1 hr'
      by_cases e : r = r'
      · rw [← q, ← q', e]
      exact absurd (q ▸ q' ▸ p) ((ok3 r rQ r' rQ' e).2 (ri.trans ri'.symm) k)
  have matching : ∀ i, M.Matching (F0 i) := by
    intro i v
    unfold Model.deg
    refine card_le_one.2 fun c hc c' hc' => ?_
    obtain ⟨a1, a2⟩ := mem_filter.1 hc
    obtain ⟨b1, b2⟩ := mem_filter.1 hc'
    exact apart i c a1 c' b1 v.1 (a2.trans b2.symm)
  have inV : ∀ i, ∀ c ∈ F0 i, ∀ k, (k, M.na c k) ∈ Vh i := by
    intro i c hc k
    have ofR : 2 ≤ S.lab (i, (k, M.na c k)) → (k, M.na c k) ∈ Vh i := fun q => (rest.names i).1 ((inR _ _).2 q)
    simp only [hF0, mem_union] at hc
    rcases hc with (h | h) | h
    · exact ofR (by rw [(d1 i c h).2.2.2 k])
    · obtain ⟨r, rQ, ri, -, -, ev, eo, ec⟩ := d2 i c h
      obtain ⟨-, r2, rV, -⟩ := mem_filter.1 rQ
      by_cases k2 : k = 2
      · subst k2; exact ofR (by rw [ec]; decide)
      by_cases kv : k = r.2.1
      · have nm : ((k, M.na c k) : M.Nam) = r.2 := by rw [kv, ev]
        rw [nm, ← ri]; exact rV
      · have o := oth _ _ r2 k2 kv
        exact ofR (by rw [o, eo]; decide)
    · by_cases k2 : k = 2
      · subst k2
        obtain ⟨r, rQ, ri, -, -, ez, -⟩ := d3 i c h
        rw [ez, ← ri]
        exact (mem_filter.1 rQ).2.1
      · exact ofR (by rw [(l3 i c h).1 k k2]; decide)
  have clv : ∀ i, ∀ c ∈ F0 i, c ∈ Eh ∧ S.cl c ≠ 4 := by
    intro i c hc
    have res : S.cl c ≠ 0 → c ∈ Eh := fun q => rest.cells.1 (show c ∈ univ.filter fun c => S.cl c ≠ 0 from
      mem_filter.2 ⟨mem_univ _, q⟩)
    simp only [hF0, mem_union] at hc
    rcases hc with (h | h) | h
    · exact ⟨(d1 i c h).1, by rw [(d1 i c h).2.1]; decide⟩
    · obtain ⟨r, -, -, -, q, -⟩ := d2 i c h
      rcases q with q | q <;> exact ⟨res (by rw [q]; decide), by rw [q]; decide⟩
    · obtain ⟨r, -, -, -, q, -⟩ := d3 i c h
      exact ⟨res (by rw [q]; decide), by rw [q]; decide⟩
  refine ⟨F0, fun i c hc => (clv i c hc).1, fun i j ij => ?_, matching, fun c hc cl => ?_,
    fun i c hc => (clv i c hc).2, fun i v hv => ?_, fun i v hv hR => ?_, fun i c hc => ?_, fun i x hx => ?_⟩
  · refine disjoint_left.2 fun c hi hj => ?_
    simp only [hF0, mem_union] at hi hj
    rcases hi with (h | h) | h <;> rcases hj with (h' | h') | h'
    · exact ij ((d1 i c h).2.2.1.symm.trans (d1 j c h').2.2.1)
    · obtain ⟨r, -, -, -, q, -⟩ := d2 j c h'
      rw [(d1 i c h).2.1] at q
      exact absurd q (by decide)
    · obtain ⟨r, -, -, -, q, -⟩ := d3 j c h'
      rw [(d1 i c h).2.1] at q
      exact absurd q (by decide)
    · obtain ⟨r, -, -, -, q, -⟩ := d2 i c h
      rw [(d1 j c h').2.1] at q
      exact absurd q (by decide)
    · obtain ⟨r, hr, q⟩ := mem_image.1 h
      obtain ⟨r', hr', q'⟩ := mem_image.1 h'
      obtain ⟨rQ, ri⟩ := mem_filter.1 hr
      obtain ⟨rQ', ri'⟩ := mem_filter.1 hr'
      have ne : r ≠ r' := fun e => ij (ri.symm.trans ((congrArg Prod.fst e).trans ri'))
      exact (ok2 r rQ r' rQ' ne).1 (q.trans q'.symm)
    · obtain ⟨r, -, -, -, q, -⟩ := d2 i c h
      obtain ⟨r', -, -, -, q', -⟩ := d3 j c h'
      rcases q with q | q <;> rw [q] at q' <;> exact absurd q' (by decide)
    · obtain ⟨r, -, -, -, q, -⟩ := d3 i c h
      rw [(d1 j c h').2.1] at q
      exact absurd q (by decide)
    · obtain ⟨r, -, -, -, q, -⟩ := d3 i c h
      obtain ⟨r', -, -, -, q', -⟩ := d2 j c h'
      rcases q' with q' | q' <;> rw [q] at q' <;> exact absurd q' (by decide)
    · obtain ⟨r, hr, q⟩ := mem_image.1 h
      obtain ⟨r', hr', q'⟩ := mem_image.1 h'
      obtain ⟨rQ, ri⟩ := mem_filter.1 hr
      obtain ⟨rQ', ri'⟩ := mem_filter.1 hr'
      have ne : r ≠ r' := fun e => ij (ri.symm.trans ((congrArg Prod.fst e).trans ri'))
      exact (ok3 r rQ r' rQ' ne).1 (q.trans q'.symm)
  · have q : c ∈ Q1 := mem_filter.2 ⟨hc, cl⟩
    refine ⟨f1 c, ?_⟩
    simp only [hF0, mem_union]
    exact Or.inl (Or.inl (mem_filter.2 ⟨q, rfl⟩))
  · unfold Model.deg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc p
    apply hv
    have := inV i c hc v.1
    rwa [p] at this
  · refine le_antisymm (matching i v) (card_pos.2 ?_)
    obtain ⟨k, x⟩ := v
    by_cases k2 : k = 2
    · subst k2
      have q : (i, x) ∈ Q3 := mem_filter.2 ⟨mem_univ _, hv, hR⟩
      have m := (mem_filter.1 (mem3 _ q)).2
      refine ⟨f3 (i, x), mem_filter.2 ⟨?_, m.2.1⟩⟩
      simp only [hF0, mem_union]
      exact Or.inr (mem_image.2 ⟨(i, x), mem_filter.2 ⟨q, rfl⟩, rfl⟩)
    · have q : (i, (k, x)) ∈ Q2 := mem_filter.2 ⟨mem_univ _, k2, hv, hR⟩
      have m := (mem_filter.1 (mem2 _ q)).2
      refine ⟨f2 (i, (k, x)), mem_filter.2 ⟨?_, m.2.1⟩⟩
      simp only [hF0, mem_union]
      exact Or.inl (Or.inr (mem_image.2 ⟨(i, (k, x)), mem_filter.2 ⟨q, rfl⟩, rfl⟩))
  · have v : ∀ k : Fin 3, k ≠ 2 → S.lab (i, (k, M.na c k)) ≠ 5 := by
      intro k k2
      simp only [hF0, mem_union] at hc
      rcases hc with (h | h) | h
      · rw [(d1 i c h).2.2.2 k]; decide
      · exact (l2 i c h k).2.2.1
      · rw [(l3 i c h).1 k k2]; decide
    exact ⟨v 0 (by decide), v 1 (by decide)⟩
  · unfold Model.deg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc p
    have p : M.na c 2 = x := p
    have h5 : S.lab (i, (2, M.na c 2)) = 5 := by rw [p]; exact hx
    simp only [hF0, mem_union] at hc
    rcases hc with (h | h) | h
    · rw [(d1 i c h).2.2.2 2] at h5; exact absurd h5 (by decide)
    · exact (l2 i c h 2).2.2.1 h5
    · exact (l3 i c h).2.2.2.2 h5

end Groups.ClosingProof
