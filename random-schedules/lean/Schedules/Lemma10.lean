module

public import Schedules.PairBound

/-!
# Lemma 10: `Var (V* | F_t) ≤ C N^2 R` under `Reg(t)`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

/-- Number of 4-tuples with at least `m` coordinates' image in a set of at most 4 points. -/
theorem card_close_le {S : Finset (Fin N)} (hS : S.card ≤ 4) {m : ℕ} (hm : m ≤ 4) :
    (univ.filter fun w : Fin 4 → Fin N => m ≤ (univ.image w ∩ S).card).card ≤ 1536 * N ^ (4 - m) := by
  have sub : (univ.filter fun w : Fin 4 → Fin N => m ≤ (univ.image w ∩ S).card) ⊆
      (univ.powersetCard m).biUnion fun P => Fintype.piFinset fun i => if i ∈ P then S else univ := by
    intro w hw
    have h := (mem_filter.1 hw).2
    have le : (univ.image w ∩ S).card ≤ (univ.filter fun i => w i ∈ S).card := by
      refine le_trans (card_le_card fun x hx => ?_) (card_image_le (f := w))
      obtain ⟨a, b⟩ := mem_inter.1 hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 a
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, b⟩)
    obtain ⟨P, hP, cP⟩ := exists_subset_card_eq (h.trans le)
    refine mem_biUnion.2 ⟨P, mem_powersetCard.2 ⟨subset_univ _, cP⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with q
    · exact (mem_filter.1 (hP q)).2
    · exact mem_univ _
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have each : ∀ P ∈ (univ : Finset (Fin 4)).powersetCard m,
      (Fintype.piFinset fun i => if i ∈ P then S else univ).card ≤ 256 * N ^ (4 - m) := by
    intro P hP
    have cP := (mem_powersetCard.1 hP).2
    have e : ∀ i, (if i ∈ P then S else univ).card = if i ∈ P then S.card else N := fun i => by
      split_ifs <;> simp
    rw [Fintype.card_piFinset]
    simp only [e]
    rw [prod_ite, prod_const, prod_const, filter_univ_mem]
    have c : (univ.filter fun i => i ∉ P).card = 4 - m := by
      rw [filter_not, filter_univ_mem, card_univ_diff, Fintype.card_fin, cP]
    rw [c, cP]
    refine Nat.mul_le_mul_right _ ?_
    exact (Nat.pow_le_pow_left hS m).trans (Nat.pow_le_pow_right (by norm_num) hm)
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have : Nat.choose 4 m ≤ 6 := by
    interval_cases m <;> decide
  calc Nat.choose 4 m * (256 * N ^ (4 - m)) ≤ 6 * (256 * N ^ (4 - m)) := Nat.mul_le_mul_right _ this
    _ = 1536 * N ^ (4 - m) := by ring

theorem chi_eq_one {x a y b : Fin N} (h : chi G x a y b ≠ 0) :
    chi G x a y b = 1 ∧ G.Adj x y ∧ G.Adj a b ∧ Apart2 (nrm x y) (nrm a b) := by
  have fm1 : ∀ u v : Fin N, fm G u v ≠ 0 → fm G u v = 1 ∧ ¬G.Adj u v ∧ u ≠ v := by
    intro u v q
    rw [fm_apply] at q ⊢
    split_ifs with m
    · have := mem_fN.1 m
      exact ⟨rfl, this.2, this.1.symm⟩
    · rw [if_neg m] at q; exact absurd rfl q
  unfold chi gi at h ⊢
  by_cases c1 : G.Adj x y
  swap
  · rw [if_neg c1] at h; simp at h
  by_cases c2 : G.Adj a b
  swap
  · rw [if_neg c2] at h; simp at h
  rw [if_pos c1, if_pos c2, mul_one, mul_one] at h ⊢
  obtain ⟨f1, n1, ne1⟩ := fm1 x a (left_ne_zero_of_mul h)
  obtain ⟨f2, n2, ne2⟩ := fm1 y b (right_ne_zero_of_mul h)
  have xb : x ≠ b := by
    rintro rfl
    exact n1 c2.symm
  have ya : y ≠ a := by
    rintro rfl
    exact n1 c1
  refine ⟨by rw [f1, f2, one_mul], c1, c2, ?_⟩
  unfold nrm Apart2
  split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem chi_swap (x a y b : Fin N) : chi G a x b y = chi G x a y b := by
  unfold chi
  rw [fm_symm a x, fm_symm b y]
  ring

theorem verts_nrm (x y : Fin N) : verts (nrm x y) = {x, y} := by
  unfold verts nrm
  split_ifs
  · rfl
  · exact pair_comm _ _

/-- The second moment of the quadratic part. -/
theorem ex_quad_sq_le {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (R1 : 1 ≤ R)
    (RN : R ≤ N) :
    ex G (fun σ => (∑ w : Fin 4 → Fin N, chi G (w 0) (w 1) (w 2) (w 3) *
        (me ((N : ℝ) - 1 - t) (nrm (w 0) (w 2)) σ * me ((N : ℝ) - 1 - t) (nrm (w 1) (w 3)) σ)) ^ 2) ≤
      40000000000000 * (N : ℝ) ^ 2 * R := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have R0 : 0 ≤ R := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  set c : (Fin 4 → Fin N) → ℝ := fun w => chi G (w 0) (w 1) (w 2) (w 3) with hc
  set Y : (Fin 4 → Fin N) → Perm (Fin N) → ℝ := fun w σ =>
    me j (nrm (w 0) (w 2)) σ * me j (nrm (w 1) (w 3)) σ with hY
  set S := univ.filter fun w => c w ≠ 0 with hS
  have c1 : ∀ w ∈ S, c w = 1 := fun w hw => (chi_eq_one (mem_filter.1 hw).2).1
  have supp : ∀ σ : Perm (Fin N), ∑ w, c w * Y w σ = ∑ w ∈ S, Y w σ := by
    intro σ
    rw [hS, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with q
    · rw [c1 w (mem_filter.2 ⟨mem_univ _, q⟩), one_mul]
    · rw [not_not.1 q, zero_mul]
  have expand : ex G (fun σ => (∑ w, c w * Y w σ) ^ 2) = ∑ w ∈ S, ∑ w' ∈ S, ex G (fun σ => Y w σ * Y w' σ) := by
    rw [ex_congr (g := fun σ => ∑ w ∈ S, ∑ w' ∈ S, Y w σ * Y w' σ) (fun σ _ => by rw [supp, sq, sum_mul_sum]), ex_sum]
    exact sum_congr rfl fun w _ => ex_sum _ _
  set V : (Fin 4 → Fin N) → Finset (Fin N) := fun w => univ.image w with hV
  have Vv : ∀ w : Fin 4 → Fin N, verts (nrm (w 0) (w 2)) ∪ verts (nrm (w 1) (w 3)) = V w := by
    intro w
    rw [verts_nrm, verts_nrm]
    have : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simp only [hV, this, image_insert, image_singleton]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have V4 : ∀ w, (V w).card ≤ 4 := fun w => card_image_le.trans (by simp)
  have each : ∀ w ∈ S, ∀ w' ∈ S, ex G (fun σ => Y w σ * Y w' σ) ≤ pb N R (V w ∩ V w').card := by
    intro w hw w' hw'
    obtain ⟨-, a1, a2, ap⟩ := chi_eq_one (mem_filter.1 hw).2
    obtain ⟨-, b1, b2, bp⟩ := chi_eq_one (mem_filter.1 hw').2
    have r := abs_ex_two_pairs_le h s hev hR R0 RN (nrm_mem a1) (nrm_mem a2) (nrm_mem b1) (nrm_mem b2) ap bp
    rw [Vv, Vv, ← hj] at r
    refine le_trans (le_abs_self _) (le_of_eq_of_le ?_ r)
    congr 1
    exact ex_congr fun σ _ => by simp only [hY]; ring
  set c1' : ℝ := 10 ^ 16 / (N : ℝ) ^ 5 with hc1
  set c2' : ℝ := 10 ^ 16 / (N : ℝ) ^ 4 with hc2
  set c3' : ℝ := 10 ^ 13 / (N : ℝ) ^ 3 with hc3
  set c4' : ℝ := 10 ^ 13 / (N : ℝ) ^ 2 with hc4
  set base : ℝ := 10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 with hbase
  have base0 : 0 ≤ base := div_nonneg (by positivity) (by positivity)
  have level : ∀ (w : Fin 4 → Fin N) (m : ℕ), m ≤ 4 → ∀ x : ℝ, 0 ≤ x →
      ∑ w' ∈ S, (if m ≤ (V w ∩ V w').card then x else 0) ≤ 1536 * (N : ℝ) ^ (4 - m) * x := by
    intro w m hm x hx
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => by split_ifs <;> [exact hx; rfl]) ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx
    have r := card_close_le (V4 w) hm
    have e : (univ.filter fun w' => m ≤ (V w ∩ V w').card) =
        univ.filter fun w' : Fin 4 → Fin N => m ≤ (univ.image w' ∩ V w).card :=
      filter_congr fun w' _ => by rw [inter_comm]
    rw [e]
    exact_mod_cast r
  have row : ∀ w ∈ S, ∑ w' ∈ S, ex G (fun σ => Y w σ * Y w' σ) ≤
      (S.card : ℝ) * base + (1536 * (N : ℝ) ^ 3 * c1' + 1536 * (N : ℝ) ^ 2 * c2' + 1536 * (N : ℝ) ^ 1 * c3' +
        1536 * (N : ℝ) ^ 0 * c4') := by
    intro w hw
    refine (sum_le_sum (each w hw)).trans ?_
    unfold pb
    simp only [sum_add_distrib, ← hbase, ← hc1, ← hc2, ← hc3, ← hc4]
    rw [sum_const, nsmul_eq_mul]
    have l1 := level w 1 (by norm_num) c1' (by positivity)
    have l2 := level w 2 (by norm_num) c2' (by positivity)
    have l3 := level w 3 (by norm_num) c3' (by positivity)
    have l4 := level w 4 le_rfl c4' (by positivity)
    simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
      show 4 - 4 = 0 from rfl] at l1 l2 l3 l4
    linarith
  have Sc : (S.card : ℝ) ≤ (N : ℝ) ^ 4 / 1000000 := by
    have a : (S.card : ℝ) = ∑ w ∈ S, c w := by
      rw [sum_congr rfl c1, sum_const, nsmul_eq_mul, mul_one]
    have b : ∑ w ∈ S, c w ≤ ∑ w : Fin 4 → Fin N, fm G (w 0) (w 1) * fm G (w 2) (w 3) := by
      refine le_trans (sum_le_sum fun w _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ =>
        mul_nonneg (fm_nonneg _ _) (fm_nonneg _ _))
      have f0 := mul_nonneg (fm_nonneg (G := G) (w 0) (w 1)) (fm_nonneg (G := G) (w 2) (w 3))
      show fm G (w 0) (w 1) * fm G (w 2) (w 3) * gi G (w 0) (w 2) * gi G (w 1) (w 3) ≤ _
      exact (mul_le_of_le_one_right (mul_nonneg f0 (gi_nonneg _ _)) (gi_le_one _ _)).trans
        (mul_le_of_le_one_right f0 (gi_le_one _ _))
    have d : ∑ w : Fin 4 → Fin N, fm G (w 0) (w 1) * fm G (w 2) (w 3) = ((N : ℝ) * t) * (N * t) := by
      have one : ∑ p : Fin 2 → Fin N, fm G (p 0) (p 1) = (N : ℝ) * t := by
        rw [← (finTwoArrowEquiv (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
        simp [sum_fm h]
      rw [← one, sum_mul_sum, ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.appendEquiv 2 2) _ _ fun p => ?_).symm
      simp [Fin.appendEquiv, Fin.append, Fin.addCases]
    rw [a]
    refine b.trans (d.le.trans ?_)
    have m := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ N / 1000 by linarith) hN0.le
    have := mul_le_mul m m (by positivity) (by positivity)
    refine this.trans (le_of_eq (by ring))
  have S0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rw [expand]
  refine (sum_le_card_nsmul _ _ _ row).trans ?_
  rw [nsmul_eq_mul]
  set K := 1536 * (N : ℝ) ^ 3 * c1' + 1536 * (N : ℝ) ^ 2 * c2' + 1536 * (N : ℝ) ^ 1 * c3' +
    1536 * (N : ℝ) ^ 0 * c4' with hK
  have Kv : K = (2 * 1536 * 10 ^ 16 + 2 * 1536 * 10 ^ 13) / (N : ℝ) ^ 2 := by
    rw [hK, hc1, hc2, hc3, hc4]; field_simp; ring
  have K0 : 0 ≤ K := by rw [Kv]; positivity
  have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Sc base0) S0
  have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Sc base0) (show (0 : ℝ) ≤ (N : ℝ) ^ 4 / 1000000 by
    positivity)
  have a3 := mul_le_mul_of_nonneg_right Sc K0
  have e1 : (N : ℝ) ^ 4 / 1000000 * base * ((N : ℝ) ^ 4 / 1000000) = 10 ^ 7 * (R + 1) * (N : ℝ) ^ 2 := by
    rw [hbase]; field_simp; ring
  have e2 : (N : ℝ) ^ 4 / 1000000 * K = (3072 * 10 ^ 10 + 3072 * 10 ^ 7) * (N : ℝ) ^ 2 := by
    rw [Kv]; field_simp; ring
  have N2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * R := le_mul_of_one_le_right (sq_nonneg _) R1
  have z : 0 ≤ (N : ℝ) ^ 2 * R := by positivity
  rw [mul_add]
  have t1 : (S.card : ℝ) * (S.card * base) ≤ 10 ^ 7 * (R + 1) * (N : ℝ) ^ 2 := by
    refine a1.trans (le_trans ?_ e1.le)
    rw [mul_comm (S.card : ℝ)]
    exact mul_le_mul_of_nonneg_left Sc (mul_nonneg (by positivity) base0)
  have t2 := a3.trans e2.le
  linarith

/-- **Lemma 10.** -/
theorem lemma10 {R : ℝ} (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hR : Reg G N t R) (R1 : 1 ≤ R)
    (RN : R ≤ N) : ex G (fun σ => (Ust G σ - ex G (Ust G)) ^ 2) ≤ 100000000000000 * (N : ℝ) ^ 2 * R := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have R0 : 0 ≤ R := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have ne : (pm G univ).Nonempty := host_nonempty (m := 0) h s hev (by simp [h.card]) (by simp)
  set w2 : Fin N → Fin N → ℝ := fun x y => ∑ a, ∑ b, chi G x a y b with hw2
  set Lin : Perm (Fin N) → ℝ := fun σ => ∑ x, w2 x (σ x) with hLin
  set Q : Perm (Fin N) → ℝ := fun σ => ∑ w : Fin 4 → Fin N, chi G (w 0) (w 1) (w 2) (w 3) *
    (me j (nrm (w 0) (w 2)) σ * me j (nrm (w 1) (w 3)) σ) with hQ
  set T := ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b with hT
  -- four indices as a function on `Fin 4`
  have four : ∀ f : Fin N → Fin N → Fin N → Fin N → ℝ,
      ∑ w : Fin 4 → Fin N, f (w 0) (w 1) (w 2) (w 3) = ∑ x, ∑ a, ∑ y, ∑ b, f x a y b := by
    intro f
    rw [← (Fin.consEquiv fun _ : Fin 4 => Fin N).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 3 => Fin N).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 2 => Fin N).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 1 => Fin N).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_unique]
    rfl
  have decomp : ∀ σ ∈ pm G univ, Ust G σ = 2 / j * Lin σ - T / j ^ 2 + Q σ := by
    intro σ hσ
    obtain ⟨inv, -, adj⟩ := mem_pm.1 hσ
    have U : Ust G σ = ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b *
        ((if σ x = y then 1 else 0) * (if σ a = b then 1 else 0)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
      rw [sum_eq_single (σ x), sum_eq_single (σ a)]
      · unfold chi gi
        rw [if_pos (adj x (mem_univ _)), if_pos (adj a (mem_univ _)), if_pos rfl, if_pos rfl]; ring
      · intro b _ q
        rw [if_neg (Ne.symm q)]; ring
      · simp
      · intro y _ q
        refine sum_eq_zero fun b _ => ?_
        rw [if_neg (Ne.symm q)]; ring
      · simp
    have me_eq : ∀ x y : Fin N, me j (nrm x y) σ = (if σ x = y then 1 else 0) - 1 / j := by
      intro x y
      unfold me
      rw [if_congr (nrm_holds inv x y) rfl rfl]
    have Qe : Q σ = ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b *
        (((if σ x = y then 1 else 0) - 1 / j) * ((if σ a = b then 1 else 0) - 1 / j)) := by
      simp only [hQ, me_eq]
      exact four fun x a y b => chi G x a y b *
        (((if σ x = y then 1 else 0) - 1 / j) * ((if σ a = b then 1 else 0) - 1 / j))
    have L1 : ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b * (if σ x = y then 1 else 0) = Lin σ := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      rw [sum_eq_single (σ x)]
      · simp [hw2]
      · intro y _ q
        exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [if_neg (Ne.symm q), mul_zero]
      · simp
    have L2 : ∑ x, ∑ a, ∑ y, ∑ b, chi G x a y b * (if σ a = b then 1 else 0) = Lin σ := by
      rw [← L1, sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
      rw [chi_swap]
    have e : ∀ x a y b : Fin N, chi G x a y b * ((if σ x = y then (1 : ℝ) else 0) * (if σ a = b then 1 else 0)) =
        chi G x a y b * (((if σ x = y then 1 else 0) - 1 / j) * ((if σ a = b then 1 else 0) - 1 / j)) +
          (1 / j) * (chi G x a y b * (if σ x = y then 1 else 0)) +
          (1 / j) * (chi G x a y b * (if σ a = b then 1 else 0)) - (1 / j ^ 2) * chi G x a y b := by
      intro x a y b; ring
    rw [U, Qe]
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [L1, L2, ← hT]; ring
  -- variance of the linear part
  have VL : ex G (fun σ => (Lin σ - ex G Lin) ^ 2) ≤ 20000000 * N * (2 * ((t + 1) * R)) ^ 2 := by
    refine ex_var_linear_le h s hev w2 (2 * ((t : ℝ) ^ 2 - (t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N)) _ fun x y a => ?_
    have val : ∀ x y : Fin N, G.Adj x y → |w2 x y - ((t : ℝ) ^ 2 - (t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N)| ≤
        (t + 1) * R := by
      intro x y a
      have inner : ∀ u : Fin N, ∑ b, fm G y b * gi G u b = (t : ℝ) - fm G y u - (fm G * fm G) u y := by
        intro u
        have e : ∀ b, fm G y b * gi G u b = fm G y b - (1 : Mat N) u b * fm G y b - fm G u b * fm G b y := by
          intro b
          have : gi G u b = 1 - (1 : Mat N) u b - fm G u b := by
            unfold gi; rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]; rfl
          rw [this, fm_symm b y]; ring
        have d : ∑ b, (1 : Mat N) u b * fm G y b = fm G y u := by
          simp [Matrix.one_apply]
        simp only [e, sum_sub_distrib]
        rw [sum_fm h, d, ← Matrix.mul_apply]
      have ev : w2 x y = (t : ℝ) ^ 2 - (fm G * fm G) x y - (fm G * fm G * fm G) x y := by
        have step : ∀ u, ∑ b, chi G x u y b = fm G x u * ((t : ℝ) - fm G y u - (fm G * fm G) u y) := by
          intro u
          rw [← inner u, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          unfold chi
          rw [show gi G x y = 1 from if_pos a]; ring
        simp only [hw2, step, mul_sub]
        rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_fm h, ← cube_apply]
        have : ∑ u, fm G x u * fm G y u = (fm G * fm G) x y := by
          rw [Matrix.mul_apply]; exact sum_congr rfl fun u _ => by rw [fm_symm y u]
        rw [this]; ring
      have c1 := abs_cod_sub hR a.ne
      have c2 := abs_cube_sub h hR a
      rw [ev]
      have e : (t : ℝ) ^ 2 - (fm G * fm G) x y - (fm G * fm G * fm G) x y -
          ((t : ℝ) ^ 2 - (t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N) =
          -(((fm G * fm G) x y - (t : ℝ) ^ 2 / N) + ((fm G * fm G * fm G) x y - (t : ℝ) ^ 3 / N)) := by ring
      rw [e, abs_neg, show ((t : ℝ) + 1) * R = R + t * R by ring]
      exact (abs_add_le _ _).trans (add_le_add c1 c2)
    have e : w2 x y + w2 y x - 2 * ((t : ℝ) ^ 2 - (t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N) =
        (w2 x y - ((t : ℝ) ^ 2 - (t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N)) +
        (w2 y x - ((t : ℝ) ^ 2 - (t : ℝ) ^ 2 / N - (t : ℝ) ^ 3 / N)) := by ring
    rw [e, two_mul (((t : ℝ) + 1) * R)]
    exact (abs_add_le _ _).trans (add_le_add (val x y a) (val y x a.symm))
  have EQ := ex_quad_sq_le h s hev hR R1 RN
  rw [← hj] at EQ
  change ex G (fun σ => Q σ ^ 2) ≤ _ at EQ
  refine (ex_var_le ne (Ust G) (2 / j * ex G Lin - T / j ^ 2)).trans ?_
  have split : ∀ σ ∈ pm G univ, (Ust G σ - (2 / j * ex G Lin - T / j ^ 2)) ^ 2 ≤
      8 / j ^ 2 * (Lin σ - ex G Lin) ^ 2 + 2 * Q σ ^ 2 := by
    intro σ hσ
    have e : Ust G σ - (2 / j * ex G Lin - T / j ^ 2) = 2 / j * (Lin σ - ex G Lin) + Q σ := by
      rw [decomp σ hσ]; ring
    have e2 : 8 / j ^ 2 * (Lin σ - ex G Lin) ^ 2 = 2 * (2 / j * (Lin σ - ex G Lin)) ^ 2 := by ring
    rw [e, e2]
    nlinarith [sq_nonneg (2 / j * (Lin σ - ex G Lin) - Q σ)]
  refine (ex_mono split).trans ?_
  rw [ex_add, ex_const_mul, ex_const_mul]
  have lin : 8 / j ^ 2 * ex G (fun σ => (Lin σ - ex G Lin) ^ 2) ≤ 1000 * (N : ℝ) ^ 2 * R := by
    refine (mul_le_mul_of_nonneg_left VL (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos j0 2)]
    have t1 : (t : ℝ) + 1 ≤ 1001 / 1000000 * N := by linarith
    have a := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ t + 1) t1 2
    have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
    have c : R ^ 2 ≤ N * R := by rw [sq]; exact mul_le_mul_of_nonneg_right RN R0
    have m := mul_le_mul a c (sq_nonneg _) (sq_nonneg _)
    have m' := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 640000000 * N by positivity)
    have b' := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1000 * (N : ℝ) ^ 2 * R by positivity)
    have z : 0 ≤ (N : ℝ) ^ 4 * R := by positivity
    nlinarith
  have z : 0 ≤ (N : ℝ) ^ 2 * R := by positivity
  linarith

end Schedules
