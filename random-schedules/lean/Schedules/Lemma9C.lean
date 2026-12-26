module

public import Schedules.Lemma10
public import Schedules.Lemma9B

/-!
# Lemma 9: variance and mean of `Y(τ, σ)`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N t : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

/-- `τ` is a matching of the complement of `G`. -/
structure Used (G : SimpleGraph (Fin N)) (τ : Perm (Fin N)) : Prop where
  inv : ∀ x, τ (τ x) = x
  ne : ∀ x, τ x ≠ x
  nadj : ∀ x, ¬G.Adj x (τ x)

theorem used_of_sched {h : List (Perm (Fin N))} (hh : Sched h) {i : ℕ} (hi : i < h.length) :
    Used (hostGraph h) (rnd h i) := by
  have M := rnd_matching hh hi
  exact ⟨M.2, M.1, fun x a => (a.2 _ (rnd_mem hi)).1 rfl⟩

/-- The pairs `(x, y)` with both `xy` and `τx τy` edges. -/
noncomputable def cY (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : Perm (Fin N)) (x y : Fin N) : ℝ :=
  gi G x y * gi G (τ x) (τ y)

theorem cY_cases (τ : Perm (Fin N)) (x y : Fin N) : cY G τ x y = 0 ∨
    cY G τ x y = 1 ∧ G.Adj x y ∧ G.Adj (τ x) (τ y) := by
  unfold cY gi
  by_cases a : G.Adj x y <;> by_cases b : G.Adj (τ x) (τ y) <;> simp [a, b]

theorem cY_tau {τ : Perm (Fin N)} (u : Used G τ) (x y : Fin N) : cY G τ (τ x) (τ y) = cY G τ x y := by
  unfold cY
  rw [u.inv, u.inv, mul_comm]

theorem cY_apart {τ : Perm (Fin N)} (u : Used G τ) {x y : Fin N} (a : G.Adj x y) :
    Apart2 (nrm x y) (nrm (τ x) (τ y)) := by
  have xy : x ≠ τ y := fun e => u.nadj y (by rw [← e]; exact a.symm)
  have yx : y ≠ τ x := fun e => u.nadj x (e ▸ a)
  exact apart_nrm (u.ne x).symm xy yx (u.ne y).symm

theorem Yst_eq {τ : Perm (Fin N)} (u : Used G τ) {σ : Perm (Fin N)} (hσ : σ ∈ pm G univ) :
    (Yst τ σ : ℝ) = ∑ x, ∑ y, cY G τ x y * ((if σ x = y then 1 else 0) * (if σ (τ x) = τ y then 1 else 0)) := by
  obtain ⟨-, -, adj⟩ := mem_pm.1 hσ
  have e : (Yst τ σ : ℝ) = ∑ x, if σ (τ x) = τ (σ x) then (1 : ℝ) else 0 := by
    unfold Yst; rw [sum_boole]
  rw [e]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (σ x)]
  · rw [if_pos rfl, one_mul]
    split_ifs with q
    · have a1 : G.Adj x (σ x) := adj x (mem_univ _)
      have a2 : G.Adj (τ x) (τ (σ x)) := q ▸ adj (τ x) (mem_univ _)
      unfold cY gi
      rw [if_pos a1, if_pos a2]; ring
    · rw [mul_zero]
  · intro y _ q
    rw [if_neg (Ne.symm q)]; ring
  · simp

theorem sum_cY_le : ∑ τx : Fin 2 → Fin N, (1 : ℝ) = (N : ℝ) ^ 2 := by simp

/-- Verts of the two edges of a pair. -/
def vY (τ : Perm (Fin N)) (p : Fin N × Fin N) : Finset (Fin N) := {p.1, p.2} ∪ {τ p.1, τ p.2}

theorem card_vY (τ : Perm (Fin N)) (p : Fin N × Fin N) : (vY τ p).card ≤ 4 :=
  (card_union_le _ _).trans (add_le_add (card_le_two) card_le_two)

theorem card_share1 (τ : Perm (Fin N)) {S : Finset (Fin N)} (hS : S.card ≤ 4) :
    (univ.filter fun p : Fin N × Fin N => 1 ≤ (vY τ p ∩ S).card).card ≤ 16 * N := by
  set T := S ∪ S.image τ.symm with hT
  have T8 : T.card ≤ 8 := (card_union_le _ _).trans (add_le_add hS (card_image_le.trans hS))
  have sub : (univ.filter fun p : Fin N × Fin N => 1 ≤ (vY τ p ∩ S).card) ⊆ T ×ˢ univ ∪ univ ×ˢ T := by
    intro p hp
    obtain ⟨z, hz⟩ := card_pos.1 (mem_filter.1 hp).2
    obtain ⟨a, b⟩ := mem_inter.1 hz
    have m1 : ∀ x : Fin N, x = z → x ∈ T := fun x e => e ▸ mem_union_left _ b
    have m2 : ∀ x : Fin N, τ x = z → x ∈ T := fun x e =>
      mem_union_right _ (mem_image.2 ⟨z, b, by rw [← e, symm_apply_apply]⟩)
    simp only [vY, mem_union, mem_insert, mem_singleton] at a
    rw [mem_union, mem_product, mem_product]
    rcases a with (e | e) | (e | e)
    exacts [Or.inl ⟨m1 _ e.symm, mem_univ _⟩, Or.inr ⟨mem_univ _, m1 _ e.symm⟩,
      Or.inl ⟨m2 _ e.symm, mem_univ _⟩, Or.inr ⟨mem_univ _, m2 _ e.symm⟩]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_univ, Fintype.card_fin]
  have := Nat.mul_le_mul_right N T8
  rw [Nat.mul_comm N T.card]
  omega

theorem card_share3 (τ : Perm (Fin N)) {S : Finset (Fin N)} (hS : S.card ≤ 4) :
    (univ.filter fun p : Fin N × Fin N => 3 ≤ (vY τ p ∩ S).card).card ≤ 64 := by
  set T := S ∪ S.image τ.symm with hT
  have T8 : T.card ≤ 8 := (card_union_le _ _).trans (add_le_add hS (card_image_le.trans hS))
  have sub : (univ.filter fun p : Fin N × Fin N => 3 ≤ (vY τ p ∩ S).card) ⊆ T ×ˢ T := by
    intro p hp
    have h3 := (mem_filter.1 hp).2
    have one : ∀ x y : Fin N, vY τ p = {x, τ x} ∪ {y, τ y} → x ∈ T := by
      intro x y e
      by_contra nx
      have sub' : vY τ p ∩ S ⊆ {y, τ y} := by
        intro z hz
        obtain ⟨a, b⟩ := mem_inter.1 hz
        rw [e, mem_union] at a
        rcases a with a | a
        · rw [mem_insert, mem_singleton] at a
          rcases a with rfl | rfl
          · exact absurd (mem_union_left _ b) nx
          · exact absurd (mem_union_right _ (mem_image.2 ⟨_, b, symm_apply_apply _ _⟩)) nx
        · exact a
      have := (card_le_card sub').trans card_le_two
      omega
    have e1 : vY τ p = {p.1, τ p.1} ∪ {p.2, τ p.2} := by
      unfold vY; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have e2 : vY τ p = {p.2, τ p.2} ∪ {p.1, τ p.1} := by rw [e1, union_comm]
    exact mem_product.2 ⟨one _ _ e1, one _ _ e2⟩
  refine (card_le_card sub).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul T8 T8

set_option maxHeartbeats 1600000 in
theorem ex_quadY_sq_le {R : ℝ} {τ : Perm (Fin N)} (u : Used G τ) (h : IsHost G N t) (s : Sizes N t) (hev : Even N)
    (hR : Reg G N t R) (R1 : 1 ≤ R) (RN : R ≤ N) :
    ex G (fun σ => (∑ p : Fin N × Fin N, cY G τ p.1 p.2 *
        (me ((N : ℝ) - 1 - t) (nrm p.1 p.2) σ * me ((N : ℝ) - 1 - t) (nrm (τ p.1) (τ p.2)) σ)) ^ 2) ≤
      1000000000000000 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have hN0 : (0 : ℝ) < N := by linarith
  have R0 : 0 ≤ R := by linarith
  set j := (N : ℝ) - 1 - t with hj
  set c : Fin N × Fin N → ℝ := fun p => cY G τ p.1 p.2 with hc
  set Y : Fin N × Fin N → Perm (Fin N) → ℝ := fun p σ =>
    me j (nrm p.1 p.2) σ * me j (nrm (τ p.1) (τ p.2)) σ with hY
  set S := univ.filter fun p => c p ≠ 0 with hS
  have cs : ∀ p ∈ S, c p = 1 ∧ G.Adj p.1 p.2 ∧ G.Adj (τ p.1) (τ p.2) := fun p hp =>
    (cY_cases τ p.1 p.2).resolve_left (mem_filter.1 hp).2
  have supp : ∀ σ : Perm (Fin N), ∑ p, c p * Y p σ = ∑ p ∈ S, Y p σ := by
    intro σ
    rw [hS, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with q
    · rw [(cs p (mem_filter.2 ⟨mem_univ _, q⟩)).1, one_mul]
    · rw [not_not.1 q, zero_mul]
  have expand : ex G (fun σ => (∑ p, c p * Y p σ) ^ 2) = ∑ p ∈ S, ∑ p' ∈ S, ex G (fun σ => Y p σ * Y p' σ) := by
    rw [ex_congr (g := fun σ => ∑ p ∈ S, ∑ p' ∈ S, Y p σ * Y p' σ) (fun σ _ => by rw [supp, sq, sum_mul_sum]), ex_sum]
    exact sum_congr rfl fun p _ => ex_sum _ _
  have each : ∀ p ∈ S, ∀ p' ∈ S, ex G (fun σ => Y p σ * Y p' σ) ≤ pb N R (vY τ p ∩ vY τ p').card := by
    intro p hp p' hp'
    obtain ⟨-, a1, a2⟩ := cs p hp
    obtain ⟨-, b1, b2⟩ := cs p' hp'
    have r := abs_ex_two_pairs_le h s hev hR R0 RN (nrm_mem a1) (nrm_mem a2) (nrm_mem b1) (nrm_mem b2)
      (cY_apart u a1) (cY_apart u b1)
    simp only [verts_nrm, ← hj] at r
    refine le_trans (le_abs_self _) (le_of_eq_of_le ?_ r)
    congr 1
    exact ex_congr fun σ _ => by simp only [hY]; ring
  set c1 : ℝ := 10 ^ 16 / (N : ℝ) ^ 5 with hc1
  set c2 : ℝ := 10 ^ 16 / (N : ℝ) ^ 4 with hc2
  set c3 : ℝ := 10 ^ 13 / (N : ℝ) ^ 3 with hc3
  set c4 : ℝ := 10 ^ 13 / (N : ℝ) ^ 2 with hc4
  set base : ℝ := 10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 with hbase
  have base0 : 0 ≤ base := div_nonneg (by positivity) (by positivity)
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have c30 : 0 ≤ c3 := by positivity
  have c40 : 0 ≤ c4 := by positivity
  have row : ∀ p ∈ S, ∑ p' ∈ S, ex G (fun σ => Y p σ * Y p' σ) ≤
      (S.card : ℝ) * base + (16 * (N : ℝ) * (c1 + c2) + 64 * (c3 + c4)) := by
    intro p hp
    have bound : ∀ p' ∈ S, ex G (fun σ => Y p σ * Y p' σ) ≤ base +
        ((if 1 ≤ (vY τ p' ∩ vY τ p).card then c1 + c2 else 0) +
          (if 3 ≤ (vY τ p' ∩ vY τ p).card then c3 + c4 else 0)) := by
      intro p' hp'
      refine (each p hp p' hp').trans ?_
      rw [inter_comm]
      set m := (vY τ p' ∩ vY τ p).card
      unfold pb
      rw [← hbase, ← hc1, ← hc2, ← hc3, ← hc4]
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with q | q | q | q
      · simp [q]
      · simp [q]; linarith
      · simp [q]; linarith
      · have m1 : 1 ≤ m := by omega
        have m2 : 2 ≤ m := by omega
        simp only [if_pos m1, if_pos m2, if_pos q]
        split_ifs <;> linarith
    have lev : ∀ (m B : ℕ) (x : ℝ), 0 ≤ x →
        (univ.filter fun p' : Fin N × Fin N => m ≤ (vY τ p' ∩ vY τ p).card).card ≤ B →
        ∑ p' ∈ S, (if m ≤ (vY τ p' ∩ vY τ p).card then x else 0) ≤ (B : ℝ) * x := by
      intro m B x hx hB
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => by
        split_ifs <;> [exact hx; exact le_rfl]) ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hx
    refine (sum_le_sum bound).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    have l1 := lev 1 (16 * N) (c1 + c2) (add_nonneg c10 c20) (card_share1 τ (card_vY τ p))
    have l3 := lev 3 64 (c3 + c4) (add_nonneg c30 c40) (card_share3 τ (card_vY τ p))
    push_cast at l1 l3
    linarith
  have Sc : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : S.card ≤ N * N := (card_le_univ _).trans (by simp)
    rw [sq]; exact_mod_cast this
  have S0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rw [expand]
  refine (sum_le_card_nsmul _ _ _ row).trans ?_
  rw [nsmul_eq_mul]
  set K := 16 * (N : ℝ) * (c1 + c2) + 64 * (c3 + c4) with hK
  have K0 : 0 ≤ K := by positivity
  have a1 := mul_le_mul Sc (mul_le_mul_of_nonneg_right Sc base0) (mul_nonneg S0 base0) (sq_nonneg _)
  have a3 := mul_le_mul_of_nonneg_right Sc K0
  have e1 : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * base) = 10 ^ 19 * (R + 1) / (N : ℝ) ^ 2 := by
    rw [hbase]; field_simp
  have e2 : (N : ℝ) ^ 2 * K = 16 * 10 ^ 16 / (N : ℝ) ^ 2 + 16 * 10 ^ 16 / N + 64 * 10 ^ 13 / N + 64 * 10 ^ 13 := by
    rw [hK, hc1, hc2, hc3, hc4]; field_simp; ring
  have N2 : (N : ℝ) * 10000000000 ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hN hN0.le
  have t1 : 10 ^ 19 * (R + 1) / (N : ℝ) ^ 2 ≤ 2000000000 * 1 := by
    rw [div_le_iff₀ (pow_pos hN0 2)]; linarith
  have t2 : 16 * 10 ^ 16 / (N : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos hN0 2), one_mul]
    have := pow_le_pow_left₀ (by norm_num) hN 2
    linarith
  have t3 : 16 * 10 ^ 16 / (N : ℝ) ≤ 16000000 := by rw [div_le_iff₀ hN0]; linarith
  have t4 : 64 * 10 ^ 13 / (N : ℝ) ≤ 64000 := by rw [div_le_iff₀ hN0]; linarith
  rw [mul_add]
  linarith

/-- **`Var Y(τ, σ) = O(1)`.** -/
theorem var_Y {R : ℝ} {τ : Perm (Fin N)} (u : Used G τ) (h : IsHost G N t) (s : Sizes N t) (hev : Even N)
    (hR : Reg G N t R) (R1 : 1 ≤ R) (RN : R ≤ N) :
    ex G (fun σ => ((Yst τ σ : ℝ) - ex G (fun σ => (Yst τ σ : ℝ))) ^ 2) ≤ 3000000000000000 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have ne : (pm G univ).Nonempty := host_nonempty (m := 0) h s hev (by simp [h.card]) (by simp)
  set Lin : Perm (Fin N) → ℝ := fun σ => ∑ x, cY G τ x (σ x) with hLin
  set Q : Perm (Fin N) → ℝ := fun σ => ∑ p : Fin N × Fin N, cY G τ p.1 p.2 *
    (me j (nrm p.1 p.2) σ * me j (nrm (τ p.1) (τ p.2)) σ) with hQ
  set T := ∑ x, ∑ y, cY G τ x y with hT
  have decomp : ∀ σ ∈ pm G univ, (Yst τ σ : ℝ) = 2 / j * Lin σ - T / j ^ 2 + Q σ := by
    intro σ hσ
    obtain ⟨inv, -, -⟩ := mem_pm.1 hσ
    have me_eq : ∀ x y : Fin N, me j (nrm x y) σ = (if σ x = y then 1 else 0) - 1 / j := by
      intro x y
      unfold me
      rw [if_congr (nrm_holds inv x y) rfl rfl]
    have Qe : Q σ = ∑ x, ∑ y, cY G τ x y *
        (((if σ x = y then 1 else 0) - 1 / j) * ((if σ (τ x) = τ y then 1 else 0) - 1 / j)) := by
      simp only [hQ, me_eq]
      rw [Fintype.sum_prod_type]
    have L1 : ∑ x, ∑ y, cY G τ x y * (if σ x = y then 1 else 0) = Lin σ := by
      refine sum_congr rfl fun x _ => ?_
      simp
    have L2 : ∑ x, ∑ y, cY G τ x y * (if σ (τ x) = τ y then 1 else 0) = Lin σ := by
      rw [← L1, ← Equiv.sum_comp τ (fun x => ∑ y, cY G τ x y * (if σ x = y then 1 else 0))]
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp τ (fun y => cY G τ (τ x) y * (if σ (τ x) = y then 1 else 0))]
      exact sum_congr rfl fun y _ => by rw [cY_tau u]
    have e : ∀ x y : Fin N, cY G τ x y * ((if σ x = y then (1 : ℝ) else 0) * (if σ (τ x) = τ y then 1 else 0)) =
        cY G τ x y * (((if σ x = y then 1 else 0) - 1 / j) * ((if σ (τ x) = τ y then 1 else 0) - 1 / j)) +
          (1 / j) * (cY G τ x y * (if σ x = y then 1 else 0)) +
          (1 / j) * (cY G τ x y * (if σ (τ x) = τ y then 1 else 0)) - (1 / j ^ 2) * cY G τ x y := by
      intro x y; ring
    rw [Yst_eq u hσ, Qe]
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [L1, L2, ← hT]; ring
  have VL : ex G (fun σ => (Lin σ - ex G Lin) ^ 2) ≤ 20000000 * N * 1 ^ 2 := by
    refine ex_var_linear_le h s hev (cY G τ) 1 1 fun x y a => ?_
    have b : ∀ x y, 0 ≤ cY G τ x y ∧ cY G τ x y ≤ 1 := fun x y => by
      rcases cY_cases (G := G) τ x y with q | q
      · rw [q]; norm_num
      · rw [q.1]; norm_num
    have b1 := b x y
    have b2 := b y x
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have EQ := ex_quadY_sq_le u h s hev hR R1 RN
  rw [← hj] at EQ
  change ex G (fun σ => Q σ ^ 2) ≤ _ at EQ
  refine (ex_var_le ne (fun σ => (Yst τ σ : ℝ)) (2 / j * ex G Lin - T / j ^ 2)).trans ?_
  have split : ∀ σ ∈ pm G univ, ((Yst τ σ : ℝ) - (2 / j * ex G Lin - T / j ^ 2)) ^ 2 ≤
      8 / j ^ 2 * (Lin σ - ex G Lin) ^ 2 + 2 * Q σ ^ 2 := by
    intro σ hσ
    have e : (Yst τ σ : ℝ) - (2 / j * ex G Lin - T / j ^ 2) = 2 / j * (Lin σ - ex G Lin) + Q σ := by
      rw [decomp σ hσ]; ring
    have e2 : 8 / j ^ 2 * (Lin σ - ex G Lin) ^ 2 = 2 * (2 / j * (Lin σ - ex G Lin)) ^ 2 := by ring
    rw [e, e2]
    nlinarith [sq_nonneg (2 / j * (Lin σ - ex G Lin) - Q σ)]
  refine (ex_mono split).trans ?_
  rw [ex_add, ex_const_mul, ex_const_mul]
  have lin : 8 / j ^ 2 * ex G (fun σ => (Lin σ - ex G Lin) ^ 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left VL (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_one (pow_pos j0 2)]
    have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
    have : (N : ℝ) * 10000000000 ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hN hN0.le
    linarith
  linarith

/-- **`E Y(τ, σ) = (N (N - 2t) + V(τ)) / j^2 + O(1/N)`** (crude constant). -/
theorem mean_Y {R : ℝ} {τ : Perm (Fin N)} (u : Used G τ) (h : IsHost G N t) (s : Sizes N t) (hev : Even N)
    (hR : Reg G N t R) (R1 : 1 ≤ R) (RN : R ≤ N) :
    |ex G (fun σ => (Yst τ σ : ℝ)) - ((N : ℝ) * (N - 2 * t) + (Ust G τ - N)) / ((N : ℝ) - 1 - t) ^ 2| ≤
      10000000 / (N : ℝ) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have R0 : 0 ≤ R := by linarith
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have E : ex G (fun σ => (Yst τ σ : ℝ)) =
      ∑ x, ∑ y, cY G τ x y * ex G (fun σ => if σ x = y ∧ σ (τ x) = τ y then 1 else 0) := by
    rw [ex_congr (g := fun σ => ∑ x, ∑ y, cY G τ x y * (if σ x = y ∧ σ (τ x) = τ y then 1 else 0))
      (fun σ hσ => by
        rw [Yst_eq u hσ]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [ite_and]
        split_ifs <;> ring), ex_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ex_sum]
    exact sum_congr rfl fun y _ => ex_const_mul _ _
  have S : ((N : ℝ) * (N - 2 * t) + (Ust G τ - N)) / j ^ 2 = ∑ x, ∑ y, cY G τ x y / j ^ 2 := by
    rw [← sum_gg h u.inv]
    unfold cY
    rw [sum_div]
    exact sum_congr rfl fun x _ => sum_div _ _ _
  have each : ∀ x y : Fin N, |cY G τ x y * ex G (fun σ => if σ x = y ∧ σ (τ x) = τ y then 1 else 0) -
      cY G τ x y / j ^ 2| ≤ 6000007 / j ^ 3 := by
    intro x y
    rcases cY_cases (G := G) τ x y with q | ⟨q, a1, a2⟩
    · rw [q]; simp only [zero_mul, zero_div, sub_zero, abs_zero]
      exact div_nonneg (by norm_num) (pow_nonneg j0.le 3)
    have xy : x ≠ τ y := fun e => u.nadj y (by rw [← e]; exact a1.symm)
    have yx : y ≠ τ x := fun e => u.nadj x (e ▸ a1)
    have r := abs_ex_two_sub h s hev hR R0 RN a1 a2 (u.ne x).symm xy yx (u.ne y).symm
    rw [← hj] at r
    set p := ex G (fun σ => if σ x = y ∧ σ (τ x) = τ y then 1 else 0)
    set cr : ℝ := (cross G (x, y) (τ x, τ y) : ℝ) with hcr
    have cr0 : 0 ≤ cr := Nat.cast_nonneg _
    have cr4 : cr ≤ 4 := by
      rw [hcr]; exact_mod_cast cross_le (G := G) (x, y) (τ x, τ y)
    have e3 : 3000000 * ((R + 1) / (N : ℝ) ^ 2) ≤ 6000000 / j := by
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hN0 2) j0]
      have jle : j ≤ N := by rw [hj]; linarith
      have m := mul_le_mul (show R + 1 ≤ 2 * (N : ℝ) by linarith) jle j0.le (by linarith)
      rw [sq]; linarith
    have mid : |(2 * (1 + (t : ℝ) / N) - cr) / j| ≤ 7 / j := by
      rw [abs_div, abs_of_pos j0]
      refine div_le_div_of_nonneg_right ?_ j0.le
      have q0 : 0 ≤ (t : ℝ) / N := div_nonneg t0 hN0.le
      have q1 : (t : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
      rw [abs_le]; constructor <;> linarith
    have tot : |j ^ 2 * p - 1| ≤ 6000007 / j := by
      have tri := abs_add_le (j ^ 2 * p - 1 - (2 * (1 + (t : ℝ) / N) - cr) / j) ((2 * (1 + (t : ℝ) / N) - cr) / j)
      rw [sub_add_cancel] at tri
      refine tri.trans ((add_le_add (r.trans e3) mid).trans (le_of_eq ?_))
      ring
    have e : cY G τ x y * p - cY G τ x y / j ^ 2 = (j ^ 2 * p - 1) / j ^ 2 := by
      rw [q]; field_simp
    rw [e, abs_div, abs_of_pos (pow_pos j0 2), div_le_iff₀ (pow_pos j0 2)]
    refine tot.trans ?_
    have : 6000007 / j ^ 3 * j ^ 2 = 6000007 / j := by field_simp
    rw [this]
  rw [E, S, ← sum_sub_distrib]
  have tot : ∑ x : Fin N, ∑ y : Fin N, (6000007 : ℝ) / j ^ 3 = 6000007 * (N : ℝ) ^ 2 / j ^ 3 := by
    simp; ring
  refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (le_trans tot.le ?_)
  · rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => each x y)
  · rw [div_le_div_iff₀ (pow_pos j0 3) hN0]
    have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
    have z : 0 ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith

end Schedules
