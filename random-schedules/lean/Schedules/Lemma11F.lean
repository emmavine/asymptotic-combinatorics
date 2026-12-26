module

public import Schedules.Lemma11E

/-!
# Lemma 11 (b): the quadratic part `Q^A`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N k : ℕ}

/-- The configurations `(i, x, y)`, `i ∈ A_t`. -/
noncomputable def al (A : Finset ℕ) (h : List (Perm (Fin N))) : Finset (ℕ × (Fin N × Fin N)) :=
  (At A h ×ˢ univ).filter fun α => cY (hostGraph h) (rnd h α.1) α.2.1 α.2.2 ≠ 0

noncomputable def mm (j : ℝ) (h : List (Perm (Fin N))) (α : ℕ × (Fin N × Fin N)) (σ : Perm (Fin N)) : ℝ :=
  me j (nrm α.2.1 α.2.2) σ * me j (nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)) σ

noncomputable def QA (A : Finset ℕ) (h : List (Perm (Fin N))) (σ : Perm (Fin N)) : ℝ :=
  ∑ α ∈ al A h, mm ((N : ℝ) - 1 - h.length) h α σ

def es (h : List (Perm (Fin N))) (α : ℕ × (Fin N × Fin N)) : Finset (Fin N × Fin N) := eY (rnd h α.1) α.2

def vs (h : List (Perm (Fin N))) (α : ℕ × (Fin N × Fin N)) : Finset (Fin N) := vY (rnd h α.1) α.2

/-- The pairs of configurations with the same two edges and different colours. -/
noncomputable def Bch (A A' : Finset ℕ) (h : List (Perm (Fin N))) : ℝ :=
  ∑ α ∈ al A h, (((al A' h).filter fun α' => α'.1 ≠ α.1 ∧ es h α = es h α').card : ℝ)

theorem mem_al {A : Finset ℕ} {h : List (Perm (Fin N))} {α : ℕ × (Fin N × Fin N)} (hα : α ∈ al A h) :
    α.1 ∈ At A h ∧ α.1 < h.length ∧ cY (hostGraph h) (rnd h α.1) α.2.1 α.2.2 = 1 ∧
      (hostGraph h).Adj α.2.1 α.2.2 ∧ (hostGraph h).Adj (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) := by
  obtain ⟨m, c⟩ := mem_filter.1 hα
  have i := (mem_product.1 m).1
  obtain ⟨c1, a1, a2⟩ := (cY_cases (G := hostGraph h) (rnd h α.1) α.2.1 α.2.2).resolve_left c
  exact ⟨i, mem_range.1 (mem_filter.1 i).1, c1, a1, a2⟩

theorem sum_al {A : Finset ℕ} {h : List (Perm (Fin N))} (f : ℕ × (Fin N × Fin N) → ℝ) :
    ∑ α ∈ al A h, f α = ∑ i ∈ At A h, ∑ p : Fin N × Fin N,
      cY (hostGraph h) (rnd h i) p.1 p.2 * f (i, p) := by
  unfold al
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  rcases cY_cases (G := hostGraph h) (rnd h i) p.1 p.2 with c | ⟨c, -, -⟩
  · simp [c]
  · simp [c]

theorem card_al {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) :
    ((al A h).card : ℝ) = aA A h.length * N * ((N : ℝ) - 2 * h.length) + Vst A h := by
  have e : ((al A h).card : ℝ) = ∑ α ∈ al A h, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [e, sum_al]
  simp only [mul_one]
  have each : ∀ i ∈ At A h, ∑ p : Fin N × Fin N, cY (hostGraph h) (rnd h i) p.1 p.2 =
      (N : ℝ) * (N - 2 * h.length) + (Ust (hostGraph h) (rnd h i) - N) := by
    intro i hi
    rw [Fintype.sum_prod_type]
    exact sum_gg (isHost_of_sched hh) (rnd_matching hh (mem_range.1 (mem_filter.1 hi).1)).2
  rw [sum_congr rfl each, sum_add_distrib, sum_const, nsmul_eq_mul, At_card]
  unfold Vst
  ring

theorem card_al_le (A : Finset ℕ) (h : List (Perm (Fin N))) : ((al A h).card : ℝ) ≤ aA A h.length * (N : ℝ) ^ 2 := by
  have : (al A h).card ≤ (At A h).card * (N * N) := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← At_card, sq]
  exact_mod_cast this

/-- `E m_a^2 m_b^2 = 1/j^2 + O(1/j^3)`. -/
theorem abs_ex_sq_sq {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {t : ℕ} {R : ℝ} (h : IsHost G N t) (s : Sizes N t)
    (hev : Even N) (hR : Reg G N t R) (R0 : 0 ≤ R) (RN : R ≤ N) {x y a b : Fin N} (e1 : G.Adj x y) (e2 : G.Adj a b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    |ex G (fun σ => (me ((N : ℝ) - 1 - t) (nrm x y) σ * me ((N : ℝ) - 1 - t) (nrm a b) σ) ^ 2) -
      1 / ((N : ℝ) - 1 - t) ^ 2| ≤ 100000000 / ((N : ℝ) - 1 - t) ^ 3 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have jle : j ≤ N := by rw [hj]; linarith
  have j9 : 1000000000 ≤ j := by linarith
  set p := ex G (fun σ => if σ x = y ∧ σ a = b then 1 else 0) with hp
  set pa := ex G (fun σ => if σ x = y then 1 else 0) with hpa
  set pb' := ex G (fun σ => if σ a = b then 1 else 0) with hpb
  have ne : (pm G univ).Nonempty := host_nonempty (m := 0) h s hev (by simp [h.card]) (by simp)
  have E : ex G (fun σ => (me j (nrm x y) σ * me j (nrm a b) σ) ^ 2) =
      (1 - 2 / j) ^ 2 * p + (1 - 2 / j) / j ^ 2 * pa + (1 - 2 / j) / j ^ 2 * pb' + 1 / j ^ 4 := by
    have pt : ∀ σ ∈ pm G univ, (me j (nrm x y) σ * me j (nrm a b) σ) ^ 2 =
        (1 - 2 / j) ^ 2 * (if σ x = y ∧ σ a = b then 1 else 0) + (1 - 2 / j) / j ^ 2 * (if σ x = y then 1 else 0) +
          (1 - 2 / j) / j ^ 2 * (if σ a = b then 1 else 0) + 1 / j ^ 4 := by
      intro σ hσ
      have inv := (mem_pm.1 hσ).1
      unfold me
      rw [if_congr (nrm_holds inv x y) rfl rfl, if_congr (nrm_holds inv a b) rfl rfl, ite_and]
      split_ifs <;> field_simp <;> ring
    rw [ex_congr pt, ex_add, ex_add, ex_add, ex_const_mul, ex_const_mul, ex_const_mul, ex_const ne]
  have P2 : |j ^ 2 * p - 1| ≤ 6000007 / j := by
    have r := abs_ex_two_sub h s hev hR R0 RN e1 e2 xa xb ya yb
    rw [← hj, ← hp] at r
    have e3 : 3000000 * ((R + 1) / (N : ℝ) ^ 2) ≤ 6000000 / j := by
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hN0 2) j0]
      have m := mul_le_mul (show R + 1 ≤ 2 * (N : ℝ) by linarith) jle j0.le (by linarith)
      rw [sq]; linarith
    set cr : ℝ := (cross G (x, y) (a, b) : ℝ) with hcr
    have cr0 : 0 ≤ cr := Nat.cast_nonneg _
    have cr4 : cr ≤ 4 := by
      rw [hcr]; exact_mod_cast cross_le (G := G) (x, y) (a, b)
    have mid : |(2 * (1 + (t : ℝ) / N) - cr) / j| ≤ 7 / j := by
      rw [abs_div, abs_of_pos j0]
      refine div_le_div_of_nonneg_right ?_ j0.le
      have q0 : 0 ≤ (t : ℝ) / N := div_nonneg t0 hN0.le
      have q1 : (t : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
      rw [abs_le]; constructor <;> linarith
    have tri := abs_add_le (j ^ 2 * p - 1 - (2 * (1 + (t : ℝ) / N) - cr) / j) ((2 * (1 + (t : ℝ) / N) - cr) / j)
    rw [sub_add_cancel] at tri
    refine tri.trans ((add_le_add (r.trans e3) mid).trans (le_of_eq ?_))
    ring
  have P1 : ∀ u v : Fin N, G.Adj u v → 0 ≤ ex G (fun σ => if σ u = v then 1 else 0) ∧
      j * ex G (fun σ => if σ u = v then 1 else 0) ≤ 2 := by
    intro u v a
    have r := abs_ex_edge_sub h s hev hR R0 RN a
    rw [← hj] at r
    have e3 : 3000000 * ((R + 1) / (N : ℝ) ^ 2) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (pow_pos hN0 2), sq]
      have m := mul_le_mul_of_nonneg_left hN hN0.le
      linarith
    have := (abs_le.1 (r.trans e3)).2
    refine ⟨?_, by linarith⟩
    unfold ex
    exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  obtain ⟨a0, a2⟩ := P1 x y e1
  obtain ⟨b0, b2⟩ := P1 a b e2
  rw [← hpa] at a0 a2
  rw [← hpb] at b0 b2
  have c0 : 0 ≤ 1 - 2 / j := by
    have : 2 / j ≤ 1 := by rw [div_le_one j0]; linarith
    linarith
  have c1 : 1 - 2 / j ≤ 1 := by
    have : 0 ≤ 2 / j := div_nonneg (by norm_num) j0.le
    linarith
  have P2' := abs_le.1 P2
  have key : j ^ 3 * (ex G (fun σ => (me j (nrm x y) σ * me j (nrm a b) σ) ^ 2) - 1 / j ^ 2) =
      (j - 4 + 4 / j) * (j ^ 2 * p - 1) - 4 + 4 / j + (1 - 2 / j) * (j * pa + j * pb') + 1 / j := by
    rw [E]; field_simp; ring
  have bound : |j ^ 3 * (ex G (fun σ => (me j (nrm x y) σ * me j (nrm a b) σ) ^ 2) - 1 / j ^ 2)| ≤ 100000000 := by
    rw [key]
    have f0 : 0 ≤ j - 4 + 4 / j := by
      have : 0 ≤ 4 / j := div_nonneg (by norm_num) j0.le
      linarith
    have f1 : j - 4 + 4 / j ≤ j := by
      have : 4 / j ≤ 4 := by rw [div_le_iff₀ j0]; linarith
      linarith
    have m1 : |(j - 4 + 4 / j) * (j ^ 2 * p - 1)| ≤ 6000007 := by
      rw [abs_mul, abs_of_nonneg f0]
      refine (mul_le_mul f1 P2 (abs_nonneg _) j0.le).trans (le_of_eq ?_)
      field_simp
    have m2 : 0 ≤ (1 - 2 / j) * (j * pa + j * pb') := mul_nonneg c0 (add_nonneg (mul_nonneg j0.le a0)
      (mul_nonneg j0.le b0))
    have m3 : (1 - 2 / j) * (j * pa + j * pb') ≤ 4 := by
      have := mul_le_mul c1 (add_le_add a2 b2) (add_nonneg (mul_nonneg j0.le a0) (mul_nonneg j0.le b0)) zero_le_one
      linarith
    have m4 : 0 ≤ 1 / j := div_nonneg (by norm_num) j0.le
    have m5 : 1 / j ≤ 1 := by rw [div_le_one j0]; linarith
    have m6 : 0 ≤ 4 / j := div_nonneg (by norm_num) j0.le
    have m7 : 4 / j ≤ 4 := by rw [div_le_iff₀ j0]; linarith
    have h1 := abs_le.1 m1
    generalize (j - 4 + 4 / j) * (j ^ 2 * p - 1) = X at h1 ⊢
    generalize (1 - 2 / j) * (j * pa + j * pb') = Y at m2 m3 ⊢
    generalize 4 / j = Z at m6 m7 ⊢
    generalize 1 / j = W at m4 m5 ⊢
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  rw [abs_mul, abs_of_pos (pow_pos j0 3)] at bound
  rw [le_div_iff₀ (pow_pos j0 3), mul_comm]
  exact bound

/-- The four orientations of a configuration. -/
theorem diag_set {τ : Perm (Fin N)} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (u : Used G τ) {p : Fin N × Fin N}
    (a1 : G.Adj p.1 p.2) :
    (univ.filter fun p' : Fin N × Fin N => eY τ p' = eY τ p) =
      {p, (p.2, p.1), (τ p.1, τ p.2), (τ p.2, τ p.1)} ∧
    ({p, (p.2, p.1), (τ p.1, τ p.2), (τ p.2, τ p.1)} : Finset (Fin N × Fin N)).card = 4 := by
  have swap : ∀ a b : Fin N, nrm b a = nrm a b := by
    intro a b
    unfold nrm
    rcases lt_trichotomy a b with q | q | q
    · rw [if_neg (lt_asymm q), if_pos q]
    · rw [q]
    · rw [if_pos q, if_neg (lt_asymm q)]
  have e1 : eY τ (p.2, p.1) = eY τ p := by
    unfold eY; simp only []; rw [swap p.1 p.2, swap (τ p.1) (τ p.2)]
  have e2 : eY τ (τ p.1, τ p.2) = eY τ p := by
    unfold eY; simp only []; rw [u.inv, u.inv, pair_comm]
  have e3 : eY τ (τ p.2, τ p.1) = eY τ p := by
    unfold eY; simp only []; rw [u.inv, u.inv, swap p.1 p.2, swap (τ p.1) (τ p.2), pair_comm]
  constructor
  · ext p'
    rw [mem_filter]
    constructor
    · rintro ⟨-, q⟩
      have m : nrm p'.1 p'.2 ∈ eY τ p := by rw [← q]; exact mem_insert_self _ _
      simp only [eY, mem_insert, mem_singleton] at m ⊢
      rcases m with m | m <;> rcases nrm_eq m with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (Prod.ext a b)
      · exact Or.inr (Or.inl (Prod.ext a b))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext a b)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext a b)))
    · intro q
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at q
      rcases q with rfl | rfl | rfl | rfl
      exacts [rfl, e1, e2, e3]
  · have xy : p.1 ≠ p.2 := a1.ne
    have x1 : τ p.1 ≠ p.1 := u.ne _
    have y1 : τ p.2 ≠ p.2 := u.ne _
    have xty : p.1 ≠ τ p.2 := fun e => u.nadj p.2 (by rw [← e]; exact a1.symm)
    have ytx : p.2 ≠ τ p.1 := fun e => u.nadj p.1 (e ▸ a1)
    have txy : τ p.1 ≠ τ p.2 := fun e => xy (τ.injective e)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · exact fun e => txy (congrArg Prod.fst e)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => ytx (congrArg Prod.fst e), fun e => y1 (congrArg Prod.fst e).symm⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => xy (congrArg Prod.fst e), fun e => x1 (congrArg Prod.fst e).symm,
        fun e => xty (congrArg Prod.fst e)⟩

/-- Summing a function which vanishes off `al` over the configurations of one colour. -/
theorem sum_al_filter {A : Finset ℕ} {h : List (Perm (Fin N))} (P : ℕ × (Fin N × Fin N) → Prop) [DecidablePred P]
    (f : ℕ × (Fin N × Fin N) → ℝ) (B : ℕ → ℝ) (f0 : ∀ α, 0 ≤ f α)
    (H : ∀ i ∈ At A h, ∑ p ∈ univ.filter (fun p => P (i, p)), f (i, p) ≤ B i) :
    ∑ α ∈ (al A h).filter P, f α ≤ ∑ i ∈ At A h, B i := by
  have le : ∑ α ∈ (al A h).filter P, f α ≤ ∑ α ∈ (At A h ×ˢ univ).filter P, f α :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) fun α _ _ => f0 α
  refine le.trans ?_
  rw [sum_filter, sum_product]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter]
  exact H i hi

theorem card_al_filter {A : Finset ℕ} {h : List (Perm (Fin N))} (P : ℕ × (Fin N × Fin N) → Prop) [DecidablePred P]
    (B : ℕ → ℝ) (H : ∀ i ∈ At A h, ((univ.filter (fun p => P (i, p))).card : ℝ) ≤ B i) :
    (((al A h).filter P).card : ℝ) ≤ ∑ i ∈ At A h, B i := by
  have e : (((al A h).filter P).card : ℝ) = ∑ α ∈ (al A h).filter P, (1 : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
  rw [e]
  refine sum_al_filter P _ B (fun _ => zero_le_one) fun i hi => ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact H i hi

/-- At most one colour of `A_t` sends `u` to `z`. -/
theorem card_rounds {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (u z : Fin N) :
    ((At A h).filter fun i => rnd h i u = z).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := mem_filter.1 ha
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  by_contra ne
  exact rnd_ne hh (mem_range.1 (mem_filter.1 a1).1) (mem_range.1 (mem_filter.1 b1).1) ne u (a2.trans b2.symm)

/-- `Σ_{i} #{x ∈ S : σ_i x ∈ S} ≤ |S|^2`. -/
theorem sum_rounds {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) {S : Finset (Fin N)} (S4 : S.card ≤ 4) :
    ∑ i ∈ At A h, (S.filter fun x => rnd h i x ∈ S).card ≤ 16 := by
  have e : ∀ i, (S.filter fun x => rnd h i x ∈ S).card = ∑ x ∈ S, ∑ z ∈ S, if rnd h i x = z then 1 else 0 := by
    intro i
    rw [card_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq]
  simp only [e]
  rw [sum_comm]
  have one : ∀ x ∈ S, ∑ i ∈ At A h, ∑ z ∈ S, (if rnd h i x = z then 1 else 0) ≤ 4 := by
    intro x _
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans (by simpa using S4)
    rw [← card_filter]
    exact card_rounds hh x z
  refine (sum_le_card_nsmul _ _ 4 one).trans ?_
  rw [smul_eq_mul]
  omega

end Schedules
