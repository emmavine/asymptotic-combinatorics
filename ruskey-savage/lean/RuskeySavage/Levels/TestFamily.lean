module

public import RuskeySavage.Levels.RowsAsTests

@[expose] public section

/-!
# The rows as one admissible family of tests

`rowFamily`: the events "less than half of the expected number of rows succeed", for all the lists, form an
admissible family of exponent `5`, for `n ≥ n(k)`. `row_ok`, `row_count`: what one gets when no such event occurs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ} {k : ℕ}

lemma card_filter_mono {γ : Type} (S : Finset γ) {p q : γ → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (h : ∀ x ∈ S, p x → q x) : (S.filter p).card ≤ (S.filter q).card :=
  card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, h x (mem_filter.1 hx).1 (mem_filter.1 hx).2⟩

/-- Too few successful rows. -/
def Fail {ι T L : Type} (R : RoleSys ι T k) (c : ℝ) (priv : V n → Bool) (pc : Place n → ι) (sn : Place n → Bool)
    (r : RowT n k L) (ω : R.Pr.Outcome) : Prop :=
  (cntS R r.S (fun s j => pc (pv priv (r.f j s))) (fun s j => need (sn (pv priv (r.f j s))) (r.ρ s j)) ω : ℝ) <
    c / 2 * r.S.card

section One

variable {ι T L : Type} [Fintype ι] {P : Finset (Sym2 (V n))} {pa pb : ι → Place n} {R : RoleSys ι T k}
  {u v : ι → T} {N₁ : ℕ} {c : ℝ} {pc : Place n → ι} {sn : Place n → Bool} {priv : V n → Bool} {r : RowT n k L}

lemma fail_prob (hI : PcIdx P pa pb) (hc : Coords P pa pb pc sn) (hR : R.OK u v N₁ c) (hc0 : 0 < c)
    (hN : 0 < N₁) (hr : r.OK P priv pc R) {t : ℝ} (ht : r.S = ∅ ∨ t ≤ r.S.card) :
    R.Pr.prob (Fail R c priv pc sn r) ≤ 2 * Real.exp (-(c ^ 2 * t / (36 * N₁))) := by
  by_cases hS : r.S.Nonempty
  · have h1 := ht.resolve_left hS.ne_empty
    refine (rows_places hI hc hR hc0 hN priv r.S r.f r.ρ hr.hf hr.hact hr.hdif hr.hρ hS).trans ?_
    have hNr : (0 : ℝ) < N₁ := by exact_mod_cast hN
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg c)) (by positivity)
  · rw [not_nonempty_iff_eq_empty] at hS
    have h1 : Fail R c priv pc sn r = fun _ => False := by
      funext ω
      refine propext ⟨fun h => ?_, False.elim⟩
      unfold Fail at h
      rw [hS] at h
      simp [cntS] at h
    rw [h1, R.Pr.prob_false]; positivity

/-- Successful rows, when the test does not fail. -/
lemma row_count {ω : R.Pr.Outcome} (h : ¬ Fail R c priv pc sn r ω) :
    c / 2 * r.S.card ≤ ((r.S.filter fun s => ∀ j, PlRole R pc sn ω (pv priv (r.f j s)) (r.ρ s j)).card : ℝ) := by
  refine le_trans (not_lt.1 h) ?_
  unfold cntS
  exact (Nat.cast_le (α := ℝ)).2 (card_filter_mono _ fun s _ h => h)

lemma row_ok (hc0 : 0 < c) {ω : R.Pr.Outcome} (h : ¬ Fail R c priv pc sn r ω) (hS : r.S.Nonempty) :
    ∃ s ∈ r.S, ∀ j, PlRole R pc sn ω (pv priv (r.f j s)) (r.ρ s j) := by
  have h1 := row_count h
  have h2 : (0 : ℝ) < r.S.card := by exact_mod_cast card_pos.2 hS
  have h3 : (0 : ℝ) < ((r.S.filter fun s => ∀ j, PlRole R pc sn ω (pv priv (r.f j s)) (r.ρ s j)).card : ℝ) :=
    lt_of_lt_of_le (by positivity) h1
  obtain ⟨s, hs⟩ := card_pos.1 (by exact_mod_cast h3)
  exact ⟨s, (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩

end One

/-! ## Numbers -/

/-- Thresholds for the family. -/
lemma family_num (k N₁ : ℕ) (c : ℝ) (hc : 0 < c) (hN : 0 < N₁) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧
    (3 * n : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧
    2 * Real.exp (-(c ^ 2 * ((n : ℝ) ^ (3 / 5 : ℝ) / 2) / (36 * N₁))) ≤ Real.exp (-(Real.log n) ^ 2) ∧
    ((2 * N₁ * (n * n + n) * (n * (n * ((2 * k) ^ 3 * 3))) : ℕ) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧
    ((4 * k * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧
    (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (-(5 : ℝ)) ≤ 2 ^ n ∧
    (3 * 2 ^ n : ℝ) ≤ 2 ^ n * (n : ℝ) ^ (5 : ℝ) ∧
    ∀ L : ℝ, (2 : ℝ) ^ (n - 1) ≤ L → 2 * Real.exp (-(c ^ 2 * (L * (n : ℝ) ^ (-3 : ℝ) / 2) / (36 * N₁))) ≤
      Real.exp (-(2 : ℝ) ^ n * (n : ℝ) ^ (-(5 : ℝ))) := by
  have hNr : (0 : ℝ) < N₁ := by exact_mod_cast hN
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `(log n)² = o(n^(3/5))`
  have h1 := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 3 / 5 by norm_num)).comp_tendsto hcast).def
    (show (0 : ℝ) < c ^ 2 / (144 * N₁) by positivity)
  have t2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hcast
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (h1.and (t2.eventually_ge_atTop (144 * N₁ / c ^ 2)))
  obtain ⟨n₂, h2⟩ := rpow_le_two_pow 5
  obtain ⟨n₃, h3⟩ := exists_nat_ge (288 * N₁ / c ^ 2)
  refine ⟨n₁ + n₂ + n₃ + 4 * N₁ * ((2 * k) ^ 3 * 3) + 4 * k + 3, fun n hn => ?_⟩
  obtain ⟨g1, g2⟩ := h1 n (by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hge : (1 : ℝ) ≤ n := by linarith
  have h5 : (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ 5 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 5
  have hl2 := Real.log_two_lt_d9
  have h2exp : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, fun L hL => ?_⟩
  · rw [h5]
    have : (3 : ℝ) ≤ (n : ℝ) ^ 4 := hn3.trans (le_self_pow₀ hge (by norm_num))
    calc (3 * n : ℝ) ≤ (n : ℝ) ^ 4 * n := mul_le_mul_of_nonneg_right this hn0.le
      _ = _ := by ring
  · have hlog : 0 ≤ Real.log n := Real.log_nonneg hge
    simp only [Function.comp_apply] at g1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _), Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at g1
    have e1 : Real.log n ^ (2 : ℝ) = Real.log n ^ 2 := by exact_mod_cast Real.rpow_natCast (Real.log n) 2
    rw [e1] at g1
    have g3 : 1 ≤ c ^ 2 / (144 * N₁) * (n : ℝ) ^ (3 / 5 : ℝ) := by
      calc (1 : ℝ) = c ^ 2 / (144 * N₁) * (144 * N₁ / c ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left g2 (by positivity)
    nth_rewrite 1 [h2exp]
    rw [← Real.exp_add, Real.exp_le_exp]
    have e2 : c ^ 2 * ((n : ℝ) ^ (3 / 5 : ℝ) / 2) / (36 * N₁) = 2 * (c ^ 2 / (144 * N₁) * (n : ℝ) ^ (3 / 5 : ℝ)) := by
      field_simp; ring
    rw [e2]; linarith
  · rw [h5]
    have h6 : 2 * N₁ * (n * n + n) * (n * (n * ((2 * k) ^ 3 * 3))) ≤ n ^ 5 := by
      calc 2 * N₁ * (n * n + n) * (n * (n * ((2 * k) ^ 3 * 3))) ≤
            2 * N₁ * (2 * (n * n)) * (n * (n * ((2 * k) ^ 3 * 3))) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith [(by omega : 1 ≤ n)]))
        _ = 4 * N₁ * ((2 * k) ^ 3 * 3) * n ^ 4 := by ring
        _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ 5 := by ring
    exact_mod_cast h6
  · rw [h5]
    have h6 : 4 * k * n ≤ n ^ 5 := by
      calc 4 * k * n ≤ n ^ 4 * n := Nat.mul_le_mul_right _ ((by omega : 4 * k ≤ n).trans
            (Nat.le_self_pow (by norm_num) n))
        _ = n ^ 5 := by ring
    exact_mod_cast h6
  · have h6 : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ 2 ^ n := by
      exact two_free_le_pow n
    have h7 : (n : ℝ) ^ (-(5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
    calc _ ≤ (2 : ℝ) ^ n * 1 := mul_le_mul h6 h7 (Real.rpow_nonneg hn0.le _) (by positivity)
      _ = _ := mul_one _
  · rw [h5, mul_comm]
    exact mul_le_mul_of_nonneg_left (hn3.trans (le_self_pow₀ hge (by norm_num))) (by positivity)
  · have g4 := h2 n (by omega)
    rw [h5] at g4
    have e1 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have e3 : (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hn0.le]; congr 1; exact_mod_cast Real.rpow_natCast (n : ℝ) 3
    have e5 : (n : ℝ) ^ (-(5 : ℝ)) = ((n : ℝ) ^ 5)⁻¹ := by rw [Real.rpow_neg hn0.le, h5]
    nth_rewrite 1 [h2exp]
    rw [← Real.exp_add, Real.exp_le_exp, e3, e5]
    have g5 : 288 * (N₁ : ℝ) ≤ c ^ 2 * (n : ℝ) ^ 2 := by
      have g6 : 288 * N₁ / c ^ 2 ≤ (n : ℝ) := h3.trans (by exact_mod_cast (by omega : n₃ ≤ n))
      rw [div_le_iff₀ (by positivity)] at g6
      have g7 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hge (by norm_num)
      nlinarith [sq_nonneg c]
    set X := (2 : ℝ) ^ n * ((n : ℝ) ^ 5)⁻¹ with hX
    have hX1 : 1 ≤ X := by
      rw [hX, ← div_eq_mul_inv, le_div_iff₀ hn5, one_mul]; exact g4
    -- the exponent is at least `2 X`
    have g8 : 2 * X ≤ c ^ 2 * (L * ((n : ℝ) ^ 3)⁻¹ / 2) / (36 * N₁) := by
      have g9 : c ^ 2 * ((2 : ℝ) ^ (n - 1) * ((n : ℝ) ^ 3)⁻¹ / 2) / (36 * N₁) ≤
          c ^ 2 * (L * ((n : ℝ) ^ 3)⁻¹ / 2) / (36 * N₁) := by gcongr
      refine le_trans ?_ g9
      have g10 : c ^ 2 * ((2 : ℝ) ^ (n - 1) * ((n : ℝ) ^ 3)⁻¹ / 2) / (36 * N₁) =
          c ^ 2 * (n : ℝ) ^ 2 / (144 * N₁) * X := by
        rw [hX, e1]; field_simp; ring
      rw [g10]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [le_div_iff₀ (by positivity)]; linarith
    have e6 : -(2 : ℝ) ^ n * ((n : ℝ) ^ 5)⁻¹ = -X := by rw [hX]; ring
    rw [e6]; linarith

/-! ## The family -/

section Fam

variable {ι : Type} [Fintype ι] [NeZero k] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool}

/-- All the tests. -/
def badT (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
    (priv : V n → Bool) (A : V n → Finset (V n)) (R : RoleSys ι (Bool × Bool) k) (c : ℝ) (pc : Place n → ι)
    (sn : Place n → Bool) : TL n k ⊕ TG n k → R.Pr.Outcome → Prop :=
  Sum.elim (fun t => Fail R c priv pc sn (rowL M o W Prot priv A t))
    fun t => Fail R c priv pc sn (rowG M o W Prot priv t)

/-- **The family is admissible.** -/
theorem rowFamily (hQ : Prep a B C ((n : ℝ) ^ (3 / 5 : ℝ) / 2) (regSize o * (n : ℝ) ^ (-3 : ℝ) / 2) k M o P W Prot
    priv A pa pb R N₁ c) (hc : Coords P pa pb pc sn) (hMQ : ∀ e ∈ M, e ∈ (Q n).edgeSet) (hc0 : 0 < c) (hN : 0 < N₁)
    (e1 : (3 * n : ℝ) ≤ (n : ℝ) ^ (5 : ℝ))
    (e2 : 2 * Real.exp (-(c ^ 2 * ((n : ℝ) ^ (3 / 5 : ℝ) / 2) / (36 * N₁))) ≤ Real.exp (-(Real.log n) ^ 2))
    (e3 : ((2 * N₁ * (n * n + n) * (n * (n * ((2 * k) ^ 3 * 3))) : ℕ) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ))
    (e4 : ((4 * k * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ))
    (e5 : (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (-(5 : ℝ)) ≤ 2 ^ n)
    (e6 : (3 * 2 ^ n : ℝ) ≤ 2 ^ n * (n : ℝ) ^ (5 : ℝ))
    (e7 : ∀ L : ℝ, (2 : ℝ) ^ (n - 1) ≤ L → 2 * Real.exp (-(c ^ 2 * (L * (n : ℝ) ^ (-3 : ℝ) / 2) / (36 * N₁))) ≤
      Real.exp (-(2 : ℝ) ^ n * (n : ℝ) ^ (-(5 : ℝ)))) :
    TestFamily 5 n R.Pr (badT M o W Prot priv A R c pc sn) := by
  let zL : TL n k → Fin n → Fin 3 → ι := fun t s j => pc (pv priv ((rowL M o W Prot priv A t).f j s))
  let zG : TG n k → V n → Fin 3 → ι := fun t s j => pc (pv priv ((rowG M o W Prot priv t).f j s))
  let I : TL n k ⊕ TG n k → Finset R.Pr.ι := Sum.elim (fun t => grpS R (rowL M o W Prot priv A t).S (zL t))
    fun t => grpS R (rowG M o W Prot priv t).S (zG t)
  refine ⟨I, fun t => t.isLeft = true, fun _ => 2 ^ n, ?_, ?_, fun g => ?_, ?_, ?_⟩
  · -- variables read
    rintro (t | t) ω η h
    · have h1 := cntS_dep hQ.role (rowL M o W Prot priv A t).S (zL t)
        (fun s j => need (sn (pv priv ((rowL M o W Prot priv A t).f j s))) ((rowL M o W Prot priv A t).ρ s j)) ω η h
      show Fail R c priv pc sn _ ω = Fail R c priv pc sn _ η
      unfold Fail; rw [h1]
    · have h1 := cntS_dep hQ.role (rowG M o W Prot priv t).S (zG t)
        (fun s j => need (sn (pv priv ((rowG M o W Prot priv t).f j s))) ((rowG M o W Prot priv t).ρ s j)) ω η h
      show Fail R c priv pc sn _ ω = Fail R c priv pc sn _ η
      unfold Fail; rw [h1]
  · -- local tests
    rintro (t | t) ht
    · constructor
      · refine le_trans ?_ e1
        have h1 : (I (Sum.inl t)).card ≤ 3 * n := (card_grpS _ _).trans
          (Nat.mul_le_mul_left 3 ((card_le_univ _).trans (by simp)))
        exact_mod_cast h1
      · exact (fail_prob hQ.idx hc hQ.role hc0 hN (rowL_ok hQ hc hMQ t) (rowL_large hQ t)).trans e2
    · exact absurd ht (by simp)
  · -- few local tests read a given variable
    refine le_trans ?_ e3
    let Ps : Finset (V n) := ((univ.filter fun x => R.ix x = g) ×ˢ (univ : Finset Bool)).image fun q =>
      (sd pa pb q.2 q.1).1
    let Xs : Finset (V n) := Ps.biUnion fun y => ((univ : Finset (Fin n × Fin n)).image fun q => fl q.1 (fl q.2 y)) ∪
      (univ : Finset (Fin n)).image fun b => fl b y
    have hPs : Ps.card ≤ 2 * N₁ := by
      refine card_image_le.trans ?_
      rw [card_product, card_univ, Fintype.card_bool, mul_comm]
      exact Nat.mul_le_mul_left 2 (hQ.role.small g)
    have hXs : Xs.card ≤ 2 * N₁ * (n * n + n) := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (n * n + n) fun y _ => ?_).trans ?_)
      · refine (card_union_le _ _).trans (add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
        · simp
        · simp
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hPs
    have hsub : (univ.filter fun t : TL n k ⊕ TG n k => t.isLeft = true ∧ g ∈ I t) ⊆
        (Xs ×ˢ (univ : Finset (Fin n × Fin n × (Fin 3 → Bool × ZMod k) × Fin 3))).image Sum.inl := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      rcases t with t | t
      swap
      · exact absurd h1 (by simp)
      refine mem_image.2 ⟨t, mem_product.2 ⟨?_, mem_univ _⟩, rfl⟩
      obtain ⟨s, hs, h3⟩ := mem_biUnion.1 h2
      obtain ⟨j, -, h4⟩ := mem_image.1 h3
      set y := (rowL M o W Prot priv A t).f j s with hy
      have hyP : y ∈ Ps := by
        refine mem_image.2 ⟨(pc (pv priv y), sn (pv priv y)), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩,
          mem_univ _⟩, ?_⟩
        show (sd pa pb (sn (pv priv y)) (pc (pv priv y))).1 = y
        rw [hc.eq _ ((rowL_ok hQ hc hMQ t).hact s hs j).1]; rfl
      obtain ⟨a', b', h5 | h5⟩ := rowL_near (M := M) (o := o) (W := W) (Prot := Prot) (priv := priv) (A := A) t j s
      · exact mem_biUnion.2 ⟨y, hyP, mem_union_left _ (mem_image.2 ⟨(a', b'), mem_univ _, h5.symm⟩)⟩
      · exact mem_biUnion.2 ⟨y, hyP, mem_union_right _ (mem_image.2 ⟨a', mem_univ _, h5.symm⟩)⟩
    have hcard : Fintype.card (Fin n × Fin n × (Fin 3 → Bool × ZMod k) × Fin 3) = n * (n * ((2 * k) ^ 3 * 3)) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, ZMod.card]
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_product, card_univ, hcard] at h1
    refine (Nat.cast_le (α := ℝ)).2 (le_trans (card_filter_mono _ fun t _ h => h)
      (h1.trans (Nat.mul_le_mul_right _ hXs)))
  · -- number of global tests
    refine le_trans ?_ e4
    have h1 : (univ.filter fun t : TL n k ⊕ TG n k => ¬ t.isLeft = true) ⊆ (univ : Finset (TG n k)).image Sum.inr := by
      intro t ht
      rcases t with t | t
      · exact absurd rfl (mem_filter.1 ht).2
      · exact mem_image_of_mem _ (mem_univ t)
    have h2 := (card_le_card h1).trans card_image_le
    have h3 : (univ : Finset (TG n k)).card = 4 * k * n := by
      rw [card_univ]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]; ring
    rw [h3] at h2
    refine (Nat.cast_le (α := ℝ)).2 (le_trans (card_filter_mono _ fun t _ h => h) h2)
  · -- global tests
    rintro (t | t) ht
    · exact absurd rfl ht
    · refine ⟨e5, ?_, ?_⟩
      · refine le_trans ?_ e6
        have h1 : (I (Sum.inr t)).card ≤ 3 * 2 ^ n := (card_grpS _ _).trans
          (Nat.mul_le_mul_left 3 ((card_le_univ _).trans (by simp)))
        exact_mod_cast h1
      · exact (fail_prob hQ.idx hc hQ.role hc0 hN (rowG_ok hQ hc t) (rowG_large hQ t)).trans
          (e7 _ (by exact_mod_cast regSize_ge o))

end Fam

end Combined.Lev
