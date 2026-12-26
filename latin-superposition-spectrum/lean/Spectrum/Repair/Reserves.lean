module

public import Spectrum.Repair.Setup

/-!
# The repair lemma, second part: there are good reserves
-/

@[expose] public section

namespace Spectrum.Rep

open Finset Real
open Spectrum.Prob
open scoped Classical

variable {n d b : ℕ} (S : Sys n d b)

/-- The colour is not too much missed. -/
def Fine (i : Fin (d + b)) : Prop := 100000 * hm S i ≤ n

/-- The demands of one row: how often a reserve of the colour `c` gives a first edge to `u`. -/
noncomputable def weightR (u : Fin n) (c : Fin (d + b)) : ℕ :=
  ((univ ×ˢ univ).filter fun q : Fin (d + b) × Fin n =>
    q.2 ∈ Xm S q.1 ∧ u ∈ Dm S q.1 ∧ S.G q.2 (mu S q.1 u) ∧ S.col q.2 (mu S q.1 u) = c).card

/-- The same for the last edge, at a column `v`. -/
noncomputable def weightC (v : Fin n) (c : Fin (d + b)) : ℕ :=
  ((univ ×ˢ univ).filter fun q : Fin (d + b) × Fin n =>
    q.2 ∈ Xm S q.1 ∧ ∃ u ∈ Dm S q.1, mu S q.1 u = v ∧ S.G u (phi S q.1 q.2) ∧ S.col u (phi S q.1 q.2) = c).card

structure Reserves (p B : ℝ) (ω : Fin (d + b) × Fin 4 → Bool) : Prop where
  few : ((univ.filter fun c : Fin (d + b) => ∃ j, ω (c, j) = true).card : ℝ) ≤ 10 * p * n
  rowDeg : ∀ (j : Fin 4) (x : Fin n),
    ((univ.filter fun y => S.G x y ∧ ω (S.col x y, j) = true).card : ℝ) ≤ 3 * p * n
  colDeg : ∀ (j : Fin 4) (y : Fin n),
    ((univ.filter fun x => S.G x y ∧ ω (S.col x y, j) = true).card : ℝ) ≤ 3 * p * n
  two : ∀ (j k : Fin 4), j ≠ k → ∀ i, Fine S i → ∀ x y : Fin n,
    p ^ 2 * n / 2 ≤ ((univ.filter fun u => u ∈ Dm S i ∧ S.G x (mu S i u) ∧ ω (S.col x (mu S i u), j) = true ∧
      S.G u y ∧ ω (S.col u y, k) = true).card : ℝ)
  missedR : ∀ i, Fine S i → ∀ v, ((univ.filter fun x => x ∈ Xm S i ∧ S.G x v ∧ ω (S.col x v, 0) = true).card : ℝ) ≤
    2 * p * hm S i + 30 * log n
  missedC : ∀ i, Fine S i → ∀ u, ((univ.filter fun y => y ∈ Ym S i ∧ S.G u y ∧ ω (S.col u y, 3) = true).card : ℝ) ≤
    2 * p * hm S i + 30 * log n
  loadR : ∀ u, ∑ c, (weightR S u c : ℝ) * ind (c, 0) ω ≤ 4 * p * n * B
  loadC : ∀ v, ∑ c, (weightC S v c : ℝ) * ind (c, 3) ω ≤ 4 * p * n * B

/-- The numbers which the reserves need. -/
structure Num (n d b : ℕ) (p B : ℝ) : Prop where
  n1000 : 1000 ≤ n
  d9 : 9 * n ≤ 10 * d
  dn : d ≤ n
  bn : 100 * b ≤ n
  bB : (b : ℝ) ≤ B
  p0 : 0 < p
  p1 : p ≤ 1 / 10000
  p2 : 100000000 * log n ≤ p ^ 2 * n
  pB : 100 * log n ≤ p * B
  lg : 1 ≤ log n

/-- A family of events each of which has a small probability. -/
theorem fail_family {κ : Type*} [Fintype κ] {p ε : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (A : κ → (Fin (d + b) × Fin 4 → Bool) → Prop) (h : ∀ k, Pr (bern p) (A k) ≤ ε) :
    Pr (bern (d := d) (b := b) p) (fun ω => ∃ k ∈ (univ : Finset κ), A k ω) ≤ Fintype.card κ * ε := by
  refine (Pr_union (law_bern p0 p1) univ A).trans ((sum_le_sum fun k _ => h k).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem exp_small {n : ℕ} (n0 : 0 < n) {x : ℝ} (h : 10 * log n ≤ x) : exp (-x) ≤ 1 / (n : ℝ) ^ 10 := by
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have e : exp (-(10 * log n)) = 1 / (n : ℝ) ^ 10 := by
    rw [exp_neg, one_div, show (10 : ℝ) * log n = ((10 : ℕ) : ℝ) * log n by norm_num, exp_nat_mul, exp_log np]
  rw [← e]
  exact exp_le_exp.2 (by linarith)

/-- A sum of indicators of variables which are different for different elements. -/
theorem upper_ind {κ : Type} [DecidableEq κ] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (K : Finset κ)
    (f : κ → Fin (d + b) × Fin 4) (inj : Set.InjOn f K) {mu' t : ℝ} (m : p * K.card ≤ mu') :
    Pr (bern p) (fun ω => 2 * mu' + t ≤ ∑ k ∈ K, ind (f k) ω) ≤ exp (-t) := by
  have L := law_bern (d := d) (b := b) p0 p1
  have h := upper_tail L (K := K) (s := fun k => {f k}) (X := fun k => ind (f k)) (fun k _ => local_ind _)
    (fun k hk k' hk' ne => disjoint_singleton.2 fun e => ne (inj hk hk' e)) (M := 1) (mu := mu') (t := t) one_pos
    (fun k _ ω => by unfold ind; split_ifs <;> norm_num) (by
      rw [sum_congr rfl fun k _ => E_ind p0 p1 (f k), sum_const, nsmul_eq_mul, mul_comm]; exact m)
  rwa [div_one] at h

theorem sum_ind_card {κ : Type*} (K : Finset κ) (f : κ → Fin (d + b) × Fin 4) (ω : Fin (d + b) × Fin 4 → Bool) :
    ∑ k ∈ K, ind (f k) ω = ((K.filter fun k => ω (f k) = true).card : ℝ) := by
  unfold ind
  rw [sum_boole]

theorem exists_reserves {p B : ℝ} (N : Num n d b p B) : ∃ ω, Reserves S p B ω := by
  obtain ⟨n1000, d9, dn, bn, bB, p0, p1, p2, pB, lg⟩ := N
  have n0 : 0 < n := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have nR : (1000 : ℝ) ≤ n := by exact_mod_cast n1000
  have p1' : p ≤ 1 := by linarith
  have L := law_bern (d := d) (b := b) p0.le p1'
  have db : d + b ≤ 2 * n := by omega
  have pn : p ^ 2 * n ≤ p * n := mul_le_mul_of_nonneg_right (by nlinarith) np.le
  set ε : ℝ := 1 / (n : ℝ) ^ 10 with hε
  have ε0 : 0 ≤ ε := by positivity
  have pbn : (b : ℝ) * 100 ≤ n := by exact_mod_cast (show b * 100 ≤ n by omega)
  -- the number of reserved colours
  set A1 : (Fin (d + b) × Fin 4 → Bool) → Prop := fun ω =>
    2 * (405 / 100 * p * n) + 19 / 10 * p * n ≤ ∑ w, ind w ω with hA1
  have f1 : Pr (bern p) A1 ≤ ε := by
    have h := upper_ind (d := d) (b := b) p0.le p1' univ id (fun _ _ _ _ e => e)
      (mu' := 405 / 100 * p * n) (t := 19 / 10 * p * n) (by
        rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast
        have dr : (d : ℝ) ≤ n := by exact_mod_cast dn
        have := mul_le_mul_of_nonneg_left (show ((d : ℝ) + b) * 4 ≤ 405 / 100 * n by linarith) p0.le
        linarith)
    exact h.trans (exp_small n0 (by linarith))
  -- degrees in the reserves
  set A2 : Fin 4 × Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun z ω =>
    2 * (p * n) + p * n ≤ ∑ y ∈ univ.filter (fun y => S.G z.2 y), ind (S.col z.2 y, z.1) ω with hA2
  have f2 : ∀ z, Pr (bern p) (A2 z) ≤ ε := by
    intro z
    have h := upper_ind (d := d) (b := b) p0.le p1' (univ.filter fun y => S.G z.2 y) (fun y => (S.col z.2 y, z.1))
      (fun y hy y' hy' e => S.mr z.2 y y' (mem_filter.1 (mem_coe.1 hy)).2 (mem_filter.1 (mem_coe.1 hy')).2
        (Prod.mk.inj e).1) (mu' := p * n) (t := p * n) (by
        rw [S.row]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast dn) p0.le)
    exact h.trans (exp_small n0 (by linarith))
  set A2' : Fin 4 × Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun z ω =>
    2 * (p * n) + p * n ≤ ∑ x ∈ univ.filter (fun x => S.G x z.2), ind (S.col x z.2, z.1) ω with hA2'
  have f2' : ∀ z, Pr (bern p) (A2' z) ≤ ε := by
    intro z
    have h := upper_ind (d := d) (b := b) p0.le p1' (univ.filter fun x => S.G x z.2) (fun x => (S.col x z.2, z.1))
      (fun x hx x' hx' e => S.mc x x' z.2 (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hx')).2
        (Prod.mk.inj e).1) (mu' := p * n) (t := p * n) (by
        rw [S.cl]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast dn) p0.le)
    exact h.trans (exp_small n0 (by linarith))
  -- paths of length two
  set K3 : (Fin 4 × Fin 4) × Fin (d + b) × Fin n × Fin n → Finset (Fin n) := fun z =>
    univ.filter fun u => u ∈ Dm S z.2.1 ∧ S.G z.2.2.1 (mu S z.2.1 u) ∧ S.G u z.2.2.2 with hK3
  set A3 : (Fin 4 × Fin 4) × Fin (d + b) × Fin n × Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun z ω =>
    z.1.1 ≠ z.1.2 ∧ Fine S z.2.1 ∧ ∑ u ∈ K3 z, ind (S.col z.2.2.1 (mu S z.2.1 u), z.1.1) ω *
      ind (S.col u z.2.2.2, z.1.2) ω ≤ 5 * (7 / 10 * p ^ 2 * n) / 7 with hA3
  have f3 : ∀ z, Pr (bern p) (A3 z) ≤ ε := by
    rintro ⟨⟨j, k⟩, i, x, y⟩
    by_cases c : j ≠ k ∧ Fine S i
    swap
    · refine le_trans (le_of_eq ?_) ε0
      refine sum_eq_zero fun ω _ => ?_
      simp only
      rw [if_neg (fun h : A3 ((j, k), i, x, y) ω => c ⟨h.1, h.2.1⟩), mul_zero]
    obtain ⟨jk, fine⟩ := c
    set K := K3 ((j, k), i, x, y) with hK
    have mem : ∀ u ∈ K, u ∈ Dm S i ∧ S.G x (mu S i u) ∧ S.G u y := fun u hu => (mem_filter.1 hu).2
    have big : (7 : ℝ) / 10 * n ≤ K.card := by
      have h1 : n ≤ K.card + (Xm S i).card + (univ.filter fun u => ¬S.G x (mu S i u) ∧ u ∈ Dm S i).card +
          (univ.filter fun u => ¬S.G u y).card := by
        have cover : (univ : Finset (Fin n)) ⊆ K ∪ Xm S i ∪ (univ.filter fun u => ¬S.G x (mu S i u) ∧ u ∈ Dm S i) ∪
            univ.filter fun u => ¬S.G u y := by
          intro u _
          simp only [mem_union, hK, hK3, Xm, mem_compl, mem_filter, mem_univ, true_and]
          by_cases a : u ∈ Dm S i
          swap
          · exact Or.inl (Or.inl (Or.inr a))
          by_cases c1 : S.G x (mu S i u)
          swap
          · exact Or.inl (Or.inr ⟨c1, a⟩)
          by_cases c2 : S.G u y
          · exact Or.inl (Or.inl (Or.inl ⟨a, c1, c2⟩))
          · exact Or.inr c2
        have h := card_le_card cover
        rw [card_univ, Fintype.card_fin] at h
        exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have h2 : (univ.filter fun u => ¬S.G x (mu S i u) ∧ u ∈ Dm S i).card ≤ n - d := by
        have c : (univ.filter fun u => ¬S.G x (mu S i u) ∧ u ∈ Dm S i).card ≤
            (univ.filter fun v => ¬S.G x v).card := by
          refine card_le_card_of_injOn (mu S i) (fun u hu => ?_) fun u hu u' hu' e => ?_
          · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hu)).2.1⟩)
          · exact mu_inj S i (mem_coe.2 (mem_filter.1 (mem_coe.1 hu)).2.2)
              (mem_coe.2 (mem_filter.1 (mem_coe.1 hu')).2.2) e
        have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun v => S.G x v)
        rw [S.row, card_univ, Fintype.card_fin] at s
        omega
      have h3 : (univ.filter fun u => ¬S.G u y).card ≤ n - d := by
        have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun u => S.G u y)
        rw [S.cl, card_univ, Fintype.card_fin] at s
        omega
      have h4 : (Xm S i).card = hm S i := rfl
      have h5 : 100000 * hm S i ≤ n := fine
      have h6 : 7 * n ≤ 10 * K.card := by omega
      have h7 : (7 : ℝ) * n ≤ 10 * K.card := by exact_mod_cast h6
      linarith
    set w1 : Fin n → Fin (d + b) × Fin 4 := fun u => (S.col x (mu S i u), j) with hw1
    set w2 : Fin n → Fin (d + b) × Fin 4 := fun u => (S.col u y, k) with hw2
    have inj1 : ∀ u ∈ K, ∀ u' ∈ K, w1 u = w1 u' → u = u' := by
      intro u hu u' hu' e
      have e1 := (Prod.mk.inj e).1
      have e2 := S.mr x _ _ (mem u hu).2.1 (mem u' hu').2.1 e1
      exact mu_inj S i (mem u hu).1 (mem u' hu').1 e2
    have inj2 : ∀ u ∈ K, ∀ u' ∈ K, w2 u = w2 u' → u = u' := fun u hu u' hu' e =>
      S.mc u u' y (mem u hu).2.2 (mem u' hu').2.2 (Prod.mk.inj e).1
    have ne12 : ∀ u u', w1 u ≠ w2 u' := fun u u' e => jk (Prod.mk.inj e).2
    have loc : ∀ u ∈ K, Local {w1 u, w2 u} fun ω => ind (w1 u) ω * ind (w2 u) ω := by
      intro u _ ω ω' h
      simp only [ind, h (w1 u) (mem_insert_self _ _), h (w2 u) (mem_insert_of_mem (mem_singleton_self _))]
    have dis : (K : Set (Fin n)).PairwiseDisjoint fun u => ({w1 u, w2 u} : Finset _) := by
      intro u hu u' hu' ne
      refine disjoint_left.2 fun w h h' => ne ?_
      simp only [mem_insert, mem_singleton] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact inj1 u hu u' hu' (h.symm.trans h')
      · exact absurd (h.symm.trans h') (ne12 u u')
      · exact absurd (h'.symm.trans h) (ne12 u' u)
      · exact inj2 u hu u' hu' (h.symm.trans h')
    have mean : ∀ u ∈ K, E (bern p) (fun ω => ind (w1 u) ω * ind (w2 u) ω) = p ^ 2 := by
      intro u _
      rw [E_indep L (local_ind _) (local_ind _) (disjoint_singleton.2 (ne12 u u)), E_ind p0.le p1',
        E_ind p0.le p1', sq]
    have h := lower_tail L (K := K) (s := fun u => {w1 u, w2 u}) (X := fun u ω => ind (w1 u) ω * ind (w2 u) ω) loc dis
      (mu := 7 / 10 * p ^ 2 * n) (by positivity)
      (fun u _ ω => by unfold ind; split_ifs <;> norm_num) (by
        rw [sum_congr rfl mean, sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right big (sq_nonneg p)
        linarith)
    have h' : Pr (bern p) (fun ω => ∑ u ∈ K, ind (w1 u) ω * ind (w2 u) ω ≤ 5 * (7 / 10 * p ^ 2 * n) / 7) ≤ ε :=
      h.trans (exp_small n0 (by linarith))
    refine le_trans ?_ h'
    refine E_mono L fun ω => ?_
    split_ifs with a c
    · exact le_rfl
    · exact absurd a.2.2 c
    all_goals norm_num
  -- missed rows and columns
  set K4 : Fin (d + b) × Fin n → Finset (Fin n) := fun z => univ.filter fun x => x ∈ Xm S z.1 ∧ S.G x z.2 with hK4
  set A4 : Fin (d + b) × Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun z ω =>
    2 * (p * hm S z.1) + 30 * log n ≤ ∑ x ∈ K4 z, ind (S.col x z.2, 0) ω with hA4
  have f4 : ∀ z, Pr (bern p) (A4 z) ≤ ε := by
    intro z
    have h := upper_ind (d := d) (b := b) p0.le p1' (K4 z) (fun x => (S.col x z.2, 0))
      (fun x hx x' hx' e => S.mc x x' z.2 (mem_filter.1 (mem_coe.1 hx)).2.2 (mem_filter.1 (mem_coe.1 hx')).2.2
        (Prod.mk.inj e).1) (mu' := p * hm S z.1) (t := 30 * log n) (by
        refine mul_le_mul_of_nonneg_left ?_ p0.le
        have c : (K4 z).card ≤ (Xm S z.1).card := card_le_card fun x (hx : x ∈ K4 z) => by
          rw [hK4] at hx
          exact (mem_filter.1 hx).2.1
        unfold hm
        exact_mod_cast c)
    exact h.trans (exp_small n0 (by linarith))
  set K5 : Fin (d + b) × Fin n → Finset (Fin n) := fun z => univ.filter fun y => y ∈ Ym S z.1 ∧ S.G z.2 y with hK5
  set A5 : Fin (d + b) × Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun z ω =>
    2 * (p * hm S z.1) + 30 * log n ≤ ∑ y ∈ K5 z, ind (S.col z.2 y, 3) ω with hA5
  have f5 : ∀ z, Pr (bern p) (A5 z) ≤ ε := by
    intro z
    have h := upper_ind (d := d) (b := b) p0.le p1' (K5 z) (fun y => (S.col z.2 y, 3))
      (fun y hy y' hy' e => S.mr z.2 y y' (mem_filter.1 (mem_coe.1 hy)).2.2 (mem_filter.1 (mem_coe.1 hy')).2.2
        (Prod.mk.inj e).1) (mu' := p * hm S z.1) (t := 30 * log n) (by
        refine mul_le_mul_of_nonneg_left ?_ p0.le
        have : (K5 z).card ≤ (Ym S z.1).card := card_le_card fun y (hy : y ∈ K5 z) => by
          rw [hK5] at hy
          exact (mem_filter.1 hy).2.1
        rw [card_Ym] at this
        unfold hm
        exact_mod_cast this)
    exact h.trans (exp_small n0 (by linarith))
  -- the loads at a row or a column
  have total : ∀ W : Fin (d + b) → ℕ, (∀ c, W c ≤ d + b) → ∑ c, W c ≤ n * b → ∀ j : Fin 4,
      Pr (bern p) (fun ω => 2 * (p * n * B) + 2 * (p * n * B) ≤ ∑ c, (W c : ℝ) * ind (c, j) ω) ≤ ε := by
    intro W Wb Ws j
    have h := upper_tail L (K := (univ : Finset (Fin (d + b)))) (s := fun c => {(c, j)})
      (X := fun c ω => (W c : ℝ) * ind (c, j) ω)
      (fun c _ ω ω' h => by simp only [ind, h (c, j) (mem_singleton_self _)])
      (fun c _ c' _ ne => disjoint_singleton.2 fun e => ne (Prod.mk.inj e).1)
      (M := 2 * n) (mu := p * n * B) (t := 2 * (p * n * B)) (by positivity)
      (fun c _ ω => by
        have q : (W c : ℝ) ≤ 2 * n := by exact_mod_cast (Wb c).trans db
        unfold ind
        split_ifs
        · rw [mul_one]; exact ⟨Nat.cast_nonneg _, q⟩
        · rw [mul_zero]; exact ⟨le_rfl, by positivity⟩) (by
        have e : ∀ c : Fin (d + b), E (bern p) (fun ω => (W c : ℝ) * ind (c, j) ω) = (W c : ℝ) * p := fun c => by
          rw [E_mul_const, E_ind p0.le p1']
        rw [sum_congr rfl fun c _ => e c, ← sum_mul]
        have q : ∑ c, (W c : ℝ) ≤ n * B := by
          have q' : ∑ c, (W c : ℝ) ≤ n * b := by exact_mod_cast Ws
          exact q'.trans (mul_le_mul_of_nonneg_left bB np.le)
        have := mul_le_mul_of_nonneg_right q p0.le
        linarith)
    have e : 2 * (p * n * B) / (2 * (n : ℝ)) = p * B := by
      have := np.ne'
      field_simp
    rw [e] at h
    exact h.trans (exp_small n0 (by linarith))
  have demands : ∀ (P : Fin (d + b) × Fin n → Prop) [DecidablePred P], (∀ q, P q → q.2 ∈ Xm S q.1) →
      ((univ ×ˢ univ).filter P).card ≤ n * b := by
    intro P _ h
    have c : ((univ ×ˢ univ).filter P).card ≤ (univ.filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1).card :=
      card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, h q (mem_filter.1 hq).2⟩
    have e : (univ.filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1).card = ∑ i, hm S i := by
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      unfold hm
      simp
    rw [e, sum_hm] at c
    exact c
  have WR : ∀ u, (∀ c, weightR S u c ≤ d + b) ∧ ∑ c, weightR S u c ≤ n * b := by
    intro u
    constructor
    · intro c
      unfold weightR
      have h := card_le_card_of_injOn (s := (univ ×ˢ univ).filter fun q : Fin (d + b) × Fin n =>
          q.2 ∈ Xm S q.1 ∧ u ∈ Dm S q.1 ∧ S.G q.2 (mu S q.1 u) ∧ S.col q.2 (mu S q.1 u) = c)
        (t := (univ : Finset (Fin (d + b)))) Prod.fst (fun _ _ => mem_univ _) (fun q hq q' hq' e => by
          have a := (mem_filter.1 (mem_coe.1 hq)).2
          have a' := (mem_filter.1 (mem_coe.1 hq')).2
          obtain ⟨i, x⟩ := q
          obtain ⟨i', x'⟩ := q'
          simp only at e a a' ⊢
          subst e
          exact Prod.ext rfl (S.mc x x' _ a.2.2.1 a'.2.2.1 (a.2.2.2.trans a'.2.2.2.symm)))
      rwa [card_univ, Fintype.card_fin] at h
    · have s : ∑ c, weightR S u c ≤ ((univ ×ˢ univ).filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1).card := by
        unfold weightR
        rw [← card_biUnion]
        · refine card_le_card fun q hq => ?_
          obtain ⟨c, -, h⟩ := mem_biUnion.1 hq
          obtain ⟨a, b'⟩ := mem_filter.1 h
          exact mem_filter.2 ⟨a, b'.1⟩
        · intro c _ c' _ ne
          refine disjoint_left.2 fun q h h' => ne ?_
          exact (mem_filter.1 h).2.2.2.2.symm.trans (mem_filter.1 h').2.2.2.2
      exact s.trans (demands _ fun q h => h)
  have WC : ∀ v, (∀ c, weightC S v c ≤ d + b) ∧ ∑ c, weightC S v c ≤ n * b := by
    intro v
    have partner : ∀ (i : Fin (d + b)) (u u' : Fin n), u ∈ Dm S i → u' ∈ Dm S i → mu S i u = v → mu S i u' = v →
        u = u' := fun i u u' h h' e e' => mu_inj S i h h' (e.trans e'.symm)
    constructor
    · intro c
      unfold weightC
      have h := card_le_card_of_injOn (s := (univ ×ˢ univ).filter fun q : Fin (d + b) × Fin n =>
          q.2 ∈ Xm S q.1 ∧ ∃ u ∈ Dm S q.1, mu S q.1 u = v ∧ S.G u (phi S q.1 q.2) ∧ S.col u (phi S q.1 q.2) = c)
        (t := (univ : Finset (Fin (d + b)))) Prod.fst (fun _ _ => mem_univ _) (fun q hq q' hq' e => by
          have a := (mem_filter.1 (mem_coe.1 hq)).2
          have a' := (mem_filter.1 (mem_coe.1 hq')).2
          obtain ⟨i, x⟩ := q
          obtain ⟨i', x'⟩ := q'
          simp only at e a a' ⊢
          subst e
          obtain ⟨xm, u, uD, uv, g, cc⟩ := a
          obtain ⟨xm', u', uD', uv', g', cc'⟩ := a'
          have uu := partner i u u' uD uD' uv uv'
          subst uu
          have yy := S.mr u _ _ g g' (cc.trans cc'.symm)
          exact Prod.ext rfl (phi_inj S i (mem_coe.2 xm) (mem_coe.2 xm') yy))
      rwa [card_univ, Fintype.card_fin] at h
    · have s : ∑ c, weightC S v c ≤ ((univ ×ˢ univ).filter fun q : Fin (d + b) × Fin n => q.2 ∈ Xm S q.1).card := by
        unfold weightC
        rw [← card_biUnion]
        · refine card_le_card fun q hq => ?_
          obtain ⟨c, -, h⟩ := mem_biUnion.1 hq
          obtain ⟨a, b'⟩ := mem_filter.1 h
          exact mem_filter.2 ⟨a, b'.1⟩
        · intro c _ c' _ ne
          refine disjoint_left.2 fun q h h' => ne ?_
          obtain ⟨-, u, uD, uv, -, cc⟩ := (mem_filter.1 h).2
          obtain ⟨-, u', uD', uv', -, cc'⟩ := (mem_filter.1 h').2
          have uu := partner q.1 u u' uD uD' uv uv'
          subst uu
          exact cc.symm.trans cc'
      exact s.trans (demands _ fun q h => h)
  set A6 : Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun u ω =>
    2 * (p * n * B) + 2 * (p * n * B) ≤ ∑ c, (weightR S u c : ℝ) * ind (c, 0) ω with hA6
  have f6 : ∀ u, Pr (bern p) (A6 u) ≤ ε := fun u => total _ (WR u).1 (WR u).2 0
  set A7 : Fin n → (Fin (d + b) × Fin 4 → Bool) → Prop := fun v ω =>
    2 * (p * n * B) + 2 * (p * n * B) ≤ ∑ c, (weightC S v c : ℝ) * ind (c, 3) ω with hA7
  have f7 : ∀ v, Pr (bern p) (A7 v) ≤ ε := fun v => total _ (WC v).1 (WC v).2 3
  -- one outcome avoids everything
  set Bad : (Fin (d + b) × Fin 4 → Bool) → Prop := fun ω => A1 ω ∨ (∃ z ∈ univ, A2 z ω) ∨ (∃ z ∈ univ, A3 z ω) ∨
    (∃ z ∈ univ, A4 z ω) ∨ (∃ z ∈ univ, A5 z ω) ∨ (∃ z ∈ univ, A6 z ω) ∨ (∃ z ∈ univ, A7 z ω) ∨ ∃ z ∈ univ, A2' z ω with hBad
  have U : ∀ X Y : (Fin (d + b) × Fin 4 → Bool) → Prop,
      Pr (bern p) (fun ω => X ω ∨ Y ω) ≤ Pr (bern p) X + Pr (bern p) Y := by
    intro X Y
    unfold Pr
    rw [← E_add]
    refine E_mono L fun ω => ?_
    by_cases a : X ω <;> by_cases c : Y ω <;> simp [a, c]
  have small : Pr (bern p) Bad < 1 := by
    have h := (U _ _).trans (add_le_add f1 ((U _ _).trans (add_le_add (fail_family p0.le p1' A2 f2)
      ((U _ _).trans (add_le_add (fail_family p0.le p1' A3 f3) ((U _ _).trans (add_le_add
      (fail_family p0.le p1' A4 f4) ((U _ _).trans (add_le_add (fail_family p0.le p1' A5 f5)
      ((U _ _).trans (add_le_add (fail_family p0.le p1' A6 f6) ((U _ _).trans (add_le_add (fail_family p0.le p1' A7 f7)
        (fail_family p0.le p1' A2' f2'))))))))))))))
    refine lt_of_le_of_lt h ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have dbR : (d : ℝ) + b ≤ 2 * n := by exact_mod_cast db
    have D0 : (0 : ℝ) ≤ (d : ℝ) + b := by positivity
    have a3 : (4 : ℝ) * 4 * (((d : ℝ) + b) * (n * n)) ≤ 32 * (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right dbR (mul_nonneg np.le np.le)
      nlinarith
    have a4 : ((d : ℝ) + b) * n ≤ 2 * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right dbR np.le
      nlinarith
    have n2 : (n : ℝ) ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have n1 : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have one : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ (by linarith)
    have tot : 100 * (n : ℝ) ^ 3 * ε < 1 := by
      have e : 100 * (n : ℝ) ^ 3 * ε = 100 / (n : ℝ) ^ 7 := by
        rw [hε]
        have := np.ne'
        field_simp
      rw [e, div_lt_one (by positivity)]
      calc (100 : ℝ) < n := by linarith
        _ ≤ n ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
    have t2 := mul_le_mul_of_nonneg_right (show (4 : ℝ) * n ≤ 4 * n ^ 3 by linarith) ε0
    have t3 := mul_le_mul_of_nonneg_right a3 ε0
    have t4 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + b) * n ≤ 2 * n ^ 3 by linarith) ε0
    have t6 := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ n ^ 3 from n1) ε0
    have t1 := mul_le_mul_of_nonneg_right one ε0
    have z : 0 ≤ (n : ℝ) ^ 3 * ε := mul_nonneg (by positivity) ε0
    nlinarith
  obtain ⟨ω, -, good⟩ := exists_good L (A := fun ω => ¬Bad ω) (by simpa only [not_not] using small)
  simp only [hBad, not_or, not_exists, not_and, mem_univ, forall_true_left] at good
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := good
  refine ⟨ω, ?_, fun j x => ?_, fun j y => ?_, fun j k jk i fine x y => ?_, fun i _ v => ?_, fun i _ u => ?_, fun u => ?_,
    fun v => ?_⟩
  · have le : ((univ.filter fun c : Fin (d + b) => ∃ j, ω (c, j) = true).card : ℝ) ≤ ∑ w, ind w ω := by
      have e := sum_ind_card (d := d) (b := b) univ id ω
      simp only [id_eq] at e
      rw [e]
      refine Nat.cast_le.2 ?_
      have sub : (univ.filter fun c : Fin (d + b) => ∃ j, ω (c, j) = true) ⊆
          (univ.filter fun w => ω w = true).image Prod.fst := by
        intro c hc
        obtain ⟨j, h⟩ := (mem_filter.1 hc).2
        exact mem_image.2 ⟨(c, j), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
      exact (card_le_card sub).trans card_image_le
    have h := not_le.1 g1
    linarith
  · have h := not_le.1 (g2 (j, x))
    rw [sum_ind_card (univ.filter fun y => S.G x y) (fun y => (S.col x y, j)), filter_filter] at h
    linarith
  · have h := not_le.1 (g8 (j, y))
    rw [sum_ind_card (univ.filter fun x => S.G x y) (fun x => (S.col x y, j)), filter_filter] at h
    linarith
  · have h : ¬∑ u ∈ K3 ((j, k), i, x, y), ind (S.col x (mu S i u), j) ω * ind (S.col u y, k) ω ≤
        5 * (7 / 10 * p ^ 2 * n) / 7 := fun c => g3 ((j, k), i, x, y) ⟨jk, fine, c⟩
    have h' := not_le.1 h
    have e : ∑ u ∈ K3 ((j, k), i, x, y), ind (S.col x (mu S i u), j) ω * ind (S.col u y, k) ω =
        ((univ.filter fun u => u ∈ Dm S i ∧ S.G x (mu S i u) ∧ ω (S.col x (mu S i u), j) = true ∧
          S.G u y ∧ ω (S.col u y, k) = true).card : ℝ) := by
      have t : ∀ u, ind (S.col x (mu S i u), j) ω * ind (S.col u y, k) ω =
          if ω (S.col x (mu S i u), j) = true ∧ ω (S.col u y, k) = true then (1 : ℝ) else 0 := fun u => by
        unfold ind
        by_cases a : ω (S.col x (mu S i u), j) = true <;> by_cases c : ω (S.col u y, k) = true <;> simp [a, c]
      rw [sum_congr rfl fun u _ => t u, sum_boole, hK3]
      simp only
      rw [filter_filter]
      congr 2
      exact filter_congr fun u _ => ⟨fun ⟨⟨a, c, e⟩, f, g⟩ => ⟨a, c, f, e, g⟩,
        fun ⟨a, c, f, e, g⟩ => ⟨⟨a, c, e⟩, f, g⟩⟩
    rw [e] at h'
    linarith
  · have h := not_le.1 (g4 (i, v))
    rw [sum_ind_card (K4 (i, v)) (fun x => (S.col x v, 0))] at h
    have e : (K4 (i, v)).filter (fun x => ω (S.col x v, 0) = true) =
        univ.filter fun x => x ∈ Xm S i ∧ S.G x v ∧ ω (S.col x v, 0) = true := by
      rw [hK4]
      simp only
      rw [filter_filter]
      exact filter_congr fun x _ => and_assoc
    rw [e] at h
    linarith
  · have h := not_le.1 (g5 (i, u))
    rw [sum_ind_card (K5 (i, u)) (fun y => (S.col u y, 3))] at h
    have e : (K5 (i, u)).filter (fun y => ω (S.col u y, 3) = true) =
        univ.filter fun y => y ∈ Ym S i ∧ S.G u y ∧ ω (S.col u y, 3) = true := by
      rw [hK5]
      simp only
      rw [filter_filter]
      exact filter_congr fun y _ => and_assoc
    rw [e] at h
    linarith
  · have h := not_le.1 (g6 u)
    linarith
  · have h := not_le.1 (g7 v)
    linarith

end Spectrum.Rep
