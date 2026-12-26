module

public import Variance.Mean.Sg
public import Intercalates.Lemma2C
public import Intercalates.Opposite.Any
public import Intercalates.Opposite.Increment
public import Intercalates.Squares.Main

@[expose] public section

/-!
# Proposition 4, the conditional means are concentrated at the scale `n` (`StepMean`)

`B_A = (det + V_A) (1 - 1/n) / j² + O(1)`; `V_A' = b V_A + ι 2 K / j² + det + O(n) + D^V`,
`K' = a K + det + O(n²) + D^K`; the noises are subgaussian with variances `O(n³)`, `O(n⁵)` by `RowMgf`. A backward
recursion solves the system.
-/

namespace Variance.Mean

open Finset Equiv Intercalates Intercalates.Squares
open Schedules (Kern)

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

/-! ## The five parts of the columns -/

def part (n p : ℕ) : Finset (Fin n) := univ.filter fun c => c.val % 5 = p

theorem card_part (p : ℕ) : (part n p).card ≤ n / 5 + 1 := by
  have sub : (part n p).image Fin.val ⊆ (range (n / 5 + 1)).image fun k => p + 5 * k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have r := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / 5, mem_range.2 ?_, by rw [← r]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at this

theorem two_parts (hn : 20 ≤ n) (p q : ℕ) : 2 * (part n p ∪ part n q).card ≤ n := by
  have a := card_union_le (part n p) (part n q)
  have b := card_part (n := n) p
  have c := card_part (n := n) q
  omega

theorem sum_parts (g : Fin n → ℝ) : ∑ c, g c = ∑ p : Fin 5, ∑ c ∈ part n p, g c := by
  rw [← sum_fiberwise_of_maps_to (g := fun c : Fin n => (⟨c.val % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5))
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  unfold part
  exact filter_congr fun c _ => Fin.ext_iff

theorem sum_parts2 (g : Fin n → Fin n → ℝ) :
    ∑ c, ∑ d, g c d = ∑ x : Fin 5 × Fin 5, ∑ c ∈ part n x.1, ∑ d ∈ part n x.2, g c d := by
  rw [sum_parts (fun c => ∑ d, g c d), Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only
  rw [sum_comm (s := univ) (t := part n p)]
  refine sum_congr rfl fun c _ => ?_
  exact sum_parts _

/-! ## Lipschitz functions -/

theorem lip_col (D : Finset (Fin n)) (g : Fin n → Fin n → ℝ) {M : ℝ} (g0 : ∀ c s, 0 ≤ g c s) (gM : ∀ c s, g c s ≤ M)
    (σ τ : Perm (Fin n)) : |(∑ c ∈ D, g c (σ c)) - ∑ c ∈ D, g c (τ c)| ≤ M * (D.filter fun c => σ c ≠ τ c).card := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : M * ((D.filter fun c => σ c ≠ τ c).card : ℝ) = ∑ c ∈ D, if σ c ≠ τ c then M else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [e]
  refine sum_le_sum fun c _ => ?_
  split_ifs with q
  · exact abs_le.2 ⟨by linarith [g0 c (σ c), gM c (τ c)], by linarith [gM c (σ c), g0 c (τ c)]⟩
  · rw [not_not.1 q, sub_self, abs_zero]

theorem lip_pair (D1 D2 : Finset (Fin n)) (w : Fin n → Fin n → Fin n → Fin n → ℝ) {K : ℝ} (K0 : 0 ≤ K)
    (w0 : ∀ c d x y, 0 ≤ w c d x y) (row : ∀ σ : Perm (Fin n), ∀ c, ∑ d, w c d (σ c) (σ d) ≤ K)
    (col : ∀ σ : Perm (Fin n), ∀ d, ∑ c, w c d (σ c) (σ d) ≤ K) (σ τ : Perm (Fin n)) :
    |(∑ c ∈ D1, ∑ d ∈ D2, w c d (σ c) (σ d)) - ∑ c ∈ D1, ∑ d ∈ D2, w c d (τ c) (τ d)| ≤
      4 * K * ((D1 ∪ D2).filter fun c => σ c ≠ τ c).card := by
  set Δ := (D1 ∪ D2).filter fun c => σ c ≠ τ c with hΔ
  set z : Fin n → Fin n → ℝ := fun c d => w c d (σ c) (σ d) + w c d (τ c) (τ d) with hz
  have z0 : ∀ c d, 0 ≤ z c d := fun c d => add_nonneg (w0 _ _ _ _) (w0 _ _ _ _)
  have point : ∀ c ∈ D1, ∀ d ∈ D2, |w c d (σ c) (σ d) - w c d (τ c) (τ d)| ≤
      (if c ∈ Δ then z c d else 0) + (if d ∈ Δ then z c d else 0) := by
    intro c hc d hd
    have a : (0 : ℝ) ≤ if c ∈ Δ then z c d else 0 := by split_ifs <;> [exact z0 _ _; exact le_rfl]
    have b : (0 : ℝ) ≤ if d ∈ Δ then z c d else 0 := by split_ifs <;> [exact z0 _ _; exact le_rfl]
    have le : |w c d (σ c) (σ d) - w c d (τ c) (τ d)| ≤ z c d :=
      abs_le.2 ⟨by linarith [w0 c d (σ c) (σ d), show z c d = _ from rfl],
        by linarith [w0 c d (τ c) (τ d), show z c d = _ from rfl]⟩
    by_cases q : c ∈ Δ
    · rw [if_pos q] at a ⊢; linarith
    by_cases r : d ∈ Δ
    · rw [if_pos r] at b ⊢; linarith
    have e1 : σ c = τ c := by
      by_contra ne
      exact q (mem_filter.2 ⟨mem_union_left _ hc, ne⟩)
    have e2 : σ d = τ d := by
      by_contra ne
      exact r (mem_filter.2 ⟨mem_union_right _ hd, ne⟩)
    rw [e1, e2, sub_self, abs_zero]
    exact add_nonneg a b
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ c ∈ D1, |(∑ d ∈ D2, w c d (σ c) (σ d)) - ∑ d ∈ D2, w c d (τ c) (τ d)| ≤
      ∑ c ∈ D1, ∑ d ∈ D2, ((if c ∈ Δ then z c d else 0) + (if d ∈ Δ then z c d else 0)) := by
    refine sum_le_sum fun c hc => ?_
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => point c hc d hd)
  refine h1.trans ?_
  have A : ∑ c ∈ D1, ∑ d ∈ D2, (if c ∈ Δ then z c d else 0) ≤ 2 * K * Δ.card := by
    have each : ∀ c ∈ D1, ∑ d ∈ D2, (if c ∈ Δ then z c d else 0) ≤ if c ∈ Δ then 2 * K else 0 := by
      intro c _
      by_cases q : c ∈ Δ
      swap
      · simp [q]
      simp only [if_pos q]
      refine (sum_le_univ_sum_of_nonneg fun d => z0 c d).trans ?_
      simp only [hz]
      rw [sum_add_distrib, two_mul]
      exact add_le_add (row σ c) (row τ c)
    refine (sum_le_sum each).trans ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card inter_subset_right)) (by linarith)
  have B : ∑ c ∈ D1, ∑ d ∈ D2, (if d ∈ Δ then z c d else 0) ≤ 2 * K * Δ.card := by
    rw [sum_comm]
    have each : ∀ d ∈ D2, ∑ c ∈ D1, (if d ∈ Δ then z c d else 0) ≤ if d ∈ Δ then 2 * K else 0 := by
      intro d _
      by_cases q : d ∈ Δ
      swap
      · simp [q]
      simp only [if_pos q]
      refine (sum_le_univ_sum_of_nonneg fun c => z0 c d).trans ?_
      simp only [hz]
      rw [sum_add_distrib, two_mul]
      exact add_le_add (col σ d) (col τ d)
    refine (sum_le_sum each).trans ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card inter_subset_right)) (by linarith)
  simp only [sum_add_distrib]
  linarith

/-! ## One row -/

/-- The conclusion of `RowMgf` for a given host. -/
def Row (G : Fin n → Fin n → Prop) [DecidableRel G] (C : ℝ) : Prop :=
  ∀ D : Finset (Fin n), 2 * D.card ≤ n → ∀ (φ : Perm (Fin n) → ℝ) (L : ℝ), 0 ≤ L →
    (∀ σ τ : Perm (Fin n), |φ σ - φ τ| ≤ L * (D.filter fun c => σ c ≠ τ c).card) → SG G φ (C * (L ^ 2 * n))

theorem sg_col {C : ℝ} (C0 : 0 ≤ C) (row : Row G C) (hn : 20 ≤ n) (g : Fin n → Fin n → ℝ) {M : ℝ} (M0 : 0 ≤ M)
    (g0 : ∀ c s, 0 ≤ g c s) (gM : ∀ c s, g c s ≤ M) :
    SG G (fun σ => ∑ c, g c (σ c)) (25 * (C * (M ^ 2 * n))) := by
  have each : ∀ p ∈ (univ : Finset (Fin 5)), SG G (fun σ => ∑ c ∈ part n p, g c (σ c)) (C * (M ^ 2 * n)) := by
    intro p _
    have h := two_parts hn p p
    rw [union_idempotent] at h
    exact row _ h _ M M0 (lip_col _ g g0 gM)
  have h := sg_sum (G := G) univ univ_nonempty _ each
  rw [card_univ, Fintype.card_fin] at h
  refine sg_congr (fun σ _ => (sum_parts _).symm) (sg_mono h (le_of_eq (by norm_num)))

theorem sg_pair {C : ℝ} (C0 : 0 ≤ C) (row' : Row G C) (hn : 20 ≤ n) (w : Fin n → Fin n → Fin n → Fin n → ℝ)
    {K : ℝ} (K0 : 0 ≤ K) (w0 : ∀ c d x y, 0 ≤ w c d x y) (row : ∀ σ : Perm (Fin n), ∀ c, ∑ d, w c d (σ c) (σ d) ≤ K)
    (col : ∀ σ : Perm (Fin n), ∀ d, ∑ c, w c d (σ c) (σ d) ≤ K) :
    SG G (fun σ => ∑ c, ∑ d, w c d (σ c) (σ d)) (625 * (C * ((4 * K) ^ 2 * n))) := by
  have each : ∀ x ∈ (univ : Finset (Fin 5 × Fin 5)),
      SG G (fun σ => ∑ c ∈ part n x.1, ∑ d ∈ part n x.2, w c d (σ c) (σ d)) (C * ((4 * K) ^ 2 * n)) := by
    intro x _
    exact row' _ (two_parts hn _ _) _ (4 * K) (by linarith) (lip_pair _ _ w K0 w0 row col)
  have h := sg_sum (G := G) univ univ_nonempty _ each
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h
  refine sg_congr (fun σ _ => (sum_parts2 _).symm) (sg_mono h (le_of_eq (by norm_num)))

/-! ## The noises -/

variable {A : Finset ℕ} {h : List (Perm (Fin n))}

/-- The increment of `K`. -/
noncomputable def XK (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ := Pst (hostG h) σ + coll (hostG h) σ

/-- The increment of `V_A`. -/
noncomputable def XV (A : Finset ℕ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ :=
  (∑ c, (cA A h (c, σ c) : ℝ)) + YA A h σ + (if h.length ∈ A then (1 : ℝ) else 0) * coll (hostG h) σ

theorem noises {C : ℝ} (C0 : 0 ≤ C) (row : Row (hostG h) C) (hn : 1000 ≤ n) (hh : Rect h) (hl : 1000 * h.length ≤ n) :
    SG (hostG h) (XK h) (10000 * (C * (n : ℝ) ^ 5)) ∧ SG (hostG h) (XV A h) (40000 * (C * (n : ℝ) ^ 3)) := by
  have host := isHost_of_rect hh
  set t := h.length with ht
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have tn : (1000 : ℝ) * t ≤ n := by exact_mod_cast hl
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have n35 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ n1 (by norm_num)
  have fr0 := fun c s => fr_nonneg (G := hostG h) c s
  have fr1 := fun c s => fr_le_one (G := hostG h) c s
  -- the paths
  have sP : SG (hostG h) (Pst (hostG h)) (25 * (C * (n : ℝ) ^ 5)) := by
    have p3le : ∀ c s, p3 (hostG h) c s ≤ (t : ℝ) ^ 2 := by
      intro c s
      unfold p3
      have c2le : ∀ d, c2 (hostG h) c d ≤ (t : ℝ) := by
        intro d
        unfold c2
        rw [← sum_row host c]
        exact sum_le_sum fun x _ => mul_le_of_le_one_right (fr0 _ _) (fr1 _ _)
      refine (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (c2le d) (fr0 d s)).trans (le_of_eq ?_)
      rw [← mul_sum, sum_col host, sq]
    have s := sg_col C0 row (by omega) (p3 (hostG h)) (M := (t : ℝ) ^ 2) (sq_nonneg _)
      (fun c s => p3_nonneg c s) p3le
    refine sg_mono s ?_
    have a : ((t : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) ^ 4 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ t0 (by linarith) 4
    have b : ((t : ℝ) ^ 2) ^ 2 * n ≤ (n : ℝ) ^ 5 := by
      rw [pow_succ (n : ℝ) 4]; exact mul_le_mul_of_nonneg_right a n0.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b C0) (by norm_num)
  have aAt : aA A t ≤ (t : ℝ) := aA_le A t
  have a0 : 0 ≤ aA A t := aA_nonneg _ _
  -- the entries of `c_A`
  have sQ : SG (hostG h) (fun σ => ∑ c, (cA A h (c, σ c) : ℝ)) (25 * (C * (n : ℝ) ^ 3)) := by
    have s := sg_col C0 row (by omega) (fun c x => (cA A h (c, x) : ℝ)) (M := (t : ℝ)) t0
      (fun _ _ => Nat.cast_nonneg _) (fun c x => (Cov.cA_le _).trans aAt)
    refine sg_mono s ?_
    have b : (t : ℝ) ^ 2 * n ≤ (n : ℝ) ^ 3 := by
      rw [pow_succ (n : ℝ) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 (by linarith) 2) n0.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b C0) (by norm_num)
  have size : ∀ K : ℝ, 0 ≤ K → K ≤ (t : ℝ) → 625 * (C * ((4 * K) ^ 2 * n)) ≤ 10000 * (C * (n : ℝ) ^ 3) := by
    intro K K0 Kt
    have b : (4 * K) ^ 2 * n ≤ 16 * (n : ℝ) ^ 3 := by
      have a : K ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ K0 (by linarith) 2
      have := mul_le_mul_of_nonneg_right a n0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left b C0
    linarith
  -- the collisions
  have sV : SG (hostG h) (fun σ => (coll (hostG h) σ : ℝ)) (2500 * (C * (n : ℝ) ^ 3)) := by
    have s := sg_pair C0 row (by omega) (fun c d x y => fr (hostG h) c y * fr (hostG h) d x) (K := (t : ℝ)) t0
      (fun _ _ _ _ => mul_nonneg (fr0 _ _) (fr0 _ _))
      (fun σ c => by
        rw [← sum_col host (σ c)]
        exact sum_le_sum fun d _ => mul_le_of_le_one_left (fr0 _ _) (fr1 _ _))
      (fun σ d => by
        rw [← sum_col host (σ d)]
        exact sum_le_sum fun c _ => mul_le_of_le_one_right (fr0 _ _) (fr1 _ _))
    have h2 := sg_smul (1 / 2 : ℝ) (sg_mono s (size t t0 le_rfl))
    refine sg_congr (fun σ hσ => ?_) (sg_mono h2 (le_of_eq (by ring)))
    rw [← two_coll hσ]; ring
  -- the new intercalates
  have sY : SG (hostG h) (YA A h) (2500 * (C * (n : ℝ) ^ 3)) := by
    set w : Fin n → Fin n → Fin n → Fin n → ℝ := fun c d x y =>
      ∑ i ∈ At A t, if c ≠ d ∧ Intercalates.row h i c = y ∧ Intercalates.row h i d = x then 1 else 0 with hw
    have one : ∀ (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P], (∀ u v, P u → P v → u = v) →
        ∑ u ∈ s, (if P u then (1 : ℝ) else 0) ≤ 1 := by
      intro s P _ u
      rw [sum_boole]
      exact_mod_cast card_le_one.2 fun a ha b hb => u a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have cardA : ∑ _i ∈ At A t, (1 : ℝ) = aA A t := by rw [sum_const, nsmul_eq_mul, mul_one]; rfl
    have s := sg_pair C0 row (by omega) w (K := aA A t) a0
      (fun _ _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun σ c => by
        rw [hw, sum_comm, ← cardA]
        refine sum_le_sum fun i _ => one _ _ fun u v hu hv => ?_
        exact (Intercalates.row h i).injective (hu.2.2.trans hv.2.2.symm))
      (fun σ d => by
        rw [hw, sum_comm, ← cardA]
        refine sum_le_sum fun i _ => one _ _ fun u v hu hv => ?_
        exact (Intercalates.row h i).injective (hu.2.1.trans hv.2.1.symm))
    have h2 := sg_smul (1 / 2 : ℝ) (sg_mono s (size _ a0 aAt))
    refine sg_congr (fun σ _ => ?_) (sg_mono h2 (le_of_eq (by ring)))
    have two : ∀ i, ∑ c, ∑ d, (if c ≠ d ∧ Intercalates.row h i c = σ d ∧ Intercalates.row h i d = σ c then (1 : ℝ) else 0) =
        2 * (rowX (Intercalates.row h i) σ : ℝ) := by
      intro i
      set τ := Intercalates.row h i with hτ
      set g : Fin n → Fin n → ℝ := fun c d => if c ≠ d ∧ τ c = σ d ∧ τ d = σ c then 1 else 0 with hg
      have sym : ∀ c d, g c d = g d c := fun c d => by
        simp only [hg]
        exact if_congr ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ rfl rfl
      have l := sum_lt g sym
      have z : ∑ c, g c c = 0 := sum_eq_zero fun c _ => by simp [hg]
      rw [z, sub_zero] at l
      rw [← l]
      congr 1
      unfold rowX
      rw [← sum_boole, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      simp only [hg]
      by_cases q : p.1 < p.2
      · rw [if_pos q]
        exact if_congr ⟨fun h => ⟨q, h.2⟩, fun h => ⟨q.ne, h.2⟩⟩ rfl rfl
      · rw [if_neg q, if_neg fun h => q h.1]
    have e : ∑ c, ∑ d, w c d (σ c) (σ d) = 2 * YA A h σ := by
      unfold YA
      rw [mul_sum, ← ht, ← sum_congr rfl fun i _ => two i]
      simp only [hw]
      rw [sum_comm (s := At A t)]
      exact sum_congr rfl fun c _ => sum_comm
    rw [e]; ring
  constructor
  · have v3 : 2500 * (C * (n : ℝ) ^ 3) ≤ 2500 * (C * (n : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n35 C0) (by norm_num)
    have big : (0 : ℝ) ≤ C * (n : ℝ) ^ 5 := mul_nonneg C0 (by positivity)
    have s := sg_add (sg_mono sP (show _ ≤ 2500 * (C * (n : ℝ) ^ 5) by linarith)) (sg_mono sV v3)
    exact sg_mono s (le_of_eq (by ring))
  · have big : (0 : ℝ) ≤ C * (n : ℝ) ^ 3 := mul_nonneg C0 (by positivity)
    have s := sg_add (sg_mono sQ (show _ ≤ 2500 * (C * (n : ℝ) ^ 3) by linarith)) sY
    have i1 : ((if t ∈ A then (1 : ℝ) else 0)) ^ 2 * (2500 * (C * (n : ℝ) ^ 3)) ≤ 10000 * (C * (n : ℝ) ^ 3) := by
      split_ifs <;> linarith
    have v := sg_mono (sg_smul (if t ∈ A then (1 : ℝ) else 0) sV) i1
    have s' := sg_mono s (show _ ≤ 10000 * (C * (n : ℝ) ^ 3) by linarith)
    exact sg_mono (sg_add s' v) (le_of_eq (by ring))

end Variance.Mean
