module

public import Spectrum.Steps
public import Spectrum.Repair.Loads
public import Spectrum.Small.Basic

/-!
# The repair lemma, end: the local lemma and the exchange
-/

@[expose] public section

namespace Spectrum.Rep

open Finset Real
open Spectrum.Prob
open scoped Classical

/-! ## Marginals of a product law -/

section Marg

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] {q : ι → α → ℝ}

theorem E_marg (L : Law q) (i : ι) (f : α → ℝ) : E q (fun ω => f (ω i)) = ∑ a, q i a * f a := by
  have e : E q (fun ω => f (ω i)) = ∑ ω : ι → α, ∏ k, q k (ω k) * (if k = i then f (ω k) else 1) := by
    unfold E wt
    refine sum_congr rfl fun ω _ => ?_
    rw [Finset.prod_mul_distrib, prod_ite_eq' univ i (fun k => f (ω k)), if_pos (mem_univ _)]
  rw [e, ← Fintype.prod_sum fun k a => q k a * (if k = i then f a else 1), prod_eq_single i]
  · exact sum_congr rfl fun a _ => by rw [if_pos rfl]
  · intro k _ ne
    simp only [if_neg ne, mul_one]
    exact L.total k
  · exact fun h => absurd (mem_univ _) h

theorem E_two (L : Law q) {i j : ι} (ij : i ≠ j) (F : α → α → ℝ) :
    E q (fun ω => F (ω i) (ω j)) = ∑ a, ∑ a', q i a * q j a' * F a a' := by
  classical
  have e : (fun ω : ι → α => F (ω i) (ω j)) = fun ω =>
      ∑ a, ∑ a', F a a' * ((if ω i = a then 1 else 0) * (if ω j = a' then 1 else 0)) := by
    funext ω
    rw [sum_eq_single (ω i) (fun a _ ne => ?_) (fun h => absurd (mem_univ _) h),
      sum_eq_single (ω j) (fun a _ ne => ?_) (fun h => absurd (mem_univ _) h)]
    · simp
    · simp [ne.symm]
    · exact sum_eq_zero fun a' _ => by simp [ne.symm]
  rw [e, E_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [E_sum]
  refine sum_congr rfl fun a' _ => ?_
  rw [E_mul_const, E_indep L (s := {i}) (t := {j}) (f := fun ω => if ω i = a then 1 else 0)
    (g := fun ω => if ω j = a' then 1 else 0) (fun ω ω' h => by dsimp only; rw [h i (mem_singleton_self i)])
    (fun ω ω' h => by dsimp only; rw [h j (mem_singleton_self j)]) (disjoint_singleton.2 ij),
    E_marg L i (fun x => if x = a then 1 else 0), E_marg L j (fun x => if x = a' then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

end Marg

/-! ## Disjoint paths -/

variable {n d b : ℕ} (S : Sys n d b) (ω : Fin (d + b) × Fin 4 → Bool) {p B : ℝ} (N : Num n d b p B)
  (R : Reserves S p B ω)

include N R

/-- One path for every demand, no edge used by two of them. -/
theorem disjoint_paths (pn : 100000 * B ≤ p * n) : ∃ τ : Dem S ω → Path n,
    (∀ δ, qP S ω δ (τ δ) ≠ 0) ∧ ∀ δ δ', δ ≠ δ' → ∀ k k', edge S ω δ (τ δ) k ≠ edge S ω δ' (τ δ') k' := by
  have L := law_path S ω N R
  set sh : Dem S ω → Dem S ω → Path n → Path n → ℝ := fun δ δ' a a' =>
    if ∃ k k', edge S ω δ a k = edge S ω δ' a' k' then 1 else 0 with hsh
  set F : Dem S ω → Dem S ω → ℝ := fun δ δ' => ∑ a, ∑ a', qP S ω δ a * qP S ω δ' a' * sh δ δ' a a' with hF
  have F0 : ∀ δ δ', 0 ≤ F δ δ' := fun δ δ' => by
    refine sum_nonneg fun a _ => sum_nonneg fun a' _ => mul_nonneg (mul_nonneg (L.nonneg _ _) (L.nonneg _ _)) ?_
    simp only [hsh]; split_ifs <;> norm_num
  have Fsym : ∀ δ δ', F δ δ' = F δ' δ := by
    intro δ δ'
    simp only [hF]
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun a _ => ?_
    rw [mul_comm (qP S ω δ a)]
    congr 1
    simp only [hsh]
    exact if_congr ⟨fun ⟨k, k', h⟩ => ⟨k', k, h.symm⟩, fun ⟨k, k', h⟩ => ⟨k', k, h.symm⟩⟩ rfl rfl
  have row : ∀ δ, ∑ δ', F δ δ' ≤ 7 / 1000 := by
    intro δ
    have one : ∀ (a : Path n), ∑ δ', ∑ a', qP S ω δ' a' * sh δ δ' a a' ≤ 7 / 1000 := by
      intro a
      have le1 : ∀ δ', ∑ a', qP S ω δ' a' * sh δ δ' a a' ≤
          ∑ k : Fin 7, ∑ k' : Fin 7, P1 S ω δ' (fun a' => edge S ω δ' a' k' = edge S ω δ a k) := by
        intro δ'
        unfold P1
        have : ∀ a', qP S ω δ' a' * sh δ δ' a a' ≤ ∑ k : Fin 7, ∑ k' : Fin 7,
            qP S ω δ' a' * (if edge S ω δ' a' k' = edge S ω δ a k then 1 else 0) := by
          intro a'
          simp only [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (L.nonneg _ _)
          have nn : ∀ k k' : Fin 7, (0 : ℝ) ≤ if edge S ω δ' a' k' = edge S ω δ a k then 1 else 0 :=
            fun k k' => by split_ifs <;> norm_num
          simp only [hsh]
          split_ifs with h
          all_goals first
            | (obtain ⟨k, k', h⟩ := h
               refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg fun k' _ => nn k k') (mem_univ k))
               refine le_trans ?_ (single_le_sum (fun k' _ => nn k k') (mem_univ k'))
               rw [if_pos h.symm])
            | exact sum_nonneg fun k _ => sum_nonneg fun k' _ => nn k k'
        refine (sum_le_sum fun a' _ => this a').trans (le_of_eq ?_)
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k' _ => sum_congr rfl fun a' _ => by split_ifs <;> rfl
      refine (sum_le_sum fun δ' _ => le1 δ').trans ?_
      rw [sum_comm]
      have le2 : ∀ k : Fin 7, ∑ δ', ∑ k' : Fin 7, P1 S ω δ' (fun a' => edge S ω δ' a' k' = edge S ω δ a k) ≤
          1 / 1000 := by
        intro k
        rw [sum_comm]
        exact load S ω N R pn (edge S ω δ a k)
      refine (sum_le_sum fun k _ => le2 k).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have e : ∑ δ', F δ δ' = ∑ a, qP S ω δ a * ∑ δ', ∑ a', qP S ω δ' a' * sh δ δ' a a' := by
      simp only [hF]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun δ' _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun a' _ => mul_assoc _ _ _
    rw [e]
    refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (one a) (L.nonneg _ _)).trans ?_
    rw [← Finset.sum_mul, L.total, one_mul]
  set I : Finset (Dem S ω × Dem S ω) := univ.filter fun j => j.1 ≠ j.2 with hI
  have prB : ∀ j ∈ I, Pr (qP S ω) (fun τ => ∃ k k', edge S ω j.1 (τ j.1) k = edge S ω j.2 (τ j.2) k') = F j.1 j.2 := by
    intro j hj
    have h := E_two L (mem_filter.1 hj).2 (sh j.1 j.2)
    refine Eq.trans ?_ h
    unfold Pr
    congr 1
    funext τ
    simp only [hsh]
    split_ifs <;> rfl
  have good := local_lemma L I (fun j => {j.1, j.2})
    (fun j τ => ∃ k k', edge S ω j.1 (τ j.1) k = edge S ω j.2 (τ j.2) k') (fun j _ τ τ' h => by
      rw [h j.1 (mem_insert_self _ _), h j.2 (mem_insert_of_mem (mem_singleton_self _))])
    (fun j hj => by
      rw [prB j hj]
      have := single_le_sum (fun δ' _ => F0 j.1 δ') (mem_univ j.2)
      linarith [row j.1])
    (fun j _ => by
      rw [sum_congr rfl fun k hk => prB k (mem_filter.1 hk).1]
      set W : Dem S ω × Dem S ω → ℝ := fun k => (if k.1 = j.1 then F k.1 k.2 else 0) +
        (if k.1 = j.2 then F k.1 k.2 else 0) + (if k.2 = j.1 then F k.1 k.2 else 0) +
        (if k.2 = j.2 then F k.1 k.2 else 0) with hW
      have W0 : ∀ k, 0 ≤ W k := fun k => by
        have := F0 k.1 k.2
        simp only [hW]
        refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;> linarith
      have le : ∀ k ∈ I.filter (fun k => ¬Disjoint ({j.1, j.2} : Finset (Dem S ω)) {k.1, k.2}), F k.1 k.2 ≤ W k := by
        intro k hk
        have m := (mem_filter.1 hk).2
        rw [not_disjoint_iff] at m
        obtain ⟨x, hx, hx'⟩ := m
        have f := F0 k.1 k.2
        have n1 : 0 ≤ (if k.1 = j.1 then F k.1 k.2 else 0) := by split_ifs <;> linarith
        have n2 : 0 ≤ (if k.1 = j.2 then F k.1 k.2 else 0) := by split_ifs <;> linarith
        have n3 : 0 ≤ (if k.2 = j.1 then F k.1 k.2 else 0) := by split_ifs <;> linarith
        have n4 : 0 ≤ (if k.2 = j.2 then F k.1 k.2 else 0) := by split_ifs <;> linarith
        rw [mem_insert, mem_singleton] at hx hx'
        simp only [hW]
        rcases hx with rfl | rfl <;> rcases hx' with h | h
        · rw [if_pos h.symm] at n1 ⊢; linarith
        · rw [if_pos h.symm] at n3 ⊢; linarith
        · rw [if_pos h.symm] at n2 ⊢; linarith
        · rw [if_pos h.symm] at n4 ⊢; linarith
      refine (sum_le_sum le).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => W0 k).trans ?_)
      have first : ∀ z : Dem S ω, ∑ k : Dem S ω × Dem S ω, (if k.1 = z then F k.1 k.2 else 0) ≤ 7 / 1000 := by
        intro z
        rw [Fintype.sum_prod_type, sum_eq_single z (fun x _ ne => by simp [ne]) (fun h => absurd (mem_univ _) h)]
        simp only [if_true]
        exact row z
      have second : ∀ z : Dem S ω, ∑ k : Dem S ω × Dem S ω, (if k.2 = z then F k.1 k.2 else 0) ≤ 7 / 1000 := by
        intro z
        rw [Fintype.sum_prod_type, sum_comm,
          sum_eq_single z (fun x _ ne => by simp [ne]) (fun h => absurd (mem_univ _) h)]
        simp only [if_true]
        rw [sum_congr rfl fun δ _ => Fsym δ z]
        exact row z
      simp only [hW, sum_add_distrib]
      linarith [first j.1, first j.2, second j.1, second j.2])
  obtain ⟨τ, w, h⟩ := good
  refine ⟨τ, fun δ => ?_, fun δ δ' ne k k' e => ?_⟩
  · intro z
    exact w.ne' (prod_eq_zero (mem_univ δ) z)
  · exact h (δ, δ') (mem_filter.2 ⟨mem_univ _, ne⟩) ⟨k, k', e⟩

end Spectrum.Rep
