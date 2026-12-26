module

public import Superposition.Steps
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Permutations with prescribed values, and bounded moments of coincidences
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The probability that `U` takes the values `v` at the points `p`. -/
noncomputable def pre {m : ℕ} (p v : Fin m → Fin n) : ℝ := av fun U => if ∀ i, U (p i) = v i then (1 : ℝ) else 0

theorem pre_nonneg {m : ℕ} (p v : Fin m → Fin n) : 0 ≤ pre p v := av_nonneg fun _ => by split_ifs <;> norm_num

theorem pre_eq_zero {m : ℕ} {p v : Fin m → Fin n} (hp : Function.Injective p) (hv : ¬Function.Injective v) :
    pre p v = 0 := by
  unfold pre
  have : (fun U : Perm (Fin n) => if ∀ i, U (p i) = v i then (1 : ℝ) else 0) = fun _ => 0 := by
    funext U
    refine if_neg fun h => hv fun i j e => hp (U.injective ?_)
    rw [h i, h j, e]
  rw [this, av_const]

theorem pre_eq {m : ℕ} {p v : Fin m → Fin n} (hp : Function.Injective p) (hv : Function.Injective v) :
    pre p v = 1 / (n.descFactorial m : ℝ) := by
  have same : ∀ v' : Fin m ↪ Fin n, pre p v' = pre p v := by
    intro v'
    obtain ⟨β, hβ⟩ := (Equiv.Perm.isMultiplyPretransitive (Fin n) m).exists_smul_eq ⟨v, hv⟩ v'
    have hβ' : ∀ i, β (v i) = v' i := fun i => by rw [← hβ]; rfl
    unfold pre
    rw [← av_comp β 1 fun U => if ∀ i, U (p i) = v' i then (1 : ℝ) else 0]
    congr 1; funext U
    refine if_congr (forall_congr' fun i => ?_) rfl rfl
    rw [mul_one, Perm.mul_apply, ← hβ' i, β.injective.eq_iff]
  have total : ∑ v' : Fin m ↪ Fin n, pre p v' = 1 := by
    unfold pre
    rw [← av_sum]
    refine (congrArg av (funext fun U => ?_)).trans (av_const (n := n) 1)
    rw [sum_eq_single ⟨fun i => U (p i), U.injective.comp hp⟩]
    · exact if_pos fun i => rfl
    · intro v' _ ne
      exact if_neg fun h => ne (Function.Embedding.ext fun i => (h i).symm)
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl fun v' _ => same v', sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul] at total
  rw [eq_div_iff, mul_comm]
  · exact total
  · intro z; rw [z, zero_mul] at total; exact zero_ne_one total

theorem pre_le {m : ℕ} {p : Fin m → Fin n} (hp : Function.Injective p) (v : Fin m → Fin n) :
    pre p v ≤ 1 / (n.descFactorial m : ℝ) := by
  by_cases hv : Function.Injective v
  · exact (pre_eq hp hv).le
  · rw [pre_eq_zero hp hv]; positivity

theorem desc_ge {m : ℕ} (h : 2 * m ≤ n) : ((n : ℝ) / 2) ^ m ≤ n.descFactorial m := by
  have a := Nat.pow_sub_le_descFactorial n m
  have b : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ n.descFactorial m := by exact_mod_cast a
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ m) b
  have : n ≤ 2 * (n + 1 - m) := by omega
  have : (n : ℝ) ≤ 2 * ((n + 1 - m : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-! ## Coincidences `U (g x) = f (U x)` -/

/-- Three colours are enough to separate `x` and `g x`. -/
theorem exists_colour {g : Perm (Fin n)} (hg : ∀ x, g x ≠ x) : ∃ χ : Fin n → Fin 3, ∀ x, χ (g x) ≠ χ x := by
  have h : ∀ s : Finset (Fin n), ∃ χ : Fin n → Fin 3, ∀ x ∈ s, g x ∈ s → χ (g x) ≠ χ x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (notMem_empty x)⟩
    | insert a s ha ih =>
      obtain ⟨χ, h⟩ := ih
      obtain ⟨k, k1, k2⟩ : ∃ k : Fin 3, k ≠ χ (g a) ∧ k ≠ χ (g.symm a) := by
        generalize χ (g a) = u
        generalize χ (g.symm a) = v
        revert u v; decide
      refine ⟨Function.update χ a k, fun x hx hgx => ?_⟩
      by_cases xa : x = a
      · subst xa
        rw [Function.update_self, Function.update_of_ne (hg x)]
        exact k1.symm
      · have xs := mem_of_mem_insert_of_ne hx xa
        rw [Function.update_of_ne xa]
        by_cases gxa : g x = a
        · rw [gxa, Function.update_self]
          have : x = g.symm a := by rw [← gxa, symm_apply_apply]
          rw [this]; exact k2
        · rw [Function.update_of_ne gxa]
          exact h x xs (mem_of_mem_insert_of_ne hgx gxa)
  obtain ⟨χ, h⟩ := h univ
  exact ⟨χ, fun x => h x (mem_univ _) (mem_univ _)⟩

/-- The coincidences of one colour. -/
def tieC (g f : Perm (Fin n)) (χ : Fin n → Fin 3) (k : Fin 3) (U : Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => χ x = k ∧ U (g x) = f (U x)

/-- The number of lists of `l` different coincidences of one colour has mean at most `n^(2l) / (n)_(2l)`. -/
theorem av_desc_le {g f : Perm (Fin n)} {χ : Fin n → Fin 3} (hχ : ∀ x, χ (g x) ≠ χ x) (k : Fin 3)
    (l : ℕ) (hl : 4 * l ≤ n) : av (fun U => ((tieC g f χ k U).card.descFactorial l : ℝ)) ≤ 4 ^ l := by
  classical
  -- the points and values of a list
  let pt : (Fin l → Fin n) → Fin l ⊕ Fin l → Fin n := fun e => Sum.elim e fun i => g (e i)
  let vl : (Fin l → Fin n) → Fin l ⊕ Fin l → Fin n := fun u => Sum.elim u fun i => f (u i)
  let s : Fin (l + l) ≃ Fin l ⊕ Fin l := finSumFinEquiv.symm
  have count : ∀ U : Perm (Fin n), ((tieC g f χ k U).card.descFactorial l : ℝ) =
      ∑ e : Fin l ↪ Fin n, if ∀ i, e i ∈ tieC g f χ k U then (1 : ℝ) else 0 := by
    intro U
    rw [sum_boole]
    have c : Fintype.card (Fin l ↪ {x // x ∈ tieC g f χ k U}) = (tieC g f χ k U).card.descFactorial l := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    rw [← c, ← card_univ]
    congr 1
    refine card_bij' (fun e _ => e.trans (Function.Embedding.subtype _))
      (fun e he => ⟨fun i => ⟨e i, (mem_filter.1 he).2 i⟩, fun i j h => e.injective (Subtype.ext_iff.1 h)⟩)
      (fun e _ => mem_filter.2 ⟨mem_univ _, fun i => (e i).2⟩) (fun _ _ => mem_univ _) (fun _ _ => rfl) fun _ _ => rfl
  have n0 : 0 < n ∨ l = 0 := by omega
  rcases n0 with n0 | rfl
  swap
  · simp [av_const]
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have D : ((n : ℝ) / 2) ^ (l + l) ≤ n.descFactorial (l + l) := desc_ge (by omega)
  have Dp : (0 : ℝ) < ((n : ℝ) / 2) ^ (l + l) := by positivity
  simp only [count]
  rw [av_sum]
  have each : ∀ e : Fin l ↪ Fin n, av (fun U => if ∀ i, e i ∈ tieC g f χ k U then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ l * (1 / ((n : ℝ) / 2) ^ (l + l)) := by
    intro e
    by_cases mono : ∀ i, χ (e i) = k
    swap
    · push Not at mono
      obtain ⟨i, hi⟩ := mono
      have : (fun U : Perm (Fin n) => if ∀ i, e i ∈ tieC g f χ k U then (1 : ℝ) else 0) = fun _ => 0 := by
        funext U
        exact if_neg fun h => hi (mem_filter.1 (h i)).2.1
      rw [this, av_const]; positivity
    have inj : Function.Injective (pt e ∘ s) := by
      refine Function.Injective.comp ?_ s.injective
      refine Function.Injective.sumElim e.injective (g.injective.comp e.injective) fun i j h => ?_
      have := hχ (e j)
      rw [← h, mono i, mono j] at this
      exact this rfl
    have le : ∀ U : Perm (Fin n), (if ∀ i, e i ∈ tieC g f χ k U then (1 : ℝ) else 0) ≤
        ∑ u : Fin l → Fin n, if ∀ i, U ((pt e ∘ s) i) = (vl u ∘ s) i then (1 : ℝ) else 0 := by
      intro U
      have nn : ∀ u ∈ (univ : Finset (Fin l → Fin n)),
          (0 : ℝ) ≤ if ∀ i, U ((pt e ∘ s) i) = (vl u ∘ s) i then (1 : ℝ) else 0 := fun u _ => by split_ifs <;> norm_num
      split_ifs with h
      · refine le_trans ?_ (single_le_sum nn (mem_univ fun i => U (e i)))
        rw [if_pos]
        intro i
        simp only [Function.comp_apply]
        rcases s i with j | j
        · rfl
        · exact (mem_filter.1 (h j)).2.2
      · exact sum_nonneg nn
    refine (av_mono le).trans ?_
    rw [av_sum]
    refine (sum_le_sum fun u _ => (pre_le inj (vl u ∘ s)).trans (one_div_le_one_div_of_le Dp D)).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  refine (sum_le_sum fun e _ => each e).trans ?_
  rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have c : ((n.descFactorial l : ℕ) : ℝ) ≤ (n : ℝ) ^ l := by exact_mod_cast Nat.descFactorial_le_pow n l
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
  rw [div_pow, pow_add, pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  field_simp

/-- A power is bounded by a falling factorial. -/
theorem pow_le_desc (l w : ℕ) : w ^ l ≤ (2 * l) ^ l + 2 ^ l * w.descFactorial l := by
  rcases le_or_gt w (2 * l) with h | h
  · exact (Nat.pow_le_pow_left h l).trans (Nat.le_add_right _ _)
  · have a := Nat.pow_sub_le_descFactorial w l
    have b : w ≤ 2 * (w + 1 - l) := by omega
    calc w ^ l ≤ (2 * (w + 1 - l)) ^ l := Nat.pow_le_pow_left b l
      _ = 2 ^ l * (w + 1 - l) ^ l := mul_pow _ _ _
      _ ≤ 2 ^ l * w.descFactorial l := Nat.mul_le_mul_left _ a
      _ ≤ _ := Nat.le_add_left _ _

theorem tieMoment : TieMoment := by
  intro l
  refine ⟨3 ^ l * (3 * ((2 * l : ℕ) ^ l + 2 ^ l * 4 ^ l)), by positivity, 4 * l, fun n hn g f hg _ => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_colour hg
  have split : ∀ U : Perm (Fin n), (tie g f U : ℝ) ^ l ≤ 3 ^ l * ∑ k : Fin 3, ((tieC g f χ k U).card : ℝ) ^ l := by
    intro U
    have e : tie g f U = ∑ k : Fin 3, (tieC g f χ k U).card := by
      unfold tie tieC
      rw [card_eq_sum_card_fiberwise (f := χ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      refine sum_congr rfl fun k _ => ?_
      rw [filter_filter]
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
    obtain ⟨k, _, hk⟩ := exists_max_image univ (fun k : Fin 3 => (tieC g f χ k U).card) univ_nonempty
    have b : (tie g f U : ℝ) ≤ 3 * ((tieC g f χ k U).card : ℝ) := by
      have : tie g f U ≤ 3 * (tieC g f χ k U).card := by
        rw [e]
        refine (sum_le_sum fun j hj => hk j hj).trans (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast this
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) b l).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact single_le_sum (f := fun k : Fin 3 => ((tieC g f χ k U).card : ℝ) ^ l) (fun _ _ => by positivity) (mem_univ k)
  refine (av_mono split).trans ?_
  rw [av_mul, av_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have each : ∀ k : Fin 3, av (fun U => ((tieC g f χ k U).card : ℝ) ^ l) ≤ (2 * l : ℕ) ^ l + 2 ^ l * 4 ^ l := by
    intro k
    refine (av_mono (g := fun U => ((2 * l : ℕ) : ℝ) ^ l + 2 ^ l * ((tieC g f χ k U).card.descFactorial l : ℝ))
      fun U => by exact_mod_cast pow_le_desc l _).trans ?_
    rw [av_add, av_const, av_mul]
    have := mul_le_mul_of_nonneg_left (av_desc_le (f := f) hχ k l hn) (show (0 : ℝ) ≤ 2 ^ l by positivity)
    linarith
  refine (sum_le_sum fun k _ => each k).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Superposition
