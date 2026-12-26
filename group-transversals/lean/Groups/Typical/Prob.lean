module

public import Groups.McDiarmid

/-!
# Counts of independent trials in a finite product space

All the variables take their values in `Fin 6`. A test counts the trials `m ∈ T` for which `ω (c m j) ∈ B j` for all `j : Fin d`,
where the places `c m j` are all different.
-/

@[expose] public section

namespace Groups.Typ

open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The product space of the laws `q k`. -/
@[reducible] noncomputable def space (q : κ → Fin 6 → ℝ) (h0 : ∀ k a, 0 ≤ q k a) (h1 : ∀ k, ∑ a, q k a = 1) : FinProd where
  ι := κ
  Ω := fun _ => Fin 6
  p := q
  p_nonneg := h0
  p_sum := h1

section
variable (P : FinProd)

theorem prob_nonneg (A : P.Outcome → Prop) : 0 ≤ P.prob A :=
  sum_nonneg fun ω _ => by split_ifs; exacts [P.weight_nonneg ω, le_rfl]

theorem prob_mono {A B : P.Outcome → Prop} (h : ∀ ω, A ω → B ω) : P.prob A ≤ P.prob B := by
  refine sum_le_sum fun ω _ => ?_
  by_cases a : A ω
  · rw [if_pos a, if_pos (h ω a)]
  · rw [if_neg a]; split_ifs; exacts [P.weight_nonneg ω, le_rfl]

/-- The union bound. -/
theorem prob_union {J : Type*} [Fintype J] (B : J → P.Outcome → Prop) : P.prob (fun ω => ∃ j, B j ω) ≤ ∑ j, P.prob (B j) := by
  unfold FinProd.prob
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have h0 : ∀ j ∈ (univ : Finset J), 0 ≤ if B j ω then P.weight ω else 0 := fun j _ => by
    split_ifs; exacts [P.weight_nonneg ω, le_rfl]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have := single_le_sum h0 (mem_univ j)
    rwa [if_pos hj] at this
  · exact sum_nonneg h0

/-- The probability that `C` is false. -/
noncomputable def fail (C : P.Outcome → Prop) : ℝ := P.prob fun ω => ¬C ω

variable {P}

theorem fail_mono {C D : P.Outcome → Prop} (h : ∀ ω, C ω → D ω) : fail P D ≤ fail P C :=
  prob_mono P fun ω hω c => hω (h ω c)

theorem fail_all {J : Type*} [Fintype J] {C : J → P.Outcome → Prop} {ε : ℝ} (h : ∀ j, fail P (C j) ≤ ε) :
    fail P (fun ω => ∀ j, C j ω) ≤ Fintype.card J * ε := by
  refine (prob_mono P (B := fun ω => ∃ j, ¬C j ω) fun ω hω => not_forall.1 hω).trans ((prob_union P _).trans ?_)
  refine (sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem fail_and (C D : P.Outcome → Prop) : fail P (fun ω => C ω ∧ D ω) ≤ fail P C + fail P D := by
  have := prob_union P fun (b : Bool) ω => if b then ¬C ω else ¬D ω
  rw [Fintype.sum_bool] at this
  refine (prob_mono P fun ω hω => ?_).trans this
  by_cases c : C ω
  · exact ⟨false, fun d => hω ⟨c, d⟩⟩
  · exact ⟨true, c⟩

theorem exists_of_fail {C : P.Outcome → Prop} (h : fail P C < 1) : ∃ ω, 0 < P.weight ω ∧ C ω := by
  by_contra! no
  refine absurd h (not_lt.2 ?_)
  rw [← P.sum_weight]
  refine sum_le_sum fun ω _ => ?_
  by_cases c : C ω
  · have w : P.weight ω ≤ 0 := not_lt.1 fun w => no ω w c
    rw [if_neg (not_not.2 c)]; exact w
  · rw [if_pos c]
end

variable {q : κ → Fin 6 → ℝ} {h0 : ∀ k a, 0 ≤ q k a} {h1 : ∀ k, ∑ a, q k a = 1}

/-- The probability of a cylinder. -/
theorem prob_cyl {d : ℕ} (c : Fin d → κ) (hc : Function.Injective c) (B : Fin d → Finset (Fin 6)) :
    (space q h0 h1).prob (fun ω => ∀ j, ω (c j) ∈ B j) = ∏ j, ∑ a ∈ B j, q (c j) a := by
  set g : κ → Fin 6 → ℝ := fun k a => if ∀ j, c j = k → a ∈ B j then q k a else 0 with hg
  have e1 : (space q h0 h1).prob (fun ω => ∀ j, ω (c j) ∈ B j) = ∑ ω : κ → Fin 6, ∏ k, g k (ω k) := by
    unfold FinProd.prob FinProd.weight
    refine sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · exact prod_congr rfl fun k _ => by
        simp only [hg]; rw [if_pos]; rintro j rfl; exact h j
    · obtain ⟨j, hj⟩ := not_forall.1 h
      refine (prod_eq_zero (mem_univ (c j)) ?_).symm
      simp only [hg]; rw [if_neg]; exact fun h => hj (h j rfl)
  rw [e1, ← Fintype.prod_sum]
  refine (Fintype.prod_of_injective c hc _ _ (fun k hk => ?_) fun j => ?_).symm
  · rw [← h1 k]
    refine sum_congr rfl fun a _ => ?_
    simp only [hg]; rw [if_pos]; exact fun j hj => absurd ⟨j, hj⟩ hk
  · rw [← sum_filter_add_sum_filter_not univ (fun a => a ∈ B j)]
    have z : ∑ a ∈ univ.filter (fun a => a ∉ B j), g (c j) a = 0 := by
      refine sum_eq_zero fun a ha => ?_
      simp only [hg]; rw [if_neg]; exact fun h => (mem_filter.1 ha).2 (h j rfl)
    rw [z, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun a ha => ?_
    simp only [hg]; rw [if_pos]; intro j' h; rw [hc h]; exact ha

/-- **One test.** -/
theorem count_conc {μ : Type*} {d : ℕ} (T : Finset μ) (c : μ → Fin d → κ) (B : Fin d → Finset (Fin 6))
    (inj : ∀ m ∈ T, ∀ m' ∈ T, ∀ j j', c m j = c m' j' → m = m' ∧ j = j') (hT : T.Nonempty) (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    fail (space q h0 h1) (fun ω => |((T.filter fun m => ∀ j, ω (c m j) ∈ B j).card : ℝ) -
      ∑ m ∈ T, ∏ j, ∑ a ∈ B j, q (c m j) a| ≤ x) ≤ 2 * Real.exp (-2 * x ^ 2 / (d * T.card)) := by
  set P := space q h0 h1 with hP
  set f : P.Outcome → ℝ := fun ω => ((T.filter fun m => ∀ j, ω (c m j) ∈ B j).card : ℝ) with hf
  set D : Finset κ := T.biUnion fun m => univ.image (c m) with hD
  have mean : P.expect f = ∑ m ∈ T, ∏ j, ∑ a ∈ B j, q (c m j) a := by
    have : ∀ m ∈ T, ∏ j, ∑ a ∈ B j, q (c m j) a = P.prob fun ω => ∀ j, ω (c m j) ∈ B j := fun m hm =>
      (prob_cyl (h0 := h0) (h1 := h1) (c m) (fun j j' h => (inj m hm m hm j j' h).2) B).symm
    rw [sum_congr rfl this]
    unfold FinProd.expect FinProd.prob
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hf]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have bd : P.BoundedDiff f fun k => if k ∈ D then 1 else 0 := by
    -- one direction
    have one : ∀ (k : κ) (ω η : P.Outcome), (∀ k', k' ≠ k → ω k' = η k') → f ω ≤ f η + if k ∈ D then 1 else 0 := by
      intro k ω η h
      by_cases hk : k ∈ D
      · rw [if_pos hk]
        obtain ⟨m₀, hm₀, hj⟩ := mem_biUnion.1 hk
        obtain ⟨j₀, -, hj₀⟩ := mem_image.1 hj
        have : (T.filter fun m => ∀ j, ω (c m j) ∈ B j) ⊆ insert m₀ (T.filter fun m => ∀ j, η (c m j) ∈ B j) := by
          intro m hm
          obtain ⟨mT, hm⟩ := mem_filter.1 hm
          by_cases e : m = m₀
          · rw [e]; exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_filter.2 ⟨mT, fun j => ?_⟩)
            rw [← h (c m j) fun h => e (inj m mT m₀ hm₀ j j₀ (h.trans hj₀.symm)).1]; exact hm j
        have := (card_le_card this).trans (card_insert_le _ _)
        simp only [hf]; exact_mod_cast this
      · rw [if_neg hk, add_zero]
        have : (T.filter fun m => ∀ j, ω (c m j) ∈ B j) ⊆ T.filter fun m => ∀ j, η (c m j) ∈ B j := by
          intro m hm
          obtain ⟨mT, hm⟩ := mem_filter.1 hm
          refine mem_filter.2 ⟨mT, fun j => ?_⟩
          rw [← h (c m j) fun h => hk (h ▸ mem_biUnion.2 ⟨m, mT, mem_image_of_mem _ (mem_univ j)⟩)]; exact hm j
        simp only [hf]; exact_mod_cast card_le_card this
    intro k ω η h
    rw [abs_le]
    constructor
    · linarith [one k η ω fun k' hk' => (h k' hk').symm]
    · linarith [one k ω η h]
  have sq : ∑ k, (if k ∈ D then (1 : ℝ) else 0) ^ 2 = D.card := by
    have : ∀ k, (if k ∈ D then (1 : ℝ) else 0) ^ 2 = if k ∈ D then 1 else 0 := fun k => by split_ifs <;> norm_num
    simp only [this]; rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have Dle : (D.card : ℝ) ≤ d * T.card := by
    have : D.card ≤ T.card * d := card_biUnion_le_card_mul _ _ _ fun m _ => card_image_le.trans_eq (by
      rw [card_univ, Fintype.card_fin])
    rw [mul_comm]; exact_mod_cast this
  have Dpos : (0 : ℝ) < D.card := by
    obtain ⟨m, hm⟩ := hT
    exact_mod_cast card_pos.2 ⟨c m ⟨0, hd⟩, mem_biUnion.2 ⟨m, hm, mem_image_of_mem _ (mem_univ _)⟩⟩
  have main := P.concentration bd hx
  rw [mean] at main
  refine (prob_mono P fun ω hω => (not_le.1 hω).le).trans (main.trans ?_)
  have sq' : ∑ i : P.ι, (if i ∈ D then (1 : ℝ) else 0) ^ 2 = D.card := sq
  rw [sq']
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) Dpos Dle

/-- The mean of a test: most trials have the probability `W`, the others at most that. -/
theorem mean_close {μ : Type*} {T : Finset μ} {f : μ → ℝ} {W : ℝ} (hW : 0 ≤ W) (good : μ → Prop) (h1 : ∀ m ∈ T, good m → f m = W)
    (h2 : ∀ m ∈ T, ¬good m → f m = 0) {b : ℝ} (hb : ((T.filter fun m => ¬good m).card : ℝ) ≤ b) :
    |∑ m ∈ T, f m - T.card * W| ≤ b * W := by
  have e : ∑ m ∈ T, f m - T.card * W = -((T.filter fun m => ¬good m).card * W) := by
    have : ∀ m ∈ T, f m = W - if ¬good m then W else 0 := fun m hm => by
      by_cases g : good m
      · rw [h1 m hm g, if_neg (not_not.2 g), sub_zero]
      · rw [h2 m hm g, if_pos g, sub_self]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hb hW

end Groups.Typ
