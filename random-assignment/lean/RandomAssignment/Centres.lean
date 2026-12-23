module

public import RandomAssignment.Hypotheses

/-!
# Random centres (Lemma 3.5 of the article)

Mark every vertex with probability `1/√d`. A marked vertex, or a vertex with too few
marked neighbours, is its own centre; every other vertex chooses a marked neighbour
uniformly at random.
-/

@[expose] public section

open Finset

namespace RandomAssignment

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability that the set of marked points is `S`. -/
def markWeight (θ : ℝ) (S : Finset α) : ℝ := θ ^ S.card * (1 - θ) ^ (Fintype.card α - S.card)

lemma markWeight_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (S : Finset α) : 0 ≤ markWeight θ S :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma sum_markWeight_subset (θ : ℝ) (T : Finset α) :
    ∑ S, markWeight θ S * (if T ⊆ S then (1:ℝ) else 0) = θ ^ T.card := by
  have h := Fintype.prod_add (fun _ : α => θ) fun v => if v ∈ T then 0 else 1 - θ
  have h1 : ∏ v : α, (θ + if v ∈ T then 0 else 1 - θ) = θ ^ T.card := by
    have : ∀ v : α, (θ + if v ∈ T then 0 else 1 - θ) = if v ∈ T then θ else 1 := by
      intro v; split_ifs <;> ring
    rw [prod_congr rfl fun v _ => this v, prod_ite_mem, univ_inter, prod_const]
  rw [← h1, h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const]
  unfold markWeight
  split_ifs with hT
  · rw [mul_one, prod_congr rfl (g := fun _ => 1 - θ) fun v hv =>
      if_neg fun hvT => (mem_compl.1 hv) (hT hvT), prod_const, card_compl]
  · obtain ⟨v, hvT, hvS⟩ := not_subset.1 hT
    rw [mul_zero, Finset.prod_eq_zero (f := fun v => if v ∈ T then (0:ℝ) else 1 - θ)
      (mem_compl.2 hvS) (if_pos hvT), mul_zero]

lemma sum_markWeight (θ : ℝ) : ∑ S : Finset α, markWeight θ S = 1 := by
  simpa using sum_markWeight_subset θ (∅ : Finset α)

lemma sum_markWeight_mem (θ : ℝ) (a : α) :
    ∑ S, markWeight θ S * (if a ∈ S then (1:ℝ) else 0) = θ := by
  simpa using sum_markWeight_subset θ {a}

/-- Second moment bound for the number of marked points of `T`. -/
lemma sum_markWeight_var {θ : ℝ} (h0 : 0 ≤ θ) (T : Finset α) :
    ∑ S, markWeight θ S * (((T ∩ S).card : ℝ) - θ * T.card) ^ 2 ≤ θ * T.card := by
  have hcard : ∀ S : Finset α, ((T ∩ S).card : ℝ) = ∑ a ∈ T, if a ∈ S then (1:ℝ) else 0 := by
    intro S
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have m1 : ∑ S, markWeight θ S * ((T ∩ S).card : ℝ) = θ * T.card := by
    simp_rw [hcard, mul_sum]
    rw [sum_comm, sum_congr rfl fun a _ => sum_markWeight_mem θ a, sum_const, nsmul_eq_mul,
      mul_comm]
  have m2 : ∑ S, markWeight θ S * ((T ∩ S).card : ℝ) ^ 2 ≤ θ * T.card + (θ * T.card) ^ 2 := by
    have h1 : ∑ S, markWeight θ S * ((T ∩ S).card : ℝ) ^ 2
        = ∑ a ∈ T, ∑ b ∈ T, θ ^ ({a, b} : Finset α).card := by
      have : ∀ S : Finset α, markWeight θ S * ((T ∩ S).card : ℝ) ^ 2
          = ∑ a ∈ T, ∑ b ∈ T, markWeight θ S * (if {a, b} ⊆ S then (1:ℝ) else 0) := by
        intro S
        rw [hcard, sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        congr 1
        simp only [insert_subset_iff, singleton_subset_iff, ite_and]
        split_ifs <;> simp
      rw [sum_congr rfl fun S _ => this S, sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_markWeight_subset θ _
    have h2 : ∀ a ∈ T, ∑ b ∈ T, θ ^ ({a, b} : Finset α).card ≤ θ + T.card * θ ^ 2 := by
      intro a ha
      have h3 : ∀ b ∈ T, θ ^ ({a, b} : Finset α).card ≤ (if a = b then θ else 0) + θ ^ 2 := by
        intro b _
        split_ifs with h
        · subst h
          rw [insert_eq_of_mem (mem_singleton_self a), card_singleton, pow_one]
          exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [card_pair h, zero_add]
      refine (sum_le_sum h3).trans_eq ?_
      rw [sum_add_distrib, sum_ite_eq, if_pos ha, sum_const, nsmul_eq_mul]
    rw [h1]
    refine (sum_le_sum h2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    ring
  have hexp : ∀ S : Finset α, markWeight θ S * (((T ∩ S).card : ℝ) - θ * T.card) ^ 2
      = markWeight θ S * ((T ∩ S).card : ℝ) ^ 2
        - 2 * (θ * T.card) * (markWeight θ S * ((T ∩ S).card : ℝ))
        + (θ * T.card) ^ 2 * markWeight θ S := fun S => by ring
  rw [sum_congr rfl fun S _ => hexp S, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    m1, sum_markWeight]
  have h4 : 0 ≤ θ * T.card := by positivity
  nlinarith

variable {n : ℕ}

/-- Neighbours of a vertex. -/
def nbrs (E : Finset (Fin n × Fin n)) : V n → Finset (V n)
  | .inl i => ({j | (i, j) ∈ E} : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩
  | .inr j => ({i | (i, j) ∈ E} : Finset (Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩

lemma card_nbrs {d : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsRegular d E) (v : V n) :
    (nbrs E v).card = d := by
  cases v with
  | inl i => simp [nbrs, hE.1 i]
  | inr j => simp [nbrs, hE.2 j]

lemma sum_nbrs (E : Finset (Fin n × Fin n)) (f : V n → ℝ) :
    ∑ v, ∑ u ∈ nbrs E v, |f v - f u| = 2 * ∑ e ∈ E, |grad f e| := by
  have hE : ∑ e ∈ E, |grad f e| = ∑ i, ∑ j, if (i, j) ∈ E then |grad f (i, j)| else 0 := by
    rw [← Fintype.sum_prod_type' fun i j => if (i, j) ∈ E then |grad f (i, j)| else 0,
      sum_ite_mem, univ_inter]
  have h1 : ∑ i, ∑ u ∈ nbrs E (.inl i), |f (.inl i) - f u| = ∑ e ∈ E, |grad f e| := by
    rw [hE]
    refine sum_congr rfl fun i _ => ?_
    rw [nbrs, sum_map, sum_filter]
    rfl
  have h2 : ∑ j, ∑ u ∈ nbrs E (.inr j), |f (.inr j) - f u| = ∑ e ∈ E, |grad f e| := by
    rw [hE, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [nbrs, sum_map, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    change _ = if (i, j) ∈ E then |f (.inl i) - f (.inr j)| else 0
    rw [abs_sub_comm]
    rfl
  rw [Fintype.sum_sum_type, h1, h2, two_mul]

/-- Lemma 3.5. -/
theorem centres : CentresStatement := by
  intro n d E hd hE
  classical
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hsq : 0 < √(d:ℝ) := Real.sqrt_pos.2 hd'
  set θ : ℝ := 1 / √d with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hsq]
    exact Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hθd : θ * d = √d := by
    rw [hθ, div_mul_eq_mul_div, one_mul, div_eq_iff hsq.ne', Real.mul_self_sqrt hd'.le]
  -- `v` chooses a neighbour
  set Chooses : Finset (V n) → V n → Prop := fun S v =>
    v ∉ S ∧ θ * d / 2 ≤ ((nbrs E v ∩ S).card : ℝ) with hCh
  set q : Finset (V n) → V n → V n → ℝ := fun S v x =>
    if Chooses S v then (if x ∈ nbrs E v ∩ S then 1 / ((nbrs E v ∩ S).card : ℝ) else 0)
    else (if x = v then 1 else 0) with hq
  have hq0 : ∀ S v x, 0 ≤ q S v x := by
    intro S v x
    simp only [hq]
    split_ifs <;> positivity
  have hpos : ∀ S v, Chooses S v → (0:ℝ) < (nbrs E v ∩ S).card := fun S v h =>
    lt_of_lt_of_le (by positivity) h.2
  have hq1 : ∀ S v, ∑ x, q S v x = 1 := by
    intro S v
    simp only [hq]
    split_ifs with h
    · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        mul_one_div_cancel (hpos S v h).ne']
    · simp
  set P : Finset (V n) × (V n → V n) → ℝ := fun t =>
    markWeight θ t.1 * ∏ v, q t.1 v (t.2 v) with hP
  have hP0 : ∀ t, 0 ≤ P t := fun t =>
    mul_nonneg (markWeight_nonneg hθ0.le hθ1 _) (prod_nonneg fun v _ => hq0 _ _ _)
  have htot : ∀ S, ∑ τ : V n → V n, ∏ v, q S v (τ v) = 1 := by
    intro S
    rw [← Fintype.prod_sum fun v x => q S v x]
    exact prod_eq_one fun v _ => hq1 S v
  have hmarg : ∀ S (v0 : V n) (g : V n → ℝ),
      ∑ τ : V n → V n, (∏ v, q S v (τ v)) * g (τ v0) = ∑ x, q S v0 x * g x := by
    intro S v0 g
    set q' : V n → V n → ℝ := fun v x => q S v x * (if v = v0 then g x else 1) with hq'
    have h1 : ∀ τ : V n → V n, (∏ v, q S v (τ v)) * g (τ v0) = ∏ v, q' v (τ v) := by
      intro τ
      simp only [hq', prod_mul_distrib]
      rw [prod_ite_eq' univ v0 fun v => g (τ v), if_pos (mem_univ _)]
    rw [sum_congr rfl fun τ _ => h1 τ, ← Fintype.prod_sum q']
    rw [← mul_prod_erase univ (fun v => ∑ x, q' v x) (mem_univ v0), prod_eq_one, mul_one]
    · exact sum_congr rfl fun x _ => by simp [hq']
    · intro v hv
      have : v ≠ v0 := (mem_erase.1 hv).1
      simp only [hq', if_neg this, mul_one]
      exact hq1 S v
  have hsum1 : ∑ t, P t = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hP, ← mul_sum, htot, mul_one]
    exact sum_markWeight θ
  -- the number of centres
  have himg : ∑ t, P t * ((univ.image t.2).card : ℝ) ≤ 10 * n / √d := by
    set cent : Finset (V n) → V n → ℝ := fun S v => if Chooses S v then 0 else 1 with hcent
    have h1 : ∀ t : Finset (V n) × (V n → V n),
        P t * ((univ.image t.2).card : ℝ) ≤ P t * ∑ v, cent t.1 v := by
      intro t
      rcases (hP0 t).lt_or_eq with h | h
      swap
      · rw [← h, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ h.le
      have hne : ∀ v, q t.1 v (t.2 v) ≠ 0 := by
        intro v hv
        have : ∏ v, q t.1 v (t.2 v) = 0 := prod_eq_zero (mem_univ v) hv
        simp only [hP, this, mul_zero, lt_irrefl] at h
      have hsub : univ.image t.2 ⊆ ({v | ¬ Chooses t.1 v} : Finset (V n)) := by
        intro x hx
        obtain ⟨v, _, rfl⟩ := mem_image.1 hx
        refine mem_filter.2 ⟨mem_univ _, fun hc => ?_⟩
        have h2 := hne v
        simp only [hq] at h2
        by_cases hv : Chooses t.1 v
        · rw [if_pos hv] at h2
          split_ifs at h2 with h3
          · exact hc.1 (mem_inter.1 h3).2
          · exact h2 rfl
        · rw [if_neg hv] at h2
          split_ifs at h2 with h3
          · rw [h3] at hc; exact hv hc
          · exact h2 rfl
      refine (Nat.cast_le.2 (card_le_card hsub)).trans_eq ?_
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun v _ => by simp only [hcent, ite_not]
    have h2 : ∑ t, P t * ∑ v, cent t.1 v = ∑ v, ∑ S, markWeight θ S * cent S v := by
      rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (V n)))]
      refine sum_congr rfl fun S _ => ?_
      simp only [hP]
      rw [← sum_mul, ← mul_sum, htot, mul_one, mul_sum]
    have h3 : ∀ v, ∑ S, markWeight θ S * cent S v ≤ θ + 4 / √d := by
      intro v
      set X : Finset (V n) → ℝ := fun S => ((nbrs E v ∩ S).card : ℝ) with hX
      have h4 : ∀ S, markWeight θ S * cent S v ≤ markWeight θ S * (if v ∈ S then 1 else 0)
          + markWeight θ S * (X S - θ * (nbrs E v).card) ^ 2 * (4 / d) := by
        intro S
        have hw := markWeight_nonneg hθ0.le hθ1 S
        have h5 : cent S v ≤ (if v ∈ S then (1:ℝ) else 0)
            + (X S - θ * (nbrs E v).card) ^ 2 * (4 / d) := by
          have h6 : 0 ≤ (X S - θ * (nbrs E v).card) ^ 2 * (4 / d) := by positivity
          simp only [hcent]
          split_ifs with hc hv hv
          · linarith
          · linarith
          · linarith
          · have h7 : X S < θ * d / 2 := not_le.1 fun h => hc ⟨hv, h⟩
            rw [card_nbrs hE, zero_add, ← mul_div_assoc, le_div_iff₀ hd', one_mul]
            have h8 : (θ * d) ^ 2 = d := by rw [hθd, Real.sq_sqrt hd'.le]
            have h9 : 0 ≤ X S := Nat.cast_nonneg _
            nlinarith
        refine (mul_le_mul_of_nonneg_left h5 hw).trans_eq ?_
        ring
      refine (sum_le_sum fun S _ => h4 S).trans ?_
      rw [sum_add_distrib, sum_markWeight_mem, ← sum_mul]
      have h5 := sum_markWeight_var hθ0.le (nbrs E v)
      rw [card_nbrs hE] at h5 ⊢
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_)
      rw [hθd]
      field_simp
      rw [Real.sq_sqrt hd'.le]
    refine (sum_le_sum fun t _ => h1 t).trans ?_
    rw [h2]
    refine (sum_le_sum fun v _ => h3 v).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, hθ]
    push_cast
    ring
  -- the change of the prices
  have hcost : ∀ f : V n → ℝ, ∑ t, P t * ∑ v, |f v - f (t.2 v)|
      ≤ 4 * esum d E (fun e => |grad f e|) := by
    intro f
    have h1 : ∑ t, P t * ∑ v, |f v - f (t.2 v)|
        = ∑ v, ∑ S, markWeight θ S * ∑ x, q S v x * |f v - f x| := by
      simp_rw [mul_sum (univ : Finset (V n))]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sum, ← hmarg S v fun x => |f v - f x|, mul_sum]
      exact sum_congr rfl fun τ _ => by simp only [hP]; ring
    have h2 : ∀ v, ∑ S, markWeight θ S * ∑ x, q S v x * |f v - f x|
        ≤ (2 / d) * ∑ u ∈ nbrs E v, |f v - f u| := by
      intro v
      have h3 : ∀ S, markWeight θ S * ∑ x, q S v x * |f v - f x|
          ≤ ∑ u ∈ nbrs E v, markWeight θ S * (if u ∈ S then 1 else 0)
              * (2 / (θ * d) * |f v - f u|) := by
        intro S
        have hw := markWeight_nonneg hθ0.le hθ1 S
        have h4 : ∑ x, q S v x * |f v - f x|
            ≤ ∑ u ∈ nbrs E v ∩ S, 2 / (θ * d) * |f v - f u| := by
          by_cases hc : Chooses S v
          · have h5 : ∀ x, q S v x * |f v - f x|
                = if x ∈ nbrs E v ∩ S then 1 / ((nbrs E v ∩ S).card : ℝ) * |f v - f x|
                  else 0 := by
              intro x
              simp only [hq, if_pos hc, ite_mul, zero_mul]
            rw [sum_congr rfl fun x _ => h5 x, sum_ite_mem, univ_inter]
            refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [div_le_div_iff₀ (hpos S v hc) (by positivity)]
            have := hc.2
            linarith
          · have h5 : ∀ x, q S v x * |f v - f x| = 0 := by
              intro x
              simp only [hq, if_neg hc]
              split_ifs with h
              · simp [h]
              · simp
            rw [sum_eq_zero fun x _ => h5 x]
            exact sum_nonneg fun u _ => by positivity
        refine (mul_le_mul_of_nonneg_left h4 hw).trans_eq ?_
        rw [← sum_ite_mem, mul_sum]
        exact sum_congr rfl fun u _ => by split_ifs <;> ring
      refine (sum_le_sum fun S _ => h3 S).trans_eq ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_mul, sum_markWeight_mem]
      field_simp
    rw [h1]
    refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
    rw [← mul_sum, sum_nbrs]
    unfold esum
    ring
  -- reindex by `Fin N`
  set φ := (Fintype.equivFin (Finset (V n) × (V n → V n))).symm
  refine ⟨_, fun k => P (φ k), fun k => (φ k).2, fun k => hP0 _, ?_, ?_, fun f => ?_⟩
  · rw [φ.sum_comp P]; exact hsum1
  · rw [φ.sum_comp fun t => P t * ((univ.image t.2).card : ℝ)]; exact himg
  · rw [φ.sum_comp fun t => P t * ∑ v, |f v - f (t.2 v)|]; exact hcost f

end RandomAssignment
