module

public import Schedules.Expansion

/-!
# Lemma 2: the two expansions of the edge probability

Explicit constants: `N ≥ 10^10`, `t ≤ N / 1000`.
-/

@[expose] public section


namespace Schedules

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {N t m : ℕ} {A : Finset V} {u v v' w x : V}

/-- The standing assumptions on the sizes. -/
structure Sizes (N t : ℕ) : Prop where
  large : 10000000000 ≤ N
  small : 1000 * t ≤ N

theorem even_of_card (hev : Even N) (hA : A.card + 2 * m = N) : Even A.card := by
  obtain ⟨p, hp⟩ := hev
  exact ⟨p - m, by omega⟩

theorem host_nonempty (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hA : A.card + 2 * m = N)
    (hm : 5000 * m ≤ N) : (pm G A).Nonempty := by
  have := s.large
  have := s.small
  exact pm_nonempty (even_of_card hev hA) (fun a _ => card_miss_le h a) (by omega)

/-- Lemma 1 in the host: `|j π - 1| ≤ 81 (2m + 1) / N`. -/
theorem coarse (h : IsHost G N t) (s : Sizes N t) (hev : Even N) (hA : A.card + 2 * m = N) (hm : 5000 * m ≤ N)
    (hu : u ∈ A) (hv : v ∈ nbr G A u) :
    |((N : ℝ) - 1 - t) * prE G A u v - 1| ≤ 81 * (2 * m + 1) / N := by
  have := s.large
  have := s.small
  have := abs_mul_prE_sub_one_le (G := G) (N := N) (d := t) (r := 2 * m) (D0 := (N : ℝ) - 1 - t) (by omega)
    s.small (by omega) (even_of_card hev hA) (by omega) (fun a _ => card_miss_le h a)
    (fun a ha => abs_deg_sub_le h hA ha) hu hv
  simpa using this

/-! ## Real inequalities -/

/-- The difference `j (s' - s)` in part (b). -/
theorem ratio_alg {N t m j T T' f f' K S S' E E' s s' R θ : ℝ} (hN : 10000000000 ≤ N) (ht : 0 ≤ t)
    (htN : 1000 * t ≤ N) (hm : 0 ≤ m) (hR : 0 ≤ R) (hj : j = N - 1 - t)
    (hT : |T - (t - t ^ 2 / N)| ≤ R + 2 * m + 1) (hT' : |T' - (t - t ^ 2 / N)| ≤ R + 2 * m + 1)
    (hd : T' - T = f' - f) (hf0 : 0 ≤ f) (hf : f ≤ 2 * m) (hf0' : 0 ≤ f') (hf' : f' ≤ 2 * m)
    (hK : |K| ≤ 5 * (m + 1))
    (hS : |S - (2 * m + 1) * (t ^ 2 / N - t ^ 3 / N ^ 2)| ≤ (2 * m + 1) * (2 * R + 2 * m + 1))
    (hS' : |S' - (2 * m + 1) * (t ^ 2 / N - t ^ 3 / N ^ 2)| ≤ (2 * m + 1) * (2 * R + 2 * m + 1))
    (hE : |E| ≤ t * θ) (hE' : |E'| ≤ t * θ)
    (es : j * s = T * (1 + (K - f) / j) - S / j + E) (es' : j * s' = T' * (1 + (K - f') / j) - S' / j + E') :
    |j * (s' - s) - (f' - f) * (1 - t / N)| ≤ 30 * ((m + 1) ^ 2 * (R + 1)) / N + 2 * t * θ := by
  have hN0 : 0 < N := by linarith
  have hj0 : 0 < j := by rw [hj]; linarith
  have hjN : 998 / 1000 * N ≤ j := by rw [hj]; linarith
  set τ := t - t ^ 2 / N with hτ
  have hτj : τ = (t / N) * (j + 1) := by rw [hτ, hj]; field_simp; ring
  set a := T - τ with ha
  set a' := T' - τ with ha'
  set δ := f' - f with hδ
  have key : j * (s' - s) - δ * (1 - t / N) =
      (δ * K - δ * (t / N) - (a' * f' - a * f) - (S' - S)) / j + (E' - E) := by
    have eT : T = τ + a := by rw [ha]; ring
    have eT' : T' = τ + a' := by rw [ha']; ring
    have eaa : a' = a + δ := by rw [ha, ha', ← hd]; ring
    have ef : f' = f + δ := by rw [hδ]; ring
    rw [mul_sub, es, es', eT, eT', eaa, ef, hτj]
    have := hj0.ne'
    field_simp
    ring
  have hq : 0 ≤ t / N := div_nonneg ht hN0.le
  have hq1 : t / N ≤ 1 / 1000 := by rw [div_le_iff₀ hN0]; linarith
  have δm : |δ| ≤ 2 * m := by rw [abs_le, hδ]; constructor <;> linarith
  have b1 : |δ * K| ≤ 2 * m * (5 * (m + 1)) := by
    rw [abs_mul]; exact mul_le_mul δm hK (abs_nonneg _) (by positivity)
  have b2 : |δ * (t / N)| ≤ 2 * m := by
    rw [abs_mul, abs_of_nonneg hq]
    have := mul_le_mul δm (hq1.trans (by norm_num : (1 : ℝ) / 1000 ≤ 1)) hq (by positivity)
    linarith
  have b3 : |a' * f' - a * f| ≤ (R + 2 * m + 1) * (2 * m) + (R + 2 * m + 1) * (2 * m) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hf0']; exact mul_le_mul hT' hf' hf0' (by positivity)
    · rw [abs_mul, abs_of_nonneg hf0]; exact mul_le_mul hT hf hf0 (by positivity)
  have b4 : |S' - S| ≤ (2 * m + 1) * (2 * R + 2 * m + 1) + (2 * m + 1) * (2 * R + 2 * m + 1) := by
    have e : S' - S = (S' - (2 * m + 1) * (t ^ 2 / N - t ^ 3 / N ^ 2)) -
        (S - (2 * m + 1) * (t ^ 2 / N - t ^ 3 / N ^ 2)) := by ring
    rw [e]; exact (abs_sub _ _).trans (add_le_add hS' hS)
  have num : |δ * K - δ * (t / N) - (a' * f' - a * f) - (S' - S)| ≤ 29 * ((m + 1) ^ 2 * (R + 1)) := by
    refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3)) b4) ?_)
    nlinarith [mul_nonneg hm hR, mul_nonneg (mul_nonneg hm hm) hR]
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hj0, div_le_div_iff₀ hj0 hN0]
    refine (mul_le_mul_of_nonneg_right num hN0.le).trans ?_
    have P : 0 ≤ (m + 1) ^ 2 * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hjN P]
  · exact (abs_sub _ _).trans (by linarith)

/-- From `j (s' - s)` to the ratio of two edge probabilities. -/
theorem eta_bound {N j s s' δ q D σ M : ℝ} (hN : 10000000000 ≤ N) (hj : 998 / 1000 * N ≤ j)
    (hs : s ≤ 1 / 100) (hD : |j * (s' - s) - δ * (1 - q)| ≤ D) (hσ : |δ * (s - q)| ≤ σ)
    (hM : (D + σ) * (102 / 100) ≤ M) : |(s' - s) / (1 - s) - δ / j| ≤ M / N := by
  have hN0 : 0 < N := by linarith
  have hj0 : 0 < j := by linarith
  have h1 : 0 < 1 - s := by linarith
  have e : (s' - s) / (1 - s) - δ / j = (j * (s' - s) - δ * (1 - q) + δ * (s - q)) / (j * (1 - s)) := by
    have := h1.ne'
    have := hj0.ne'
    field_simp
    ring
  have num : |j * (s' - s) - δ * (1 - q) + δ * (s - q)| ≤ D + σ := (abs_add_le _ _).trans (add_le_add hD hσ)
  have den : (100 / 102) * N ≤ j * (1 - s) := by
    have := mul_le_mul hj (show 99 / 100 ≤ 1 - s by linarith) (by norm_num) hj0.le
    linarith
  have den0 : 0 < j * (1 - s) := mul_pos hj0 h1
  rw [e, abs_div, abs_of_pos den0, div_le_div_iff₀ den0 hN0]
  have T0 : 0 ≤ D + σ := (abs_nonneg _).trans num
  have h2 := mul_le_mul_of_nonneg_right num hN0.le
  have h3 := mul_le_mul_of_nonneg_right hM den0.le
  have h4 := mul_le_mul_of_nonneg_left den T0
  nlinarith

/-- From `p (j - a + E) = 1` to the expansion of `j p`. -/
theorem solve {j p a E X a0 : ℝ} (hX : X = j * p) (hj : 0 < j) (h : p * (j - a + E) = 1) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 11 / 10) (ha : |a| ≤ a0) {E0 : ℝ} (hE : |E| ≤ E0) :
    |X - 1 - a / j| ≤ 11 / 10 * (a0 + E0) * a0 / j ^ 2 + 11 / 10 * E0 / j := by
  have h2 : X * (j - a + E) = j := by rw [hX, mul_assoc, h, mul_one]
  have key : X - 1 - a / j = X * (a - E) * a / j ^ 2 - X * E / j := by
    have := hj.ne'
    field_simp
    linear_combination (j + a) * h2
  have a00 : 0 ≤ a0 := (abs_nonneg _).trans ha
  have E00 : 0 ≤ E0 := (abs_nonneg _).trans hE
  rw [key]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (pow_pos hj 2), abs_mul, abs_mul, abs_of_nonneg hX0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul hX1 ((abs_sub _ _).trans (add_le_add ha hE)) (abs_nonneg _) (by norm_num)) ha
      (abs_nonneg _) (by positivity)
  · rw [abs_div, abs_of_pos hj, abs_mul, abs_of_nonneg hX0]
    exact div_le_div_of_nonneg_right (mul_le_mul hX1 hE (abs_nonneg _) (by norm_num)) hj.le

/-! ## Sums over the neighbours of `u` -/

theorem sum_fdeg_le (h : IsHost G N t) (hA : A.card + 2 * m = N) (u : V) :
    ∑ x ∈ nbr G A u, fdeg G A x ≤ 2 * m * t := by
  have e : ∑ x ∈ nbr G A u, fdeg G A x = ∑ w ∈ Aᶜ, ((nbr G A u).filter fun x => ¬G.Adj x w).card := by
    unfold fdeg
    simp only [card_filter]
    exact sum_comm
  rw [e, ← card_compl_eq h hA, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun w hw => ?_
  refine le_trans (card_le_card fun x hx => ?_) (card_fN h w).le
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  have xA := (mem_filter.1 h1).1
  exact mem_fN.2 ⟨fun q => mem_compl.1 hw (q ▸ xA), fun q => h2 q.symm⟩

theorem abs_sum_fdeg_sub_le (h : IsHost G N t) (hA : A.card + 2 * m = N) (hu : u ∈ A) {R : ℝ}
    (hR : Reg G N t R) :
    |(∑ x ∈ nbr G A u, (fdeg G A x : ℝ)) - 2 * m * ((t : ℝ) - (t : ℝ) ^ 2 / N)| ≤ 2 * m * (R + 2 * m + 1) := by
  have e : (∑ x ∈ nbr G A u, (fdeg G A x : ℝ)) =
      ∑ w ∈ Aᶜ, (((nbr G A u).filter fun x => ¬G.Adj x w).card : ℝ) := by
    have : ∑ x ∈ nbr G A u, fdeg G A x = ∑ w ∈ Aᶜ, ((nbr G A u).filter fun x => ¬G.Adj x w).card := by
      unfold fdeg
      simp only [card_filter]
      exact sum_comm
    exact_mod_cast this
  have each : ∀ w ∈ Aᶜ, |((((nbr G A u).filter fun x => ¬G.Adj x w).card : ℝ)) - ((t : ℝ) - (t : ℝ) ^ 2 / N)| ≤
      R + 2 * m + 1 := by
    intro w hw
    have uw : u ≠ w := fun q => mem_compl.1 hw (q ▸ hu)
    have sub : (nbr G A u).filter (fun x => ¬G.Adj x w) ⊆ fN G w \ fN G u := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨xA, ux⟩ := mem_filter.1 h1
      exact mem_sdiff.2 ⟨mem_fN.2 ⟨fun q => mem_compl.1 hw (q ▸ xA), fun q => h2 q.symm⟩,
        fun q => (mem_fN.1 q).2 ux⟩
    have sup : fN G w \ fN G u ⊆ (nbr G A u).filter (fun x => ¬G.Adj x w) ∪ insert u Aᶜ := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨xw, wx⟩ := mem_fN.1 h1
      rw [mem_union, mem_insert, mem_compl]
      by_cases xu : x = u
      · exact Or.inr (Or.inl xu)
      by_cases xA : x ∈ A
      swap
      · exact Or.inr (Or.inr xA)
      refine Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨xA, ?_⟩, fun q => wx q.symm⟩)
      by_contra ux
      exact h2 (mem_fN.2 ⟨xu, ux⟩)
    have c1 := card_le_card sub
    have c2 := (card_le_card sup).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    rw [card_compl_eq h hA] at c2
    have e1 := card_sdiff_add_card_inter (fN G w) (fN G u)
    rw [card_fN h w] at e1
    have r := abs_le.1 (hR.two w u uw.symm)
    have d1 : ((((nbr G A u).filter fun x => ¬G.Adj x w).card : ℝ)) ≤ (fN G w \ fN G u).card := by exact_mod_cast c1
    have d2 : ((fN G w \ fN G u).card : ℝ) ≤
        (((nbr G A u).filter fun x => ¬G.Adj x w).card : ℝ) + 2 * m + 1 := by
      have : (fN G w \ fN G u).card ≤ ((nbr G A u).filter fun x => ¬G.Adj x w).card + 2 * m + 1 := by omega
      exact_mod_cast this
    have d3 : ((fN G w \ fN G u).card : ℝ) + (fN G w ∩ fN G u).card = t := by exact_mod_cast e1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [r.1, r.2]
  have c : (2 : ℝ) * m * ((t : ℝ) - (t : ℝ) ^ 2 / N) = ∑ w ∈ Aᶜ, ((t : ℝ) - (t : ℝ) ^ 2 / N) := by
    rw [sum_const, card_compl_eq h hA, nsmul_eq_mul]; push_cast; ring
  rw [e, c, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [card_compl_eq h hA, nsmul_eq_mul]; push_cast; ring

/-! ## Summing the ratios -/

/-- `1 / π(uv) = deg (1 + f(v)/j) - Σ f / j - Σ η`. -/
theorem sum_ratios (hu : u ∈ A) (hne : (pm G A).Nonempty) {j : ℝ} (η : V → ℝ)
    (rat : ∀ b ∈ nbr G A u, prE G A u b =
      prE G A u v * (1 - ((fdeg G A b : ℝ) - fdeg G A v) / j - η b)) :
    prE G A u v * ((nbr G A u).card * (1 + (fdeg G A v : ℝ) / j) -
      (∑ b ∈ nbr G A u, (fdeg G A b : ℝ)) / j - ∑ b ∈ nbr G A u, η b) = 1 := by
  have h1 := sum_prE (G := G) hu hne
  rw [sum_congr rfl rat, ← mul_sum] at h1
  refine Eq.trans ?_ h1
  congr 1
  have e : ∀ b ∈ nbr G A u, 1 - ((fdeg G A b : ℝ) - fdeg G A v) / j - η b =
      (1 + (fdeg G A v : ℝ) / j) - (fdeg G A b : ℝ) / j - η b := fun b _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_div]

/-! ## Part (b) -/

/-- The error of the second order expansion. -/
noncomputable def dev (G : SimpleGraph V) [DecidableRel G.Adj] (N t m : ℕ) (q : ℝ) (A : Finset V) (u v : V) : ℝ :=
  ((N : ℝ) - 1 - t) * prE G A u v - 1 -
    (2 * m * (1 + q) - fdeg G A u - fdeg G A v) / ((N : ℝ) - 1 - t)

end Schedules
