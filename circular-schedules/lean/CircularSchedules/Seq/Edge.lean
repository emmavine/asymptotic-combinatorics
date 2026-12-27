module

public import Schedules.EdgeProbability

/-!
# One edge

`G` is a graph on `N = j + 1 + t` vertices in which `x` has degree `j`, or `j - 1` if `x ∈ P`. For an edge `uv` with
`u, v ∉ P`, the inverse of its probability in a uniform perfect matching of `G` is `j + |P|/j + O((t+1)/N)`.
-/

@[expose] public section

namespace CircularSchedules.Seq
open Finset Equiv Schedules

noncomputable section

lemma real_step {j N T p0 p1 s s' g a b : ℝ} (hN : 1000000 ≤ N) (hT : 1 ≤ T) (hTN : 1000 * T ≤ N) (hj : N / 2 ≤ j)
    (h1 : |j * s' - a| ≤ 324 * T / N) (h2 : |j * s - b| ≤ 324 * T / N) (hab : a - b = -g) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (b0 : 0 ≤ b) (bT : b ≤ T) (hp : 0 ≤ p0) (e : p0 * (1 - s') = p1 * (1 - s)) :
    |p1 - p0 * (1 + g / j)| ≤ p0 * (1400 * T / N ^ 2) := by
  have N0 : 0 < N := by linarith
  have j0 : 0 < j := by linarith
  set θ := 324 * T / N with hθ
  have θ1 : θ ≤ 324 / 1000 := by rw [hθ, div_le_iff₀ N0]; linarith
  have θ0 : 0 ≤ θ := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hs : |s| ≤ 4 * T / N := by
    have : |j * s| ≤ 2 * T := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos j0] at this
    rw [le_div_iff₀ N0]
    nlinarith [abs_nonneg s]
  have hs1 : |s| ≤ 1 / 100 := hs.trans (by rw [div_le_iff₀ N0]; linarith)
  have q0 : 99 / 100 ≤ 1 - s := by linarith [(abs_le.1 hs1).2]
  have q1 : 0 < 1 - s := by linarith
  have key : p1 - p0 * (1 + g / j) = p0 * ((j * s - j * s' - g + g * s) / (j * (1 - s))) := by
    have : p1 = p0 * (1 - s') / (1 - s) := by rw [e]; field_simp
    rw [this]; field_simp; ring
  rw [key, abs_mul, abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [abs_div, abs_of_pos (mul_pos j0 q1), div_le_iff₀ (mul_pos j0 q1)]
  have n1 : |j * s - j * s' - g + g * s| ≤ 2 * θ + 4 * T / N := by
    have h3 : |g * s| ≤ 4 * T / N := by
      rw [abs_mul, abs_of_nonneg g0]
      calc _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right g1 (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hs
    obtain ⟨c1, c2⟩ := abs_le.1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine n1.trans ?_
  have h4 : N / 2 * (99 / 100) ≤ j * (1 - s) := mul_le_mul hj q0 (by norm_num) j0.le
  calc 2 * θ + 4 * T / N = 652 * (T / N) := by rw [hθ]; ring
    _ ≤ 693 * (T / N) := by have : 0 ≤ T / N := by positivity
                            linarith
    _ = 1400 * T / N ^ 2 * (N / 2 * (99 / 100)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

variable {N t j : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {P : Finset (Fin N)}

/-- Degrees `j` outside `P`, `j - 1` on `P`. -/
structure Near (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (P : Finset (Fin N)) (t j : ℕ) : Prop where
  card : N = j + 1 + t
  deg : ∀ x, (nbr G univ x).card + (if x ∈ P then 1 else 0) = j
  even : Even N
  large : 1000000 ≤ N
  small : 1000 * (t + 1) ≤ N

lemma Near.miss_le (h : Near G P t j) (x : Fin N) : (miss G univ x).card ≤ t + 1 := by
  have h1 := nbr_card_add_miss (G := G) (mem_univ x)
  have h2 := h.deg x
  have h3 := h.card
  rw [card_univ, Fintype.card_fin] at h1
  split_ifs at h2 <;> omega

lemma Near.j_ge (h : Near G P t j) : (N : ℝ) / 2 ≤ j := by
  have h1 := h.card; have h2 := h.small; have h3 := h.large
  have : N ≤ 2 * j := by omega
  have : (N : ℝ) ≤ 2 * j := by exact_mod_cast this
  linarith

section Pair
variable {u a : Fin N}

lemma card_sub_pair (hua : u ≠ a) : (univ \ {u, a} : Finset (Fin N)).card + 2 = N := by
  have := card_sdiff_add_card_eq_card (subset_univ ({u, a} : Finset (Fin N)))
  rwa [card_pair hua, card_univ, Fintype.card_fin] at this

lemma miss_sub (A : Finset (Fin N)) (x : Fin N) : (miss G A x).card ≤ (miss G univ x).card :=
  card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩

lemma Near.nonempty (h : Near G P t j) {A : Finset (Fin N)} (hA : Even A.card) (hc : N ≤ 2 * A.card) :
    (pm G A).Nonempty := by
  have h1 := h.small; have h2 := h.large
  exact pm_nonempty hA (fun x _ => (miss_sub A x).trans (h.miss_le x)) (by omega)

/-- After removing two vertices all the probabilities are `(1 + O(1/N)) / j`. -/
lemma Near.first (h : Near G P t j) (hua : u ≠ a) {b x : Fin N} (hb : b ∈ univ \ {u, a})
    (hx : x ∈ nbr G (univ \ {u, a}) b) : |(j : ℝ) * prE G (univ \ {u, a}) b x - 1| ≤ 324 / N := by
  have c2 := card_sub_pair hua
  have h1 := h.small; have h2 := h.large
  have ev : Even (univ \ {u, a} : Finset (Fin N)).card := by
    have := h.even
    rw [← c2] at this
    exact (Nat.even_add.1 this).2 even_two
  have := abs_mul_prE_sub_one_le (G := G) (A := univ \ {u, a}) (N := N) (d := t + 1) (r := 3) (D0 := j) h2 h1 (by omega) ev
    (by omega) (fun x _ => (miss_sub _ x).trans (h.miss_le x)) (fun y hy => by
      have d := h.deg y
      have s1 : (nbr G (univ \ {u, a}) y).card ≤ (nbr G univ y).card :=
        card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩
      have s2 : (nbr G univ y).card ≤ (nbr G (univ \ {u, a}) y).card + 2 := by
        have : nbr G univ y ⊆ nbr G (univ \ {u, a}) y ∪ {u, a} := fun z hz => by
          by_cases q : z ∈ ({u, a} : Finset (Fin N))
          · exact mem_union_right _ q
          · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, q⟩, (mem_filter.1 hz).2⟩)
        exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
      have b1 : (nbr G (univ \ {u, a}) y).card ≤ j := by omega
      have b2 : j ≤ (nbr G (univ \ {u, a}) y).card + 3 := by split_ifs at d <;> omega
      have b1' : ((nbr G (univ \ {u, a}) y).card : ℝ) ≤ j := by exact_mod_cast b1
      have b2' : (j : ℝ) ≤ (nbr G (univ \ {u, a}) y).card + 3 := by exact_mod_cast b2
      rw [abs_le]; push_cast; constructor <;> linarith) hb hx
  refine this.trans (le_of_eq ?_)
  push_cast; norm_num

/-- The sums `s`, `s'` of the identity. -/
lemma Near.sum_diff (h : Near G P t j) {b : Fin N} (ua : G.Adj u a) (ub : G.Adj u b) (hab : a ≠ b) :
    |(j : ℝ) * ∑ x ∈ diffN G univ a b, prE G (univ \ {u, a}) b x - (diffN G univ a b).card| ≤ 324 * (t + 1 : ℝ) / N ∧
      (diffN G univ a b).card ≤ t + 1 := by
  have hc : (diffN G univ a b).card ≤ t + 1 := by
    refine le_trans (card_le_card fun x hx => ?_) (h.miss_le a)
    obtain ⟨-, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, h2.2, h2.1⟩
  refine ⟨?_, hc⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by have := h.large; omega : 0 < N)
  have hb : b ∈ univ \ {u, a} := by simp [ub.ne', hab.symm]
  calc _ = |∑ x ∈ diffN G univ a b, ((j : ℝ) * prE G (univ \ {u, a}) b x - 1)| := by
        rw [sum_sub_distrib, ← mul_sum]; simp
    _ ≤ ∑ _x ∈ diffN G univ a b, 324 / (N : ℝ) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
        refine h.first ua.ne hb (mem_filter.2 ⟨?_, (mem_filter.1 h1).2⟩)
        have : x ≠ u := fun q => h2 (q ▸ ua.symm)
        simp [this, h3])
    _ = (diffN G univ a b).card * (324 / (N : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (t + 1 : ℝ) * (324 / N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hc
    _ = _ := by ring

end Pair

/-- **Formula (1.1).** -/
theorem Near.edge (h : Near G P t j) {u v : Fin N} (uv : G.Adj u v) (hu : u ∉ P) (hv : v ∉ P) :
    0 < prE G univ u v ∧ |(prE G univ u v)⁻¹ - (j + P.card / j)| ≤ 1402 * (t + 1 : ℝ) / N := by
  have hN : (1000000 : ℝ) ≤ N := by exact_mod_cast h.large
  have N0 : (0 : ℝ) < N := by linarith
  have hT : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hTN : 1000 * ((t : ℝ) + 1) ≤ N := by exact_mod_cast h.small
  have hj := h.j_ge
  have j0 : (0 : ℝ) < j := by linarith
  have eN : Even (univ : Finset (Fin N)).card := by rw [card_univ, Fintype.card_fin]; exact h.even
  have ne0 : (pm G univ).Nonempty := h.nonempty eN (by rw [card_univ, Fintype.card_fin]; omega)
  have neP : ∀ a, G.Adj u a → (pm G (univ \ {u, a})).Nonempty := fun a ha => by
    have c2 := card_sub_pair ha.ne
    refine h.nonempty ?_ (by have := h.large; omega)
    have := h.even
    rw [← c2] at this
    exact (Nat.even_add.1 this).2 even_two
  set π := prE G univ u v with hπ
  have p0 : 0 < π := by
    rw [hπ]; unfold prE
    rw [card_pmE (mem_univ u) (mem_univ v) uv]
    exact div_pos (by exact_mod_cast card_pos.2 (neP v uv)) (by exact_mod_cast card_pos.2 ne0)
  refine ⟨p0, ?_⟩
  let g : Fin N → ℝ := fun x => if x ∈ P then 1 else 0
  have each : ∀ v' ∈ nbr G univ u, |prE G univ u v' - π * (1 + g v' / j)| ≤ π * (1400 * (t + 1 : ℝ) / (N : ℝ) ^ 2) := by
    intro v' hv'
    have uv' := (mem_filter.1 hv').2
    by_cases q : v = v'
    · subst q
      have z : prE G univ u v - π * (1 + g v / j) = 0 := by simp only [g, if_neg hv]; rw [hπ]; ring
      rw [z, abs_zero]
      exact mul_nonneg p0.le (by positivity)
    have id := prE_identity (G := G) (A := univ) (mem_univ u) (mem_univ v) (mem_univ v') uv uv' q (neP v uv) (neP v' uv')
    obtain ⟨s1, c1⟩ := h.sum_diff uv uv' q
    obtain ⟨s2, c2⟩ := h.sum_diff uv' uv (Ne.symm q)
    have dc := card_nbr_sub (G := G) (A := univ) (mem_univ v) (mem_univ v')
    refine real_step hN hT hTN hj s1 s2 ?_ ?_ ?_ (Nat.cast_nonneg _) (by exact_mod_cast c2) p0.le id
    · rw [dc]
      have d1 := h.deg v; have d2 := h.deg v'
      rw [if_neg hv, add_zero] at d1
      have d2' : ((nbr G univ v').card : ℝ) + g v' = j := by
        simp only [g]; rw [← d2]; push_cast; rfl
      have d1' : ((nbr G univ v).card : ℝ) = j := by exact_mod_cast d1
      linarith
    · simp only [g]; split_ifs <;> norm_num
    · simp only [g]; split_ifs <;> norm_num
  have deg : ((nbr G univ u).card : ℝ) = j := by
    have := h.deg u; rw [if_neg hu, add_zero] at this; exact_mod_cast this
  have total := sum_prE (G := G) (mem_univ u) ne0
  set q : ℝ := ((nbr G univ u ∩ P).card : ℝ) with hq
  have sg : ∑ v' ∈ nbr G univ u, π * (1 + g v' / j) = π * (j + q / j) := by
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, deg, ← sum_div]
    simp only [g]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have err : |1 - π * (j + q / j)| ≤ π * (1400 * (t + 1 : ℝ) / N) := by
    have z : 1 - π * (j + q / j) = ∑ v' ∈ nbr G univ u, (prE G univ u v' - π * (1 + g v' / j)) := by
      rw [sum_sub_distrib, sg]; exact congrArg (· - _) total.symm
    rw [z]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
    rw [sum_const, nsmul_eq_mul, deg]
    have jN : (j : ℝ) ≤ N := by exact_mod_cast (by have := h.card; omega : j ≤ N)
    calc _ ≤ (N : ℝ) * (π * (1400 * (t + 1 : ℝ) / (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right jN (by positivity)
      _ = _ := by field_simp
  have qP : |q - P.card| ≤ t + 1 := by
    have h1 : (nbr G univ u ∩ P).card ≤ P.card := card_le_card inter_subset_right
    have h2 : P.card ≤ (nbr G univ u ∩ P).card + (miss G univ u).card := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      by_cases a : G.Adj u x
      · exact mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, a⟩, hx⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun e => hu (e ▸ hx), a⟩)
    have h3 := h.miss_le u
    have h1' : q ≤ P.card := by rw [hq]; exact_mod_cast h1
    have h2' : (P.card : ℝ) ≤ q + (t + 1) := by rw [hq]; exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_le]; constructor <;> linarith
  have e1 : |π⁻¹ - (j + q / j)| ≤ 1400 * (t + 1 : ℝ) / N := by
    have : π⁻¹ - (j + q / j) = π⁻¹ * (1 - π * (j + q / j)) := by field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.2 p0), inv_mul_le_iff₀ p0]
    exact err
  have e2 : |(j + q / j) - (j + P.card / j)| ≤ 2 * (t + 1 : ℝ) / N := by
    have : (j + q / j) - (j + P.card / j) = (q - P.card) / j := by ring
    rw [this, abs_div, abs_of_pos j0, div_le_div_iff₀ j0 N0]
    nlinarith [abs_nonneg (q - P.card)]
  calc _ ≤ _ := abs_sub_le _ (j + q / j) _
    _ ≤ 1400 * (t + 1 : ℝ) / N + 2 * (t + 1 : ℝ) / N := add_le_add e1 e2
    _ = _ := by ring

end
end CircularSchedules.Seq
