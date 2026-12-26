module

public import Superposition.PairClose

/-!
# The six main terms
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ} (P Q : Perm (Fin n))

/-- The number of sets of `sep` of size `z`. -/
def cz (z : ℕ) : ℕ := ((sep P Q).filter fun Z => Z.card = z).card

theorem mem_sep_not_com {Z : Finset (Fin n)} (hZ : Z ∈ sep P Q) {y : Fin n} (hy : y ∈ Z) : y ∉ com P Q := by
  intro h
  have fix : (Q⁻¹ * P) y = y := by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact (mem_filter.1 h).2
  exact disjoint_left.1 (mem_filter.1 hZ).2 hy (mem_map.2 ⟨y, hy, fix⟩)

theorem not_com_ne {y : Fin n} (hy : y ∉ com P Q) : (Q⁻¹ * P) y ≠ y := by
  intro h
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at h
  exact hy (mem_filter.2 ⟨mem_univ _, h⟩)

theorem cz_zero : cz P Q 0 = 1 := by
  unfold cz
  rw [card_eq_one]
  refine ⟨∅, ?_⟩
  ext Z
  simp only [mem_filter, card_eq_zero, mem_singleton]
  refine ⟨fun h => h.2, fun h => ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h⟩⟩
  rw [h]; exact disjoint_empty_left _

theorem card_noncom : (com P Q)ᶜ.card = n - co P Q := by rw [card_compl, Fintype.card_fin, card_com]

theorem cz_one : cz P Q 1 = n - co P Q := by
  rw [← card_noncom, ← Nat.choose_one_right (com P Q)ᶜ.card, ← card_powersetCard]
  unfold cz
  congr 1
  ext Z
  rw [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun y hy => mem_compl.2 (mem_sep_not_com P Q h1 hy), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h2⟩
    obtain ⟨y, rfl⟩ := card_eq_one.1 h2
    rw [map_singleton, disjoint_singleton]
    exact (not_com_ne P Q (mem_compl.1 (h1 (mem_singleton_self y)))).symm

theorem cz_two_le : cz P Q 2 ≤ (n - co P Q).choose 2 := by
  rw [← card_noncom, ← card_powersetCard]
  refine card_le_card fun Z hZ => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hZ
  exact mem_powersetCard.2 ⟨fun y hy => mem_compl.2 (mem_sep_not_com P Q h1 hy), h2⟩

theorem le_cz_two : (n - co P Q).choose 2 ≤ cz P Q 2 + (n - co P Q) := by
  classical
  rw [← card_noncom, ← card_powersetCard]
  have sub : powersetCard 2 (com P Q)ᶜ ⊆ ((sep P Q).filter fun Z => Z.card = 2) ∪
      (com P Q)ᶜ.image fun y => ({y, (Q⁻¹ * P) y} : Finset (Fin n)) := by
    intro Z hZ
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hZ
    by_cases s : Z ∈ sep P Q
    · exact mem_union_left _ (mem_filter.2 ⟨s, h2⟩)
    refine mem_union_right _ ?_
    have : ¬Disjoint Z (Z.map (Q⁻¹ * P).toEmbedding) := fun d => s (mem_filter.2 ⟨mem_univ _, d⟩)
    rw [not_disjoint_iff] at this
    obtain ⟨b, bZ, bK⟩ := this
    obtain ⟨y, yZ, e⟩ := mem_map.1 bK
    refine mem_image.2 ⟨y, h1 yZ, ?_⟩
    have ne := not_com_ne P Q (mem_compl.1 (h1 yZ))
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      rcases mem_insert.1 hu with h | h
      · rw [h]; exact yZ
      · rw [mem_singleton.1 h, show (Q⁻¹ * P) y = b from e]; exact bZ
    · rw [h2, card_pair ne.symm]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- The sum over the sets with `|A| + |Z| ≤ 2`. -/
theorem main_eq (F : ℕ → ℕ → ℝ) :
    ∑ x ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => x.1.card + x.2.card ≤ 2), F x.1.card x.2.card =
      F 0 0 + ((n - co P Q : ℕ) : ℝ) * F 0 1 + cz P Q 2 * F 0 2 + (co P Q : ℝ) * F 1 0 +
        (co P Q : ℝ) * ((n - co P Q : ℕ) : ℝ) * F 1 1 + ((co P Q).choose 2 : ℝ) * F 2 0 := by
  classical
  set I : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} with hI
  set S := ((com P Q).powerset ×ˢ sep P Q).filter (fun x => x.1.card + x.2.card ≤ 2) with hS
  have maps : ∀ x ∈ S, (x.1.card, x.2.card) ∈ I := by
    intro x hx
    have h := (mem_filter.1 hx).2
    simp only [hI, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  rw [← sum_fiberwise_of_maps_to maps]
  have fib : ∀ i ∈ I, ∑ x ∈ S.filter (fun x => (x.1.card, x.2.card) = i), F x.1.card x.2.card =
      ((co P Q).choose i.1 : ℝ) * cz P Q i.2 * F i.1 i.2 := by
    rintro ⟨j, z⟩ hi
    have le : j + z ≤ 2 := by
      simp only [hI, mem_insert, mem_singleton, Prod.mk.injEq] at hi; omega
    have e : S.filter (fun x => (x.1.card, x.2.card) = (j, z)) =
        powersetCard j (com P Q) ×ˢ ((sep P Q).filter fun Z => Z.card = z) := by
      ext ⟨A, Z⟩
      simp only [hS, mem_filter, mem_product, mem_powerset, mem_powersetCard, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨a, b⟩, _⟩, c, d⟩; exact ⟨⟨a, c⟩, b, d⟩
      · rintro ⟨⟨a, c⟩, b, d⟩; exact ⟨⟨⟨a, b⟩, by omega⟩, c, d⟩
    have v : ∀ x ∈ S.filter (fun x => (x.1.card, x.2.card) = (j, z)), F x.1.card x.2.card = F j z := by
      intro x hx
      have := (mem_filter.1 hx).2
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    rw [sum_congr rfl v, sum_const, e, card_product, card_powersetCard, card_com, nsmul_eq_mul]
    unfold cz
    push_cast; ring
  rw [sum_congr rfl fib, hI]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [cz_zero, cz_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  ring

set_option maxHeartbeats 3200000 in
/-- The algebra of the six terms. -/
theorem alg {N w c : ℝ} (hN : 12 ≤ N) (w0 : 0 ≤ w) (wN : w ≤ N) (c1 : (N - w) * (N - w - 1) / 2 - (N - w) ≤ c)
    (c2 : c ≤ (N - w) * (N - w - 1) / 2) :
    |1 - (N - w) / (N * (N - 1)) + c / (N * (N - 1) * (N - 2) * (N - 3)) + w / N -
      w * (N - w) / (N * (N - 1) * (N - 2)) + w * (w - 1) / 2 / (N * (N - 1)) -
      (1 + (w - 1) / N + (w * (w - 1) - 1) / (2 * N ^ 2))| ≤ 60 * (1 + w) ^ 3 / N ^ 3 := by
  have n0 : 0 < N := by linarith
  have a1 : N / 2 ≤ N - 1 := by linarith
  have a2 : N / 2 ≤ N - 2 := by linarith
  have a3 : N / 2 ≤ N - 3 := by linarith
  have b1 : 0 < N - 1 := by linarith
  have b2 : 0 < N - 2 := by linarith
  have b3 : 0 < N - 3 := by linarith
  have u1 : 1 ≤ 1 + w := by linarith
  have s2 : (1 + w) ^ 2 ≤ (1 + w) ^ 3 := pow_le_pow_right₀ u1 (by norm_num)
  have s1 : (1 + w) ≤ (1 + w) ^ 3 := le_self_pow₀ u1 (by norm_num)
  have N3 : 0 < N ^ 3 := by positivity
  set p1 := w * (w - 1) / (2 * N ^ 2 * (N - 1)) with hp1
  set p2 := (w - 1) / (N ^ 2 * (N - 1)) with hp2
  set p3 := w * (N * w - 3 * N + 2) / (N ^ 2 * (N - 1) * (N - 2)) with hp3
  set p4 := c / (N * (N - 1) * (N - 2) * (N - 3)) - 1 / (2 * N ^ 2) with hp4
  have e : 1 - (N - w) / (N * (N - 1)) + c / (N * (N - 1) * (N - 2) * (N - 3)) + w / N -
      w * (N - w) / (N * (N - 1) * (N - 2)) + w * (w - 1) / 2 / (N * (N - 1)) -
      (1 + (w - 1) / N + (w * (w - 1) - 1) / (2 * N ^ 2)) = p1 + p2 + p3 + p4 := by
    have x1 : p1 = w * (w - 1) / 2 / (N * (N - 1)) - w * (w - 1) / (2 * N ^ 2) := by
      rw [hp1]; field_simp; ring
    have x2 : p2 = -((N - w) / (N * (N - 1))) + 1 / N + 1 / N ^ 2 - w / N ^ 2 := by
      rw [hp2]; field_simp; ring
    have x3 : p3 = -(w * (N - w) / (N * (N - 1) * (N - 2))) + w / N ^ 2 := by
      rw [hp3]; field_simp; ring
    rw [x1, x2, x3, hp4]
    field_simp; ring
  have q1 : |p1| ≤ (1 + w) ^ 3 / N ^ 3 := by
    have d : 0 < 2 * N ^ 2 * (N - 1) := by positivity
    rw [hp1, abs_div, abs_of_pos d, div_le_div_iff₀ d N3]
    have x : |w * (w - 1)| ≤ (1 + w) ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    have y : N ^ 3 ≤ 2 * N ^ 2 * (N - 1) := by nlinarith [mul_nonneg (sq_nonneg N) (show 0 ≤ N - 2 by linarith)]
    exact mul_le_mul (x.trans s2) y N3.le (by positivity)
  have q2 : |p2| ≤ 2 * (1 + w) ^ 3 / N ^ 3 := by
    have d : 0 < N ^ 2 * (N - 1) := by positivity
    rw [hp2, abs_div, abs_of_pos d, div_le_div_iff₀ d N3]
    have x : |w - 1| ≤ 1 + w := by rw [abs_le]; constructor <;> linarith
    have y : N ^ 3 ≤ 2 * (N ^ 2 * (N - 1)) := by nlinarith [mul_nonneg (sq_nonneg N) (show 0 ≤ N - 2 by linarith)]
    have := mul_le_mul (x.trans s1) y N3.le (by positivity)
    linarith
  have q3 : |p3| ≤ 12 * (1 + w) ^ 3 / N ^ 3 := by
    have d : 0 < N ^ 2 * (N - 1) * (N - 2) := by positivity
    rw [hp3, abs_div, abs_of_pos d, div_le_div_iff₀ d N3]
    have x : |w * (N * w - 3 * N + 2)| ≤ 3 * N * (1 + w) ^ 2 := by
      rw [abs_mul, abs_of_nonneg w0]
      have : |N * w - 3 * N + 2| ≤ 3 * N * (1 + w) := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg n0.le w0]
      calc w * |N * w - 3 * N + 2| ≤ (1 + w) * (3 * N * (1 + w)) :=
            mul_le_mul (by linarith) this (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have y : N ^ 2 / 4 ≤ (N - 1) * (N - 2) := by nlinarith
    calc |w * (N * w - 3 * N + 2)| * N ^ 3 ≤ 3 * N * (1 + w) ^ 3 * N ^ 3 :=
          mul_le_mul_of_nonneg_right (x.trans (mul_le_mul_of_nonneg_left s2 (by positivity))) N3.le
      _ = 12 * (1 + w) ^ 3 * (N ^ 2 * (N ^ 2 / 4)) := by ring
      _ ≤ 12 * (1 + w) ^ 3 * (N ^ 2 * ((N - 1) * (N - 2))) := by gcongr
      _ = _ := by ring
  have q4 : |p4| ≤ 45 * (1 + w) ^ 3 / N ^ 3 := by
    set D := N * (N - 1) * (N - 2) * (N - 3) with hD
    have D1 : N ^ 4 / 2 ≤ D := by
      have : D - N ^ 4 / 2 = N * (N ^ 2 * (N - 12) / 2 + 11 * N - 6) := by rw [hD]; ring
      have h : 0 ≤ N * (N ^ 2 * (N - 12) / 2 + 11 * N - 6) := by
        have := mul_nonneg (sq_nonneg N) (show 0 ≤ N - 12 by linarith)
        exact mul_nonneg n0.le (by linarith)
      linarith
    have D0 : 0 < D := lt_of_lt_of_le (by positivity) D1
    have e4 : p4 = (2 * c * N ^ 2 - D) / (2 * N ^ 2 * D) := by rw [hp4]; field_simp
    have d : 0 < 2 * N ^ 2 * D := by positivity
    have DD : D = N ^ 4 - 6 * N ^ 3 + 11 * N ^ 2 - 6 * N := by rw [hD]; ring
    have x : |2 * c * N ^ 2 - D| ≤ 20 * (1 + w) * N ^ 3 := by
      have wwN : w * w * N ^ 2 ≤ w * N * N ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wN w0) (sq_nonneg N)
      have c1' := mul_le_mul_of_nonneg_right c1 (show 0 ≤ 2 * N ^ 2 by positivity)
      have c2' := mul_le_mul_of_nonneg_right c2 (show 0 ≤ 2 * N ^ 2 by positivity)
      have NN : 12 * N ^ 2 ≤ N ^ 3 := by nlinarith [sq_nonneg N]
      have N1 : N ≤ N ^ 2 := by nlinarith
      have wN3 : 0 ≤ w * N ^ 3 := by positivity
      have wN2 : 0 ≤ w * N ^ 2 := by positivity
      have ww : 0 ≤ w * w * N ^ 2 := by positivity
      have wN2' : w * N ^ 2 ≤ w * N ^ 3 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg N]) w0
      rw [abs_le, DD]
      constructor <;> nlinarith
    rw [e4, abs_div, abs_of_pos d, div_le_div_iff₀ d N3]
    calc |2 * c * N ^ 2 - D| * N ^ 3 ≤ 20 * (1 + w) ^ 3 * N ^ 3 * N ^ 3 :=
          mul_le_mul_of_nonneg_right (x.trans (by gcongr)) N3.le
      _ = 20 * (1 + w) ^ 3 * (2 * N ^ 2 * (N ^ 4 / 2)) := by ring
      _ ≤ 45 * (1 + w) ^ 3 * (2 * N ^ 2 * D) := by gcongr; norm_num
  rw [e]
  have t := (abs_add_le (p1 + p2 + p3) p4).trans (add_le_add_left (abs_add_three p1 p2 p3) _)
  refine t.trans ?_
  have : (1 + w) ^ 3 / N ^ 3 + 2 * (1 + w) ^ 3 / N ^ 3 + 12 * (1 + w) ^ 3 / N ^ 3 + 45 * (1 + w) ^ 3 / N ^ 3 =
      60 * (1 + w) ^ 3 / N ^ 3 := by ring
  linarith

set_option maxHeartbeats 1600000 in
theorem pairFormula : PairFormula := by
  obtain ⟨C, C0, hC⟩ := pe_rate
  refine ⟨Real.exp 2 * Real.exp 128 + 6 * C + 60, by positivity, 12, fun n hn P Q => ?_⟩
  have n12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have wle : co P Q ≤ n := (card_le_univ (com P Q)).trans_eq (Fintype.card_fin n)
  -- casts
  have k1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have k2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have k3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have d1 : (n.descFactorial 1 : ℝ) = n := by simp
  have d2 : (n.descFactorial 2 : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, d1, k1]; ring
  have d3 : (n.descFactorial 3 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, d2, k2]; ring
  have d4 : (n.descFactorial 4 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, d3, k3]; ring
  have kw : ((n - co P Q : ℕ) : ℝ) = (n : ℝ) - co P Q := Nat.cast_sub wle
  -- the split
  have split : avoid2 P Q = (∑ x ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => x.1.card + x.2.card ≤ 2),
      (-1 : ℝ) ^ x.2.card * am n (x.1.card + 2 * x.2.card)) +
      ∑ x ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => ¬x.1.card + x.2.card ≤ 2),
        (-1 : ℝ) ^ x.2.card * am n (x.1.card + 2 * x.2.card) := by
    rw [sum_filter_add_sum_filter_not, sum_product, avoid2_eq]
  have rest := rest_le P Q (show 0 < n by omega)
  have main := main_eq P Q fun j z => (-1 : ℝ) ^ z * am n (j + 2 * z)
  rw [split, main]
  generalize ∑ x ∈ ((com P Q).powerset ×ˢ sep P Q).filter (fun x => ¬x.1.card + x.2.card ≤ 2),
    (-1 : ℝ) ^ x.2.card * am n (x.1.card + 2 * x.2.card) = r at rest ⊢
  have cu : (cz P Q 2 : ℝ) ≤ ((n : ℝ) - co P Q) * ((n : ℝ) - co P Q - 1) / 2 := by
    have : (cz P Q 2 : ℝ) ≤ ((n - co P Q).choose 2 : ℝ) := by exact_mod_cast cz_two_le P Q
    rwa [Nat.cast_choose_two, kw] at this
  have cl : ((n : ℝ) - co P Q) * ((n : ℝ) - co P Q - 1) / 2 - ((n : ℝ) - co P Q) ≤ cz P Q 2 := by
    have : ((n - co P Q).choose 2 : ℝ) ≤ cz P Q 2 + ((n - co P Q : ℕ) : ℝ) := by exact_mod_cast le_cz_two P Q
    rw [Nat.cast_choose_two, kw] at this
    linarith
  have ww : (0 : ℝ) ≤ (co P Q : ℝ) * (co P Q - 1) := by
    rcases Nat.eq_zero_or_pos (co P Q) with h | h
    · rw [h]; simp
    · exact mul_nonneg (Nat.cast_nonneg _) (by have : (1 : ℝ) ≤ co P Q := by exact_mod_cast h
                                               linarith)
  have wN : (co P Q : ℝ) ≤ n := by exact_mod_cast wle
  have w0 : (0 : ℝ) ≤ co P Q := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ cz P Q 2 := Nat.cast_nonneg _
  have E0 := hC n (by omega) 0 (by norm_num)
  have E1 := hC n (by omega) 1 (by norm_num)
  have E2 := hC n (by omega) 2 (by norm_num)
  have E3 := hC n (by omega) 3 (by norm_num)
  have E4 := hC n (by omega) 4 (by norm_num)
  simp only [am_eq (show 0 + 2 * 0 ≤ n by omega), am_eq (show 0 + 2 * 1 ≤ n by omega),
    am_eq (show 0 + 2 * 2 ≤ n by omega), am_eq (show 1 + 2 * 0 ≤ n by omega), am_eq (show 1 + 2 * 1 ≤ n by omega),
    am_eq (show 2 + 2 * 0 ≤ n by omega), Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero, kw,
    Nat.cast_choose_two]
  rw [show 2 * 2 = 4 by norm_num, show 1 + 2 = 3 by norm_num, d1, d2, d3, d4, Nat.descFactorial_zero, Nat.cast_one]
  have A := alg n12 w0 wN cl cu
  generalize (co P Q : ℝ) = w at *
  generalize (cz P Q 2 : ℝ) = c at *
  generalize pe (n - 0) = p0 at *
  generalize pe (n - 1) = p1 at *
  generalize pe (n - 2) = p2 at *
  generalize pe (n - 3) = p3 at *
  generalize pe (n - 4) = p4 at *
  generalize (n : ℝ) = N at *
  set e2 := Real.exp (-2) with he2
  have e2p : 0 < e2 := Real.exp_pos _
  have e2l : e2 ≤ 1 := by rw [he2]; exact Real.exp_le_one_iff.2 (by norm_num)
  have b1 : 0 < N - 1 := by linarith
  have b2 : 0 < N - 2 := by linarith
  have b3 : 0 < N - 3 := by linarith
  have N3 : 0 < N ^ 3 := by positivity
  have z0 : 0 ≤ N - w := by linarith
  -- the coefficients are at most one
  have f2 : |(N - w) / (N * (N - 1))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
  have f4 : |c / (N * (N - 1) * (N - 2) * (N - 3))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    have x : c ≤ N * (N - 1) := by nlinarith
    have y : 1 ≤ (N - 2) * (N - 3) := by nlinarith
    calc c ≤ N * (N - 1) * 1 := by linarith
      _ ≤ N * (N - 1) * ((N - 2) * (N - 3)) := mul_le_mul_of_nonneg_left y (by positivity)
      _ = _ := by ring
  have f1 : |w / N| ≤ 1 := by rw [abs_of_nonneg (by positivity), div_le_one n0]; exact wN
  have f3 : |w * (N - w) / (N * (N - 1) * (N - 2))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    have x : w * (N - w) ≤ N * (N - 1) * 2 := by nlinarith
    exact x.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have f5 : |w * (w - 1) / 2 / (N * (N - 1))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
  have small : ∀ t p : ℝ, |t| ≤ 1 → |p - e2| ≤ C / N ^ 3 → |t * (p - e2)| ≤ C / N ^ 3 := by
    intro t p ht hp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hp
  have g0 := small 1 p0 (by norm_num) E0
  have g2 := small _ p2 f2 E2
  have g4 := small _ p4 f4 E4
  have g1 := small _ p1 f1 E1
  have g3 := small _ p3 f3 E3
  have g5 := small _ p2 f5 E2
  set B := 1 - (N - w) / (N * (N - 1)) + c / (N * (N - 1) * (N - 2) * (N - 3)) + w / N -
      w * (N - w) / (N * (N - 1) * (N - 2)) + w * (w - 1) / 2 / (N * (N - 1)) -
      (1 + (w - 1) / N + (w * (w - 1) - 1) / (2 * N ^ 2)) with hB
  have A' : |e2 * B| ≤ 60 * (1 + w) ^ 3 / N ^ 3 := by
    rw [abs_mul, abs_of_pos e2p]
    exact (mul_le_of_le_one_left (abs_nonneg _) e2l).trans A
  have one : C / N ^ 3 ≤ C * (1 + w) ^ 3 / N ^ 3 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right C0 (one_le_pow₀ (by linarith))) N3.le
  have total : (Real.exp 2 * Real.exp 128 + 6 * C + 60) * (1 + w) ^ 3 / N ^ 3 =
      Real.exp 2 * Real.exp 128 * ((1 + w) ^ 3 / N ^ 3) + 6 * (C * (1 + w) ^ 3 / N ^ 3) +
        60 * (1 + w) ^ 3 / N ^ 3 := by ring
  rw [total]
  rw [abs_le] at rest g0 g1 g2 g3 g4 g5 A' ⊢
  have id : (-1 : ℝ) ^ 0 * (p0 / 1) + (N - w) * ((-1) ^ 1 * (p2 / (N * (N - 1)))) +
      c * ((-1) ^ 2 * (p4 / (N * (N - 1) * (N - 2) * (N - 3)))) + w * ((-1) ^ 0 * (p1 / N)) +
      w * (N - w) * ((-1) ^ 1 * (p3 / (N * (N - 1) * (N - 2)))) + w * (w - 1) / 2 * ((-1) ^ 0 * (p2 / (N * (N - 1)))) +
      r - e2 * (1 + (w - 1) / N + (w * (w - 1) - 1) / (2 * N ^ 2)) =
      1 * (p0 - e2) - (N - w) / (N * (N - 1)) * (p2 - e2) +
        c / (N * (N - 1) * (N - 2) * (N - 3)) * (p4 - e2) + w / N * (p1 - e2) -
        w * (N - w) / (N * (N - 1) * (N - 2)) * (p3 - e2) + w * (w - 1) / 2 / (N * (N - 1)) * (p2 - e2) + e2 * B + r := by
    rw [hB]; ring
  rw [id]
  constructor <;> linarith [rest.1, rest.2, g0.1, g0.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2, g5.1, g5.2,
    A'.1, A'.2]

end Superposition
