module

public import Duplex.Law.Deviation

@[expose] public section

/-!
# The law on the copies is regular

`deviates` compares the densities of two copies with the reference values. `cubic_cut` bounds the cubic form of a part of the law by the
maximum of the densities of two copies and by the mass of the third one. Together they give `law_regular`.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Transfer Duplex.Selection Duplex.Signs Duplex.Points
  Scales

noncomputable section

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

/-- **The cubic form of a part of a law.** -/
theorem cubic_cut (hm : 0 < m) {W : Triple m → ℝ} (h0 : ∀ e, 0 ≤ W e) (i : Fin 3) {A B : ℝ} (hA : 0 ≤ A)
    (hp : ∀ a b, pair W (i + 1) (i + 2) a b ≤ A) (hl : ∀ a, ∑ e : Triple m with e i = a, W e ≤ B / m) {u : Vect m} (hu : Unit u) :
    ‖cubic W u‖ ≤ √(A * B) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : cubic W u = ∑ e, (W e : ℂ) * ((u (i + 1) (e (i + 1)) * u (i + 2) (e (i + 2))) * u i (e i)) := by
    rw [cubic]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ i), Gains.prod_others i fun j => u j (e j)]
    ring
  have h2 : ∑ e, W e * ‖u (i + 1) (e (i + 1)) * u (i + 2) (e (i + 2))‖ ^ 2 ≤ A := by
    rw [sum_two_real hm W (i + 1) (i + 2) fun a b => ‖u (i + 1) a * u (i + 2) b‖ ^ 2, div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ a, ∑ b, A * (‖u (i + 1) a‖ ^ 2 * ‖u (i + 2) b‖ ^ 2) := sum_le_sum fun a _ => sum_le_sum fun b _ => by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hp a b) (by positivity)
      _ = A * ((∑ a, ‖u (i + 1) a‖ ^ 2) * ∑ b, ‖u (i + 2) b‖ ^ 2) := by
          rw [sum_mul_sum, mul_sum]
          exact sum_congr rfl fun a _ => by rw [mul_sum]
      _ = _ := by
          rw [hu, hu]
          ring
  have h3 : ∑ e, W e * ‖u i (e i)‖ ^ 2 ≤ B := by
    rw [← sum_fiberwise univ fun e : Triple m => e i]
    calc _ = ∑ a, ‖u i a‖ ^ 2 * ∑ e : Triple m with e i = a, W e := sum_congr rfl fun a _ => by
          rw [mul_sum]
          exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]; ring
      _ ≤ ∑ a, ‖u i a‖ ^ 2 * (B / m) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hl a) (sq_nonneg _)
      _ = B := by
          rw [← sum_mul, hu]
          field_simp
  rw [h1, Real.sqrt_mul hA]
  exact (weighted_cauchy h0 _ _).trans (mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A part of a weight. -/
def cut (q : Cell n → ℝ) (B : Finset (Cell n)) (c : Cell n) : ℝ := if c ∈ B then q c else 0

theorem cut_nonneg (hq : ∀ e, 0 ≤ q e) (B : Finset (Cell n)) (c : Cell n) : 0 ≤ cut q B c := by
  unfold cut
  split_ifs
  · exact hq c
  · exact le_rfl

theorem Supported.cut (hs : Supported L T q) (B : Finset (Cell n)) : Supported L T (cut q B) := fun e he => by
  refine hs e fun h => he ?_
  unfold Law.cut
  split_ifs <;> simp [h]

namespace Lettering

variable (ℓ : Lettering L T m)

/-- The law is linear in the weight. -/
theorem weight_sum {ι : Type} (s : Finset ι) (p : ι → Cell n → ℝ) (hp : ∀ c, q c = ∑ i ∈ s, p i c) (e : Triple m) :
    (ℓ.law q).weight e = ∑ i ∈ s, (ℓ.law (p i)).weight e := by
  simp only [weight_eq, ← sum_div]
  congr 1
  unfold toLabels
  split_ifs
  · exact hp _
  · simp

theorem cubic_sum {ι : Type} (s : Finset ι) (p : ι → Cell n → ℝ) (hp : ∀ c, q c = ∑ i ∈ s, p i c) (u : Vect m) :
    cubic (ℓ.law q).weight u = ∑ i ∈ s, cubic (ℓ.law (p i)).weight u := by
  simp only [cubic]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [ℓ.weight_sum s p hp, ← sum_mul]
  push_cast
  rfl

/-- The densities of two copies, without the cell. -/
theorem pair_le (hL : Duplex.IsLatin L) (hm : 0 < m) (hq : Supported L T q) {i j : Fin 3} (hij : i ≠ j) {A : ℝ}
    (h : ∀ c, cap L T (i, label L i c) ≠ 0 → cap L T (j, label L j c) ≠ 0 →
      m * q c / (cap L T (i, label L i c) * cap L T (j, label L j c)) ≤ A) (a b : Fin m) : pair (ℓ.law q).weight i j a b ≤ A := by
  obtain ⟨c, h1, h2⟩ := exists_meet hL hij (ℓ.letter i a) (ℓ.letter j b)
  rw [ℓ.pair_law hL hm hq hij h1.symm h2.symm]
  exact h c (by rw [h1]; exact ℓ.cap_ne i a) (by rw [h2]; exact ℓ.cap_ne j b)

end Lettering

variable {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Selection.Output K hL E η Q J h F₀ I} {f : Cell n} {ρ : Cell n → ℝ}

/-- The product form is at most the density, after division by two degrees. -/
theorem shape_le (hρ : ∀ e, 0 ≤ ρ e) (hT : ∀ v, deg L T v ≤ 2) {c : Cell n} {v w : Letter n} (hvw : v ≠ w) (hv : v ∈ latin L c) (hw : w ∈ latin L c) :
    shape L T ρ c ≤ ρ c / (2 * n) * (Transfer.cap L T v * Transfer.cap L T w) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [shape, ← mul_prod_erase _ _ hv, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hvw.symm, hw⟩)]
  have h1 := (prod_half_le hT (((latin L c).erase v).erase w)).2
  have h2 : 0 ≤ 2 * ρ c / n * (((Transfer.cap L T v : ℝ) / 2) * ((Transfer.cap L T w : ℝ) / 2)) := by
    have := hρ c
    positivity
  calc _ = 2 * ρ c / n * (((Transfer.cap L T v : ℝ) / 2) * ((Transfer.cap L T w : ℝ) / 2)) *
        ∏ x ∈ ((latin L c).erase v).erase w, ((Transfer.cap L T x : ℝ) / 2) := by ring
    _ ≤ 2 * ρ c / n * (((Transfer.cap L T v : ℝ) / 2) * ((Transfer.cap L T w : ℝ) / 2)) := mul_le_of_le_one_right h2 h1
    _ = _ := by ring

section
variable (H : Setting K E η Q J h) (W : Transfer.Output O f T ρ q)
include H W

/-- The cells where the density is not controlled by the product form. -/
def rough (O : Selection.Output K hL E η Q J h F₀ I) (T : Finset (Cell n)) : Finset (Cell n) :=
  side K O.last ∪ O.last.R ∪ ({c | ¬ Disjoint (latin L c) (O.last.X ∪ touched L O.last.X T ∪ K.actᶜ)} : Finset (Cell n))

theorem exists_act {c : Cell n} (hc : c ∈ side K O.last) : ∃ i, (i, label L i c) ∈ K.act := by
  obtain ⟨-, -, f', hf', h1⟩ := mem_side.mp hc
  obtain ⟨x, h2, h3⟩ := not_disjoint_iff.mp h1
  refine ⟨x.1, ?_⟩
  rw [mem_label.mp h3]
  exact H.valid.hot_sub ((O.sizes.subset_H hf' H).2 h2)

theorem card_rough : (#(rough O T) : ℝ) ≤ n ^ᵣ (2 - E.b) := by
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hn0 := hn.n_pos
  have hP := O.sizes
  have h1 : (#(side K O.last) : ℝ) ≤ n ^ᵣ (2 - E.σ + 2 * η) := by
    have h2 : side K O.last ⊆ K.act.biUnion fun v => {e ∈ side K O.last | v ∈ latin L e} := fun c hc => by
      obtain ⟨i, hi⟩ := exists_act H W hc
      exact mem_biUnion.mpr ⟨_, hi, mem_filter.mpr ⟨hc, label_mem i c⟩⟩
    have h3 : (#(side K O.last) : ℝ) ≤ ∑ v ∈ K.act, (deg L (side K O.last) v : ℝ) := by
      exact_mod_cast (card_le_card h2).trans card_biUnion_le
    refine h3.trans (hn.le_sum (a := 1 - E.σ) (b := 1 + η) ?_ (fun v hv => hP.side_degree H hv) (by linarith))
    have h4 := card_le_univ K.act
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h4
    have h5 := hn.absorb (C := 3) (a := 1) (b := 1 + η) (by linarith [H.Q_large]) le_rfl
    rw [← hn.self] at h5
    exact le_trans (by exact_mod_cast h4) h5
  have h2 : (#({c | ¬ Disjoint (latin L c) (O.last.X ∪ touched L O.last.X T ∪ K.actᶜ)} : Finset (Cell n)) : ℝ) ≤ n ^ᵣ (2 - 2 * E.b) := by
    have h3 : (#(O.last.X ∪ touched L O.last.X T ∪ K.actᶜ) : ℝ) ≤ n ^ᵣ (1 - 2 * E.b) := by
      have h4 : (#(O.last.X ∪ touched L O.last.X T ∪ K.actᶜ) : ℝ) ≤ (#O.last.X + 3 * #T : ℝ) + #K.actᶜ := by
        have h5 : #(O.last.X ∪ touched L O.last.X T ∪ K.actᶜ) ≤ #O.last.X + 3 * #T + #K.actᶜ :=
          (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_touched _)) _)
        exact_mod_cast h5
      have h5 : (3 : ℝ) * #T ≤ n ^ᵣ 0.46 := hn.le_const_mul (by linarith [H.Q_large]) W.hole.card (Nat.cast_nonneg _) (by expo E)
      have h6 : (#O.last.X + 3 * #T : ℝ) ≤ n ^ᵣ 0.5 := hn.le_add hP.card_X h5 (by expo E) (by expo E)
      exact h4.trans (hn.le_add h6 H.valid.small (by expo E) (by expo E))
    have h4 : (#({c | ¬ Disjoint (latin L c) (O.last.X ∪ touched L O.last.X T ∪ K.actᶜ)} : Finset (Cell n)) : ℝ) ≤
        #(O.last.X ∪ touched L O.last.X T ∪ K.actᶜ) * n := by exact_mod_cast Dense.card_touch H.square _
    exact h4.trans (hn.le_mul h3 hn.self.le hn0.le (by linarith))
  have h3 : (#(rough O T) : ℝ) ≤ (#(side K O.last) + #O.last.R : ℝ) +
      #({c | ¬ Disjoint (latin L c) (O.last.X ∪ touched L O.last.X T ∪ K.actᶜ)} : Finset (Cell n)) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h4 : (#(side K O.last) + #O.last.R : ℝ) ≤ n ^ᵣ (2 - 2 * E.b) := hn.le_add h1 hP.card_R (by expo E) (by expo E)
  exact h3.trans (hn.le_add h4 h2 (by expo E) (by expo E))

variable (ℓ : Lettering L T m)
include ℓ

/-- The maximum of the densities. -/
theorem weight_small (c : Cell n) : m * q c ≤ n ^ᵣ (22 * E.l + η) := by
  have hn := H.large
  obtain ⟨-, hm2, -⟩ := order_bounds H W ℓ
  have h1 : (m : ℝ) ≤ n ^ᵣ (1 + η) := by
    have h2 := hn.absorb (C := 2) (a := 1) (b := 1 + η) (by linarith [H.Q_large]) le_rfl
    rw [← hn.self] at h2
    exact le_trans (by exact_mod_cast hm2) h2
  exact hn.le_mul h1 (W.le c) (W.nonneg H c) (by linarith)

theorem quotient_le {c : Cell n} {v w : Letter n} (hv : Transfer.cap L T v ≠ 0) (hw : Transfer.cap L T w ≠ 0) :
    m * q c / (Transfer.cap L T v * Transfer.cap L T w) ≤ m * q c := by
  have h1 : (1 : ℝ) ≤ Transfer.cap L T v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
  have h2 : (1 : ℝ) ≤ Transfer.cap L T w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
  exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (W.nonneg H c)) (by nlinarith)

/-- **The densities are close to the reference values.** -/
theorem deviates (hQ : 10 ^ 22 ≤ Q) : Deviates ℓ hL K.act q ρ (1 / 10 ^ 6) where
  le {i j} hij := by
    obtain ⟨hnm, hm2, hm⟩ := order_bounds H W ℓ
    have hη := H.margin
    have hη0 := H.eta
    have hn := H.large
    have hn0 := hn.n_pos
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hm2' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm2
    have hsup := supported_of_sum (W.nonneg H) W.sum
    let D (c : Cell n) : ℝ := m * q c / (Transfer.cap L T (i, label L i c) * Transfer.cap L T (j, label L j c)) - 1 -
      refer K.act m ρ (i, label L i c) (j, label L j c) c
    have h1 : ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1 -
        refer K.act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))) ^ 2 =
        ∑ c, (Transfer.cap L T (i, label L i c) * Transfer.cap L T (j, label L j c) : ℝ) * D c ^ 2 := by
      rw [← ℓ.sum_two_copies hL hij fun c => D c ^ 2]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      obtain ⟨h2, h3⟩ := meet_spec hL hij (ℓ.letter i a) (ℓ.letter j b)
      simp only [D]
      rw [ℓ.pair_law hL hm hsup hij h2.symm h3.symm, h2, h3]
    rw [h1]
    -- the two kinds of cells
    have hratio : (m : ℝ) / (2 * n) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm2'
    have hratio0 : 0 ≤ (m : ℝ) / (2 * n) := by positivity
    have hbig : ∀ c, Transfer.cap L T (i, label L i c) ≠ 0 → Transfer.cap L T (j, label L j c) ≠ 0 → |D c| ≤ n ^ᵣ (23 * E.l) := fun c hi hj => by
      have h2 := (quotient_le H W ℓ (c := c) hi hj).trans (weight_small H W ℓ c)
      have h3 : 0 ≤ m * q c / (Transfer.cap L T (i, label L i c) * Transfer.cap L T (j, label L j c) : ℝ) :=
        div_nonneg (mul_nonneg hm'.le (W.nonneg H c)) (by positivity)
      have h4 : |refer K.act m ρ (i, label L i c) (j, label L j c) c| ≤ 7 := by
        rw [refer, abs_mul, abs_of_nonneg hratio0]
        refine (mul_le_of_le_one_left (abs_nonneg _) hratio).trans ?_
        have h5 := W.density.nonneg c
        have h6 := W.density.le c
        have h7 : |ρ c - 1| ≤ 7 := by rw [abs_le]; constructor <;> linarith
        split_ifs <;> simp only [mul_one, one_mul, mul_zero, zero_mul, abs_zero] <;> first | exact h7 | norm_num
      have h5 := abs_le.mp h4
      have h6 := hn.absorb (C := 2) (a := 22 * E.l + η) (b := 23 * E.l) (by linarith) (by expo E)
      have h7 := hn.const_le (C := 16) (b := 23 * E.l) (by linarith) (by expo E)
      rw [abs_le]
      constructor <;> simp only [D] <;> linarith
    have hsmall : ∀ c ∉ rough O T, |D c| ≤ n ^ᵣ (-(E.γ / 2) + η) := fun c hc => by
      simp only [rough, mem_union, mem_filter, mem_univ, true_and, not_or, not_not, disjoint_union_right] at hc
      obtain ⟨⟨hc1, hc2⟩, ⟨hc3, hc4⟩, hc5⟩ := hc
      have hact : ∀ v ∈ latin L c, v ∈ K.act := fun v hv => by
        by_contra h2
        exact disjoint_left.mp hc5 hv (mem_compl.mpr h2)
      have hcap : ∀ v ∈ latin L c, Transfer.cap L T v = 2 := fun v hv => cap_untouched (disjoint_left.mp hc3 hv) (disjoint_left.mp hc4 hv)
      have h2 : |(m : ℝ) / (2 * n) - 1| ≤ n ^ᵣ (-0.55) := by
        have h3 := ℓ.order W.hole.deg_le
        have h4 : (m : ℝ) / (2 * n) - 1 = -(#T / (2 * n)) := by
          rw [h3]
          field_simp
          ring
        rw [h4, abs_neg, abs_of_nonneg (by positivity)]
        have h5 : (#T : ℝ) / n ≤ n ^ᵣ (-0.55) := hn.le_div W.hole.card hn.self.ge (by norm_num)
        refine le_trans ?_ h5
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn0 (by linarith)
      have h3 : n ^ᵣ (-0.55) + n ^ᵣ (-(E.γ / 2)) ≤ n ^ᵣ (-(E.γ / 2) + η) := hn.le_add le_rfl le_rfl (by expo E) le_rfl
      have h4 : D c = m * q c / 4 - 1 - m / (2 * n) * (ρ c - 1) := by
        simp only [D, refer]
        rw [if_pos (hact _ (label_mem i c)), if_pos (hact _ (label_mem j c)), hcap _ (label_mem i c), hcap _ (label_mem j c)]
        norm_num
      rw [h4]
      by_cases h5 : c ∈ K.H
      · have h6 : c ∈ trim L (main K O.last) (full L O.last.X T) :=
          mem_trim.mpr ⟨mem_main.mpr ⟨h5, hc2, hc3⟩, hc4.mono_right full_sub⟩
        have h7 := W.form c h6
        rw [shape, prod_half_one (X := O.last.X) (fun v hv => ⟨disjoint_left.mp hc3 hv, disjoint_left.mp hc4 hv⟩), mul_one] at h7
        have h8 : (m : ℝ) * q c / 4 - 1 - m / (2 * n) * (ρ c - 1) = m / 4 * (q c - 2 * ρ c / n) + (m / (2 * n) - 1) := by
          field_simp
          ring
        rw [h8]
        refine (abs_add_le _ _).trans (le_trans ?_ h3)
        have h9 : |(m : ℝ) / 4 * (q c - 2 * ρ c / n)| ≤ n ^ᵣ (-(E.γ / 2)) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have h10 : n * n ^ᵣ (-1 - E.γ / 2) = n ^ᵣ (-(E.γ / 2)) := by
            nth_rw 1 [hn.self]
            rw [hn.mul]
            congr 1
            ring
          have h11 := hn.pos (-1 - E.γ / 2)
          calc _ ≤ (m : ℝ) / 4 * n ^ᵣ (-1 - E.γ / 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
            _ ≤ n * n ^ᵣ (-1 - E.γ / 2) := mul_le_mul_of_nonneg_right (by linarith) h11.le
            _ = _ := h10
        linarith
      · have h6 : q c = 0 := W.off c fun h7 => by
          rcases mem_union.mp (mem_trim.mp h7).1 with h8 | h8
          · exact h5 (mem_main.mp h8).1
          · exact hc1 h8
        rw [h6, W.density.off c h5]
        have h7 : (m : ℝ) * 0 / 4 - 1 - m / (2 * n) * (0 - 1) = m / (2 * n) - 1 := by ring
        rw [h7]
        linarith [hn.pos (-(E.γ / 2))]
    have hcell : ∀ c, (Transfer.cap L T (i, label L i c) * Transfer.cap L T (j, label L j c) : ℝ) * D c ^ 2 ≤
        4 * ((if c ∈ rough O T then (n ^ᵣ (23 * E.l)) ^ 2 else 0) + (n ^ᵣ (-(E.γ / 2) + η)) ^ 2) := fun c => by
      have p1 := sq_nonneg (n ^ᵣ (23 * E.l))
      have p2 := sq_nonneg (n ^ᵣ (-(E.γ / 2) + η))
      have hif : 0 ≤ (if c ∈ rough O T then (n ^ᵣ (23 * E.l)) ^ 2 else 0) := by split_ifs <;> linarith
      by_cases hi : Transfer.cap L T (i, label L i c) = 0
      · rw [hi, Nat.cast_zero, zero_mul, zero_mul]
        linarith
      by_cases hj : Transfer.cap L T (j, label L j c) = 0
      · rw [hj, Nat.cast_zero, mul_zero, zero_mul]
        linarith
      have h2 : (Transfer.cap L T (i, label L i c) * Transfer.cap L T (j, label L j c) : ℝ) ≤ 4 := by
        exact_mod_cast Nat.mul_le_mul (cap_le (L := L) (T := T) (i, label L i c)) (cap_le (L := L) (T := T) (j, label L j c))
      refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← sq_abs]
      split_ifs with h3
      · linarith [pow_le_pow_left₀ (abs_nonneg _) (hbig c hi hj) 2]
      · linarith [pow_le_pow_left₀ (abs_nonneg _) (hsmall c h3) 2]
    refine (sum_le_sum fun c _ => hcell c).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
      Fintype.card_prod, Fintype.card_fin]
    have h2 : (#(rough O T) : ℝ) * (n ^ᵣ (23 * E.l)) ^ 2 ≤ n ^ᵣ (2 - E.γ / 2) := by
      rw [hn.pow]
      exact hn.le_mul (card_rough H W) le_rfl (hn.pos _).le (by push_cast; expo E)
    have h3 : ((n * n : ℕ) : ℝ) * (n ^ᵣ (-(E.γ / 2) + η)) ^ 2 ≤ n ^ᵣ (2 - E.γ / 2) := by
      rw [hn.pow]
      refine hn.le_mul (a := 2) ?_ le_rfl (hn.pos _).le (by push_cast; expo E)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← hn.npow 2]
      push_cast
      exact (sq (n : ℝ)).ge
    have h4 : 8 * n ^ᵣ (2 - E.γ / 2) ≤ (1 / 10 ^ 6) ^ 2 * (n : ℝ) ^ 2 := by
      have h5 := hn.absorb (C := 8 * 10 ^ 12) (a := 2 - E.γ / 2) (b := 2) (by linarith) (by expo E)
      have h6 := hn.npow 2
      push_cast at h6
      rw [← h6] at h5
      linarith
    have h5 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hn0.le hnm' 2
    linarith

/-- **The bound of the cubic form.** -/
theorem law_norm (hQ : 10 ^ 22 ≤ Q) {u : Vect m} (hu : Unit u) : ‖cubic (ℓ.law q).weight u‖ ≤ 5 / 2 := by
  classical
  obtain ⟨hnm, hm2, hm⟩ := order_bounds H W ℓ
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hn0 := hn.n_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm2
  have hq0 := W.nonneg H
  have hsup := supported_of_sum hq0 W.sum
  let pick (c : Cell n) : Fin 3 := if h : ∃ i, (i, label L i c) ∈ K.act then h.choose else 0
  have hpick : ∀ c ∈ side K O.last, (pick c, label L (pick c) c) ∈ K.act := fun c hc => by
    have h1 := exists_act H W hc
    simp only [pick]
    rw [dif_pos h1]
    exact h1.choose_spec
  let part : Option (Fin 3) → Cell n → ℝ := fun o =>
    match o with
    | none => cut q (main K O.last)
    | some i => cut q {c ∈ side K O.last | pick c = i}
  have hsplit : ∀ c, q c = ∑ o, part o c := fun c => by
    rw [Fintype.sum_option]
    simp only [part, cut, mem_filter]
    by_cases h1 : c ∈ main K O.last
    · have h2 := main_side h1
      simp [h1, h2]
    · by_cases h2 : c ∈ side K O.last
      · simp [h1, h2]
      · have h3 : q c = 0 := W.off c fun h4 => by
          rcases mem_union.mp (mem_trim.mp h4).1 with h5 | h5
          · exact h1 h5
          · exact h2 h5
        simp [h1, h2, h3]
  rw [ℓ.cubic_sum univ part hsplit, Fintype.sum_option]
  have next : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  -- the principal part
  have hmain : ‖cubic (ℓ.law (part none)).weight u‖ ≤ 2.47 := by
    have h1 : ‖cubic (ℓ.law (part none)).weight u‖ ≤ √(6.07 * 1) := by
      refine cubic_cut hm (ℓ.weight_nonneg (cut_nonneg hq0 _)) 0 (by norm_num) (fun a b => ?_) (fun a => ?_) hu
      · refine ℓ.pair_le hL hm (hsup.cut _) (next 0) (fun c hi hj => ?_) a b
        set v : Letter n := (0 + 1, label L (0 + 1) c)
        set w : Letter n := (0 + 2, label L (0 + 2) c)
        have hr : (1 : ℝ) ≤ Transfer.cap L T v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
        have hs : (1 : ℝ) ≤ Transfer.cap L T w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        have hrs : (1 : ℝ) ≤ Transfer.cap L T v * Transfer.cap L T w := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        change m * cut q (main K O.last) c ≤ _
        unfold cut
        by_cases h2 : c ∈ main K O.last ∧ q c ≠ 0
        · rw [if_pos h2.1]
          have h3 : c ∈ trim L (main K O.last) (full L O.last.X T) := by
            refine mem_trim.mpr ⟨h2.1, ?_⟩
            by_contra h4
            exact h2.2 (W.off c fun h5 => h4 (mem_trim.mp h5).2)
          have h4 := (abs_le.mp (W.form c h3)).2
          have h5 := shape_le W.density.nonneg W.hole.deg_le (c := c) (v := v) (w := w)
            (fun h6 => next 0 (congrArg Prod.fst h6)) (label_mem _ c) (label_mem _ c)
          have h6 : q c ≤ ρ c / (2 * n) * (Transfer.cap L T v * Transfer.cap L T w) + n ^ᵣ (-1 - E.γ / 2) := by linarith
          have h7 : (m : ℝ) * n ^ᵣ (-1 - E.γ / 2) ≤ 0.01 := by
            have h8 : n * n ^ᵣ (-1 - E.γ / 2) = n ^ᵣ (-(E.γ / 2)) := by
              nth_rw 1 [hn.self]
              rw [hn.mul]
              congr 1
              ring
            have h9 := hn.le_inv_const (C := 10 ^ 22) (a := -(E.γ / 2)) hQ (by norm_num) (by expo E)
            have h10 := mul_le_mul_of_nonneg_right hm2' (hn.pos (-1 - E.γ / 2)).le
            have h11 : (10 ^ 22 : ℝ)⁻¹ ≤ 0.001 := by norm_num
            linarith
          have h8 : m * (ρ c / (2 * n) * (Transfer.cap L T v * Transfer.cap L T w)) ≤ 6.06 * (Transfer.cap L T v * Transfer.cap L T w) := by
            have h9 : m * (ρ c / (2 * n)) ≤ 6.06 := by
              have h10 : m * (ρ c / (2 * n)) = m / (2 * n) * ρ c := by ring
              rw [h10]
              have h11 : (m : ℝ) / (2 * n) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm2'
              exact (mul_le_of_le_one_left (W.density.nonneg c) h11).trans (W.density.le c)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h9 (by linarith)
          have h9 := mul_le_mul_of_nonneg_left h6 hm'.le
          linarith
        · have h3 : (if c ∈ main K O.last then q c else 0) = 0 := by
            split_ifs with h4
            · by_contra h5
              exact h2 ⟨h4, h5⟩
            · rfl
          rw [h3, mul_zero]
          linarith
      · rw [ℓ.line_law hm (hsup.cut _) 0 a]
        have hr : (0 : ℝ) < Transfer.cap L T (0, ℓ.letter 0 a) := by exact_mod_cast Nat.pos_of_ne_zero (ℓ.cap_ne 0 a)
        rw [div_le_div_iff₀ (by positivity) hm', one_mul, mul_comm (m : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ hm'.le
        rw [← W.sum (0, ℓ.letter 0 a)]
        refine sum_le_sum fun c _ => ?_
        simp only [part, cut]
        split_ifs
        · exact le_rfl
        · exact hq0 c
    refine h1.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  -- the other cells
  have hside : ∀ i, ‖cubic (ℓ.law (part (some i))).weight u‖ ≤ 0.01 := fun i => by
    have h1 : ‖cubic (ℓ.law (part (some i))).weight u‖ ≤ √(n ^ᵣ (23 * E.l) * n ^ᵣ (22 * E.l - E.σ)) := by
      refine cubic_cut hm (ℓ.weight_nonneg (cut_nonneg hq0 _)) i (hn.pos _).le (fun a b => ?_) (fun a => ?_) hu
      · refine ℓ.pair_le hL hm (hsup.cut _) (next i) (fun c hi hj => ?_) a b
        have hr : (1 : ℝ) ≤ Transfer.cap L T (i + 1, label L (i + 1) c) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
        have hs : (1 : ℝ) ≤ Transfer.cap L T (i + 2, label L (i + 2) c) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        have h2 : cut q {c ∈ side K O.last | pick c = i} c ≤ q c := by
          unfold cut
          split_ifs
          · exact le_rfl
          · exact hq0 c
        refine (div_le_self (mul_nonneg hm'.le (cut_nonneg hq0 _ _)) (by nlinarith)).trans ?_
        exact (mul_le_mul_of_nonneg_left h2 hm'.le).trans ((weight_small H W ℓ c).trans (hn.mono (by expo E)))
      · rw [ℓ.line_law hm (hsup.cut _) i a]
        set v : Letter n := (i, ℓ.letter i a) with hv
        have hr : (1 : ℝ) ≤ Transfer.cap L T v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ℓ.cap_ne i a)
        have h2 : ∑ c with v ∈ latin L c, part (some i) c ≤ n ^ᵣ (22 * E.l - E.σ) := by
          by_cases hva : v ∈ K.act
          · have h3 : ∑ c with v ∈ latin L c, part (some i) c ≤ ∑ c ∈ side K O.last with v ∈ latin L c, q c := by
              rw [sum_filter, sum_filter, ← sum_subset (subset_univ (side K O.last))]
              · refine sum_le_sum fun c _ => ?_
                split_ifs
                · simp only [part, cut]
                  split_ifs
                  · exact le_rfl
                  · exact hq0 c
                · exact le_rfl
              · intro c _ hc
                simp [part, cut, hc]
            refine h3.trans (hn.le_sum (a := -1 + 22 * E.l) (b := 1 - E.σ) (O.sizes.side_degree H hva) (fun c _ => W.le c) (by linarith))
          · refine (sum_eq_zero fun c hc => ?_).trans_le (hn.pos _).le
            simp only [part, cut, mem_filter]
            refine if_neg fun h3 => hva ?_
            have h4 := hpick c h3.1
            rw [h3.2] at h4
            have h5 : label L i c = ℓ.letter i a := mem_label.mp (mem_filter.mp hc).2
            rwa [h5] at h4
        have h3 : 0 ≤ ∑ c with v ∈ latin L c, part (some i) c := sum_nonneg fun c _ => cut_nonneg hq0 _ c
        calc _ ≤ (∑ c with v ∈ latin L c, part (some i) c) / m := div_le_div_of_nonneg_left h3 hm' (by nlinarith)
          _ ≤ _ := div_le_div_of_nonneg_right h2 hm'.le
    refine h1.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    rw [hn.mul]
    have h2 := hn.le_inv_const (C := 10 ^ 22) (a := 23 * E.l + (22 * E.l - E.σ)) hQ (by norm_num) (by expo E)
    refine h2.trans (by norm_num)
  have h1 := norm_sum_le (univ : Finset (Fin 3)) fun i => cubic (ℓ.law (part (some i))).weight u
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => hside i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := norm_add_le (cubic (ℓ.law (part none)).weight u) (∑ i, cubic (ℓ.law (part (some i))).weight u)
  norm_num at h2 hmain ⊢
  linarith

/-- **The law on the copies is regular.** -/
theorem law_regular (hQ : 10 ^ 22 ≤ Q) : Regular lawGap (n ^ᵣ (23 * E.l)) (ℓ.law q).weight := by
  obtain ⟨-, -, hm⟩ := order_bounds H W ℓ
  have hη := H.margin
  have hn := H.large
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq0 := W.nonneg H
  have hsup := supported_of_sum hq0 W.sum
  have D := deviates H W ℓ hQ
  refine ⟨ℓ.weight_nonneg hq0, fun i a => ?_, fun i j hij a b => ?_, fun i j hij => ?_, fun y => ?_, fun u hu => law_norm H W ℓ hQ hu⟩
  · rw [ℓ.line_law hm hsup i a, W.sum]
    have hr : (Transfer.cap L T (i, ℓ.letter i a) : ℝ) ≠ 0 := by exact_mod_cast ℓ.cap_ne i a
    field_simp
  · refine ℓ.pair_le hL hm hsup hij (fun c hi hj => ?_) a b
    exact (quotient_le H W ℓ hi hj).trans ((weight_small H W ℓ c).trans (hn.mono (by expo E)))
  · exact D.close hn.one W.density (by norm_num) le_rfl hij
  · exact D.gap hn.one hm W.density (by norm_num) le_rfl y

end

end

end Duplex.Law
