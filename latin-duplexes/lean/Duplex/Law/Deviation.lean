module

public import Duplex.Law.Coherent

@[expose] public section

/-!
# The densities of two copies

The density of the joint law of two copies is close, in square mean, to the density `ρ` of the core at the common cell of their letters. The
only other cells are few: those outside the core, the removed ones, and those which touch the patch or a letter outside the core.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Transfer Duplex.Selection Scales

noncomputable section

variable {n m : ℕ} {L : Square n}

/-- The common cell of two letters of different types. -/
theorem exists_meet (hL : Duplex.IsLatin L) {i j : Fin 3} (hij : i ≠ j) (x y : Fin n) : ∃ c, label L i c = x ∧ label L j c = y := by
  obtain ⟨c, hc⟩ := ((proper hL).labels i j hij).2 (x, y)
  exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩

def meet (hL : Duplex.IsLatin L) {i j : Fin 3} (hij : i ≠ j) (x y : Fin n) : Cell n := (exists_meet hL hij x y).choose

theorem meet_spec (hL : Duplex.IsLatin L) {i j : Fin 3} (hij : i ≠ j) (x y : Fin n) :
    label L i (meet hL hij x y) = x ∧ label L j (meet hL hij x y) = y := (exists_meet hL hij x y).choose_spec

theorem meet_label (hL : Duplex.IsLatin L) {i j : Fin 3} (hij : i ≠ j) (c : Cell n) : meet hL hij (label L i c) (label L j c) = c := by
  obtain ⟨h1, h2⟩ := meet_spec hL hij (label L i c) (label L j c)
  exact ((proper hL).labels i j hij).1 (Prod.ext h1 h2)

variable {T : Finset (Cell n)} {q ρ : Cell n → ℝ}

/-- The reference value, at two letters of the cell `c`. -/
def refer (act : Finset (Letter n)) (m : ℕ) (ρ : Cell n → ℝ) (v w : Letter n) (c : Cell n) : ℝ :=
  m / (2 * n) * ((if v ∈ act then 1 else 0) * (if w ∈ act then 1 else 0) * (ρ c - 1))

namespace Lettering

variable (ℓ : Lettering L T m)

/-- Sums over two copies, with weights. -/
theorem sum_two_copies (hL : Duplex.IsLatin L) {i j : Fin 3} (hij : i ≠ j) (G : Cell n → ℝ) :
    ∑ a, ∑ b, G (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) =
      ∑ c, (cap L T (i, label L i c) * cap L T (j, label L j c) : ℝ) * G c := by
  have h1 := sum_cells hL hij fun x y => (cap L T (i, x) * cap L T (j, y) : ℝ) * G (meet hL hij x y)
  simp only [meet_label] at h1
  rw [h1, ℓ.sum_copies i fun x => ∑ b, G (meet hL hij x (ℓ.letter j b))]
  refine sum_congr rfl fun x _ => ?_
  rw [ℓ.sum_copies j fun y => G (meet hL hij x y), nsmul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => by rw [nsmul_eq_mul]; ring

/-- The sum of a function of the copies over the copies of a letter. -/
def total (y : Fin 3 → Fin m → ℝ) (v : Letter n) : ℝ := ∑ a with ℓ.letter v.1 a = v.2, y v.1 a

theorem sum_total (y : Fin 3 → Fin m → ℝ) (i : Fin 3) (g : Fin n → ℝ) : ∑ a, y i a * g (ℓ.letter i a) = ∑ x, ℓ.total y (i, x) * g x := by
  rw [← sum_fiberwise univ (ℓ.letter i)]
  refine sum_congr rfl fun x _ => ?_
  rw [total, sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem total_sq_le (y : Fin 3 → Fin m → ℝ) : ∑ v, ℓ.total y v ^ 2 ≤ 2 * ∑ i, ∑ a, y i a ^ 2 := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_fiberwise univ (ℓ.letter i) fun a => y i a ^ 2, mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast ℓ.few i x

/-- The form of the reference values. -/
theorem refer_form (hL : Duplex.IsLatin L) (act : Finset (Letter n)) (ρ : Cell n → ℝ) (y : Fin 3 → Fin m → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ∑ a, ∑ b, refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) * (y i a * y j b) =
      m / (2 * n) * ∑ c, (ρ c - 1) * ((if (i, label L i c) ∈ act then ℓ.total y (i, label L i c) else 0) *
        (if (j, label L j c) ∈ act then ℓ.total y (j, label L j c) else 0)) := by
  have h1 := sum_cells hL hij fun x z => (ρ (meet hL hij x z) - 1) * ((if (i, x) ∈ act then ℓ.total y (i, x) else 0) *
    (if (j, z) ∈ act then ℓ.total y (j, z) else 0))
  simp only [meet_label] at h1
  rw [h1, mul_sum]
  have h2 : ∀ a, ∑ b, refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) * (y i a * y j b) =
      y i a * ∑ z, ℓ.total y (j, z) * refer act m ρ (i, ℓ.letter i a) (j, z) (meet hL hij (ℓ.letter i a) z) := fun a => by
    rw [← ℓ.sum_total y j fun z => refer act m ρ (i, ℓ.letter i a) (j, z) (meet hL hij (ℓ.letter i a) z), mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp only [h2]
  rw [ℓ.sum_total y i fun x => ∑ z, ℓ.total y (j, z) * refer act m ρ (i, x) (j, z) (meet hL hij x z)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold refer
  split_ifs <;> ring

end Lettering

/-- Close densities: the sum of the squares of the differences with the reference values. -/
structure Deviates (ℓ : Lettering L T m) (hL : Duplex.IsLatin L) (act : Finset (Letter n)) (q ρ : Cell n → ℝ) (ε : ℝ) : Prop where
  le : ∀ {i j : Fin 3} (hij : i ≠ j), ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1 -
    refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))) ^ 2 ≤ ε ^ 2 * (m : ℝ) ^ 2

section Use
variable {ℓ : Lettering L T m} {hL : Duplex.IsLatin L} {act : Finset (Letter n)} {H : Finset (Cell n)} {ε : ℝ}

theorem refer_sq (hn : 0 < n) (hρ : Density L act H ρ) {i j : Fin 3} (hij : i ≠ j) :
    ∑ a, ∑ b, refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) ^ 2 ≤
      0.505 ^ 2 * (m : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc _ ≤ ∑ a, ∑ b, (m / (2 * n) : ℝ) ^ 2 * (ρ (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) - 1) ^ 2 :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by
          rw [refer, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          split_ifs <;> simp [sq_nonneg]
    _ = ∑ c, (cap L T (i, label L i c) * cap L T (j, label L j c) : ℝ) * ((m / (2 * n) : ℝ) ^ 2 * (ρ c - 1) ^ 2) :=
        ℓ.sum_two_copies hL hij fun c => (m / (2 * n) : ℝ) ^ 2 * (ρ c - 1) ^ 2
    _ ≤ ∑ c, 4 * ((m / (2 * n) : ℝ) ^ 2 * (ρ c - 1) ^ 2) := sum_le_sum fun c _ => by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (cap L T (i, label L i c) : ℝ) ≤ 2 := by exact_mod_cast cap_le _
        have h2 : (cap L T (j, label L j c) : ℝ) ≤ 2 := by exact_mod_cast cap_le _
        have h3 : (0 : ℝ) ≤ cap L T (i, label L i c) := Nat.cast_nonneg _
        nlinarith
    _ = 4 * (m / (2 * n) : ℝ) ^ 2 * ∑ c, (ρ c - 1) ^ 2 := by rw [← mul_sum, ← mul_sum, mul_assoc]
    _ ≤ 4 * (m / (2 * n) : ℝ) ^ 2 * (0.505 ^ 2 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hρ.var (by positivity)
    _ = _ := by
        field_simp
        ring

/-- **The densities are close to one in square mean.** -/
theorem Deviates.close (D : Deviates ℓ hL act q ρ ε) (hn : 0 < n) (hρ : Density L act H ρ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10 ^ 6)
    {i j : Fin 3} (hij : i ≠ j) : ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1) ^ 2 ≤ 0.51 ^ 2 * (m : ℝ) ^ 2 := by
  have h1 := refer_sq (m := m) (ℓ := ℓ) (hL := hL) hn hρ hij
  have h2 := D.le hij
  have h3 : ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1) ^ 2 ≤
      1.01 * ∑ a, ∑ b, refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) ^ 2 +
      101 * ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1 -
        refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    set x := refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))
    nlinarith [sq_nonneg (x - 100 * (pair (ℓ.law q).weight i j a b - 1 - x))]
  have h4 : ε ^ 2 ≤ 1 / 10 ^ 12 := by
    have := pow_le_pow_left₀ hε0 hε 2
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (m : ℝ))
  have h6 := sq_nonneg (m : ℝ)
  linarith

/-- **The spectral gap.** -/
theorem Deviates.gap (D : Deviates ℓ hL act q ρ ε) (hn : 0 < n) (hm : 0 < m) (hρ : Density L act H ρ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10 ^ 6)
    (y : Fin 3 → Fin m → ℝ) : |∑ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1) / m * (y i a * y j b)| ≤
      (1 - lawGap) * ∑ i, ∑ a, y i a ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set S := ∑ i, ∑ a, y i a ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let X : Letter n → ℝ := fun v => if v ∈ act then ℓ.total y v else 0
  -- the two parts
  let A (i j : Fin 3) : ℝ := 1 / (2 * n) * ∑ c, (ρ c - 1) * (X (i, label L i c) * X (j, label L j c))
  let B (i j : Fin 3) : ℝ := ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1) / m * (y i a * y j b) - A i j
  have hB : ∀ i, ∀ j ∈ univ.erase i, |B i j| ≤ ε * ((∑ a, y i a ^ 2 + ∑ b, y j b ^ 2) / 2) := fun i j hj => by
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    have h1 : B i j = (1 / m) * ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1 -
        refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))) * (y i a * y j b) := by
      have h2 := ℓ.refer_form hL act ρ y hij
      have h3 : A i j = (1 / m) * ∑ a, ∑ b,
          refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b)) * (y i a * y j b) := by
        rw [h2, ← mul_assoc]
        simp only [A, X]
        congr 1
        field_simp
      simp only [B]
      rw [h3, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    have h2 : (∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1 -
        refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))) * (y i a * y j b)) ^ 2 ≤
        (ε ^ 2 * (m : ℝ) ^ 2) * ((∑ a, y i a ^ 2) * ∑ b, y j b ^ 2) := by
      have h3 := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m × Fin m)) (fun p => pair (ℓ.law q).weight i j p.1 p.2 - 1 -
        refer act m ρ (i, ℓ.letter i p.1) (j, ℓ.letter j p.2) (meet hL hij (ℓ.letter i p.1) (ℓ.letter j p.2))) fun p => y i p.1 * y j p.2
      simp only [Fintype.sum_prod_type, mul_pow] at h3
      rw [← sum_mul_sum] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right (D.le hij) ?_)
      exact mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have a0 : 0 ≤ ∑ a, y i a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b0 : 0 ≤ ∑ b, y j b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h3 : |∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1 -
        refer act m ρ (i, ℓ.letter i a) (j, ℓ.letter j b) (meet hL hij (ℓ.letter i a) (ℓ.letter j b))) * (y i a * y j b)| ≤
        ε * m * ((∑ a, y i a ^ 2 + ∑ b, y j b ^ 2) / 2) := by
      refine abs_le_of_sq_le_sq (h2.trans ?_) (by positivity)
      have h4 : (∑ a, y i a ^ 2) * ∑ b, y j b ^ 2 ≤ ((∑ a, y i a ^ 2 + ∑ b, y j b ^ 2) / 2) ^ 2 := by
        nlinarith [sq_nonneg (∑ a, y i a ^ 2 - ∑ b, y j b ^ 2)]
      calc _ ≤ (ε ^ 2 * (m : ℝ) ^ 2) * ((∑ a, y i a ^ 2 + ∑ b, y j b ^ 2) / 2) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
  have hA : |∑ i, ∑ j ∈ univ.erase i, A i j| ≤ (1 - refGap / 3) * S := by
    have h1 : ∑ i, ∑ j ∈ univ.erase i, A i j = 1 / (2 * n) * ∑ c, (ρ c - 1) * cross L X c := by
      simp only [A, ← mul_sum]
      congr 1
      simp only [cross_pairs]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_sum]
    have h2 := hρ.gap X fun v hv => if_neg hv
    have h3 : ∑ v, X v ^ 2 ≤ 2 * S := by
      refine le_trans (sum_le_sum fun v _ => ?_) (ℓ.total_sq_le y)
      simp only [X]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]
        exact sq_nonneg _
    have h4 : (0 : ℝ) ≤ 1 - refGap / 3 := by unfold refGap; norm_num
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n))]
    calc _ ≤ 1 / (2 * n) * ((1 - refGap / 3) * n * (2 * S)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
      _ = _ := by field_simp
  have hsum : ∑ i, ∑ j ∈ univ.erase i, ((∑ a, y i a ^ 2 + ∑ b, y j b ^ 2) / 2) = 2 * S := by
    have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [hS, Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    ring
  have hsplit : ∑ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b, (pair (ℓ.law q).weight i j a b - 1) / m * (y i a * y j b) =
      ∑ i, ∑ j ∈ univ.erase i, A i j + ∑ i, ∑ j ∈ univ.erase i, B i j := by
    simp only [B, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hBsum : |∑ i, ∑ j ∈ univ.erase i, B i j| ≤ ε * (2 * S) := by
    rw [← hsum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => hB i j hj)
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hA hBsum).trans ?_)
  have h1 : 1 - refGap / 3 + 2 * ε ≤ 1 - lawGap := by
    rw [lawGap_eq]
    unfold refGap
    linarith
  calc _ = (1 - refGap / 3 + 2 * ε) * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hS0

end Use

end

end Duplex.Law
