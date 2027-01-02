module

public import Duplex.Gains.Sector
public import Duplex.Words.Principal

@[expose] public section

/-!
# The value of a word in isolated pairs

All letters have multiplicity zero or two. When the amplitudes are near one and the products of the phases are near one on the support,
the value is near `(-1) ^ l` for `2 l` rows.
-/

namespace Duplex.Compare
open Finset NearTransversals NearTransversals.Reveal Duplex.Words Duplex.Gains Duplex.Pairs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m J K j : ℕ} {β ρ δ W : ℝ}

/-! ### Multiplicities -/

lemma tally_paired {f : Fin j → Box m} (h : #(twins f) = j) (v : Coord m) : tally f v = 0 ∨ tally f v = 2 := by
  rw [tally_owners]
  have all : ∀ i, Twin (PerfectCovers.Full.tri f) i := by
    have : twins f = univ := eq_univ_of_card _ (by rw [h, Fintype.card_fin])
    intro i
    have hi : i ∈ twins f := by rw [this]; exact mem_univ i
    exact (mem_filter.mp hi).2
  rcases (owners (PerfectCovers.Full.tri f) v).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · left; rw [h0, card_empty]
  · right; rw [(all i).owner (mem_owners.mp hi), (all i).two]

/-- The letters of multiplicity two. -/
def twos (k : Coord m → ℕ) : Finset (Coord m) := {v | k v = 2}

lemma twos_card {f : Fin j → Box m} (h : #(twins f) = j) : 2 * #(twos (tally f)) = 3 * j := by
  have h1 : ∑ v, tally f v = 3 * j := by rw [← tally_degree f, Finsupp.degree_eq_sum]
  rw [← h1, twos, card_filter, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rcases tally_paired h v with h | h <;> rw [h] <;> norm_num

/-! ### The functional -/

/-- The factor of a letter of multiplicity two, as a perturbation of `-1`. -/
def shift (a : ℝ) (i : Fin 3) : Ring3 := MvPolynomial.C ((a ^ 2 - 1 : ℝ) : ℂ) - 2 * MvPolynomial.X i

lemma shift_size (hρ : 0 ≤ ρ) (a : ℝ) (i : Fin 3) : wt ρ (shift a i) ≤ |a ^ 2 - 1| + 2 * ρ := by
  have h2 : wt ρ (2 * MvPolynomial.X i) ≤ 2 * ρ := by
    refine (wt_mul hρ _ _).trans_eq ?_
    rw [wt_X hρ, show (2 : Ring3) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, wt_C hρ]; simp
  rw [shift, sub_eq_add_neg]
  refine (wt_add hρ _ _).trans (add_le_add ?_ ?_)
  · rw [wt_C hρ, Complex.norm_real, Real.norm_eq_abs]
  · rw [(wt_size hρ).neg]; exact h2

lemma product_near (hρ : 0 ≤ ρ) {e : ℝ} (he : e ≤ 1) (e0 : 0 ≤ e) (T : Finset (Coord m)) (r : Coord m → Ring3) (hr : ∀ v, wt ρ (r v) ≤ e) :
    wt ρ (∏ v ∈ T, (-1 + r v) - (-1) ^ #T) ≤ #T * 2 ^ #T * e ∧ wt ρ (∏ v ∈ T, (-1 + r v)) ≤ 2 ^ #T := by
  have N := wt_size hρ
  induction T using Finset.induction_on with
  | empty => simp [N.zero, N.one]
  | insert a T ha ih =>
    obtain ⟨i1, i2⟩ := ih
    have one : wt ρ (-1 + r a) ≤ 2 := by
      refine (N.add _ _).trans ?_
      rw [N.neg, N.one]; linarith [hr a]
    have P0 := N.nonneg (∏ v ∈ T, (-1 + r v))
    rw [prod_insert ha, card_insert_of_notMem ha]
    constructor
    · have e1 : (-1 + r a) * ∏ v ∈ T, (-1 + r v) - (-1) ^ (#T + 1) =
          -(∏ v ∈ T, (-1 + r v) - (-1) ^ #T) + r a * ∏ v ∈ T, (-1 + r v) := by ring
      rw [e1]
      refine (N.add _ _).trans ?_
      rw [N.neg]
      have h1 := (N.mul (r a) (∏ v ∈ T, (-1 + r v))).trans (mul_le_mul (hr a) i2 P0 e0)
      have h2 : (0 : ℝ) ≤ #T * 2 ^ #T * e := by positivity
      have h3 : (0 : ℝ) ≤ 2 ^ #T * e := by positivity
      push_cast
      rw [pow_succ]
      nlinarith
    · refine (N.mul _ _).trans ((mul_le_mul one i2 P0 (by norm_num)).trans_eq ?_)
      rw [pow_succ]; ring

lemma moment_le (o : Room m J K β ρ W) (f : Ring3) : ‖moment m K f‖ ≤ wt ρ f := by
  have h5 : 0 ≤ 5 * β := by have := o.beta_nonneg; positivity
  have b := moment_mul o.order o.one o.le o.beta o.cut o.small 1 f fun i => by
    rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; exact Nat.zero_le _
  rwa [one_mul, (wt_size h5).one, one_mul] at b

lemma moment_C (c : ℂ) (f : Ring3) : moment m K (MvPolynomial.C c * f) = c * moment m K f := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

lemma moment_one (hm : 0 < m) : moment m K 1 = 1 := by
  have := moment_monomial m K 0 1
  rw [show (MvPolynomial.monomial 0 1 : Ring3) = 1 from rfl, value3, if_pos (by simp)] at this
  rw [this]; simp

/-- The constant terms of the letters. -/
lemma letters_product {a : Coord m → ℝ} (ha : ∑ v, a v ^ 2 = Fintype.card (Coord m)) {k : Coord m → ℕ} (hk : ∀ v, k v = 0 ∨ k v = 2) :
    ∏ v, PowerSeries.coeff 0 (Words.letters Prod.fst a k v) =
      MvPolynomial.C (∏ v, (a v : ℂ)) * ∏ v ∈ twos k, (-1 + shift (a v) v.1) := by
  have h1 : ∀ v, PowerSeries.coeff 0 (Words.letters Prod.fst a k v) = MvPolynomial.C (bias (a v) : ℂ) *
      (MvPolynomial.C (a v : ℂ) * if k v = 2 then -1 + shift (a v) v.1 else 1) := by
    intro v
    rw [Words.letters, letter_zero]
    congr 1
    rcases hk v with h | h
    · rw [h, if_neg (by norm_num), mul_one]; rfl
    · rw [h, if_pos rfl, power, shift]
      push_cast
      simp only [map_sub, map_pow, map_one]; ring
  simp only [h1]
  rw [prod_mul_distrib, prod_mul_distrib, ← map_prod, ← map_prod, ← Complex.ofReal_prod, prod_bias ha, Complex.ofReal_one, map_one, one_mul,
    twos, prod_filter]

theorem moment_paired (o : Room m J K β ρ W) {a : Coord m → ℝ} (ha : ∑ v, a v ^ 2 = Fintype.card (Coord m)) {k : Coord m → ℕ}
    (hk : ∀ v, k v = 0 ∨ k v = 2) {e : ℝ} (hd : ∀ v, drop a v + 2 * ρ ≤ e) (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    ∃ q : ℂ, moment m K (∏ v, PowerSeries.coeff 0 (Words.letters Prod.fst a k v)) = (∏ v, (a v : ℂ)) * q ∧
      ‖q - (-1) ^ #(twos k)‖ ≤ #(twos k) * 2 ^ #(twos k) * e := by
  have ρ0 := o.delta_nonneg
  refine ⟨moment m K (∏ v ∈ twos k, (-1 + shift (a v) v.1)), by rw [letters_product ha hk, moment_C], ?_⟩
  have h1 := (product_near ρ0 e1 e0 (twos k) (fun v => shift (a v) v.1) fun v => (shift_size ρ0 _ _).trans (hd v)).1
  have h2 := (moment_le o _).trans h1
  rw [map_sub] at h2
  have h3 : moment m K ((-1) ^ #(twos k)) = (-1) ^ #(twos k) := by
    have := moment_C (m := m) (K := K) ((-1) ^ #(twos k)) 1
    rw [mul_one, moment_one o.order, mul_one, map_pow, map_neg, map_one] at this
    exact this
  rwa [h3] at h2

/-! ### Phases -/

lemma conj_phase_amp (z : ℂ) : conj (phase z) * (‖z‖ : ℂ) = conj z := by
  conv_rhs => rw [← phase_mul z]
  rw [map_mul, Complex.conj_ofReal]

lemma phases_amps (α : Point m) : allPhases α * ∏ v, (amps α v : ℂ) = ∏ v, conj (α v) := by
  rw [allPhases, ← prod_mul_distrib]
  exact prod_congr rfl fun v _ => conj_phase_amp _

/-- The phase of a row of the support. -/
lemma row_phase {α : Point m} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (ha : ∀ v, |‖α v‖ - 1| ≤ δ) {e : Box m} (he : ‖∏ i, α (i, e i) - 1‖ ≤ δ) :
    ‖∏ i, phase (α (i, e i)) - 1‖ ≤ 8 * δ := by
  have h1 : ∏ i, α (i, e i) = (∏ i, phase (α (i, e i))) * (∏ i, ‖α (i, e i)‖ : ℝ) := by
    rw [Complex.ofReal_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (phase_mul _).symm
  have h2 : |∏ i, ‖α (i, e i)‖ - 1| ≤ 7 * δ := by
    simp only [Fin.prod_univ_three]
    have a0 := abs_le.mp (ha (0, e 0)); have a1 := abs_le.mp (ha (1, e 1)); have a2 := abs_le.mp (ha (2, e 2))
    generalize ‖α (0, e 0)‖ = x at *
    generalize ‖α (1, e 1)‖ = y at *
    generalize ‖α (2, e 2)‖ = z at *
    obtain ⟨x, rfl⟩ : ∃ t, x = 1 + t := ⟨x - 1, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ t, y = 1 + t := ⟨y - 1, by ring⟩
    obtain ⟨z, rfl⟩ : ∃ t, z = 1 + t := ⟨z - 1, by ring⟩
    simp only [add_sub_cancel_left] at a0 a1 a2
    have bx := abs_le.mpr a0; have by' := abs_le.mpr a1; have bz := abs_le.mpr a2
    have e : (1 + x) * (1 + y) * (1 + z) - 1 = x + y + z + x * y + x * z + y * z + x * y * z := by ring
    have m2 : ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ → |s * t| ≤ δ := fun s t hs ht => by
      rw [abs_mul]; exact (mul_le_mul hs (ht.trans d1) (abs_nonneg _) d0).trans_eq (mul_one δ)
    rw [e]
    have c1 := m2 x y bx by'; have c2 := m2 x z bx bz; have c3 := m2 y z by' bz
    have c4 := m2 (x * y) z c1 bz
    rw [abs_le] at *
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, bx.1, bx.2, by'.1, by'.2, bz.1, bz.2]
  set ω := ∏ i, phase (α (i, e i)) with hω
  have nω : ‖ω‖ = 1 := by rw [hω, norm_prod]; exact prod_eq_one fun i _ => norm_phase _
  have e1 : ω - 1 = (∏ i, α (i, e i) - 1) - ω * ((∏ i, ‖α (i, e i)‖ - 1 : ℝ) : ℂ) := by rw [h1]; push_cast; ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, nω, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith

lemma unit_product {ι : Type} (T : Finset ι) (w : ι → ℂ) (h1 : ∀ t ∈ T, ‖w t‖ = 1) {e : ℝ} (h : ∀ t ∈ T, ‖w t - 1‖ ≤ e) :
    ‖∏ t ∈ T, w t - 1‖ ≤ #T * e := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have i := ih (fun t ht => h1 t (mem_insert_of_mem ht)) fun t ht => h t (mem_insert_of_mem ht)
    rw [prod_insert ha, card_insert_of_notMem ha]
    have e1 : w a * ∏ t ∈ T, w t - 1 = w a * (∏ t ∈ T, w t - 1) + (w a - 1) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, h1 a (mem_insert_self a T), one_mul]
    push_cast
    linarith [h a (mem_insert_self a T)]

/-- Three factors near one, one and a sign. -/
lemma triple_near {x y z s : ℂ} {a b c : ℝ} (hx : ‖x - 1‖ ≤ a) (a1 : a ≤ 1) (hy1 : ‖y‖ = 1) (hy : ‖y - 1‖ ≤ b) (hs : ‖s‖ = 1)
    (hz : ‖z - s‖ ≤ c) : ‖x * y * z - s‖ ≤ a + b + 2 * c := by
  have n : ‖x‖ ≤ 2 := by
    have := norm_add_le (x - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have e : x * y * z - s = x * y * (z - s) + ((x - 1) * y + (y - 1)) * s := by ring
  have c0 := (norm_nonneg _).trans hz
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hs, mul_one, hy1, mul_one]
  have h1 := norm_add_le ((x - 1) * y) (y - 1)
  rw [norm_mul, hy1, mul_one] at h1
  have h2 := mul_le_mul n hz (norm_nonneg _) (by norm_num)
  linarith

end

end Duplex.Compare
