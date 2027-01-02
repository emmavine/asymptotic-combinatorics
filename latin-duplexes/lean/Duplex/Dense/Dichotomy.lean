module

public import Duplex.Dense.Basic

@[expose] public section

/-!
# Phases of small cost: small means, or close to a gauge

`Hot L hot D δ`: many cells have three hot letters, and at most `δ n²` cells with a hot letter are not in `D`. For a phase of
cost at most `δ n²` on `D`, either the three exponential sums are `O(√δ n)`, or the phase is at distance `O(√δ)` from a gauge,
in mean square over all letters. The constant is absolute and there is no condition on `δ`.
-/

namespace Duplex.Dense
open Finset ProperPlex ProperPlex.LatinParity ProperPlex.SteinerArithmetic ProperPlex.Phases
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {L : Square n}

/-! ## The exponential -/

def wave (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

@[simp] theorem wave_norm (t : UnitAddCircle) : ‖wave t‖ = 1 := Circle.norm_coe _

theorem wave_add (s t : UnitAddCircle) : wave (s + t) = wave s * wave t := by
  rw [wave, AddCircle.toCircle_add, Circle.coe_mul]; rfl

theorem wave_coe (x : ℝ) : wave (x : UnitAddCircle) = turn x := by
  rw [wave, AddCircle.toCircle_apply_mk, Circle.coe_exp, turn, mul_comm]
  simp

theorem wave_sub (s t : UnitAddCircle) : wave (s - t) = wave s * conj (wave t) := by
  rw [← coe_rep s, ← coe_rep t, ← AddCircle.coe_sub, wave_coe, wave_coe, wave_coe, turn_sub]

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem chord_le (s t : UnitAddCircle) : ‖wave s - wave t‖ ≤ 8 * ‖s - t‖ := by
  rw [← coe_rep s, ← coe_rep t, ← AddCircle.coe_sub, wave_coe, wave_coe, norm_coe_eq_dist]
  exact (chord_sandwich _ _).2

theorem le_chord (s t : UnitAddCircle) : 4 * ‖s - t‖ ≤ ‖wave s - wave t‖ := by
  rw [← coe_rep s, ← coe_rep t, ← AddCircle.coe_sub, wave_coe, wave_coe, norm_coe_eq_dist]
  exact (chord_sandwich _ _).1

/-! ## Elementary inequalities -/

theorem norm_sq_le_half (t : UnitAddCircle) : ‖t‖ ^ 2 ≤ ‖t‖ / 2 := by
  nlinarith [norm_le_half t, norm_nonneg t]

theorem sq3 {G : Type} [SeminormedAddCommGroup G] (a b c : G) : ‖a - b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := (norm_sub_le (a - b) c).trans (add_le_add_left (norm_sub_le a b) _)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem sq4 {G : Type} [SeminormedAddCommGroup G] (a b c d : G) :
    ‖a - b - c - d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h := ((norm_sub_le (a - b - c) d).trans (add_le_add_left (norm_sub_le (a - b) c) _)).trans
    (add_le_add_left (add_le_add_left (norm_sub_le a b) _) _)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- A family close to a constant after multiplication by `S` is close to one of its members. -/
theorem recentre {I : Type} {s : Finset I} (hs : s.Nonempty) (f : I → UnitAddCircle) (S T : ℂ) :
    ∃ β, ‖S‖ ^ 2 * ∑ x ∈ s, ‖wave (f x) - wave β‖ ^ 2 ≤ 4 * ∑ x ∈ s, ‖wave (f x) * S - T‖ ^ 2 := by
  let G (x : I) := wave (f x) * S - T
  obtain ⟨w, hw, hm⟩ := exists_min_image s (fun x => ‖G x‖ ^ 2) hs
  refine ⟨f w, ?_⟩
  calc _ = ∑ x ∈ s, ‖G x - G w‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [G]
        rw [sub_sub_sub_cancel_right, ← sub_mul, norm_mul, mul_pow, mul_comm]
    _ ≤ ∑ x ∈ s, 2 * (‖G x‖ ^ 2 + ‖G w‖ ^ 2) := sum_le_sum fun x _ => norm_sub_sq _ _
    _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib]
        have h : ∑ _x ∈ s, ‖G w‖ ^ 2 ≤ ∑ x ∈ s, ‖G x‖ ^ 2 := sum_le_sum hm
        linarith

/-! ## Hot letters -/

structure Hot (L : Square n) (hot : Finset (Letter n)) (D : Finset (Cell n)) (δ : ℝ) : Prop where
  square : Duplex.IsLatin L
  pos : 0 < n
  many : 0.3 * (n : ℝ) ^ 2 ≤ #{e | latin L e ⊆ hot}
  lost : (#{e | ¬ Disjoint (latin L e) hot ∧ e ∉ D} : ℝ) ≤ δ * n ^ 2

/-- The sum of the exponentials over one type. -/
def signal (θ : Phase n) (i : Fin 3) : ℂ := ∑ x, wave (θ (i, x))

namespace Hot

variable {hot : Finset (Letter n)} {D : Finset (Cell n)} {δ : ℝ} {θ : Phase n}

theorem npos (h : Hot L hot D δ) : (0 : ℝ) < n := by exact_mod_cast h.pos

theorem nonneg (h : Hot L hot D δ) : 0 ≤ δ := by
  have h1 := (Nat.cast_nonneg _).trans h.lost
  exact nonneg_of_mul_nonneg_left h1 (by have := h.npos; positivity)

theorem mono (h : Hot L hot D δ) {D' : Finset (Cell n)} {δ' : ℝ} (hD : D ⊆ D') (hδ : δ ≤ δ') : Hot L hot D' δ' :=
  { h with
    lost := by
      refine (Nat.cast_le.mpr (card_le_card fun e he => ?_)).trans (h.lost.trans (by gcongr))
      rw [mem_filter] at he ⊢
      exact ⟨he.1, he.2.1, fun hd => he.2.2 (hD hd)⟩ }

/-- The values of type `i` which are hot. -/
def row (hot : Finset (Letter n)) (i : Fin 3) : Finset (Fin n) := {x | (i, x) ∈ hot}

theorem mem_row {i : Fin 3} {x : Fin n} : x ∈ row hot i ↔ (i, x) ∈ hot := by simp [row]

theorem row_le (i : Fin 3) : (#(row hot i) : ℝ) ≤ n := by
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem row_mul (h : Hot L hot D δ) {i b : Fin 3} (hib : i ≠ b) : 0.3 * (n : ℝ) ^ 2 ≤ #(row hot i) * #(row hot b) := by
  refine h.many.trans ?_
  rw [← Nat.cast_mul, ← card_product]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun e => (label L i e, label L b e)) (fun e he => ?_)
    (((proper h.square).labels i b hib).1.injOn))
  have he' := (mem_filter.mp he).2
  exact mem_coe.mpr (mem_product.mpr ⟨mem_row.mpr (he' (label_mem i e)), mem_row.mpr (he' (label_mem b e))⟩)

theorem row_ge (h : Hot L hot D δ) (i : Fin 3) : 0.3 * (n : ℝ) ≤ #(row hot i) := by
  obtain ⟨b, hb⟩ := exists_ne i
  have h1 := h.row_mul hb.symm
  have hn := h.npos
  have h2 : (#(row hot i) : ℝ) * #(row hot b) ≤ #(row hot i) * n := mul_le_mul_of_nonneg_left (row_le b) (Nat.cast_nonneg _)
  nlinarith

theorem row_add (h : Hot L hot D δ) {i b : Fin 3} (hib : i ≠ b) : 1.09 * (n : ℝ) ≤ #(row hot i) + #(row hot b) := by
  have h1 := h.row_mul hib
  have hn := h.npos
  nlinarith [sq_nonneg ((#(row hot i) : ℝ) - #(row hot b))]

/-- The cost over all cells with a hot letter. -/
theorem cost_touch (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) :
    ∑ e with ¬ Disjoint (latin L e) hot, ‖cellSum (latin L) θ e‖ ≤ 1.5 * δ * n ^ 2 := by
  rw [← sum_filter_add_sum_filter_not _ (· ∈ D), filter_filter, filter_filter]
  have h1 : ∑ e with ¬ Disjoint (latin L e) hot ∧ e ∈ D, ‖cellSum (latin L) θ e‖ ≤ cost L D θ :=
    sum_le_sum_of_subset_of_nonneg (fun e he => (mem_filter.mp he).2.2) fun _ _ _ => norm_nonneg _
  have h2 : ∑ e with ¬ Disjoint (latin L e) hot ∧ e ∉ D, ‖cellSum (latin L) θ e‖ ≤
      #{e | ¬ Disjoint (latin L e) hot ∧ e ∉ D} * (1 / 2) :=
    (sum_le_sum fun e _ => norm_le_half _).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have := h.lost
  linarith

/-- Partial sums of the cost over cells which all have a hot letter. -/
theorem cost_part (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) {s : Finset (Cell n)}
    (hs : ∀ e ∈ s, ∃ i, (i, label L i e) ∈ hot) : ∑ e ∈ s, ‖cellSum (latin L) θ e‖ ≤ 1.5 * δ * n ^ 2 :=
  (sum_le_sum_of_subset_of_nonneg (fun e he => by
    obtain ⟨i, hi⟩ := hs e he
    exact mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨_, label_mem i e, hi⟩⟩) fun _ _ _ => norm_nonneg _).trans
    (h.cost_touch hc)

theorem line_cell (θ : Phase n) {i b c : Fin 3} (ht : Triple i b c) {x : Fin n} {e : Cell n} (he : (i, x) ∈ latin L e) :
    ‖wave (θ (i, x)) * wave (θ (b, label L b e)) - conj (wave (θ (c, label L c e)))‖ ^ 2 ≤
      32 * ‖cellSum (latin L) θ e‖ := by
  have h1 := cell_eq (L := L) ht θ e
  rw [mem_latin.mp he] at h1
  have h2 : ‖wave (θ (i, x)) * wave (θ (b, label L b e)) - conj (wave (θ (c, label L c e)))‖ =
      ‖wave (cellSum (latin L) θ e) - wave 0‖ := by
    rw [h1, wave_add, wave_add, wave_zero]
    set u := wave (θ (i, x)) * wave (θ (b, label L b e))
    set v := wave (θ (c, label L c e)) with hv
    have h3 : u * v - 1 = (u - conj v) * v := by
      rw [sub_mul, mul_comm (conj v), mul_conj_unit (wave_norm _)]
    rw [h3, norm_mul, wave_norm, mul_one]
  rw [h2]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (chord_le (cellSum (latin L) θ e) 0) 2
  rw [sub_zero] at h3
  nlinarith [norm_sq_le_half (cellSum (latin L) θ e)]

/-- At the hot letters of a type, the phase links the sums over the two other types. -/
theorem reflect (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) {i b c : Fin 3} (ht : Triple i b c) :
    ∑ x ∈ row hot i, ‖wave (θ (i, x)) * signal θ b - conj (signal θ c)‖ ^ 2 ≤ 48 * δ * n ^ 3 := by
  have h1 (x : Fin n) : ‖wave (θ (i, x)) * signal θ b - conj (signal θ c)‖ ^ 2 ≤
      n * (32 * ∑ e with (i, x) ∈ latin L e, ‖cellSum (latin L) θ e‖) := by
    have h2 : wave (θ (i, x)) * signal θ b - conj (signal θ c) = ∑ e with (i, x) ∈ latin L e,
        (wave (θ (i, x)) * wave (θ (b, label L b e)) - conj (wave (θ (c, label L c e)))) := by
      rw [sum_sub_distrib, ← mul_sum, star_total h.square ht.ib x fun y => wave (θ (b, y)),
        star_total h.square ht.ic x fun y => conj (wave (θ (c, y))), ← map_sum]
      rfl
    rw [h2]
    refine (norm_sum_sq _ _).trans ?_
    rw [card_star h.square]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_sum]
    exact sum_le_sum fun e he => line_cell θ ht (mem_filter.mp he).2
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [← mul_sum, ← mul_sum]
  have h3 : ∑ x ∈ row hot i, ∑ e with (i, x) ∈ latin L e, ‖cellSum (latin L) θ e‖ =
      ∑ e with (i, label L i e) ∈ hot, ‖cellSum (latin L) θ e‖ := by
    simp only [sum_filter, mem_latin]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_ite_eq]
    simp only [mem_row]
  rw [h3]
  have h4 := h.cost_part hc (s := {e | (i, label L i e) ∈ hot}) fun e he => ⟨i, (mem_filter.mp he).2⟩
  have hn := h.npos
  calc _ ≤ (n : ℝ) * (32 * (1.5 * δ * n ^ 2)) := by gcongr
    _ = _ := by ring

/-- If the sum over one type is large, the phase is almost constant on the hot letters of the others. -/
theorem constant (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) {i b : Fin 3} (hib : i ≠ b) :
    ∃ β, ‖signal θ b‖ ^ 2 * ∑ x ∈ row hot i, ‖θ (i, x) - β‖ ^ 2 ≤ 12 * δ * n ^ 3 := by
  obtain ⟨c, ht⟩ := triple_of_ne hib
  have hne : (row hot i).Nonempty := by
    rw [← card_pos]
    have h1 := h.row_ge i
    have h2 := h.npos
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h1)
  obtain ⟨β, hβ⟩ := recentre hne (fun x => θ (i, x)) (signal θ b) (conj (signal θ c))
  refine ⟨β, ?_⟩
  have h1 := h.reflect hc ht
  have h2 : 16 * ∑ x ∈ row hot i, ‖θ (i, x) - β‖ ^ 2 ≤ ∑ x ∈ row hot i, ‖wave (θ (i, x)) - wave β‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := pow_le_pow_left₀ (by positivity) (le_chord (θ (i, x)) β) 2
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖signal θ b‖)
  linarith

theorem signal_le (θ : Phase n) (i : Fin 3) : ‖signal θ i‖ ≤ n :=
  (norm_sum_le _ _).trans_eq (by simp)

/-- A large hot part with an almost constant phase gives a large sum. -/
theorem signal_ge (i : Fin 3) (β : UnitAddCircle) {η : ℝ} (hη : 0 ≤ η)
    (hq : ∑ x ∈ row hot i, ‖θ (i, x) - β‖ ^ 2 ≤ η ^ 2 * n) :
    2 * (#(row hot i) : ℝ) - n - 8 * η * n ≤ ‖signal θ i‖ := by
  have h1 : ∑ x ∈ row hot i, ‖θ (i, x) - β‖ ≤ η * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (sum_sq_bound (row hot i) fun x => ‖θ (i, x) - β‖).trans ?_
    calc _ ≤ (n : ℝ) * (η ^ 2 * n) := mul_le_mul (row_le i) hq (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h2 : signal θ i = (#(row hot i) : ℂ) * wave β + ∑ x ∈ row hot i, (wave (θ (i, x)) - wave β) +
      ∑ x ∈ (row hot i)ᶜ, wave (θ (i, x)) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, add_sub_cancel, sum_add_sum_compl]
    rfl
  have h3 : ‖∑ x ∈ row hot i, (wave (θ (i, x)) - wave β)‖ ≤ 8 * (η * n) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => chord_le _ _).trans ?_)
    rw [← mul_sum]
    linarith
  have h4 : ‖∑ x ∈ (row hot i)ᶜ, wave (θ (i, x))‖ ≤ n - #(row hot i) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [wave_norm, sum_const, nsmul_eq_mul, mul_one]
    rw [card_compl, Fintype.card_fin, Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin n))]
  have h5 : ‖(#(row hot i) : ℂ) * wave β‖ = #(row hot i) := by rw [norm_mul, wave_norm, mul_one, Complex.norm_natCast]
  rw [h2]
  have h6 := norm_sub_le ((#(row hot i) : ℂ) * wave β + ∑ x ∈ row hot i, (wave (θ (i, x)) - wave β) +
    ∑ x ∈ (row hot i)ᶜ, wave (θ (i, x))) (∑ x ∈ (row hot i)ᶜ, wave (θ (i, x)))
  have h7 := norm_sub_le ((#(row hot i) : ℂ) * wave β + ∑ x ∈ row hot i, (wave (θ (i, x)) - wave β))
    (∑ x ∈ row hot i, (wave (θ (i, x)) - wave β))
  rw [add_sub_cancel_right] at h6 h7
  rw [h5] at h7
  linarith

/-- The absolute constant of the alternative. -/
def _root_.Duplex.Dense.hotC : ℝ := 10 ^ 8

/-- If one sum is not small, the phase is almost constant on the hot letters of each type. -/
theorem constants (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) {b : Fin 3}
    (hb : hotC * δ * n ^ 2 < ‖signal θ b‖ ^ 2) :
    ∃ β : Fin 3 → UnitAddCircle, ∀ j, ∑ x ∈ row hot j, ‖θ (j, x) - β j‖ ^ 2 ≤ 1875 * δ * n := by
  have hn := h.npos
  have hδ := h.nonneg
  rw [hotC] at hb
  have hbs : 0 < ‖signal θ b‖ ^ 2 := lt_of_le_of_lt (by positivity) hb
  have hδ1 : δ ≤ 1 / 10 ^ 8 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (signal_le θ b) 2
    rw [le_div_iff₀ (by norm_num)]
    have h2 : 10 ^ 8 * δ * (n : ℝ) ^ 2 < 1 * n ^ 2 := by linarith
    linarith [lt_of_mul_lt_mul_right h2 (by positivity)]
  -- a type with many hot letters, different from `b`
  obtain ⟨i, c, ht, hi⟩ : ∃ i c, Triple i b c ∧ 0.545 * (n : ℝ) ≤ #(row hot i) := by
    obtain ⟨i, c, ht⟩ := triple_from b
    by_cases h1 : 0.545 * (n : ℝ) ≤ #(row hot i)
    · exact ⟨i, c, ⟨ht.ib.symm, ht.bc, ht.ic⟩, h1⟩
    · exact ⟨c, i, ⟨ht.ic.symm, ht.bc.symm, ht.ib⟩, by have := h.row_add ht.bc; push Not at h1; linarith⟩
  -- its sum is large
  have hSi : 0.085 * (n : ℝ) ≤ ‖signal θ i‖ := by
    obtain ⟨β, hβ⟩ := h.constant hc ht.ib
    have h1 : ∑ x ∈ row hot i, ‖θ (i, x) - β‖ ^ 2 ≤ (1 / 2000) ^ 2 * n := by
      refine le_of_mul_le_mul_left (hβ.trans ?_) hbs
      have h2 := mul_le_mul_of_nonneg_right hb.le (by positivity : 0 ≤ (1 / 2000 : ℝ) ^ 2 * n)
      refine le_trans ?_ h2
      have h3 : 0 ≤ δ * (n : ℝ) ^ 3 := by positivity
      nlinarith
    have h2 := signal_ge i β (by norm_num) h1
    linarith
  -- so is the sum over the third type
  have hSc : 0.08 * (n : ℝ) ≤ ‖signal θ c‖ := by
    have h1 := h.reflect hc (i := b) (b := i) (c := c) ⟨ht.ib.symm, ht.bc, ht.ic⟩
    by_contra! hlt
    have h2 (x : Fin n) : (0.005 * (n : ℝ)) ^ 2 ≤ ‖wave (θ (b, x)) * signal θ i - conj (signal θ c)‖ ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h3 := norm_sub_norm_le (wave (θ (b, x)) * signal θ i) (conj (signal θ c))
      rw [norm_mul, wave_norm, one_mul, RCLike.norm_conj] at h3
      linarith
    have h3 := (sum_le_sum fun x (_ : x ∈ row hot b) => h2 x).trans h1
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right (h.row_ge b) (by positivity : 0 ≤ (0.005 * (n : ℝ)) ^ 2)
    have h5 : 48 * δ * (n : ℝ) ^ 3 ≤ 48 * (1 / 10 ^ 8) * n ^ 3 := by gcongr
    have h6 : 0 < (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hfin {j k : Fin 3} (hjk : j ≠ k) (hk : 0.08 * (n : ℝ) ≤ ‖signal θ k‖) :
      ∃ β, ∑ x ∈ row hot j, ‖θ (j, x) - β‖ ^ 2 ≤ 1875 * δ * n := by
    obtain ⟨β, hβ⟩ := h.constant hc hjk
    refine ⟨β, ?_⟩
    have h1 := pow_le_pow_left₀ (by positivity) hk 2
    have h2 := (mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x (_ : x ∈ row hot j) => sq_nonneg ‖θ (j, x) - β‖)).trans hβ
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) (by positivity : 0 < (0.08 * (n : ℝ)) ^ 2)
    ring
  have hall : ∀ j, ∃ β, ∑ x ∈ row hot j, ‖θ (j, x) - β‖ ^ 2 ≤ 1875 * δ * n := fun j => by
    by_cases hj : j = i
    · rw [hj]; exact hfin ht.ic hSc
    · exact hfin hj (by linarith)
  choose β hβ using hall
  exact ⟨β, hβ⟩

theorem sum_label (hL : Duplex.IsLatin L) (i : Fin 3) (f : Fin n → ℝ) : ∑ e, f (label L i e) = n * ∑ x, f x := by
  obtain ⟨b, hb⟩ := exists_ne i
  have h1 := ((proper hL).labels i b hb.symm).sum_comp fun p : Fin n × Fin n => f p.1
  rw [h1, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun x _ => by simp

theorem sum_label_row (hL : Duplex.IsLatin L) (i : Fin 3) (f : Fin n → ℝ) :
    ∑ e with (i, label L i e) ∈ hot, f (label L i e) = n * ∑ x ∈ row hot i, f x := by
  rw [row, sum_filter, sum_filter]
  exact sum_label hL i fun x => if (i, x) ∈ hot then f x else 0

/-- The sum of the three constants is corrected by the cells with three hot letters. -/
theorem gauge (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) {β : Fin 3 → UnitAddCircle}
    (hβ : ∀ j, ∑ x ∈ row hot j, ‖θ (j, x) - β j‖ ^ 2 ≤ 1875 * δ * n) :
    ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ j, ∑ x ∈ row hot j, ‖θ (j, x) - γ j‖ ^ 2 ≤ 160000 * δ * n := by
  have hn := h.npos
  have hδ := h.nonneg
  set κ := ∑ i, β i with hκ
  have h1 : ‖κ‖ ^ 2 ≤ 75020 * δ := by
    have h2 : ∀ e ∈ ({e | latin L e ⊆ hot} : Finset (Cell n)), ‖κ‖ ^ 2 ≤
        4 * (‖cellSum (latin L) θ e‖ / 2 + ∑ k, ‖θ (k, label L k e) - β k‖ ^ 2) := fun e _ => by
      have h3 : κ = cellSum (latin L) θ e - (θ (0, label L 0 e) - β 0) - (θ (1, label L 1 e) - β 1) -
          (θ (2, label L 2 e) - β 2) := by
        rw [hκ, cell_total, Fin.sum_univ_three, Fin.sum_univ_three]
        abel
      rw [h3, Fin.sum_univ_three]
      refine (sq4 _ _ _ _).trans ?_
      linarith [norm_sq_le_half (cellSum (latin L) θ e)]
    have h3 := sum_le_sum h2
    rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← sum_div, sum_comm] at h3
    have h4 := h.cost_part hc (s := {e | latin L e ⊆ hot}) fun e he => ⟨0, (mem_filter.mp he).2 (label_mem 0 e)⟩
    have h5 (k : Fin 3) : ∑ e with latin L e ⊆ hot, ‖θ (k, label L k e) - β k‖ ^ 2 ≤ n * (1875 * δ * n) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => sq_nonneg _)
        ((sum_label_row h.square k fun x => ‖θ (k, x) - β k‖ ^ 2).trans_le (mul_le_mul_of_nonneg_left (hβ k) hn.le))
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 (label_mem k e)⟩
    have h6 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 3))) => h5 k
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    have h7 := mul_le_mul_of_nonneg_right h.many (sq_nonneg ‖κ‖)
    have h8 : 0.3 * (n : ℝ) ^ 2 * ‖κ‖ ^ 2 ≤ 0.3 * n ^ 2 * (75020 * δ) := by
      have h9 : 0 ≤ δ * (n : ℝ) ^ 2 := by positivity
      norm_num at h6
      nlinarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  refine ⟨fun i => β i - if i = 0 then κ else 0, by simp [hκ], fun j => ?_⟩
  have h2 (x : Fin n) : ‖θ (j, x) - (β j - if j = 0 then κ else 0)‖ ^ 2 ≤ 2 * ‖θ (j, x) - β j‖ ^ 2 + 2 * ‖κ‖ ^ 2 := by
    have h3 : ‖(if j = 0 then κ else 0 : UnitAddCircle)‖ ≤ ‖κ‖ := by split_ifs <;> simp
    have h4 := norm_add_le (θ (j, x) - β j) (if j = 0 then κ else 0)
    rw [← sub_add]
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans (add_le_add_right h3 _)) 2
    nlinarith [sq_nonneg (‖θ (j, x) - β j‖ - ‖κ‖)]
  refine (sum_le_sum fun x _ => h2 x).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have h3 : (#(row hot j) : ℝ) * (2 * ‖κ‖ ^ 2) ≤ n * (2 * (75020 * δ)) := by
    have := row_le (hot := hot) j
    gcongr
  have h4 := hβ j
  have h5 : 0 ≤ δ * n := by positivity
  nlinarith

/-- Each letter is controlled by its cells with two other hot letters. -/
theorem letters (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) {γ : Fin 3 → UnitAddCircle} (h0 : ∑ i, γ i = 0)
    (hγ : ∀ j, ∑ x ∈ row hot j, ‖θ (j, x) - γ j‖ ^ 2 ≤ 160000 * δ * n) (i : Fin 3) :
    ∑ x, ‖θ (i, x) - γ i‖ ^ 2 ≤ 3.3 * 10 ^ 7 * δ * n := by
  have hn := h.npos
  have hδ := h.nonneg
  obtain ⟨b, c, ht⟩ := triple_from i
  let s : Finset (Cell n) := {e | (b, label L b e) ∈ hot ∧ (c, label L c e) ∈ hot}
  let F (e : Cell n) : ℝ := 3 * (‖cellSum (latin L) θ e‖ / 2 + ‖θ (b, label L b e) - γ b‖ ^ 2 + ‖θ (c, label L c e) - γ c‖ ^ 2)
  have h1 (x : Fin n) : 0.09 * (n : ℝ) ≤ #{e ∈ s | (i, x) ∈ latin L e} := by
    let t (k : Fin 3) : Finset (Cell n) := {e ∈ ({e | (i, x) ∈ latin L e} : Finset (Cell n)) | (k, label L k e) ∈ hot}
    have h2 {k : Fin 3} (hk : i ≠ k) : (#(t k) : ℝ) = #(row hot k) := by
      have h3 := star_total h.square hk x fun y => if (k, y) ∈ hot then (1 : ℝ) else 0
      rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h3
      exact h3
    have h3 : #(t b) + #(t c) ≤ #{e ∈ s | (i, x) ∈ latin L e} + n := by
      rw [← card_inter_add_card_union]
      refine add_le_add (card_le_card fun e he => ?_) ?_
      · simp only [t, s, mem_inter, mem_filter, mem_univ, true_and] at he ⊢
        tauto
      · refine (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq (card_star h.square (i, x))
    have h4 : (#(t b) : ℝ) + #(t c) ≤ #{e ∈ s | (i, x) ∈ latin L e} + n := by exact_mod_cast h3
    rw [h2 ht.ib, h2 ht.ic] at h4
    linarith [h.row_add ht.bc]
  have h2 (x : Fin n) : 0.09 * (n : ℝ) * ‖θ (i, x) - γ i‖ ^ 2 ≤ ∑ e ∈ s with (i, x) ∈ latin L e, F e := by
    refine (mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg _)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he => ?_
    have h3 : θ (i, x) - γ i = cellSum (latin L) θ e - (θ (b, label L b e) - γ b) - (θ (c, label L c e) - γ c) := by
      have h4 := ht.total γ
      rw [cell_eq ht, mem_latin.mp (mem_filter.mp he).2]
      rw [h0] at h4
      have h5 : γ i = -(γ b + γ c) := by rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h4.symm
      rw [h5]
      abel
    rw [h3]
    refine (sq3 _ _ _).trans ?_
    simp only [F]
    linarith [norm_sq_le_half (cellSum (latin L) θ e)]
  have h3 : ∑ x, ∑ e ∈ s with (i, x) ∈ latin L e, F e = ∑ e ∈ s, F e := by
    simp only [sum_filter, mem_latin]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by simp
  have h4 := (sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n))) => h2 x).trans_eq h3
  rw [← mul_sum] at h4
  have h5 := h.cost_part hc (s := s) fun e he => ⟨b, (mem_filter.mp he).2.1⟩
  have h6 (k : Fin 3) (hk : ∀ e ∈ s, (k, label L k e) ∈ hot) :
      ∑ e ∈ s, ‖θ (k, label L k e) - γ k‖ ^ 2 ≤ n * (160000 * δ * n) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => sq_nonneg _)
      ((sum_label_row h.square k fun x => ‖θ (k, x) - γ k‖ ^ 2).trans_le (mul_le_mul_of_nonneg_left (hγ k) hn.le))
    exact mem_filter.mpr ⟨mem_univ _, hk e he⟩
  have h7 : ∑ e ∈ s, F e = 3 * ((∑ e ∈ s, ‖cellSum (latin L) θ e‖) / 2 + ∑ e ∈ s, ‖θ (b, label L b e) - γ b‖ ^ 2 +
      ∑ e ∈ s, ‖θ (c, label L c e) - γ c‖ ^ 2) := by
    rw [sum_div, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  have h8 := h6 b fun e he => (mem_filter.mp he).2.1
  have h9 := h6 c fun e he => (mem_filter.mp he).2.2
  rw [h7] at h4
  refine le_of_mul_le_mul_left (h4.trans ?_) (by positivity : 0 < 0.09 * (n : ℝ))
  have h10 : 0 ≤ δ * (n : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Alternative.** The means are small, or the phase is close to a gauge. -/
theorem dichotomy (h : Hot L hot D δ) (hc : cost L D θ ≤ δ * n ^ 2) :
    (∀ i, ‖signal θ i‖ ^ 2 ≤ hotC * δ * n ^ 2) ∨
      ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∑ v, ‖θ v - γ v.1‖ ^ 2 ≤ hotC * δ * n := by
  by_cases h1 : ∀ i, ‖signal θ i‖ ^ 2 ≤ hotC * δ * n ^ 2
  · exact .inl h1
  push Not at h1
  obtain ⟨b, hb⟩ := h1
  obtain ⟨β, hβ⟩ := h.constants hc hb
  obtain ⟨γ, h2, h3⟩ := h.gauge hc hβ
  refine .inr ⟨γ, h2, ?_⟩
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => h.letters hc h2 h3 i).trans ?_
  have h4 : 0 ≤ δ * n := mul_nonneg h.nonneg h.npos.le
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hotC]
  norm_num
  nlinarith

end Hot

end

end Duplex.Dense
