module

public import RuskeySavage.Merging.Squares.DistantSquares

@[expose] public section

/-!
# The two-target lemma: loss of norm along two steps

For a system of levels, `P = passM inn out W` is bistochastic. A law `v` on the pieces is pushed forward by
`push P v y = ∑ x, P x y * v x`. The loss of squared norm in one step is an energy:

`‖v‖² - ‖push P v‖² = ∑ x, ∑ y, P x y * (v x - push P v y)²`,

so the spectral gaps of the sectors (`HasGap`) apply without eigenvalues. Two consecutive steps control the
distances of the middle vector to the functions of the entry type and to the functions of the exit type
and then to the functions of the parities only.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Mix

open Finset SimpleGraph RuskeySavage Combined Combined.Skel
open Classical

/-! ## Abstract identities -/

section Abstract

variable {ι : Type} [Fintype ι] {A : ι → ι → ℝ}

/-- One step of the law: `(push A v) y = ∑ x, A x y * v x`. -/
def push (A : ι → ι → ℝ) (v : ι → ℝ) (y : ι) : ℝ := ∑ x, A x y * v x

/-- The loss of squared norm of one step is an energy. -/
lemma loss_id (h1 : ∀ x, ∑ y, A x y = 1) (h2 : ∀ y, ∑ x, A x y = 1) (v : ι → ℝ) :
    ∑ x, ∑ y, A x y * (v x - push A v y) ^ 2 = ∑ x, v x ^ 2 - ∑ y, push A v y ^ 2 := by
  have e1 : ∑ x, ∑ y, A x y * v x ^ 2 = ∑ x, v x ^ 2 :=
    sum_congr rfl fun x _ => by rw [← sum_mul, h1, one_mul]
  have e2 : ∑ x, ∑ y, A x y * push A v y ^ 2 = ∑ y, push A v y ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [← sum_mul, h2, one_mul]
  have e3 : ∑ x, ∑ y, A x y * v x * push A v y = ∑ y, push A v y ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [← sum_mul, sq]; rfl
  have e4 : ∑ x, ∑ y, A x y * (v x - push A v y) ^ 2 = ∑ x, ∑ y, A x y * v x ^ 2 -
      2 * ∑ x, ∑ y, A x y * v x * push A v y + ∑ x, ∑ y, A x y * push A v y ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e4, e1, e2, e3]; ring

end Abstract

/-- Numerical end of the loss along two steps. -/
lemma loss_num {n k : ℕ} {B C X D₁ D₂ L₁ L₂ E₁ E₂ : ℝ} (hn : 54 * k ≤ n) (hn1 : 1 ≤ n)
    (h3 : X ≤ 54 * k * (n : ℝ) ^ C * (D₂ + D₁)) (h1 : (n : ℝ) ^ (-B) * (E₁ + D₁) ≤ L₁)
    (h2 : (n : ℝ) ^ (-B) * (D₂ + E₂) ≤ L₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    (n : ℝ) ^ (-(B + C + 2)) * X ≤ L₁ + L₂ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h54 : 54 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hB : 0 < (n : ℝ) ^ (-B) := Real.rpow_pos_of_pos hn0 _
  have hCp : 0 < (n : ℝ) ^ C := Real.rpow_pos_of_pos hn0 _
  have e1 : (n : ℝ) ^ (-(B + C + 2)) = (n : ℝ) ^ (-B) * ((n : ℝ) ^ C)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_natCast, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_add hn0]
    congr 1; push_cast; ring
  have h4 : (n : ℝ) ^ (-(B + C + 2)) * X ≤ (n : ℝ) ^ (-B) * (D₂ + D₁) := by
    rw [e1]
    calc (n : ℝ) ^ (-B) * ((n : ℝ) ^ C)⁻¹ * ((n : ℝ) ^ 2)⁻¹ * X
        ≤ (n : ℝ) ^ (-B) * ((n : ℝ) ^ C)⁻¹ * ((n : ℝ) ^ 2)⁻¹ * (54 * k * (n : ℝ) ^ C * (D₂ + D₁)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (n : ℝ) ^ (-B) * (D₂ + D₁) * (54 * k / (n : ℝ) ^ 2) := by field_simp
      _ ≤ (n : ℝ) ^ (-B) * (D₂ + D₁) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          nlinarith
      _ = _ := mul_one _
  have h5 : 0 ≤ (n : ℝ) ^ (-B) * E₁ := by positivity
  have h6 : 0 ≤ (n : ℝ) ^ (-B) * E₂ := by positivity
  nlinarith

/-! ## The gaps of the sectors, put together -/

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-- Sum over the pairs of places of a function that vanishes outside the pairs (exit, entry). -/
lemma sum_links (hS : PieceSystem M o P Lk inn out) {f : Sym2 (Place n) → ℝ}
    (hf : ∀ e, f e ≠ 0 → ∃ x y, e = s(out x, inn y)) :
    ∑ e, f e = ∑ x, ∑ y, f s(out x, inn y) := by
  rw [← sum_product', univ_product_univ]
  have hinj : Set.InjOn (fun p : ι × ι => s(out p.1, inn p.2)) (univ : Finset (ι × ι)) := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext (hS.out_inj h1) (hS.inn_inj h2)
    · exact absurd h1.symm (hS.inn_ne_out _ _)
  rw [← sum_image (s := univ) (g := fun p : ι × ι => s(out p.1, inn p.2)) (f := f) hinj]
  symm
  refine sum_subset (subset_univ _) fun e _ he => ?_
  by_contra h0
  obtain ⟨x, y, rfl⟩ := hf e h0
  exact he (mem_image_of_mem (fun p : ι × ι => s(out p.1, inn p.2)) (mem_univ (x, y)))

section Level

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
include hD

/-- The gap of one sector, read on the pieces. -/
lemma sector_gap (i : ZMod k) (t : Bool × Bool) (g g' : ι → ℝ) : ∃ m : ℝ, (n : ℝ) ^ (-B) *
    (∑ x, (if lev x = i ∧ ptype o (out x) = t then (g x - m) ^ 2 else 0) +
      ∑ y, (if lev y = i + 1 ∧ ptype o (inn y) = (t.1, !t.2) then (g' y - m) ^ 2 else 0)) ≤
    ∑ x, ∑ y, (if lev x = i ∧ ptype o (out x) = t then
      passM inn out W x y * (g x - g' y) ^ 2 else 0) := by
  have hS := hD.pieces
  let S : Finset (Place n) := univ.filter fun p => InSector o inn out lev i t p
  have hSm : ∀ p, p ∈ S ↔ InSector o inn out lev i t p := fun p => by simp [S]
  -- a function on the places
  let G : Place n → ℝ := fun p => if h : ∃ x, out x = p then g h.choose else
    if h : ∃ y, inn y = p then g' h.choose else 0
  have hGo : ∀ x, G (out x) = g x := fun x => by
    have h : ∃ x', out x' = out x := ⟨x, rfl⟩
    simp only [G, dif_pos h]; rw [hS.out_inj h.choose_spec]
  have hGi : ∀ y, G (inn y) = g' y := fun y => by
    have h0 : ¬ ∃ x, out x = inn y := fun ⟨x, h⟩ => hS.inn_ne_out _ _ h.symm
    have h : ∃ y', inn y' = inn y := ⟨y, rfl⟩
    simp only [G, dif_neg h0, dif_pos h]; rw [hS.inn_inj h.choose_spec]
  obtain ⟨m, hm⟩ := hD.gap i t G
  refine ⟨m, ?_⟩
  -- degrees in the sector
  have hdeg : ∀ p ∈ S, Active P p → wdeg (restrictTo W S) p = 1 := by
    intro p hp ha
    rw [← hD.deg_one p ha]
    refine sum_congr rfl fun q _ => ?_
    rw [restrictTo_mk]
    by_cases hq : q ∈ S
    · rw [if_pos ⟨hp, hq⟩]
    · rw [if_neg fun h => hq h.2]
      by_contra h0
      exact hq ((hSm q).2 (sec_supp hD (Ne.symm h0) ((hSm p).1 hp)))
  have hdeg0 : ∀ p, 0 ≤ wdeg (restrictTo W S) p := fun p => sum_nonneg fun q _ => by
    rw [restrictTo_mk]; split_ifs; exacts [hD.nonneg _, le_rfl]
  -- left side
  have hL : ∑ x, (if lev x = i ∧ ptype o (out x) = t then (g x - m) ^ 2 else 0) +
      ∑ y, (if lev y = i + 1 ∧ ptype o (inn y) = (t.1, !t.2) then (g' y - m) ^ 2 else 0) ≤
      ∑ p, wdeg (restrictTo W S) p * (G p - m) ^ 2 := by
    have h1 : ∑ x, (if lev x = i ∧ ptype o (out x) = t then (g x - m) ^ 2 else 0) ≤
        ∑ p ∈ univ.image out, wdeg (restrictTo W S) p * (G p - m) ^ 2 := by
      rw [sum_image fun x _ y _ h => hS.out_inj h]
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · rw [hdeg _ ((hSm _).2 ((sec_out hD).2 h)) (hS.same x).2.1, one_mul, hGo]
      · exact mul_nonneg (hdeg0 _) (sq_nonneg _)
    have h2 : ∑ y, (if lev y = i + 1 ∧ ptype o (inn y) = (t.1, !t.2) then (g' y - m) ^ 2 else 0) ≤
        ∑ p ∈ univ.image inn, wdeg (restrictTo W S) p * (G p - m) ^ 2 := by
      rw [sum_image fun x _ y _ h => hS.inn_inj h]
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · rw [hdeg _ ((hSm _).2 ((sec_inn hD).2 h)) (hS.same x).1, one_mul, hGi]
      · exact mul_nonneg (hdeg0 _) (sq_nonneg _)
    refine (add_le_add h1 h2).trans ?_
    rw [← sum_union]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
        mul_nonneg (hdeg0 _) (sq_nonneg _)
    · rw [Finset.disjoint_left]
      intro p h h'
      obtain ⟨x, -, rfl⟩ := mem_image.1 h
      obtain ⟨y, -, h3⟩ := mem_image.1 h'
      exact hS.inn_ne_out _ _ h3
  -- right side
  have hR : energy (restrictTo W S) G = ∑ x, ∑ y, (if lev x = i ∧ ptype o (out x) = t then
      passM inn out W x y * (g x - g' y) ^ 2 else 0) := by
    unfold energy
    rw [sum_links hS (f := fun e => restrictTo W S e * sqDiff G e)]
    · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [restrictTo_mk, sqDiff_mk, hGo, hGi]
      by_cases h : lev x = i ∧ ptype o (out x) = t
      · have hx : out x ∈ S := (hSm _).2 ((sec_out hD).2 h)
        rw [if_pos h]
        by_cases hy : inn y ∈ S
        · rw [if_pos ⟨hx, hy⟩]; rfl
        · rw [if_neg fun h' => hy h'.2]
          have : W s(out x, inn y) = 0 := by
            by_contra h0
            exact hy ((hSm _).2 (sec_supp hD h0 ((hSm _).1 hx)))
          show _ = W s(out x, inn y) * _
          rw [this]
      · rw [if_neg h, if_neg fun h' => h ((sec_out hD).1 ((hSm _).1 h'.1)), zero_mul]
    · intro e he
      have h1 := left_ne_zero_of_mul he
      induction e using Sym2.ind with
      | h p q =>
        rw [restrictTo_mk] at h1
        have h2 : W s(p, q) ≠ 0 := fun h => h1 (by rw [h, ite_self])
        obtain ⟨-, x, y, -, h3⟩ := hD.supp p q h2
        exact ⟨x, y, h3⟩
  refine (mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans ?_
  rw [← hR]
  exact hm

/-- The gaps of all the sectors together. -/
lemma all_gaps [NeZero k] (g g' : ι → ℝ) : ∃ m m' : ZMod k → Bool × Bool → ℝ, (n : ℝ) ^ (-B) *
    (∑ x, (g x - m (lev x) (ptype o (out x))) ^ 2 +
      ∑ y, (g' y - m' (lev y) (ptype o (inn y))) ^ 2) ≤
    ∑ x, ∑ y, passM inn out W x y * (g x - g' y) ^ 2 := by
  choose m hm using fun i t => sector_gap hD i t g g'
  refine ⟨m, fun i t => m (i - 1) (t.1, !t.2), ?_⟩
  have h := sum_le_sum fun (p : ZMod k × (Bool × Bool)) (_ : p ∈ univ) => hm p.1 p.2
  rw [← mul_sum, sum_add_distrib] at h
  have e1 : ∑ p : ZMod k × (Bool × Bool), ∑ x, (if lev x = p.1 ∧ ptype o (out x) = p.2 then
      (g x - m p.1 p.2) ^ 2 else 0) = ∑ x, (g x - m (lev x) (ptype o (out x))) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (lev x, ptype o (out x)), if_pos ⟨rfl, rfl⟩]
    · intro p _ hp
      exact if_neg fun h => hp (Prod.ext h.1.symm h.2.symm)
    · exact fun h => absurd (mem_univ _) h
  have e2 : ∑ p : ZMod k × (Bool × Bool), ∑ y, (if lev y = p.1 + 1 ∧ ptype o (inn y) = (p.2.1, !p.2.2) then
      (g' y - m p.1 p.2) ^ 2 else 0) =
      ∑ y, (g' y - m (lev y - 1) ((ptype o (inn y)).1, !(ptype o (inn y)).2)) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (lev y - 1, ((ptype o (inn y)).1, !(ptype o (inn y)).2)), if_pos ⟨by ring, by simp⟩]
    · intro p _ hp
      refine if_neg fun h => hp ?_
      obtain ⟨i, j, e⟩ := p
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      rw [h1, h2]; simp
    · exact fun h => absurd (mem_univ _) h
  have e3 : ∑ p : ZMod k × (Bool × Bool), ∑ x, ∑ y, (if lev x = p.1 ∧ ptype o (out x) = p.2 then
      passM inn out W x y * (g x - g' y) ^ 2 else 0) =
      ∑ x, ∑ y, passM inn out W x y * (g x - g' y) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (lev x, ptype o (out x)), if_pos ⟨rfl, rfl⟩]
    · intro p _ hp
      exact if_neg fun h => hp (Prod.ext h.1.symm h.2.symm)
    · exact fun h => absurd (mem_univ _) h
  rw [e1, e2, e3] at h
  exact h

/-! ## From the types to the parities -/

/-- **The reduction to two classes**, with an explicit constant and the sum over all levels: a vector close to a
function of
the exit type and to a function of the entry type is close to a function of the entry parity and to a function
of the exit parity. -/
lemma two_classes [NeZero k] (hn : 1 ≤ n) (v : ι → ℝ) (m m' : ZMod k → Bool × Bool → ℝ) :
    ∃ μ μ' : ZMod k → Bool → ℝ,
      ∑ x, (v x - μ (lev x) (ptype o (inn x)).2) ^ 2 + ∑ x, (v x - μ' (lev x) (ptype o (out x)).2) ^ 2 ≤
        54 * k * (n : ℝ) ^ C * (∑ x, (v x - m (lev x) (ptype o (out x))) ^ 2 +
          ∑ x, (v x - m' (lev x) (ptype o (inn x))) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hD.l_low
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hC0 : 0 < (n : ℝ) ^ C := Real.rpow_pos_of_pos hn0 _
  set D₁ := ∑ x, (v x - m (lev x) (ptype o (out x))) ^ 2 with hD₁
  set D₂ := ∑ x, (v x - m' (lev x) (ptype o (inn x))) ^ 2 with hD₂
  have hD₁0 : 0 ≤ D₁ := sum_nonneg fun x _ => sq_nonneg _
  have hD₂0 : 0 ≤ D₂ := sum_nonneg fun x _ => sq_nonneg _
  have hC1 : 1 ≤ (n : ℝ) ^ C := by
    -- the number of pieces of one cell is at most `l`
    have h1 := hD.count_type 0 false false false fun _ => ⟨rfl, rfl⟩
    have h2 : ((univ.filter fun x => lev x = 0 ∧ ptype o (inn x) = (false, false) ∧
        ptype o (out x) = (false, !false)).card : ℝ) ≤ l := by
      have h3 : (univ.filter fun x => lev x = 0 ∧ ptype o (inn x) = (false, false) ∧
          ptype o (out x) = (false, !false)).card ≤ l := by
        rw [← hD.count_inn 0 false]
        refine card_le_card fun x hx => ?_
        obtain ⟨-, h4, h5, -⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ x, h4, by rw [h5]⟩
      exact_mod_cast h3
    have h4 : (l : ℝ) * (n : ℝ) ^ (-C) ≤ l * 1 := by linarith
    have h5 := le_of_mul_le_mul_left h4 hl
    rw [Real.rpow_neg hn0.le] at h5
    exact (inv_le_one₀ hC0).1 h5
  -- comparison of the two values on a cell
  have key : ∀ (i : ZMod k) (j j' e : Bool), (o = none → j = false ∧ j' = false) →
      (m' i (j, e) - m i (j', !e)) ^ 2 ≤ 2 * (n : ℝ) ^ C * (D₁ + D₂) / l := by
    intro i j j' e hj
    set c := univ.filter fun x => lev x = i ∧ ptype o (inn x) = (j, e) ∧ ptype o (out x) = (j', !e) with hc
    have h1 : (l : ℝ) * (n : ℝ) ^ (-C) ≤ c.card := hD.count_type i e j j' hj
    have h2 : (c.card : ℝ) * (m' i (j, e) - m i (j', !e)) ^ 2 ≤ 2 * (D₁ + D₂) := by
      calc (c.card : ℝ) * (m' i (j, e) - m i (j', !e)) ^ 2 = ∑ _x ∈ c, (m' i (j, e) - m i (j', !e)) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ c, (2 * (v x - m (lev x) (ptype o (out x))) ^ 2 +
              2 * (v x - m' (lev x) (ptype o (inn x))) ^ 2) := by
            refine sum_le_sum fun x hx => ?_
            obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 hx
            rw [h3, h4, h5]
            nlinarith [sq_nonneg ((v x - m i (j', !e)) + (v x - m' i (j, e)))]
        _ ≤ ∑ x, (2 * (v x - m (lev x) (ptype o (out x))) ^ 2 +
              2 * (v x - m' (lev x) (ptype o (inn x))) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by positivity
        _ = 2 * (D₁ + D₂) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    rw [le_div_iff₀ hl]
    have h3 : (l : ℝ) ≤ (n : ℝ) ^ C * c.card := by
      calc (l : ℝ) = (n : ℝ) ^ C * (l * (n : ℝ) ^ (-C)) := by
            rw [Real.rpow_neg hn0.le]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC0.le
    calc (m' i (j, e) - m i (j', !e)) ^ 2 * l ≤ (m' i (j, e) - m i (j', !e)) ^ 2 * ((n : ℝ) ^ C * c.card) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (n : ℝ) ^ C * (c.card * (m' i (j, e) - m i (j', !e)) ^ 2) := by ring
      _ ≤ (n : ℝ) ^ C * (2 * (D₁ + D₂)) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = _ := by ring
  set K := 2 * (n : ℝ) ^ C * (D₁ + D₂) / l with hK
  have hreg : ∀ p : Place n, o = none → (ptype o p).1 = false := fun p h => by subst h; rfl
  have hcard : (Fintype.card ι : ℝ) = 2 * k * l := by
    exact_mod_cast card_pieces (Nat.pos_of_ne_zero (NeZero.ne k)) hD
  have hsum : ∀ (f : ι → ℝ) (D : ℝ), ∑ x, f x ^ 2 = D → ∀ g : ι → ℝ, (∀ x, g x ^ 2 ≤ 3 * f x ^ 2 + 6 * K) →
      ∑ x, g x ^ 2 ≤ 3 * D + 24 * k * (n : ℝ) ^ C * (D₁ + D₂) := by
    intro f D hf g hg
    calc ∑ x, g x ^ 2 ≤ ∑ x, (3 * f x ^ 2 + 6 * K) := sum_le_sum fun x _ => hg x
      _ = 3 * D + Fintype.card ι * (6 * K) := by
          rw [sum_add_distrib, ← mul_sum, hf, sum_const, card_univ, nsmul_eq_mul]
      _ = 3 * D + 24 * k * (n : ℝ) ^ C * (D₁ + D₂) := by
          rw [hcard, hK]; field_simp; ring
  refine ⟨fun i e => m' i (false, e), fun i e => m i (false, e), ?_⟩
  have a1 := hsum (fun x => v x - m' (lev x) (ptype o (inn x))) D₂ rfl
    (fun x => v x - m' (lev x) (false, (ptype o (inn x)).2)) fun x => by
      have h1 := key (lev x) (ptype o (inn x)).1 false (ptype o (inn x)).2 fun h => ⟨hreg _ h, rfl⟩
      have h2 := key (lev x) false false (ptype o (inn x)).2 fun h => ⟨rfl, rfl⟩
      rw [Prod.mk.eta] at h1
      set p := m' (lev x) (ptype o (inn x))
      set q := m (lev x) (false, !(ptype o (inn x)).2)
      set r := m' (lev x) (false, (ptype o (inn x)).2)
      nlinarith [sq_nonneg ((v x - p) - (p - q)), sq_nonneg ((v x - p) + (r - q)),
        sq_nonneg ((p - q) + (r - q))]
  have a2 := hsum (fun x => v x - m (lev x) (ptype o (out x))) D₁ rfl
    (fun x => v x - m (lev x) (false, (ptype o (out x)).2)) fun x => by
      have h1 := key (lev x) false (ptype o (out x)).1 (!(ptype o (out x)).2) fun h => ⟨rfl, hreg _ h⟩
      have h2 := key (lev x) false false (!(ptype o (out x)).2) fun h => ⟨rfl, rfl⟩
      rw [Bool.not_not] at h1 h2
      rw [Prod.mk.eta] at h1
      set p := m (lev x) (ptype o (out x))
      set q := m' (lev x) (false, !(ptype o (out x)).2)
      set r := m (lev x) (false, (ptype o (out x)).2)
      nlinarith [sq_nonneg ((v x - p) + (q - p)), sq_nonneg ((v x - p) - (q - r)),
        sq_nonneg ((q - p) + (q - r))]
  have h3 : D₁ + D₂ ≤ k * (n : ℝ) ^ C * (D₁ + D₂) :=
    le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hk1 hC1)
  simp only at a1 a2 ⊢
  nlinarith

/-- **The loss along two steps** for the walk: loss of squared norm along two steps, in terms of the middle vector. -/
theorem loss_two [NeZero k] (hn : 54 * k ≤ n) (hn1 : 1 ≤ n) (v : ι → ℝ) : ∃ μ μ' : ZMod k → Bool → ℝ,
    (n : ℝ) ^ (-(B + C + 2)) *
      (∑ x, (push (passM inn out W) v x - μ (lev x) (ptype o (inn x)).2) ^ 2 +
        ∑ x, (push (passM inn out W) v x - μ' (lev x) (ptype o (out x)).2) ^ 2) ≤
      ∑ x, v x ^ 2 - ∑ x, push (passM inn out W) (push (passM inn out W) v) x ^ 2 := by
  set A := passM inn out W with hA
  set w := push A v with hw
  obtain ⟨m₁, m', h1⟩ := all_gaps hD v w
  obtain ⟨m, m₂, h2⟩ := all_gaps hD w (push A w)
  rw [← hA, hw, loss_id (pass_row hD) (pass_col hD), ← hw] at h1
  rw [← hA, loss_id (pass_row hD) (pass_col hD)] at h2
  obtain ⟨μ, μ', h3⟩ := two_classes hD hn1 w m m'
  refine ⟨μ, μ', (loss_num hn hn1 h3 h1 h2 (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq (by ring))⟩

/-- **The loss along two steps** for the reversed walk. -/
theorem loss_two_rev [NeZero k] (hn : 54 * k ≤ n) (hn1 : 1 ≤ n) (v : ι → ℝ) : ∃ μ μ' : ZMod k → Bool → ℝ,
    (n : ℝ) ^ (-(B + C + 2)) *
      (∑ x, (push (fun x y => passM inn out W y x) v x - μ (lev x) (ptype o (inn x)).2) ^ 2 +
        ∑ x, (push (fun x y => passM inn out W y x) v x - μ' (lev x) (ptype o (out x)).2) ^ 2) ≤
      ∑ x, v x ^ 2 - ∑ x, push (fun x y => passM inn out W y x)
        (push (fun x y => passM inn out W y x) v) x ^ 2 := by
  set A : ι → ι → ℝ := fun x y => passM inn out W y x with hA
  set w := push A v with hw
  -- the energy, with the two sums exchanged
  have hloss : ∀ u : ι → ℝ, ∑ x, ∑ y, passM inn out W x y * (push A u x - u y) ^ 2 =
      ∑ x, u x ^ 2 - ∑ y, push A u y ^ 2 := by
    intro u
    rw [← loss_id (A := A) (fun x => pass_col hD x) (fun y => pass_row hD y) u, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [hA]; ring
  obtain ⟨m, m₂, h1⟩ := all_gaps hD (push A v) v
  obtain ⟨m₁, m', h2⟩ := all_gaps hD (push A w) w
  rw [hloss, ← hw] at h1
  rw [hloss] at h2
  obtain ⟨μ, μ', h3⟩ := two_classes hD hn1 w m m'
  rw [add_comm (∑ x, (w x - m (lev x) (ptype o (out x))) ^ 2)] at h3
  rw [add_comm] at h1 h2
  refine ⟨μ, μ', (loss_num hn hn1 h3 h1 h2 (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq (by ring))⟩

end Level

end Combined.Mix
