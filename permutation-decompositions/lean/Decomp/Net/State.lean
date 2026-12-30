module

public import Decomp.Mask.Transfer
public import Decomp.Extract.HostCycle

@[expose] public section

/-!
# Reserved edges between two stages

* `Thinned Y p C R`: the relation `R` (the edges which are already reserved) has degrees at most `C`, and energy at most `C p` on the slow functions.
* `sector_loss`: a sector remains a sector after a perturbation by constant factors.
* `free_sector`: in every restriction there is a sector which avoids the reserved edges. The loss does not accumulate: one always starts from the
  sector of the restriction theorem.
* `thinned_add`: a thin matching of such a sector can be reserved; the constant increases by an amount independent of `C`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Filter Topology ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract
open Realization.Slicing hiding ind

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- **The state of a transition**: the reserved edges. -/
structure Thinned (Y : α → β → ℝ) (p C : ℝ) (R : α → β → Prop) : Prop where
  row : ∀ x, ∑ y, ones R x y ≤ C
  col : ∀ y, ∑ x, ones R x y ≤ C
  slow : ∀ g ∈ slowSpace (placeWalk Y) (p / 4), En (ones R) g ≤ C * p * En Y g

/-- Perturbation of a sector by constant factors. -/
lemma sector_loss {Z Z' : α → β → ℝ} {a' B' : ℝ} (h : IsSector a B D F nn n Z) (hn : 2 ≤ n) (h1 : 2 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a'))
    (h2 : 2 * (n : ℝ) ^ (-B') ≤ (n : ℝ) ^ (-B)) (Z0 : ∀ x y, 0 ≤ Z' x y) (hi : ∀ x y, Z' x y ≤ 2 * Z x y) (lo : ∀ x y, Z' x y ≠ 0 → Z x y ≤ 2 * Z' x y)
    (hr : ∀ x, ∑ y, Z' x y = 1) (hc : ∀ y, ∑ x, Z' x y = 1) (en : ∀ f, En Z f ≤ 2 * En Z' f) : IsSector a' B' D (F + 1) nn n Z' := by
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pp := fun x : ℝ => rpow_pos n1 x
  refine ⟨⟨⟨Z0, hr, hc⟩, fun f => ?_, h.size, fun C hC S T hS hT => ?_⟩, fun x y hxy => ?_⟩
  · obtain ⟨m, hm⟩ := h.gap f
    refine ⟨m, ?_⟩
    have T0 : 0 ≤ ∑ x, (f x - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right h2 T0
    linarith [en f]
  · have a2 := localNorm_dom (V := Z') (V₂ := fun _ _ => 0) (b₂ := 0) (c := 2) (h.dispersion C hC S T hS hT) (fun f k => by simp) (pp _).le le_rfl zero_le_two
      Z0 fun x y => by rw [add_zero]; exact hi x y
    intro f k
    refine (a2 f k).trans ?_
    have := pow_le_pow_left₀ (by have := pp (-a); linarith) (by linarith : 2 * ((n : ℝ) ^ (-a) + 0) ≤ (n : ℝ) ^ (-a')) 2
    gcongr
  · have a1 := lo x y hxy
    have ne : Z x y ≠ 0 := fun c => hxy (le_antisymm (by have := hi x y; rwa [c, mul_zero] at this) (Z0 x y))
    have a2 := h.floor _ _ ne
    rw [neg_add, ← rpow_mul_rpow n1, Real.rpow_neg_one]
    have a3 : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos r2
    have a4 := mul_le_mul a2 a3 (inv_nonneg.2 (by linarith)) ((pp _).le.trans a2)
    linarith

/-- The energy of a matrix which vanishes outside of `S`, on the active places. -/
lemma En_sub {S : Finset (α ⊕ β)} {Z : α → β → ℝ} (off : ∀ x y, ¬(.inl x ∈ S ∧ .inr y ∈ S) → Z x y = 0) (f : α ⊕ β → ℝ) :
    En (fun (x : Rows S) (y : Cols S) => Z x y) (fun z => f (z.map Subtype.val Subtype.val)) = En Z f := by
  unfold En
  rw [← sum_rows (S := S) (fun x => ∑ y, Z x y * (f (.inl x) - f (.inr y)) ^ 2) fun x h => sum_eq_zero fun y _ => by
    rw [off x y fun c => h c.1, zero_mul]]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_cols (S := S) (fun y => Z x y * (f (.inl x) - f (.inr y)) ^ 2) fun y h => by rw [off _ y fun c => h c.2, zero_mul]]
  rfl

/-- Every function on the active places is a restriction. -/
lemma exists_ext {S : Finset (α ⊕ β)} (f : Rows S ⊕ Cols S → ℝ) : ∃ f' : α ⊕ β → ℝ, f = fun z => f' (z.map Subtype.val Subtype.val) := by
  classical
  refine ⟨Sum.elim (fun x => if h : (.inl x : α ⊕ β) ∈ S then f (.inl ⟨x, h⟩) else 0) (fun y => if h : (.inr y : α ⊕ β) ∈ S then f (.inr ⟨y, h⟩) else 0), ?_⟩
  funext z
  rcases z with x | y
  · simp only [Sum.map_inl, Sum.elim_inl, dif_pos x.2]
  · simp only [Sum.map_inr, Sum.elim_inr, dif_pos y.2]

/-- The numerical conditions on `n`, for a bound `Cm` of the constants. -/
structure Large (a B Cm : ℝ) (nn : ℕ → ℕ) (n : ℕ) : Prop where
  two : 2 ≤ n
  nn0 : nn 0 ≤ n
  small : 512 * Cm * (n : ℝ) ^ (-a / 2) ≤ (n : ℝ) ^ (-a / 10)
  half : (n : ℝ) ^ (-a / 10) ≤ 1 / 16
  twice : 2 * (n : ℝ) ^ (-a / 10) ≤ (n : ℝ) ^ (-a / 20)
  disp : 2 * (n : ℝ) ^ (-(a / 2)) ≤ (n : ℝ) ^ (-(a / 3))
  gap : 2 * (n : ℝ) ^ (-(B + a / 50)) ≤ (n : ℝ) ^ (-(B + a / 100))
  sq : ∀ p : ℝ, (n : ℝ) ^ (-a / 1000) ≤ p → (n : ℝ) ^ (-a / 3) ≤ p ^ 2

lemma exists_large (a B Cm : ℝ) (ha : 0 < a) (nn : ℕ → ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Large a B Cm nn n := by
  obtain ⟨n₁, h₁⟩ := ev_small ha
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 2 (nn 0))).and ((ev_pow (512 * Cm) (show -a / 2 < -a / 10 by linarith)).and
    ((ev_pow 16 (show -a / 10 < 0 by linarith)).and ((ev_pow 2 (show -a / 10 < -a / 20 by linarith)).and
      ((ev_pow 2 (show -(a / 2) < -(a / 3) by linarith)).and (ev_pow 2 (show -(B + a / 50) < -(B + a / 100) by linarith)))))))
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h₂ n ((le_max_right _ _).trans hn)
  rw [Real.rpow_zero] at g3
  exact ⟨(le_max_left _ _).trans g1, (le_max_right _ _).trans g1, g2, by linarith, g4, g5, g6, h₁ n ((le_max_left _ _).trans hn)⟩

/-- **The free sector.** -/
theorem free_sector {p p₀ C Cm : ℝ} {S : Finset (α ⊕ β)} {R : α → β → Prop} (hY : IsSector a B D F nn n Y) (ha : 0 < a) (L : Large a B Cm nn n)
    (H : Restricted a B D F nn n Y p₀ p S) (hp : (n : ℝ) ^ (-a / 1000) ≤ p) (hpp : p ≤ p₀) (hS : Fintype.card (Rows S) = Fintype.card (Cols S))
    (hR : Thinned Y p C R) (C0 : 0 ≤ C) (hC : C ≤ Cm) :
    ∃ Z : α → β → ℝ, (∀ x y, R x y → Z x y = 0) ∧ (∀ x y, Z x y = 0 ∨ |Z x y - cut Y S x y / p₀| ≤ (n : ℝ) ^ (-a / 20) * (cut Y S x y / p₀)) ∧
      (∀ x y, |Z x y - cut Y S x y / p₀| ≤ cut Y S x y / p₀) ∧
      IsSector (a / 3) (B + a / 50) D (F + 2) nn n fun (x : Rows S) (y : Cols S) => Z x y := by
  classical
  have n1 : 1 ≤ n := by have := L.two; omega
  have r0 : (0 : ℝ) < n := by exact_mod_cast n1
  have pp := fun x : ℝ => rpow_pos n1 x
  have p0 : 0 < p₀ := (pp _).trans_le (hp.trans hpp)
  obtain ⟨Z, hZ, hsec⟩ := H.sector hS
  have Y0 := hY.bisto.nonneg
  have c0 : ∀ x y, 0 ≤ cut Y S x y / p₀ := fun x y => div_nonneg (cut_nonneg Y0 S x y) p0.le
  set t := (n : ℝ) ^ (-a / 10) with ht
  have t0 : 0 < t := pp _
  have t1 : t ≤ 1 / 16 := L.half
  have hZ' : ∀ x y, |Z x y - cut Y S x y / p₀| ≤ 1 / 2 * (cut Y S x y / p₀) := fun x y =>
    (hZ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (c0 x y))
  have Zhi : ∀ x y, Z x y ≤ 2 * (cut Y S x y / p₀) := fun x y => by linarith [(abs_le.1 (hZ' x y)).2, c0 x y]
  have Z0 : ∀ x y, 0 ≤ Z x y := fun x y => by linarith [(abs_le.1 (hZ' x y)).1, c0 x y]
  -- the largest entry
  set b := 2 * (n : ℝ) ^ (-a / 2) with hb
  have b0 : 0 < b := by have := pp (-a / 2); positivity
  have Zb : ∀ x y, Z x y ≤ b := fun x y => by
    have h1 : cut Y S x y ≤ (n : ℝ) ^ (-a) := (cut_le Y0 S x y).trans (hY.toIsWeakSector.entry_le n1 L.nn0 x y)
    have h2 : (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a / 2) * p₀ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.trans hpp) (pp _).le)
      rw [rpow_mul_rpow n1]; exact rpow_mono n1 (by linarith)
    have h3 : cut Y S x y / p₀ ≤ (n : ℝ) ^ (-a / 2) := by rw [div_le_iff₀ p0]; exact h1.trans h2
    linarith [Zhi x y]
  have cb : 256 * C * b ≤ t := by
    have h1 : 512 * C * (n : ℝ) ^ (-a / 2) ≤ 512 * Cm * (n : ℝ) ^ (-a / 2) := mul_le_mul_of_nonneg_right (by linarith) (pp _).le
    have := L.small
    rw [hb]; linarith
  set M : α → β → ℝ := cut (ones R) S with hM
  have M01 : ∀ x y, M x y = 0 ∨ M x y = 1 := fun x y => by
    unfold M cut ones; split_ifs <;> simp
  have thin : ∀ f, En M f ≤ 32 * C / p₀ * En (cut Y S) f := transfer_from_slow hY H hpp (ones_nonneg R) C0 hR.row hR.col hR.slow
  obtain ⟨Z', z1, z2, z3, z4⟩ := delete_thin hY.bisto p0 hZ' M01 C0 b0.le thin Zb (by linarith)
  set ε := 128 * C * b with hε
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : 2 * ε ≤ t := by rw [hε]; linarith
  have offc : ∀ x y, ¬(.inl x ∈ S ∧ .inr y ∈ S) → Z x y = 0 := fun x y h => by
    have e : cut Y S x y = 0 := if_neg h
    have h1 := Zhi x y
    rw [e] at h1
    exact le_antisymm (by simpa using h1) (Z0 x y)
  have dich : ∀ x y, Z' x y = 0 ∨ |Z' x y - Z x y| ≤ ε * Z x y := fun x y => (M01 x y).elim (fun h => .inr (z2 x y h)) fun h => .inl (z1 x y h)
  have Z'0 : ∀ x y, 0 ≤ Z' x y := fun x y => by
    rcases dich x y with h | h
    · rw [h]
    · have := (abs_le.1 h).1
      have := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) (Z0 x y)
      linarith
  have Z'2 : ∀ x y, Z' x y ≤ 2 * Z x y := fun x y => by
    rcases dich x y with h | h
    · rw [h]; linarith [Z0 x y]
    · have := (abs_le.1 h).2
      have := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) (Z0 x y)
      linarith
  have off' : ∀ x y, ¬(.inl x ∈ S ∧ .inr y ∈ S) → Z' x y = 0 := fun x y h => le_antisymm (by have := Z'2 x y; rwa [offc x y h, mul_zero] at this) (Z'0 x y)
  have close : ∀ x y, Z' x y = 0 ∨ |Z' x y - cut Y S x y / p₀| ≤ (n : ℝ) ^ (-a / 20) * (cut Y S x y / p₀) := fun x y => by
    refine (dich x y).imp id fun h => ?_
    have h1 := hZ x y
    have h2 : |Z' x y - cut Y S x y / p₀| ≤ |Z' x y - Z x y| + |Z x y - cut Y S x y / p₀| := abs_sub_le _ _ _
    have h3 : ε * Z x y ≤ ε * (2 * (cut Y S x y / p₀)) := mul_le_mul_of_nonneg_left (Zhi x y) ε0
    have h4 : (2 * ε + t) * (cut Y S x y / p₀) ≤ (n : ℝ) ^ (-a / 20) * (cut Y S x y / p₀) :=
      mul_le_mul_of_nonneg_right (by linarith [L.twice]) (c0 x y)
    linarith
  have tw : (n : ℝ) ^ (-a / 20) ≤ 1 := by
    rw [show (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) by rw [Real.rpow_zero]]; exact rpow_mono n1 (by linarith)
  refine ⟨Z', fun x y h => ?_, close, fun x y => ?_, ?_⟩
  · by_cases c : .inl x ∈ S ∧ .inr y ∈ S
    · exact z1 x y (by rw [hM]; unfold cut; rw [if_pos c, ones_of h])
    · exact off' x y c
  · rcases close x y with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg (c0 x y)]
    · exact h.trans (mul_le_of_le_one_left (c0 x y) tw)
  · have en : ∀ f, En Z f ≤ 2 * En Z' f := by
      intro f
      have h1 : En Z f ≤ En (fun x y => b * M x y) f + En (fun x y => 4 / 3 * Z' x y) f := by
        have e : ∀ A A' : α → β → ℝ, En A f + En A' f = En (fun x y => A x y + A' x y) f := fun A A' => by simp only [En, add_mul, sum_add_distrib]
        rw [e]
        refine En_mono (fun x y => ?_) f
        rcases M01 x y with h | h
        · rw [h, mul_zero, zero_add]
          have h1 := (abs_le.1 (z2 x y h)).1
          have := mul_le_mul_of_nonneg_right (show ε ≤ 1 / 4 by linarith) (Z0 x y)
          linarith
        · rw [h, mul_one]; linarith [Zb x y, Z'0 x y]
      rw [En_smul, En_smul] at h1
      have h2 : 1 / (2 * p₀) * En (cut Y S) f ≤ En Z f := by
        rw [← En_smul]
        refine En_mono (fun x y => ?_) f
        have := (abs_le.1 (hZ' x y)).1
        refine le_trans (le_of_eq ?_) (by linarith : 1 / 2 * (cut Y S x y / p₀) ≤ Z x y)
        field_simp
      have h3 : b * En M f ≤ 1 / 4 * En Z f := by
        calc b * En M f ≤ b * (32 * C / p₀ * En (cut Y S) f) := mul_le_mul_of_nonneg_left (thin f) b0.le
          _ = 64 * C * b * (1 / (2 * p₀) * En (cut Y S) f) := by field_simp; ring
          _ ≤ 64 * C * b * En Z f := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (En_nonneg Z0 f)
      have := En_nonneg Z'0 f
      linarith
    have key := sector_loss (Z' := fun (x : Rows S) (y : Cols S) => Z' x y) (a' := a / 3) (B' := B + a / 50) hsec L.two L.disp L.gap (fun x y => Z'0 _ _) (fun x y => Z'2 _ _)
      (fun x y h => ?_) (fun x => ?_) (fun y => ?_) fun f => ?_
    · rwa [show F + 1 + 1 = F + 2 by ring] at key
    · rcases dich x y with h' | h'
      · exact absurd h' h
      · have := (abs_le.1 h').1
        have := mul_le_mul_of_nonneg_right (show ε ≤ 1 / 4 by linarith) (Z0 x y)
        linarith [Z0 x y]
    · rw [sum_cols (S := S) (fun y => Z' x y) fun y h => off' _ _ fun c => h c.2, z3, ← sum_cols (S := S) (fun y => Z x y) fun y h => offc _ _ fun c => h c.2]
      exact hsec.bisto.row x
    · rw [sum_rows (S := S) (fun x => Z' x y) fun x h => off' _ _ fun c => h c.1, z4, ← sum_rows (S := S) (fun x => Z x y) fun x h => offc _ _ fun c => h c.1]
      exact hsec.bisto.col y
    · obtain ⟨f', rfl⟩ := exists_ext f
      rw [En_sub offc, En_sub off']
      exact en f'

/-- The state depends monotonically on the relation and on the constant. -/
lemma Thinned.mono {p C C' : ℝ} {R R' : α → β → Prop} (h : Thinned Y p C R) (hR : ∀ x y, R' x y → R x y) (hC : C ≤ C') (hp : 0 ≤ p) (hY : ∀ x y, 0 ≤ Y x y) :
    Thinned Y p C' R' := by
  have le : ∀ x y, ones R' x y ≤ ones R x y := fun x y => by
    by_cases c : R' x y
    · rw [ones_of c, ones_of (hR x y c)]
    · rw [ones_not c]; exact ones_nonneg R x y
  exact ⟨fun x => (sum_le_sum fun y _ => le x y).trans ((h.row x).trans hC), fun y => (sum_le_sum fun x _ => le x y).trans ((h.col y).trans hC),
    fun g hg => (En_mono le g).trans ((h.slow g hg).trans (by have := En_nonneg hY g; gcongr))⟩

lemma ones_or (R R' : α → β → Prop) (x : α) (y : β) : ones (fun x y => R x y ∨ R' x y) x y ≤ ones R x y + ones R' x y := by
  have h1 := ones_nonneg R x y
  have h2 := ones_nonneg R' x y
  by_cases c : R x y
  · rw [ones_of (A := fun x y => R x y ∨ R' x y) (.inl c), ones_of c]; linarith
  by_cases c' : R' x y
  · rw [ones_of (A := fun x y => R x y ∨ R' x y) (.inr c'), ones_of c']; linarith
  · rw [ones_not (A := fun x y => R x y ∨ R' x y) (by tauto)]; linarith

lemma Thinned.union {p C C' : ℝ} {R R' : α → β → Prop} (h : Thinned Y p C R) (h' : Thinned Y p C' R') : Thinned Y p (C + C') fun x y => R x y ∨ R' x y := by
  refine ⟨fun x => ?_, fun y => ?_, fun g hg => ?_⟩
  · refine (sum_le_sum fun y _ => ones_or R R' x y).trans ?_
    rw [sum_add_distrib]; exact add_le_add (h.row x) (h'.row x)
  · refine (sum_le_sum fun x _ => ones_or R R' x y).trans ?_
    rw [sum_add_distrib]; exact add_le_add (h.col y) (h'.col y)
  · refine (En_mono (ones_or R R') g).trans ?_
    have e : En (fun x y => ones R x y + ones R' x y) g = En (ones R) g + En (ones R') g := by simp only [En, add_mul, sum_add_distrib]
    rw [e]; linarith [h.slow g hg, h'.slow g hg]

/-- A relation which contains at most one entry in each row and column. -/
def Partial (R : α → β → Prop) : Prop := (∀ x y y', R x y → R x y' → y = y') ∧ ∀ x x' y, R x y → R x' y → x = x'

/-- **A thin matching of the free sector** defines a state whose constant does not depend on the previous edges. -/
lemma thinned_of_thin {p p₀ C₁ N Cm : ℝ} {S : Finset (α ⊕ β)} (hY : IsSector a B D F nn n Y) (L : Large a B Cm nn n)
    (H : Restricted a B D F nn n Y p₀ p S) (hp : (n : ℝ) ^ (-a / 1000) ≤ p) (hpp : p ≤ p₀) (hN : p₀ ≤ N * p) (C0 : 0 ≤ C₁)
    {Z : α → β → ℝ} (hZ : ∀ x y, |Z x y - cut Y S x y / p₀| ≤ cut Y S x y / p₀) {R : α → β → Prop} (h1 : Partial R)
    (hR : ∀ f, En (ones R) f ≤ C₁ * En Z f) : Thinned Y p (max 1 (4 * C₁ * N)) R := by
  classical
  have n1 : 1 ≤ n := by have := L.two; omega
  have p1 : 0 < p := (rpow_pos n1 _).trans_le hp
  refine ⟨fun x => ?_, fun y => ?_, fun g hg => ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    unfold ones
    rw [sum_boole]
    exact_mod_cast card_le_one.2 fun y hy y' hy' => h1.1 x y y' (mem_filter.1 hy).2 (mem_filter.1 hy').2
  · refine le_trans ?_ (le_max_left _ _)
    unfold ones
    rw [sum_boole]
    exact_mod_cast card_le_one.2 fun x hx x' hx' => h1.2 x x' y (mem_filter.1 hx).2 (mem_filter.1 hx').2
  · have h2 := transfer_to_slow hY H (p1.trans_le hpp) (L.sq _ (hp.trans hpp)) hZ C0 hR g hg
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg hY.bisto.nonneg g))
    calc 4 * C₁ * p₀ ≤ 4 * C₁ * (N * p) := mul_le_mul_of_nonneg_left hN (by linarith)
      _ = 4 * C₁ * N * p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) p1.le

end

end Decomp.Net
