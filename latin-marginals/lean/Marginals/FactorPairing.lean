module

public import Marginals.Averaging

@[expose] public section

/-!
# Alternating sums over two-coloured quadrilaterals

Functions on (edge, colour) are written as functions `l x y c` on ordered pairs of vertices,
symmetric and zero for `x = y`.
-/

namespace Marginals
open Finset

variable {V D : Type*}

/-- The change of `l` when the colours `c`, `c'` are exchanged on the quadrilateral `a b x y`. -/
def quad (l : V → V → D → ℝ) (a b x y : V) (c c' : D) : ℝ :=
  (l a b c + l x y c - l b x c - l y a c) - (l a b c' + l x y c' - l b x c' - l y a c')

/-- Four distinct points. -/
def Distinct4 (a b x y : V) : Prop := a ≠ b ∧ (x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) ∧ x ≠ y

instance [DecidableEq V] (a b x y : V) : Decidable (Distinct4 a b x y) := by
  unfold Distinct4; infer_instance

variable [Fintype V] [Fintype D] [DecidableEq V]

/-- The total variation of `l` over all two-coloured quadrilaterals. -/
def quadSum (l : V → V → D → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ x, ∑ y, if Distinct4 a b x y then ∑ c, ∑ c', |quad l a b x y c c'| else 0

theorem sum_off_two {a b : V} (hab : a ≠ b) (f : V → ℝ) :
    ∑ x, (if x ≠ a ∧ x ≠ b then f x else 0) = ∑ x, f x - f a - f b := by
  have h : ∀ x, (if x ≠ a ∧ x ≠ b then f x else 0) =
      f x - (if x = a then f a else 0) - (if x = b then f b else 0) := by
    intro x
    by_cases h1 : x = a
    · subst h1; simp [hab]
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]

theorem sum_distinct {a b : V} (hab : a ≠ b) (h : V → V → ℝ) :
    ∑ x, ∑ y, (if Distinct4 a b x y then h x y else 0) =
      ∑ x, (∑ y, h x y - h x a - h x b - h x x)
        - (∑ y, h a y - h a a - h a b - h a a) - (∑ y, h b y - h b a - h b b - h b b) := by
  rw [← sum_off_two hab fun x => ∑ y, h x y - h x a - h x b - h x x]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · have e : ∀ y, (if Distinct4 a b x y then h x y else 0) =
        (if y ≠ a ∧ y ≠ b then h x y else 0) - (if y = x then h x x else 0) := by
      intro y
      by_cases h1 : y = x
      · subst h1; simp [Distinct4, hab, hx]
      · simp [Distinct4, hab, hx, h1, Ne.symm h1]
    simp only [e, sum_sub_distrib, sum_off_two hab, sum_ite_eq', mem_univ, if_true]
  · exact sum_eq_zero fun y _ => if_neg fun h => hx h.2.1

section pairing
variable {l G : V → V → D → ℝ}

/-- Summing the first bracket of `quad` over `x, y` gives back `l a b c`, up to a gauge. -/
theorem sum_bracket (hs : ∀ x y c, l x y c = l y x c) (h0 : ∀ x c, l x x c = 0) {a b : V}
    (hab : a ≠ b) (c : D) :
    ∑ x, ∑ y, (if Distinct4 a b x y then l a b c + l x y c - l b x c - l y a c else 0) =
      ((Fintype.card V : ℝ) - 1) * (Fintype.card V - 2) * l a b c + ∑ x, ∑ y, l x y c
        - (Fintype.card V - 1) * (∑ y, l a y c + ∑ y, l b y c) := by
  rw [sum_distinct hab]
  have e1 : ∀ x, ∑ y, l y x c = ∑ y, l x y c := fun x => sum_congr rfl fun y _ => hs _ _ _
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, e1, h0,
    ← mul_sum, hs b a c]
  ring

/-- Pairing with a function `G` whose sums at each edge and at each (vertex, colour) vanish. -/
theorem pair_quad (hs : ∀ x y c, l x y c = l y x c) (h0 : ∀ x c, l x x c = 0)
    (Gs : ∀ x y c, G x y c = G y x c) (G0 : ∀ x c, G x x c = 0)
    (Ge : ∀ x y, ∑ c, G x y c = 0) (Gv : ∀ x c, ∑ y, G x y c = 0) :
    ∑ a, ∑ b, ∑ x, ∑ y, (if Distinct4 a b x y then ∑ c, ∑ c', G a b c * quad l a b x y c c' else 0) =
      (Fintype.card D : ℝ) * ((Fintype.card V - 1) * (Fintype.card V - 2)) *
        ∑ a, ∑ b, ∑ c, G a b c * l a b c := by
  set N : ℝ := (Fintype.card V : ℝ)
  -- the bracket summed over `x, y`
  let H : V → V → D → ℝ := fun a b c => ∑ x, ∑ y,
    (if Distinct4 a b x y then l a b c + l x y c - l b x c - l y a c else 0)
  have s1 : ∀ a b, ∑ x, ∑ y,
      (if Distinct4 a b x y then ∑ c, ∑ c', G a b c * quad l a b x y c c' else 0) =
      (Fintype.card D : ℝ) * ∑ c, G a b c * H a b c := by
    intro a b
    have t1 : ∀ x y, (if Distinct4 a b x y then ∑ c, ∑ c', G a b c * quad l a b x y c c' else 0) =
        (Fintype.card D : ℝ) * ∑ c, G a b c *
          (if Distinct4 a b x y then l a b c + l x y c - l b x c - l y a c else 0) := by
      intro x y
      split_ifs with hd
      · have t2 : ∀ c, ∑ c', G a b c * quad l a b x y c c' =
            (Fintype.card D : ℝ) * (G a b c * (l a b c + l x y c - l b x c - l y a c)) -
            G a b c * ∑ c', (l a b c' + l x y c' - l b x c' - l y a c') := by
          intro c
          simp only [quad, mul_sub, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        rw [sum_congr rfl fun c _ => t2 c, sum_sub_distrib, ← sum_mul, Ge, zero_mul, sub_zero,
          ← mul_sum]
      · simp
    have t3 : ∑ x, ∑ y, ∑ c, G a b c *
          (if Distinct4 a b x y then l a b c + l x y c - l b x c - l y a c else 0) =
        ∑ c, G a b c * H a b c := by
      simp only [H, mul_sum]
      exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    rw [← t3, sum_congr rfl fun x _ => sum_congr rfl fun y _ => t1 x y]
    simp only [mul_sum]
  have s2 : ∀ a b c, G a b c * H a b c = (N - 1) * (N - 2) * (G a b c * l a b c)
      + G a b c * ∑ x, ∑ y, l x y c - (N - 1) * (G a b c * ∑ y, l a y c)
      - (N - 1) * (G a b c * ∑ y, l b y c) := by
    intro a b c
    by_cases hab : a = b
    · subst hab; simp [G0]
    · simp only [H]; rw [sum_bracket hs h0 hab]; ring
  have z1 : ∑ a, ∑ b, ∑ c, G a b c * ∑ x, ∑ y, l x y c = 0 := by
    refine sum_eq_zero fun a _ => ?_
    rw [sum_comm]
    exact sum_eq_zero fun c _ => by rw [← sum_mul, Gv, zero_mul]
  have z2 : ∑ a, ∑ b, ∑ c, G a b c * ∑ y, l a y c = 0 := by
    refine sum_eq_zero fun a _ => ?_
    rw [sum_comm]
    exact sum_eq_zero fun c _ => by rw [← sum_mul, Gv, zero_mul]
  have z3 : ∑ a, ∑ b, ∑ c, G a b c * ∑ y, l b y c = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    rw [← sum_mul, sum_congr rfl fun a _ => Gs a b c, Gv, zero_mul]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => s1 a b]
  simp only [s2, ← mul_sum, sum_add_distrib, sum_sub_distrib, z1, z2, z3]
  ring

theorem pair_le_quadSum (hs : ∀ x y c, l x y c = l y x c) (h0 : ∀ x c, l x x c = 0)
    (Gs : ∀ x y c, G x y c = G y x c) (G0 : ∀ x c, G x x c = 0)
    (Ge : ∀ x y, ∑ c, G x y c = 0) (Gv : ∀ x c, ∑ y, G x y c = 0) {ρ : ℝ}
    (hG : ∀ x y c, |G x y c| ≤ ρ) :
    (Fintype.card D : ℝ) * ((Fintype.card V - 1) * (Fintype.card V - 2)) *
        ∑ a, ∑ b, ∑ c, G a b c * l a b c ≤ ρ * quadSum l := by
  rw [← pair_quad hs h0 Gs G0 Ge Gv, quadSum]
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split_ifs
  · simp only [mul_sum]
    refine sum_le_sum fun c _ => sum_le_sum fun c' _ => ?_
    calc _ ≤ |G a b c * quad l a b x y c c'| := le_abs_self _
      _ = |G a b c| * |quad l a b x y c c'| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hG a b c) (abs_nonneg _)
  · simp

end pairing

/-! ## Averages over independent names of vertices and colours -/

section averages
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [DecidableEq D]

theorem avg_edge {l : V → V → D → ℝ} (h0 : ∀ x c, l x x c = 0) {p q : I} (hpq : p ≠ q) (z : K) :
    (Fintype.card I * (Fintype.card I - 1) * Fintype.card K : ℝ) *
      ∑ α : I ≃ V, ∑ γ : K ≃ D, l (α p) (α q) (γ z) =
      (Fintype.card (I ≃ V) : ℝ) * Fintype.card (K ≃ D) * ∑ x, ∑ y, ∑ c, l x y c := by
  have s1 := fun x y => sum_equiv_one z (fun c => l x y c)
  have s2 := sum_equiv_two hpq (fun x y => ∑ c, l x y c) (fun x => sum_eq_zero fun c _ => h0 x c)
  calc _ = (Fintype.card I * (Fintype.card I - 1) : ℝ) *
        ∑ α : I ≃ V, ((Fintype.card K : ℝ) * ∑ γ : K ≃ D, l (α p) (α q) (γ z)) := by
        simp only [← mul_sum]; ring
    _ = (Fintype.card (K ≃ D) : ℝ) * ((Fintype.card I * (Fintype.card I - 1) : ℝ) *
        ∑ α : I ≃ V, ∑ c, l (α p) (α q) c) := by
        simp only [s1, ← mul_sum]; ring
    _ = _ := by rw [s2]; ring

theorem injective_vec4 {a b x y : V} : Function.Injective ![a, b, x, y] ↔ Distinct4 a b x y := by
  constructor
  · intro h
    refine ⟨fun e => ?_, ⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩
    · exact absurd (h (a₁ := 0) (a₂ := 1) e) (by decide)
    · exact absurd (h (a₁ := 2) (a₂ := 0) e) (by decide)
    · exact absurd (h (a₁ := 2) (a₂ := 1) e) (by decide)
    · exact absurd (h (a₁ := 3) (a₂ := 0) e) (by decide)
    · exact absurd (h (a₁ := 3) (a₂ := 1) e) (by decide)
    · exact absurd (h (a₁ := 2) (a₂ := 3) e) (by decide)
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; tauto)

theorem sum_embedding_four (f : V → V → V → V → ℝ) :
    ∑ q : Fin 4 ↪ V, f (q 0) (q 1) (q 2) (q 3) =
      ∑ a, ∑ b, ∑ x, ∑ y, if Distinct4 a b x y then f a b x y else 0 := by
  classical
  rw [← Equiv.sum_comp (Equiv.subtypeInjectiveEquivEmbedding (Fin 4) V)]
  have h1 : ∑ v : {v : Fin 4 → V // Function.Injective v}, f (v.1 0) (v.1 1) (v.1 2) (v.1 3) =
      ∑ v : Fin 4 → V, if Function.Injective v then f (v 0) (v 1) (v 2) (v 3) else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) (fun v : Fin 4 → V => f (v 0) (v 1) (v 2) (v 3))).symm
  refine Eq.trans h1 ?_
  simp only [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ⟨fun p : V × V × V × V => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
    fun v => (v 0, v 1, v 2, v 3), fun _ => rfl, fun v => ?_⟩ _ _ fun p => ?_).symm
  · ext i; fin_cases i <;> rfl
  · exact if_congr injective_vec4.symm rfl rfl

theorem avg_quad (l : V → V → D → ℝ) {a b x y : I} (h : Distinct4 a b x y) {z z' : K}
    (hz : z ≠ z') :
    ((Fintype.card I).descFactorial 4 * (Fintype.card K * (Fintype.card K - 1)) : ℝ) *
      ∑ α : I ≃ V, ∑ γ : K ≃ D, |quad l (α a) (α b) (α x) (α y) (γ z) (γ z')| =
      (Fintype.card (I ≃ V) : ℝ) * Fintype.card (K ≃ D) * quadSum l := by
  have s1 := fun a b x y => sum_equiv_two hz (fun c c' => |quad l a b x y c c'|)
    (fun c => by simp [quad])
  have s2 := sum_equiv_tuple (J := V) (⟨![a, b, x, y], injective_vec4.2 h⟩ : Fin 4 ↪ I)
    (fun v => ∑ c, ∑ c', |quad l (v 0) (v 1) (v 2) (v 3) c c'|)
  rw [sum_embedding_four (fun a b x y => ∑ c, ∑ c', |quad l a b x y c c'|),
    Fintype.card_embedding_eq, Fintype.card_fin] at s2
  have s3 : ((Fintype.card I).descFactorial 4 : ℝ) *
      ∑ α : I ≃ V, ∑ c, ∑ c', |quad l (α a) (α b) (α x) (α y) c c'| =
      (Fintype.card (I ≃ V) : ℝ) * quadSum l := s2
  calc _ = ((Fintype.card I).descFactorial 4 : ℝ) * ∑ α : I ≃ V,
        ((Fintype.card K * (Fintype.card K - 1) : ℝ) *
          ∑ γ : K ≃ D, |quad l (α a) (α b) (α x) (α y) (γ z) (γ z')|) := by
        simp only [← mul_sum]; ring
    _ = (Fintype.card (K ≃ D) : ℝ) * (((Fintype.card I).descFactorial 4 : ℝ) *
        ∑ α : I ≃ V, ∑ c, ∑ c', |quad l (α a) (α b) (α x) (α y) c c'|) := by
        simp only [s1, ← mul_sum]; ring
    _ = _ := by rw [s3]; ring

end averages

end Marginals
