module

public import Decomp.Absorb.Boxes

@[expose] public section

/-!
# The finite part of the absorption

From a partial colouring and labels whose counts are almost right, we obtain a complete colouring and boxes with exact sizes. In each set of
vertices which are near each other, few boxes change.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Decomp.Color

section

variable {V E S κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  {k : ℕ} {lv : V → Fin (k + 1)} {G : OGraph V E} {tl hd : S → V} {sc : S → κ}

lemma Fine.card_outs {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) (c : κ) (i : Fin (k + 1)) :
    #{x | Outs G tl sc φ c x ∧ lv x = i} = cT lv G tl sc φ c i := by
  have h1 : (univ.filter fun x => Outs G tl sc φ c x ∧ lv x = i) =
      (univ.filter fun e => φ e = c ∧ lv (G.tail e) = i).image G.tail ∪ (univ.filter fun s => sc s = c ∧ lv (tl s) = i).image tl := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    unfold Outs
    constructor
    · rintro ⟨⟨e, rfl, h2⟩ | ⟨s, rfl, h2⟩, h3⟩
      · exact .inl ⟨e, ⟨h2, h3⟩, rfl⟩
      · exact .inr ⟨s, ⟨h2, h3⟩, rfl⟩
    · rintro (⟨e, ⟨h2, h3⟩, rfl⟩ | ⟨s, ⟨h2, h3⟩, rfl⟩)
      · exact ⟨.inl ⟨e, rfl, h2⟩, h3⟩
      · exact ⟨.inr ⟨s, rfl, h2⟩, h3⟩
  rw [h1, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, cT]
  · exact fun s _ t _ e => Sum.inl_injective (hs (a₁ := .inl s) (a₂ := .inl t) e)
  · intro e he f hf e1
    have he := (mem_filter.1 (mem_coe.1 he)).2
    have hf := (mem_filter.1 (mem_coe.1 hf)).2
    by_contra c1
    exact h.proper e f ⟨c1, _, .inl rfl, .inl e1.symm⟩ (he.1.trans hf.1.symm)
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 h1
    obtain ⟨s, hs', e1⟩ := mem_image.1 h2
    exact (h.skip e s ((mem_filter.1 he).2.1.trans (mem_filter.1 hs').2.1.symm)).1 (.inl e1.symm)

lemma Fine.card_inns {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) (c : κ) (i : Fin (k + 1)) :
    #{x | Inns G hd sc φ c x ∧ lv x = i} = cH lv G hd sc φ c i := by
  have h1 : (univ.filter fun x => Inns G hd sc φ c x ∧ lv x = i) =
      (univ.filter fun e => φ e = c ∧ lv (G.head e) = i).image G.head ∪ (univ.filter fun s => sc s = c ∧ lv (hd s) = i).image hd := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    unfold Inns
    constructor
    · rintro ⟨⟨e, rfl, h2⟩ | ⟨s, rfl, h2⟩, h3⟩
      · exact .inl ⟨e, ⟨h2, h3⟩, rfl⟩
      · exact .inr ⟨s, ⟨h2, h3⟩, rfl⟩
    · rintro (⟨e, ⟨h2, h3⟩, rfl⟩ | ⟨s, ⟨h2, h3⟩, rfl⟩)
      · exact ⟨.inl ⟨e, rfl, h2⟩, h3⟩
      · exact ⟨.inr ⟨s, rfl, h2⟩, h3⟩
  rw [h1, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, cH]
  · exact fun s _ t _ e => Sum.inr_injective (hs (a₁ := .inr s) (a₂ := .inr t) e)
  · intro e he f hf e1
    have he := (mem_filter.1 (mem_coe.1 he)).2
    have hf := (mem_filter.1 (mem_coe.1 hf)).2
    by_contra c1
    exact h.proper e f ⟨c1, _, .inr rfl, .inr e1.symm⟩ (he.1.trans hf.1.symm)
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 h1
    obtain ⟨s, hs', e1⟩ := mem_image.1 h2
    exact (h.skip e s ((mem_filter.1 he).2.1.trans (mem_filter.1 hs').2.1.symm)).2 (.inr e1.symm)

/-- The boxes from a colouring and the labels. -/
def bxT (lv : V → Fin (k + 1)) (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (lab : κ → V → Name k) (φ : E → κ) (c : κ) (x : V) : Name k :=
  boxOf (lv x) (st G tl hd sc φ c x) (lab c x)

/-- The boxes from the partial colouring and the labels. -/
noncomputable def bx0 (lv : V → Fin (k + 1)) (G : OGraph V E) (lab : κ → V → Name k) (φ₀ : E → Option κ) (c : κ) (x : V) : Name k :=
  boxOf (lv x) (state G φ₀ c x) (lab c x)

lemma Fine.cB_A {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) (lab : κ → V → Name k) (c : κ) (i : Fin (k + 1)) :
    cB lv (bxT lv G tl hd sc lab φ c) i (.A i) = cT lv G tl sc φ c i := by
  rw [← h.card_outs hs c i, cB]
  congr 1
  refine filter_congr fun x _ => and_congr_left fun e => ?_
  rw [← st_out (hd := hd), bxT, ← e, box_out]

lemma Fine.cB_B {φ : E → κ} (h : Fine G tl hd sc φ) (hs : Injective (Sum.elim tl hd)) (lab : κ → V → Name k) (c : κ) (i : Fin (k + 1)) :
    cB lv (bxT lv G tl hd sc lab φ c) i (.B i) = cH lv G hd sc φ c i := by
  rw [← h.card_inns hs c i, cB]
  congr 1
  refine filter_congr fun x _ => and_congr_left fun e => ?_
  rw [← h.st_inn hs, bxT, ← e, box_inn]

/-- **Exact boxes.** -/
structure Boxed (lv : V → Fin (k + 1)) (G : OGraph V E) (tl hd : S → V) (sc : S → κ) (lab : κ → V → Name k) (φ₀ : E → Option κ)
    (bl : V → Finset V) (τ : ℕ) (φ : E → κ) (box : κ → V → Name k) : Prop where
  fine : Fine G tl hd sc φ
  out : ∀ c x, box c x = .A (lv x) ↔ Outs G tl sc φ c x
  inn : ∀ c x, box c x = .B (lv x) ↔ Inns G hd sc φ c x
  ok : ∀ c x, OkAt (lv x) (box c x)
  step : ∀ c i ν, i ≠ Fin.last k → Trans i ν → cB lv (box c) i ν = cB lv (box c) (i + 1) ν
  last : ∀ c, #{x | box c x ≠ .A (Fin.last k) ∧ lv x = Fin.last k} = #{x | box c x ≠ .B 0 ∧ lv x = 0}
  local_ : ∀ c (P : Finset V), (∀ x ∈ P, ∀ y ∈ P, y ∈ bl x) →
    #{x ∈ P | box c x ≠ bx0 lv G lab φ₀ c x} ≤ 2 * #{e | φ₀ e = none ∧ ∃ x ∈ P, G.Inc e x} + (26 * τ + 5)

/-- The sizes of the boxes after the correction for one colour. -/
lemma fix_boxes (f : V → Name k) (inA : ∀ x, OkAt (lv x) (f x)) (bl : V → Finset V) {Λ W r : ℕ} (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u)
    (self : ∀ v, v ∈ bl v) (hΛ : ∀ v, #(bl v) ≤ Λ) {α β : Fin (k + 1) → ℕ} (hα : ∀ i, cB lv f i (.A i) = α i) (hβ : ∀ i, cB lv f i (.B i) = β i)
    (dA : ∀ i j, i < j → |(α j : ℤ) - cB lv f i (.A j)| ≤ r) (dB : ∀ i j, j < i → |(β j : ℤ) - cB lv f i (.B j)| ≤ r)
    (hW : (k + 1) * (2 * ((2 * (k + 1) + 1) * r)) ≤ W) (cand : ∀ i ν, Inner i ν → W * Λ < cB lv f i ν)
    (bal : ∀ i, ((cV lv i : ℤ) - cV lv (i + 1)) - α i + β (i + 1) = 0) :
    ∃ f' : V → Name k, (∀ x, OkAt (lv x) (f' x)) ∧ (∀ x, f' x ≠ f x → Inner (lv x) (f x) ∧ Inner (lv x) (f' x)) ∧
      (∀ P : Finset V, (∀ x ∈ P, ∀ y ∈ P, y ∈ bl x) → #{x ∈ P | f' x ≠ f x} ≤ 1) ∧
      (∀ i ν, i ≠ Fin.last k → Trans i ν → cB lv f' i ν = cB lv f' (i + 1) ν) ∧
      #{x | f' x ≠ .A (Fin.last k) ∧ lv x = Fin.last k} = #{x | f' x ≠ .B 0 ∧ lv x = 0} := by
  classical
  let v : Fin (k + 1) → Name k → ℤ := fun i ν => if Inner i ν then
    match ν with
    | .A j => (α j : ℤ) - cB lv f i (.A j)
    | .B j => (β j : ℤ) - cB lv f i (.B j)
    | .N => 0 else 0
  have v0 : ∀ i, v i .N = 0 := fun i => by simp [v]
  have vr : ∀ i ν, |v i ν| ≤ r := fun i ν => by
    simp only [v]
    split_ifs with h
    · cases ν with
      | A j => exact dA i j h
      | B j => exact dB i j h
      | N => simp
    · simp
  let w : Fin (k + 1) → Name k → ℤ := fun i ν => if ν = .N then -∑ μ, v i μ else v i ν
  have sv : ∀ i, |∑ μ, v i μ| ≤ ((2 * (k + 1) + 1 : ℕ) : ℤ) * r := fun i => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ν _ => vr i ν).trans ?_)
    rw [sum_const, card_univ, card_name, nsmul_eq_mul]
  have w0 : ∀ i, ∑ ν, w i ν = 0 := fun i => by
    rw [← add_sum_erase _ _ (mem_univ Name.N)]
    simp only [w, if_true]
    rw [sum_congr rfl fun ν hν => if_neg (ne_of_mem_erase hν), sum_erase _ (v0 i), neg_add_cancel]
  have wI : ∀ i ν, ¬ Inner i ν → w i ν = 0 := fun i ν h => by
    have : ν ≠ .N := fun c => h (c ▸ trivial)
    simp only [w, if_neg this, v, if_neg h]
  have hW' : ∑ i, ∑ ν, |w i ν| ≤ (W : ℤ) := by
    have h1 : ∀ i, ∑ ν, |w i ν| ≤ 2 * (((2 * (k + 1) + 1 : ℕ) : ℤ) * r) := fun i => by
      rw [← add_sum_erase _ _ (mem_univ Name.N)]
      have h2 : ∑ ν ∈ univ.erase (Name.N : Name k), |w i ν| ≤ ((2 * (k + 1) + 1 : ℕ) : ℤ) * r := by
        refine (sum_le_sum (g := fun _ => (r : ℤ)) fun ν hν => ?_).trans ?_
        · simp only [w, if_neg (ne_of_mem_erase hν)]; exact vr i ν
        · rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [← card_name k]
          exact_mod_cast card_le_univ _
      have h3 : |w i .N| ≤ ((2 * (k + 1) + 1 : ℕ) : ℤ) * r := by simp only [w, if_true, abs_neg]; exact sv i
      linarith
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast hW
  obtain ⟨f', g1, g2, g3⟩ := relabel f bl sym self hΛ w w0 wI hW' cand
  have ok' : ∀ x, OkAt (lv x) (f' x) := fun x => by
    by_cases c : f' x = f x
    · rw [c]; exact inA x
    · exact (g2 x c).2.ok
  have hA : ∀ i j, i ≤ j → cB lv f' i (.A j) = α j := fun i j hij => by
    have h1 := g1 i (.A j)
    rcases hij.eq_or_lt with rfl | c
    · rw [wI _ _ not_inner_A, add_zero, hα] at h1; exact_mod_cast h1
    · have h2 : w i (.A j) = (α j : ℤ) - cB lv f i (.A j) := by
        simp only [w, v, reduceCtorEq, if_false]; rw [if_pos (show Inner i (.A j) from c)]
      rw [h2] at h1; omega
  have hB : ∀ i j, j ≤ i → cB lv f' i (.B j) = β j := fun i j hij => by
    have h1 := g1 i (.B j)
    rcases hij.eq_or_lt with rfl | c
    · rw [wI _ _ not_inner_B, add_zero, hβ] at h1; exact_mod_cast h1
    · have h2 : w i (.B j) = (β j : ℤ) - cB lv f i (.B j) := by
        simp only [w, v, reduceCtorEq, if_false]; rw [if_pos (show Inner i (.B j) from c)]
      rw [h2] at h1; omega
  obtain ⟨s1, s2⟩ := sizes ok' hA hB bal
  exact ⟨f', ok', g2, g3, s1, s2⟩

/-- The bounds of the budget. `q` bounds the polynomial quantities, `N` the errors of the counts. -/
lemma budget {p k q N a τ Λ t : ℕ} (hq : 10 ≤ q) (hN : q ^ 2 ≤ N) (hp : p ≤ q) (hk : k + 1 ≤ q) (hτ : τ ≤ q) (ha : 2 * a ≤ q) (hΛ : Λ ≤ q)
    (ht : t ≤ 2 * N + 6 * τ * p) :
    t ≤ 8 * N ∧ transfers p k (19 * N) ≤ q ^ 6 * N ∧ q ^ 6 * N * (2 * Λ * (2 * a)) + t * (2 * a) < q ^ 12 * N ∧
      t + 2 * (q ^ 6 * N) ≤ 3 * (q ^ 6 * N) ∧ (k + 1) * (2 * ((2 * (k + 1) + 1) * (7 * (q ^ 6 * N)))) ≤ q ^ 10 * N ∧
      q ^ 10 * N * Λ + 3 * (q ^ 6 * N) < q ^ 12 * N := by
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have q2 : 100 ≤ q ^ 2 := by nlinarith
  have t8 : t ≤ 8 * N := by
    have : τ * p ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hτ hp
    nlinarith
  have q4 : 100 ≤ q ^ 4 := by calc 100 ≤ q ^ 2 := q2
      _ ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have q6 : 100 ≤ q ^ 6 := by calc 100 ≤ q ^ 2 := q2
      _ ≤ q ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set M := q ^ 6 * N with hM
  have MN : 100 * N ≤ M := Nat.mul_le_mul_right _ q6
  refine ⟨t8, ?_, ?_, by omega, ?_, ?_⟩
  · calc transfers p k (19 * N) ≤ q * (q * ((2 * q) * (q * (19 * N)))) := by
          unfold transfers
          gcongr
          omega
      _ = 38 * (q ^ 4 * N) := by ring
      _ ≤ q ^ 2 * (q ^ 4 * N) := Nat.mul_le_mul_right _ (by omega)
      _ = M := by rw [hM]; ring
  · have h1 : M * (2 * Λ * (2 * a)) ≤ M * (2 * q * q) := by gcongr
    have h2 : t * (2 * a) ≤ M * q := Nat.mul_le_mul (by omega) ha
    have h3 : q ^ 12 * N = M * (q ^ 2 * q ^ 4) := by rw [hM]; ring
    have h4 : 2 * q * q + q < q ^ 2 * q ^ 4 := by nlinarith
    have h5 : M * (2 * q * q) + M * q < q ^ 12 * N := by
      rw [h3, ← mul_add]; exact Nat.mul_lt_mul_of_pos_left h4 (by omega)
    omega
  · calc (k + 1) * (2 * ((2 * (k + 1) + 1) * (7 * M))) ≤ q * (2 * ((3 * q) * (7 * M))) := by
          gcongr
          omega
      _ = 42 * (q ^ 2 * M) := by ring
      _ ≤ q ^ 2 * (q ^ 2 * M) := Nat.mul_le_mul_right _ (by omega)
      _ = q ^ 10 * N := by rw [hM]; ring
  · have h1 : q ^ 10 * N * Λ ≤ q ^ 10 * N * q := by gcongr
    have h2 : q ^ 10 * N * q = M * q ^ 5 := by rw [hM]; ring
    have h3 : q ^ 12 * N = M * (q * q ^ 5) := by rw [hM]; ring
    have q5 : 0 < q ^ 5 := by positivity
    have h4 : q ^ 5 + 3 < q * q ^ 5 := by nlinarith
    have h5 : M * q ^ 5 + 3 * M < q ^ 12 * N := by
      rw [h3, mul_comm 3 M, ← mul_add]; exact Nat.mul_lt_mul_of_pos_left h4 (by omega)
    omega

/-- **The finite part of the absorption theorem.** -/
theorem finite_part {a τ Λ q N : ℕ} (h : Balanced lv G a tl hd κ) (hs : Injective (Sum.elim tl hd)) (hτ : ∀ c, #{s | sc s = c} ≤ τ)
    (hp : 8 * a + 8 ≤ Fintype.card κ) (φ₀ : E → Option κ) (hφ : ∀ e f c, G.Adj e f → φ₀ e = some c → φ₀ f ≠ some c) (lab : κ → V → Name k)
    (bl : V → Finset V) (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (self : ∀ v, v ∈ bl v) (hΛ : ∀ v, #(bl v) ≤ Λ)
    (hq : 10 ≤ q) (hN : q ^ 2 ≤ N) (hpq : Fintype.card κ ≤ q) (hkq : k + 1 ≤ q) (hτq : τ ≤ q) (haq : 2 * a ≤ q) (hΛq : Λ ≤ q)
    (hV : ∀ i i', cV lv i ≤ cV lv i' + q) (unc : #{e | φ₀ e = none} ≤ N) (z : ℤ)
    (hA : ∀ c i j, i ≤ j → |(cB lv (bx0 lv G lab φ₀ c) i (.A j) : ℤ) - z| ≤ N) (hB : ∀ c i j, j ≤ i → |(cB lv (bx0 lv G lab φ₀ c) i (.B j) : ℤ) - z| ≤ N)
    (candV : ∀ c i ν, Inner i ν → q ^ 12 * N ≤ cB lv (bx0 lv G lab φ₀ c) i ν)
    (candE : ∀ i c c', c ≠ c' → q ^ 12 * N ≤ #{e | lv (G.tail e) = i + 1 ∧ lv (G.head e) = i ∧ φ₀ e = some c ∧ ∀ f, G.Adj e f → φ₀ f ≠ some c'}) :
    ∃ φ box, Boxed lv G tl hd sc lab φ₀ bl τ φ box := by
  classical
  obtain ⟨φ₂, T, T', hF⟩ := first_steps h.degLE φ₀ hφ hs hτ hp
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := budget (t := #T) hq hN hpq hkq hτq haq hΛq (hF.card.trans (by omega))
  -- the defects after the first steps
  have d1 : ∀ c, ∀ x ∉ T, bxT lv G tl hd sc lab φ₂ c x = bx0 lv G lab φ₀ c x := fun c x hx => by
    rw [bxT, bx0, hF.state c x fun k => hx (hF.sub c k)]
  have hR : ∀ c i, |defect lv G tl hd sc φ₂ c i| ≤ (19 * N : ℕ) := fun c i => by
    have e1 := cB_diff (lv := lv) (d1 c) i (.A i)
    have e2 := cB_diff (lv := lv) (d1 c) (i + 1) (.B (i + 1))
    rw [hF.fine.cB_A hs] at e1
    rw [hF.fine.cB_B hs] at e2
    have e3 := hA c i i le_rfl
    have e4 := hB c (i + 1) (i + 1) le_rfl
    have e5 := hV i (i + 1)
    have e6 := hV (i + 1) i
    have e7 : q ≤ N := le_trans (by nlinarith) hN
    unfold defect
    rw [abs_le] at *
    constructor <;> push_cast <;> omega
  obtain ⟨φ₃, TE, hS⟩ := second_step h hF bl sym self hΛ hR fun i c c' hc => by
    have h1 := Nat.mul_le_mul_right (2 * Λ * (2 * a)) b2
    have h2 := candE i c c' hc
    omega
  have cTE : #TE ≤ 2 * (q ^ 6 * N) := hS.card.trans (Nat.mul_le_mul_left _ b2)
  set D := T ∪ TE with hD
  have cD : #D ≤ 3 * (q ^ 6 * N) := (card_union_le _ _).trans ((Nat.add_le_add_left cTE _).trans b4)
  have d2 : ∀ c, ∀ x ∉ D, bxT lv G tl hd sc lab φ₃ c x = bx0 lv G lab φ₀ c x := fun c x hx => by
    rw [hD, mem_union, not_or] at hx
    rw [← d1 c x hx.1, bxT, bxT, hS.state c x hx.2]
  set r := 7 * (q ^ 6 * N) with hr
  have rN : 2 * N + 2 * (3 * (q ^ 6 * N)) ≤ r := by
    have : 100 ≤ q ^ 6 := by calc 100 ≤ q ^ 2 := by nlinarith
        _ ≤ q ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have := Nat.mul_le_mul_right N this
    omega
  have step : ∀ c, ∃ f' : V → Name k, (∀ x, OkAt (lv x) (f' x)) ∧
      (∀ x, f' x ≠ bxT lv G tl hd sc lab φ₃ c x → Inner (lv x) (bxT lv G tl hd sc lab φ₃ c x) ∧ Inner (lv x) (f' x)) ∧
      (∀ P : Finset V, (∀ x ∈ P, ∀ y ∈ P, y ∈ bl x) → #{x ∈ P | f' x ≠ bxT lv G tl hd sc lab φ₃ c x} ≤ 1) ∧
      (∀ i ν, i ≠ Fin.last k → Trans i ν → cB lv f' i ν = cB lv f' (i + 1) ν) ∧
      #{x | f' x ≠ .A (Fin.last k) ∧ lv x = Fin.last k} = #{x | f' x ≠ .B 0 ∧ lv x = 0} := fun c => by
    refine fix_boxes (bxT lv G tl hd sc lab φ₃ c) (fun x => box_ok _ _) bl (W := q ^ 10 * N) (r := r) sym self hΛ (hS.fine.cB_A hs lab c)
      (hS.fine.cB_B hs lab c) (fun i j hij => ?_) (fun i j hij => ?_) b5 (fun i ν hν => ?_) (hS.zero c)
    · rw [← hS.fine.cB_A hs lab c j]
      have e1 := cB_diff (lv := lv) (d2 c) j (.A j)
      have e2 := cB_diff (lv := lv) (d2 c) i (.A j)
      have e3 := hA c j j le_rfl
      have e4 := hA c i j hij.le
      rw [abs_le] at *
      constructor <;> omega
    · rw [← hS.fine.cB_B hs lab c j]
      have e1 := cB_diff (lv := lv) (d2 c) j (.B j)
      have e2 := cB_diff (lv := lv) (d2 c) i (.B j)
      have e3 := hB c j j le_rfl
      have e4 := hB c i j hij.le
      rw [abs_le] at *
      constructor <;> omega
    · have e1 := cB_diff (lv := lv) (d2 c) i ν
      have e2 := candV c i ν hν
      have h3 := Nat.mul_le_mul_left (q ^ 10 * N) hΛq
      rw [abs_le] at e1
      omega
  choose box g1 g2 g3 g4 g5 using step
  refine ⟨φ₃, box, hS.fine, fun c x => ?_, fun c x => ?_, g1, g4, g5, fun c P hP => ?_⟩
  · rw [← st_out (hd := hd)]
    by_cases k1 : box c x = bxT lv G tl hd sc lab φ₃ c x
    · rw [k1, bxT, box_out]
    · obtain ⟨i1, i2⟩ := g2 c x k1
      constructor
      · intro e; rw [e] at i2; exact absurd i2 not_inner_A
      · intro e; rw [bxT, e] at i1; exact absurd i1 not_inner_A
  · rw [← hS.fine.st_inn hs]
    by_cases k1 : box c x = bxT lv G tl hd sc lab φ₃ c x
    · rw [k1, bxT, box_inn]
    · obtain ⟨i1, i2⟩ := g2 c x k1
      constructor
      · intro e; rw [e] at i2; exact absurd i2 not_inner_B
      · intro e; rw [bxT, e] at i1; exact absurd i1 not_inner_B
  · have e1 : ({x ∈ P | box c x ≠ bx0 lv G lab φ₀ c x} : Finset V) ⊆ (T' c ∩ P) ∪ ((TE ∩ P) ∪ {x ∈ P | box c x ≠ bxT lv G tl hd sc lab φ₃ c x}) := fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      by_contra k1
      simp only [mem_union, mem_inter, mem_filter, hx1, and_true, true_and, not_or, not_not] at k1
      obtain ⟨k1, k2, k3⟩ := k1
      refine hx2 ?_
      rw [k3, bxT, hS.state c x k2, hF.state c x k1, bx0]
    have e2 := hF.local_ c P
    have e3 := hS.local_ P hP
    have e4 := g3 c P hP
    have e5 := (card_le_card e1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    omega

end

end Decomp.Absorb
