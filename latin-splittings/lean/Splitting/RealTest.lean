module

public import Splitting.IntegerTest
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-! # The inequality for real combinations of short relations -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {ok : ℕ → Prop} {Γ : Gauges A ok} {C : ℝ}
  {s : Stage V E r}

theorem size_scale {D G : Finset E} (z : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    size D G (fun e => t * z e) = t * size D G z := by
  unfold size
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun e _ => by rw [abs_mul, abs_of_nonneg ht]
  · exact sum_congr rfl fun e _ => by rw [mul_max_of_nonneg _ _ ht, mul_zero]

theorem peak_scale {D G : Finset E} (z : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    peak D G (fun e => t * z e) = t * peak D G z := by
  unfold peak
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun e _ => by rw [mul_max_of_nonneg _ _ ht, mul_zero]

theorem max_shift (x y : ℝ) : max (x + y) 0 ≤ max x 0 + |y| := by
  rcases le_total (x + y) 0 with h | h
  · rw [max_eq_right h]
    positivity
  · rw [max_eq_left h]
    linarith [le_max_left x 0, le_abs_self y]

theorem peak_shift {D G : Finset E} (hG : G ⊆ D) (x y : E → ℝ) :
    peak D G (fun e => x e + y e) ≤ peak D G x + ∑ e ∈ D, |y e| := by
  unfold peak
  rw [← sum_sdiff hG, sum_add_distrib]
  have h₁ : ∑ e ∈ G, y e ≤ ∑ e ∈ G, |y e| := sum_le_sum fun e _ => le_abs_self _
  have h₂ := sum_le_sum fun e (_ : e ∈ D \ G) => max_shift (x e) (y e)
  rw [sum_add_distrib] at h₂
  linarith

theorem size_shift {D G : Finset E} (hG : G ⊆ D) (x y : E → ℝ) :
    size D G x ≤ size D G (fun e => x e + y e) + ∑ e ∈ D, |y e| := by
  unfold size
  rw [← sum_sdiff hG]
  have h₁ := sum_le_sum fun e (_ : e ∈ G) => abs_sub_abs_le_abs_sub (x e) (x e + y e)
  have h₂ := sum_le_sum fun e (_ : e ∈ D \ G) => max_shift (x e + y e) (-y e)
  simp only [sub_add_cancel_left, abs_neg, sum_sub_distrib] at h₁
  simp only [add_neg_cancel_right, abs_neg, sum_add_distrib] at h₂
  linarith

/-- Short integral vectors. -/
def Short (A : E → Finset V) (D : Finset E) (δ : Fin r → E → ℝ) (L : ℝ) (a : Fin r → ℤ) : Prop :=
  ∃ b : V → ℝ, (∑ e ∈ D, |combination δ a e - cellSum A b e|) < L

/-- If the average weight exceeds the peak, both signs are controlled. -/
theorem two_sided (hs : Scale n r) (hg : Geometry A n ρ q w) (h : s.Valid C n q A Γ)
    {z : E → ℝ} (hlt : peak (active A s.X) (retained A s.X s.B) z <
      ∑ e, meanWeight A q w ρ (retained A s.X s.B) e * z e) :
    ∑ e ∈ active A s.X, |z e| ≤ 10 * size (active A s.X) (retained A s.X s.B) z := by
  set G := retained A s.X s.B
  set D := active A s.X
  have hGD : G ⊆ D := retained_active hg.three _ _
  obtain ⟨m₁, m₂, m₃⟩ := mean_range hs hg h
  have restrict : ∑ e, meanWeight A q w ρ G e * z e = ∑ e ∈ D, meanWeight A q w ρ G e * z e :=
    (sum_subset (subset_univ D) fun e _ he => by rw [m₃ e he, zero_mul]).symm
  rw [restrict, ← sum_sdiff hGD] at hlt
  rw [← sum_sdiff hGD]
  have g₁ : ∑ e ∈ G, meanWeight A q w ρ G e * z e ≤ (∑ e ∈ G, z e) + ∑ e ∈ G, |z e| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have h₁ := (le_abs_self ((meanWeight A q w ρ G e - 1) * z e)).trans_eq (abs_mul _ _)
    have h₂ := mul_le_mul_of_nonneg_right (m₂ e he) (abs_nonneg (z e))
    linarith
  have g₂ : ∑ e ∈ D \ G, meanWeight A q w ρ G e * z e ≤
      3 * (∑ e ∈ D \ G, max (z e) 0) - 1 / 3 * ∑ e ∈ D \ G, |z e| := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun e he => ?_
    obtain ⟨l₁, l₂⟩ := m₁ e (mem_sdiff.mp he).1
    rcases le_total 0 (z e) with hz | hz
    · rw [max_eq_left hz, abs_of_nonneg hz]
      nlinarith
    · rw [max_eq_right hz, abs_of_nonpos hz]
      nlinarith
  have g₃ : 0 ≤ ∑ e ∈ D \ G, max (z e) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have g₄ : 0 ≤ ∑ e ∈ G, |z e| := sum_nonneg fun _ _ => abs_nonneg _
  unfold peak at hlt
  unfold size
  linarith

theorem real_test (hs : Scale n r) (hc : C ≤ (r : ℝ) ^ 2) (hg : Geometry A n ρ q w)
    (h0 : ok 0) (h : s.Final C n q A Γ ((n : ℝ) ^ 20)) (core : Core A n r ρ q w)
    (T : Finset (Fin r → ℤ))
    (hT : ∀ a ∈ T, (∀ i, |(a i : ℝ)| ≤ (n : ℝ) ^ 20) ∧
      Short A (active A s.X) (s.rows A) ((r : ℝ) ^ 10) a)
    (c : (Fin r → ℤ) → ℝ) (b : V → ℝ) (z : E → ℝ)
    (hz : ∀ e, z e = (∑ a ∈ T, c a * combination (s.rows A) a e) - cellSum A b e) :
    ∑ e, meanWeight A q w ρ (retained A s.X s.B) e * z e ≤
      peak (active A s.X) (retained A s.X s.B) z +
        1 / (r : ℝ) ^ 3 * size (active A s.X) (retained A s.X s.B) z := by
  classical
  set G := retained A s.X s.B with hGdef
  set D := active A s.X with hDdef
  set M := meanWeight A q w ρ G with hM
  have hGD : G ⊆ D := retained_active hg.three _ _
  obtain ⟨m₁, m₂, m₃⟩ := mean_range hs hg h.toValid
  change ∀ e ∈ D, 1 / 3 ≤ M e ∧ M e ≤ 2 at m₁
  change ∀ e ∉ D, M e = 0 at m₃
  by_contra! hlt
  have hr : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have r0 : (0 : ℝ) < r := by linarith
  have size0 := size_nonneg D G z
  have hpeak : peak D G z < ∑ e, M e * z e := by
    have : 0 ≤ 1 / (r : ℝ) ^ 3 * size D G z := by positivity
    linarith
  have hboth := two_sided hs hg h.toValid hpeak
  have pos : 0 < size D G z := by
    rcases size0.lt_or_eq with hh | hh
    · exact hh
    exfalso
    rw [← hh, mul_zero] at hboth
    have zero (e : E) (he : e ∈ D) : z e = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun e _ => abs_nonneg (z e)).mp
        (le_antisymm hboth (sum_nonneg fun _ _ => abs_nonneg _)) e he
      exact abs_eq_zero.mp this
    have e₁ : ∑ e, M e * z e = 0 := sum_eq_zero fun e _ => by
      by_cases he : e ∈ D
      · rw [zero e he, mul_zero]
      · rw [m₃ e he, zero_mul]
    have e₂ : peak D G z = 0 := by
      unfold peak
      rw [sum_eq_zero fun e he => zero e (hGD he), sum_eq_zero fun e he => by
        rw [zero e (mem_sdiff.mp he).1, max_self], add_zero]
    linarith
  -- a small family of short relations with the same span
  let v : T → (Fin r → ℝ) := fun a i => (a.val i : ℝ)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : (Fintype.card κ : ℝ) ≤ r := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at this
    exact_mod_cast this
  have hx : ∑ a : T, c a.val • v a ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
    rw [hspan]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  choose bs hbs using fun i : κ => (hT _ (a i).property).2
  -- value of a real combination
  have value (e : E) : ∑ a ∈ T, c a * combination (s.rows A) a e =
      ∑ i, d i * combination (s.rows A) (a i).val e := by
    have l₁ : ∑ a ∈ T, c a * combination (s.rows A) a e =
        ∑ j, (∑ a : T, c a.val • v a) j * s.rows A j e := by
      rw [← sum_coe_sort T]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, combination, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    have l₂ : ∑ i, d i * combination (s.rows A) (a i).val e =
        ∑ j, (∑ i, d i • (v ∘ a) i) j * s.rows A j e := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, combination, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    rw [l₁, l₂, hd]
  -- scaling and rounding
  let t := 9 * (r : ℝ) ^ 14 / size D G z
  have t0 : 0 < t := by positivity
  let N (i : κ) : ℤ := round (t * d i)
  let ε (i : κ) : ℝ := N i - t * d i
  have hε (i : κ) : |ε i| ≤ 1 / 2 := by
    rw [show ε i = -(t * d i - round (t * d i)) by simp [ε, N], abs_neg]
    exact abs_sub_round _
  let z₀ : Fin r → ℤ := fun j => ∑ i, N i * (a i).val j
  let b' : V → ℝ := fun u => t * b u + ∑ i, ε i * bs i u
  let y (e : E) : ℝ := ∑ i, ε i * (combination (s.rows A) (a i).val e - cellSum A (bs i) e)
  have comb (e : E) : combination (s.rows A) z₀ e - cellSum A b' e = t * z e + y e := by
    have c₁ : combination (s.rows A) z₀ e =
        ∑ i, (N i : ℝ) * combination (s.rows A) (a i).val e := by
      simp only [combination, z₀, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_assoc _ _ _
    have c₂ : cellSum A b' e = t * cellSum A b e + ∑ i, ε i * cellSum A (bs i) e := by
      simp only [cellSum, b', sum_add_distrib, mul_sum]
      rw [sum_comm]
    rw [c₁, c₂, hz e, value e]
    simp only [y, mul_sub, sum_sub_distrib, ε, sub_mul, mul_sum]
    have : ∑ i, t * (d i * combination (s.rows A) (a i).val e) =
      ∑ i, t * d i * combination (s.rows A) (a i).val e :=
      sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [this]
    ring
  have hy : ∑ e ∈ D, |y e| ≤ (r : ℝ) ^ 11 := by
    calc
      _ ≤ ∑ e ∈ D, ∑ i, |combination (s.rows A) (a i).val e - cellSum A (bs i) e| := by
        refine sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right ((hε i).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
          (abs_nonneg _)).trans_eq (one_mul _)
      _ = ∑ i, ∑ e ∈ D, |combination (s.rows A) (a i).val e - cellSum A (bs i) e| := sum_comm
      _ ≤ ∑ _i : κ, (r : ℝ) ^ 10 := sum_le_sum fun i _ => (hbs i).le
      _ = Fintype.card κ * (r : ℝ) ^ 10 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ r * (r : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = _ := by ring
  have hrel : ∃ P, ∀ f ∈ G, psi A q (combination (s.rows A) z₀) f = P := by
    rw [← mem_relations]
    have hmem (i : κ) : (fun j => ((a i).val j : ℝ)) ∈ relations A q G (s.rows A) := by
      rw [mem_relations]
      exact h.stable _ (hT _ (a i).property).1 (bs i) (hbs i)
    have he : (fun j => (z₀ j : ℝ)) = ∑ i, (N i : ℝ) • fun j => ((a i).val j : ℝ) := by
      funext j
      simp [z₀, Finset.sum_apply]
    rw [he]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (hmem i)
  have ts : t * size D G z = 9 * (r : ℝ) ^ 14 := by
    simp only [t]
    field_simp
  have hp (i j : ℕ) (hij : i < j) : 1000 * (r : ℝ) ^ i ≤ (r : ℝ) ^ j := by
    calc
      _ ≤ r * (r : ℝ) ^ i := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (r : ℝ) ^ (i + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hij
  have hsmall : ∑ e ∈ D, |combination (s.rows A) z₀ e - cellSum A b' e| ≤ (r : ℝ) ^ 40 := by
    simp only [comb]
    have h₁ : ∑ e ∈ D, |t * z e + y e| ≤ t * (∑ e ∈ D, |z e|) + ∑ e ∈ D, |y e| := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ => (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos t0]
    have h₂ := mul_le_mul_of_nonneg_left hboth t0.le
    have h₃ := hp 14 40 (by decide)
    have h₄ := hp 11 40 (by decide)
    have h₅ : (0 : ℝ) ≤ (r : ℝ) ^ 40 := by positivity
    linarith
  have test := integer_test hs hc hg h0 h core z₀ b' hrel hsmall
    (z := fun e => t * z e + y e) (fun e _ => (comb e).symm)
  have q₁ := peak_shift hGD (fun e => t * z e) y
  rw [peak_scale z t0.le] at q₁
  have q₂ := size_shift hGD (fun e => t * z e) y
  rw [size_scale z t0.le, ts] at q₂
  have q₂' : size D G (fun e => t * z e + y e) ≤ t * size D G z + ∑ e ∈ D, |y e| := by
    have := size_shift hGD (fun e => t * z e + y e) (fun e => -y e)
    simpa only [add_neg_cancel_right, abs_neg, size_scale z t0.le] using this
  have q₃ : t * (∑ e, M e * z e) - 2 * ∑ e ∈ D, |y e| ≤ ∑ e, M e * (t * z e + y e) := by
    have e₁ : ∑ e, M e * (t * z e + y e) = t * (∑ e, M e * z e) + ∑ e ∈ D, M e * y e := by
      rw [sum_subset (subset_univ D) fun e _ he => by rw [m₃ e he, zero_mul], mul_sum,
        ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    have e₂ : -(2 * ∑ e ∈ D, |y e|) ≤ ∑ e ∈ D, M e * y e := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun e he => ?_
      obtain ⟨l₁, l₂⟩ := m₁ e he
      have h₁ := (neg_abs_le (M e * y e))
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M e)] at h₁
      have h₂ := mul_le_mul_of_nonneg_right l₂ (abs_nonneg (y e))
      linarith
    linarith
  have q₄ := mul_lt_mul_of_pos_left hlt t0
  have y0 : 0 ≤ ∑ e ∈ D, |y e| := sum_nonneg fun _ _ => abs_nonneg _
  have u0 : 0 < 1 / (r : ℝ) ^ 3 := by positivity
  have half : 1 / (2 * (r : ℝ) ^ 3) = 1 / (r : ℝ) ^ 3 / 2 := by field_simp
  rw [half] at test
  have q₅ : 1 / (r : ℝ) ^ 3 * (9 * (r : ℝ) ^ 14) = 9 * (r : ℝ) ^ 11 := by
    field_simp
  have u1 : 1 / (r : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  have q₆ : 1 / (r : ℝ) ^ 3 / 2 * size D G (fun e => t * z e + y e) ≤
      1 / (r : ℝ) ^ 3 / 2 * (9 * (r : ℝ) ^ 14 + (r : ℝ) ^ 11) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have q₇ : 1 / (r : ℝ) ^ 3 * (r : ℝ) ^ 11 ≤ (r : ℝ) ^ 11 :=
    (mul_le_mul_of_nonneg_right u1 (by positivity)).trans_eq (one_mul _)
  have q₈ : t * (peak D G z + 1 / (r : ℝ) ^ 3 * size D G z) =
      t * peak D G z + 9 * (r : ℝ) ^ 11 := by
    rw [← q₅, ← ts]
    ring
  rw [q₈] at q₄
  linarith

end Splitting

end
