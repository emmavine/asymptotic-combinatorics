module

/- Adapted from ProperPlex/Tails/High.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Outside

/-! # Whole high classes and an exponential bound for the annulus -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem two_tails {I : Type} [DecidableEq I] {S T U : Finset I} {f : I → ℝ} {a Z : ℝ}
    (h : S ⊆ T ∪ U) (hf : ∀ i, 0 ≤ f i) (ha : 2 ≤ Real.exp a) (hz : 0 ≤ Z)
    (ht : ∑ i ∈ T, f i ≤ Real.exp (-6 * a) * Z) (hu : ∑ i ∈ U, f i ≤ Real.exp (-6 * a) * Z) :
    ∑ i ∈ S, f i ≤ Real.exp (-5 * a) * Z := by
  refine (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hf i)).trans ?_
  have hi := sum_nonneg (s := T ∩ U) (f := f) fun i _ => hf i
  have he : (∑ i ∈ T ∪ U, f i) + (∑ i ∈ T ∩ U, f i) =
      (∑ i ∈ T, f i) + ∑ i ∈ U, f i := sum_union_inter
  have hh : 2 * (Real.exp (-6 * a) * Z) ≤ Real.exp (-5 * a) * Z := by
    refine (mul_le_mul_of_nonneg_right ha (mul_nonneg (Real.exp_pos _).le hz)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, show a + -6 * a = -5 * a by ring]
  linarith only [hi, he, ht, hu, hh]

theorem Classes.high (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hu : u ∈ s.centers) (hh : α ^ 2 * (r : ℝ) ^ 4 ≤ action A (active A X) p (angles u)) :
    (∑ a ∈ s.members u, gridWeight A k p a) ≤
      Real.exp (-5 * tailCost α r) * boxMass A k p Γ b (modulus n) (width n r) := by
  let B := shiftSet u (box Γ b (modulus n) (width n r))
  have hw := (growth_of_scale hs).width_pos
  have hz := zero_le_one.trans (one_le_boxMass A k hp.total Γ b (modulus n) hw.le)
  have he : s.members u ⊆ (s.members u \ B) ∪ B := by
    intro a ha
    by_cases h : a ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, h⟩)
  refine two_tails he (gridWeight_nonneg _ _ _) (tailCost_two_exp hs ha hr) hz
    (s.outside hs ha hr hg hc hp hk hv hgrid hu (by linarith only [hw]) le_rfl) ?_
  unfold B
  rw [sum_shiftSet, boxMass, mul_sum]
  refine sum_le_sum fun y hy => ?_
  have hy' := box_mono _ _ _ (by linarith only [hw] : width n r ≤ 2 * width n r) hy
  refine (Sparse.box_weight s hu hs (tailOrder_m hr) hv hg hp hk hy').trans ?_
  rw [mul_comm (Real.exp (-6 * tailCost α r))]
  apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg _ _ _ _)
  rw [Real.exp_le_exp]
  linarith only [tailCost_one hs ha hr, tailCost_action α r, hh]

theorem Classes.annulus_exp (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n)) :
    (∑ a ∈ box Γ b (modulus n) (2 * width n r) \ box Γ b (modulus n) (width n r / 2),
      gridWeight A k p a) ≤ Real.exp (-5 * tailCost α r) *
        boxMass A k p Γ b (modulus n) (width n r) := by
  let B := box Γ b (modulus n) (width n r / 2)
  let H := level A (active A X) p n r b (modulus n) (cutoff m)
  have hw := (growth_of_scale hs).width_pos
  have hz := zero_le_one.trans (one_le_boxMass A k hp.total Γ b (modulus n) hw.le)
  have he : box Γ b (modulus n) (2 * width n r) \ B ⊆
      (s.members 0 \ shiftSet 0 B) ∪ (univ \ H) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    by_cases hl : a ∈ H
    · have h₃ : a ∈ s.members 0 := by
        apply s.shift_subset hs (tailOrder_m hr) hv s.zero le_rfl
        exact mem_inter.mpr ⟨by simpa using h₁, hl⟩
      exact mem_union_left _ (mem_sdiff.mpr ⟨h₃, by simpa using h₂⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hl⟩)
  exact two_tails he (gridWeight_nonneg _ _ _) (tailCost_two_exp hs ha hr) hz
    (s.outside hs ha hr hg hc hp hk hv hgrid s.zero (by linarith only [hw]) (by linarith only [hw]))
    (above_relative hs hv hp Γ)

end ProperPlex.Fourier

end
