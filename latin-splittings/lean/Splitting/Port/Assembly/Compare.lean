module

/- Adapted from ProperPlex/Assembly/Compare.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Main

/-! # Comparing a signed class sum with the translated box -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K L η : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem compare_sublevel {I : Type} [Fintype I] [DecidableEq I]
    {B C H : Finset I} {f w : I → ℝ} (hf : ∀ a, |f a| ≤ w a) (hc : B ∩ H ⊆ C) :
    (∑ a ∈ B, f a) - (∑ a ∈ C, f a) ≤
      (∑ a ∈ univ \ H, w a) + ∑ a ∈ C \ B, w a := by
  have he : B \ C ⊆ univ \ H := by
    intro a ha
    obtain ⟨hb, hn⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_univ _, fun hh => hn (hc (mem_inter.mpr ⟨hb, hh⟩))⟩
  have h₁ : ∑ a ∈ B \ C, f a ≤ ∑ a ∈ univ \ H, w a :=
    (sum_le_sum fun a _ => (abs_le.mp (hf a)).2).trans
      (sum_le_sum_of_subset_of_nonneg he fun a _ _ => (abs_nonneg _).trans (hf a))
  have h₂ : -(∑ a ∈ C \ B, w a) ≤ ∑ a ∈ C \ B, f a := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun a _ => (abs_le.mp (hf a)).1
  have h₃ := sum_sdiff (f := f) (show B ∩ C ⊆ B from inter_subset_left)
  have h₄ := sum_sdiff (f := f) (show B ∩ C ⊆ C from inter_subset_right)
  have h₅ : B \ (B ∩ C) = B \ C := by ext; simp
  have h₆ : C \ (B ∩ C) = C \ B := by ext; simp
  rw [h₅] at h₃
  rw [h₆] at h₄
  linarith only [h₁, h₂, h₃, h₄]

theorem integrand_sum_neg (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (S : Finset (Domain b V (modulus n))) :
    -(∑ a ∈ S, gridWeight A k p a) ≤ ∑ a ∈ S, (integrand A k p (angles a)).re := by
  rw [← sum_neg_distrib]
  exact sum_le_sum fun a _ => (abs_le.mp (Complex.abs_re_le_norm _)).1

theorem Classes.box_compare (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hu : u ∈ s.centers) :
    (∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) -
      (∑ a ∈ s.members u, (integrand A k p (angles a)).re) ≤
        Real.exp (-5 * tailCost α r) * boxMass A k p Γ b (modulus n) (width n r) := by
  have hw := (growth_of_scale hs).width_pos
  have hz := zero_le_one.trans (one_le_boxMass A k hp.total Γ b (modulus n) hw.le)
  have h₁ := s.shift_subset hs (tailOrder_m hr) hv hu (by linarith only [hw] :
    width n r ≤ 2 * width n r)
  have h₂ := compare_sublevel (f := fun a => (integrand A k p (angles a)).re)
    (w := gridWeight A k p) (fun _ => Complex.abs_re_le_norm _) h₁
  rw [sum_shiftSet] at h₂
  apply h₂.trans
  refine (add_le_add (above_relative hs hv hp Γ)
    (s.outside hs ha hr hg hc hp hk hv hgrid hu (by linarith only [hw]) le_rfl)).trans ?_
  rw [← two_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  refine (mul_le_mul_of_nonneg_right (tailCost_two_exp hs ha hr) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, show tailCost α r + -6 * tailCost α r = -5 * tailCost α r by ring]

end ProperPlex.Fourier

end
