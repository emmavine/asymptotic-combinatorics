module

/- Adapted from ProperPlex/GridBox/Size.lean of the library ProperPlex. -/

public import Splitting.Port.GridBox.Translation

/-! # The standard box lies within the class recognition radius -/

@[expose] public section

noncomputable section

namespace ProperPlex.Window.Growth

variable {N R : ℝ} (h : Growth N R)
include h

theorem width_small : width N R ≤ 1 / 1000000 := by
  have hn := h.n_pos
  rw [width, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have hr : 1000000 ≤ R ^ 2 := by nlinarith only [h.large]
  exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans
    ((show R ^ 2 * R ^ 2 = R ^ 4 by ring).le.trans (h.pow_le_sqrt 4 (by decide)))

theorem width_cell : 6 * (2 * width N R) < 1 / 2 := by
  linarith only [h.width_small]

theorem width_increment : 48 * (2 * width N R) ≤ 1 / 16 := by
  linarith only [h.width_small]

end ProperPlex.Window.Growth

namespace ProperPlex.Fourier

open Finset Selection Window

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {m n r M : ℕ} [NeZero M] {b : Fin m} {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {a u : Domain b V M} {x : Angles b V} {h K C : ℝ} {D : Finset E} {p : E → Fin m → ℝ}

theorem distSq_le (hx : ∀ i v, |x i v| ≤ h) :
    distSq x ≤ (m : ℝ) * (Fintype.card V * h ^ 2) := by
  calc
    _ ≤ ∑ _i : Free b, ∑ _v : V, h ^ 2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun v _ =>
        pow_le_pow_left₀ (turnDist_nonneg _) ((turnDist_le_abs _).trans (hx i v)) 2
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, free_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (by positivity)

theorem width_distSq (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n)
    (hx : ∀ i v, |x i v| ≤ 2 * width n r) : distSq x ≤ (r : ℝ) ^ 10 := by
  have h := growth_of_scale hs
  have hn := h.n_pos
  have hm' : (m : ℝ) ≤ r := by exact_mod_cast hm
  have hv' : (Fintype.card V : ℝ) ≤ 3 * n := by exact_mod_cast hv
  calc
    _ ≤ _ := distSq_le hx
    _ ≤ (r : ℝ) * (3 * n * (2 * width n r) ^ 2) := by gcongr
    _ = 12 * (r : ℝ) ^ 5 := by
      rw [mul_pow, h.width_sq]
      field_simp
      ring
    _ ≤ _ := by exact_mod_cast hs.pow_step (by have := hs.large; omega : 12 ≤ r) (by decide : 5 < 10)

theorem Classes.box_member (s : Classes A D p Γ n r b M K C)
    (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n) (hu : u ∈ s.centers)
    (ha : a ∈ box Γ b M (2 * width n r))
    (hl : action A D p (angles (u + a)) ≤ K * n * r) : u + a ∈ s.members u := by
  obtain ⟨g, hg, hx⟩ := mem_box.mp ha
  exact (s.perturb u hu a g hg (width_distSq hs hm hv hx)).2 hl

theorem Classes.shift_subset (s : Classes A D p Γ n r b M K C)
    (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n) (hu : u ∈ s.centers)
    (hh : h ≤ 2 * width n r) :
    shiftSet u (box Γ b M h) ∩ level A D p n r b M K ⊆ s.members u := by
  intro a ha
  obtain ⟨h₁, h₂⟩ := mem_inter.mp ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h₁
  exact s.box_member hs hm hv hu (box_mono _ _ _ hh hx) (mem_level.mp h₂)

end ProperPlex.Fourier

end
