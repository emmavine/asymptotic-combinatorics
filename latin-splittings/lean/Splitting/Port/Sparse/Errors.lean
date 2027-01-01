module

/- Adapted from ProperPlex/Sparse/Errors.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Slope
public import Splitting.Port.Sparse.Lower

/-! # Absorption and the sixth-order error at the standard width -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

theorem Split.absorb (t : Split L z y r h)
    (s : Classes A (active A X) p Γ n r b M K C) (hu : u ∈ s.centers)
    (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (ha : 0 < α) (hp : Law A n r ρ α k b (active A X) G p) (hh : width n r / 4 ≤ h)
    (ha' : 10 ^ 10 ≤ α ^ 2 * r) :
    |slope A (active A X) p (angles (u + z)) (angles y) -
      slope A (active A X) p (angles u) (angles y)| ≤
        action A (active A X) p (angles (u + z)) / 16 := by
  apply (t.slope_change hg.three hg.linear hp.nonneg hp.total u (active A X)).trans
  have he := t.lower_card s hu hs hg hc ha hp hh
  have hr := pow_le_pow_right₀ (growth_of_scale hs).r_one (by decide : 2 ≤ 3)
  have hl := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg L.card)
  have hx := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (L.card : ℝ) * (r : ℝ) ^ 3)
  linarith only [he, hx, hl, t.minimum s hs hu, show 0 ≤ (L.card : ℝ) * (r : ℝ) ^ 2 by positivity]

theorem slope_unit (hs : Scale n r) (hm : m ≤ r) :
    96 * m * (n : ℝ) ^ 2 / modulus n ≤ 1 := by
  have h : 96 * m * n ^ 2 ≤ modulus n := by
    calc
      _ ≤ n * n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (le_trans (by have := hs.large; omega : 96 ≤ r) hs.r_le) (hm.trans hs.r_le))
      _ = n ^ 4 := by ring
      _ ≤ n ^ 100 := Nat.pow_le_pow_right hs.n_pos (by decide)
      _ ≤ _ := by unfold modulus; omega
  have hn := hs.n_pos
  have hM : (0 : ℝ) < modulus n := by unfold modulus; positivity
  rw [div_le_iff₀ hM, one_mul]
  exact_mod_cast h

theorem sixth_error (hs : Scale n r) (hg : Geometry A n ρ q w) (D : Finset E) :
    16 * D.card * (48 * (2 * width n r)) ^ 6 ≤ 1 / 2 := by
  have h := growth_of_scale hs
  have hn := h.n_pos
  have hd : (D.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (card_le_univ D).trans hg.size_hi
  calc
    _ ≤ 16 * (n : ℝ) ^ 2 * (48 * (2 * width n r)) ^ 6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)
    _ = 16 * 96 ^ 6 * (r : ℝ) ^ 12 / n := by
      rw [← mul_assoc, show (48 : ℝ) * 2 = 96 by norm_num, mul_pow (96 : ℝ),
        show width n r ^ 6 = (width n r ^ 2) ^ 3 by ring, h.width_sq]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ hn (by norm_num), one_mul]
      have h₀ : (32 : ℝ) * 96 ^ 6 ≤ (r : ℝ) ^ 5 :=
        (show (32 : ℝ) * 96 ^ 6 ≤ 1000 ^ 5 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) h.large _)
      linarith only [h.pow_le 17 (by decide), mul_le_mul_of_nonneg_right h₀
        (by positivity : 0 ≤ (r : ℝ) ^ 12)]

end ProperPlex.Fourier.Sparse

end
