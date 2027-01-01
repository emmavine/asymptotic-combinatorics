module

public import ProperPlex.Selection.Geometry

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}
  {r : ℕ}

namespace Scale

variable (h : Scale n r)

include h

theorem grid_large (hw : 0 < w) (hg : 0 < G.card) :
    2 * r * n^20 ≤ w * G.card * n^50 := by
  calc
    _ ≤ n^2 * n^20 := Nat.mul_le_mul_right _ (by
      rw [pow_two]
      exact Nat.mul_le_mul ((show 2 ≤ r by have := h.large; omega).trans h.r_le) h.r_le)
    _ = n^22 := by ring
    _ ≤ n^50 := Nat.pow_le_pow_right h.n_pos (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos hw hg)

theorem grid_small (hw : w ≤ 3) (hg : G.card ≤ n^2) :
    (w * G.card * n^50)^r < 2 ^ (r^3) := by
  have hn : n ≤ 2^r := by have := h.upper; omega
  have hw' : w ≤ n := hw.trans ((show 3 ≤ r by have := h.large; omega).trans h.r_le)
  have he : 53 * r * r < r^3 := by
    have hh : 53 < r := by have := h.large; omega
    calc
      _ < r*r*r := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hh h.r_pos) h.r_pos
      _ = _ := by ring
  calc
    _ ≤ (n * n^2 * n^50)^r := Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul hw' hg)) _
    _ = (n^53)^r := by rw [show n*n^2*n^50 = n^53 by ring]
    _ ≤ ((2^r)^53)^r := Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _
    _ = 2^(53*r*r) := by rw [← pow_mul,← pow_mul]; ring_nf
    _ < _ := Nat.pow_lt_pow_right (by decide) he

theorem grid_fits (hw : 0 < w) (hg : 0 < G.card) :
    (n : ℝ)^20 ≤ ((w * G.card * n^50 : ℕ) : ℝ) ∧
     2 * Fintype.card (Fin r) * (n : ℝ)^20 ≤ ((w * G.card * n^50 : ℕ) : ℝ) := by
  have h₁ := h.grid_large hw hg
  have h₂ : n^20 ≤ 2 * r * n^20 := Nat.le_mul_of_pos_left _ (by have := h.r_pos; omega)
  rw [Fintype.card_fin]
  constructor
  · exact_mod_cast h₂.trans h₁
  · exact_mod_cast h₁

end Scale

def Matched (A : E → Finset V) (G : Finset E) (q w k r : ℕ)
    (θ : Fin r → V → ℝ) (δ : Fin r → E → ℝ) (W : E → ℝ) (n : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ,
    |(∑ e, W e * δ i e) - target A q w k G θ δ i - z| ≤
      8 * ((r : ℝ)^3)^2 / (n : ℝ)^20

theorem adjust_grid (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hG : 0 < G.card) {θ : Fin r → V → ℝ} {δ : Fin r → E → ℝ}
    (hd : ∀ i, Lifts A (θ i) (δ i))
    (h : Compatible A D δ ((r : ℝ)^10) ((n : ℝ)^20) (target A q w k G θ δ)) :
    ∃ W : E → ℝ, (∀ e ∉ D, W e = 0) ∧ (∀ v, starSum A W v = 0) ∧
      (∀ e, |W e| ≤ 1 / (r : ℝ)^3) ∧ Matched A G q w k r θ δ W n := by
  have hr := hs.r_pos
  have hn := hs.n_pos
  have hw := hg.weight_pos
  let _ : NeZero (w * G.card * n^50) := ⟨by positivity⟩
  have ht := hs.grid_fits hw hG
  have hsize := hs.grid_small hg.weight_hi ((card_le_univ G).trans hg.size_hi)
  have hsize' : (w * G.card * n^50)^Fintype.card (Fin r) < 2^(r^3) := by simpa using hsize
  obtain ⟨W,hW,hW',hb,hf⟩ := correction (by positivity) (by positivity) ht.1 ht.2
    hsize' (target_integral hg.law hG hw hd k (n^50)) h
  refine ⟨W,hW,hW',fun e => ?_,?_⟩
  · apply (hb e).trans
    push_cast
    have hr' : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by have := hs.large; omega)
    field_simp
    linarith
  · simpa only [Matched, Nat.cast_pow] using hf

end

end ProperPlex.Selection
