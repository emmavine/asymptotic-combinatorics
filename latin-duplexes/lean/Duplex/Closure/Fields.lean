module

public import Duplex.Closure.Powers

@[expose] public section

/-!
# The fields of the core which the closure gives

For a core whose domain is the output of a closure: exact phases extend from the masked domains, and the projections of the small
lifts on the masked domains either vanish, or are the multiples of one direction.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {hot : Finset (Letter n)} {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p J : ℕ}
  {η Q a τ c σ ω t : ℝ} {K : Core L} {y : Cell n → ℝ} {ψ : Phase n}

namespace Output

variable (o : Output L K.act K.H K.ref hot a τ c φ δ p)
include o

/-- **No direction**, when all projections vanish. -/
theorem of_zero (hL : Large η Q n) (hr : Range η Q a τ c J) (hb : K.Base σ) (hσ : η ≤ σ) (hω : ω / 300 ≤ τ)
    (h0 : Zero L K.act K.H δ p) : K.Extends ∧ K.NoDirection ω := by
  have hη := hr.eta
  have hQ := hr.const
  have hd {R A} (hm : K.Admits R A) := hb.mask_dense hL (by linarith) hσ (by linarith) hm
  refine ⟨fun R A hm θ hθ => ?_, fun R A hm θ z hz hT => ?_⟩
  · obtain ⟨χ, h1, γ, h2, h3⟩ := o.closed.zero_extend h0 hm.cells hm.stars (hd hm) hθ
    exact ⟨χ, h1, γ, h2, fun v hv hA => h3 v (mem_sdiff.mpr ⟨hv, hA⟩)⟩
  · exact o.closed.zero_proj h0 hm.cells hm.stars (hd hm) hz (hT.trans (hL.mono (by linarith)))

/-- The alternative of the closure. -/
theorem zero_or_line (hL : Large η Q n) (hr : Range η Q a τ c J) :
    Zero L K.act K.H δ p ∨ ∃ t y ψ, Line L K.act K.H refGap (n ^ᵣ (-a)) (n ^ᵣ (1 + τ)) φ δ p t y ψ := by
  obtain ⟨hη, ha, ha', hτ, hτ', hc', hQ, hQ1, hQ2, hJ⟩ := id hr
  have hη0 := hL.eta
  have h1 : 2 * (⌊n ^ᵣ 0.51⌋₊ : ℝ) * n ^ᵣ (-a) ≤ n ^ᵣ (-0.009) :=
    hL.le_mul (a := 0.51 + η) (hL.le_const_mul (by linarith) (hL.le_floor le_rfl (hL.pos _).le le_rfl) (Nat.cast_nonneg _)
      le_rfl) le_rfl (hL.pos _).le (by linarith)
  refine o.closed.zero_or_line hr.J_pos (steps_ok hL hQ1 hJ) (N := ⌊n ^ᵣ 0.51⌋₊) ?_ ?_ (h1.trans (hL.mono (by linarith)))
  · have h2 : n ^ᵣ 0.505 ≤ (⌊n ^ᵣ 0.51⌋₊ : ℝ) := hL.ge_floor le_rfl (by linarith) (by linarith)
    have h3 : n ^ᵣ 1.01 ≤ (⌊n ^ᵣ 0.51⌋₊ : ℝ) ^ 2 := hL.ge_pow 2 h2 (by norm_num)
    have h4 := hL.absorb (a := 1) (b := 1 + η) hQ2 le_rfl
    have h5 := hL.absorb (a := 1 + η) (b := 1.01) (C := 2) (by linarith) (by linarith)
    have h6 := hL.pos (1 + η)
    rw [← hL.self] at h4
    linarith
  · have h2 := hL.le_inv_const (a := -0.009) (C := 100) (by linarith) (by norm_num) (by linarith)
    exact h1.trans (h2.trans_eq (by norm_num))

end Output

/-- The size of the part of the domain which a mask removes. -/
theorem card_removed (hL : Large η Q n) (hη : 10 ^ 7 * η ≤ 1) (hI : Duplex.IsLatin L) {R : Finset (Cell n)}
    {A : Finset (Letter n)} (hm : K.Admits R A) : (#(K.H \ mask L K.H R A) : ℝ) ≤ n ^ᵣ 1.401 := by
  have h1 : K.H \ mask L K.H R A ⊆ R ∪ ({e | ¬ Disjoint (latin L e) A} : Finset (Cell n)) := fun e he => by
    simp only [mem_sdiff, mem_mask, mem_union, mem_filter, mem_univ, true_and] at he ⊢
    tauto
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch hI A) _))
  have h3 : (#(K.H \ mask L K.H R A) : ℝ) ≤ #R + #A * n := by exact_mod_cast h2
  refine h3.trans (hL.le_add (a := 1.40) (b := 1.40) hm.cells ?_ (by linarith) (by linarith))
  exact hL.le_mul hm.stars hL.self.le (Nat.cast_nonneg _) (by norm_num)

namespace Line

variable (l : Line L K.act K.H refGap (n ^ᵣ (-0.60)) (n ^ᵣ (1 + 1 / 10 ^ 6)) φ δ p t y ψ)
include l

theorem radius (hL : Large η Q n) (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hp : (p : ℝ) < 4 * Real.log n) :
    boundP refGap * (p * n ^ᵣ (-0.60)) ≤ n ^ᵣ (-0.60 + 3 * η) := by
  have h1 := hr.const
  rw [boundP_ref]
  refine hL.le_const_mul (a := -0.60 + 2 * η) (by linarith) (hL.le_mul (a := 2 * η) ?_ le_rfl (hL.pos _).le (by linarith))
    (mul_nonneg (Nat.cast_nonneg _) (hL.pos _).le) (by linarith)
  linarith [length_pow hL h1]

theorem sup_pow (hL : Large η Q n) (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hp : (p : ℝ) < 4 * Real.log n) (e : Cell n) :
    |y e| ≤ n ^ᵣ (-1.59) := by
  have h1 := hr.const
  have h2 := hr.eta
  have h3 : 0 ≤ boundP refGap * (p * n ^ᵣ (-0.60)) := by
    rw [boundP_ref]
    have := hL.pos (-0.60)
    positivity
  exact (l.sup e).trans (hL.le_div (hL.le_const_mul (by linarith) (l.radius hL hr hp) h3 le_rfl) le_rfl (by linarith))

theorem loss_pow (hL : Large η Q n) (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hp : (p : ℝ) < 4 * Real.log n)
    (hI : Duplex.IsLatin L) {R : Finset (Cell n)} {A : Finset (Letter n)} (hm : K.Admits R A) :
    boundP refGap * ∑ e ∈ K.H \ mask L K.H R A, |y e| ≤ n ^ᵣ (-0.18) := by
  have h1 := hr.const
  have h2 := hr.eta
  rw [boundP_ref]
  exact hL.le_const_mul (by linarith) (hL.le_sum (card_removed hL h2 hI hm) (fun e _ => l.sup_pow hL hr hp e) le_rfl)
    (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)

theorem half (hL : Large η Q n) (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hp : (p : ℝ) < 4 * Real.log n)
    (hI : Duplex.IsLatin L) {R : Finset (Cell n)} {A : Finset (Letter n)} (hm : K.Admits R A) :
    boundP refGap * ∑ e ∈ K.H \ mask L K.H R A, |y e| ≤ 1 / 2 := by
  have h1 := hr.const
  have h2 := hr.eta
  have h3 := hL.le_inv_const (a := -0.18) (C := 2) (by linarith) (by norm_num) (by linarith)
  exact (l.loss_pow hL hr hp hI hm).trans (h3.trans_eq (by norm_num))

/-- **The direction of the core.** -/
theorem direction (o : Output L K.act K.H K.ref hot 0.60 (1 / 10 ^ 6) c φ δ p) (hL : Large η Q n)
    (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hb : K.Base σ) (hσ : η ≤ σ) : K.Direction t y ψ := by
  have hQ := hr.const
  have hη := hr.eta
  have hη0 := hL.eta
  have hc := hr.gain_le
  have hI := hb.dense.square
  have hsup := l.sup_pow hL hr o.length
  refine ⟨l.pos, l.off, l.sum_univ, l.one, hsup, l.lift.mono (subset_refl _) ((l.radius hL hr o.length).trans
    (hL.mono (by linarith))), fun R A hm => ?_, fun R A hm θ z hz hT => ?_, fun u hu v hv huv => ?_⟩
  · have hd := hb.mask_dense hL (by linarith) hσ (by linarith) hm
    exact (near_mask hd (mask_sub _ _ _ _) l.sum).trans (l.loss_pow hL hr o.length hI hm)
  · have hd := hb.mask_dense hL (by linarith) hσ (by linarith) hm
    obtain ⟨k, -, -, -, -, h1, h2⟩ := l.multiple o.closed hm.cells hm.stars hd (l.half hL hr o.length hI hm) hz (by
      rw [boundP_ref]
      exact hL.le_const_mul (by linarith) hT (sum_nonneg fun _ _ => abs_nonneg _) (by linarith))
    exact ⟨k, h1, h2⟩
  · have ht := l.pos
    let k := ⌊n ^ᵣ 1.55 / t⌋₊ + 1
    have hk1 : n ^ᵣ 1.55 / t ≤ k := by
      simp only [k]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hk2 : (k : ℝ) ≤ n ^ᵣ 1.55 / t + 1 := by
      simp only [k]
      push_cast
      linarith [Nat.floor_le (show 0 ≤ n ^ᵣ 1.55 / t by have := hL.pos 1.55; positivity)]
    have ht2 : t ≤ n ^ᵣ 1.01 := by
      refine l.cheap.trans ?_
      rw [boundP_ref, ← mul_assoc]
      exact (hL.le_mul (a := 2 * η) (b := 1 + 1 / 10 ^ 6) (by
        calc (210000001 : ℝ) * 3000 ≤ Q * Q := by nlinarith
          _ ≤ n ^ᵣ η * n ^ᵣ η := mul_le_mul hL.const hL.const (by linarith) (hL.pos _).le
          _ = n ^ᵣ (2 * η) := by rw [hL.mul]; congr 1; ring) le_rfl (hL.pos _).le (by linarith))
    have h1 : k * (t * n ^ᵣ (-1.59)) ≤ n ^ᵣ (-0.03) := by
      calc k * (t * n ^ᵣ (-1.59)) ≤ (n ^ᵣ 1.55 / t + 1) * (t * n ^ᵣ (-1.59)) :=
            mul_le_mul_of_nonneg_right hk2 (mul_nonneg ht.le (hL.pos _).le)
        _ = n ^ᵣ 1.55 * n ^ᵣ (-1.59) + t * n ^ᵣ (-1.59) := by field_simp
        _ ≤ n ^ᵣ (-0.03) := by
            refine hL.le_add (a := -0.04) (b := -0.04) ?_ (hL.le_mul ht2 le_rfl (hL.pos _).le (by norm_num)) (by linarith)
              (by linarith)
            rw [hL.mul]
            norm_num
    have h2 := hL.le_inv_const (a := -0.03) (C := 100) (by linarith) (by norm_num) (by linarith)
    have h3 := l.group o.closed hr.J_pos (steps_ok hL hr.steps hr.gain) hsup (h1.trans (h2.trans_eq (by norm_num)))
      (h1.trans (hL.mono (by linarith))) hu hv huv
    have h4 : max 1 (n ^ᵣ 1.55 / t) ≤ k := max_le (by simp [k]) hk1
    refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (h3.trans ?_)
    nth_rw 1 [hL.self]
    exact hL.absorb hr.words (by linarith)

theorem core_extends (o : Output L K.act K.H K.ref hot 0.60 (1 / 10 ^ 6) c φ δ p) (hL : Large η Q n)
    (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hb : K.Base σ) (hσ : η ≤ σ) : K.Extends := fun R A hm θ hθ => by
  have hQ := hr.const
  have hη := hr.eta
  obtain ⟨χ, h1, γ, h2, h3⟩ := l.extend o.closed hm.cells hm.stars (hb.mask_dense hL (by linarith) hσ (by linarith) hm)
    (l.half hL hr o.length hb.dense.square hm) hθ
  exact ⟨χ, h1, γ, h2, fun v hv hA => h3 v (mem_sdiff.mpr ⟨hv, hA⟩)⟩

end Line

/-- A large direction does not appear in the projections of cheap lifts. -/
theorem Core.Direction.noDirection (d : K.Direction t y ψ) (hL : Large η Q n) (hQ : 10 ^ 11 ≤ Q) (hω : 1000 * η ≤ ω)
    (hω' : ω ≤ 1 / 10 ^ 4) (ht : n ^ᵣ (1 + ω / 100) < t) : K.NoDirection ω := fun R A hm θ z hz hT => by
  have hη := hL.eta
  obtain ⟨k, h1, h2⟩ := d.line R A hm θ z hz (hT.trans (hL.mono (by linarith)))
  have h3 : |(k : ℝ)| * t < 1 * t := by
    refine h2.trans_lt (lt_of_le_of_lt ?_ (ht.trans_eq (one_mul t).symm))
    rw [boundP_ref]
    exact hL.le_const_mul (by linarith) hT (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
  have h4 : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h3 d.pos.le
  rw [h1, Int.abs_lt_one_iff.mp h4]
  simp

/-- **First use.** After the first closure: no direction, or one direction of moderate size. In both cases exact phases extend. -/
theorem first_alternative (o : Output L K.act K.H K.ref hot 0.60 (1 / 10 ^ 6) c φ δ p) (hL : Large η Q n)
    (hr : Range η Q 0.60 (1 / 10 ^ 6) c J) (hb : K.Base σ) (hσ : η ≤ σ) (hω : 1000 * η ≤ ω) (hω' : ω ≤ 1 / 10 ^ 4) :
    K.Extends ∧ (K.NoDirection ω ∨ ∃ t y ψ, t ≤ n ^ᵣ (1 + ω / 100) ∧ K.Direction t y ψ) := by
  rcases o.zero_or_line hL hr with h0 | ⟨t, y, ψ, l⟩
  · obtain ⟨h1, h2⟩ := o.of_zero hL hr hb hσ (ω := ω) (by linarith) h0
    exact ⟨h1, .inl h2⟩
  · have hd := l.direction o hL hr hb hσ
    refine ⟨l.core_extends o hL hr hb hσ, ?_⟩
    rcases le_or_gt t (n ^ᵣ (1 + ω / 100)) with h1 | h1
    · exact .inr ⟨t, y, ψ, h1, hd⟩
    · exact .inl (hd.noDirection hL hr.const hω hω' h1)

end

end Duplex.Closure
