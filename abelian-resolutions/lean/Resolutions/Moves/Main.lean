module

public import Resolutions.Moves.List

/-!
# `StepMoves` (Proposition 5.3 of the article)
-/

@[expose] public section

namespace Resolutions.Mov

open Finset Filter Inst
open scoped Classical

/-- What is needed about `n`; `C` bounds the constant of `CarryLists`. -/
structure Num (α C : ℝ) (K n : ℕ) : Prop where
  big : 16 * K + 32 ≤ n
  log : 1 ≤ Real.log n
  room : 32 * (56 * C + 4) * Real.log n * (n : ℝ) ^ (1 - α) ≤ n

theorem ev_num {α : ℝ} (hα : 0 < α) (C : ℝ) (K : ℕ) : ∀ᶠ n : ℕ in atTop, Num α C K n := by
  filter_upwards [eventually_ge_atTop (16 * K + 32), Groups.Labels.log_ge 1,
    Groups.Labels.log_pow_mul_le (32 * (56 * C + 4)) 1 (show 1 - α < 1 by linarith)] with n h1 h2 h3
  simp only [pow_one, Real.rpow_one] at h3
  exact ⟨h1, h2, h3⟩

theorem stepMoves : StepMoves := by
  rintro ⟨C₀, CL⟩ α α0 α1 K
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = max C₀ 0 := ⟨_, rfl⟩
  have C₁0 : 0 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  have C₁C : C₀ ≤ C₁ := by rw [hC₁]; exact le_max_left _ _
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev_num α0 C₁ K)
  refine ⟨1536 * C₁ + 2, n₀, ?_⟩
  intro W _ _ _ ι _ _ V E Ψ U sg Φ hn SE hΨE hΨ Sg Fo
  have N := hn₀ _ hn
  have G : Geo E := geo_of fun t ht => (SE.sys.triple t ht).2
  obtain ⟨-, z2, z3, -⟩ := Cor.sizes SE (by have := N.big; omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Fintype.card W : ℝ) ^ (1 - α) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (Fintype.card W) := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL]; exact N.log
  have room := N.room
  rw [← hx] at Sg Fo room ⊢
  rw [← hL] at room ⊢
  have n32 : (32 : ℝ) ≤ Fintype.card W := by exact_mod_cast (by have := N.big; omega : 32 ≤ Fintype.card W)
  have n1 : (1 : ℝ) ≤ Fintype.card W := by linarith
  have np : (0 : ℝ) < Fintype.card W := by linarith
  have x1 : 1 ≤ x := by rw [hx]; exact Real.one_le_rpow n1 (by linarith)
  have xn : x ≤ Fintype.card W := by
    rw [hx]
    calc (Fintype.card W : ℝ) ^ (1 - α) ≤ (Fintype.card W : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      _ = _ := Real.rpow_one _
  have xL : x ≤ x * L := le_mul_of_one_le_right (by linarith) L1
  -- the arcs
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌊x⌋₊ := ⟨_, rfl⟩
  have Bx : (B : ℝ) ≤ x := by rw [hB]; exact Nat.floor_le (by linarith)
  obtain ⟨A, _, _, s, t, st, arcs, gen⟩ := CL ι B
  obtain ⟨R, hR'⟩ : ∃ R : ℕ, R = ⌊8 * C₁ * (x * L)⌋₊ := ⟨_, rfl⟩
  have xL0 : 0 ≤ x * L := by linarith
  have Rle : (R : ℝ) ≤ 8 * C₁ * (x * L) := by rw [hR']; exact Nat.floor_le (by positivity)
  have hR : ∀ i, (univ.filter fun a => At s t a i).card ≤ R := by
    intro i
    rw [hR']
    refine Nat.le_floor (le_trans (le_trans (le_of_eq ?_) (arcs i)) ?_)
    · congr!
    have ιp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have ι1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have ιn : (Fintype.card ι : ℝ) ≤ Fintype.card W := by exact_mod_cast z2
    have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have b2 : (B : ℝ) + 1 ≤ 2 * x := by linarith
    have l1 : Real.log (2 * Fintype.card ι * (B + 1)) ≤ 4 * L := by
      have h1 : 2 * (Fintype.card ι : ℝ) * (B + 1) ≤ (Fintype.card W : ℝ) ^ 4 := by
        calc 2 * (Fintype.card ι : ℝ) * (B + 1) ≤ 2 * Fintype.card W * (2 * Fintype.card W) :=
              mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          _ = 4 * (Fintype.card W : ℝ) ^ 2 := by ring
          _ ≤ (Fintype.card W : ℝ) ^ 2 * (Fintype.card W : ℝ) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              nlinarith
          _ = _ := by ring
      refine (Real.log_le_log (by positivity) h1).trans (le_of_eq ?_)
      rw [Real.log_pow, hL]; norm_num
    have l0 : 0 ≤ Real.log (2 * Fintype.card ι * (B + 1)) := Real.log_nonneg (by nlinarith)
    calc C₀ * ((B + 1) * Real.log (2 * Fintype.card ι * (B + 1))) ≤ C₁ * ((B + 1) * Real.log (2 * Fintype.card ι * (B + 1))) :=
          mul_le_mul_of_nonneg_right C₁C (by positivity)
      _ ≤ C₁ * (2 * x * (4 * L)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul b2 l1 l0 (by linarith)) C₁0
      _ = _ := by ring
  have cA : Fintype.card A ≤ Fintype.card W * R := by
    have sub : (univ : Finset A) ⊆ (univ : Finset ι).biUnion fun i => univ.filter fun a => At s t a i := fun a _ =>
      mem_biUnion.2 ⟨s a, mem_univ _, mem_filter.2 ⟨mem_univ _, .inl rfl⟩⟩
    have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ R fun i _ => hR i)
    rw [card_univ, card_univ] at this
    exact this.trans (Nat.mul_le_mul_right _ z2)
  -- the forbidden places
  have hb : ∀ i, (univ.filter fun v => No sg Φ (i, v)).card ≤ ⌊2 * x⌋₊ := by
    intro i
    refine Nat.le_floor ?_
    have sub : (univ.filter fun v => No sg Φ (i, v)) ⊆ (univ.filter fun v => sg (i, v) ≠ 0) ∪ univ.filter fun v => (i, v) ∈ Φ := by
      intro v hv
      rcases (mem_filter.1 hv).2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h1 := Nat.cast_le (α := ℝ).2 ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at h1
    have h2 := Sg.row i
    have h3 := Fo.row i
    linarith
  obtain ⟨c, F⟩ := exists_blocks (E := E) (Ψ := Ψ) (sg := sg) (Φ := Φ) (s := s) (t := t) (p := ⌊(Fintype.card W : ℝ) ^ 2 / 100⌋₊)
    (ov := Fintype.card W / 32 + 1) (cap := 96 * R + 1) G hR hb (Nat.le_floor hΨ) (Nat.succ_pos _) (by
      have h : Fintype.card W ≤ (Fintype.card W / 32 + 1) * 32 := by omega
      calc Fintype.card A * 3 ≤ Fintype.card W * R * 3 := Nat.mul_le_mul_right _ cA
        _ = Fintype.card W * (R * 3) := by ring
        _ ≤ (Fintype.card W / 32 + 1) * 32 * (R * 3) := Nat.mul_le_mul_right _ h
        _ = (Fintype.card W / 32 + 1) * (96 * R) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)) (by
      have h1 : ((⌊(Fintype.card W : ℝ) ^ 2 / 100⌋₊ : ℕ) : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 / 100 := Nat.floor_le (by positivity)
      have h2 : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
      have h3 : ((Fintype.card W / 32 : ℕ) : ℝ) ≤ Fintype.card W / 32 := by
        exact_mod_cast Nat.cast_div_le (α := ℝ) (m := Fintype.card W) (n := 32)
      have h4 : (Fintype.card A : ℝ) ≤ Fintype.card W * R := by exact_mod_cast cA
      have h5 : 2 * (2 * x) + 7 * (R : ℝ) + 1 ≤ Fintype.card W / 16 := by
        have e : 32 * (56 * C₁ + 4) * L * x = 32 * (7 * (8 * C₁ * (x * L)) + 4 * (x * L)) := by ring
        rw [e] at room
        linarith
      have h6 : (2 * ((⌊2 * x⌋₊ : ℕ) : ℝ) + 2 * R * 3 + (((Fintype.card W / 32 : ℕ) : ℝ) + 1)) + R ≤ Fintype.card W * (3 / 32) := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 np.le
      have goal : ((⌊(Fintype.card W : ℝ) ^ 2 / 100⌋₊ + Fintype.card A + (2 * ⌊2 * x⌋₊ + 2 * R * 3 + (Fintype.card W / 32 + 1)) *
          Fintype.card W : ℕ) : ℝ) < E.card := by
        push_cast
        have sq0 : 0 < (Fintype.card W : ℝ) ^ 2 := by positivity
        nlinarith
      exact_mod_cast goal)
  refine ⟨mvs s t c, moveList F G st hR ?_ ?_, fun D hD => ?_⟩
  · push_cast
    have : 0 ≤ C₁ * (x * L) := by positivity
    linarith
  · push_cast
    linarith
  · choose δ hδ using hD.row
    have small : ∀ i, |δ i| ≤ (B : ℤ) := by
      intro i
      have h1 : |∑ v, D (i, v)| ≤ ((univ.filter fun v => sg (i, v) ≠ 0).card : ℤ) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [card_filter]; push_cast
        refine sum_le_sum fun v _ => ?_
        rcases hD.carried (i, v) with h | h
        · rw [h, abs_zero]; split_ifs <;> norm_num
        · rw [h]
          rcases Sg.val (i, v) with q | q | q <;> rw [q] <;> norm_num
      have h2 : (univ.filter fun v => sg (i, v) ≠ 0).card ≤ B := by rw [hB]; exact Nat.le_floor (Sg.row i)
      have h2 : ((univ.filter fun v => sg (i, v) ≠ 0).card : ℤ) ≤ B := by exact_mod_cast h2
      rw [hδ, abs_mul] at h1
      have h3 := abs_nonneg (δ i)
      have h4 : |(3 : ℤ)| = 3 := rfl
      rw [h4] at h1
      omega
    have zero : ∑ i, δ i = 0 := by
      have h : ∑ i, ∑ v, D (i, v) = 0 := by
        rw [sum_comm]; exact sum_eq_zero fun v _ => hD.col v
      rw [sum_congr rfl fun i _ => hδ i, ← mul_sum] at h
      omega
    obtain ⟨Q, hQ⟩ := gen δ small zero
    refine ⟨Q.image (mk s t c), image_subset_image (subset_univ _), ?_⟩
    refine use F K V SE.sys hD hδ fun i => ?_
    rw [← hQ i]

end Resolutions.Mov
