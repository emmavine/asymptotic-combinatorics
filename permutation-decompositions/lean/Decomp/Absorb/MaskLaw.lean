module

public import Decomp.Color.Main
public import Decomp.Mask.Family
public import Decomp.Extract.Tools

@[expose] public section

/-!
# The boxes of the random colouring satisfy the hypotheses of the restriction theorem
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function ArcMarginals Realization Realization.Witness Decomp.Sector Decomp.Color
open Realization.Slicing hiding ind

noncomputable section

variable {W E κ Λ : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {G : OGraph W E} {R d : ℕ} {q : W × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}

/-- A bound for the number of variables read by a place, and for the number of places which read a variable. -/
def readBd (d R : ℕ) : ℕ := 2 * (d + 1) * ((4 * d + 1) ^ R * (R + 1)) + 1

/-- A variable is read by few places. -/
lemma card_readers (hG : G.DegLE d) (c : κ) (i : (E × Fin R) ⊕ (W × κ)) : #{x | i ∈ reading G R c x} ≤ readBd d R := by
  classical
  have p1 : 1 ≤ (4 * d + 1) ^ R := Nat.one_le_pow _ _ (by omega)
  rcases i with ⟨f, j⟩ | ⟨y, c'⟩
  · have h1 : ({x | (.inl (f, j) : (E × Fin R) ⊕ (W × κ)) ∈ reading G R c x} : Finset W) ⊆
        ({e | Reach G.Adj R f e} : Finset E).biUnion fun e => {G.tail e, G.head e} := fun x hx => by
      have hx := (mem_filter.1 hx).2
      unfold reading at hx
      obtain ⟨z, hz, e1⟩ := mem_image.1 ((mem_insert.1 hx).resolve_left (by simp))
      obtain ⟨e, he, h2⟩ := mem_biUnion.1 hz
      obtain rfl := Sum.inl_injective e1
      have h3 : Reach G.Adj R e f := (mem_filter.1 (mem_product.1 h2).1).2
      refine mem_biUnion.2 ⟨e, mem_filter.2 ⟨mem_univ _, h3.symm fun _ _ h => h.symm⟩, ?_⟩
      rcases (mem_filter.1 he).2 with h | h <;> simp [h]
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 2 fun e _ => card_le_two).trans ?_)
    have h2 := card_reach hG f R
    unfold readBd
    have h3 : (4 * d + 1) ^ R * 2 ≤ 2 * (d + 1) * ((4 * d + 1) ^ R * (R + 1)) := by
      calc (4 * d + 1) ^ R * 2 = 2 * 1 * ((4 * d + 1) ^ R * 1) := by ring
        _ ≤ _ := by gcongr <;> omega
    refine le_trans (Nat.mul_le_mul_right 2 (le_trans (le_of_eq ?_) h2)) (h3.trans (Nat.le_succ _))
    congr
  · refine le_trans (card_le_one.2 fun x hx y' hy => ?_) (Nat.succ_le_succ (Nat.zero_le _))
    have key : ∀ x, (.inr (y, c') : (E × Fin R) ⊕ (W × κ)) ∈ reading G R c x → x = y := fun x hx => by
      unfold reading at hx
      rcases mem_insert.1 hx with h | h
      · exact (congrArg Prod.fst (Sum.inr_injective h)).symm
      · obtain ⟨z, _, h⟩ := mem_image.1 h; simp at h
    rw [key x (mem_filter.1 hx).2, key y' (mem_filter.1 hy).2]

lemma card_reading' (hG : G.DegLE d) (c : κ) (x : W) : #(reading G R c x) ≤ readBd d R := by
  refine (card_reading hG c x).trans ?_
  unfold readBd
  gcongr <;> omega

/-- The numerical conditions. -/
structure MaskNum (a F A A' C C₃ E : ℝ) (nn : ℕ → ℕ) (n d R p : ℕ) : Prop where
  two : 2 ≤ n
  nn0 : nn 0 ≤ n
  A_le : A ≤ A'
  F_le : F ≤ C
  pair : C₃ / p + 3 * (n : ℝ) ^ (-A') ≤ (n : ℝ) ^ (-a / 2)
  half : (n : ℝ) ^ (-A') ≤ (n : ℝ) ^ (-a / 4) / 2
  reads : (readBd d R : ℝ) ≤ (n : ℝ) ^ E

open Classical in
/-- The active places. -/
def actOf {α β : Type} [Fintype α] [Fintype β] (G : OGraph W E) (c : κ) (φ : W → State → Λ → Prop) (pl : α ⊕ β → W)
    (ω : (space R E q q0 q1).Outcome) : Finset (α ⊕ β) := univ.filter fun z => Active G c φ (pl z) ω

/-- **The hypotheses of the restriction theorem**, for one event `φ` on the states and labels for the colour `c`, with the same nominal
probability at all places of the sector. -/
theorem maskData_of {a B D F A A' C ε C₃ Dc ρ Ex : ℝ} {nn : ℕ → ℕ} {n : ℕ} (H : Conclusion R A' C ε C₃ Dc a ρ n G q q0 q1) (hG : G.DegLE d)
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} (hY : IsSector a B D F nn n Y) (pl : α ⊕ β → W)
    (hpl : Injective pl) (c : κ) (φ : W → State → Λ → Prop) {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) (hnom : ∀ z, nominal G q c φ (pl z) = p₀)
    (N : MaskNum a F A A' C C₃ Ex nn n d R (Fintype.card κ)) :
    Mask.MaskData a A Ex ρ n Y (space R E q q0 q1) (actOf G c φ pl) (fun z => reading G R c (pl z)) p₀ := by
  classical
  have n1 : 1 ≤ n := by have := N.two; omega
  set P := space R E q q0 q1 with hP
  have hY1 := hY.bisto
  have mean : ∀ z, |P.prob (Active G c φ (pl z)) - p₀| ≤ (n : ℝ) ^ (-A') := fun z => by rw [← hnom z]; exact H.mean c φ (pl z)
  have indE : ∀ z (ω : (space R E q q0 q1).Outcome), Sector.ind (actOf G c φ pl ω) z = Color.ind G c φ (pl z) ω := fun z ω => by
    unfold Sector.ind Color.ind actOf
    exact if_congr (by simp) rfl rfl
  have ex : ∀ z, P.expect (fun ω => Sector.ind (actOf G c φ pl ω) z) = P.prob (Active G c φ (pl z)) := fun z => by
    rw [FinProd.prob_eq_expect]
    refine FinProd.expect_congr _ fun ω => ?_
    rw [indE]; unfold Color.ind; exact if_congr Iff.rfl rfl rfl
  refine ⟨fun z ω ω' h => ?_, ⟨fun z => ?_, fun i => ?_⟩, ⟨fun _ _ => 0, fun z => sg z * (P.prob (Active G c φ (pl z)) - p₀), fun z => ?_, fun x y => ?_, fun z => ?_⟩,
    fun z z' hz _ => ?_, fun z => ?_⟩
  · have := active_reads c φ (pl z) ω ω' h
    simp only [actOf, mem_filter, mem_univ, true_and]
    exact this
  · exact le_trans (by exact_mod_cast card_reading' hG c (pl z)) N.reads
  · refine le_trans ?_ N.reads
    have h2 : #(univ.filter fun z => i ∈ reading G R c (pl z)) ≤ #{x | i ∈ reading G R c x} :=
      card_le_card_of_injOn pl (fun z hz => by simpa using hz) hpl.injOn
    exact_mod_cast h2.trans (card_readers hG c i)
  · rw [ex]; rcases z with z | z <;> simp [dv]
  · simpa using mul_nonneg (rpow_pos n1 (-a)).le (hY1.nonneg x y)
  · rw [abs_mul, abs_sg, one_mul]
    exact (mean z).trans (rpow_mono n1 (neg_le_neg N.A_le))
  · have e1 : P.expect (fun ω => Sector.ind (actOf G c φ pl ω) z * Sector.ind (actOf G c φ pl ω) z') =
        P.prob fun ω => Active G c φ (pl z) ω ∧ Active G c φ (pl z') ω := by
      rw [FinProd.prob_eq_expect]
      refine FinProd.expect_congr _ fun ω => ?_
      rw [indE, indE]; unfold Color.ind
      by_cases a1 : Active G c φ (pl z) ω <;> by_cases a2 : Active G c φ (pl z') ω <;> simp [a1, a2]
    rw [e1]
    have h2 := H.covariance c φ φ (pl z) (pl z') fun h => hz (hpl h)
    have h3 := mean z
    have h4 := mean z'
    have g1 : 0 ≤ P.prob (Active G c φ (pl z)) := FinProd.prob_nonneg P _
    have g2 : P.prob (Active G c φ (pl z)) ≤ 1 := prob_le_one P _
    have h5 : |P.prob (Active G c φ (pl z)) * P.prob (Active G c φ (pl z')) - p₀ ^ 2| ≤ 2 * (n : ℝ) ^ (-A') := by
      have : P.prob (Active G c φ (pl z)) * P.prob (Active G c φ (pl z')) - p₀ ^ 2 =
          P.prob (Active G c φ (pl z)) * (P.prob (Active G c φ (pl z')) - p₀) + p₀ * (P.prob (Active G c φ (pl z)) - p₀) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg g1, abs_of_nonneg h0]
      have k1 := mul_le_mul g2 h4 (abs_nonneg _) zero_le_one
      have k2 := mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
      linarith
    have h6 := N.pair
    have h7 := (rpow_pos n1 (-A')).le
    have h8 := abs_sub_le (P.prob fun ω => Active G c φ (pl z) ω ∧ Active G c φ (pl z') ω) (P.prob (Active G c φ (pl z)) * P.prob (Active G c φ (pl z'))) (p₀ ^ 2)
    linarith
  · -- the degrees
    set supp : Finset (α ⊕ β) := univ.filter fun y => placeWalk Y z y ≠ 0 with hsupp
    set w : W → ℝ := extend pl (placeWalk Y z) 0 with hw
    have wv : ∀ y, w (pl y) = placeWalk Y z y := fun y => hpl.extend_apply _ _ y
    have sumW : ∀ f : W → ℝ, ∑ x ∈ supp.image pl, w x * f x = ∑ y, placeWalk Y z y * f (pl y) := fun f => by
      rw [sum_image hpl.injOn, hsupp, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases c1 : placeWalk Y z y = 0
      · simp [c1]
      · rw [if_pos c1, wv]
    have p0 := fun y => pw_nonneg hY1 z y
    have low : ∀ y, placeWalk Y z y ≠ 0 → (n : ℝ) ^ (-F) ≤ placeWalk Y z y := fun y hy => by
      rcases z with x | x <;> rcases y with y | y
      · exact absurd rfl hy
      · exact hY.floor _ _ hy
      · exact hY.floor _ _ hy
      · exact absurd rfl hy
    have cS : (#(supp.image pl) : ℝ) ≤ (n : ℝ) ^ C := by
      refine le_trans (by exact_mod_cast card_image_le) ((Extract.card_support n1 p0 (pw_sum hY1 z) low).trans (rpow_mono n1 N.F_le))
    have sq : ∑ x ∈ supp.image pl, w x ^ 2 ≤ (n : ℝ) ^ (-a) := by
      have e1 : ∑ x ∈ supp.image pl, w x ^ 2 = ∑ y, placeWalk Y z y * placeWalk Y z y := by
        rw [← sum_congr rfl fun y _ => congrArg (placeWalk Y z y * ·) (wv y), ← sumW w]
        exact sum_congr rfl fun x _ => by ring
      rw [e1]
      calc ∑ y, placeWalk Y z y * placeWalk Y z y ≤ ∑ y, placeWalk Y z y * (n : ℝ) ^ (-a) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hY.pw_le n1 N.nn0 z y) (p0 y)
        _ = _ := by rw [← sum_mul, pw_sum hY1, one_mul]
    refine le_trans (FinProd.prob_mono P fun ω hω => ?_) (H.tail c φ (supp.image pl) w cS sq)
    have e2 : ∑ x ∈ supp.image pl, w x * Color.ind G c φ x ω = ∑ y, placeWalk Y z y * Sector.ind (actOf G c φ pl ω) y := by
      rw [sumW fun x => Color.ind G c φ x ω]
      exact sum_congr rfl fun y _ => by rw [indE]
    have e3 : P.expect (fun ω => ∑ x ∈ supp.image pl, w x * Color.ind G c φ x ω) = ∑ y, placeWalk Y z y * P.prob (Active G c φ (pl y)) := by
      rw [FinProd.expect_congr P fun ω => sumW fun x => Color.ind G c φ x ω, expect_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← ex y]
      unfold FinProd.expect
      rw [mul_sum]
      exact sum_congr rfl fun ω _ => by simp only [indE]; ring
    rw [e2, e3]
    have e4 : |∑ y, placeWalk Y z y * P.prob (Active G c φ (pl y)) - p₀| ≤ (n : ℝ) ^ (-A') := by
      have : ∑ y, placeWalk Y z y * P.prob (Active G c φ (pl y)) - p₀ = ∑ y, placeWalk Y z y * (P.prob (Active G c φ (pl y)) - p₀) := by
        simp only [mul_sub, sum_sub_distrib]
        rw [← sum_mul, pw_sum hY1, one_mul]
      rw [this]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ y, |placeWalk Y z y * (P.prob (Active G c φ (pl y)) - p₀)| ≤ ∑ y, placeWalk Y z y * (n : ℝ) ^ (-A') := sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (p0 y)]; exact mul_le_mul_of_nonneg_left (mean y) (p0 y)
        _ = _ := by rw [← sum_mul, pw_sum hY1, one_mul]
    have h6 := N.half
    have h7 := abs_sub_le (∑ y, placeWalk Y z y * Sector.ind (actOf G c φ pl ω) y) (∑ y, placeWalk Y z y * P.prob (Active G c φ (pl y))) p₀
    linarith

end

end Decomp.Absorb
