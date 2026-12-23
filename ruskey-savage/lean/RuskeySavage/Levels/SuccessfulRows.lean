module

public import RuskeySavage.Levels.RandomRoles
public import RuskeySavage.Merging.Squares.Marking

@[expose] public section

/-!
# Successful rows

`S` is a set of rows; the row `s` contains three pieces `z s 0, z s 1, z s 2` (repetitions allowed) that must
receive the roles `r s 0, r s 1, r s 2`. If a piece occurs in few rows, the number of successful rows is at least one
half
of its lower bound `c |S|`, except with probability `2 exp (- c² |S| / (6 N₁ μ))` (`rows_prob`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset RuskeySavage Combined Combined.Proofs
open Classical

variable {ι T L : Type} [Fintype ι] {k : ℕ} {R : RoleSys ι T k} {u v : ι → T} {N₁ : ℕ} {c : ℝ}

/-- The row `s` is successful. -/
def Succ (R : RoleSys ι T k) (z : L → Fin 3 → ι) (r : L → Fin 3 → Bool × ZMod k) (ω : R.Pr.Outcome) (s : L) : Prop :=
  ∀ j, R.rl ω (z s j) = r s j

/-- Number of successful rows. -/
noncomputable def cntS (R : RoleSys ι T k) (S : Finset L) (z : L → Fin 3 → ι) (r : L → Fin 3 → Bool × ZMod k)
    (ω : R.Pr.Outcome) : ℕ := (S.filter fun s => Succ R z r ω s).card

/-- Groups met by the rows. -/
noncomputable def grpS (R : RoleSys ι T k) (S : Finset L) (z : L → Fin 3 → ι) : Finset R.Pr.ι :=
  S.biUnion fun s => univ.image fun j => R.ix (z s j)

lemma card_grpS (S : Finset L) (z : L → Fin 3 → ι) : (grpS R S z).card ≤ 3 * S.card := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 3 fun s _ => ?_).trans (by simp [mul_comm]))
  exact card_image_le.trans (by simp)

variable (hR : R.OK u v N₁ c)
include hR

lemma succ_dep (z : L → Fin 3 → ι) (r : L → Fin 3 → Bool × ZMod k) {s : L} {ω η : R.Pr.Outcome}
    (h : ∀ j, ω (R.ix (z s j)) = η (R.ix (z s j))) : Succ R z r ω s ↔ Succ R z r η s :=
  forall_congr' fun j => by rw [hR.dep _ ω η (h j)]

lemma cntS_dep (S : Finset L) (z : L → Fin 3 → ι) (r : L → Fin 3 → Bool × ZMod k) :
    R.Pr.DependsOn (cntS R S z r) (grpS R S z) := by
  intro ω η h
  refine congrArg Finset.card (filter_congr fun s hs => succ_dep hR z r fun j => h _ ?_)
  exact mem_coe.2 (mem_biUnion.2 ⟨s, hs, mem_image_of_mem _ (mem_univ j)⟩)

/-- **Concentration of the number of successful rows.** -/
theorem rows_prob (S : Finset L) (z : L → Fin 3 → ι) (r : L → Fin 3 → Bool × ZMod k) {μ : ℕ} (hc : 0 < c)
    (hr : ∀ s ∈ S, ∀ j j', z s j = z s j' → r s j = r s j') (hz : ∀ s ∈ S, ∀ j, z s j ∉ R.rest)
    (hμ : ∀ x, (S.filter fun s => ∃ j, z s j = x).card ≤ μ) (hS : S.Nonempty) (hN : 0 < N₁ * μ) :
    R.Pr.prob (fun ω => (cntS R S z r ω : ℝ) < c / 2 * S.card) ≤
      2 * Real.exp (-(c ^ 2 * S.card / (6 * (N₁ * μ)))) := by
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hS
  obtain ⟨s₀, hs₀⟩ := hS
  have : Nonempty R.Pr.ι := ⟨R.ix (z s₀ 0)⟩
  -- expectation
  have hE : c * S.card ≤ R.Pr.expect (fun ω => (cntS R S z r ω : ℝ)) := by
    have h1 : ∀ ω, (cntS R S z r ω : ℝ) = ∑ s ∈ S, if Succ R z r ω s then (1 : ℝ) else 0 := fun ω => by
      unfold cntS; rw [sum_boole]
    rw [R.Pr.expect_congr h1, Proofs.expect_sum]
    calc c * S.card = ∑ _s ∈ S, c := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun s hs => by
          rw [← R.Pr.prob_eq_expect]
          exact hR.triple (z s) (r s) (hr s hs) (hz s hs)
  -- rows met by a group
  let m : R.Pr.ι → ℕ := fun g => (S.filter fun s => ∃ j, R.ix (z s j) = g).card
  have hm1 : ∀ g, m g ≤ N₁ * μ := by
    intro g
    have h1 : (S.filter fun s => ∃ j, R.ix (z s j) = g) ⊆
        (univ.filter fun x => R.ix x = g).biUnion fun x => S.filter fun s => ∃ j, z s j = x := by
      intro s hs
      obtain ⟨h1, j, h2⟩ := mem_filter.1 hs
      exact mem_biUnion.2 ⟨z s j, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨h1, j, rfl⟩⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ μ fun x _ => hμ x).trans ?_))
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hR.small g)
  have hm2 : ∑ g, m g ≤ 3 * S.card := by
    have h1 : ∀ g, m g ≤ ∑ s ∈ S, ∑ j : Fin 3, if R.ix (z s j) = g then 1 else 0 := by
      intro g
      show (S.filter fun s => ∃ j, R.ix (z s j) = g).card ≤ _
      rw [card_filter]
      refine sum_le_sum fun s _ => ?_
      split_ifs with h
      · obtain ⟨j, hj⟩ := h
        refine le_trans ?_ (single_le_sum (f := fun j => if R.ix (z s j) = g then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ j))
        simp only [hj, if_true, le_refl]
      · exact Nat.zero_le _
    refine (sum_le_sum fun g _ => h1 g).trans ?_
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 3 fun s _ => ?_).trans (by simp [mul_comm])
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
    rw [sum_ite_eq, if_pos (mem_univ _)]
  have hsq : ∑ g, ((m g : ℝ)) ^ 2 ≤ N₁ * μ * (3 * S.card) := by
    calc ∑ g, ((m g : ℝ)) ^ 2 ≤ ∑ g, (N₁ * μ : ℝ) * m g := sum_le_sum fun g _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm1 g) (Nat.cast_nonneg _)
      _ = (N₁ * μ : ℝ) * ∑ g, (m g : ℝ) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm2) (by positivity)
  have hbd : ∀ g (ω ω' : R.Pr.Outcome), (∀ j, j ≠ g → ω j = ω' j) →
      |(cntS R S z r ω : ℝ) - cntS R S z r ω'| ≤ m g := by
    intro g ω ω' h
    -- one direction
    have key : ∀ ω ω' : R.Pr.Outcome, (∀ j, j ≠ g → ω j = ω' j) → cntS R S z r ω ≤ cntS R S z r ω' + m g := by
      intro ω ω' h
      have h1 : (S.filter fun s => Succ R z r ω s) ⊆ (S.filter fun s => Succ R z r ω' s) ∪
          S.filter fun s => ∃ j, R.ix (z s j) = g := by
        intro s hs
        obtain ⟨h1, h2⟩ := mem_filter.1 hs
        by_cases h3 : ∃ j, R.ix (z s j) = g
        · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)
        · push Not at h3
          exact mem_union_left _ (mem_filter.2 ⟨h1, (succ_dep hR z r fun j => h _ (h3 j)).1 h2⟩)
      exact (card_le_card h1).trans (card_union_le _ _)
    have h1 : (cntS R S z r ω : ℝ) ≤ cntS R S z r ω' + m g := by exact_mod_cast key ω ω' h
    have h2 : (cntS R S z r ω' : ℝ) ≤ cntS R S z r ω + m g := by
      exact_mod_cast key ω' ω fun j hj => (h j hj).symm
    rw [abs_le]; constructor <;> linarith
  have hz0 : 0 < c / 2 * S.card := by positivity
  have h := Skel.mcDiarmid' R.Pr (fun ω => (cntS R S z r ω : ℝ)) (fun g => m g) hbd hsq hz0
  refine le_trans (R.Pr.prob_mono fun ω hω => ?_) (h.trans (le_of_eq ?_))
  · show c / 2 * S.card ≤ |(cntS R S z r ω : ℝ) - _|
    have h1 := neg_abs_le ((cntS R S z r ω : ℝ) - R.Pr.expect (fun ω => (cntS R S z r ω : ℝ)))
    have h2 : (cntS R S z r ω : ℝ) < c / 2 * S.card := hω
    linarith
  · have hNr : (0 : ℝ) < N₁ * μ := by exact_mod_cast hN
    congr 2
    field_simp
    ring

end Combined.Lev
