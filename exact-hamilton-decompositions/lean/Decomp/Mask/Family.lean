module

public import Decomp.Mask.Transfer

@[expose] public section

/-!
# Polynomially many restrictions for one and the same final law

This is the form in which the restriction theorem is used by the placement and by the absorption: the sectors, the densities and the
random sets may be different, but they are functions of the same independent variables, and other tests may be added.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

lemma Near.mono_radius {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} (hY : Bistochastic₂ Y) {j j' : ℕ}
    (hj : j ≤ j') {r r' : ℝ} (hr : r' ≤ r) {S S₁ : Finset (α ⊕ β)} (h : Near Y j' r' S S₁) : Near Y j r S S₁ := fun x =>
  (Nat.cast_le.2 (card_le_card fun _ hy => mem_filter.2 ⟨mem_univ _, ball_mono hY hj x (mem_filter.1 hy).2.1, (mem_filter.1 hy).2.2⟩)).trans
    ((h x).trans hr)

lemma passes_sigma {P : FinProd} {κ : Type} [Fintype κ] [DecidableEq κ] {Te : κ → Tests P} {J : P.Outcome × P.Outcome × Finset P.ι → ℝ}
    (h : Passes J (Tests.sigma Te)) (k : κ) : Passes J (Te k) := fun o ho t => h o ho ⟨k, t⟩

/-- **Many restrictions at once**, together with other tests `Te₀`. The exponents `e, ρ` of the final law are chosen before `nn`. Other
statements "after the tests" (`slow_forms`, `global_count`) can be applied to the same law `J`. -/
theorem restriction_family (a B D F A E ρ₁ c e₀ ρ₀ L : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 4) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F)
    (hA : B + D + 2 * a < A) (hE : 0 ≤ E) (hρ₁ : 0 < ρ₁) (hc : 0 ≤ c) (hρ₀ : 0 < ρ₀) (hL : 0 ≤ L) :
    ∃ e ρ : ℝ, 0 ≤ e ∧ 0 < ρ ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : FinProd) (κ : Type) [Fintype κ] [DecidableEq κ],
      (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ c → ∀ (α β : κ → Type) [∀ k, Fintype (α k)] [∀ k, Fintype (β k)] [∀ k, DecidableEq (α k)]
        [∀ k, DecidableEq (β k)] (Y : ∀ k, α k → β k → ℝ), (∀ k, IsSector a B D F nn n (Y k)) → ∀ p₀ pₛ : κ → ℝ,
        (∀ k, (n : ℝ) ^ (-a / 1000) ≤ pₛ k ∧ pₛ k ≤ p₀ k ∧ p₀ k ≤ 1) → ∀ (act : ∀ k, P.Outcome → Finset (α k ⊕ β k))
          (reads : ∀ k, α k ⊕ β k → Finset P.ι), (∀ k, MaskData a A E ρ₁ n (Y k) P (act k) (reads k) (p₀ k)) →
          ∀ Te₀ : Tests P, PolyTests e₀ ρ₀ n Te₀ → ∃ J, PolyLaw e ρ n P J ∧ Passes J Te₀ ∧
            finalProb J (fun ω => ¬ ∀ k S, Near (Y k) (radius a B D) ((n : ℝ) ^ (a / 10)) S (act k ω) →
              Restricted a B D F nn n (Y k) (p₀ k) (pₛ k) S) ≤ (n : ℝ) ^ (-L) := by
  obtain ⟨Et, ρ₂, Et0, hρ₂, ht⟩ := restrictionTheorem a B D F A E ρ₁ ha ha1 hB hD hF hA hE hρ₁
  set e₁ := max Et e₀ with he₁
  set r := min ρ₂ ρ₀ with hr
  have r0 : 0 < r := lt_min hρ₂ hρ₀
  have e0 : 0 ≤ max e₁ 0 + 1 := by positivity
  refine ⟨max e₁ 0 + 1, r / 2, e0, by positivity, fun nn => ?_⟩
  obtain ⟨n₁, h₁⟩ := ht (max e₁ 0 + 1) (r / 2) (L + c) e0 (by positivity) (by linarith) nn
  obtain ⟨n₂, h₂⟩ := polyTests_sigma e₁ (c + 1) r0 (show r / 2 < r by linarith)
  obtain ⟨n₃, h₃⟩ := exists_final e₁ (show 0 < r / 2 by positivity)
  refine ⟨max 2 (max n₁ (max n₂ n₃)), fun n hn P κ _ _ hκ α β _ _ _ _ Y hY p₀ pₛ hp act reads H Te₀ hTe₀ => ?_⟩
  have g0 : 2 ≤ n := (le_max_left _ _).trans hn
  have g1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g2 : n₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have g3 : n₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n1 : 1 ≤ n := by omega
  have key := fun k => h₁ n g1 (α k) (β k) (Y k) (hY k) (p₀ k) (pₛ k) (hp k).1 (hp k).2.1 (hp k).2.2 P (act k) (reads k) (H k)
  choose Te hTe hfin using key
  set Tall : Option κ → Tests P := fun o => o.elim Te₀ Te with hTall
  have cardκ : (Fintype.card (Option κ) : ℝ) ≤ (n : ℝ) ^ (c + 1) := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast g0
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow (by linarith) hc
    rw [Fintype.card_option, Real.rpow_add (by linarith), Real.rpow_one]
    push_cast
    nlinarith
  have all : PolyTests e₁ (r / 2) n (Tests.sigma Tall) := h₂ n g2 P (Option κ) Tall cardκ fun o => by
    cases o with
    | none => exact hTe₀.mono n1 (le_max_right _ _) (min_le_right _ _)
    | some k => exact (hTe k).mono n1 (le_max_left _ _) (min_le_left _ _)
  obtain ⟨J, hJ, hpass⟩ := h₃ n g3 P _ all
  refine ⟨J, hJ, passes_sigma hpass none, ?_⟩
  have each := fun k => hfin k J hJ (passes_sigma hpass (some k))
  obtain ⟨s, G, _, _, _, _, R⟩ := hJ
  refine (finalProb_mono R.nonneg fun o _ h => ?_).trans ((finalProb_exists R.nonneg _).trans ((sum_le_sum fun k _ => each k).trans ?_))
  · push Not at h ⊢
    exact h
  · rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hκ (rpow_pos n1 _).le).trans (le_of_eq ?_)
    rw [rpow_mul_rpow n1]; congr 1; ring

end

end Decomp.Mask
