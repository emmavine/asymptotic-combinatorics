module

public import Duplex.Selection.Frame

@[expose] public section

/-!
# The stage of a population, and families of separated phases

`Spread j` is a family of `width ^ j` phases, far from each other, whose lifts are small on the current domain. Each reduction of the
set of centres multiplies the size of the family by `width`. By the count of separated phases there are less than `E.cuts` reductions.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {P : Pop n}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ}

/-- **The stage** of a population with a list. -/
theorem Sizes.stage (hP : Sizes K E P) (H : Setting K E η Q J h) (hc : Chain L (dom K P) (height E n) φ δ p) :
    Stage (frame K P) E η Q (E.γ / 2) (atom E η) J K.hot K.ref refGap φ δ p where
  large := H.large
  margin := H.margin
  valid := hP.frame_valid H
  v_nonneg := by
    have := H.eta
    unfold atom
    expo E
  hot := hP.hot H
  c_le := le_rfl
  steps := H.J_steps
  const₁ := H.const₁
  const₂ := H.const₂
  const₃ := H.const₃
  chain := hc

/-- The space of the small lifts. -/
abbrev small (K : Core L) (E : Exps) (P : Pop n) (δ : ℕ → Cell n → ℝ) (p : ℕ) : Submodule ℝ (Cell n → ℝ) :=
  (frame K P).plane δ p (n ^ᵣ (1 + E.γ))

/-- The projection of the direction on the principal domain. -/
def direction (K : Core L) (P : Pop n) (h : Cell n → ℝ) : Cell n → ℝ := proj L (live K P) (main K P) h

/-- **On the principal domain the members of the plane are multiples of the direction.** -/
theorem Sizes.line (hP : Sizes K E P) (H : Setting K E η Q J h) (hc : Chain L (dom K P) (height E n) φ δ p)
    {C₀ : Finset (Cell n)} (hC : Chain L C₀ (height E n) φ δ p) (T : Test L C₀ δ p (Scales.tiny n)) {s : ℝ} (hs : E.s₀ ≤ s)
    (hk : dom K P ⊆ T.kept (n ^ᵣ (-1 - s))) (hT : T.Holds (dom K P)) {z : Cell n → ℝ} (hz : z ∈ small K E P δ p) :
    ∃ c : ℝ, ∀ e ∈ main K P, z e = c * direction K P h e := by
  have hη := H.margin
  refine Frame.exists_multiple (F := frame K P) ((hP.stage H hc).plane_onD hC T hs hk hT (Submodule.span ℝ {direction K P h})
    (t := n ^ᵣ (1 + 2 * E.γ)) (H.large.mono (by expo E)) fun θ w h1 h2 => ?_) hz
  obtain ⟨c, hc⟩ := H.thin _ _ (hP.admits H) θ w h1 h2
  exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩

/-! ## Separated families -/

/-- The number of multiples for one reduction. -/
def width (E : Exps) (n : ℕ) : ℕ := ⌊n ^ᵣ E.l / (20 * E.cuts)⌋₊

/-- The maximum of the lifts. -/
def spot (E : Exps) (n : ℕ) : ℝ := n ^ᵣ (-E.s₀ + 2 * E.γ)

def Spread (L : Square n) (C : Finset (Cell n)) (E : Exps) (j : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (θ : I → Phase n) (z : I → Cell n → ℝ), Fintype.card I = width E n ^ j ∧
    (∀ a, Lift L C (j * spot E n) (θ a) (z a)) ∧ (∀ a, qnorm L C (z a) ≤ 3 * j * n ^ᵣ (1 + E.γ)) ∧
    ∀ a b, a ≠ b → ¬ Near (θ a - θ b)

theorem Spread.start (L : Square n) (C : Finset (Cell n)) (E : Exps) : Spread L C E 0 := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, by simp, fun _ => ⟨fun e _ => ?_, fun e _ => by simp⟩, fun _ => by simp,
    fun a b h => (h rfl).elim⟩
  simp [cellSum]

theorem Spread.mono {C C' : Finset (Cell n)} {j : ℕ} (hS : Spread L C E j) (hC : C' ⊆ C) : Spread L C' E j := by
  obtain ⟨I, i, θ, z, h1, h2, h3, h4⟩ := hS
  exact ⟨I, i, θ, z, h1, fun a => (h2 a).mono hC le_rfl, fun a => (qnorm_mono hC _).trans (h3 a), h4⟩

namespace Setting
variable (H : Setting K E η Q J h)
include H

theorem cuts_le : 20 * (E.cuts : ℝ) ≤ Q := by
  have h1 := H.const₄
  have h2 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  linarith

theorem cuts_eta : E.cuts * η ≤ 1 / 100 := by
  have h1 := H.margin
  have h5 : (E.cuts : ℝ) ≤ 4 ^ E.cuts := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have h6 := E.four_pow_le (j := E.cuts) (by omega)
  have h7 : (E.cuts : ℝ) * E.p ≤ E.u / 100 := (mul_le_mul_of_nonneg_right h5 E.rel.1.le).trans h6
  have h8 : (E.cuts : ℝ) * (1000 * η) ≤ E.cuts * E.p := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  expo E

/-- All the multiples of the maximum which occur are small. -/
theorem spot_small : E.cuts * spot E n ≤ n ^ᵣ (-E.b) := by
  have h1 := H.margin
  refine H.large.absorb ?_ (by expo E)
  have := H.cuts_le
  have h2 : (0 : ℝ) ≤ E.cuts := Nat.cast_nonneg _
  linarith

theorem small_hundred : n ^ᵣ (-E.b) ≤ 1 / 100 := by
  have h1 := H.margin
  rw [one_div (100 : ℝ)]
  exact H.large.le_inv_const (by linarith [H.Q_large]) (by norm_num) (by expo E)

theorem width_ge : n ^ᵣ (E.l - 2 * η) ≤ width E n := by
  have h1 := H.margin
  have h2 : (0 : ℝ) < E.cuts := by exact_mod_cast E.cuts_pos
  refine H.large.ge_floor (a := E.l - η) (H.large.ge_div le_rfl (H.cuts_le.trans H.large.const) (by positivity) le_rfl) ?_ ?_ <;> expo E

/-- **There are less than `E.cuts` reductions.** -/
theorem not_spread {C : Finset (Cell n)} (hC : Hot L K.hot C (n ^ᵣ (-(E.γ / 2)))) : ¬ Spread L C E E.cuts := by
  rintro ⟨I, i, θ, z, h1, h2, -, h4⟩
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h0 => by
    have := H.steps
    rw [h0] at this
    norm_num at this
  have h5 := hC.card_le_family θ (fun a => ?_) h4 hJ (steps_ok hL H.const₁ H.J_steps)
  · rw [h1] at h5
    push_cast at h5
    have h6 : n ^ᵣ (3 / 2) ≤ (width E n : ℝ) ^ E.cuts := hL.ge_pow _ H.width_ge (by
      have h7 := E.cuts_mul
      have h8 := H.cuts_eta
      linarith)
    have h7 := hL.absorb (a := 1) (b := 1 + η) H.const₂ le_rfl
    rw [← hL.self] at h7
    have h8 := hL.absorb (C := 2) (a := 1 + η) (b := 3 / 2) (by linarith [H.Q_large]) (by expo E)
    linarith [hL.pos (1 + η)]
  · refine (IsLift.of_lift (h2 a)).cost_le.trans ((norm₁_le_card (M := n ^ᵣ (-(E.γ / 2))) (hL.pos _).le fun e he => ?_).trans_eq (mul_comm _ _))
    exact ((h2 a).le e he).trans (H.spot_small.trans (hL.mono (by expo E)))

end Setting

/-- **A reduction multiplies the family.** The multiples `y` are separated on the old domain and small on the new one. -/
theorem Spread.extend (H : Setting K E η Q J h) {F : Frame n} {ρ : Cell n → ℝ} {g κ : ℝ} (hF : F.Valid ρ g κ) {C : Finset (Cell n)}
    (hC : C ⊆ F.C) {j : ℕ} (hj : j < E.cuts) (hS : Spread F.L F.C E j) {ζ : Fin (width E n) → Phase n}
    {y : Fin (width E n) → Cell n → ℝ} (h1 : ∀ q, Lift F.L F.C (spot E n) (ζ q) (y q))
    (h2 : ∀ q, qnorm F.L C (y q) ≤ 3 * n ^ᵣ (1 + E.γ))
    (h3 : ∀ q q', q ≠ q' → (10 * E.cuts - 4) * n ^ᵣ (1 + E.γ) ≤ qnorm F.L F.C (y q - y q')) : Spread F.L C E (j + 1) := by
  obtain ⟨I, i, θ, z, h4, h5, h6, h7⟩ := hS
  have h0 : 0 < n ^ᵣ (1 + E.γ) := H.large.pos _
  have hs : 0 ≤ spot E n := (H.large.pos _).le
  have hj' : (j : ℝ) + 1 ≤ E.cuts := by exact_mod_cast hj
  have hl (a : I × Fin (width E n)) : Lift F.L F.C ((j + 1 : ℕ) * spot E n) (θ a.1 + ζ a.2) (z a.1 + y a.2) := by
    have := (h5 a.1).add (h1 a.2)
    refine this.mono subset_rfl (le_of_eq ?_)
    push_cast
    ring
  refine ⟨I × Fin (width E n), inferInstance, fun a => θ a.1 + ζ a.2, fun a => z a.1 + y a.2, ?_, fun a => (hl a).mono hC le_rfl,
    fun a => ?_, ?_⟩
  · rw [Fintype.card_prod, h4, Fintype.card_fin, pow_succ]
  · refine (map_add_le_add _ _ _).trans ((add_le_add ((qnorm_mono hC _).trans (h6 a.1)) (h2 a.2)).trans_eq ?_)
    push_cast
    ring
  · rintro ⟨a, q⟩ ⟨a', q'⟩ hne
    by_cases hq : q = q'
    · subst hq
      have h8 : a ≠ a' := fun h => hne (by rw [h])
      simpa using h7 a a' h8
    · have h8 : ((j + 1 : ℕ) : ℝ) * spot E n ≤ 1 / 100 := by
        push_cast
        exact (mul_le_mul_of_nonneg_right hj' hs).trans (H.spot_small.trans H.small_hundred)
      refine hF.far_of_sect_ne ((hl (a, q)).mono subset_rfl h8) ((hl (a', q')).mono subset_rfl h8) fun h9 => ?_
      have h10 := hF.sect_eq_zero.mp (by rw [map_sub, h9, sub_self] : F.sect ((z a + y q) - (z a' + y q')) = 0)
      have h11 : y q - y q' = ((z a + y q) - (z a' + y q')) - (z a - z a') := by abel
      have h12 := h3 q q' hq
      have h13 : qnorm F.L F.C (y q - y q') ≤ 0 + (3 * j * n ^ᵣ (1 + E.γ) + 3 * j * n ^ᵣ (1 + E.γ)) := by
        rw [h11]
        refine (map_sub_le_add _ _ _).trans (add_le_add h10.le ((map_sub_le_add _ _ _).trans (add_le_add (h6 a) (h6 a'))))
      nlinarith

end

end Duplex.Selection
