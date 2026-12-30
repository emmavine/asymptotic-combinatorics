module

public import Decomp.Absorb.Counts
public import Decomp.Absorb.Finite

@[expose] public section

/-!
# The random draw: definitions and numerical conditions
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function Filter Topology ArcMarginals Decomp.Color Decomp.Sector Realization Realization.Slicing Realization.Witness

noncomputable section

/-- The exponent of the size of the balls. -/
def bexp (F : ℝ) (j : ℕ) : ℝ := (F + 1) * j

/-- The exponent of the dependencies. -/
def rexp (R : ℕ) : ℝ := 3 * R + 8

/-- The numerical conditions for the draw. -/
structure Big (a F β θ C₀ C₃ ε L₁ A' : ℝ) (j R n : ℕ) : Prop where
  five : 5 ≤ n
  rounds : R + 1 ≤ n
  room : 2 * C₀ ^ 2 * (n : ℝ) ^ (θ - β) ≤ 1 / 2
  poly : C₀ * (n : ℝ) ^ θ ≤ n
  dense : (n : ℝ) ^ (-a / 1000) ≤ C₀⁻¹ * (n : ℝ) ^ (-β)
  half : (n : ℝ) ^ (-a / 1000) ≤ 1 / 2
  pair : |C₃| * (n : ℝ) ^ (-(1 / 2) : ℝ) + 3 * (n : ℝ) ^ (-A') ≤ (n : ℝ) ^ (-a / 2)
  mean : 2 * (n : ℝ) ^ (-A') ≤ (n : ℝ) ^ (-a / 4)
  exp : 2 * (n : ℝ) ^ (0 : ℝ) * Real.exp (-(n : ℝ) ^ ε) ≤ (n : ℝ) ^ (-0 : ℝ)
  risk : 1 * (n : ℝ) ^ (rexp R + bexp F j + 4) * Real.exp (-(n : ℝ) ^ ε) ≤ Real.exp (-(n : ℝ) ^ (ε / 2))
  back : 2 * (n : ℝ) ^ (-1 : ℝ) ≤ 3 / (4 * C₀ ^ 2) * (n : ℝ) ^ (-β)

lemma ev_big {a F β θ C₀ C₃ ε L₁ A' : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 4) (hβ : 0 < β) (hβa : β < a / 1000) (hθ : θ < β) (hC : 1 ≤ C₀) (hε : 0 < ε)
    (hA : 1 ≤ A') (j R : ℕ) : ∀ᶠ n : ℕ in atTop, Big a F β θ C₀ C₃ ε L₁ A' j R n := by
  have c0 : 0 < C₀ := by linarith
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop (R + 1), Sector.ev_pow (4 * C₀ ^ 2) (show θ - β < 0 by linarith),
    Sector.ev_pow C₀ (show θ < 1 by linarith), Sector.ev_pow C₀ (show -a / 1000 < -β by linarith), Sector.ev_pow 2 (show -a / 1000 < 0 by linarith),
    Sector.ev_pow (2 * |C₃|) (show (-(1 / 2) : ℝ) < -a / 2 by linarith), Sector.ev_pow 6 (show -A' < -a / 2 by linarith),
    Sector.ev_pow 2 (show -A' < -a / 4 by linarith), ev_exp_pow 2 0 0 hε, ev_exp_exp 1 (rexp R + bexp F j + 4) hε (show ε / 2 < ε by linarith),
    Sector.ev_pow (2 / (3 / (4 * C₀ ^ 2))) (show (-1 : ℝ) < -β by linarith)] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, h9, h10, h11, ?_⟩
  · rw [Real.rpow_zero] at h3; linarith
  · rwa [Real.rpow_one] at h4
  · rw [inv_mul_eq_div, le_div_iff₀ c0, mul_comm]; exact h5
  · rw [Real.rpow_zero] at h6; linarith
  · linarith
  · have h : 0 < 3 / (4 * C₀ ^ 2) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h, mul_comm ((n : ℝ) ^ (-β))] at h12
    exact h12

/-! ## Polynomial bounds -/

lemma arcBd_le {n d R : ℕ} (h5 : 5 ≤ n) (hR : R + 1 ≤ n) (hd : d ≤ n ^ 2) : arcBd d R ≤ n ^ (3 * R + 4) := by
  have p0 : 0 < n ^ 2 := by positivity
  have h1 : 4 * d + 1 ≤ n ^ 3 := by nlinarith
  calc arcBd d R ≤ (n ^ 3) ^ (R + 1) * n := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) hR
    _ = _ := by ring

lemma readBd_le {n d R : ℕ} (h5 : 5 ≤ n) (hR : R + 1 ≤ n) (hd : d ≤ n ^ 2) : readBd d R ≤ n ^ (3 * R + 5) := by
  have p0 : 0 < n ^ 2 := by positivity
  have h1 : 4 * d + 1 ≤ n ^ 3 := by nlinarith
  have h2 : (4 * d + 1) ^ R * (R + 1) ≤ (n ^ 3) ^ R * n := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) hR
  have h3 : 0 < (n ^ 3) ^ R * n := by positivity
  have h4 : 2 * (d + 1) ≤ 4 * n ^ 2 := by omega
  have h5' : 2 * (d + 1) * ((4 * d + 1) ^ R * (R + 1)) + 1 ≤ (4 * n ^ 2 + 1) * ((n ^ 3) ^ R * n) := by
    rw [add_mul, one_mul]; exact Nat.add_le_add (Nat.mul_le_mul h4 h2) h3
  calc readBd d R ≤ (4 * n ^ 2 + 1) * ((n ^ 3) ^ R * n) := h5'
    _ ≤ (n * n ^ 2) * ((n ^ 3) ^ R * n) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n ^ (3 * R + 4) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma pow_le_rpow {n x : ℕ} (h1 : 1 ≤ n) {r : ℕ} (h : x ≤ n ^ r) {e : ℝ} (he : (r : ℝ) ≤ e) : (x : ℝ) ≤ (n : ℝ) ^ e := by
  refine le_trans ?_ (Sector.rpow_mono h1 he)
  rw [Real.rpow_natCast]; exact_mod_cast h

/-! ## The outcome -/

section

variable {V U E κ : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
  {k : ℕ}

open Classical in
/-- The active places of a restriction, for a partial colouring and labels. -/
def act₀ (lev : V ⊕ U → Fin (k + 1)) (G : OGraph V E) (φ₀ : E → Option κ) (lab : (V ⊕ U) × κ → Name k) (c : κ) (t : Idx k) :
    Finset (Lev lev (lvl t) ⊕ Lev lev (lvl t + 1)) :=
  univ.filter fun z => ev lev t (pl lev (lvl t) z) (state (liftG U G) φ₀ c (pl lev (lvl t) z)) (lab (pl lev (lvl t) z, c))

/-- **The properties of the outcome** which are used in the sequel. `m` is the number of places of each level. -/
structure Drawn (a B D F ε L₁ α : ℝ) (nn : ℕ → ℕ) (n m : ℕ) (lev : V ⊕ U → Fin (k + 1)) (G : OGraph V E) (Y : κ → V ⊕ U → V ⊕ U → ℝ)
    (φ₀ : E → Option κ) (lab : (V ⊕ U) × κ → Name k) : Prop where
  proper : ∀ e f c, G.Adj e f → φ₀ e = some c → φ₀ f ≠ some c
  test : ∀ t : Centre κ lev, #{e ∈ touch lev Y (Mask.radius a B D) G t | φ₀ e = none} < ⌈(n : ℝ) ^ ε⌉₊
  restr : ∀ c t S, Mask.Near (stepBlk lev (Y c) (lvl t)) (Mask.radius a B D) ((n : ℝ) ^ (a / 10)) S (act₀ lev G φ₀ lab c t) →
    Mask.Restricted a B D F nn n (stepBlk lev (Y c) (lvl t)) (den k α t) (den k α t) S
  unc : (#{e | φ₀ e = none} : ℝ) ≤ m * (n : ℝ) ^ (-L₁)
  count : ∀ c i ν, OkAt i ν → |(cB (fun x => lev (.inl x)) (bx0 (fun x => lev (.inl x)) G (fun c x => lab (.inl x, c)) φ₀ c) i ν : ℝ) - m * dens k α ν| ≤
    m * (n : ℝ) ^ (-L₁)
  pairs : ∀ i c c', c ≠ c' → (m : ℝ) * (n : ℝ) ^ (-1 : ℝ) ≤
    #{e | lev (.inl (G.tail e)) = i + 1 ∧ lev (.inl (G.head e)) = i ∧ φ₀ e = some c ∧ ∀ f, G.Adj e f → φ₀ f ≠ some c'}

end

end

end Decomp.Absorb
