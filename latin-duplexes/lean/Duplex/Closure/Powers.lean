module

public import Duplex.Closure.Line

@[expose] public section

/-!
# The closure with powers of the order

The cost is `n ^ (1 + τ)`, the phases of the list are at most `n ^ (-a)` on the domain, a star is removed when it lost more than
`n ^ (1 - β)` cells, and a mask has at most `n ^ 0.40` stars and `n ^ 1.40` cells. Both uses have `0.52 ≤ a ≤ 0.60`.
-/

namespace Duplex.Closure
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ} {L : Square n} {D D₀ R : Finset (Cell n)} {act act₀ hot A X : Finset (Letter n)} {ρ : Cell n → ℝ}
  {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p J : ℕ} {η Q a τ β c : ℝ}

theorem boundP_ref : boundP refGap = 210000001 := by
  rw [boundP, bound, refGap]
  norm_num

/-- The output of the closure, with powers of `n`. -/
structure Output (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (ρ : Cell n → ℝ) (hot : Finset (Letter n))
    (a τ c : ℝ) (φ : ℕ → Phase n) (δ : ℕ → Cell n → ℝ) (p : ℕ) : Prop where
  closed : Closed L act D ρ refGap hot (n ^ᵣ (-c)) (n ^ᵣ (-a)) (n ^ᵣ (1 + τ)) (n ^ᵣ 0.40) (n ^ᵣ 1.40) φ δ p
  length : (p : ℝ) < 4 * Real.log n

/-- The numerical hypotheses on the exponents and on the constant `Q`. -/
structure Range (η Q a τ c : ℝ) (J : ℕ) : Prop where
  eta : 10 ^ 7 * η ≤ 1
  low : 0.52 ≤ a
  high : a ≤ 0.60
  cost : 0 ≤ τ
  cost_le : τ ≤ 1 / 10 ^ 5
  gain_le : c ≤ 0.009
  const : 10 ^ 11 ≤ Q
  steps : 10 ^ 13 * (J : ℝ) ≤ Q
  words : 8 * 12 ^ J ≤ Q
  gain : 1 ≤ J * (c - η)

namespace Range

variable (hr : Range η Q a τ c J)
include hr

theorem J_pos : 0 < J := Nat.pos_of_ne_zero fun h0 => by
  have := hr.gain
  rw [h0] at this
  norm_num at this

theorem eta_lt : η < c := by
  by_contra! h1
  have h2 : (J : ℝ) * (c - η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  linarith [hr.gain]

end Range

/-- The logarithmic length, as a small power. -/
theorem length_pow (hL : Large η Q n) (hQ : 10 ^ 11 ≤ Q) : 4 * Real.log n + 1 ≤ n ^ᵣ (2 * η) := by
  have h1 := hL.absorb (a := η) (b := 2 * η) (C := 4) (by linarith) (by linarith)
  linarith [hL.log]

/-- **The closure, with powers of `n`.** -/
theorem exists_output (hL : Large η Q n) (hr : Range η Q a τ c J) (hβ : η ≤ β) (hβ' : β ≤ 0.005)
    (hD : Duplex.Dense L act₀ D₀ ρ refGap) (hh : Hot L hot D₀ (n ^ᵣ (-c - η)))
    (hroom : ∀ v ∈ act₀, ∑ e with v ∈ latin L e ∧ e ∉ D₀, ρ e ≤ refGap * n / 40)
    (hmany : ∀ i, 0.6 * (n : ℝ) ≤ #{v ∈ act₀ | v.1 = i}) :
    ∃ (R : Finset (Cell n)) (X : Finset (Letter n)) (φ : ℕ → Phase n) (δ : ℕ → Cell n → ℝ) (p : ℕ),
      X ⊆ act₀ ∧ Even X ∧ (#R : ℝ) ≤ n ^ᵣ (1 + a + 0.01) ∧ (#X : ℝ) ≤ n ^ᵣ (a + 0.02) ∧
      (∀ v ∈ act₀, v ∉ X → (#{e ∈ R | v ∈ latin L e} : ℝ) ≤ n ^ᵣ (1 - β)) ∧
      (∀ v ∈ act₀ \ X, ∑ e with v ∈ latin L e ∧ e ∉ mask L D₀ R X, ρ e ≤ refGap * n / 20) ∧
      Output L (act₀ \ X) (mask L D₀ R X) ρ hot a τ c φ δ p := by
  obtain ⟨hη, ha, ha', hτ, hτ', hc', hQ, hQ1, hQ2, hJ⟩ := id hr
  have hJ0 := hr.J_pos
  have hcη := hr.eta_lt
  have hη0 := hL.eta
  have hn := hL.n_pos
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlog := hL.log_nonneg
  let N := ⌈4 * Real.log n⌉₊
  have hN : (N : ℝ) ≤ n ^ᵣ (2 * η) := (Nat.ceil_lt_add_one (by positivity)).le.trans (length_pow hL hQ)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hpow : 8 * 12 ^ J * (n : ℝ) < 2 ^ N := by
    by_contra! h1
    exact absurd (hL.length_lt (by linarith) (by positivity) hQ2 h1) (not_lt.mpr (Nat.le_ceil _))
  -- the cells of one step, and of all steps
  have hT : n ^ᵣ (1 + τ) / n ^ᵣ (-a) = n ^ᵣ (1 + a + τ) := by rw [hL.div]; congr 1; ring
  have hK : n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a) ≤ n ^ᵣ (1 + a + τ + η) := by
    rw [hT]
    exact hL.le_add (a := 1 + a + τ) (b := 1 + a + τ) (hL.mono (by linarith)) le_rfl le_rfl le_rfl
  have hK0 : 0 ≤ n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a) := by positivity
  have hNK : N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a)) ≤ n ^ᵣ (1 + a + τ + 3 * η) := hL.le_mul hN hK hK0 (by linarith)
  have hlac : 3 * (N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a))) / n ^ᵣ (1 - β) ≤ n ^ᵣ (a + 0.006) :=
    hL.le_div (hL.le_const_mul (by linarith) hNK (by positivity) le_rfl) le_rfl (by linarith)
  have hNm : N * n ^ᵣ 0.40 ≤ n ^ᵣ (a + 0.006) := hL.le_mul hN le_rfl (hL.pos _).le (by linarith)
  have hM : N * n ^ᵣ 0.40 + 3 * (N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a))) / n ^ᵣ (1 - β) ≤ n ^ᵣ (a + 0.007) :=
    hL.le_add hNm hlac (by linarith) (by linarith)
  have hM0 : 0 ≤ N * n ^ᵣ 0.40 + 3 * (N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a))) / n ^ᵣ (1 - β) := by positivity
  have h3M : 3 * (N * n ^ᵣ 0.40 + 3 * (N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a))) / n ^ᵣ (1 - β)) ≤ n ^ᵣ (a + 0.008) :=
    hL.le_const_mul (by linarith) hM hM0 (by linarith)
  have hsmall : n ^ᵣ (a + 0.02) ≤ n / 10 ^ 11 := by
    have h1 := hL.absorb (a := a + 0.02) (b := 1) hQ (by linarith)
    rw [← hL.self] at h1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hlacs : n ^ᵣ (1 - β) ≤ n / 10 ^ 11 := by
    have h1 := hL.absorb (a := 1 - β) (b := 1) hQ (by linarith)
    rw [← hL.self] at h1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hlost : n ^ᵣ (-c - η) + (N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a)) +
      3 * (N * n ^ᵣ 0.40 + 3 * (N * (n ^ᵣ 1.40 + n ^ᵣ (1 + τ) / n ^ᵣ (-a))) / n ^ᵣ (1 - β)) * n) / n ^ 2 ≤ n ^ᵣ (-c) := by
    refine hL.le_add (b := -0.3) le_rfl (hL.le_div (a := 1.7) (b := 2) (hL.le_add (a := 1.65) (b := 1.65) ?_ ?_ ?_ ?_) ?_ ?_) ?_ ?_
    · exact hNK.trans (hL.mono (by linarith))
    · have h1 := mul_le_mul_of_nonneg_right h3M hn.le
      refine h1.trans ?_
      nth_rw 2 [hL.self]
      rw [hL.mul]
      exact hL.mono (by linarith)
    · linarith
    · linarith
    · rw [hL.npow 2]
      norm_num
    · norm_num
    · linarith
    · linarith
  have hsteps := steps_ok hL hQ1 hJ
  obtain ⟨p, φ, δ, R, X, hp, hs, hcl⟩ := exists_closure (act₀ := act₀) (lac := n ^ᵣ (1 - β)) hh hD.inside (hL.pos (-a))
    (hL.pos (1 - β)) (hL.pos 0.40).le (hL.pos 1.40).le (hL.pos (1 + τ)).le hJ0 hpow
    (hL.le_mul hN le_rfl (hL.pos _).le (by linarith)) hsteps hlost fun i => by
      refine hM.trans (le_trans ?_ (hmany i))
      have h1 := hL.mono (a := a + 0.007) (b := a + 0.02) (by linarith)
      linarith
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast hp.le
  have hR : (#R : ℝ) ≤ n ^ᵣ (1 + a + 0.01) := by
    refine hs.cells.trans ((mul_le_mul_of_nonneg_right hpN hK0).trans (hNK.trans (hL.mono (by linarith))))
  have hX : (#X : ℝ) ≤ n ^ᵣ (a + 0.02) := by
    refine (hs.stars_le (hL.pos _)).trans (le_trans ?_ (h3M.trans (hL.mono (by linarith))))
    have h1 := hs.cells
    have h2 := hL.pos (1 - β)
    gcongr
    exact h1.trans (by gcongr)
  have hroom' : ∀ v ∈ act₀ \ X, ∑ e with v ∈ latin L e ∧ e ∉ mask L D₀ R X, ρ e ≤ refGap * n / 20 := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    refine (loss_mask hD.square hD.nonneg hD.le R X h2).trans ?_
    have h3 := hroom v h1
    have h4 := hs.light h1 h2
    rw [refGap] at h3 ⊢
    linarith
  refine ⟨R, X, φ, δ, p, hs.sub, hs.even, hR, hX, fun v hv h1 => hs.light hv h1, hroom', ⟨⟨?_, ?_, hs.chain, hs.cheap, hcl,
    (hL.pos _).le, ?_, hL.pos _, (hL.pos _).le, (hL.pos _).le⟩, Nat.lt_ceil.mp hp⟩⟩
  · refine hD.mask sdiff_subset (fun e he v hv => ?_) (fun i => ?_) fun v hv => (hroom' v hv).trans ?_
    · exact mem_sdiff.mpr ⟨hD.inside e (mask_sub _ _ _ _ he) hv, fun hA => disjoint_left.mp (mem_mask.mp he).2.2 hv hA⟩
    · have h1 : (#{v ∈ act₀ | v.1 = i} : ℝ) ≤ #{v ∈ act₀ \ X | v.1 = i} + #X := by
        exact_mod_cast (card_le_card fun v hv => by
          simp only [mem_union, mem_filter, mem_sdiff] at hv ⊢
          tauto).trans (card_union_le _ _)
      linarith [hmany i]
    · rw [refGap]
      linarith
  · exact hs.isHot hh hp.le (hL.pos _) (hL.pos _).le hK0 hlost
  · rw [boundP_ref]
    have h1 : (p : ℝ) * n ^ᵣ (-a) ≤ n ^ᵣ (-0.5) := hL.le_mul (hpN.trans hN) le_rfl (hL.pos _).le (by linarith)
    have h2 := hL.le_inv_const (a := -0.5) hQ (by norm_num) (by linarith)
    norm_num at h2 ⊢
    linarith

end

end Duplex.Closure
