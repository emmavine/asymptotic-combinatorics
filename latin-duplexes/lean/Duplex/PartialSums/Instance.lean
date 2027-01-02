module

public import Duplex.PartialSums.Lemma
public import Duplex.Scales.Exponents

@[expose] public section

/-!
# The partial sums at the initial level

With `K = n ^ (2 s₀)`, at most `n * K` boxes, at most `16 K ^ 2` entries near a value and degrees at most `n ^ (1 - Δ)`,
all but `n / K ^ 2` entries are near a sum of at most `K ^ 18` disjoint entries off any list of at most `K ^ 27` letters.
-/

namespace Duplex.Sums
open Finset Scales
open scoped Classical

/-- The side of the grid of the initial level. -/
noncomputable def side (E : Exps) (n : ℕ) : ℝ := n ^ᵣ (2 * E.s₀)

variable {E : Exps} {n : ℕ} {η Q : ℝ}

/-- The numerical condition of the lemma, with `q = ⌈K ^ 7⌉`, `N = ⌈n / K ^ 2⌉` and `w = ⌊K ^ 27⌋`. -/
theorem numeric (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : 16 ≤ Q) {M₀ L₀ D₀ : ℕ}
    (hM : (M₀ : ℝ) ≤ n * side E n) (hL : (L₀ : ℝ) ≤ 16 * side E n ^ 2) (hD : (D₀ : ℝ) ≤ n ^ᵣ (1 - E.Δ)) :
    let q := ⌈side E n ^ 7⌉₊; let N := ⌈n / side E n ^ 2⌉₊; let w := ⌊side E n ^ 27⌋₊
    2 ≤ q ∧ 0 < N ∧ ((3 * (q - 1) + 1 : ℕ) : ℝ) ≤ side E n ^ 18 ∧
    ((M₀ * L₀ : ℕ) : ℝ) / (q * N) + ((M₀ * L₀ * D₀ : ℕ) : ℝ) / N ^ 2 *
      ((3 * (q - 1) + 1) * w + 3 * ((3 * (q - 1) + 1).choose 2 : ℕ)) < 1 := by
  intro q N w
  have hs : 1000 * η ≤ E.s₀ := by expo E
  have hη0 := h.eta
  have hqlow : n ^ᵣ (14 * E.s₀) ≤ q := h.ge_ceil (h.ge_pow 7 le_rfl (by push_cast; linarith)) le_rfl
  have hqup : (q : ℝ) ≤ n ^ᵣ (14 * E.s₀ + η) :=
    h.le_ceil (h.le_pow 7 le_rfl (h.pos _).le (by push_cast; linarith : _ ≤ 14 * E.s₀)) (by linarith) le_rfl
  have hNlow : n ^ᵣ (1 - 4 * E.s₀) ≤ N := h.ge_ceil (h.ge_div h.self.ge
    (h.le_pow 2 le_rfl (h.pos _).le (by push_cast; linarith : _ ≤ 4 * E.s₀)) (pow_pos (h.pos _) 2) le_rfl) le_rfl
  have hw : (w : ℝ) ≤ n ^ᵣ (54 * E.s₀) :=
    h.le_floor (h.le_pow 27 le_rfl (h.pos _).le (by push_cast; linarith)) (pow_pos (h.pos _) 27).le le_rfl
  have hq2 : (2 : ℝ) ≤ q := (h.two.trans (h.mono (by linarith))).trans hqlow
  have hq2' : 2 ≤ q := by exact_mod_cast hq2
  have hN0 : (0 : ℝ) < N := (h.pos _).trans_le hNlow
  have hr : ((3 * (q - 1) + 1 : ℕ) : ℝ) ≤ n ^ᵣ (14 * E.s₀ + 2 * η) := by
    have h1 : ((3 * (q - 1) + 1 : ℕ) : ℝ) ≤ 3 * q := by exact_mod_cast (by omega : 3 * (q - 1) + 1 ≤ 3 * q)
    exact h1.trans (h.le_const_mul (by linarith) hqup (Nat.cast_nonneg _) (by linarith))
  have hML : ((M₀ * L₀ : ℕ) : ℝ) ≤ n ^ᵣ (1 + 6 * E.s₀ + η) := by
    have h1 : (M₀ : ℝ) ≤ n ^ᵣ (1 + 2 * E.s₀) := hM.trans (h.le_mul h.self.le le_rfl (h.pos _).le le_rfl)
    have h2 : (L₀ : ℝ) ≤ n ^ᵣ (4 * E.s₀ + η) := hL.trans (h.le_const_mul hQ
      (h.le_pow 2 le_rfl (h.pos _).le (by push_cast; linarith : _ ≤ 4 * E.s₀)) (pow_pos (h.pos _) 2).le le_rfl)
    rw [Nat.cast_mul]
    exact h.le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
  have hfirst : ((M₀ * L₀ : ℕ) : ℝ) / (q * N) ≤ 1 / 4 := by
    refine (h.le_div hML (h.ge_mul hqlow hNlow le_rfl) le_rfl).trans ?_
    rw [one_div]
    exact h.le_inv_const (by linarith) (by norm_num) (by linarith)
  have hsum : ((3 * (q - 1) + 1 : ℕ) : ℝ) * w + 3 * ((3 * (q - 1) + 1).choose 2 : ℕ) ≤ n ^ᵣ (68 * E.s₀ + 6 * η) := by
    have h1 : (((3 * (q - 1) + 1).choose 2 : ℕ) : ℝ) ≤ n ^ᵣ (28 * E.s₀ + 4 * η) := by
      have h2 : (((3 * (q - 1) + 1).choose 2 : ℕ) : ℝ) ≤ ((3 * (q - 1) + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.choose_le_pow (3 * (q - 1) + 1) 2
      exact h2.trans (h.le_pow 2 hr (Nat.cast_nonneg _) (by push_cast; linarith))
    exact h.le_add (h.le_mul hr hw (Nat.cast_nonneg _) le_rfl)
      (h.le_const_mul (by linarith) h1 (Nat.cast_nonneg _) le_rfl) (by linarith) (by linarith)
  have hsecond : ((M₀ * L₀ * D₀ : ℕ) : ℝ) / N ^ 2 *
      (((3 * (q - 1) + 1 : ℕ) : ℝ) * w + 3 * ((3 * (q - 1) + 1).choose 2 : ℕ)) ≤ 1 / 4 := by
    have h1 : ((M₀ * L₀ * D₀ : ℕ) : ℝ) ≤ n ^ᵣ (2 + 6 * E.s₀ + η - E.Δ) := by
      rw [Nat.cast_mul]
      exact h.le_mul hML hD (Nat.cast_nonneg _) (by linarith)
    have h2 := h.le_div h1 (h.ge_pow 2 hNlow le_rfl) le_rfl
    refine (h.le_mul h2 hsum (by positivity) le_rfl).trans ?_
    rw [one_div]
    exact h.le_inv_const (by linarith) (by norm_num) (by push_cast; expo E)
  refine ⟨hq2', by exact_mod_cast hN0, hr.trans (h.ge_pow 18 le_rfl (by push_cast; linarith)), ?_⟩
  have e : ((3 * (q - 1) + 1 : ℕ) : ℝ) = 3 * ((q : ℝ) - 1) + 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  rw [e] at hsecond
  linarith

/-- **Partial sums, at the initial level.** The excluded entries do not depend on the list of forbidden letters. -/
theorem partialSums_scale (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : 16 ≤ Q)
    {I V G : Type} [Fintype I] [Fintype V] [AddCommGroup G] (letters : I → Finset V) (b : I → G) (near : Set G)
    {M₀ L₀ D₀ : ℕ} (box : G → Fin M₀) (hlet : ∀ i, (letters i).Nonempty ∧ #(letters i) ≤ 3)
    (hsymm : ∀ g ∈ near, -g ∈ near) (hbox : ∀ g h, box g = box h → g - h ∈ near)
    (hnear : ∀ g, #{i | b i - g ∈ near} ≤ L₀) (hdeg : ∀ v, #{i | v ∈ letters i} ≤ D₀)
    (hM : (M₀ : ℝ) ≤ n * side E n) (hL : (L₀ : ℝ) ≤ 16 * side E n ^ 2) (hD : (D₀ : ℝ) ≤ n ^ᵣ (1 - E.Δ)) :
    ∃ Bad : Finset I, (#Bad : ℝ) < n / side E n ^ 2 ∧ ∀ i ∉ Bad, ∀ W : Finset V, (#W : ℝ) ≤ side E n ^ 27 →
      ∃ J : Finset I, J.Nonempty ∧ (#J : ℝ) ≤ side E n ^ 18 ∧ (∀ j ∈ J, Disjoint (letters j) W) ∧
        (J : Set I).PairwiseDisjoint letters ∧ (∑ j ∈ J, b j) - b i ∈ near := by
  obtain ⟨hq, hN, hlen, hnum⟩ := numeric h hη hQ hM hL hD
  have main := partialSums I V G letters b near M₀ L₀ D₀ _ _ _ box hlet hsymm hbox hnear hdeg hq hN hnum
  refine ⟨_, Nat.lt_ceil.mp main, fun i hi W hW => ?_⟩
  by_contra hn
  refine hi (mem_filter.mpr ⟨mem_univ _, W, Nat.le_floor hW, fun J hJ hc hd hp hs => hn ⟨J, hJ, ?_, hd, hp, hs⟩⟩)
  exact (Nat.cast_le.mpr hc).trans hlen

end Duplex.Sums
