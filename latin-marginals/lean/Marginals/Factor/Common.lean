module

public import Marginals.Factor.Assembly

@[expose] public section

/-!
# Facts shared by several steps (all proved)

Bounds on `tail` and `dens`, effect of one draw on `dens`, mean of a function of the partner of a vertex, degrees of the graph of
free edges.  The facts on `env`, `corr` (`Marginals.Full.env_step`, `corr_le`, ...) and `exp_mean_le`, `line_step`, `line_pot`,
`correction`, `exists_law` are used as they are, with `n = 2 h`.
-/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ} {S : Setup} {a₀ ω₀ : ℝ} {Y : Vtx h → Vtx h → ℕ → ℝ} {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ}

theorem free_symm (hσ : Compatible σ k) {x u : Vtx h} (hf : Free σ k x u) : Free σ k u x :=
  ⟨hf.1.symm, fun j hj e => hf.2 j hj (by rw [← e]; exact ((hσ j hj).1 u).2)⟩

theorem tail_succ (Y : Vtx h → Vtx h → ℕ → ℝ) (t : Vtx h → Vtx h → ℝ) {m : ℕ} (hk : k < m) (x u : Vtx h) :
    tail Y t m k x u = Y x u k + tail Y t m (k + 1) x u := by
  unfold tail; rw [sum_eq_sum_Ico_succ_bot hk]; ring

/-- The densities are at most `1 / γ`. -/
theorem gamma_le_tail (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (k : ℕ) (x u : Vtx h) :
    S.γ ≤ tail Y S.tgt S.m k x u := by
  have h1 : S.γ ≤ S.tgt x u := by
    unfold Setup.tgt target; split_ifs
    · exact le_rfl
    · exact H.gamma_le
  have h2 : 0 ≤ ∑ j ∈ Ico k S.m, Y x u j := sum_nonneg fun j hj => weight_nonneg H hY (mem_Ico.1 hj).2 x u
  unfold tail; linarith

theorem s_le_tail (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (k : ℕ) (x u : Vtx h) :
    S.P.s ≤ tail Y S.tgt S.m k x u := H.s_le.trans (gamma_le_tail H hY k x u)

theorem tail_le_one (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (k : ℕ) {x u : Vtx h} (hx : x ≠ u) :
    tail Y S.tgt S.m k x u ≤ 1 := by
  have h1 := hY.cell x u hx
  have h2 : ∑ j ∈ Ico k S.m, Y x u j ≤ ∑ j ∈ range S.m, Y x u j := by
    rw [range_eq_Ico]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le k) le_rfl)
      fun j hj _ => weight_nonneg H hY (mem_Ico.1 hj).2 x u
  unfold tail; linarith

theorem dens_self (Y : Vtx h → Vtx h → ℕ → ℝ) (t : Vtx h → Vtx h → ℝ) (m : ℕ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ)
    (x : Vtx h) : dens Y t m σ k x x = 0 := by simp [dens, Free]

theorem dens_nonneg (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (x u : Vtx h) :
    0 ≤ dens Y S.tgt S.m σ k x u := by
  have := H.gamma_pos.trans_le (gamma_le_tail H hY k x u)
  unfold dens; split_ifs <;> positivity

theorem dens_le_gamma (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (x u : Vtx h) :
    dens Y S.tgt S.m σ k x u ≤ 1 / S.γ := by
  have := H.gamma_pos
  unfold dens; split_ifs
  · exact one_div_le_one_div_of_le this (gamma_le_tail H hY k x u)
  · positivity

theorem dens_le (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (x u : Vtx h) :
    dens Y S.tgt S.m σ k x u ≤ 1 / S.P.s :=
  (dens_le_gamma H hY x u).trans (one_div_le_one_div_of_le H.pars.s_pos H.s_le)

theorem one_le_dens (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) {x u : Vtx h} (hf : Free σ k x u) :
    1 ≤ dens Y S.tgt S.m σ k x u := by
  have h1 := H.gamma_pos.trans_le (gamma_le_tail H hY k x u)
  rw [dens, if_pos hf, le_div_iff₀ h1, one_mul]
  exact tail_le_one H hY k hf.1

theorem dens_symm (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hσ : Compatible σ k) (x u : Vtx h) :
    dens Y S.tgt S.m σ k x u = dens Y S.tgt S.m σ k u x := by
  have ht : tail Y S.tgt S.m k x u = tail Y S.tgt S.m k u x := by
    simp only [tail, Setup.tgt, target, eq_comm (a := x.2), hY.symm x u]
  by_cases hf : Free σ k x u
  · rw [dens, dens, if_pos hf, if_pos (free_symm hσ hf), ht]
  · rw [dens, dens, if_neg hf, if_neg fun hf' => hf (free_symm hσ hf')]

/-- Probability, up to the correction, that an edge is used at time `k`. -/
theorem use_nonneg (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (x u : Vtx h) :
    0 ≤ Y x u k * dens Y S.tgt S.m σ k x u := mul_nonneg (weight_nonneg H hY hk x u) (dens_nonneg H hY x u)

theorem use_le (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (x u : Vtx h) :
    Y x u k * dens Y S.tgt S.m σ k x u ≤ S.P.ω / S.P.s := by
  calc _ ≤ S.P.ω * (1 / S.P.s) :=
        mul_le_mul (hY.upper x u k hk) (dens_le H hY x u) (dens_nonneg H hY x u) H.pars.omega_nonneg
    _ = _ := by ring

theorem use_le_half (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (x u : Vtx h) :
    Y x u k * dens Y S.tgt S.m σ k x u ≤ 1 / 2 := by
  have hs := H.pars.s_pos
  refine (use_le H hY hk x u).trans ?_
  rw [div_le_iff₀ hs]; linarith [H.pars.omega_half]

/-- Effect of one draw on the densities. -/
theorem dens_update (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) (τ : Equiv.Perm (Vtx h))
    (x u : Vtx h) : dens Y S.tgt S.m (Function.update σ k τ) (k + 1) x u =
      if τ x = u then 0 else dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) := by
  have h1 := H.gamma_pos.trans_le (gamma_le_tail H hY k x u)
  have h2 := H.gamma_pos.trans_le (gamma_le_tail H hY (k + 1) x u)
  by_cases hτ : τ x = u
  · rw [if_pos hτ, dens, if_neg fun hf => ((free_succ_update τ x u).1 hf).2 hτ]
  · rw [if_neg hτ]
    by_cases hf : Free σ k x u
    · rw [dens, if_pos ((free_succ_update τ x u).2 ⟨hf, hτ⟩), dens, if_pos hf]
      have h3 : tail Y S.tgt S.m (k + 1) x u = tail Y S.tgt S.m k x u - Y x u k := by rw [tail_succ Y S.tgt hk]; ring
      rw [h3] at h2 ⊢
      have h4 : 1 - Y x u k * (1 / tail Y S.tgt S.m k x u) =
          (tail Y S.tgt S.m k x u - Y x u k) / tail Y S.tgt S.m k x u := by field_simp
      rw [h4]
      field_simp
    · rw [dens, if_neg fun hf' => hf ((free_succ_update τ x u).1 hf').1, dens, if_neg hf, zero_div]

/-- Mean of a function of the partner of `x`. -/
theorem IsDraw.mean {δ : ℝ} {f : Vtx h → Vtx h → ℝ} {p : Equiv.Perm (Vtx h) → ℝ} (hp : IsDraw S Y σ k δ f p) (x : Vtx h)
    (F : Vtx h → ℝ) : ∑ τ, p τ * F (τ x) = ∑ u, (Y x u k * dens Y S.tgt S.m σ k x u + f x u) * F u := by
  simp_rw [← hp.marginal, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  simp [ite_mul]

/-- The graph of free edges is regular. -/
theorem card_free (hσ : Compatible σ k) (x : Vtx h) : (univ.filter fun u => Free σ k x u).card = 2 * h - 1 - k := by
  have h1 : (univ.filter fun u => Free σ k x u) = (univ.erase x) \ (range k).image fun j => σ j x := by
    ext u
    rw [mem_filter, mem_sdiff, mem_image, mem_erase]
    simp only [Free, mem_univ, true_and, and_true, mem_range, not_exists, not_and]
    exact and_congr_left fun _ => ne_comm
  have h2 : ((range k).image fun j => σ j x).card = k := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have hi := mem_range.1 hi; have hj := mem_range.1 hj
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact absurd e (((hσ j hj).2 x).2 i hl)
    · rfl
    · exact absurd e.symm (((hσ i hi).2 x).2 j hl)
  have h3 : ((range k).image fun j => σ j x) ⊆ univ.erase x := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
    exact mem_erase.2 ⟨((hσ j (mem_range.1 hj)).1 x).1, mem_univ _⟩
  rw [h1, card_sdiff_of_subset h3, h2, card_erase_of_mem (mem_univ _)]
  simp [mul_comm]

end Marginals.Factor
