module

public import Duplex.Selection.Build
public import Duplex.Selection.Rare
public import Duplex.Closure.Free

@[expose] public section

/-!
# The selection in all the cases of the core

There is one choice of the constants `J`, `η`, `Q` for the three sets of exponents. `Outcome` lists the four cases: one direction, a
reserve of cold cells, and the free case without or with a letter which has many rare options. `exists_outcome` gives one of them from
the core.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

/-! ## The constants -/

/-- The conditions on the constants for one set of exponents. -/
structure Params (E : Exps) (η Q : ℝ) (J : ℕ) : Prop where
  margin : 10 ^ 6 * η ≤ E.p
  steps : 4 ≤ J * E.γ
  const₁ : 10 ^ 13 * (J : ℝ) ≤ Q
  const₂ : 8 * 12 ^ J ≤ Q
  const₃ : 1000 * boundP refGap ≤ Q
  const₄ : E.top + 20 * E.cuts + 10 ^ 9 ≤ Q

/-- The set of exponents of a case. -/
def exps (N₀ : ℕ) : Fin 3 → Exps := ![Exps.first N₀, Exps.second N₀, Exps.third N₀]

/-- **One choice of the constants**, above any bound which depends on `J`. -/
theorem exists_params (N₀ : ℕ) (Q₀ : ℕ → ℝ) : ∃ (J : ℕ) (η Q : ℝ), Q₀ J ≤ Q ∧ (∀ a, Params (exps N₀ a) η Q J) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Large η Q n := by
  let j (a : Fin 3) : ℕ := ⌈4 / (exps N₀ a).γ⌉₊
  let J := j 0 + j 1 + j 2
  let c (a : Fin 3) : ℝ := (exps N₀ a).top + 20 * (exps N₀ a).cuts + 10 ^ 9
  have hc (a : Fin 3) : 0 ≤ c a := by positivity
  let Q := |Q₀ J| + 10 ^ 13 * J + 8 * 12 ^ J + |1000 * boundP refGap| + (c 0 + c 1 + c 2)
  have h1 := abs_nonneg (Q₀ J)
  have h2 : (0 : ℝ) ≤ 10 ^ 13 * J := by positivity
  have h3 : (0 : ℝ) ≤ 8 * 12 ^ J := by positivity
  have h4 := abs_nonneg (1000 * boundP refGap)
  have h5 : ∀ a, c a ≤ c 0 + c 1 + c 2 := fun a => by
    have := hc 0
    have := hc 1
    have := hc 2
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have h6 : ∀ a, j a ≤ J := fun a => by fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, J] <;> omega
  have h7 := (hc 0).trans (h5 0)
  obtain ⟨η, -, h8, h9, h10, h11⟩ := Exps.exists_threshold N₀ Q
  refine ⟨J, η, Q, by linarith [le_abs_self (Q₀ J)], fun a => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h11⟩
  · fin_cases a <;> assumption
  · have hγ : 0 < (exps N₀ a).γ := by expo (exps N₀ a)
    have h12 := Nat.le_ceil (4 / (exps N₀ a).γ)
    rw [div_le_iff₀ hγ] at h12
    refine h12.trans (mul_le_mul_of_nonneg_right ?_ hγ.le)
    exact_mod_cast h6 a
  · linarith
  · linarith
  · linarith [le_abs_self (1000 * boundP refGap)]
  · have := h5 a
    simp only [c] at this h7 ⊢
    linarith

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ}

/-! ## The hypotheses in each case -/

theorem Params.setting (p : Params E η Q J) (hL : Large η Q n) (hv : K.Valid E.σ) {h : Cell n → ℝ}
    (ht : ∀ R A, K.Admits R A → ∀ θ z, Lift L (mask L K.H R A) (1 / 100) θ z →
      ∑ e ∈ mask L K.H R A, |z e| ≤ n ^ᵣ (1 + 2 * E.γ) → ∃ c : ℝ,
        proj L (K.act \ A) (mask L K.H R A) z = c • proj L (K.act \ A) (mask L K.H R A) h) : Setting K E η Q J h where
  large := hL
  margin := by linarith [p.margin, hL.eta]
  valid := hv
  steps := p.steps
  const₁ := p.const₁
  const₂ := p.const₂
  const₃ := p.const₃
  const₄ := p.const₄
  thin := ht

/-- One direction. -/
theorem Params.of_direction (p : Params E η Q J) (hL : Large η Q n) (hv : K.Valid E.σ) {t : ℝ} {h : Cell n → ℝ} {ψ : Phase n}
    (hd : K.Direction t h ψ) : Setting K E η Q J h :=
  p.setting hL hv fun R A hm θ z hz h1 => by
    obtain ⟨k, h2, -⟩ := hd.line R A hm θ z hz (h1.trans (hL.mono (by expo E)))
    exact ⟨_, h2⟩

/-- No direction. -/
theorem Params.of_zero (p : Params E η Q J) (hL : Large η Q n) (hv : K.Valid E.σ) {ω : ℝ} (hω : E.σ ≤ ω) (hd : K.NoDirection ω) :
    Setting K E η Q J 0 :=
  p.setting hL hv fun R A hm θ z hz h1 => ⟨0, by
    rw [hd R A hm θ z hz (h1.trans (hL.mono (by expo E))), zero_smul]⟩

/-- All hot cells of the core are centres. -/
theorem centres_all (H : Setting K E η Q J 0) (hc : ∀ e ∈ K.H, latin L e ⊆ K.hot → e ∈ K.cen) : n ^ᵣ (2 - E.p) ≤ #K.cen := by
  have hη := H.margin
  have hη0 := H.eta
  have h1 := H.large.ge_const_mul (C := 0.3) (a := 2) (c := 2 - E.p) (by norm_num; linarith [H.Q_large]) (by norm_num) le_rfl (by linarith)
  have h2 := H.large.npow 2
  push_cast at h2
  rw [← h2] at h1
  refine h1.trans (H.valid.many.trans ?_)
  exact_mod_cast card_le_card fun e he => hc e (mem_filter.mp he).1 (mem_filter.mp he).2

/-! ## All the cases -/

/-- The four cases, with the exponents and the centres of each of them. -/
inductive Outcome (K : Core L) (hL : Duplex.IsLatin L) (N₀ : ℕ) (η Q : ℝ) (J : ℕ) : Prop
  /-- One direction: first exponents, all allowed centres. -/
  | moment (t : ℝ) (h : Cell n → ℝ) (ψ : Phase n) (hm : K.Moment (Exps.ω N₀) t h ψ) (H : Setting K (Exps.first N₀) η Q J h)
      (O : Nonempty (Output K hL (Exps.first N₀) η Q J h K.cen ∅))
  /-- A reserve: second exponents, all allowed centres. -/
  | reserve (he : K.Exact (Exps.ω N₀)) (θ : Phase n) (res : Finset (Cell n)) (hr : K.Reserve θ res)
      (H : Setting K (Exps.second N₀) η Q J 0) (O : Nonempty (Output K hL (Exps.second N₀) η Q J 0 K.cen ∅))
  /-- The free case, with few rare options at each letter: third exponents, all allowed centres. -/
  | common (he : K.Exact (Exps.ω N₀)) (hK : K.hot = K.act) (hr : ∀ v, (#(rare K v) : ℝ) < n ^ᵣ (1 - Exps.α₀ N₀))
      (H : Setting K (Exps.third N₀) η Q J 0) (O : Nonempty (Output K hL (Exps.third N₀) η Q J 0 K.cen ∅))
  /-- The free case, with a letter which has many rare options: second exponents, the centres `pairs K v`, and `v` is removed. -/
  | rare (he : K.Exact (Exps.ω N₀)) (hK : K.hot = K.act) (v : Letter n) (hr : n ^ᵣ (1 - Exps.α₀ N₀) ≤ #(rare K v))
      (H : Setting K (Exps.second N₀) η Q J 0) (O : Nonempty (Output K hL (Exps.second N₀) η Q J 0 (pairs K v) {v}))

/-- **From the core to the selection**, in one fixed square. -/
theorem outcome_of_core (N₀ : ℕ) (hp : ∀ a, Params (exps N₀ a) η Q J) (hL : Large η Q n) (hI : Duplex.IsLatin L)
    (hK : (K.Valid 0.004 ∧ ∃ t h ψ, K.Moment (Exps.ω N₀) t h ψ) ∨
      (K.Valid (Exps.ω N₀ / 20) ∧ K.Exact (Exps.ω N₀) ∧ (K.hot = K.act ∨ ∃ θ res, K.Reserve θ res))) :
    Outcome K hI N₀ η Q J := by
  have hs := Exps.sets N₀
  have h0 := Exps.ω_pos N₀
  rcases hK with ⟨hv, t, h, ψ, hm⟩ | ⟨hv, he, hK⟩
  · have H : Setting K (Exps.first N₀) η Q J h := (hp 0).of_direction hL (by change K.Valid (Exps.first N₀).σ; rw [hs.1]; exact hv) hm.toDirection
    refine .moment t h ψ hm H (exists_output H subset_rfl ((hL.mono ?_).trans hm.card_cen) (by simp))
    have := hs.2.1
    linarith
  have hv2 : K.Valid (Exps.second N₀).σ := by rw [hs.2.2.1]; exact hv
  have hv3 : K.Valid (Exps.third N₀).σ := by rw [hs.2.2.2.2.1]; exact hv
  have H2 : Setting K (Exps.second N₀) η Q J 0 := (hp 1).of_zero hL hv2 (by change (Exps.second N₀).σ ≤ _; rw [hs.2.2.1]; linarith) he.zero
  have H3 : Setting K (Exps.third N₀) η Q J 0 := (hp 2).of_zero hL hv3 (by change (Exps.third N₀).σ ≤ _; rw [hs.2.2.2.2.1]; linarith) he.zero
  rcases hK with hK | ⟨θ, res, hr⟩
  · by_cases hr : ∃ v, n ^ᵣ (1 - Exps.α₀ N₀) ≤ #(rare K v)
    · obtain ⟨v, hr⟩ := hr
      have h1 : 1 - (Exps.second N₀).p / 20 = 1 - Exps.α₀ N₀ := by
        have := hs.2.2.2.1
        linarith
      refine .rare he hK v hr H2 (exists_output H2 (fun f hf => ?_) (pairs_large H2 hK (by rw [h1]; exact hr)) (by simp))
      have h2 := (mem_pairs.mp hf).1
      exact he.cen_all f h2 (hK ▸ hv.dense.inside f h2)
    · push Not at hr
      exact .common he hK hr H3 (exists_output H3 subset_rfl (centres_all H3 he.cen_all) (by simp))
  · exact .reserve he θ res hr H2 (exists_output H2 subset_rfl (centres_all H2 he.cen_all) (by simp))

/-- **The selection, from the core.** -/
theorem exists_outcome (N₀ : ℕ) (hG : Core.Goal N₀) (Q₀ : ℕ → ℝ) : ∃ (J : ℕ) (η Q : ℝ), Q₀ J ≤ Q ∧ (∀ a, Params (exps N₀ a) η Q J) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Large η Q n ∧ ∀ (L : Square n) (hL : Duplex.IsLatin L), ∃ K : Core L, Outcome K hL N₀ η Q J := by
  obtain ⟨J, η, Q, h1, h2, n₁, h3⟩ := exists_params N₀ Q₀
  obtain ⟨n₂, h4⟩ := hG
  refine ⟨J, η, Q, h1, h2, max n₁ n₂, fun n hn => ?_⟩
  have hL := h3 n ((le_max_left _ _).trans hn)
  refine ⟨hL, fun L hI => ?_⟩
  obtain ⟨K, hK⟩ := h4 n ((le_max_right _ _).trans hn) L hI
  exact ⟨K, outcome_of_core N₀ h2 hL hI hK⟩

end

end Duplex.Selection
