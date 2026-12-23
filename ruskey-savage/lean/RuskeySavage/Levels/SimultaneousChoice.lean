module

public import RuskeySavage.Levels.Sectors

@[expose] public section

/-!
# The simultaneous choice

`simul`: some outcome passes all the tests, and all the sectors receive at once a weight whose degrees are exactly the
demands, close to the weight `Z`. The constants of the choice theorem are chosen before `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

theorem simul {a B Cr : ℝ} (ha : 0 < a) (hCr0 : 0 ≤ Cr) (hBC : B ≤ Cr) : ∃ (K₀ : ℝ) (n₁ : ℕ), 0 < K₀ ∧ ∀ n ≥ n₁,
    ∀ (k : ℕ) (_ : NeZero k) (ι : Type) (_ : Fintype ι) (C : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
      (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
      (A : V n → Finset (V n)) (pa pb : ι → Place n) (R : RoleSys ι (Bool × Bool) k) (N₁ : ℕ) (c : ℝ)
      (pc : Place n → ι) (sn : Place n → Bool), Prep a B C ((n : ℝ) ^ (3 / 5 : ℝ) / 2)
        (regSize o * (n : ℝ) ^ (-3 : ℝ) / 2) k M o P W Prot priv A pa pb R N₁ c → Coords P pa pb pc sn →
      (∀ v, deg M v ≤ 1) → 2 ≤ k → 20 ≤ n → 0 < c →
      (n : ℝ) ^ (-Cr) * regSize o ≤ c / 2 * (regSize o * (n : ℝ) ^ (-3 : ℝ) / 2) →
      TestFamily 5 n R.Pr (badT M o W Prot priv A R c pc sn) →
      (2 * k : ℝ) ≤ n → 2 * k * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2)) → (2 * n : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) →
      (8 * k : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) → (2 * N₁ : ℝ) ≤ 5 * (1 + Real.log n) ^ (5 : ℝ) →
      (8 * k * N₁ : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) →
      ∃ (ω : R.Pr.Outcome) (W₂ : Sym2 (Vx o P k) → ℝ), (∀ t, ¬ badT M o W Prot priv A R c pc sn t ω) ∧
        (∀ e, 0 ≤ W₂ e) ∧ (∀ u, wdeg W₂ u = if Von R pc sn ω u then 1 else 0) ∧
        ∀ e, |W₂ e - (sSys o P R pc sn W).Z ω e| ≤
          K₀ * (n : ℝ) ^ (-(a / 2 / 4)) * (sSys o P R pc sn W).Z ω e := by
  obtain ⟨K₀, n₁, hK₀, H⟩ := choice_labelled (a := a / 2) (A := 1) (B := 2 * Cr + 8) (C := 5) (by linarith)
    one_pos (by linarith) (by norm_num)
  refine ⟨K₀, n₁, hK₀, ?_⟩
  intro n hn k _ ι _ C M o P W Prot priv A pa pb R N₁ c pc sn hQ hc hM hk hn20 hc0 hCr hfam d1 d2 d3 d4 d5 d6
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have ht₁ : 0 < (n : ℝ) ^ (3 / 5 : ℝ) / 2 := by have := Real.rpow_pos_of_pos hn0 (3 / 5 : ℝ); positivity
  -- in a good state, `Z` has the properties needed for the gaps
  have hOn : ∀ ω : R.Pr.Outcome, (∀ v, wdeg ((sSys o P R pc sn W).Z ω) v ≤ 2 * (sSys o P R pc sn W).D ω v) →
      OnSec R pc sn ω W Cr 2 ((sSys o P R pc sn W).Z ω) := by
    intro ω hdeg
    refine ⟨fun e => ?_, fun u v h => (sysZ hQ hc hk ω u v).1 h, fun u v h1 h2 h3 h4 => ?_, fun u => ?_⟩
    · induction e using Sym2.ind with
      | h u v => exact (sysZ hQ hc hk ω u v).2.2.1
    · refine le_trans ?_ ((sysZ hQ hc hk ω u v).2.2.2 h1 h2 h3)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (hQ.wire.floor _ h4)
    · refine (hdeg u).trans ?_
      rw [sys_dem hQ]; split_ifs <;> norm_num
  suffices key : ∃ (ω : (sSys o P R pc sn W).Pr.Outcome) (W₂ : Sym2 (Vx o P k) → ℝ),
      (∀ t, ¬ badT M o W Prot priv A R c pc sn t ω) ∧
      (∀ v, wdeg ((sSys o P R pc sn W).Z ω) v ≤ 2 * (sSys o P R pc sn W).D ω v) ∧
      IsWeight (sSys o P R pc sn W).E W₂ ∧ (∀ v, wdeg W₂ v = (sSys o P R pc sn W).D ω v) ∧
      ∀ e, |W₂ e - (sSys o P R pc sn W).Z ω e| ≤ K₀ * (n : ℝ) ^ (-(a / 2 / 4)) * (sSys o P R pc sn W).Z ω e by
    obtain ⟨ω, W₂, h1, -, h3, h4, h5⟩ := key
    exact ⟨ω, W₂, h1, h3.nonneg, fun u => (h4 u).trans (sys_dem hQ ω u), h5⟩
  refine H n hn (Vx o P k) (Sct k) inferInstance inferInstance inferInstance
    inferInstance (sSys o P R pc sn W) (TL n k ⊕ TG n k) inferInstance (badT M o W Prot priv A R c pc sn)
    (fun _ => False) (fun _ => 0) (by convert sys_data hQ hc hk (by omega) d1 d2 d3 d4 d5 d6)
    (by
      refine le_trans ?_ d4
      have h1 : Fintype.card (Sct k) = 4 * k := by
        simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]; ring
      rw [h1]; push_cast
      have := k_pos (k := k); linarith)
    (fun u v h => by
      have h1 : sY o P k W s(u, v) ≠ 0 := (mem_filter.1 h).2
      rw [sY_mk] at h1
      by_contra h2
      exact h1 (if_neg h2))
    (fun v => ⟨v.1.2.1, fun u h hne => absurd ?_ hne⟩)
    (fun ω γ => ?_) hfam (fun γ _ => ⟨fun u v h hu => ?_, fun ω => ?_⟩) (fun γ h => h.elim)
    (fun ω hω hdeg => ⟨fun l => ?_, fun γ h => h.elim⟩)
  · have h1 : sY o P k W s(v, u) ≠ 0 := (mem_filter.1 h).2
    rw [sY_mk] at h1
    have h2 : v.1.1 = u.1.1 := by by_contra h2; exact h1 (if_neg h2)
    exact Prod.ext h2.symm rfl
  · exact sys_bal hQ hc ω γ
  · have h1 : sY o P k W s(u, v) ≠ 0 := (mem_filter.1 h).2
    rw [sY_mk] at h1
    have h2 : u.1.1 = v.1.1 := by by_contra h2; exact h1 (if_neg h2)
    exact Prod.ext h2 rfl
  · refine sum_eq_zero fun v hv => ?_
    exact absurd (congrArg Prod.snd (mem_filter.1 hv).2) (by simp [sSys])
  · -- the gaps
    obtain ⟨γ, b⟩ := l
    have hempty : (∀ v : Vx o P k, (sSys o P R pc sn W).lab v ≠ (γ, b)) →
        HasGap (restrictTo ((sSys o P R pc sn W).Z ω) (univ.filter fun v => (sSys o P R pc sn W).lab v = (γ, b)))
          ((n : ℝ) ^ (-(2 * Cr + 8))) := by
      intro h
      refine gap_zero (fun e => ?_) _
      induction e using Sym2.ind with
      | h u v =>
        rw [restrictTo_mk]
        refine if_neg fun h' => ?_
        obtain ⟨-, h2⟩ := mem_filter_i.1 h'.1
        exact h u h2
    cases b
    · exact hempty fun v h => absurd (congrArg Prod.snd h) (by simp [sSys])
    by_cases hγ : o = none → γ.2.1 = false
    swap
    · push Not at hγ
      refine hempty fun v h => hγ.2 ?_
      have h2 : v.1.1 = γ := congrArg Prod.fst h
      have h3 : ∀ (o' : Option (Fin n)) (x : V n), o' = none → regBit o' x = false := fun o' x h => by
        subst h; rfl
      rw [← h2]; exact v.2.2.symm.trans (h3 o _ hγ.1)
    have hO := hOn ω hdeg
    have g1 := gap_place hM hn20 hc0 ht₁ hQ hω hCr0 zero_le_two hCr hO hγ
      (S := univ.filter fun p => SecAct o P R pc sn ω γ p) (fun p => by simp)
    have g2 := gap_vertex hO (S := univ.filter fun p => SecAct o P R pc sn ω γ p) (fun p => by simp) g1
      (T := univ.filter fun v => (sSys o P R pc sn W).lab v = (γ, true)) (fun u => by
        rw [mem_filter]
        exact ⟨fun h => congrArg Prod.fst h.2, fun h => ⟨mem_univ _, Prod.ext h rfl⟩⟩)
    refine HasGap.mono (by convert g2) ?_ fun v => sum_nonneg fun u _ => ?_
    · have e1 : (n : ℝ) ^ (-(2 * Cr + 7)) = (n : ℝ) ^ (-(2 * Cr + 8)) * n := by
        rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
      have e2 : 0 < (n : ℝ) ^ (-(2 * Cr + 8)) := Real.rpow_pos_of_pos hn0 _
      rw [e1, le_div_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hn2 e2.le
    · rw [restrictTo_mk]; split_ifs; exacts [hO.nonneg _, le_rfl]

end Combined.Lev
