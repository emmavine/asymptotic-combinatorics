module

public import RuskeySavage.Levels.WeightTransfer

@[expose] public section

/-!
# Spectral gaps of the sectors and simultaneous choice

`gap_place`: in a good outcome, a weight on the active vertices of a sector with a polynomial floor on the links has a
polynomial gap. `choice`: the choice theorem for all the sectors at once, through `choice_labelled`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

/-- The zero weight has any gap. -/
lemma gap_zero {α : Type*} [Fintype α] [DecidableEq α] {Y : Sym2 α → ℝ} (h : ∀ e, Y e = 0) (c : ℝ) : HasGap Y c := by
  intro g
  refine ⟨0, ?_⟩
  have h1 : ∀ v, wdeg Y v = 0 := fun v => sum_eq_zero fun u _ => h _
  have h2 : energy Y g = 0 := sum_eq_zero fun e _ => by rw [h, zero_mul]
  simp [h1, h2]

variable {n : ℕ} {k : ℕ}

section Main

variable {ι : Type} [Fintype ι] [NeZero k] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool} {ω : R.Pr.Outcome}
  (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c) (hc : Coords P pa pb pc sn)

lemma secAct_vx {γ : Sct k} {p : Place n} : SecAct o P R pc sn ω γ p ↔
    ∃ h : InV o P γ p, Von R pc sn ω (⟨(γ, p), h⟩ : Vx o P k) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h1.2, h2⟩⟩

lemma secAct_uniq {γ γ' : Sct k} {p : Place n} (h : SecAct o P R pc sn ω γ p) (h' : SecAct o P R pc sn ω γ' p) :
    γ = γ' := by
  obtain ⟨h1, h2⟩ := secAct_vx.1 h
  obtain ⟨h3, h4⟩ := secAct_vx.1 h'
  exact congrArg (fun u : Vx o P k => u.1.1) (von_uniq h2 h4 rfl)

/-- What is asked of a weight on the vertices. -/
structure OnSec (R : RoleSys ι (Bool × Bool) k) (pc : Place n → ι) (sn : Place n → Bool) (ω : R.Pr.Outcome)
    (W : Sym2 (Place n) → ℝ) (Cr K : ℝ) (Z : Sym2 (Vx o P k) → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ Z e
  supp : ∀ u v, Z s(u, v) ≠ 0 → u.1.1 = v.1.1 ∧ Von R pc sn ω u ∧ Von R pc sn ω v ∧ W s(u.1.2, v.1.2) ≠ 0
  low : ∀ u v : Vx o P k, u.1.1 = v.1.1 → Von R pc sn ω u → Von R pc sn ω v → W s(u.1.2, v.1.2) ≠ 0 →
    (n : ℝ) ^ (-Cr) ≤ Z s(u, v)
  deg : ∀ u, wdeg Z u ≤ K

/-- **Gap of a sector, on the places.** -/
theorem gap_place (hM : ∀ v, deg M v ≤ 1) (hn : 20 ≤ n) (hc0 : 0 < c) (ht₁ : 0 < t₁)
    (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c)
    (hω : ∀ t, ¬ badT M o W Prot priv A R c pc sn t ω) {Cr K : ℝ} (hCr0 : 0 ≤ Cr) (hK : 0 ≤ K)
    (hCr : (n : ℝ) ^ (-Cr) * regSize o ≤ c / 2 * t₄) {Z : Sym2 (Vx o P k) → ℝ}
    (hZ : OnSec R pc sn ω W Cr K Z) {γ : Sct k} (hγ : o = none → γ.2.1 = false) {S : Finset (Place n)}
    (hS : ∀ p, p ∈ S ↔ SecAct o P R pc sn ω γ p) :
    HasGap (restrictTo (toPl γ Z) S) ((n : ℝ) ^ (-(2 * Cr + 7)) / K) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < (n : ℝ) ^ (-Cr) := Real.rpow_pos_of_pos hn0 _
  have hrow := rows_of_good (Q' := toPl γ Z) hQ hc0 ht₁ hω ⟨0, by omega⟩ γ hγ hCr fun p q hp hq h => by
    obtain ⟨h1, h2⟩ := secAct_vx.1 hp
    obtain ⟨h3, h4⟩ := secAct_vx.1 hq
    rw [toPl_mk, dif_pos ⟨h1, h3⟩]
    exact (hpos.trans_le (hZ.low ⟨(γ, p), h1⟩ ⟨(γ, q), h3⟩ rfl h2 h4 h)).ne'
  refine gap_of_act hrow hM hCr0 hn (toPl_nonneg hZ.nonneg) (fun e he => ?_) (S := S) (fun p => ?_) fun p => ?_
  · induction e using Sym2.ind with
    | h p q =>
      obtain ⟨hp, hq, h1, h2⟩ := toPl_ne he
      obtain ⟨h3, h4, h5, h6⟩ := hZ.supp _ _ h1
      rw [h2]; exact hZ.low _ _ h3 h4 h5 h6
  · rw [hS]
    exact ⟨fun h => ⟨h, (regBit_eq_iff hγ _).1 h.2.1⟩, fun h => h.1⟩
  · have h1 : wdeg (restrictTo (toPl γ Z) S) p ≤ wdeg (toPl γ Z) p := sum_le_sum fun q _ => by
      rw [restrictTo_mk]; split_ifs; exacts [le_rfl, toPl_nonneg hZ.nonneg _]
    refine h1.trans ?_
    by_cases hp : InV o P γ p
    · rw [toPl_deg (fun u v h => (hZ.supp u v h).1) hp]; exact hZ.deg _
    · refine le_trans (le_of_eq (sum_eq_zero fun q _ => ?_)) hK
      by_contra h0
      obtain ⟨h2, -⟩ := toPl_ne h0
      exact hp h2

/-- **Gap of a sector, on the vertices.** -/
theorem gap_vertex {Cr K : ℝ} {Z : Sym2 (Vx o P k) → ℝ} (hZ : OnSec R pc sn ω W Cr K Z) {γ : Sct k}
    {S : Finset (Place n)} (hS : ∀ p, p ∈ S ↔ SecAct o P R pc sn ω γ p) {g : ℝ}
    (hg : HasGap (restrictTo (toPl γ Z) S) g) {T : Finset (Vx o P k)} (hT : ∀ u, u ∈ T ↔ u.1.1 = γ) :
    HasGap (restrictTo Z T) g := by
  refine gap_transfer (fun u : Vx o P k => u.1.2) (univ.filter fun u : Vx o P k => u.1.1 = γ ∧ Von R pc sn ω u)
    (fun u v h => ?_) (fun u hu v hv => ?_) (fun u hu v hv h => ?_) (fun p q h => ?_) hg
  · rw [restrictTo_mk] at h
    split_ifs at h with h1
    · obtain ⟨-, h2, h3, -⟩ := hZ.supp u v h
      exact ⟨mem_filter.2 ⟨mem_univ _, (hT u).1 h1.1, h2⟩, mem_filter.2 ⟨mem_univ _, (hT v).1 h1.2, h3⟩⟩
    · exact absurd rfl h
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hu
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hv
    have g1 : u.1.2 ∈ S := (hS _).2 ⟨u.2.1, by rw [← h1]; exact u.2.2, by rw [← h1]; exact h2⟩
    have g2 : v.1.2 ∈ S := (hS _).2 ⟨v.2.1, by rw [← h3]; exact v.2.2, by rw [← h3]; exact h4⟩
    rw [restrictTo_mk, if_pos ⟨(hT u).2 h1, (hT v).2 h3⟩, restrictTo_mk, if_pos ⟨g1, g2⟩, ← h1]
    exact (toPl_vx Z u v (h1.trans h3.symm)).symm
  · exact von_uniq (mem_filter.1 (mem_coe.1 hu)).2.2 (mem_filter.1 (mem_coe.1 hv)).2.2 h
  · rw [restrictTo_mk] at h
    split_ifs at h with h1
    · obtain ⟨hp, hq, h2, -⟩ := toPl_ne h
      obtain ⟨-, h3, h4, -⟩ := hZ.supp _ _ h2
      exact ⟨⟨⟨(γ, p), hp⟩, mem_filter.2 ⟨mem_univ _, rfl, h3⟩, rfl⟩,
        ⟨(γ, q), hq⟩, mem_filter.2 ⟨mem_univ _, rfl, h4⟩, rfl⟩
    · exact absurd rfl h

include hQ hc

/-- Size of `Z_{uv}` on the active links. -/
lemma sysZ (hk : 2 ≤ k) (ω : R.Pr.Outcome) (u v : Vx o P k) :
    ((sSys o P R pc sn W).Z ω s(u, v) ≠ 0 → u.1.1 = v.1.1 ∧ Von R pc sn ω u ∧ Von R pc sn ω v ∧
      W s(u.1.2, v.1.2) ≠ 0) ∧ (sSys o P R pc sn W).Z ω s(u, v) ≤ 2 * k * W s(u.1.2, v.1.2) ∧
      0 ≤ (sSys o P R pc sn W).Z ω s(u, v) ∧
      (u.1.1 = v.1.1 → Von R pc sn ω u → Von R pc sn ω v →
        W s(u.1.2, v.1.2) ≤ (sSys o P R pc sn W).Z ω s(u, v)) := by
  have h0 := k_pos (k := k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hWn := hQ.wire.nonneg s(u.1.2, v.1.2)
  have hZ : (sSys o P R pc sn W).Z ω s(u, v) =
      sY o P k W s(u, v) * (sL R pc sn u ω * sL R pc sn v ω) / sC R pc sn W s(u, v) := rfl
  rw [hZ, sY_mk]
  by_cases hγ : u.1.1 = v.1.1
  swap
  · rw [if_neg hγ]
    refine ⟨fun h => absurd (by simp) h, by simp; positivity, by simp, fun h => absurd h hγ⟩
  rw [if_pos hγ]
  by_cases hW0 : W s(u.1.2, v.1.2) = 0
  · rw [hW0]; simp
  have hY : sY o P k W s(u, v) ≠ 0 := by
    rw [sY_mk, if_pos hγ]; exact div_ne_zero hW0 (by positivity)
  obtain ⟨c1, c2, -⟩ := sC_bounds hQ hc hk hY
  have hC : sC R pc sn W s(u, v) = R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω) := if_pos hY
  rw [hC]
  set cc := R.Pr.expect (fun ω => sL R pc sn u ω * sL R pc sn v ω)
  have hcc : 0 < cc := by linarith
  by_cases hu : Von R pc sn ω u
  · by_cases hv : Von R pc sn ω v
    · have e1 : sL R pc sn u ω = 2 * k := if_pos hu
      have e2 : sL R pc sn v ω = 2 * k := if_pos hv
      rw [e1, e2]
      have e3 : W s(u.1.2, v.1.2) / (2 * k) * (2 * k * (2 * k)) / cc = 2 * k * W s(u.1.2, v.1.2) / cc := by
        field_simp
      rw [e3]
      refine ⟨fun _ => ⟨hγ, hu, hv, hW0⟩, ?_, by positivity, fun _ _ _ => ?_⟩
      · rw [div_le_iff₀ hcc]
        exact le_mul_of_one_le_right (by positivity) c1
      · rw [le_div_iff₀ hcc]
        nlinarith
    · have e2 : sL R pc sn v ω = 0 := if_neg hv
      rw [e2]
      simp only [mul_zero, zero_div, ne_eq, not_true_eq_false, IsEmpty.forall_iff, le_refl, true_and]
      exact ⟨by positivity, fun _ _ h => absurd h hv⟩
  · have e1 : sL R pc sn u ω = 0 := if_neg hu
    rw [e1]
    simp only [zero_mul, mul_zero, zero_div, ne_eq, not_true_eq_false, IsEmpty.forall_iff, le_refl, true_and]
    exact ⟨by positivity, fun _ h => absurd h hu⟩

end Main

end Combined.Lev
