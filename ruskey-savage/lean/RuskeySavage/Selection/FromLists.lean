module

public import RuskeySavage.Selection.Watching

@[expose] public section

/-!
# Reduction of the selection theorem to the lists

The interval data, the forbidden pairs `Gm`, the hypotheses of the interval theorem (including the watching lemma) and
(T4) are established for the concrete positions. `ListsExist` asks for certificate families and orders such that (T6)
holds. It is proved in `Selection/Lists/Main.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined Filter Topology SForest

/-- **The list proposition** (statement). -/
def ListsExist : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₁ : ℕ,
    ∀ n ≥ n₁, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
      (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData B₀ M o k x Y BB →
      ∀ F : SForest (V n), F.edges = wsupp x →
        (∀ v, F.q v = if 1 < wdeg x v then wdeg x v - 1 else 0) →
        (∀ v, F.isP v = (decide (IsEvenV v) == true)) →
        (∀ v u, F.par v = some u → F.w v = x s(v, u)) → ParentOK x F.pe →
        (∀ (up down : List (V n)), F.Orders up down → ∀ h : Finset (Sym2 (V n)) → ℝ,
          Dist.ex (F.runAll (trials up down) SForest.init) (fun r => h ((sel r.1).image F.pe)) =
            ∑ T ∈ (wsupp x).powerset, treeW x F.pe T * h T) →
      ∀ (hs : Special F (specS M k x)), (∀ v, (aug F _ hs).q v ≤ zetaP n ^ 2) →
      ∀ (R : ℕ) (lv : V n → Fin R), (∀ u v, lv u < lv v ↔ k u < k v) →
      ∀ (hlv : ∀ v u, (aug F _ hs).par v = some u → Sum.elim lv lv v = Sum.elim lv lv u)
        (h36 : ∀ v, (aug F _ hs).q v ≤ 1 / 36),
      ∃ (Ke : ∀ r, CertFam (lf (aug F _ hs) (Sum.elim lv lv) hlv r) (zetaP n ^ 2))
        (Ko : ∀ r, CertFam (lfo (aug F _ hs) (Sum.elim lv lv) hlv h36 r) (zetaP n ^ 2))
        (up down : List (V n ⊕ V n)) (O : (aug F _ hs).Orders up down),
        ∀ (Δ0 : 0 ≤ ΔP) (Δ1 : ΔP ≤ 1) (S : Setup (V n ⊕ V n)),
          S = ⟨aug F _ hs, R, Sum.elim lv lv, hlv, h36, zetaP n ^ 2, Ke, Ko, up, down, O, mP n, ΔP, Δ0, Δ1⟩ →
          (S.D (Gm M S)).Good →
          ∀ L ⊆ freeE M, (∀ v, deg L v ≤ 1) → L.Nonempty →
            ∀ y : Sym2 (V n) → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → ∀ z : ℝ, 0 < z →
              ∑ ω, (S.D (Gm M S)).law ω *
                  (if ∑ e ∈ L \ (chords M (realG S ω) (realT S ω) ∩ BB),
                      y e * prodEnds (ellOf M (realG S ω) Y) e < (1 - C * zetaP n) * ∑ e ∈ L, y e - z
                    then (1 : ℝ) else 0) ≤
                C * Real.exp (-c * qP n ^ 4 * z ^ 2 / L.card)

set_option maxHeartbeats 1000000 in
attribute [local irreducible] mP in
theorem testsExist_of_lists (H : ListsExist) : TestsExist := by
  intro B₀ hB
  obtain ⟨c, C, hc, hC, n₁, h⟩ := H B₀ hB
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 eventually_zeta
  refine ⟨c, C, hc, hC, max n₁ n₂, fun n hn M o k x Y BB hD F Fe Fq FP Fw pok law hs qz R lv lvlt hlv h36 => ?_⟩
  obtain ⟨-, zsmall⟩ := h2 n (le_trans (le_max_right _ _) hn)
  obtain ⟨Ke, Ko, up, down, O, lists⟩ :=
    h n (le_trans (le_max_left _ _) hn) M o k x Y BB hD F Fe Fq FP Fw pok law hs qz R lv lvlt hlv h36
  have Δ0 : (0 : ℝ) ≤ ΔP := by unfold ΔP; norm_num
  have Δ1 : ΔP ≤ 1 := by unfold ΔP; norm_num
  refine ⟨Ke, Ko, up, down, O, Δ0, Δ1, ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Setup (V n ⊕ V n),
      S = ⟨aug F _ hs, R, Sum.elim lv lv, hlv, h36, zetaP n ^ 2, Ke, Ko, up, down, O, mP n, ΔP, Δ0, Δ1⟩ :=
    ⟨_, rfl⟩
  rw [← hS]
  let I : Inst B₀ M o k x Y BB :=
    { hD := hD, F := F, Fe := Fe, Fq := Fq, FP := FP, Fw := Fw, pok := pok, hs := hs, law := law, S := S
      SF := by rw [hS]
      lvlt := by rw [hS]; exact lvlt }
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos (qP_pos n) _
  have mhigh : (mP n : ℝ) * ΔP ≤ (zetaP n)⁻¹ + ΔP := by
    have d : (0 : ℝ) < ΔP := by unfold ΔP; norm_num
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (zetaP n)⁻¹ / ΔP by positivity)).le
    have := mul_le_mul_of_nonneg_right this d.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ d.ne'] at this
    unfold mP
    exact this
  have dsmall : (mP n : ℝ) * ΔP * (3 * zetaP n ^ 2) ≤ 1 / 1000 := by
    refine (mul_le_mul_of_nonneg_right mhigh (by positivity)).trans ?_
    have e1 : ((zetaP n)⁻¹ + ΔP) * (3 * zetaP n ^ 2) = 3 * zetaP n + 3 * ΔP * zetaP n ^ 2 := by
      field_simp
    rw [e1]
    have : zetaP n ^ 2 ≤ zetaP n := by nlinarith
    unfold ΔP
    nlinarith
  have Vne : Nonempty (V n ⊕ V n) := ⟨.inl fun _ => false⟩
  have good : (S.D (Gm M S)).Good := by
    refine S.good (I.watched) ?_ ?_ ?_
    · rw [hS]; change (0 : ℝ) ≤ zetaP n ^ 2; positivity
    · rw [hS]; change ΔP ≤ 1 / 1000; unfold ΔP; norm_num
    · rw [hS]; exact dsmall
  exact ⟨{
    G := Gm M S
    watched := I.watched
    cycles := I.cycles_of good
    lists := lists Δ0 Δ1 S hS good }⟩

/-- **Reduction of `InterfaceT` to (T6).** -/
theorem interfaceT_of_lists (H : ListsExist) : InterfaceT := interfaceT_of_tests (testsExist_of_lists H)

end Combined.Draw
