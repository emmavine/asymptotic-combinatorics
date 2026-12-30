module

public import Decomp.Reserve.Numbers

@[expose] public section

/-!
# The theorem on the reserve

`reserveTheorem : ReserveTheorem`: the choice of the constants, and the assembly.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

/-- The arcs of the reserve join two linked stages. -/
lemma all_linked {V U σ' : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype σ'] [DecidableEq σ'] {T : ℕ} {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
    {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ} {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ}
    {S : Sk V U p} {copies : L.Ty → Finset (Commutator.Vertex → V)} {l : Fin T} (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S)
    (N : Network G cell copies l mt) (hb : ∀ x y, S.bck x y → (cell x).1 = (cell y).1 + 1 ∨ (((cell y).1 : ℕ) = T + 1 ∧ ((cell x).1 : ℕ) = T + 2 + e)) (x y : V) (hxy : S.all x y) :
    Lk T e (cell x).1 (cell y).1 := by
  rcases hxy with ((h | h) | h | h) | h
  · exact .inl (H.det_stage h)
  · obtain ⟨h1, h2, -⟩ := H.skp_stage h
    exact .inr (.inr (.inl ⟨h1, h2⟩))
  · exact .inl (pd_iff.1 (H.fre_stage h))
  · obtain ⟨j, c, h1, rfl⟩ := (H.des_iff _ _).1 h
    exact .inl (pd_iff.1 (H.des_stage N h1 c))
  · rcases hb x y h with h | ⟨h1, h2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨h2, h1⟩))

/-- **The theorem on the reserve.** -/
theorem reserveTheorem : ReserveTheorem := by
  intro a B A ρ ha ha1 hB hA hρ
  set a₀ := ad a A ρ with ha₀
  have a0 : 0 < a₀ := ad_pos ha hA hρ
  have a1 : a₀ ≤ 1 / 4 := min_le_right _ _
  have β0 : 0 ≤ B / a := by positivity
  have D0 : 0 < 1 / a := by positivity
  refine ⟨a₀ / 2, B / a + 1, 1 / a, 1, by linarith, by linarith, D0, zero_le_one, fun δ hδ nn => ⟨nnd A nn, fun n₁ => ?_⟩⟩
  -- the exponents
  set δ₀ : ℝ := min δ 1 / 4 with hδ₀
  have d0 : 0 < δ₀ := by have : 0 < min δ 1 := lt_min hδ one_pos; positivity
  have d1 : δ₀ ≤ 1 / 4 := by have := min_le_right δ 1; linarith
  have d2 : δ₀ ≤ δ := by have := min_le_left δ 1; have : 0 < min δ 1 := lt_min hδ one_pos; linarith
  set a₂ : ℝ := min (a4 a₀ / 2) (δ₀ / 8 / 16) with ha₂
  have a4p := a4_pos a0
  have a41 : a4 a₀ ≤ a₀ / 3 / 2 := min_le_left _ _
  have a42 : a4 a₀ ≤ 1 / 2 / 16 := min_le_right _ _
  have a20 : 0 < a₂ := lt_min (by linarith) (by linarith)
  have a21 : a₂ ≤ a4 a₀ / 2 := min_le_left _ _
  have a22 : a₂ ≤ δ₀ / 8 / 16 := min_le_right _ _
  set βb : ℝ := a₂ / 2000 with hβb
  set κ : ℝ := βb / 200 with hκ
  have b0 : 0 < βb := by positivity
  have k0 : 0 < κ := by positivity
  set a₃ : ℝ := a5 a₀ κ / 2 with ha₃
  have a30 : 0 < a₃ := by have := a5_pos a0 k0; positivity
  set a' : ℝ := min a₃ (δ₀ / 8) / 2 with ha'
  have a'0 : 0 < a' := by have : 0 < min a₃ (δ₀ / 8) := lt_min a30 (by linarith); positivity
  have a'1 : a' < a₃ := by have := min_le_left a₃ (δ₀ / 8); linarith
  have a'2 : a' < δ₀ / 8 := by have := min_le_right a₃ (δ₀ / 8); linarith
  obtain ⟨δ₃, δ30, habs⟩ := absorbs_of_skel a₃ a' (B / a + a₀ + 3) (1 / a + 1) 5 (δ₀ / 8) a'0 a'1 a'2 (by linarith) (by linarith) (by norm_num)
  -- the number of digits
  set T : ℕ := ⌊1 / δ₃⌋₊ + 1 with hT
  have T0 : 0 < T := Nat.succ_pos _
  have T1 : 1 / (T : ℝ) < δ₃ := by
    have h1 := Nat.lt_floor_add_one (1 / δ₃)
    have h2 : 1 / δ₃ < T := by rw [hT]; push_cast; exact h1
    rw [div_lt_iff₀ δ30] at h2
    rw [div_lt_iff₀ (by exact_mod_cast T0)]; linarith
  have E : Exps a₀ δ₀ βb κ δ₃ T := ⟨a0, a1, d0, d1, b0, by linarith, k0, by linarith, by linarith, T0, T1⟩
  have C4 : (4 : ℝ) ≤ 400 * 3 ^ T := by have : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num); linarith
  obtain ⟨m₁, h₁⟩ := habs a₂ (B / a + a₀ + 2) (1 / a) 5 βb κ (400 * 3 ^ T) a20 (by linarith) (by linarith) D0 (by norm_num) b0 (by linarith) k0.le (by linarith) C4 T (nnd A nn)
  obtain ⟨m₂, h₂⟩ := build a₀ (B / a) (1 / a) κ (δ₀ / 8) T a0 β0 D0 k0 (by linarith) (by linarith) (by linarith) (nnd A nn)
  obtain ⟨m₃, h₃⟩ := rest_sector a₀ (B / a) (1 / a) κ T a0 β0 k0 (by linarith) (nnd A nn)
  obtain ⟨m₄, h₄⟩ := numbers E d2
  obtain ⟨N₀, h₀⟩ := exists_base a B A ρ κ T T0 ha hB hA hρ k0 (by linarith) nn (max (max m₁ m₂) (max (max m₃ m₄) (max n₁ 1)))
  refine ⟨N₀, fun V _ _ G d I J hN hG ⟨μ, hμ⟩ => ?_⟩
  obtain ⟨hd, σ', _, _, M, sd, i₀, j₀, pt, L, cell, copies, vt, mt, l, e, H⟩ := h₀ V G d I J μ hN hG hμ
  have g1 : m₁ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have g2 : m₂ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have g3 : m₃ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  have g4 : m₄ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  have g5 : n₁ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have g6 : 1 ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have : NeZero L.K := ⟨by have := H.geo.big; omega⟩
  obtain ⟨ND, hnum⟩ := h₄ d g4
  set h := hh' δ₀ κ d with hh
  set b := bb δ₀ βb d with hb
  have hcU : Fintype.card (Vir vt) ≤ 2 * L.t := (h₂ d g2 V σ' _ M G I J sd i₀ j₀ pt μ L cell copies vt mt l e _ h b (pp' δ₀ d) (fdd κ T d) (kk κ T d) H
    (hnum L M e _ 0 H.sizes H.big H.geo (Nat.zero_le _)).1).1
  obtain ⟨NS, NA, NB, NC⟩ := hnum L M e _ (Fintype.card (Vir vt)) H.sizes H.big H.geo hcU
  obtain ⟨-, S, hbck, K⟩ := h₂ d g2 V σ' _ M G I J sd i₀ j₀ pt μ L cell copies vt mt l e _ h b (pp' δ₀ d) (fdd κ T d) (kk κ T d) H NS
  have bal : Balanced G (h + b) S.all := K.balanced H.net (fun j => (Nat.le_add_right _ _).trans (NB.deg j)) ((Nat.le_add_left _ _).trans NB.three)
  have e1 : d = 2 * (h + b) + (d - 2 * (h + b)) := by have := ND.r; omega
  refine ⟨qq δ₀ d, h + b, d - 2 * (h + b), S.all, g5, e1, ND.q1, ND.q0, ?_, bal, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ND.low
    exact_mod_cast Nat.sub_le _ _
  · exact h₃ d g3 V σ' _ M G I J sd i₀ j₀ pt μ L cell copies vt mt l e _ S.all (h + b) _ H bal e1 ND.r (all_linked (σ' := σ') K H.net hbck)
  · exact h₁ d g1 V (Vir vt) σ' L cell _ G mt e _ h b (pp' δ₀ d) (qq δ₀ d) (fdd κ T d) S sd pt μ copies l K H.net H.last H.placed.placed H.inj NA NB NC

end

end Decomp.Reserve
