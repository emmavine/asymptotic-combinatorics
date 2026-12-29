module

public import Decomp.Place.Sizes

@[expose] public section

/-!
# The placement under the hypotheses of the criterion

`host_placement_one`, `host_placement_two`: the conclusion `LevelPlaced` for every host as in `HostCriterion`, at the scale `n = d`, for every
layout with the conditions `Layout.Good`. `exists_layout_one`, `exists_layout_two`: such layouts exist, with `K ≍ n ^ κ` stages, windows behind any
initial segment, and the short levels in this segment.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Filter Topology Realization Decomp.Sector Decomp.Mask Decomp.Commutator

noncomputable section

/-- **Placement in a host with one part.** The threshold depends only on the exponents, on `nn`, on `T` and on `c₀`. -/
theorem host_placement_one (a B A ρ c₀ : ℝ) (T : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (nn : ℕ → ℕ) : ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ν : (Vertex → V) → ℝ) (L : Layout T), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d univ univ → PatternLaw a A ρ (scale V) G d univ univ ν → L.Good (ad a A ρ) c₀ d (Fintype.card V) (fun _ => ()) →
      ∃ (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)), LevelPlaced L (fun _ => ()) () () (fun _ : V => ()) ν (ad a A ρ) (B / a) (1 / a) 1
        (A * (3 ^ T * (8340 * 8340)) + 1) (nnd A nn) d d (Fintype.card V) G univ univ cell copies := by
  obtain ⟨n₀, h₀⟩ := levels_placement T Unit (fun _ => ()) () () alt_one (ad a A ρ) (B / a) (1 / a) 1 c₀ A (ad_pos ha hA hρ) (min_le_right _ _) (by positivity) (by positivity)
    zero_le_one hc₀ (by linarith) (nnd A nn)
  obtain ⟨N₀, hN₀⟩ := scale_large (B := B) (A := A) (nn := nn) ha n₀
  refine ⟨N₀, fun V _ _ G d ν L hN H P Gd => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ V G d univ univ hN H
  obtain ⟨F1, F2⟩ := host_one H P ha (by linarith) hA hρ h2 h1 h3 h4
  exact h₀ d h5 V G d _ _ _ _ ν L F1 F2 Gd

/-- **Placement in a bipartite host.** The stages alternate between `I` (even) and its complement (odd). -/
theorem host_placement_two (a B A ρ c₀ : ℝ) (T : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (nn : ℕ → ℕ) : ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (ν : (Vertex → V) → ℝ) (L : Layout T), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J → (J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J)) → PatternLaw a A ρ (scale V) G d I J ν →
      L.Good (ad a A ρ) c₀ d #I (fun k => decide (Even k)) →
      ∃ (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)), LevelPlaced L (fun k => decide (Even k)) true false (fun v => decide (v ∈ I)) ν (ad a A ρ) (B / a) (1 / a) 1
        (A * (3 ^ T * (8340 * 8340)) + 1) (nnd A nn) d d #I G I J cell copies := by
  obtain ⟨n₀, h₀⟩ := levels_placement T Bool (fun k => decide (Even k)) true false alt_two (ad a A ρ) (B / a) (1 / a) 1 c₀ A (ad_pos ha hA hρ) (min_le_right _ _)
    (by positivity) (by positivity) zero_le_one hc₀ (by linarith) (nnd A nn)
  obtain ⟨N₀, hN₀⟩ := scale_large (B := B) (A := A) (nn := nn) ha n₀
  refine ⟨N₀, fun V _ _ G d I J ν L hN H hsh P Gd => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ V G d I J hN H
  obtain ⟨-, F1, F2⟩ := host_two H hsh P ha (by linarith) hA hρ h2 h1 h3 h4
  exact h₀ d h5 V G d _ _ _ _ ν L F1 F2 Gd

/-- The windows one after the other, behind the stage `p`. -/
def winAt (p : ℕ) {r : ℕ} (j : Fin r) : ℕ := p + 1884 * j

lemma winAt_disj (p : ℕ) {r : ℕ} (j j' : Fin r) (h : j ≠ j') : winAt p j + 1884 ≤ winAt p j' ∨ winAt p j' + 1884 ≤ winAt p j := by
  have : (j : ℕ) ≠ j' := fun e => h (Fin.ext e)
  unfold winAt; omega

lemma winAt_even {p : ℕ} (hp : Even p) {r : ℕ} (j : Fin r) : Even (winAt p j) := hp.add ((by decide : Even 1884).mul_right _)

/-- **Layouts for one part**: any `K ≍ n ^ κ`, the windows behind the stage `p`, the short level at the stage `s₀ < p`. -/
theorem exists_layout_one (T : ℕ) {a κ : ℝ} (ha1 : a ≤ 1 / 4) (hκ : 0 < κ) (hκa : κ < a / 1000) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (K r p s₀ M : ℕ) (z₀ : Word T), 2 ≤ K →
    (K : ℝ) ≤ (n : ℝ) ^ κ → (n : ℝ) ^ κ ≤ 4 * K → (r : ℝ) ≤ (n : ℝ) ^ (κ / 10) → (n : ℝ) ^ (3 : ℕ) ≤ M → Even p → s₀ < p → p + 1884 * r ≤ K →
    ∃ L : Layout T, L.K = K ∧ L.r = r ∧ (∀ j, L.wa j = winAt p j) ∧ (∀ x, x ∈ L.Sh ↔ (x.1 : ℕ) = s₀ ∧ x.2 = z₀) ∧ L.Good a (κ / 2) n M (fun _ => ()) ∧
      (2 * L.t : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2 := by
  obtain ⟨n₁, h₁⟩ := sizes T ha1 hκ hκa
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (ev_pow 1 (show κ < 1 by linarith))
  refine ⟨max n₁ n₂, fun n hn K r p s₀ M z₀ hK2 hK hK' hr hM hp hs₀ hpr => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h₁ n ((le_max_left _ _).trans hn) K M (by omega) hK hM
  have Kn : K ≤ n := by
    have := h₂ n ((le_max_right _ _).trans hn)
    rw [one_mul, Real.rpow_one] at this
    exact_mod_cast hK.trans this
  let L : Layout T :=
    { K := K, r := r, u := uOf T K M, t := tOf T K M, wa := winAt p, Sh := {(⟨s₀, by omega⟩, z₀)}
      wa_end := fun j => by have := j.2; unfold winAt; omega
      wa_even := winAt_even hp
      wa_disj := winAt_disj p
      sh_win := fun x hx j => by rw [mem_singleton.1 hx]; left; unfold winAt; simp only; omega
      t_le := e1 }
  refine ⟨L, rfl, rfl, fun _ => rfl, fun x => ?_, ?_, e3⟩
  · change x ∈ ({(⟨s₀, _⟩, z₀)} : Finset _) ↔ _
    rw [mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) h2
  · refine good_of_sizes (by omega) L rfl rfl (fun s => ?_) (fun s => ?_) Kn e2 e4 (e5 hK2) (e6 r hr hK')
    · simp [L]
    · simp [L]

/-- **Layouts for two parts**: `K = 2 m` stages, the windows behind the even stage `p`, the short levels at the stages `s₀, s₀ + 1 < p` with the same word. -/
theorem exists_layout_two (T : ℕ) {a κ : ℝ} (ha1 : a ≤ 1 / 4) (hκ : 0 < κ) (hκa : κ < a / 1000) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m r p s₀ M : ℕ) (z₀ : Word T), 2 ≤ m →
    (m : ℝ) ≤ (n : ℝ) ^ κ → (n : ℝ) ^ κ ≤ 4 * m → (r : ℝ) ≤ (n : ℝ) ^ (κ / 10) → (n : ℝ) ^ (3 : ℕ) ≤ M → Even p → s₀ + 1 < p → p + 1884 * r ≤ 2 * m →
    ∃ L : Layout T, L.K = 2 * m ∧ L.r = r ∧ (∀ j, L.wa j = winAt p j) ∧ (∀ x, x ∈ L.Sh ↔ ((x.1 : ℕ) = s₀ ∨ (x.1 : ℕ) = s₀ + 1) ∧ x.2 = z₀) ∧
      L.Good a (κ / 2) n M (fun k => decide (Even k)) ∧ (2 * L.t : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2 := by
  obtain ⟨n₁, h₁⟩ := sizes T ha1 hκ hκa
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (ev_pow 2 (show κ < 1 by linarith))
  refine ⟨max n₁ n₂, fun n hn m r p s₀ M z₀ hm2 hK hK' hr hM hp hs₀ hpr => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h₁ n ((le_max_left _ _).trans hn) m M (by omega) hK hM
  have Kn : 2 * m ≤ n := by
    have := h₂ n ((le_max_right _ _).trans hn)
    rw [Real.rpow_one] at this
    have h : (2 : ℝ) * m ≤ n := by linarith
    exact_mod_cast h
  let L : Layout T :=
    { K := 2 * m, r := r, u := uOf T m M, t := tOf T m M, wa := winAt p, Sh := {(⟨s₀, by omega⟩, z₀), (⟨s₀ + 1, by omega⟩, z₀)}
      wa_end := fun j => by have := j.2; unfold winAt; omega
      wa_even := winAt_even hp
      wa_disj := winAt_disj p
      sh_win := fun x hx j => by
        left; unfold winAt
        rcases mem_insert.1 hx with rfl | hx
        · simp only; omega
        · rw [mem_singleton.1 hx]; simp only; omega
      t_le := e1 }
  refine ⟨L, rfl, rfl, fun _ => rfl, fun x => ?_, ?_, e3⟩
  · change x ∈ ({(⟨s₀, _⟩, z₀), (⟨s₀ + 1, _⟩, z₀)} : Finset _) ↔ _
    rw [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩]
    · rintro ⟨h1 | h1, h2⟩
      exacts [.inl (Prod.ext (Fin.ext h1) h2), .inr (Prod.ext (Fin.ext h1) h2)]
  · refine good_of_sizes (by omega) L rfl rfl (fun s => card_even m s) (fun s => ?_) Kn e2 e4 (e5 hm2) (e6 r hr hK')
    change #(({(⟨s₀, _⟩, z₀), (⟨s₀ + 1, _⟩, z₀)} : Finset (Fin (2 * m) × Word T)).filter fun x => decide (Even (x.1 : ℕ)) = s) = 1
    rw [filter_insert, filter_singleton]
    by_cases h : Even s₀ <;> cases s <;> simp [h, Nat.even_add_one]

end

end Decomp.Place
