module

public import Decomp.Reserve.Layouts

@[expose] public section

/-!
# The placement, the network and the virtual places in one structure

`Base` treats the cases of one and of two parts together, at the scale `n = d`. `exists_base`: it exists for every host of the criterion.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place Decomp.Net Decomp.Commutator Realization

noncomputable section

/-- The level which lends its vertices to a short level: ten stages later. -/
def lend {T : ℕ} (L : Layout T) (x : Fin L.K × Word T) : Fin L.K × Word T :=
  (⟨if (x.1 : ℕ) + 10 < L.K then (x.1 : ℕ) + 10 else x.1, by have := x.1.2; split_ifs <;> omega⟩, x.2)

/-- The dispersion of the placement, gap and size, at the scale `d`. -/
structure Base {V σ' : Type} [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] {T : ℕ} (a β D κ Cₑ : ℝ) (nn : ℕ → ℕ) (n M : ℕ) (G : SimpleGraph V) (I J : Finset V) (sd : ℕ → σ')
    (i₀ j₀ : σ') (pt : V → σ') (μ : (Vertex → V) → ℝ) (L : Layout T) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (vt : Fin L.K × Word T → Finset V)
    (mt : Fin 3 → V → V) (l : Fin T) (e : ℕ) (z₀ : Word T) : Prop where
  alt : Layout.Alt sd i₀ j₀
  frame : Frame a β D 1 nn n G n M pt i₀ j₀ I J
  geo : Geo L e z₀
  parts : (¬ Even L.K ∧ i₀ = j₀) ∨ (Even L.K ∧ i₀ ≠ j₀ ∧ e = 2)
  shape : (I = univ ∧ J = univ) ∨ J = Iᶜ
  placed : LevelPlaced L sd i₀ j₀ pt μ a β D 1 Cₑ nn n n M G I J cell copies
  inj : ∀ φ, μ φ ≠ 0 → Function.Injective φ
  virt : Virtual cell (lend L) vt
  choice : Choice L sd (lend L)
  net : Network G cell copies l mt
  last : ∀ i, i ≤ l
  free : FreeSectors cell mt sd i₀ j₀ a β D 1 nn n n M G I J
  sizes : Sizes L a κ n M
  big : (n : ℝ) ^ (3 : ℕ) ≤ M

lemma lend_val {T : ℕ} {L : Layout T} {e : ℕ} {z₀ : Word T} (H : Geo L e z₀) {x : Fin L.K × Word T} (hx : x ∈ L.Sh) : ((lend L x).1 : ℕ) = x.1 + 10 := by
  have h1 := ((H.sh x).1 hx).1
  have := H.big; have := H.e12
  change (if (x.1 : ℕ) + 10 < L.K then (x.1 : ℕ) + 10 else x.1) = _
  rw [if_pos (by omega)]

lemma choice_lend {T : ℕ} {L : Layout T} {e : ℕ} {z₀ : Word T} (H : Geo L e z₀) {σ' : Type} {sd : ℕ → σ'} {i₀ j₀ : σ'} (h : Layout.Alt sd i₀ j₀) : Choice L sd (lend L) := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx hx' => ?_, fun x hx => ?_⟩
  · have h1 := lend_val H hx
    have h2 := lend_val H hy
    rw [hxy, h2] at h1
    exact Prod.ext (Fin.ext (by omega)) (((H.sh x).1 hx).2.trans ((H.sh y).1 hy).2.symm)
  · have h1 := lend_val H hx
    have h2 := ((H.sh _).1 hx').1
    have h3 := ((H.sh x).1 hx).1
    have := H.e12; omega
  · rw [lend_val H hx, h, h]
    refine if_congr ?_ rfl rfl
    rw [Nat.even_add]; simp [show Even 10 by decide]

/-- A part of the host is larger than every fixed power of `n`. -/
lemma part_large {V σ' : Type} [Fintype V] [DecidableEq V] [Fintype σ'] [DecidableEq σ'] {a β D : ℝ} (ha : 0 < a) {nn : ℕ → ℕ} {n M : ℕ} {G : SimpleGraph V} {I J : Finset V}
    {i₀ j₀ : σ'} {pt : V → σ'} (F : Frame a β D 1 nn n G n M pt i₀ j₀ I J) (hn : 2 ≤ n) (C : ℕ) (hC : nn C ≤ n) : (n : ℝ) ^ C ≤ M := by
  have cardI : Fintype.card I = M := by
    rw [Fintype.card_coe, ← F.part i₀]; congr 1; ext x; simp [F.mem_I]
  have : Nonempty I := Fintype.card_pos_iff.1 (by rw [cardI]; exact F.size_pos)
  have := (F.sector.toIsWeakSector.large ha hn C hC).le
  rwa [cardI] at this

/-- **The base of the construction exists**, for one or two parts. -/
theorem exists_base (a B A ρ κ : ℝ) (T : ℕ) (hT : 0 < T) (ha : 0 < a) (hB : 1 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (hκ : 0 < κ) (hκa : κ < ad a A ρ / 1000) (nn : ℕ → ℕ) (n₁ : ℕ) : ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (μ : (Vertex → V) → ℝ), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J → PatternLaw a A ρ (scale V) G d I J μ → n₁ ≤ d ∧
      ∃ (σ' : Type) (_ : Fintype σ') (_ : DecidableEq σ') (M : ℕ) (sd : ℕ → σ') (i₀ j₀ : σ') (pt : V → σ') (L : Layout T) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V))
        (vt : Fin L.K × Word T → Finset V) (mt : Fin 3 → V → V) (l : Fin T) (e : ℕ),
        Base (ad a A ρ) (B / a) (1 / a) κ (A * (3 ^ T * (8340 * 8340)) + 1) (nnd A nn) d M G I J sd i₀ j₀ pt μ L cell copies vt mt l e (fun _ => 0) := by
  have a0 := ad_pos (ρ := ρ) ha hA hρ
  have a1 : ad a A ρ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨m₁, h₁⟩ := layout_one T hT a1 hκ hκa (fun _ => 0)
  obtain ⟨m₂, h₂⟩ := layout_two T hT a1 hκ hκa (fun _ => 0)
  obtain ⟨N₁, H₁⟩ := host_network_one a B A ρ (κ / 2) T ha hB hA hρ (by linarith) nn
  obtain ⟨N₂, H₂⟩ := host_network_two a B A ρ (κ / 2) T ha hB hA hρ (by linarith) nn
  obtain ⟨N₃, H₃⟩ := scale_large (B := B) (A := A) (nn := nn) ha (max (max m₁ m₂) (max (max 2 (nnd A nn 3)) n₁))
  refine ⟨max (max N₁ N₂) N₃, fun V _ _ G d I J μ hN H P => ?_⟩
  have g1 : N₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have g2 : N₂ ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨h1, h2, h3, h4, h5⟩ := H₃ V G d I J ((le_max_right _ _).trans hN) H
  have k1 : m₁ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans h5)
  have k2 : m₂ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans h5)
  have k3 : 2 ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h5))
  have k4 : nnd A nn 3 ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h5))
  refine ⟨(le_max_right _ _).trans ((le_max_right _ _).trans h5), ?_⟩
  let l : Fin T := ⟨T - 1, by omega⟩
  have hl : ∀ i, i ≤ l := fun i => Fin.le_def.2 (by have := i.2; simp only [l]; omega)
  rcases H.shape with ⟨rfl, rfl⟩ | hsh
  · obtain ⟨F, P'⟩ := host_one H P ha (by linarith) hA hρ h2 h1 h3 h4
    have big := part_large a0 F k3 3 k4
    obtain ⟨L, geo, good, sz, hK⟩ := h₁ d k1 _ big
    obtain ⟨cell, copies, pl, hnet⟩ := H₁ V G d μ L g1 H P good
    obtain ⟨mt, net, fr⟩ := hnet l
    obtain ⟨vt, hvt⟩ := exists_virtual pl.placed (lend L)
    exact ⟨Unit, inferInstance, inferInstance, _, _, _, _, _, L, cell, copies, vt, mt, l, 1, alt_one, F, geo, .inl ⟨hK, rfl⟩, .inl ⟨rfl, rfl⟩, pl, P'.injective, hvt, choice_lend geo alt_one,
      net, hl, fr, sz, big⟩
  · obtain ⟨-, F, P'⟩ := host_two H hsh P ha (by linarith) hA hρ h2 h1 h3 h4
    have big := part_large a0 F k3 3 k4
    obtain ⟨L, geo, good, sz, hK⟩ := h₂ d k2 _ big
    obtain ⟨cell, copies, pl, hnet⟩ := H₂ V G d I J μ L g2 H hsh P good
    obtain ⟨mt, net, fr⟩ := hnet l
    obtain ⟨vt, hvt⟩ := exists_virtual pl.placed (lend L)
    exact ⟨Bool, inferInstance, inferInstance, _, _, _, _, _, L, cell, copies, vt, mt, l, 2, alt_two, F, geo, .inr ⟨hK, by simp, rfl⟩, .inr hsh.1, pl, P'.injective, hvt, choice_lend geo alt_two,
      net, hl, fr, sz, big⟩

end

end Decomp.Reserve
