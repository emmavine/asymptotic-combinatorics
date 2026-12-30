module

public import Decomp.Net.Build
public import Decomp.Net.ToWindow
public import Decomp.Place.Main

@[expose] public section

/-!
# The network (Proposition 11.3 of the article): results

* `networkTheorem : NetworkTheorem`: for every placement as in `LevelPlaced`.
* `host_network_one`, `host_network_two`: under the hypotheses of `HostCriterion`, for every layout as in `Layout.Good`.
* `Network.allowed`: the designated matchings follow the rules of the levels.
* `Network.finish`: the termination theorem, with the hypothesis `Window` replaced by the network.
* `Network.realizable`: factors which follow the three matchings exist, and then `Window` holds in every window, with the commands of all the copies.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Filter ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Place Decomp.Commutator Relation Equiv
open Realization.Slicing hiding ind

noncomputable section

/-- **The network.** -/
theorem networkTheorem : NetworkTheorem := by
  intro T a β D F Cₑ ha hβ hD hF hC nn
  obtain ⟨C₁, hC₁, h0⟩ := link (a / 3) (β + a / 50) D (F + 2) (by linarith) (by linarith) hD (by linarith)
  obtain ⟨n₁, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := exists_large a β (Cₑ + 3 * (3 ^ T * 30 + 3) * inc T C₁) ha nn
  refine ⟨max n₁ n₂, fun n hn V σ _ _ _ _ sd i₀ j₀ G d M pt I J ν L cell copies hsd Fr hν he hu H l => ?_⟩
  refine network_at (C₁ := C₁) (Cm := Cₑ + 3 * (3 ^ T * 30 + 3) * inc T C₁) ⟨ha, hsd, Fr, hν, he, ?_, H, h2 n ((le_max_right _ _).trans hn), ?_, hC₁⟩ hC le_rfl l
  · rwa [le_div_iff₀ Fr.M0]
  · exact h1 n ((le_max_left _ _).trans hn)

/-- **The network in a host with one part.** -/
theorem host_network_one (a B A ρ c₀ : ℝ) (T : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (nn : ℕ → ℕ) : ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ν : (Vertex → V) → ℝ) (L : Layout T), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d univ univ → PatternLaw a A ρ (scale V) G d univ univ ν → L.Good (ad a A ρ) c₀ d (Fintype.card V) (fun _ => ()) →
      ∃ (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)), LevelPlaced L (fun _ => ()) () () (fun _ : V => ()) ν (ad a A ρ) (B / a) (1 / a) 1
        (A * (3 ^ T * (8340 * 8340)) + 1) (nnd A nn) d d (Fintype.card V) G univ univ cell copies ∧
          ∀ l : Fin T, ∃ mt : Fin 3 → V → V, Network G cell copies l mt ∧
            FreeSectors cell mt (fun _ => ()) () () (ad a A ρ) (B / a) (1 / a) 1 (nnd A nn) d d (Fintype.card V) G univ univ := by
  have T1 : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
  obtain ⟨n₀, h₀⟩ := networkTheorem T (ad a A ρ) (B / a) (1 / a) 1 (A * (3 ^ T * (8340 * 8340)) + 1) (ad_pos ha hA hρ) (by positivity) (by positivity)
    zero_le_one (by nlinarith) (nnd A nn)
  obtain ⟨N₀, hN₀⟩ := scale_large (B := B) (A := A) (nn := nn) ha n₀
  obtain ⟨N₁, hN₁⟩ := host_placement_one a B A ρ c₀ T ha hB hA hρ hc₀ nn
  refine ⟨max N₀ N₁, fun V _ _ G d ν L hN H P Gd => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ V G d univ univ ((le_max_left _ _).trans hN) H
  obtain ⟨F1, F2⟩ := host_one H P ha (by linarith) hA hρ h2 h1 h3 h4
  obtain ⟨cell, copies, Pl⟩ := hN₁ V G d ν L ((le_max_right _ _).trans hN) H P Gd
  exact ⟨cell, copies, Pl, h₀ d h5 V Unit _ _ _ G d _ _ _ _ ν L cell copies alt_one F1 F2.injective F2.edge Gd.dens Pl⟩

/-- **The network in a bipartite host.** -/
theorem host_network_two (a B A ρ c₀ : ℝ) (T : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (nn : ℕ → ℕ) : ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (ν : (Vertex → V) → ℝ) (L : Layout T), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J → (J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J)) → PatternLaw a A ρ (scale V) G d I J ν →
      L.Good (ad a A ρ) c₀ d #I (fun k => decide (Even k)) →
      ∃ (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)), LevelPlaced L (fun k => decide (Even k)) true false (fun v => decide (v ∈ I)) ν (ad a A ρ) (B / a) (1 / a) 1
        (A * (3 ^ T * (8340 * 8340)) + 1) (nnd A nn) d d #I G I J cell copies ∧
          ∀ l : Fin T, ∃ mt : Fin 3 → V → V, Network G cell copies l mt ∧
            FreeSectors cell mt (fun k => decide (Even k)) true false (ad a A ρ) (B / a) (1 / a) 1 (nnd A nn) d d #I G I J := by
  have T1 : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
  obtain ⟨n₀, h₀⟩ := networkTheorem T (ad a A ρ) (B / a) (1 / a) 1 (A * (3 ^ T * (8340 * 8340)) + 1) (ad_pos ha hA hρ) (by positivity) (by positivity)
    zero_le_one (by nlinarith) (nnd A nn)
  obtain ⟨N₀, hN₀⟩ := scale_large (B := B) (A := A) (nn := nn) ha n₀
  obtain ⟨N₁, hN₁⟩ := host_placement_two a B A ρ c₀ T ha hB hA hρ hc₀ nn
  refine ⟨max N₀ N₁, fun V _ _ G d I J ν L hN H hsh P Gd => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ V G d I J ((le_max_left _ _).trans hN) H
  obtain ⟨-, F1, F2⟩ := host_two H hsh P ha (by linarith) hA hρ h2 h1 h3 h4
  obtain ⟨cell, copies, Pl⟩ := hN₁ V G d I J ν L ((le_max_right _ _).trans hN) H hsh P Gd
  exact ⟨cell, copies, Pl, h₀ d h5 V Bool _ _ _ G d _ _ _ _ ν L cell copies alt_two F1 F2.injective F2.edge Gd.dens Pl⟩

/-! ## Use in the termination theorem -/

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T} {sd : ℕ → σ} {pt : V → σ} {ν : (Vertex → V) → ℝ}
  {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)} {G : SimpleGraph V} {l : Fin T} {mt : Fin 3 → V → V}

/-- **The designated edges are different physical edges**, whatever the colours, the windows and the directions. -/
theorem Network.edges_distinct (N : Network G cell copies l mt) {j j' : Fin L.r} {v v' : V} (hv : InW cell j v) (hv' : InW cell j' v') {c c' : Fin 3}
    (h : (v = v' ∧ mt c v = mt c' v') ∨ (v = mt c' v' ∧ mt c v = v')) : v = v' ∧ c = c' := by
  rcases h with ⟨rfl, h⟩ | ⟨h1, h2⟩
  · exact ⟨rfl, N.disj j v hv h⟩
  · have s1 := N.stage j v hv c
    have s2 := N.stage j' v' hv' c'
    rw [h2] at s1
    rw [← h1] at s2
    omega

/-- A designated edge joins two consecutive stages of a window: the other pairs of stages contain none. -/
theorem Network.des_consec (N : Network G cell copies l mt) {v w : V} (h : Des cell mt v w) : Consec L (sg' cell v) (sg' cell w) := by
  obtain ⟨j, c, ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩ := h
  · have s1 := N.stage j v hv c
    unfold InW at hv
    exact ⟨j, sg' cell v - L.wa j, by omega, .inl ⟨by omega, by omega⟩⟩
  · have s1 := N.stage j w hv c
    unfold InW at hv
    exact ⟨j, sg' cell w - L.wa j, by omega, .inr ⟨by omega, by omega⟩⟩

/-- In a window there is no virtual place: the completed levels of `LevelPlaced.level_sector` are the levels. -/
lemma ext_window {al : Fin L.K × Word T → Fin L.K × Word T} {vt : Fin L.K × Word T → Finset V} (hv : Virtual cell al vt) {x : Fin L.K × Word T} {j : Fin L.r}
    (h1 : L.wa j ≤ x.1) (h2 : (x.1 : ℕ) < L.wa j + 1884) : Place.ext cell vt x = lvl cell x := by
  have : x ∉ L.Sh := fun h => by have := L.sh_win x h j; omega
  unfold Place.ext; rw [hv.none x this, union_empty]

/-- A designated arc is allowed for every colour of the last groups, `g ≥ T - 1`. -/
theorem Network.allowed (N : Network G cell copies l mt) {Λ : LevelData V L.K T} (hst : ∀ v, Λ.stage v = (cell v).1) (hwd : ∀ v, Λ.word v = (cell v).2.1)
    (hl : ∀ i, i ≤ l) {j : Fin L.r} (hpos : ∀ i, Λ.pos i < L.wa j) {g : ℕ} (hg : T ≤ g + 1) {v : V} (hv : InW cell j v) (c : Fin 3) : Λ.Allowed g v (mt c v) := by
  have h1 : Λ.stage (mt c v) = Λ.stage v + 1 := by rw [hst, hst]; exact N.stage j v hv c
  have h2 : ∀ i, Λ.stage v ≠ Λ.pos i := fun i => by
    have a1 := hpos i
    have a2 : L.wa j ≤ Λ.stage v := by rw [hst]; exact hv.1
    omega
  refine ⟨.inl ⟨by omega, fun m _ => by omega⟩, fun i hi => absurd hi (h2 i), fun i hi => absurd hi (h2 i), fun i hi => absurd hi (h2 i), fun _ i hi => ?_⟩
  have : i = l := by
    rcases hi with h | h
    · refine le_antisymm (hl i) (Fin.le_def.2 ?_)
      have := l.2; omega
    · exact le_antisymm (hl i) (h l)
  rw [this, hwd, hwd]
  exact N.digit j v hv c

/-- **Termination with the network.** The colours of group `≥ T` have different windows `pr c`; the two auxiliary colours `x₀, x₂` of group `T - 1` are the same in all
the windows. In the window of `c` the colours `x₀, c, x₂` follow the three designated matchings, and every other colour goes to the next stage and keeps its digits.
With the extraction hypotheses, the arcs of the family `σ₀` decompose into Hamilton circuits, one for each colour. -/
theorem Network.finish (N : Network G cell copies l mt) (H : Placed (L.plan sd) pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ)
    {C : Type*} [Finite C] {Λ : LevelData V L.K T} {g : C → ℕ} {σ₀ : C → Perm V} (hst : ∀ v, Λ.stage v = (cell v).1) (hwd : ∀ v, Λ.word v = (cell v).2.1)
    (hl : ∀ i, i ≤ l) (hF : Family Λ g σ₀) (hE : ∀ i, Λ.Extraction g i (Λ.FreeArc g σ₀ i)) (pr : {c // T ≤ g c} → Fin L.r) (hpr : Function.Injective pr)
    (hmark : ∀ c, L.wa (pr c) ∈ Λ.marks) (hpos : ∀ c i, Λ.pos i < L.wa (pr c)) {x₀ x₂ : C} (hx : x₀ ≠ x₂) (hx₀ : g x₀ + 1 = T) (hx₂ : g x₂ + 1 = T)
    (hdes : ∀ (c : {c // T ≤ g c}) v, InW cell (pr c) v → σ₀ x₀ v = mt 0 v ∧ σ₀ c v = mt 1 v ∧ σ₀ x₂ v = mt 2 v)
    (hoth : ∀ (c : {c // T ≤ g c}) v, InW cell (pr c) v → ∀ d, d ≠ x₀ → d ≠ c → d ≠ x₂ →
      sg' cell (σ₀ d v) = sg' cell v + 1 ∧ ∀ i, LevelData.Kept (g d) i → (cell (σ₀ d v)).2.1 i = (cell v).2.1 i) :
    ∃ σ : C → Perm V, (∀ c, IsCircuit (σ c)) ∧ (∀ x, Function.Injective fun c => σ c x) ∧ ∀ x y, (∃ c, σ c x = y) ↔ ∃ c, σ₀ c x = y := by
  have key : ∀ (c : C) (hc : T ≤ g c), ∃ w : Window Λ g σ₀ l c, w.a = L.wa (pr ⟨c, hc⟩) ∧ w.b = L.wa (pr ⟨c, hc⟩) + 1883 := by
    intro c hc
    have n0 : x₀ ≠ c := fun h => by rw [h] at hx₀; omega
    have n2 : x₂ ≠ c := fun h => by rw [h] at hx₂; omega
    obtain ⟨w, h1, h2, -⟩ := N.exists_window H hν (σ₀ := σ₀) (g := g) hst hwd hl (pr ⟨c, hc⟩) (co := ![x₀, c, x₂]) (by
        intro i i' h
        fin_cases i <;> fin_cases i' <;> simp at h ⊢
        exacts [n0 h, hx h, n0 h.symm, n2 h.symm, hx h.symm, n2 h]) (hmark _) (hpos _) (fun i => by
        fin_cases i
        · exact hx₀.ge
        · exact hc.trans (Nat.le_succ _)
        · exact hx₂.ge) (fun v hv i => by
        obtain ⟨a0, a1, a2⟩ := hdes ⟨c, hc⟩ v hv
        fin_cases i
        exacts [a0, a1, a2]) (fun d hd v hv => hoth ⟨c, hc⟩ v hv d (hd 0) (hd 1) (hd 2)) fun v _ => hF.inj v
    exact ⟨w, h1, h2⟩
  choose w h1 h2 using key
  refine Decomp.finish hF hE hl w fun c hc c' hc' hcc => ?_
  rw [h1, h1, h2, h2]
  have := L.wa_disj (pr ⟨c, hc⟩) (pr ⟨c', hc'⟩) fun h => hcc (congrArg Subtype.val (hpr h))
  omega

/-- **`Window` holds with real commands.** Three factors which follow the matchings in all the windows exist; for them, every window has the structure `Window`,
whose commands are the nine commands of each copy, and there is at least one copy. -/
theorem Network.realizable (N : Network G cell copies l mt) (H : Placed (L.plan sd) pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (hu : 0 < L.u)
    {Λ : LevelData V L.K T} (hst : ∀ v, Λ.stage v = (cell v).1) (hwd : ∀ v, Λ.word v = (cell v).2.1) (hl : ∀ i, i ≤ l)
    (hmark : ∀ j, L.wa j ∈ Λ.marks) (hpos : ∀ j i, Λ.pos i < L.wa j) :
    ∃ σ₀ : Fin 3 → Perm V, (∀ j v, InW cell j v → ∀ c, σ₀ c v = mt c v) ∧
      ∀ j, ∃ w : Window Λ (fun _ => T) σ₀ l (1 : Fin 3), w.a = L.wa j ∧ w.b = L.wa j + 1883 ∧ Nonempty w.Cmd := by
  classical
  have ex : ∀ c, ∃ S : Perm V, ∀ j v, InW cell j v → S v = mt c v := by
    intro c
    let p : V → Prop := fun v => ∃ j, InW cell j v
    have inj : Function.Injective fun v : {v // p v} => mt c v := by
      rintro ⟨v, j, hv⟩ ⟨v', j', hv'⟩ h
      have h : mt c v = mt c v' := h
      have s1 := N.stage j v hv c
      have s2 := N.stage j' v' hv' c
      rw [← h, s1] at s2
      have : j = j' := by
        by_contra q
        unfold InW at hv hv'
        rcases L.wa_disj _ _ q with h | h <;> omega
      subst this
      exact Subtype.ext (N.inj j v v' hv hv' c h)
    let e : {v // p v} ≃ {w // w ∈ Set.range fun v : {v // p v} => mt c v} := Equiv.ofInjective _ inj
    refine ⟨e.extendSubtype, fun j v hv => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e v ⟨j, hv⟩]; rfl
  choose S hS using ex
  refine ⟨S, fun j v hv c => hS c j v hv, fun j => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := N.exists_window H hν (g := fun _ => T) (σ₀ := S) hst hwd hl j (co := id) Function.injective_id (hmark j) (hpos j) (fun _ => Nat.le_succ _)
    (fun v hv c => hS c j v hv) (fun d hd => absurd rfl (hd d)) fun v hv => by
      have := N.disj j v hv
      exact fun c c' h => this (by simp only at h ⊢; rwa [hS c j v hv, hS c' j v hv] at h)
  refine ⟨w, h1, h2, ?_⟩
  rw [h3]
  have h4 : #(copies (j, 0, fun _ => 0)) = L.u := H.card _
  obtain ⟨φ, hφ⟩ := card_pos.1 (h4 ▸ hu)
  exact ⟨(⟨((j, 0, fun _ => 0), φ), rfl, hφ⟩, 0)⟩

end

end Decomp.Net
