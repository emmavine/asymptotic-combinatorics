module

public import Decomp.Place.Layout
public import Decomp.Place.Theorem

@[expose] public section

/-!
# The placement of the levels and of the copies of the commutator

`levels_placement`: the concrete form of Proposition 11.2 of the article. The restrictions are all pairs of unions of the same number of (word, class) in two
stages of suitable sides; this contains the pairs of levels, the pair `X, Z`, the classes and unions of classes in the windows, and the blocks of
the levels with a common suffix.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Filter Topology ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Commutator
open Realization.Slicing hiding ind

noncomputable section

namespace Layout

variable {T : ℕ} (L : Layout T)

/-- The cells of a stage for a set of pairs (word, class). -/
def cellsAt (s : Fin L.K) (Q : Finset (Word T × Cls)) : Finset L.Cell := Q.image fun w => (s, w.1, w.2)

open Classical in
/-- The arcs of the copies between two stages: (type, place at `s`, place at `s'`). -/
def arcsAt (s s' : Fin L.K) : Finset (L.Ty × Vertex × Vertex) :=
  univ.filter fun z => L.stg z.1 z.2.1 = s ∧ L.stg z.1 z.2.2 = s' ∧ (commutator.Arc z.2.1 z.2.2 ∨ commutator.Arc z.2.2 z.2.1)

variable {L}

lemma cellsAt_card (s : Fin L.K) (Q : Finset (Word T × Cls)) : #(L.cellsAt s Q) = #Q :=
  card_image_of_injective _ fun w w' h => by
    obtain ⟨-, h⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma card_pairs (T : ℕ) : Fintype.card (Word T × Cls) = 3 ^ T * 30 := by
  rw [Fintype.card_prod, card_word]; simp

/-- The number of arcs of the copies between two stages, for one copy of each type. -/
lemma arcsAt_card (s s' : Fin L.K) : #(L.arcsAt s s') ≤ 3 ^ T * (8340 * 8340) := by
  classical
  have : #(L.arcsAt s s') ≤ #(univ : Finset (Word T × Vertex × Vertex)) := by
    refine card_le_card_of_injOn (fun z => (z.1.2.2, z.2)) (fun _ _ => mem_univ _) fun z hz z' hz' h => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have e1 := (mem_filter.1 hz).2.1
    have e2 := (mem_filter.1 hz').2.1
    obtain ⟨a1, a2, -⟩ := L.stg_inj (e1.trans e2.symm)
    exact Prod.ext (Prod.ext a1 (Prod.ext a2 h1)) h2
  refine this.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, card_word, card_vertex]

variable {σ : Type} [DecidableEq σ] {sd : ℕ → σ} {i₀ j₀ : σ}

/-- The side of the stages alternates (or is constant, if `i₀ = j₀`). -/
def Alt (sd : ℕ → σ) (i₀ j₀ : σ) : Prop := ∀ k, sd k = if Even k then i₀ else j₀

lemma sd_stg (h : Alt sd i₀ j₀) (τ : L.Ty) (ζ : Vertex) : sd (L.stg τ ζ) = sd (stageOf ζ) := by
  rw [h, h]
  refine if_congr ?_ rfl rfl
  change Even (L.wa τ.1 + 314 * τ.2.1 + stageOf ζ) ↔ _
  have e : Even (L.wa τ.1 + 314 * τ.2.1) := (L.wa_even τ.1).add ((by decide : Even 314).mul_right _)
  rw [Nat.even_add]; tauto

lemma arcsAt_set (h : Alt sd i₀ j₀) {s s' : Fin L.K} (hs : sd s = i₀) (hs' : sd s' = j₀) :
    ArcSet (L.plan sd) commutator.Arc (fun ζ => sd (stageOf ζ)) i₀ j₀ (L.arcsAt s s') := by
  classical
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hz
  · change sd (stageOf z.2.1) = i₀; rw [← sd_stg h z.1, h1, hs]
  · change sd (stageOf z.2.2) = j₀; rw [← sd_stg h z.1, h2, hs']
  · exact h3

end Layout

open Layout

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ}

/-- The vertices of a level. -/
def lvl {L : Layout T} (cell : V → L.Cell) (x : Fin L.K × Word T) : Finset V := univ.filter fun v => ((cell v).1, (cell v).2.1) = x

/-- **The result of the placement.** `cell v` is the triple (stage, word, class) of `v`; `copies (j, f, z)` are the copies of the commutator in the
window `j`, the phase `f` and the word `z`. The nominal density of a restriction by `k` pairs (word, class) is `k u / M`. -/
structure LevelPlaced (L : Layout T) (sd : ℕ → σ) (i₀ j₀ : σ) (pt : V → σ) (ν : (Vertex → V) → ℝ) (a β D F Cₑ : ℝ) (nn : ℕ → ℕ) (n d M : ℕ)
    (G : SimpleGraph V) (I J : Finset V) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) : Prop where
  /-- exact quotas; disjoint copies which fill the cells of their roles -/
  placed : Placed (L.plan sd) pt ν cell copies
  /-- the conclusions of the restriction theorem, for all sets near the set of the active places -/
  restrict : ∀ (s s' : Fin L.K) (Q Q' : Finset (Word T × Cls)), sd s = i₀ → sd s' = j₀ → #Q = #Q' → Q.Nonempty →
    ∀ S, Mask.Near (blk G d I J) (radius a β D) ((n : ℝ) ^ (a / 10) / 2) S (active I J cell (L.cellsAt s Q) (L.cellsAt s' Q')) →
      Restricted a β D F nn n (blk G d I J) (#Q * (L.u / M)) (L.u / M) S
  /-- the energy of the edges of the copies between two stages -/
  energy : ∀ s s' : Fin L.K, sd s = i₀ → sd s' = j₀ → ∀ g ∈ slowSpace (placeWalk (blk G d I J)) (L.u / M / 4),
    En (copyEdges (R := L.plan sd) I J copies (L.arcsAt s s')) g ≤ Cₑ * (L.u / M) * En (blk G d I J) g

/-- The levels have the size `30 u`, or `30 u - t` for the short ones. -/
lemma lvl_card {L : Layout T} {sd : ℕ → σ} {pt : V → σ} {ν : (Vertex → V) → ℝ} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}
    (H : Placed (L.plan sd) pt ν cell copies) (x : Fin L.K × Word T) : #(lvl cell x) + (if x ∈ L.Sh then L.t else 0) = 30 * L.u := by
  classical
  rw [← sum_level x]
  refine congrArg₂ (· + ·) ?_ (if_congr Iff.rfl rfl rfl)
  rw [card_eq_sum_card_fiberwise (f := fun v => (cell v).2.2) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun c _ => ?_
  refine Eq.trans (congrArg card ?_) (H.count (x.1, x.2, c))
  ext v
  simp only [lvl, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; rw [← h1, ← h2]
  · intro h; rw [h]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The placement of the levels and of the copies.** -/
theorem levels_placement (T : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] (sd : ℕ → σ) (i₀ j₀ : σ) (hsd : Alt sd i₀ j₀) (a β D F c₀ C₁ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 4)
    (hβ : 0 ≤ β) (hD : 0 < D) (hF : 0 ≤ F) (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁) :
    ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d M : ℕ) (pt : V → σ) (I J : Finset V)
      (ν : (Vertex → V) → ℝ) (L : Layout T), Frame a β D F nn n G d M pt i₀ j₀ I J →
      CopyLaw a C₁ n G d M pt i₀ j₀ I J commutator.Arc (fun ζ => sd (stageOf ζ)) ν → L.Good a c₀ n M sd →
      ∃ (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)),
        LevelPlaced L sd i₀ j₀ pt ν a β D F (C₁ * (3 ^ T * (8340 * 8340)) + 1) nn n d M G I J cell copies := by
  intro nn
  set A : ℝ := β + D + 2 * a + 1 with hA
  obtain ⟨n₁, h₁⟩ := placementTheorem σ Vertex commutator.Arc (fun ζ => sd (stageOf ζ)) i₀ j₀ a β D F A c₀ 3 C₁ ha ha1 hβ hD hF (by rw [hA]; linarith) hc₀ (by norm_num) hC₁ nn
  set Cs : ℕ := ⌈A + 2⌉₊ with hCs
  set Bg : ℕ := 30 * 3 ^ T + 2 ^ (3 ^ T * 30) * 2 ^ (3 ^ T * 30) with hBg
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((ev_pow 4 (show -a / 8 < -a / 1000 by linarith)).and (eventually_ge_atTop (max (max 2 Bg) (nn Cs))))
  refine ⟨max n₁ n₂, fun n hn V _ _ G d M pt I J ν L H Lw Gd => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans hn
  obtain ⟨e1, e2⟩ := h₂ n ((le_max_right _ _).trans hn)
  have n2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans e2)
  have nB : Bg ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans e2)
  have nnC : nn Cs ≤ n := (le_max_right _ _).trans e2
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have M0 := H.M0
  have cardI : Fintype.card I = M := by
    rw [Fintype.card_coe, ← H.part i₀]; congr 1; ext x; simp [H.mem_I]
  have neI : Nonempty I := Fintype.card_pos_iff.1 (by rw [cardI]; exact H.size_pos)
  have large : (n : ℝ) ^ (A + 2) ≤ M := by
    have h1 := H.sector.toIsWeakSector.large ha n2 Cs nnC
    rw [cardI] at h1
    refine le_trans ?_ h1.le
    rw [← Real.rpow_natCast]; exact rpow_mono n1 (Nat.le_ceil _)
  have b30 : (30 * 3 ^ T : ℝ) ≤ n := by exact_mod_cast (show 30 * 3 ^ T ≤ n by omega)
  -- the error of the short levels
  have err : (30 * 3 ^ T : ℝ) * L.t ≤ (n : ℝ) ^ (-A) * M := by
    have h1 : (L.t : ℝ) ≤ n := by exact_mod_cast Gd.short
    calc (30 * 3 ^ T : ℝ) * L.t ≤ n * n := mul_le_mul b30 h1 (Nat.cast_nonneg _) r0.le
      _ = (n : ℝ) ^ (-A) * (n : ℝ) ^ (A + 2) := by
          rw [rpow_mul_rpow n1, show -A + (A + 2) = (1 : ℝ) + 1 by ring, Real.rpow_add r0, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left large (pp _).le
  have three : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * n * n := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.rpow_add r0, Real.rpow_add r0, Real.rpow_one]
  have Kn : (L.K : ℝ) ≤ n := by exact_mod_cast Gd.stages
  have uM : (L.u : ℝ) / M ≤ 1 := by
    rw [div_le_one M0]
    refine le_trans ?_ (Nat.cast_le.2 Gd.full)
    push_cast
    have : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) L.u]
  have pslow : (n : ℝ) ^ (-a / 1000) ≤ L.u / M := (le_div_iff₀ M0).2 Gd.dens
  have invn : (n : ℝ) ^ (-1 : ℝ) ≤ L.u / M := (rpow_mono n1 (by linarith)).trans pslow
  have cardT : Fintype.card L.Ty = L.r * (6 * 3 ^ T) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_word]; simp
  have rK : L.r ≤ L.K := by
    by_contra c
    have h1 : L.r ≤ #(univ : Finset (Fin L.K)) := by
      have : Function.Injective fun j : Fin L.r => (⟨L.wa j, by have := L.wa_end j; omega⟩ : Fin L.K) := fun j j' h => by
        by_contra q
        have : L.wa j = L.wa j' := congrArg Fin.val h
        rcases L.wa_disj _ _ q with h | h <;> omega
      simpa using Fintype.card_le_of_injective _ this
    rw [card_univ, Fintype.card_fin] at h1
    exact c h1
  -- the plan
  have good : (L.plan sd).Good c₀ 3 n M (fun ζ => sd (stageOf ζ)) := by
    refine ⟨fun τ ζ τ' ζ' h => L.role_inj h, fun τ ζ => quota_role τ ζ, fun τ ζ => sd_stg hsd τ ζ, fun s => ?_, fun c => ?_, ?_, ?_, ?_⟩
    · have h1 := sum_side (L := L) (sd := sd) s
      have h2 := Gd.total s
      change ∑ c ∈ univ.filter (fun c : L.Cell => sd c.1 = s), L.quota c = M
      omega
    · change (n : ℝ) ^ (-3 : ℝ) * M ≤ L.quota c
      have h1 : (L.u : ℝ) ≤ 2 * L.quota c := by exact_mod_cast (quota_le c).2.2
      have h2 : 2 * (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-a / 1000) := by
        calc 2 * (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right r2 (pp _).le
          _ ≤ _ := by rw [rpow_mul_rpow n1]; exact rpow_mono n1 (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 M0.le
      have h4 := Gd.dens
      linarith
    · change (Fintype.card L.Cell : ℝ) ≤ _
      have : Fintype.card L.Cell = L.K * (3 ^ T * 30) := by rw [Fintype.card_prod, card_pairs, Fintype.card_fin]
      rw [this, three]; push_cast
      have h1 : (3 : ℝ) ^ T * 30 ≤ n := by linarith
      calc (L.K : ℝ) * (3 ^ T * 30) ≤ n * n := by gcongr
        _ ≤ n * n * n := le_mul_of_one_le_right (by positivity) (by linarith)
    · change (Fintype.card L.Ty : ℝ) ≤ _
      rw [cardT, three]; push_cast
      have h1 : (6 : ℝ) * 3 ^ T ≤ n := by have : (0 : ℝ) < 3 ^ T := by positivity
                                          linarith
      have h2 : (L.r : ℝ) ≤ n := le_trans (by exact_mod_cast rK) Kn
      calc (L.r : ℝ) * (6 * 3 ^ T) ≤ n * n := by gcongr
        _ ≤ n * n * n := le_mul_of_one_le_right (by positivity) (by linarith)
    · change ∑ _t : L.Ty, (L.u : ℝ) ≤ _
      rw [sum_const, card_univ, cardT, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) Gd.load
      push_cast; ring
  -- the restrictions
  classical
  set κ : Type := {x : Fin L.K × Fin L.K × Finset (Word T × Cls) × Finset (Word T × Cls) // sd x.1 = i₀ ∧ sd x.2.1 = j₀ ∧ #x.2.2.1 = #x.2.2.2 ∧ x.2.2.1.Nonempty} with hκ
  have qsum : ∀ (s : Fin L.K) (Q : Finset (Word T × Cls)), |∑ c ∈ L.cellsAt s Q, (L.quota c : ℝ) - #Q * (L.u / M) * M| ≤ (n : ℝ) ^ (-A) * M := by
    intro s Q
    refine le_trans ?_ err
    have h1 : (#Q : ℝ) * (L.u / M) * M = ∑ _c ∈ L.cellsAt s Q, (L.u : ℝ) := by
      rw [sum_const, cellsAt_card, nsmul_eq_mul]; field_simp
    rw [h1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (L.t : ℝ)) fun c _ => ?_).trans ?_)
    · obtain ⟨q1, q2, -⟩ := quota_le c
      have q1 : (L.quota c : ℝ) ≤ L.u := by exact_mod_cast q1
      have q2 : (L.u : ℝ) ≤ L.quota c + L.t := by exact_mod_cast q2
      exact abs_le.2 ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) L.t]⟩
    · rw [sum_const, cellsAt_card, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have := card_le_univ Q
      rw [card_pairs] at this
      calc (#Q : ℝ) ≤ ((3 ^ T * 30 : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
  have cκ : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    have h1 : Fintype.card κ ≤ L.K * (L.K * (2 ^ (3 ^ T * 30) * 2 ^ (3 ^ T * 30))) := by
      refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, card_pairs, Fintype.card_fin]
    have h2 : (Fintype.card κ : ℝ) ≤ (L.K : ℝ) * (L.K * ((2 ^ (3 ^ T * 30) * 2 ^ (3 ^ T * 30) : ℕ) : ℝ)) := by exact_mod_cast h1
    have h3 : ((2 ^ (3 ^ T * 30) * 2 ^ (3 ^ T * 30) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ^ (3 ^ T * 30) * 2 ^ (3 ^ T * 30) ≤ n)
    rw [three, mul_assoc]
    exact h2.trans (mul_le_mul Kn (mul_le_mul Kn h3 (Nat.cast_nonneg _) r0.le) (by positivity) r0.le)
  have Dm : ∀ k : κ, Demand (L.plan sd) a A n M i₀ j₀ (L.cellsAt k.1.1 k.1.2.2.1) (L.cellsAt k.1.2.1 k.1.2.2.2) (#k.1.2.2.1 * (L.u / M)) (L.u / M) := by
    rintro ⟨⟨s, s', Q, Q'⟩, h1, h2, h3, h4⟩
    have c1 : (1 : ℝ) ≤ #Q := by exact_mod_cast h4.card_pos
    have u0 : (0 : ℝ) ≤ L.u / M := by positivity
    refine ⟨fun c hc => ?_, fun c hc => ?_, pslow, le_mul_of_one_le_left u0 c1, ?_, qsum s Q, ?_⟩
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hc; exact h1
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hc; exact h2
    · have := card_le_univ Q
      rw [card_pairs] at this
      rw [← mul_div_assoc, div_le_one M0]
      have h5 : #Q * L.u ≤ M := (Nat.mul_le_mul_right _ this).trans (by have := Gd.full; linarith)
      exact_mod_cast h5
    · have := qsum s' Q'
      simp only at h3
      rw [← h3] at this; exact this
  set ηt : Type := {x : Fin L.K × Fin L.K // sd x.1 = i₀ ∧ sd x.2 = j₀} with hη
  have cη : (Fintype.card ηt : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    have h1 : Fintype.card ηt ≤ L.K * L.K := (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
    have h2 : (Fintype.card ηt : ℝ) ≤ (L.K : ℝ) * L.K := by exact_mod_cast h1
    rw [three]
    refine h2.trans ((mul_le_mul Kn Kn (Nat.cast_nonneg _) r0.le).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
  obtain ⟨cell, copies, Pl, R1, R2⟩ := h₁ n g1 V G d M pt I J ν (L.plan sd) H Lw good κ (fun k => L.cellsAt k.1.1 k.1.2.2.1) (fun k => L.cellsAt k.1.2.1 k.1.2.2.2)
    (fun k => #k.1.2.2.1 * (L.u / M)) (fun _ => L.u / M) cκ Dm ηt (fun e => L.arcsAt e.1.1 e.1.2) (L.u / M / 4) cη (fun e => arcsAt_set hsd e.2.1 e.2.2)
    (by linarith) (by linarith)
  refine ⟨cell, copies, Pl, fun s s' Q Q' hs hs' hQ hQ' S hS => R1 ⟨(s, s', Q, Q'), hs, hs', hQ, hQ'⟩ S hS, fun s s' hs hs' g hg => ?_⟩
  refine (R2 ⟨(s, s'), hs, hs'⟩ g hg).trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg H.sector.bisto.nonneg g))
  have h1 : ∑ z ∈ L.arcsAt s s', ((L.plan sd).qT z.1 : ℝ) ≤ 3 ^ T * (8340 * 8340) * L.u := by
    change ∑ _z ∈ L.arcsAt s s', (L.u : ℝ) ≤ _
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast arcsAt_card s s'
  have h2 : C₁ * (∑ z ∈ L.arcsAt s s', ((L.plan sd).qT z.1 : ℝ)) / M ≤ C₁ * (3 ^ T * (8340 * 8340)) * (L.u / M) := by
    rw [mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 M0.le
  rw [add_mul, one_mul]
  exact add_le_add h2 invn

end

end Decomp.Place
