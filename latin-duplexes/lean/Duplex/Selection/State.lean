module

public import Duplex.Selection.Budget
public import Duplex.Selection.Spread

@[expose] public section

/-!
# The states of the construction

A `State` contains a population, a list of phases, a test on a domain which contains the current one, and two counters: `t` for the
tests of this list, `j` for the reductions of the centres. The rank increases in every action, and it is at most a power of the
logarithm. `Valid.renew` is the common part of the three actions which choose a new test.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- The largest number of tests for one list. -/
def tau (n : ℕ) : ℕ := ⌊1700 * (1 + Real.log n) ^ 3⌋₊

/-- The rank, from the layer, the length of the list, the number of reductions, and the number of tests. -/
def rank (n i p j t : ℕ) : ℕ := (i + p + j) * (tau n + 1) + t

theorem rank_lt {i p j t i' p' j' t' : ℕ} (ht : t ≤ tau n) (hl : i + p + j < i' + p' + j' ∨ i + p + j = i' + p' + j' ∧ t < t') :
    rank n i p j t < rank n i' p' j' t' := by
  unfold rank
  rcases hl with h | ⟨h, h'⟩
  · nlinarith
  · rw [h]
    omega

structure State (L : Square n) where
  P : Pop n
  /-- The letters removed in the initial layer; empty during this layer. -/
  X₀ : Finset (Letter n)
  φ : ℕ → Phase n
  δ : ℕ → Cell n → ℝ
  p : ℕ
  C₀ : Finset (Cell n)
  T : Test L C₀ δ p (tiny n)
  t : ℕ
  j : ℕ

structure Valid (K : Core L) (E : Exps) (η : ℝ) (i : ℕ) (s : State L) : Prop where
  layer : i ≤ E.top
  cuts : s.j ≤ E.cuts
  budget : Budget K E η i (rank n i s.p s.j s.t) s.j s.X₀ s.P
  chain : Chain L s.C₀ (height E n) s.φ s.δ s.p
  kept : dom K s.P ⊆ s.T.kept (n ^ᵣ (-1 - E.s i))
  size : 2 ^ s.t * ((n : ℝ) ^ 3)⁻¹ ^ s.p ≤ s.T.size
  spread : Spread L (dom K s.P) E s.j

/-- A later state. -/
structure Le (s s' : State L) : Prop where
  F : s'.P.F ⊆ s.P.F
  R : s.P.R ⊆ s'.P.R
  X : s.P.X ⊆ s'.P.X
  p : s.p ≤ s'.p
  φ : ∀ j < s.p, s'.φ j = s.φ j
  δ : ∀ j < s.p, s'.δ j = s.δ j

theorem Le.refl (s : State L) : Le s s := ⟨subset_rfl, subset_rfl, subset_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Le.trans {s s' s'' : State L} (h : Le s s') (h' : Le s' s'') : Le s s'' :=
  ⟨h'.F.trans h.F, h.R.trans h'.R, h.X.trans h'.X, h.p.trans h'.p, fun j hj => (h'.φ j (hj.trans_le h.p)).trans (h.φ j hj),
    fun j hj => (h'.δ j (hj.trans_le h.p)).trans (h.δ j hj)⟩

variable {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {i i' : ℕ} {s : State L}

theorem Le.dom {s s' : State L} (h : Le s s') : dom K s'.P ⊆ dom K s.P := dom_mono h.F h.R h.X

namespace Setting
variable (H : Setting K E η Q J h)
include H

theorem tau_le : (tau n : ℝ) + 2 ≤ n ^ᵣ (4 * η) := by
  have hη0 := H.eta
  have hL := H.large
  have h1 : (tau n : ℝ) ≤ 1700 * (1 + Real.log n) ^ 3 := Nat.floor_le (by have := hL.log_nonneg; positivity)
  have h2 := hL.log_pow_le 3 (b := 3 * η) (by push_cast; linarith)
  have h3 := hL.one_le_pow (a := 3 * η) (by linarith)
  have h4 := hL.absorb (C := 1702) (a := 3 * η) (b := 4 * η) (by linarith [H.Q_large]) (by linarith)
  linarith

/-- **The rank is at most a small power of `n`.** -/
theorem rank_le {p j t : ℕ} (h1 : i ≤ E.top) (h2 : (p : ℝ) ≤ 4 * Real.log n + 1) (h3 : j ≤ E.cuts) (h4 : t ≤ tau n + 1) :
    (rank n i p j t : ℝ) + 1 ≤ n ^ᵣ (7 * η) := by
  have hη0 := H.eta
  have hL := H.large
  have h5 := H.tau_le
  have h6 : ((i + p + j : ℕ) : ℝ) ≤ n ^ᵣ (2 * η) := by
    have h7 : (i : ℝ) ≤ E.top := by exact_mod_cast h1
    have h8 : (j : ℝ) ≤ E.cuts := by exact_mod_cast h3
    have h9 := H.const₄
    have h10 := hL.const
    have h11 := hL.log
    have h12 := hL.absorb (C := 5) (a := η) (b := 2 * η) (by linarith [H.Q_large]) (by linarith)
    have h13 : (0 : ℝ) ≤ E.cuts := Nat.cast_nonneg _
    push_cast
    linarith
  have h7 : ((i + p + j : ℕ) : ℝ) * (tau n + 1) ≤ n ^ᵣ (6 * η) := hL.le_mul h6 (by linarith : (tau n : ℝ) + 1 ≤ n ^ᵣ (4 * η)) (by positivity) (by linarith)
  have h8 : (t : ℝ) ≤ tau n + 1 := by exact_mod_cast h4
  have h9 := hL.le_add (c := 7 * η) h7 (by linarith : (t : ℝ) + 1 ≤ n ^ᵣ (4 * η)) (by linarith) (by linarith)
  unfold rank
  push_cast at h9 ⊢
  linarith

/-- The sizes needed by a test, for a list with one more phase than usual. -/
theorem sized {C : Finset (Cell n)} {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p : ℕ} (hp : (p : ℝ) ≤ 4 * Real.log n + 1)
    (hC : Chain L C (height E n) φ δ p) : Sized C δ p (tiny n) where
  two := by
    have h1 := H.margin
    have h2 := H.large.two.trans (H.large.mono (show η ≤ 1 by expo E))
    rw [← H.large.self] at h2
    exact_mod_cast h2
  len := by
    have h1 := H.margin
    have h2 := H.large.absorb (C := 4) (a := η) (b := 1) (by linarith [H.Q_large]) (by expo E)
    rw [← H.large.self] at h2
    have h3 : (p : ℝ) + 1 ≤ n := by linarith [H.large.log]
    exact_mod_cast h3
  pos := H.large.tiny_pos
  tiny := by
    rw [H.large.npow, one_div, H.large.inv]
    refine H.large.mono ?_
    push_cast
    linarith [Nat.le_ceil (Real.log n), H.large.log_nonneg]
  le j hj e he := ((hC.lift j hj).le e he).trans (H.large.pow_le_one (by expo E))

/-- The cells removed by a test. -/
theorem lost {C : Finset (Cell n)} {δ : ℕ → Cell n → ℝ} {p : ℕ} (hp : (p : ℝ) ≤ 4 * Real.log n + 1) (T : Test L C δ p (tiny n)) (x : ℝ) :
    (#(C \ T.kept (n ^ᵣ (-1 - x))) : ℝ) ≤ n ^ᵣ (1 + x + 2 * η) := by
  have h1 := T.card_lost H.large.tiny_pos (n ^ᵣ (-1 - x))
  have h2 : (p : ℝ) ≤ n ^ᵣ (2 * η) := by
    have := H.large.absorb (C := 4) (a := η) (b := 2 * η) (by linarith [H.Q_large]) (by linarith)
    linarith [H.large.log]
  have h3 := h1.trans h2
  rw [← le_div_iff₀ (H.large.pos _), H.large.div] at h3
  exact h3.trans_eq (by congr 1; ring)

end Setting

namespace Valid

variable (hv : Valid K E η i s) (H : Setting K E η Q J h)
include hv

theorem sub_C₀ : Selection.dom K s.P ⊆ s.C₀ := hv.kept.trans (s.T.kept_sub _)

theorem chain' : Chain L (Selection.dom K s.P) (height E n) s.φ s.δ s.p := hv.chain.mono hv.sub_C₀

include H

theorem stage : Stage (frame K s.P) E η Q (E.γ / 2) (atom E η) J K.hot K.ref refGap s.φ s.δ s.p := hv.budget.sizes.stage H hv.chain'

theorem length : (s.p : ℝ) < 4 * Real.log n := (hv.stage H).length

theorem tests : s.t ≤ tau n := Nat.le_floor (s.T.rounds H.large (hv.length H) (H.sized (by linarith [hv.length H]) hv.chain) hv.size)

theorem reductions : s.j < E.cuts := by
  refine lt_of_le_of_ne hv.cuts fun h0 => H.not_spread (hv.budget.sizes.hot H) (h0 ▸ hv.spread)

theorem card_F : n ^ᵣ (2 - 4 ^ (s.j + 1) * E.p - η) ≤ #s.P.F := by
  have hη := H.margin
  have hL := H.large
  have h1 := E.four_pow_le (j := s.j + 1) (by have := hv.cuts; omega)
  have h2 := H.rank_le hv.layer (by linarith [hv.length H]) hv.cuts ((hv.tests H).trans (Nat.le_succ _))
  have h3 : rank n i s.p s.j s.t * n ^ᵣ (2 - E.u + η) ≤ n ^ᵣ (2 - E.u + 8 * η) :=
    hL.le_mul (a := 7 * η) (by linarith) le_rfl (hL.pos _).le (by linarith)
  have h4 := hL.ge_sub (c := 2 - 4 ^ (s.j + 1) * E.p - η) (le_refl (n ^ᵣ (2 - 4 ^ (s.j + 1) * E.p))) h3 (by expo E) (by linarith)
  linarith [hv.budget.card_F]

/-- **The common part of the actions with a new test.** The new list lives on `C`, the current domain without the cells `ΔR` and the
stars `ΔX`. -/
theorem renew (hi : i ≤ i') (hi' : i' ≤ E.top) {φ : ℕ → Phase n} {δ : ℕ → Cell n → ℝ} {p t : ℕ} {C ΔR : Finset (Cell n)}
    {ΔX X₀ : Finset (Letter n)} (hC : C ⊆ Selection.dom K s.P)
    (hcov : ∀ e ∈ Selection.dom K s.P, e ∉ ΔR → Disjoint (latin L e) ΔX → e ∈ C)
    (hchain : Chain L C (height E n) φ δ p) (hp : (p : ℝ) ≤ 4 * Real.log n + 1) (hp' : s.p ≤ p) (hφ : ∀ j < s.p, φ j = s.φ j)
    (hδ : ∀ j < s.p, δ j = s.δ j) (ht : t ≤ tau n + 1)
    (hsize : ∀ T : Test L C δ p (tiny n), 2 ^ t * ((n : ℝ) ^ 3)⁻¹ ^ p ≤ T.size)
    (hrank : rank n i s.p s.j s.t < rank n i' p s.j t)
    (hR : (#ΔR : ℝ) ≤ n ^ᵣ (1 + E.s i' + 2 * η)) (hX : (#ΔX : ℝ) ≤ n ^ᵣ (E.s i'))
    (hX₀ : X₀ ⊆ s.P.X) (hX₁ : (#X₀ : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε))
    (hX₂ : (#(s.P.X \ X₀) : ℝ) ≤ (rank n i s.p s.j s.t + 1) * n ^ᵣ (E.s i' + cap E i' + 12 * η)) :
    ∃ s' : State L, Valid K E η i' s' ∧ Le s s' ∧ s'.X₀ = X₀ ∧ rank n i s.p s.j s.t < rank n i' s'.p s'.j s'.t := by
  have hL := H.large
  have hη0 := H.eta
  obtain ⟨T⟩ := exists_test L (H.sized hp hchain)
  have h1 : (#(ΔR ∪ (C \ T.kept (n ^ᵣ (-1 - E.s i')))) : ℝ) ≤ n ^ᵣ (1 + E.s i' + 3 * η) := by
    have h2 : (#(ΔR ∪ (C \ T.kept (n ^ᵣ (-1 - E.s i')))) : ℝ) ≤ #ΔR + #(C \ T.kept (n ^ᵣ (-1 - E.s i'))) := by
      exact_mod_cast card_union_le _ _
    exact h2.trans (hL.le_add hR (H.lost hp T _) (by linarith) (by linarith))
  obtain ⟨P', h2, h3, h4, h5⟩ := hv.budget.step H (E.s_mono hi) hrank (H.rank_le hi' hp hv.cuts ht) hv.cuts hX₀ hX₁ hX₂ h1 hX
    subset_rfl hv.budget.card_F
  have h6 : dom K P' ⊆ T.kept (n ^ᵣ (-1 - E.s i')) := fun e he => by
    have h7 := dom_mono (K := K) h4 (h2 ▸ subset_union_left) (subset_union_left.trans h3) he
    obtain ⟨⟨h8, h9⟩, -⟩ := mem_dom.mp he
    rw [h2, mem_union, mem_union, not_or, not_or] at h8
    have h10 := hcov e h7 h8.2.1 (h9.mono_right (subset_union_right.trans h3))
    by_contra h11
    exact h8.2.2 (mem_sdiff.mpr ⟨h10, h11⟩)
  refine ⟨⟨P', X₀, φ, δ, p, C, T, t, s.j⟩, ⟨hi', hv.cuts, h5, hchain, h6, hsize T, hv.spread.mono ((h6.trans (T.kept_sub _)).trans hC)⟩,
    ⟨h4, h2 ▸ subset_union_left, subset_union_left.trans h3, hp', hφ, hδ⟩, rfl, hrank⟩

end Valid

end

end Duplex.Selection
