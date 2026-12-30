module

public import Decomp.Count.Reserve
public import Decomp.Count.Numbers
public import Decomp.Final.Assembly

@[expose] public section

/-!
# The lower bound

`lowerBound : LowerBound`. The reserve absorbs every `2 q`-regular rest (`absorb_base`), so that `peelCount` applies; the lost part of the degree is
`O(d ^ (1 - c))` by `reserveBounded`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Count

open Finset Realization Decomp Decomp.Sector Decomp.Extract Decomp.Reserve

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph of the reserve. -/
def resGraph {G : SimpleGraph V} {r : ℕ} {R : V → V → Prop} (h : Balanced G r R) : SimpleGraph V where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h' => G.loopless.irrefl x (h.sub x x (h'.elim id id))⟩

lemma without_sup {G : SimpleGraph V} {r : ℕ} {R : V → V → Prop} (h : Balanced G r R) : without G R ⊔ resGraph h = G := by
  ext x y
  have h1 := h.sub x y
  have h2 := fun h' => (h.sub y x h').symm
  simp only [SimpleGraph.sup_adj, without, resGraph]
  tauto

/-- **The base**: the reserve absorbs a `2 q`-regular rest. -/
lemma absorb_base {G S : SimpleGraph V} {q r : ℕ} {R : V → V → Prop} (h3 : 3 ≤ Nat.card V) (hR : Balanced G r R) (habs : Absorbs G r q R)
    (hS : S ≤ without G R) (hreg : IsRegular S (2 * q)) : 0 < numDec (S ⊔ resGraph hR) (2 * q + 2 * r) := by
  have ne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨Q, hQ⟩ := exists_balanced hreg
  have hQ' : Balanced (without G R) q Q := ⟨fun x y h => hS (hQ.sub x y h), hQ.anti, hQ.out, hQ.inn⟩
  obtain ⟨τ, t1, t2, t3⟩ := habs Q hQ'
  have hSQ : ∀ x y, S.Adj x y ↔ Q x y ∨ Q y x := by
    intro x y
    have hu : S.neighborSet x = {y | Q x y} ∪ {y | Q y x} := by
      refine (Set.eq_of_subset_of_ncard_le (s := {y | Q x y} ∪ {y | Q y x}) (fun z hz => ?_) ?_ (Set.toFinite _)).symm
      · exact hz.elim (fun h => hQ.sub _ _ h) fun h => (hQ.sub _ _ h).symm
      · rw [Set.ncard_union_eq (Set.disjoint_left.2 fun z h h' => hQ.anti _ _ h h') (Set.toFinite _) (Set.toFinite _), hQ.out, hQ.inn, hreg x]; omega
    have := Set.ext_iff.1 hu y
    simpa using this
  have arc : ∀ x y, (Q x y ∨ R x y) → ¬ (Q y x ∨ R y x) := by
    rintro x y (h | h) (h' | h')
    · exact hQ.anti _ _ h h'
    · exact (hQ'.sub _ _ h).2.2 h'
    · exact (hQ'.sub _ _ h').2.2 h
    · exact hR.anti _ _ h h'
  have adj : ∀ x y, (S ⊔ resGraph hR).Adj x y ↔ (Q x y ∨ R x y) ∨ (Q y x ∨ R y x) := by
    intro x y
    rw [SimpleGraph.sup_adj, hSQ]
    simp only [resGraph]
    tauto
  have reg : IsRegular (S ⊔ resGraph hR) (2 * q + 2 * r) := by
    intro x
    have e : (S ⊔ resGraph hR).neighborSet x = S.neighborSet x ∪ ({y | R x y} ∪ {y | R y x}) := by
      ext y; simp [resGraph]
    rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), hR.out, hR.inn, hreg x]
    · omega
    · exact Set.disjoint_left.2 fun y h h' => hR.anti _ _ h h'
    · exact Set.disjoint_left.2 fun y h h' => h'.elim (hS h).2.1 (hS h).2.2
  have card : (2 * q + 2 * r) / 2 = q + r := by omega
  rw [numDec_pos_iff reg]
  refine hasExactDecomposition_of_circuits reg h3 (fun i => τ (finCongr card i)) (fun i => t1 _) ⊥ (fun h => ?_) (fun _ => rfl) (fun x y => ?_)
    (fun i j x y h h' => (finCongr card).injective ?_) fun i x y h => id
  · rw [Nat.odd_iff] at h; omega
  · rw [adj, ← t3, ← t3, SimpleGraph.bot_adj, or_false]
    constructor
    · rintro (⟨c, h⟩ | ⟨c, h⟩)
      · exact ⟨(finCongr card).symm c, by rw [Equiv.apply_symm_apply]; exact .inl h⟩
      · exact ⟨(finCongr card).symm c, by rw [Equiv.apply_symm_apply]; exact .inr h⟩
    · rintro ⟨i, h | h⟩
      exacts [.inl ⟨_, h⟩, .inr ⟨_, h⟩]
  · have a1 : ∀ c x y, τ c x = y → Q x y ∨ R x y := fun c x y h => (t3 x y).1 ⟨c, h⟩
    rcases h with h | h <;> rcases h' with h' | h'
    · exact t2 x (h.trans h'.symm)
    · exact absurd (a1 _ _ _ h') (arc _ _ (a1 _ _ _ h))
    · exact absurd (a1 _ _ _ h') (arc _ _ (a1 _ _ _ h))
    · exact t2 y (h.trans h'.symm)

/-- The degree is smaller than the number of vertices. -/
lemma degree_lt {G : SimpleGraph V} [Nonempty V] {d : ℕ} (hG : IsRegular G d) : d < Nat.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hG x, ← Set.ncard_univ]
  refine Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h => ?_⟩ (Set.toFinite _)
  exact G.loopless.irrefl x (h (Set.mem_univ x))

/-- **The lower bound.** -/
theorem lowerBound : LowerBound := by
  intro a B A ρ ha ha1 hB hA hρ nn ε hε d₁
  obtain ⟨a', B', D', F', ha', hB', hD', hF', H⟩ := reserveBounded a B A ρ ha ha1 hB hA hρ
  obtain ⟨δ, δ0, hp⟩ := peelCount a' B' D' F' ha' hB' hD' hF'
  obtain ⟨c, c0, H⟩ := H δ δ0
  obtain ⟨nn', H⟩ := H nn
  obtain ⟨n₀, hp⟩ := hp nn' (ε / 2) (by positivity)
  obtain ⟨D₀, hD₀⟩ := small_terms c0 (show 0 < ε / 2 by positivity)
  obtain ⟨N₀, H⟩ := H (max n₀ (max D₀ d₁))
  refine ⟨max N₀ 3, fun V _ _ G d I J hN hG hν => ?_⟩
  have h3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; exact (le_max_right _ _).trans hN
  have ne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨q, r, d₀, R, hn, hd, hq2, hq, hlow, hR, hS, habs, hsmall⟩ := H V G d I J ((le_max_left _ _).trans hN) hG hν
  obtain ⟨d1, t1, t2⟩ := hD₀ d ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hreg := Final.without_regular hG.regular hR hd
  have hshape : Shape (without G R) I J := Shape.mono (G := G) hG.shape fun x y h => h.1
  set k := (d₀ - 2 * q - d₀ % 2) / 2 with hk
  have ek : d₀ = 2 * q + 2 * k + d₀ % 2 := by omega
  have main := hp d ((le_max_left _ _).trans hn) V (without G R) (resGraph hR) I J d₀ q k r hshape hreg hS ek hq hlow
    (fun x y h h' => h'.elim h.2.1 h.2.2) fun S hS hS' => absorb_base h3 hR habs hS hS'
  rw [without_sup, show d₀ + 2 * r = d by omega] at main
  have pos : (0 : ℝ) < numDec G d := (Real.exp_pos _).trans_le main
  refine ⟨(le_max_right _ _).trans ((le_max_right _ _).trans hn), by exact_mod_cast pos, ?_⟩
  refine le_trans ?_ ((Real.le_log_iff_exp_le pos).2 main)
  -- the estimate
  set N := Nat.card V with hNc
  have dN : (d : ℝ) ≤ N := by exact_mod_cast (degree_lt hG.regular).le
  have p : (0 : ℝ) < d := by exact_mod_cast d1
  have N0 : (0 : ℝ) < N := p.trans_le dN
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have L0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast d1)
  have ld : ∀ i < k, Real.log (2 * q + 2 * (i + 1) + 2 * r : ℕ) ≤ Real.log d := fun i hi =>
    Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * q + 2 * (i + 1) + 2 * r)) (by exact_mod_cast (by omega : 2 * q + 2 * (i + 1) + 2 * r ≤ d))
  refine le_trans ?_ (lowSum_ge (N := N) (ε := ε / 2) hq ld)
  have v0 : (0 : ℝ) < 2 * q + 2 * k := by positivity
  have v1 : (2 * q + 2 * k : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * q + 2 * k ≤ d)
  have v2 : (d : ℝ) - (2 * q + 2 * k) ≤ 2 * r + 1 := by
    have : (d : ℝ) ≤ 2 * r + 1 + (2 * q + 2 * k) := by exact_mod_cast (by omega : d ≤ 2 * r + 1 + (2 * q + 2 * k))
    linarith
  have h1 := prof_loss v0 v1
  have h2 : prof (2 * q) ≤ q * Real.log d := by
    have : Real.log (2 * q) ≤ Real.log d := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * q ≤ d))
    have := mul_le_mul_of_nonneg_left this q0.le
    unfold prof
    linarith
  -- the total loss of the profile
  have h4 : prof d - prof (2 * q + 2 * k) + prof (2 * q) ≤ ε / 2 * d := by
    refine le_trans ?_ t1
    have h5 := mul_le_mul_of_nonneg_right v2 L0
    have h6 := mul_le_mul_of_nonneg_right hsmall L0
    have r0 : 0 ≤ (r : ℝ) * Real.log d := by positivity
    have q1 : 0 ≤ (q : ℝ) * Real.log d := by positivity
    linarith
  have h7 := mul_le_mul_of_nonneg_left h4 N0.le
  have k1 : (k : ℝ) ≤ d / 2 := by linarith
  have h8 : (k : ℝ) * (ε / 2 * N + Real.log d) ≤ d / 2 * (ε / 2 * N + ε / 2 * N) := by
    refine mul_le_mul k1 ?_ (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left dN (show 0 ≤ ε / 2 by positivity)
    linarith
  have e : (N : ℝ) * d / 2 * (Real.log d - 2) = N * prof d := by unfold prof; ring
  rw [e]
  linarith

end

end Decomp.Count
