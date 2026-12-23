module

public import RuskeySavage.Grid.RandomSigns
public import RuskeySavage.Statements.ForestReserveGrid

@[expose] public section

/-!
# The grid theorem: one step, from the mesh `h` to the mesh `2h`

`GridData` collects the data of the theorem, `GridState h lo hi x W` the invariant: `x` has values in `h ℕ`
on the support of `f` and respects the caps, `W` is a weight of degrees `b - w deg x`, and
the ratio `W_{uv} r_u r_v / (Y_{uv} d_u d_v)` stays between `lo` and `hi`. One application of the choice theorem
replaces `(lo, hi)` by `(lo / 3, (1 + κ) hi)` (`grid_step`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

open Classical in
/-- The caps on the mesh. -/
noncomputable def gcap (M : Finset (Sym2 (V n))) (S : Finset (V n)) (q : ℝ) (v : V n) : ℝ :=
  if v ∈ S then q else if v ∈ holes M then 1 + q else 1

/-- Data of the grid theorem. -/
structure GridData (a A B ε q : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (f Y : Sym2 (V n) → ℝ) (S : Finset (V n)) : Prop where
  matching : ∀ v, deg M v ≤ 1
  case : InCase M o
  f_weight : IsWeight (freeE M) f
  Y_weight : IsWeight (freeE M) Y
  forest : IsAcyc (wsupp f)
  total : ∀ v, wdeg f v + wdeg Y v = bdem M v
  low : ∀ v, 2 * ε ≤ wdeg Y v
  floor : ∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ Y e
  quot : QuotLe Y ((n : ℝ) ^ (-a))
  holes_le : ∀ v ∈ holes M, wdeg f v ≤ (1 - ε) * (1 + q)
  special : ∀ v ∈ S, v ∉ holes M ∧ wdeg f v ≤ (1 - ε) * q
  eps_pos : 0 < ε
  eps_lt : ε < 1 / 10
  eps_low : (n : ℝ) ^ (-A) ≤ ε
  q_pos : 0 < q
  q_le : q ≤ 1 / 4

/-- Invariant of the steps. -/
structure GridState (ε q : ℝ) (M : Finset (Sym2 (V n))) (f Y : Sym2 (V n) → ℝ) (S : Finset (V n))
    (h lo hi : ℝ) (x W : Sym2 (V n) → ℝ) : Prop where
  x_weight : IsWeight (freeE M) x
  x_supp : ∀ e, f e = 0 → x e = 0
  x_grid : ∀ e, ∃ k : ℕ, x e = k * h
  x_cap : ∀ v, wdeg x v ≤ gcap M S q v
  W_weight : IsWeight (freeE M) W
  W_deg : ∀ v, wdeg W v = bdem M v - (1 - ε) * wdeg x v
  lower : ∀ u v, lo * Y s(u, v) * (wdeg W u * wdeg W v) ≤ W s(u, v) * (wdeg Y u * wdeg Y v)
  upper : ∀ u v, W s(u, v) * (wdeg Y u * wdeg Y v) ≤ hi * Y s(u, v) * (wdeg W u * wdeg W v)

section Basic

variable {a A B ε q : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {f Y : Sym2 (V n) → ℝ}
  {S : Finset (V n)} (hD : GridData a A B ε q M o f Y S)

include hD

lemma bdem_hole {v : V n} (hv : v ∈ holes M) : (bdem M v : ℝ) = 2 := by
  have h : deg M v = 0 := (mem_filter.1 hv).2
  unfold bdem; rw [h]; norm_num

lemma bdem_covered {v : V n} (hv : v ∉ holes M) : (bdem M v : ℝ) = 1 := by
  have h : deg M v ≠ 0 := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
  have h1 := hD.matching v
  have : deg M v = 1 := by omega
  unfold bdem; rw [this]; norm_num

/-- The demands stay between `ε` and `2` as long as the caps hold. -/
lemma cap_low (v : V n) : ε ≤ bdem M v - (1 - ε) * gcap M S q v := by
  have h1 := hD.eps_pos
  have h2 := hD.eps_lt
  have h3 := hD.q_pos
  have h4 := hD.q_le
  unfold gcap
  by_cases hS : v ∈ S
  · rw [if_pos hS, bdem_covered hD (hD.special v hS).1]; nlinarith
  · rw [if_neg hS]
    by_cases hv : v ∈ holes M
    · rw [if_pos hv, bdem_hole hD hv]; nlinarith
    · rw [if_neg hv, bdem_covered hD hv]; linarith

lemma demand_bounds {x : Sym2 (V n) → ℝ} (hx : IsWeight (freeE M) x)
    (hcap : ∀ v, wdeg x v ≤ gcap M S q v) (v : V n) :
    ε ≤ bdem M v - (1 - ε) * wdeg x v ∧ bdem M v - (1 - ε) * wdeg x v ≤ 2 := by
  have h1 := cap_low hD v
  have h2 : (0 : ℝ) < 1 - ε := by linarith [hD.eps_lt]
  have h3 := mul_le_mul_of_nonneg_left (hcap v) h2.le
  have h4 := mul_nonneg h2.le (hx.wdeg_nonneg v)
  have h5 : (bdem M v : ℝ) ≤ 2 := by
    have : bdem M v ≤ 2 := by unfold bdem; omega
    exact_mod_cast this
  exact ⟨by linarith, by linarith⟩

lemma Ydeg_le (v : V n) : wdeg Y v ≤ 2 := by
  have h1 := hD.total v
  have h2 := hD.f_weight.wdeg_nonneg v
  have h5 : (bdem M v : ℝ) ≤ 2 := by
    have : bdem M v ≤ 2 := by unfold bdem; omega
    exact_mod_cast this
  linarith

omit hD in
lemma freeE_adj {u v : V n} (h : s(u, v) ∈ freeE M) : (Q n).Adj u v := (mem_freeE.1 h).1

/-- `∑_v σ_v b_v = 0`. -/
lemma sum_sgn_bdem : ∑ v, sgn v * (bdem M v : ℝ) = 0 := by
  have h1 := signed_sum_wdeg hD.f_weight (σ := sgn) fun u v h => sgn_adj (freeE_adj h)
  have h2 := signed_sum_wdeg hD.Y_weight (σ := sgn) fun u v h => sgn_adj (freeE_adj h)
  simp only [← hD.total, mul_add, sum_add_distrib]
  rw [h1, h2, add_zero]

/-- The free edges that change the coordinate `s`. -/
lemma crossing_eq (s : Fin n) [DecidablePred fun e : Sym2 (V n) => ∃ u v, e = s(u, v) ∧ u s ≠ v s] :
    ((freeE M).filter fun e => ∃ u v, e = s(u, v) ∧ u s ≠ v s).card = freeDir M s := by
  classical
  unfold freeDir Wcount
  congr 1
  ext e
  rw [mem_filter, mem_filter, mem_freeE]
  constructor
  · rintro ⟨he, u, v, rfl, huv⟩
    refine ⟨mem_univ _, he, ?_⟩
    obtain ⟨i, hi⟩ := adj_iff_flip.1 he.1
    have hi' : v = fl i u := hi
    have : s = i := by
      by_contra hne; exact huv (by rw [hi', fl_other hne])
    rw [this]; exact ⟨u, by rw [hi']⟩
  · rintro ⟨-, he, w, rfl⟩
    exact ⟨he, w, fl s w, rfl, by rw [fl_same]; cases w s <;> simp⟩

end Basic

/-! ## The step -/

/-- The choice theorem for the cube, at a given `n`: the form used by the steps. -/
def ChoiceAt (a A B C K : ℝ) (n : ℕ) : Prop :=
  ∀ (o : Option (Fin n)) (m : ℝ) (E : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (Pr : FinProd)
    (ix : V n → Pr.ι) (el : V n → Pr.Outcome → ℝ) (cc : Sym2 (V n) → ℝ),
    ChoiceData a A C (fun v : V n => v) E Y Pr ix el cc →
    (o ≠ none → (2 : ℝ) ^ (freeExp * n) ≤ m) →
    (∀ ω, ∑ v, sgn v * (wdeg Y v * el v ω) = 0) →
    (∀ ω, (∀ v, wdeg (choiceZ Y el cc ω) v ≤ 2 * (wdeg Y v * el v ω)) →
      (∀ j, HasGap (restrictTo (choiceZ Y el cc ω) (region o j)) ((n : ℝ) ^ (-B))) ∧
      ∀ s, o = some s → ∀ F : Finset (Sym2 (V n)),
        (∀ e, e ∈ F ↔ e ∈ E ∧ ∃ u v, e = s(u, v) ∧ u s ≠ v s) →
        m * (n : ℝ) ^ (-C) ≤ ∑ e ∈ F, choiceZ Y el cc ω e) →
    (∀ s, o = some s → (∀ F : Finset (Sym2 (V n)),
        (∀ e, e ∈ F ↔ e ∈ E ∧ ∃ u v, e = s(u, v) ∧ u s ≠ v s) → (F.card : ℝ) ≤ m * (n : ℝ) ^ C) ∧
      ∃ I : Finset Pr.ι, (I.card : ℝ) ≤ m * (n : ℝ) ^ C ∧ Pr.DependsOn (fun ω =>
        ∑ v ∈ region (some s) false, sgn v * (wdeg Y v * el v ω)) I) →
    ∃ (ω : Pr.Outcome) (W : Sym2 (V n) → ℝ), IsWeight E W ∧ (∀ v, wdeg W v = wdeg Y v * el v ω) ∧
      ∀ e, |W e - choiceZ Y el cc ω e| ≤ K * (n : ℝ) ^ (-(a / 4)) * choiceZ Y el cc ω e

theorem exists_choiceAt {a A B C : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B) (hC : 1 ≤ C) :
    ∃ (K : ℝ) (n₁ : ℕ), 0 < K ∧ ∀ n ≥ n₁, ChoiceAt a A B C K n := by
  classical
  obtain ⟨K, n₁, hK, h⟩ := toolChoice a A B C ha hA hB hC
  refine ⟨K, max n₁ 1, hK, fun n hn => ?_⟩
  intro o m E Y Pr ix el cc hd hm hbal hgood hcr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right n₁ 1).trans hn
  obtain ⟨ω, W, -, -, h3, h4, h5⟩ := h n ((le_max_left _ _).trans hn) o m (V n) inferInstance
    inferInstance (fun v => v) E Y Pr ix el cc Empty inferInstance (fun t => t.elim) hd hm hbal
    ⟨⟨fun t => t.elim, fun _ => True, fun t => t.elim, fun t => t.elim, fun t => t.elim,
      fun i => by simp; positivity, by simp; positivity, fun t => t.elim⟩⟩
    (fun ω _ hdeg => by
      obtain ⟨h1, h2⟩ := hgood ω hdeg
      refine ⟨fun j => ?_, fun s hs => h2 s hs _ fun e => mem_filter⟩
      have h3 : (univ.filter fun v : V n => v ∈ region o j) = region o j := by ext v; simp
      have h4 := h1 j
      rw [← h3] at h4
      convert h4)
    (fun s hs => by
      obtain ⟨h1, I, hI, hdep⟩ := hcr s hs
      refine ⟨h1 _ fun e => mem_filter, I, hI, fun ω η he => ?_⟩
      have h2 := hdep ω η he
      have h3 : (univ.filter fun v : V n => v s = false) = region (some s) false := by
        ext v; simp
      simp only at h2 ⊢
      rw [h3]; exact h2)
  exact ⟨ω, W, h3, h4, h5⟩

end Combined.Proofs
