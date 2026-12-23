module

public import RuskeySavage.Selection.GlobalLaw
public import RuskeySavage.Selection.LogInequality

@[expose] public section

/-!
# The product inequality for the interval law

`∑ ω, law ω * ∏ r, F r ω ≤ ∏ r, √(∑ ω, Pi ω * (F r ω)²)` when `F r` reads only the block `r`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-! ## Marginals of a tested measure -/

/-- A sum against `f` of a function of the marginal on `S`. -/
lemma sum_tower {S : Finset (Fin N)} {f : (Fin N → A) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (g : (Fin N → A) → ℝ) :
    ∑ ω, f ω * (marg S (fun σ => f σ * g σ) ω / marg S f ω) = ∑ ω, f ω * g ω := by
  have h1 : ∀ ω, f ω * (marg S (fun σ => f σ * g σ) ω / marg S f ω) =
      ∑ τ, if ∀ i ∈ S, τ i = ω i then f ω * (f τ * g τ) / marg S f ω else 0 := by
    intro ω
    unfold marg
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs
    · simp only [marg]; ring
    · simp
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  have h2 : ∀ ω, (if ∀ i ∈ S, τ i = ω i then f ω * (f τ * g τ) / marg S f ω else 0) =
      (if ∀ i ∈ S, ω i = τ i then f ω else 0) * (f τ * g τ / marg S f τ) := by
    intro ω
    have : (∀ i ∈ S, τ i = ω i) ↔ ∀ i ∈ S, ω i = τ i :=
      ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
    by_cases h : ∀ i ∈ S, ω i = τ i
    · rw [if_pos (this.2 h), if_pos h, marg_dep S f ω τ h]; ring
    · rw [if_neg (mt this.1 h), if_neg h, zero_mul]
  simp_rw [h2]
  rw [← sum_mul]
  change marg S f τ * (f τ * g τ / marg S f τ) = f τ * g τ
  rcases eq_or_ne (marg S f τ) 0 with h | h
  · have : f τ = 0 := le_antisymm (h ▸ self_le_marg S hf τ) (hf τ)
    rw [this]; simp
  · field_simp

/-- Conditioning on the positions of `T` for a function of the positions of `insert i T`. -/
lemma sum_extend {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T) {f : (Fin N → A) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) {g : (Fin N → A) → ℝ} (hg : Dep (insert i T) g) :
    ∑ ω, f ω * g ω = ∑ ω, f ω * ∑ x,
      marg (insert i T) f (Function.update ω i x) / marg T f ω * g (Function.update ω i x) := by
  rw [← sum_tower (S := T) hf g]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  rw [← sum_marg_update hi (fun σ => f σ * g σ) ω, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have : marg (insert i T) (fun σ => f σ * g σ) (Function.update ω i x) =
      marg (insert i T) f (Function.update ω i x) * g (Function.update ω i x) := by
    unfold marg
    rw [sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · change f σ * g σ = _
      rw [hg σ _ h]
    · rw [zero_mul]
  rw [this]; ring

namespace IData

variable (D : IData N A) (ν : (Fin N → A) → ℝ)

/-- Hypotheses on the tested measure: a probability carried by the support of the law. -/
structure Tested : Prop where
  nonneg : ∀ ω, 0 ≤ ν ω
  sum : ∑ ω, ν ω = 1
  ac : ∀ ω, D.law ω = 0 → ν ω = 0

/-- Conditional law of the position `i` knowing the positions of `T`. -/
noncomputable def cnd (f : (Fin N → A) → ℝ) (T : Finset (Fin N)) (i : Fin N) (ω : Fin N → A)
    (x : A) : ℝ := marg (insert i T) f (Function.update ω i x) / marg T f ω

/-- Relative entropy of the marginals on `S`. -/
noncomputable def ent (S : Finset (Fin N)) : ℝ :=
  ∑ ω, ν ω * Real.log (marg S ν ω / marg S D.law ω)

/-- Weighted cost of the position `i` with past `T`. -/
noncomputable def cost (W : (Fin N → A) → A → ℝ) (T : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ ω, ν ω * ∑ x, W ω x * dv (cnd ν T i ω x) (cnd D.law T i ω x)

variable {D ν}

lemma marg_pos_of {S : Finset (Fin N)} {f : (Fin N → A) → ℝ} (hf : ∀ σ, 0 ≤ f σ) {ω : Fin N → A}
    (h : 0 < f ω) : 0 < marg S f ω := h.trans_le (self_le_marg S hf ω)

lemma Tested.law_pos (t : Tested D ν) (h : D.Good) {ω : Fin N → A} (hω : 0 < ν ω) :
    0 < D.law ω :=
  (law_nonneg h ω).lt_of_ne fun e => hω.ne' (t.ac ω e.symm)

lemma marg_ac (t : Tested D ν) (h : D.Good) {S : Finset (Fin N)} {ω : Fin N → A}
    (h0 : marg S D.law ω = 0) : marg S ν ω = 0 := by
  unfold marg at h0 ⊢
  refine sum_eq_zero fun σ _ => ?_
  have := (sum_eq_zero_iff_of_nonneg fun σ _ => by
    split_ifs
    exacts [law_nonneg h σ, le_rfl]).1 h0 σ (mem_univ _)
  split_ifs with hc
  · rw [if_pos hc] at this; exact t.ac σ this
  · rfl

lemma cnd_nonneg {f : (Fin N → A) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (T : Finset (Fin N)) (i : Fin N)
    (ω : Fin N → A) (x : A) : 0 ≤ cnd f T i ω x :=
  div_nonneg (marg_nonneg _ hf _) (marg_nonneg _ hf _)

lemma sum_cnd {f : (Fin N → A) → ℝ} {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T)
    {ω : Fin N → A} (h : marg T f ω ≠ 0) : ∑ x, cnd f T i ω x = 1 := by
  unfold cnd
  rw [← sum_div, sum_marg_update hi, div_self h]

lemma cnd_ac (t : Tested D ν) (h : D.Good) {T : Finset (Fin N)} {i : Fin N} {ω : Fin N → A}
    (hT : marg T D.law ω ≠ 0) {x : A} (h0 : cnd D.law T i ω x = 0) : cnd ν T i ω x = 0 := by
  unfold cnd at h0 ⊢
  rcases div_eq_zero_iff.1 h0 with h0 | h0
  · rw [marg_ac t h h0, zero_div]
  · exact absurd h0 hT

lemma cost_nonneg (t : Tested D ν) (h : D.Good) {W : (Fin N → A) → A → ℝ} (hW : ∀ ω x, 0 ≤ W ω x)
    (T : Finset (Fin N)) (i : Fin N) : 0 ≤ cost D ν W T i := by
  unfold cost
  refine sum_nonneg fun ω _ => ?_
  rcases (t.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  refine mul_nonneg h0.le (sum_nonneg fun x _ => mul_nonneg (hW _ _) ?_)
  refine dv_nonneg (cnd_nonneg t.nonneg _ _ _ _) (cnd_nonneg (law_nonneg h) _ _ _ _) fun e => ?_
  exact cnd_ac t h (marg_pos_of (law_nonneg h) (t.law_pos h h0)).ne' e

/-- **Chain rule**: the unweighted cost is the gain of relative entropy. -/
lemma cost_one (t : Tested D ν) (h : D.Good) {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T) :
    cost D ν (fun _ _ => 1) T i = ent D ν (insert i T) - ent D ν T := by
  set g : (Fin N → A) → ℝ := fun ω =>
    Real.log ((marg (insert i T) ν ω / marg T ν ω) /
      (marg (insert i T) D.law ω / marg T D.law ω)) with hg
  have hgd : Dep (insert i T) g := by
    intro ω ω' e
    have e' : ∀ k ∈ T, ω k = ω' k := fun k hk => e k (mem_insert_of_mem hk)
    simp only [hg]
    rw [marg_dep (insert i T) ν ω ω' e, marg_dep T ν ω ω' e',
      marg_dep (insert i T) D.law ω ω' e, marg_dep T D.law ω ω' e']
  have step : cost D ν (fun _ _ => 1) T i = ∑ ω, ν ω * g ω := by
    rw [sum_extend hi t.nonneg hgd]
    unfold cost
    refine sum_congr rfl fun ω _ => ?_
    rcases (t.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have l0 := t.law_pos h h0
    have p1 : 0 < marg T ν ω := marg_pos_of t.nonneg h0
    have p2 : 0 < marg T D.law ω := marg_pos_of (law_nonneg h) l0
    have dT : ∀ (f : (Fin N → A) → ℝ) (x : A), marg T f (Function.update ω i x) = marg T f ω :=
      fun f x => (marg_dep T f).update hi _ _
    congr 1
    have : ∀ x, 1 * dv (cnd ν T i ω x) (cnd D.law T i ω x) =
        marg (insert i T) ν (Function.update ω i x) / marg T ν ω * g (Function.update ω i x) -
          cnd ν T i ω x + cnd D.law T i ω x := by
      intro x
      simp only [hg, dT, one_mul, dv, cnd]
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, sum_cnd hi p1.ne', sum_cnd hi p2.ne', sub_add_cancel]
  rw [step]
  unfold ent
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (t.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have l0 := t.law_pos h h0
  have p1 : 0 < marg T ν ω := marg_pos_of t.nonneg h0
  have p2 : 0 < marg T D.law ω := marg_pos_of (law_nonneg h) l0
  have p3 : 0 < marg (insert i T) ν ω := marg_pos_of t.nonneg h0
  have p4 : 0 < marg (insert i T) D.law ω := marg_pos_of (law_nonneg h) l0
  rw [← mul_sub]
  congr 1
  simp only [hg]
  rw [Real.log_div (div_pos p3 p1).ne' (div_pos p4 p2).ne', Real.log_div p3.ne' p1.ne',
    Real.log_div p4.ne' p2.ne', Real.log_div p3.ne' p4.ne', Real.log_div p1.ne' p2.ne']
  ring

/-! ## The weights -/

variable (D)

/-- Raise of the weights of the pair `(i, k)`, left end. -/
noncomputable def raiseL (i k : Fin N) (ω : Fin N → A) : A → ℝ :=
  incL (cnd D.law (ivl (i.val + 1) k.val) i ω) (cnd D.law (ivl (i.val + 1) k.val) k ω) (D.G i k ω)

/-- Raise of the weights of the pair `(i, k)`, right end. -/
noncomputable def raiseR (i k : Fin N) (ω : Fin N → A) : A → ℝ :=
  incR (cnd D.law (ivl (i.val + 1) k.val) i ω) (cnd D.law (ivl (i.val + 1) k.val) k ω) (D.G i k ω)

/-- Weight of the left end `i` when its past stops before `b`. -/
noncomputable def WL (i : Fin N) (b : ℕ) (ω : Fin N → A) (x : A) : ℝ :=
  1 / 2 + ∑ k ∈ ivl (D.bEnd i) b, D.raiseL i k ω x

/-- Weight of the right end `k` when its past starts at `a`. -/
noncomputable def WR (k : Fin N) (a : ℕ) (ω : Fin N → A) (y : A) : ℝ :=
  1 / 2 + ∑ i ∈ ivl a (D.bStart k), D.raiseR i k ω y

variable {D}

lemma raiseL_nonneg (h : D.Good) (i k : Fin N) (ω : Fin N → A) (x : A) : 0 ≤ D.raiseL i k ω x :=
  incL_nonneg (cnd_nonneg (law_nonneg h) _ _ _) (cnd_nonneg (law_nonneg h) _ _ _) _ _

lemma raiseR_nonneg (h : D.Good) (i k : Fin N) (ω : Fin N → A) (x : A) : 0 ≤ D.raiseR i k ω x :=
  incR_nonneg (cnd_nonneg (law_nonneg h) _ _ _) (cnd_nonneg (law_nonneg h) _ _ _) _ _

lemma WL_nonneg (h : D.Good) (i : Fin N) (b : ℕ) (ω : Fin N → A) (x : A) : 0 ≤ D.WL i b ω x :=
  add_nonneg (by norm_num) (sum_nonneg fun _ _ => raiseL_nonneg h _ _ _ _)

lemma WR_nonneg (h : D.Good) (i : Fin N) (b : ℕ) (ω : Fin N → A) (x : A) : 0 ≤ D.WR i b ω x :=
  add_nonneg (by norm_num) (sum_nonneg fun _ _ => raiseR_nonneg h _ _ _ _)

/-- The conditional laws of the two ends, when `blk i < blk k`. -/
lemma cnd_bounds (h : D.Good) {i k : Fin N} (hlt : D.blk i < D.blk k) {ω : Fin N → A}
    (hω : 0 < D.law ω) :
    (∀ x, x ≠ 0 → (D.G i k ω).Nonempty →
      cnd D.law (ivl (i.val + 1) k.val) i ω x ≤ 2 * D.pR i (Function.update ω i x)) ∧
    (∀ y, y ≠ 0 → (D.G i k ω).Nonempty →
      cnd D.law (ivl (i.val + 1) k.val) k ω y ≤ 2 * D.pL k (Function.update ω k y)) := by
  have hik : i.val < k.val := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hlt)
  have hbe : D.bEnd i ≤ k.val := by
    by_contra hc
    exact absurd ((lt_bEnd h.mono).1 (not_le.1 hc)) (not_le.2 hlt)
  have hbs : i.val + 1 ≤ D.bStart k := by
    by_contra hc
    exact absurd ((bStart_le h.mono).1 (by omega : D.bStart k ≤ i.val)) (not_le.2 hlt)
  have hni : i ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have hnk : k ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have p : 0 < marg (ivl (i.val + 1) k.val) D.law ω := marg_pos_of (law_nonneg h) hω
  constructor
  · intro x hx hne
    obtain ⟨⟨a, b⟩, hp⟩ := hne
    have hE := (h.G_mem _ _ _ _ _ hp).2.2.1
    have key := law_boundR h hE (ω := Function.update ω i x) (by simpa using hx) hbe k.isLt.le
    have e1 : ivl (N := N) i.val k.val = insert i (ivl (i.val + 1) k.val) :=
      (ivl_insert_left i rfl hik).symm
    rw [(marg_dep (ivl (i.val + 1) k.val) D.law).update hni, e1] at key
    unfold cnd
    rwa [div_le_iff₀ p]
  · intro y hy hne
    obtain ⟨⟨a, b⟩, hp⟩ := hne
    have hO := (h.G_mem _ _ _ _ _ hp).2.2.2.1
    have key := law_boundL h hO (ω := Function.update ω k y) (by simpa using hy) hbs
    have e1 : ivl (N := N) (i.val + 1) (k.val + 1) = insert k (ivl (i.val + 1) k.val) :=
      (ivl_insert_right k rfl (by omega)).symm
    rw [(marg_dep (ivl (i.val + 1) k.val) D.law).update hnk, e1] at key
    unfold cnd
    rwa [div_le_iff₀ p]

/-- At the states of the law: the conditional laws of the ends are small and `α 0 ≥ 1/2`. -/
lemma end_facts (h : D.Good) {i k : Fin N} (hlt : D.blk i < D.blk k) {ω : Fin N → A}
    (hω : 0 < D.law ω) (hne : (D.G i k ω).Nonempty) :
    1 / 2 ≤ cnd D.law (ivl (i.val + 1) k.val) i ω 0 ∧
      1 / 2 ≤ cnd D.law (ivl (i.val + 1) k.val) k ω 0 := by
  have hik : i.val < k.val := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hlt)
  have hni : i ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have hnk : k ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have p : 0 < marg (ivl (i.val + 1) k.val) D.law ω := marg_pos_of (law_nonneg h) hω
  have hp := possible_of_law h hω
  obtain ⟨⟨a, b⟩, hm⟩ := hne
  obtain ⟨-, -, hE, hO, -⟩ := h.G_mem _ _ _ _ _ hm
  obtain ⟨bR, bL⟩ := cnd_bounds h hlt hω
  constructor
  · have s := sum_cnd hni p.ne'
    rw [← add_sum_erase _ _ (mem_univ (0 : A))] at s
    have : ∑ x ∈ univ.erase 0, cnd D.law (ivl (i.val + 1) k.val) i ω x ≤ 2 * (1 / 1000) := by
      refine (sum_le_sum fun x hx => bR x (mem_erase.1 hx).1 ⟨_, hm⟩).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.sumR i hE ω hp) (by norm_num)
    linarith
  · have s := sum_cnd hnk p.ne'
    rw [← add_sum_erase _ _ (mem_univ (0 : A))] at s
    have : ∑ y ∈ univ.erase 0, cnd D.law (ivl (i.val + 1) k.val) k ω y ≤ 2 * (1 / 1000) := by
      refine (sum_le_sum fun y hy => bL y (mem_erase.1 hy).1 ⟨_, hm⟩).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.sumL k hO ω hp) (by norm_num)
    linarith

/-- The weights stay below one: left end. -/
lemma WL_le (h : D.Good) (i : Fin N) (b : ℕ) {ω : Fin N → A} (hω : 0 < D.law ω) (x : A) :
    D.WL i b ω x ≤ 1 := by
  have hp := possible_of_law h hω
  have blt : ∀ k ∈ ivl (N := N) (D.bEnd i) b, D.blk i < D.blk k := fun k hk => by
    rw [mem_ivl] at hk
    by_contra hc
    exact absurd ((lt_bEnd h.mono).2 (not_lt.1 hc)) (not_lt.2 hk.1)
  -- total forbidden mass of one letter
  have row : ∀ x : A, x ≠ 0 →
      ∑ k ∈ ivl (D.bEnd i) b, ∑ p ∈ D.G i k ω,
        (if p.1 = x then cnd D.law (ivl (i.val + 1) k.val) k ω p.2 else 0) ≤ 2 * (1 / 1000) := by
    intro x hx
    have one : ∀ k ∈ ivl (N := N) (D.bEnd i) b, ∑ p ∈ D.G i k ω,
        (if p.1 = x then cnd D.law (ivl (i.val + 1) k.val) k ω p.2 else 0) ≤
        2 * ∑ g, if (x, g) ∈ D.G i k ω then D.pL k (Function.update ω k g) else 0 := by
      intro k hk
      have e1 : ∑ p ∈ D.G i k ω,
          (if p.1 = x then cnd D.law (ivl (i.val + 1) k.val) k ω p.2 else 0) =
          ∑ g, if (x, g) ∈ D.G i k ω then cnd D.law (ivl (i.val + 1) k.val) k ω g else 0 := by
        rw [← sum_filter, ← sum_filter]
        symm
        refine sum_bij (fun g _ => (x, g)) ?_ ?_ ?_ ?_
        · intro g hg; simp at hg ⊢; exact hg
        · intro a _ b _ e; exact (Prod.ext_iff.1 e).2
        · rintro ⟨u, v⟩ hp'
          rw [mem_filter] at hp'
          obtain ⟨hp', rfl⟩ := hp'
          exact ⟨v, by simpa using hp', rfl⟩
        · intro g _; rfl
      rw [e1, mul_sum]
      refine sum_le_sum fun g _ => ?_
      split_ifs with hm
      · exact (cnd_bounds h (blt k hk) hω).2 g (h.G_mem _ _ _ _ _ hm).2.1 ⟨_, hm⟩
      · simp
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans ?_ (h.dangerR ω hp i x hx)
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => sum_nonneg fun g _ => ?_
    split_ifs
    exacts [pL_nonneg h _ _, le_rfl]
  unfold WL
  by_cases hx : x = 0
  swap
  · have : ∑ k ∈ ivl (D.bEnd i) b, D.raiseL i k ω x = 32 * ∑ k ∈ ivl (D.bEnd i) b,
        ∑ p ∈ D.G i k ω,
          (if p.1 = x then cnd D.law (ivl (i.val + 1) k.val) k ω p.2 else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [raiseL, incL, if_neg hx]
    have := row x hx
    linarith
  subst hx
  -- the value zero
  obtain hE | hE := Classical.em (∃ k ∈ ivl (N := N) (D.bEnd i) b, (D.G i k ω).Nonempty)
  swap
  · have : ∑ k ∈ ivl (D.bEnd i) b, D.raiseL i k ω 0 = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have : D.G i k ω = ∅ := not_nonempty_iff_eq_empty.1 fun hne => hE ⟨k, hk, hne⟩
      rw [raiseL, incL, if_pos rfl, this]; simp
    linarith
  have sR : ∑ x ∈ univ.erase (0 : A), D.pR i (Function.update ω i x) ≤ 1 / 1000 := by
    obtain ⟨k, -, p, hp'⟩ := hE
    exact h.sumR i (h.G_mem _ _ _ p.1 p.2 hp').2.2.1 ω hp
  have one : ∀ k ∈ ivl (N := N) (D.bEnd i) b, D.raiseL i k ω 0 ≤
      32 * ∑ x ∈ univ.erase (0 : A), (4 * D.pR i (Function.update ω i x)) *
        ∑ p ∈ D.G i k ω,
          (if p.1 = x then cnd D.law (ivl (i.val + 1) k.val) k ω p.2 else 0) := by
    intro k hk
    rw [raiseL, incL, if_pos rfl]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hG : ∀ p ∈ D.G i k ω, p.1 ∈ univ.erase (0 : A) := fun p hp =>
      mem_erase.2 ⟨(h.G_mem _ _ _ p.1 p.2 hp).1, mem_univ _⟩
    rw [← sum_fiberwise_of_maps_to hG]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun p hp => ?_
    split_ifs with he
    swap
    · simp
    have hne : (D.G i k ω).Nonempty := ⟨p, hp⟩
    have α0 := (end_facts h (blt k hk) hω hne).1
    have αx := (cnd_bounds h (blt k hk) hω).1 x (mem_erase.1 hx).1 hne
    rw [he]
    have β0 : 0 ≤ cnd D.law (ivl (i.val + 1) k.val) k ω p.2 := cnd_nonneg (law_nonneg h) _ _ _ _
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) α0)]
    have pr := pR_nonneg h i (Function.update ω i x)
    have h1 : 2 * D.pR i (Function.update ω i x) ≤
        4 * D.pR i (Function.update ω i x) * cnd D.law (ivl (i.val + 1) k.val) i ω 0 := by
      have := mul_le_mul_of_nonneg_left α0 (by linarith : 0 ≤ 4 * D.pR i (Function.update ω i x))
      linarith
    have h2 := mul_le_mul_of_nonneg_right (αx.trans h1) β0
    linear_combination h2
  have total : ∑ k ∈ ivl (D.bEnd i) b, D.raiseL i k ω 0 ≤
      32 * (4 * (1 / 1000) * (2 * (1 / 1000))) := by
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [sum_comm]
    simp_rw [← mul_sum (ivl (N := N) (D.bEnd i) b)]
    refine (sum_le_sum (g := fun x => (4 * D.pR i (Function.update ω i x)) * (2 * (1 / 1000)))
      fun x hx => mul_le_mul_of_nonneg_left (row x (mem_erase.1 hx).1)
        (mul_nonneg (by norm_num) (pR_nonneg h _ _))).trans ?_
    rw [← sum_mul, ← mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
    exact sR
  linarith

/-- The weights stay below one: right end. -/
lemma WR_le (h : D.Good) (k : Fin N) (a : ℕ) {ω : Fin N → A} (hω : 0 < D.law ω) (y : A) :
    D.WR k a ω y ≤ 1 := by
  have hp := possible_of_law h hω
  have blt : ∀ i ∈ ivl (N := N) a (D.bStart k), D.blk i < D.blk k := fun i hi => by
    rw [mem_ivl] at hi
    by_contra hc
    exact absurd ((bStart_le h.mono).2 (not_lt.1 hc)) (not_le.2 hi.2)
  have row : ∀ y : A, y ≠ 0 →
      ∑ i ∈ ivl a (D.bStart k), ∑ p ∈ D.G i k ω,
        (if p.2 = y then cnd D.law (ivl (i.val + 1) k.val) i ω p.1 else 0) ≤ 2 * (1 / 1000) := by
    intro y hy
    have one : ∀ i ∈ ivl (N := N) a (D.bStart k), ∑ p ∈ D.G i k ω,
        (if p.2 = y then cnd D.law (ivl (i.val + 1) k.val) i ω p.1 else 0) ≤
        2 * ∑ x, if (x, y) ∈ D.G i k ω then D.pR i (Function.update ω i x) else 0 := by
      intro i hi
      have e1 : ∑ p ∈ D.G i k ω,
          (if p.2 = y then cnd D.law (ivl (i.val + 1) k.val) i ω p.1 else 0) =
          ∑ x, if (x, y) ∈ D.G i k ω then cnd D.law (ivl (i.val + 1) k.val) i ω x else 0 := by
        rw [← sum_filter, ← sum_filter]
        symm
        refine sum_bij (fun x _ => (x, y)) ?_ ?_ ?_ ?_
        · intro x hx; simp at hx ⊢; exact hx
        · intro a _ b _ e; exact (Prod.ext_iff.1 e).1
        · rintro ⟨u, v⟩ hp'
          rw [mem_filter] at hp'
          obtain ⟨hp', rfl⟩ := hp'
          exact ⟨u, by simpa using hp', rfl⟩
        · intro x _; rfl
      rw [e1, mul_sum]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hm
      · exact (cnd_bounds h (blt i hi) hω).1 x (h.G_mem _ _ _ _ _ hm).1 ⟨_, hm⟩
      · simp
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans ?_ (h.dangerL ω hp k y hy)
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun g _ => ?_
    split_ifs
    exacts [pR_nonneg h _ _, le_rfl]
  unfold WR
  by_cases hy : y = 0
  swap
  · have : ∑ i ∈ ivl a (D.bStart k), D.raiseR i k ω y = 32 * ∑ i ∈ ivl a (D.bStart k),
        ∑ p ∈ D.G i k ω,
          (if p.2 = y then cnd D.law (ivl (i.val + 1) k.val) i ω p.1 else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [raiseR, incR, if_neg hy]
    have := row y hy
    linarith
  subst hy
  obtain hE | hE := Classical.em (∃ i ∈ ivl (N := N) a (D.bStart k), (D.G i k ω).Nonempty)
  swap
  · have : ∑ i ∈ ivl a (D.bStart k), D.raiseR i k ω 0 = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have : D.G i k ω = ∅ := not_nonempty_iff_eq_empty.1 fun hne => hE ⟨i, hi, hne⟩
      rw [raiseR, incR, if_pos rfl, this]; simp
    linarith
  have sL : ∑ y ∈ univ.erase (0 : A), D.pL k (Function.update ω k y) ≤ 1 / 1000 := by
    obtain ⟨i, -, p, hp'⟩ := hE
    exact h.sumL k (h.G_mem _ _ _ p.1 p.2 hp').2.2.2.1 ω hp
  have one : ∀ i ∈ ivl (N := N) a (D.bStart k), D.raiseR i k ω 0 ≤
      32 * ∑ y ∈ univ.erase (0 : A), (4 * D.pL k (Function.update ω k y)) *
        ∑ p ∈ D.G i k ω,
          (if p.2 = y then cnd D.law (ivl (i.val + 1) k.val) i ω p.1 else 0) := by
    intro i hi
    rw [raiseR, incR, if_pos rfl]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hG : ∀ p ∈ D.G i k ω, p.2 ∈ univ.erase (0 : A) := fun p hp =>
      mem_erase.2 ⟨(h.G_mem _ _ _ p.1 p.2 hp).2.1, mem_univ _⟩
    rw [← sum_fiberwise_of_maps_to hG]
    refine sum_le_sum fun y hy => ?_
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun p hp => ?_
    split_ifs with he
    swap
    · simp
    have hne : (D.G i k ω).Nonempty := ⟨p, hp⟩
    have β0 := (end_facts h (blt i hi) hω hne).2
    have βy := (cnd_bounds h (blt i hi) hω).2 y (mem_erase.1 hy).1 hne
    rw [he]
    have α0 : 0 ≤ cnd D.law (ivl (i.val + 1) k.val) i ω p.1 := cnd_nonneg (law_nonneg h) _ _ _ _
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) β0)]
    have pr := pL_nonneg h k (Function.update ω k y)
    have h1 : 2 * D.pL k (Function.update ω k y) ≤
        4 * D.pL k (Function.update ω k y) * cnd D.law (ivl (i.val + 1) k.val) k ω 0 := by
      have := mul_le_mul_of_nonneg_left β0 (by linarith : 0 ≤ 4 * D.pL k (Function.update ω k y))
      linarith
    have h2 := mul_le_mul_of_nonneg_right (βy.trans h1) α0
    linear_combination h2
  have total : ∑ i ∈ ivl a (D.bStart k), D.raiseR i k ω 0 ≤
      32 * (4 * (1 / 1000) * (2 * (1 / 1000))) := by
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [sum_comm]
    simp_rw [← mul_sum (ivl (N := N) a (D.bStart k))]
    refine (sum_le_sum (g := fun y => (4 * D.pL k (Function.update ω k y)) * (2 * (1 / 1000)))
      fun y hy => mul_le_mul_of_nonneg_left (row y (mem_erase.1 hy).1)
        (mul_nonneg (by norm_num) (pL_nonneg h _ _))).trans ?_
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sL (by norm_num)) (by norm_num)
  linarith

/-! ## One extension -/

lemma cnd_dep (f : (Fin N → A) → ℝ) {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T) (x : A) :
    ∀ ω ω' : Fin N → A, (∀ l ∈ T, ω l = ω' l) → cnd f T i ω x = cnd f T i ω' x := by
  intro ω ω' e
  unfold cnd
  rw [marg_dep T f ω ω' e, marg_dep (insert i T) f _ _ (fun k hk => ?_)]
  by_cases hk' : k = i
  · subst hk'; simp
  · rw [Function.update_of_ne hk', Function.update_of_ne hk']
    exact e k ((mem_insert.1 hk).resolve_left hk')

lemma raise_dep (h : D.Good) {i k : Fin N} (hik : i.val < k.val) {T : Finset (Fin N)}
    (hT : ivl (i.val + 1) k.val ⊆ T) :
    Dep T (D.raiseL i k) ∧ Dep T (D.raiseR i k) := by
  have hni : i ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have hnk : k ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have e1 : Dep (ivl (i.val + 1) k.val) (fun ω => cnd D.law (ivl (i.val + 1) k.val) i ω) :=
    fun ω ω' e => funext fun x => cnd_dep D.law hni x ω ω' e
  have e2 : Dep (ivl (i.val + 1) k.val) (fun ω => cnd D.law (ivl (i.val + 1) k.val) k ω) :=
    fun ω ω' e => funext fun x => cnd_dep D.law hnk x ω ω' e
  constructor <;>
  · refine Dep.mono ?_ hT
    intro ω ω' e
    simp only [raiseL, raiseR]
    rw [show cnd D.law (ivl (i.val + 1) k.val) i ω = _ from e1 ω ω' e,
      show cnd D.law (ivl (i.val + 1) k.val) k ω = _ from e2 ω ω' e, h.G_dep i k ω ω' e]

lemma WL_dep (h : D.Good) (i : Fin N) {b : ℕ} {T : Finset (Fin N)}
    (hT : ivl (i.val + 1) (b - 1) ⊆ T) : Dep T (D.WL i b) := by
  intro ω ω' e
  funext x
  unfold WL
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_ivl] at hk
  have := self_lt_bEnd h.mono i
  have hsub : ivl (i.val + 1) k.val ⊆ T := fun l hl => hT (by rw [mem_ivl] at hl ⊢; omega)
  rw [(raise_dep h (by omega) hsub).1 ω ω' e]

lemma WR_dep (h : D.Good) (k : Fin N) {a : ℕ} {T : Finset (Fin N)}
    (hT : ivl (a + 1) k.val ⊆ T) : Dep T (D.WR k a) := by
  intro ω ω' e
  funext x
  unfold WR
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_ivl] at hi
  have := bStart_le_self h.mono k
  have hsub : ivl (i.val + 1) k.val ⊆ T := fun l hl => hT (by rw [mem_ivl] at hl ⊢; omega)
  rw [(raise_dep h (by omega) hsub).2 ω ω' e]

/-- The joint law of the two ends given the interior is the coupling `kap`. -/
lemma cnd_kap (h : D.Good) {i k : Fin N} (hlt : D.blk i < D.blk k) {ω : Fin N → A}
    (hω : 0 < D.law ω) (x y : A) :
    marg (insert i (insert k (ivl (i.val + 1) k.val))) D.law
        (Function.update (Function.update ω k y) i x) / marg (ivl (i.val + 1) k.val) D.law ω =
      kap (cnd D.law (ivl (i.val + 1) k.val) i ω) (cnd D.law (ivl (i.val + 1) k.val) k ω)
        (D.G i k ω) x y := by
  have hik : i.val < k.val := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hlt)
  have hik' : i ≠ k := fun e => by rw [e] at hik; exact lt_irrefl _ hik
  set n := k.val - i.val - 1 with hn
  have hk : k.val = i.val + (n + 1) := by omega
  have hN : i.val + (n + 2) ≤ N := by have := k.isLt; omega
  have hb : ¬ D.OneBlock i.val (i.val + (n + 2)) := fun hb =>
    hlt.ne (hb i k (by rw [mem_ivl]; omega) (by rw [mem_ivl]; omega))
  have hni : i ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have hnk : k ∉ ivl (N := N) (i.val + 1) k.val := by rw [mem_ivl]; omega
  have p : 0 < marg (ivl (i.val + 1) k.val) D.law ω := marg_pos_of (law_nonneg h) hω
  have ek : insert k (ivl (N := N) (i.val + 1) k.val) = ivl (i.val + 1) (k.val + 1) :=
    ivl_insert_right k rfl (by omega)
  have ei : insert i (ivl (N := N) (i.val + 1) (k.val + 1)) = ivl i.val (k.val + 1) :=
    ivl_insert_left i rfl (by omega)
  have ei' : insert i (ivl (N := N) (i.val + 1) k.val) = ivl i.val k.val :=
    ivl_insert_left i rfl hik
  -- the interval laws
  have m : ∀ u : Fin N → A, D.Qn n (i.val + 1) u = marg (ivl (i.val + 1) k.val) D.law u := by
    intro u
    rw [show k.val = i.val + 1 + n by omega, marg_law h _ _ (by omega)]
  have J : ∀ u : Fin N → A, D.Qn (n + 2) i.val u = marg (ivl i.val (k.val + 1)) D.law u := by
    intro u
    rw [show k.val + 1 = i.val + (n + 2) by omega, marg_law h _ _ hN]
  have L : ∀ u : Fin N → A, D.Qn (n + 1) i.val u = marg (ivl i.val k.val) D.law u := by
    intro u
    rw [show k.val = i.val + (n + 1) from hk, marg_law h _ _ (by omega)]
  have R : ∀ u : Fin N → A,
      D.Qn (n + 1) (i.val + 1) u = marg (ivl (i.val + 1) (k.val + 1)) D.law u := by
    intro u
    rw [show k.val + 1 = i.val + 1 + (n + 1) by omega,
      marg_law h _ _ (show i.val + 1 + (n + 1) ≤ N by omega)]
  set u := Function.update (Function.update ω k y) i x with hu
  have u0 : ∀ l : Fin N, l ∈ ivl (i.val + 1) k.val → u l = ω l := by
    intro l hl
    have h1 : l ≠ i := fun e => hni (e ▸ hl)
    have h2 : l ≠ k := fun e => hnk (e ▸ hl)
    rw [hu, Function.update_of_ne h1, Function.update_of_ne h2]
  have ui : u i = x := by rw [hu, Function.update_self]
  have uk : u k = y := by rw [hu, Function.update_of_ne hik'.symm, Function.update_self]
  have em : marg (ivl (i.val + 1) k.val) D.law u = marg (ivl (i.val + 1) k.val) D.law ω :=
    marg_dep _ _ _ _ u0
  have eG : D.G i k u = D.G i k ω := h.G_dep i k _ _ u0
  have eα : ∀ x', D.Qn (n + 1) i.val (Function.update u i x') =
      marg (insert i (ivl (i.val + 1) k.val)) D.law (Function.update ω i x') := by
    intro x'
    rw [L, ei']
    refine marg_dep _ _ _ _ fun l hl => ?_
    by_cases h1 : l = i
    · subst h1; simp
    rw [Function.update_of_ne h1, Function.update_of_ne h1]
    refine u0 l ?_
    rw [mem_ivl] at hl ⊢
    have : l.val ≠ i.val := fun e => h1 (Fin.ext e)
    omega
  have eβ : ∀ y', D.Qn (n + 1) (i.val + 1) (Function.update u k y') =
      marg (insert k (ivl (i.val + 1) k.val)) D.law (Function.update ω k y') := by
    intro y'
    rw [R, ek]
    refine marg_dep _ _ _ _ fun l hl => ?_
    by_cases h1 : l = k
    · subst h1; simp
    rw [Function.update_of_ne h1, Function.update_of_ne h1]
    refine u0 l ?_
    rw [mem_ivl] at hl ⊢
    have : l.val ≠ k.val := fun e => h1 (Fin.ext e)
    omega
  have key := D.Qn_couple hb hN (i := i) (j := k) rfl hk u
  rw [J, m, em] at key
  simp only [eα, eβ, eG, ui, uk] at key
  rw [ek, ei, key, mul_div_cancel_left₀ _ p.ne']
  rfl

/-- The weighted costs of the two ends of one pair do not decrease. -/
lemma pair_step (t : Tested D ν) (h : D.Good) {i k : Fin N} (hlt : D.blk i < D.blk k) :
    cost D ν (D.WL i k.val) (ivl (i.val + 1) k.val) i +
        cost D ν (D.WR k (i.val + 1)) (ivl (i.val + 1) k.val) k ≤
      cost D ν (D.WL i (k.val + 1)) (ivl (i.val + 1) (k.val + 1)) i +
        cost D ν (D.WR k i.val) (ivl i.val k.val) k := by
  have hik : i.val < k.val := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hlt)
  have hik' : i ≠ k := fun e => by rw [e] at hik; exact lt_irrefl _ hik
  have hbe : D.bEnd i ≤ k.val := by
    by_contra hc
    exact absurd ((lt_bEnd h.mono).1 (not_le.1 hc)) (not_le.2 hlt)
  have hbs : i.val + 1 ≤ D.bStart k := by
    by_contra hc
    exact absurd ((bStart_le h.mono).1 (by omega : D.bStart k ≤ i.val)) (not_le.2 hlt)
  set T := ivl (N := N) (i.val + 1) k.val with hT
  have hni : i ∉ T := by rw [hT, mem_ivl]; omega
  have hnk : k ∉ T := by rw [hT, mem_ivl]; omega
  have ek : ivl (i.val + 1) (k.val + 1) = insert k T := (ivl_insert_right k rfl (by omega)).symm
  have ei : ivl i.val k.val = insert i T := (ivl_insert_left i rfl hik).symm
  have hnik : i ∉ insert k T := by rw [mem_insert]; exact not_or.2 ⟨hik', hni⟩
  have hnki : k ∉ insert i T := by rw [mem_insert]; exact not_or.2 ⟨hik'.symm, hnk⟩
  have wL : ∀ ω x, D.WL i (k.val + 1) ω x = D.WL i k.val ω x + D.raiseL i k ω x := by
    intro ω x
    unfold WL
    have : k ∉ ivl (N := N) (D.bEnd i) k.val := by rw [mem_ivl]; omega
    rw [← ivl_insert_right k rfl hbe, sum_insert this]; ring
  have wR : ∀ ω y, D.WR k i.val ω y = D.WR k (i.val + 1) ω y + D.raiseR i k ω y := by
    intro ω y
    unfold WR
    have : i ∉ ivl (N := N) (i.val + 1) (D.bStart k) := by rw [mem_ivl]; omega
    rw [← ivl_insert_left i rfl (show i.val < D.bStart k by omega), sum_insert this]; ring
  rw [ek, ei]
  -- condition the two extended costs on the interior
  have E1 : cost D ν (D.WL i (k.val + 1)) (insert k T) i =
      ∑ ω, ν ω * ∑ y, cnd ν T k ω y * ∑ x, D.WL i (k.val + 1) (Function.update ω k y) x *
        dv (cnd ν (insert k T) i (Function.update ω k y) x)
          (cnd D.law (insert k T) i (Function.update ω k y) x) := by
    unfold cost
    refine sum_extend hnk t.nonneg ?_
    intro ω ω' e
    have e' : ∀ l ∈ insert k T, ω l = ω' l := e
    refine sum_congr rfl fun x _ => ?_
    rw [cnd_dep ν hnik x ω ω' e', cnd_dep D.law hnik x ω ω' e',
      WL_dep h i (b := k.val + 1) (T := insert k T) (fun l hl => by
        rw [← ek, mem_ivl]; rw [mem_ivl] at hl; omega) ω ω' e']
  have E2 : cost D ν (D.WR k i.val) (insert i T) k =
      ∑ ω, ν ω * ∑ x, cnd ν T i ω x * ∑ y, D.WR k i.val (Function.update ω i x) y *
        dv (cnd ν (insert i T) k (Function.update ω i x) y)
          (cnd D.law (insert i T) k (Function.update ω i x) y) := by
    unfold cost
    refine sum_extend hni t.nonneg ?_
    intro ω ω' e
    have e' : ∀ l ∈ insert i T, ω l = ω' l := e
    refine sum_congr rfl fun y _ => ?_
    rw [cnd_dep ν hnki y ω ω' e', cnd_dep D.law hnki y ω ω' e',
      WR_dep h k (a := i.val) (T := insert i T) (fun l hl => by
        rw [← ei]; rw [mem_ivl] at hl ⊢; omega) ω ω' e']
  rw [E1, E2]
  unfold cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rcases (t.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have l0 := t.law_pos h h0
  have pν : 0 < marg T ν ω := marg_pos_of t.nonneg h0
  have pμ : 0 < marg T D.law ω := marg_pos_of (law_nonneg h) l0
  set α := cnd D.law T i ω with hα
  set β := cnd D.law T k ω with hβ
  set a := cnd ν T i ω with ha
  set b := cnd ν T k ω with hb
  set P : A → A → ℝ := fun x y =>
    marg (insert i (insert k T)) ν (Function.update (Function.update ω k y) i x) / marg T ν ω
    with hP
  have comm : insert k (insert i T) = insert i (insert k T) := Finset.insert_comm _ _ _
  have upd : ∀ x y, Function.update (Function.update ω i x) k y =
      Function.update (Function.update ω k y) i x := fun x y => Function.update_comm hik' _ _ _
  have K : ∀ x y, marg (insert i (insert k T)) D.law
      (Function.update (Function.update ω k y) i x) / marg T D.law ω = kap α β (D.G i k ω) x y :=
    fun x y => cnd_kap h hlt l0 x y
  have Pa : ∀ x, ∑ y, P x y = a x := by
    intro x
    simp only [hP, ha, cnd]
    rw [← sum_div]
    congr 1
    rw [← sum_marg_update hnki ν (Function.update ω i x), comm]
    exact sum_congr rfl fun y _ => by rw [upd]
  have Pb : ∀ y, ∑ x, P x y = b y := by
    intro y
    simp only [hP, hb, cnd]
    rw [← sum_div, sum_marg_update hnik ν (Function.update ω k y)]
  have P0 : ∀ x y, 0 ≤ P x y := fun x y =>
    div_nonneg (marg_nonneg _ t.nonneg _) (marg_nonneg _ t.nonneg _)
  have E : Ext α β a b P (D.G i k ω) :=
    { α0 := cnd_nonneg (law_nonneg h) _ _ _
      β0 := cnd_nonneg (law_nonneg h) _ _ _
      αs := sum_cnd hni pμ.ne'
      βs := sum_cnd hnk pμ.ne'
      P0 := P0
      Pa := Pa
      Pb := Pb
      K0 := fun x y => K x y ▸ div_nonneg (marg_nonneg _ (law_nonneg h) _)
        (marg_nonneg _ (law_nonneg h) _)
      ac := fun x y hk => by
        rw [← K x y] at hk
        rcases div_eq_zero_iff.1 hk with hk | hk
        · simp only [hP]; rw [marg_ac t h hk, zero_div]
        · exact absurd hk pμ.ne'
      nz := fun p hp => ⟨(h.G_mem _ _ _ p.1 p.2 hp).1, (h.G_mem _ _ _ p.1 p.2 hp).2.1⟩
      half := fun hne => end_facts h hlt l0 hne
      as1 := sum_cnd hni pν.ne'
      bs1 := sum_cnd hnk pν.ne' }
  have step := step_ineq E (D.WL i k.val ω) (D.WR k (i.val + 1) ω) (WL_nonneg h _ _ _)
    (WR_nonneg h _ _ _)
    (fun x => by
      have := WL_le h i (k.val + 1) l0 x
      rwa [wL] at this)
    (fun y => by
      have := WR_le h k i.val l0 y
      rwa [wR] at this)
  refine step.trans (le_of_eq ?_)
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    rcases eq_or_ne (b y) 0 with hby | hby
    · rw [hby, zero_mul, zero_mul]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have w : D.WL i (k.val + 1) (Function.update ω k y) x =
        D.WL i k.val ω x + incL α β (D.G i k ω) x := by
      have d1 : D.WL i k.val (Function.update ω k y) = D.WL i k.val ω :=
        (WL_dep h i (b := k.val) (T := T) (fun l hl => by
          rw [hT, mem_ivl]; rw [mem_ivl] at hl; omega)).update hnk _ _
      have d2 : D.raiseL i k (Function.update ω k y) = D.raiseL i k ω :=
        (raise_dep h hik (T := T) (le_refl _)).1.update hnk _ _
      rw [wL, d1, d2]
      rfl
    have c1 : cnd ν (insert k T) i (Function.update ω k y) x = P x y / b y := by
      simp only [hP, hb, cnd]
      rw [div_div_div_cancel_right₀ pν.ne']
    have c2 : cnd D.law (insert k T) i (Function.update ω k y) x =
        kap α β (D.G i k ω) x y / β y := by
      rw [← K x y]
      simp only [hβ, cnd]
      rw [div_div_div_cancel_right₀ pμ.ne']
    rw [w, c1, c2]
  · refine sum_congr rfl fun x _ => ?_
    rcases eq_or_ne (a x) 0 with hax | hax
    · rw [hax, zero_mul, zero_mul]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have w : D.WR k i.val (Function.update ω i x) y =
        D.WR k (i.val + 1) ω y + incR α β (D.G i k ω) y := by
      have d1 : D.WR k (i.val + 1) (Function.update ω i x) = D.WR k (i.val + 1) ω :=
        (WR_dep h k (a := i.val + 1) (T := T) (fun l hl => by
          rw [hT, mem_ivl]; rw [mem_ivl] at hl; omega)).update hni _ _
      have d2 : D.raiseR i k (Function.update ω i x) = D.raiseR i k ω :=
        (raise_dep h hik (T := T) (le_refl _)).2.update hni _ _
      rw [wR, d1, d2]
      rfl
    have c1 : cnd ν (insert i T) k (Function.update ω i x) y = P x y / a x := by
      simp only [hP, ha, cnd]
      rw [div_div_div_cancel_right₀ pν.ne', upd, comm]
    have c2 : cnd D.law (insert i T) k (Function.update ω i x) y =
        kap α β (D.G i k ω) x y / α x := by
      rw [← K x y]
      simp only [hα, cnd]
      rw [div_div_div_cancel_right₀ pμ.ne', upd, comm]
    rw [w, c1, c2]

/-! ## Telescoping -/

lemma sum_ivl_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ∑ k ∈ ivl (N := N) a b, (f (k.val + 1) - f k.val) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => rw [ivl_self, sum_empty, sub_self]
  | succ b hab ih =>
    have hbN : b < N := by omega
    set j : Fin N := ⟨b, hbN⟩ with hj
    have : j ∉ ivl (N := N) a b := by rw [mem_ivl]; simp [hj]
    rw [← ivl_insert_right j rfl hab, sum_insert this, ih (by omega)]
    simp only [hj]; ring

lemma ent_empty (t : Tested D ν) (h : D.Good) : ent D ν ∅ = 0 := by
  unfold ent
  refine sum_eq_zero fun ω _ => ?_
  rw [marg_empty, marg_empty, t.sum, law_sum h]
  simp

/-- **The entropies of the blocks are at most twice the entropy.** -/
lemma entropy_blocks (t : Tested D ν) (h : D.Good) :
    ∑ r ∈ univ.image D.blk, ent D ν (univ.filter fun k => D.blk k = r) ≤ 2 * ent D ν univ := by
  set cL : Fin N → ℕ → ℝ := fun i b => cost D ν (D.WL i b) (ivl (i.val + 1) b) i with hcL
  set cR : Fin N → ℕ → ℝ := fun k a => cost D ν (D.WR k a) (ivl a k.val) k with hcR
  -- all pairs
  have pairs : 0 ≤ (∑ i, (cL i N - cL i (D.bEnd i))) + ∑ k, (cR k 0 - cR k (D.bStart k)) := by
    have e1 : ∀ i : Fin N, cL i N - cL i (D.bEnd i) =
        ∑ k, if D.blk i < D.blk k then cL i (k.val + 1) - cL i k.val else 0 := by
      intro i
      rw [← sum_filter, show (univ.filter fun k => D.blk i < D.blk k) = ivl (D.bEnd i) N from ?_,
        sum_ivl_sub (cL i) (bEnd_le_card i) le_rfl]
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_ivl, k.isLt, and_true]
      rw [← not_lt (a := k.val), lt_bEnd h.mono, not_le]
    have e2 : ∀ k : Fin N, cR k 0 - cR k (D.bStart k) =
        ∑ i, if D.blk i < D.blk k then cR k i.val - cR k (i.val + 1) else 0 := by
      intro k
      have hs : D.bStart k ≤ N := (bStart_le_self h.mono k).trans k.isLt.le
      rw [← sum_filter, show (univ.filter fun i => D.blk i < D.blk k) = ivl 0 (D.bStart k) from ?_]
      · have := sum_ivl_sub (fun a => -cR k a) (Nat.zero_le (D.bStart k)) hs
        rw [show cR k 0 - cR k (D.bStart k) = -cR k (D.bStart k) - -cR k 0 by ring, ← this]
        exact sum_congr rfl fun i _ => by ring
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_ivl, Nat.zero_le]
      rw [← not_le (a := D.bStart k), bStart_le h.mono, not_le]
    simp_rw [e1, e2]
    conv_rhs => arg 2; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_nonneg fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_nonneg fun k _ => ?_
    split_ifs with hlt
    · have := pair_step t h hlt
      simp only [hcL, hcR]
      linarith
    · simp
  -- the final costs
  have finL : ∑ i, cL i N ≤ ent D ν univ := by
    have one : ∀ i : Fin N, cL i N ≤ ent D ν (ivl i.val N) - ent D ν (ivl (i.val + 1) N) := by
      intro i
      have hni : i ∉ ivl (N := N) (i.val + 1) N := by rw [mem_ivl]; omega
      rw [← ivl_insert_left i rfl i.isLt, ← cost_one t h hni]
      refine sum_le_sum fun ω _ => ?_
      rcases (t.nonneg ω).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) h0.le
      refine mul_le_mul_of_nonneg_right (WL_le h i N (t.law_pos h h0) x) ?_
      exact dv_nonneg (cnd_nonneg t.nonneg _ _ _ _) (cnd_nonneg (law_nonneg h) _ _ _ _)
        fun e => cnd_ac t h (marg_pos_of (law_nonneg h) (t.law_pos h h0)).ne' e
    refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
    have := sum_ivl_sub (N := N) (fun a => -ent D ν (ivl a N)) (Nat.zero_le N) le_rfl
    rw [ivl_all] at this
    have e : ∀ i : Fin N, ent D ν (ivl i.val N) - ent D ν (ivl (i.val + 1) N) =
        -ent D ν (ivl (i.val + 1) N) - -ent D ν (ivl i.val N) := fun i => by ring
    simp_rw [e]
    rw [this, ivl_self, ent_empty t h]; ring
  have finR : ∑ k, cR k 0 ≤ ent D ν univ := by
    have one : ∀ k : Fin N, cR k 0 ≤ ent D ν (ivl 0 (k.val + 1)) - ent D ν (ivl 0 k.val) := by
      intro k
      have hnk : k ∉ ivl (N := N) 0 k.val := by rw [mem_ivl]; omega
      rw [← ivl_insert_right k rfl (Nat.zero_le _), ← cost_one t h hnk]
      refine sum_le_sum fun ω _ => ?_
      rcases (t.nonneg ω).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) h0.le
      refine mul_le_mul_of_nonneg_right (WR_le h k 0 (t.law_pos h h0) x) ?_
      exact dv_nonneg (cnd_nonneg t.nonneg _ _ _ _) (cnd_nonneg (law_nonneg h) _ _ _ _)
        fun e => cnd_ac t h (marg_pos_of (law_nonneg h) (t.law_pos h h0)).ne' e
    refine (sum_le_sum fun k _ => one k).trans (le_of_eq ?_)
    have := sum_ivl_sub (N := N) (fun b => ent D ν (ivl 0 b)) (Nat.zero_le N) le_rfl
    rw [ivl_all] at this
    rw [this, ivl_self, ent_empty t h, sub_zero]
  -- the initial costs, block by block
  have init : ∑ i, cL i (D.bEnd i) + ∑ k, cR k (D.bStart k) =
      ∑ r ∈ univ.image D.blk, ent D ν (univ.filter fun k => D.blk k = r) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image D.blk) (g := D.blk)
        (fun i _ => mem_image_of_mem _ (mem_univ i)) (f := fun i => cL i (D.bEnd i)),
      ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image D.blk) (g := D.blk)
        (fun i _ => mem_image_of_mem _ (mem_univ i)) (f := fun k => cR k (D.bStart k)),
      ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨i0, -, rfl⟩ := mem_image.1 hr
    set s := D.bStart i0 with hs
    set e := D.bEnd i0 with he
    have eqS : ∀ i : Fin N, D.blk i = D.blk i0 → D.bStart i = s ∧ D.bEnd i = e := by
      intro i hi
      simp only [hs, he, bStart, bEnd, hi, and_self]
    have block : (univ.filter fun k => D.blk k = D.blk i0) = ivl s e := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_ivl, hs, he]
      rw [bStart_le h.mono, lt_bEnd h.mono]
      exact ⟨fun e => ⟨e.ge, e.le⟩, fun ⟨a, b⟩ => le_antisymm b a⟩
    have hse : s ≤ e := le_of_lt (lt_of_le_of_lt (bStart_le_self h.mono i0)
      (self_lt_bEnd h.mono i0))
    have heN : e ≤ N := bEnd_le_card i0
    have mem : ∀ i ∈ ivl (N := N) s e, D.blk i = D.blk i0 := fun i hi => by
      rw [← block] at hi; exact (mem_filter.1 hi).2
    rw [block]
    have L : ∀ i ∈ ivl (N := N) s e, cL i (D.bEnd i) =
        (ent D ν (ivl i.val e) - ent D ν (ivl (i.val + 1) e)) / 2 := by
      intro i hi
      have hb := (eqS i (mem i hi)).2
      have hie : i.val < e := (mem_ivl.1 hi).2
      have hni : i ∉ ivl (N := N) (i.val + 1) e := by rw [mem_ivl]; omega
      rw [← ivl_insert_left i rfl hie, ← cost_one t h hni, hb]
      simp only [hcL, cost, sum_div]
      refine sum_congr rfl fun ω _ => ?_
      rw [mul_div_assoc, sum_div]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      have : D.WL i e ω x = 1 / 2 := by
        unfold WL; rw [hb, ivl_self, sum_empty, add_zero]
      rw [this]; ring
    have R : ∀ k ∈ ivl (N := N) s e, cR k (D.bStart k) =
        (ent D ν (ivl s (k.val + 1)) - ent D ν (ivl s k.val)) / 2 := by
      intro k hk
      have hb := (eqS k (mem k hk)).1
      have hsk : s ≤ k.val := (mem_ivl.1 hk).1
      have hnk : k ∉ ivl (N := N) s k.val := by rw [mem_ivl]; omega
      rw [← ivl_insert_right k rfl hsk, ← cost_one t h hnk, hb]
      simp only [hcR, cost, sum_div]
      refine sum_congr rfl fun ω _ => ?_
      rw [mul_div_assoc, sum_div]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      have : D.WR k s ω x = 1 / 2 := by
        unfold WR; rw [hb, ivl_self, sum_empty, add_zero]
      rw [this]; ring
    rw [sum_congr rfl L, sum_congr rfl R, ← sum_div, ← sum_div]
    have t1 := sum_ivl_sub (N := N) (fun a => -ent D ν (ivl a e)) hse heN
    have t2 := sum_ivl_sub (N := N) (fun b => ent D ν (ivl s b)) hse heN
    have c : ∀ i : Fin N, ent D ν (ivl i.val e) - ent D ν (ivl (i.val + 1) e) =
        -ent D ν (ivl (i.val + 1) e) - -ent D ν (ivl i.val e) := fun i => by ring
    simp_rw [c]
    rw [t1, t2, ivl_self, ivl_self, ent_empty t h]; ring
  rw [sum_sub_distrib, sum_sub_distrib] at pairs
  linarith

/-! ## The product inequality -/

lemma sum_cond_le {S : Finset (Fin N)} {ν μ G : (Fin N → A) → ℝ} (hν : ∀ σ, 0 ≤ ν σ)
    (hμ : ∀ σ, 0 ≤ μ σ) (hG0 : ∀ σ, 0 ≤ G σ) (hG : Dep S G) :
    ∑ ω, ν ω * (G ω * marg S μ ω / marg S ν ω) ≤ ∑ ω, μ ω * G ω := by
  have e : ∀ ω, G ω * marg S μ ω = marg S (fun σ => μ σ * G σ) ω := by
    intro ω
    unfold marg
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with hc
    · dsimp only
      rw [hG σ ω hc]; ring
    · rw [mul_zero]
  have h1 : ∀ ω, ν ω * (G ω * marg S μ ω / marg S ν ω) =
      ∑ τ, if ∀ i ∈ S, τ i = ω i then ν ω * (μ τ * G τ) / marg S ν ω else 0 := by
    intro ω
    rw [e]
    unfold marg
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs
    · simp only [marg]; ring
    · simp
  simp_rw [h1]
  rw [sum_comm]
  refine sum_le_sum fun τ _ => ?_
  have h2 : ∀ ω, (if ∀ i ∈ S, τ i = ω i then ν ω * (μ τ * G τ) / marg S ν ω else 0) =
      (if ∀ i ∈ S, ω i = τ i then ν ω else 0) * (μ τ * G τ / marg S ν τ) := by
    intro ω
    have : (∀ i ∈ S, τ i = ω i) ↔ ∀ i ∈ S, ω i = τ i :=
      ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
    by_cases h : ∀ i ∈ S, ω i = τ i
    · rw [if_pos (this.2 h), if_pos h, marg_dep S ν ω τ h]; ring
    · rw [if_neg (mt this.1 h), if_neg h, zero_mul]
  simp_rw [h2]
  rw [← sum_mul]
  change marg S ν τ * (μ τ * G τ / marg S ν τ) ≤ μ τ * G τ
  rcases eq_or_ne (marg S ν τ) 0 with h | h
  · rw [h, zero_mul]; exact mul_nonneg (hμ _) (hG0 _)
  · rw [mul_div_cancel₀ _ h]

lemma block_marg (h : D.Good) (r : ℕ) (hr : r ∈ univ.image D.blk) (ω : Fin N → A) :
    marg (univ.filter fun k => D.blk k = r) D.law ω =
      marg (univ.filter fun k => D.blk k = r) D.Pi ω := by
  obtain ⟨i0, -, rfl⟩ := mem_image.1 hr
  have block : (univ.filter fun k => D.blk k = D.blk i0) = ivl (D.bStart i0) (D.bEnd i0) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_ivl]
    rw [bStart_le h.mono, lt_bEnd h.mono]
    exact ⟨fun e => ⟨e.ge, e.le⟩, fun ⟨a, b⟩ => le_antisymm b a⟩
  have hse : D.bStart i0 ≤ D.bEnd i0 := le_of_lt (lt_of_le_of_lt (bStart_le_self h.mono i0)
    (self_lt_bEnd h.mono i0))
  obtain ⟨n, hn⟩ : ∃ n, D.bEnd i0 = D.bStart i0 + n := ⟨_, (Nat.add_sub_cancel' hse).symm⟩
  rw [block, hn]
  refine marg_law_block h (hn ▸ bEnd_le_card i0) (fun k l hk hl => ?_) ω
  rw [← hn, ← block] at hk hl
  rw [(mem_filter.1 hk).2, (mem_filter.1 hl).2]

/-- The product inequality for positive functions. -/
lemma product_pos (h : D.Good) (F : ℕ → (Fin N → A) → ℝ) (hF : ∀ r ω, 0 < F r ω)
    (hdep : ∀ r, Dep (univ.filter fun k => D.blk k = r) (F r)) :
    ∑ ω, D.law ω * ∏ r ∈ univ.image D.blk, F r ω ≤
      ∏ r ∈ univ.image D.blk, Real.sqrt (∑ ω, D.Pi ω * F r ω ^ 2) := by
  set R := univ.image D.blk with hR
  set Φ : (Fin N → A) → ℝ := fun ω => ∏ r ∈ R, F r ω with hΦ
  have Φ0 : ∀ ω, 0 < Φ ω := fun ω => prod_pos fun r _ => hF r ω
  set Z := ∑ ω, D.law ω * Φ ω with hZ
  have Z0 : 0 < Z := by
    obtain ⟨ω0, -, h0⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin N → A => (0 : ℝ))
      (g := D.law) (by rw [law_sum h]; simp)
    exact lt_of_lt_of_le (mul_pos h0 (Φ0 _))
      (single_le_sum (fun ω _ => mul_nonneg (law_nonneg h ω) (Φ0 ω).le) (mem_univ ω0))
  set ν : (Fin N → A) → ℝ := fun ω => D.law ω * Φ ω / Z with hν
  have t : Tested D ν :=
    { nonneg := fun ω => div_nonneg (mul_nonneg (law_nonneg h ω) (Φ0 ω).le) Z0.le
      sum := by simp only [hν]; rw [← sum_div, ← hZ, div_self Z0.ne']
      ac := fun ω e => by simp only [hν, e, zero_mul, zero_div] }
  have Emu : ∀ r, 0 < ∑ ω, D.Pi ω * F r ω ^ 2 := by
    intro r
    obtain ⟨ω0, -, h0⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin N → A => (0 : ℝ))
      (g := D.Pi) (by rw [h.Pi_sum]; simp)
    exact lt_of_lt_of_le (mul_pos h0 (pow_pos (hF r ω0) 2))
      (single_le_sum (f := fun ω => D.Pi ω * F r ω ^ 2)
        (fun ω _ => mul_nonneg (h.Pi_nonneg ω) (sq_nonneg _)) (mem_univ ω0))
  -- Jensen on each block
  have J : ∀ r ∈ R, 2 * (∑ ω, ν ω * Real.log (F r ω)) -
      ent D ν (univ.filter fun k => D.blk k = r) ≤ Real.log (∑ ω, D.Pi ω * F r ω ^ 2) := by
    intro r hr
    set S := univ.filter fun k => D.blk k = r with hS
    set c := ∑ ω, D.Pi ω * F r ω ^ 2 with hc
    have c0 : 0 < c := Emu r
    have pt : ∀ ω, ν ω * (2 * Real.log (F r ω) - Real.log (marg S ν ω / marg S D.law ω)) ≤
        ν ω * (F r ω ^ 2 * marg S D.Pi ω / marg S ν ω) / c - ν ω + ν ω * Real.log c := by
      intro ω
      rcases (t.nonneg ω).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      have p1 : 0 < marg S ν ω := marg_pos_of t.nonneg h0
      have p2 : 0 < marg S D.law ω := marg_pos_of (law_nonneg h) (t.law_pos h h0)
      have p3 : 0 < marg S D.Pi ω := by rw [← block_marg h r hr]; exact p2
      set u := F r ω ^ 2 * marg S D.Pi ω / marg S ν ω with hu
      have u0 : 0 < u := div_pos (mul_pos (pow_pos (hF r ω) 2) p3) p1
      have e1 : 2 * Real.log (F r ω) - Real.log (marg S ν ω / marg S D.law ω) = Real.log u := by
        rw [hu, block_marg h r hr, Real.log_div p1.ne' p3.ne',
          Real.log_div (mul_pos (pow_pos (hF r ω) 2) p3).ne' p1.ne',
          Real.log_mul (pow_pos (hF r ω) 2).ne' p3.ne', Real.log_pow]
        push_cast; ring
      have e2 := Real.log_le_sub_one_of_pos (div_pos u0 c0)
      rw [Real.log_div u0.ne' c0.ne'] at e2
      rw [e1]
      have := mul_le_mul_of_nonneg_left e2 h0.le
      rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc] at this
      linarith
    have tot := sum_le_sum (s := univ) fun ω _ => pt ω
    rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, t.sum, one_mul] at tot
    have le1 : ∑ ω, ν ω * (F r ω ^ 2 * marg S D.Pi ω / marg S ν ω) ≤ c :=
      sum_cond_le t.nonneg h.Pi_nonneg (fun _ => sq_nonneg _)
        (fun ω ω' e => by rw [hdep r ω ω' e])
    have le2 : (∑ ω, ν ω * (F r ω ^ 2 * marg S D.Pi ω / marg S ν ω)) / c ≤ 1 :=
      (div_le_one c0).2 le1
    have lhs : ∑ ω, ν ω * (2 * Real.log (F r ω) -
          Real.log (marg S ν ω / marg S D.law ω)) =
        2 * (∑ ω, ν ω * Real.log (F r ω)) - ent D ν S := by
      unfold ent
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [lhs] at tot
    linarith
  -- the entropy of the whole
  have whole : ent D ν univ = (∑ r ∈ R, ∑ ω, ν ω * Real.log (F r ω)) - Real.log Z := by
    unfold ent
    rw [sum_comm]
    have : Real.log Z = ∑ ω, ν ω * Real.log Z := by rw [← sum_mul, t.sum, one_mul]
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [marg_univ, marg_univ, ← mul_sum, ← mul_sub]
    rcases (t.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have l0 := t.law_pos h h0
    congr 1
    have : ν ω / D.law ω = Φ ω / Z := by simp only [hν]; field_simp
    rw [this, Real.log_div (Φ0 ω).ne' Z0.ne', hΦ, Real.log_prod (fun r _ => (hF r ω).ne')]
  have eb := entropy_blocks t h
  have Js := sum_le_sum J
  rw [sum_sub_distrib, ← mul_sum] at Js
  have key : Real.log Z ≤ ∑ r ∈ R, Real.log (Real.sqrt (∑ ω, D.Pi ω * F r ω ^ 2)) := by
    have : ∑ r ∈ R, Real.log (Real.sqrt (∑ ω, D.Pi ω * F r ω ^ 2)) =
        (∑ r ∈ R, Real.log (∑ ω, D.Pi ω * F r ω ^ 2)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun r _ => Real.log_sqrt (Emu r).le
    rw [this]
    rw [← hR] at eb
    linarith
  rw [← Real.log_prod (fun r _ => (Real.sqrt_pos.2 (Emu r)).ne')] at key
  exact (Real.log_le_log_iff Z0 (prod_pos fun r _ => Real.sqrt_pos.2 (Emu r))).1 key

/-- **The product inequality.** -/
theorem product_le (h : D.Good) (F : ℕ → (Fin N → A) → ℝ) (hF : ∀ r ω, 0 ≤ F r ω)
    (hdep : ∀ r, Dep (univ.filter fun k => D.blk k = r) (F r)) :
    ∑ ω, D.law ω * ∏ r ∈ univ.image D.blk, F r ω ≤
      ∏ r ∈ univ.image D.blk, Real.sqrt (∑ ω, D.Pi ω * F r ω ^ 2) := by
  set L : ℝ → ℝ := fun e => ∑ ω, D.law ω * ∏ r ∈ univ.image D.blk, (F r ω + e) with hL
  set U : ℝ → ℝ := fun e =>
    ∏ r ∈ univ.image D.blk, Real.sqrt (∑ ω, D.Pi ω * (F r ω + e) ^ 2) with hU
  have cL : Continuous L := by
    simp only [hL]; fun_prop
  have cU : Continuous U := by
    simp only [hU]; fun_prop
  have le : ∀ e ∈ Set.Ioi (0 : ℝ), L e ≤ U e := fun e he =>
    product_pos h (fun r ω => F r ω + e) (fun r ω => add_pos_of_nonneg_of_pos (hF r ω) he)
      (fun r ω ω' a => by change F r ω + e = F r ω' + e; rw [hdep r ω ω' a])
  have : L 0 ≤ U 0 :=
    le_of_tendsto_of_tendsto (cL.continuousWithinAt (s := Set.Ioi 0))
      (cU.continuousWithinAt (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall le)
  simpa only [hL, hU, add_zero] using this

end IData

end Combined.Draw
