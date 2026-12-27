module

public import LatinSeq.Entropy.Gain
public import LatinSeq.Counting.Few
public import LatinSeq.Common

@[expose] public section

/-!
# Cyclic word counts: `E_* X_w ≤ K + O_w(1)` (`StepXw`)

`Yc w τ` is the number of cycles with the colours of `w` when the letters are the rows `τ`. A greedy packing bounds
`exp (Yc w τ)` by a sum over the families of disjoint cycles, and a family of `s` disjoint cycles prescribes `2 s len`
values of uniform permutations.
-/

namespace LatinSeq.Xw

open Finset Filter Equiv LatinSeq LatinSeq.Counting LatinSeq.Entropy
open scoped Classical Topology

noncomputable section

variable {n l k m : ℕ}

/-- A cycle: its columns and its symbols. -/
abbrev Cy (m n : ℕ) := (Fin m ↪ Fin n) × (Fin m ↪ Fin n)

/-- `q` is a cycle whose edges have the colours of `w` in `τ`. -/
def Rl (w : Word) (τ : Fin w.letters → Perm (Fin n)) (q : Cy w.len n) : Prop :=
  ∀ t, τ (w.up t) (q.1 t) = q.2 t ∧ τ (w.down t) (q.1 (finRotate w.len t)) = q.2 t

def Yc (w : Word) (τ : Fin w.letters → Perm (Fin n)) : ℕ := (univ.filter fun q : Cy w.len n => Rl w τ q).card

/-- Two cycles with no common vertex. -/
def Dj (q r : Cy m n) : Prop := (∀ s t, q.1 s ≠ r.1 t) ∧ ∀ s t, q.2 s ≠ r.2 t

/-- The families of pairwise vertex-disjoint cycles. -/
def fams (m n : ℕ) : Finset (Finset (Cy m n)) := univ.filter fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dj x y

theorem mem_fams {S : Finset (Cy m n)} : S ∈ fams m n ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dj x y := by simp [fams]

/-- A cycle is determined by one of its columns. -/
theorem rl_determined (w : Word) (hm : 0 < w.len) (τ : Fin w.letters → Perm (Fin n)) {q r : Cy w.len n}
    (hq : Rl w τ q) (hr : Rl w τ r) (s : Fin w.len) (h : q.1 s = r.1 s) : q = r := by
  have sy : ∀ t, q.1 t = r.1 t → q.2 t = r.2 t := fun t e => by rw [← (hq t).1, ← (hr t).1, e]
  have step : ∀ j, q.1 ((finRotate w.len)^[j] s) = r.1 ((finRotate w.len)^[j] s) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine (τ (w.down ((finRotate w.len)^[j] s))).injective ?_
      rw [(hq _).2, (hr _).2]
      exact sy _ ih
  have all : ∀ t, q.1 t = r.1 t := by
    intro t
    obtain ⟨j, hj⟩ := OneFactorizations.Entropy.finRotate_reach hm s t
    rw [← hj, step]
  exact Prod.ext (DFunLike.ext _ _ all) (DFunLike.ext _ _ fun t => sy t (all t))

/-- A cycle is determined by one of its symbols. -/
theorem rl_determined' (w : Word) (hm : 0 < w.len) (τ : Fin w.letters → Perm (Fin n)) {q r : Cy w.len n}
    (hq : Rl w τ q) (hr : Rl w τ r) (s : Fin w.len) (h : q.2 s = r.2 s) : q = r := by
  refine rl_determined w hm τ hq hr s ((τ (w.up s)).injective ?_)
  rw [(hq s).1, (hr s).1, h]

/-- The constant of the packing. -/
def lam (w : Word) : ℝ := Real.exp (2 * (w.len : ℝ) ^ 2) - 1

lemma lam_nonneg (w : Word) : 0 ≤ lam w := by
  have := Real.one_le_exp (show 0 ≤ 2 * (w.len : ℝ) ^ 2 by positivity)
  unfold lam; linarith

/-- Greedy packing and the exponential of the count. -/
theorem exp_Yc_le (w : Word) (hm : 0 < w.len) (τ : Fin w.letters → Perm (Fin n)) :
    Real.exp (Yc w τ) ≤ ∑ S ∈ fams w.len n, if ∀ x ∈ S, Rl w τ x then lam w ^ S.card else 0 := by
  set R := univ.filter fun q : Cy w.len n => Rl w τ q with hR
  have hlam0 := lam_nonneg w
  -- a maximal disjoint family
  set F := (fams w.len n).filter fun S => S ⊆ R with hF
  have hFne : F.Nonempty := ⟨∅, by simp [hF, mem_fams]⟩
  obtain ⟨M, hM, hmax⟩ := F.exists_max_image card hFne
  rw [hF, mem_filter, mem_fams] at hM
  obtain ⟨hMd, hMR⟩ := hM
  have hmeet : ∀ x ∈ R, ∃ y ∈ M, ∃ s t, x.1 s = y.1 t ∨ x.2 s = y.2 t := by
    intro x hx
    by_contra hc
    push Not at hc
    have hxM : x ∉ M := fun h => (hc x h ⟨0, hm⟩ ⟨0, hm⟩).1 rfl
    have h1 : insert x M ∈ F := by
      rw [hF, mem_filter, mem_fams]
      refine ⟨fun a ha b hb hab => ?_, insert_subset hx hMR⟩
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact ⟨fun s t => (hc b hb' s t).1, fun s t => (hc b hb' s t).2⟩
      · rw [hb']; exact ⟨fun s t e => (hc a ha' t s).1 e.symm, fun s t e => (hc a ha' t s).2 e.symm⟩
      · exact hMd a ha' b hb' hab
    have := hmax _ h1
    rw [card_insert_of_notMem hxM] at this
    omega
  have hcount : R.card ≤ M.card * (2 * w.len ^ 2) := by
    have hcover : R ⊆ M.biUnion fun y => R.filter fun x => ∃ s t, x.1 s = y.1 t ∨ x.2 s = y.2 t := by
      intro x hx
      obtain ⟨y, hy, h⟩ := hmeet x hx
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hx, h⟩⟩
    refine (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
    have hsub : (R.filter fun x => ∃ s t, x.1 s = y.1 t ∨ x.2 s = y.2 t) ⊆
        ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.1 p.1 = y.1 p.2) ∪
        ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.2 p.1 = y.2 p.2) := by
      intro x hx
      obtain ⟨hxR, s, t, h | h⟩ := mem_filter.1 hx
      · exact mem_union_left _ (mem_biUnion.2 ⟨(s, t), mem_univ _, mem_filter.2 ⟨hxR, h⟩⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨(s, t), mem_univ _, mem_filter.2 ⟨hxR, h⟩⟩)
    have cU : (univ : Finset (Fin w.len × Fin w.len)).card * 1 = w.len ^ 2 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_one, sq]
    have a1 : ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.1 p.1 = y.1 p.2).card
        ≤ w.len ^ 2 := by
      refine (card_biUnion_le_card_mul _ _ 1 fun p _ => ?_).trans cU.le
      refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter, hR, mem_filter] at ha hb
      exact rl_determined w hm τ ha.1.2 hb.1.2 p.1 (ha.2.trans hb.2.symm)
    have a2 : ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.2 p.1 = y.2 p.2).card
        ≤ w.len ^ 2 := by
      refine (card_biUnion_le_card_mul _ _ 1 fun p _ => ?_).trans cU.le
      refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter, hR, mem_filter] at ha hb
      exact rl_determined' w hm τ ha.1.2 hb.1.2 p.1 (ha.2.trans hb.2.symm)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have h1 : Real.exp (Yc w τ) ≤ (lam w + 1) ^ M.card := by
    have e : lam w + 1 = Real.exp (2 * (w.len : ℝ) ^ 2) := by unfold lam; ring
    rw [e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : Yc w τ ≤ M.card * (2 * w.len ^ 2) := hcount
    exact_mod_cast this
  refine h1.trans ?_
  have h2 : (lam w + 1) ^ M.card = ∑ S ∈ M.powerset, lam w ^ S.card := by
    have := sum_pow_mul_eq_add_pow (lam w) 1 M
    simpa using this.symm
  have h3 : ∀ S ∈ M.powerset, lam w ^ S.card = if ∀ x ∈ S, Rl w τ x then lam w ^ S.card else 0 := by
    intro S hS
    rw [if_pos]
    intro x hx
    exact (mem_filter.1 (hMR (mem_powerset.1 hS hx))).2
  rw [h2, sum_congr rfl h3]
  refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun S _ _ => ?_)
  · rw [mem_powerset] at hS
    exact mem_fams.2 fun x hx y hy => hMd x (hS hx) y (hS hy)
  · split
    · exact pow_nonneg hlam0 _
    · exact le_rfl

/-! ## Permutations with prescribed values -/

/-- At most `(n - e)!` permutations have `e` prescribed values. -/
lemma card_prescribed {I : Type*} [Fintype I] (p q : I → Fin n) (hp : Function.Injective p) :
    (univ.filter fun σ : Perm (Fin n) => ∀ a, σ (p a) = q a).card ≤ (n - Fintype.card I).factorial := by
  set A := univ.filter fun σ : Perm (Fin n) => ∀ a, σ (p a) = q a with hA
  rcases A.eq_empty_or_nonempty with h | ⟨σ₀, h₀⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  have h0 : ∀ a, σ₀ (p a) = q a := (mem_filter.1 h₀).2
  have hc : Fintype.card {f : Perm (Fin n) // ∀ c, ¬ (c ∉ Set.range p) → f c = c} = (n - Fintype.card I).factorial := by
    rw [← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun c => c ∉ Set.range p), Fintype.card_perm]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    rw [← Fintype.card_congr (Equiv.ofInjective p hp)]
  rw [← hc, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun σ => ⟨σ₀⁻¹ * σ.1, fun c hc' => ?_⟩) fun σ σ' h => ?_
  · rw [not_not] at hc'
    obtain ⟨a, rfl⟩ := hc'
    rw [Perm.mul_apply, (mem_filter.1 σ.2).2 a, ← h0 a]; exact σ₀.symm_apply_apply _
  · have := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel this)

lemma prescribed_bound {I : Type*} [Fintype I] (p q : I → Fin n) (hp : Function.Injective p) (hn : 0 < n) :
    ((univ.filter fun σ : Perm (Fin n) => ∀ a, σ (p a) = q a).card : ℝ) ≤
      n.factorial * (Real.exp 1 / n) ^ Fintype.card I := by
  have he : Fintype.card I ≤ n := by simpa using Fintype.card_le_of_injective p hp
  set e := Fintype.card I with hedef
  have h1 := OneFactorizations.Entropy.prod_sub_lower he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ((n - e).factorial : ℝ) * ∏ j ∈ range e, ((n : ℝ) - j) = n.factorial := by
    have h3 : ∏ j ∈ range e, ((n : ℝ) - j) = (n.descFactorial e : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact prod_congr rfl fun j hj => by rw [Nat.cast_sub ((mem_range.1 hj).le.trans he)]
    rw [h3]
    exact_mod_cast Nat.factorial_mul_descFactorial he
  have hx : (0 : ℝ) < (n : ℝ) / Real.exp 1 := by positivity
  have h4 : ((n - e).factorial : ℝ) * ((n : ℝ) / Real.exp 1) ^ e ≤ n.factorial := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  rw [← le_div_iff₀ (pow_pos hx _)] at h4
  refine le_trans (by exact_mod_cast card_prescribed p q hp) (h4.trans (le_of_eq ?_))
  rw [div_eq_mul_inv, ← inv_pow, inv_div]

/-! ## The number of rows realizing a family -/

theorem count_family (w : Word) (hw : w.Admissible) {S : Finset (Cy w.len n)} (hS : S ∈ fams w.len n) (hn : 0 < n) :
    ((univ.filter fun τ : Fin w.letters → Perm (Fin n) => ∀ x ∈ S, Rl w τ x).card : ℝ) ≤
      (n.factorial : ℝ) ^ w.letters * (Real.exp 1 / n) ^ (S.card * (2 * w.len)) := by
  set cnt : Fin w.letters → Finset (Perm (Fin n)) := fun c => univ.filter fun σ : Perm (Fin n) =>
    ∀ x ∈ S, (∀ t, w.up t = c → σ (x.1 t) = x.2 t) ∧ ∀ t, w.down t = c → σ (x.1 (finRotate w.len t)) = x.2 t with hcnt
  have hpi : (univ.filter fun τ : Fin w.letters → Perm (Fin n) => ∀ x ∈ S, Rl w τ x) = Fintype.piFinset cnt := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hcnt]
    constructor
    · intro h c x hx
      exact ⟨fun t ht => by rw [← ht]; exact (h x hx t).1, fun t ht => by rw [← ht]; exact (h x hx t).2⟩
    · intro h x hx t
      exact ⟨(h _ x hx).1 t rfl, (h _ x hx).2 t rfl⟩
  have hS' := mem_fams.1 hS
  set nc : Fin w.letters → ℕ := fun c =>
    (univ.filter fun t => w.up t = c).card + (univ.filter fun t => w.down t = c).card with hnc
  have hsum : ∑ c, nc c = 2 * w.len := by
    have a1 := card_eq_sum_card_fiberwise (f := w.up) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    have a2 := card_eq_sum_card_fiberwise (f := w.down) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at a1 a2
    rw [hnc, sum_add_distrib, ← a1, ← a2]; ring
  have hone : ∀ c, ((cnt c).card : ℝ) ≤ n.factorial * (Real.exp 1 / n) ^ (S.card * nc c) := by
    intro c
    set I := {x // x ∈ S} × ({t : Fin w.len // w.up t = c} ⊕ {t : Fin w.len // w.down t = c}) with hI
    set p : I → Fin n := fun a => Sum.elim (fun t => a.1.1.1 t.1) (fun t => a.1.1.1 (finRotate w.len t.1)) a.2 with hp
    set q : I → Fin n := fun a => Sum.elim (fun t => a.1.1.2 t.1) (fun t => a.1.1.2 t.1) a.2 with hq
    have same : ∀ (a b : {x // x ∈ S}) (s t : Fin w.len), a.1.1 s = b.1.1 t → a = b ∧ s = t := by
      intro a b s t h
      have h1 : a.1 = b.1 := by
        by_contra hc
        exact (hS' _ a.2 _ b.2 hc).1 s t h
      refine ⟨Subtype.ext h1, b.1.1.injective ?_⟩
      rw [← h1] at h ⊢
      exact h
    have hinj : Function.Injective p := by
      rintro ⟨a, s | s⟩ ⟨b, t | t⟩ h
      · obtain ⟨h1, h2⟩ := same a b _ _ h
        exact Prod.ext h1 (congrArg Sum.inl (Subtype.ext h2))
      · obtain ⟨_, h2⟩ := same a b _ _ h
        refine absurd ?_ (hw.2.2.1 t.1)
        rw [← h2, s.2, t.2]
      · obtain ⟨_, h2⟩ := same a b _ _ h
        refine absurd ?_ (hw.2.2.1 s.1)
        rw [h2, s.2, t.2]
      · obtain ⟨h1, h2⟩ := same a b _ _ h
        exact Prod.ext h1 (congrArg Sum.inr (Subtype.ext ((finRotate w.len).injective h2)))
    have hcard : Fintype.card I = S.card * nc c := by
      simp only [hI, hnc, Fintype.card_prod, Fintype.card_coe, Fintype.card_sum, Fintype.card_subtype]
      rw [filter_univ_mem]
    have hpm : cnt c = univ.filter fun σ : Perm (Fin n) => ∀ a, σ (p a) = q a := by
      refine filter_congr fun σ _ => ?_
      constructor
      · rintro h ⟨x, t | t⟩
        · exact (h _ x.2).1 _ t.2
        · exact (h _ x.2).2 _ t.2
      · intro h x hx
        exact ⟨fun t ht => h (⟨x, hx⟩, Sum.inl ⟨t, ht⟩), fun t ht => h (⟨x, hx⟩, Sum.inr ⟨t, ht⟩)⟩
    rw [hpm, ← hcard]
    exact prescribed_bound p q hinj hn
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ => hone c).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← mul_sum, hsum]

/-! ## The exponential moment -/

theorem sum_exp_Yc_le (w : Word) (hw : w.Admissible) (hn : 0 < n) :
    ∑ τ : Fin w.letters → Perm (Fin n), Real.exp (Yc w τ) ≤
      (n.factorial : ℝ) ^ w.letters * Real.exp (lam w * Real.exp 1 ^ (2 * w.len)) := by
  have hlam0 := lam_nonneg w
  have hm : 0 < w.len := by have := hw.1; omega
  set y := (Real.exp 1 / (n : ℝ)) ^ (2 * w.len) with hy
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 ≤ y := by positivity
  have h1 : ∑ τ : Fin w.letters → Perm (Fin n), Real.exp (Yc w τ) ≤
      ∑ S ∈ fams w.len n, (n.factorial : ℝ) ^ w.letters * (lam w * y) ^ S.card := by
    refine (sum_le_sum fun τ _ => exp_Yc_le w hm τ).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun S hS => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_pow]
    have h := count_family w hw hS hn
    rw [mul_comm S.card, pow_mul] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hlam0 _)).trans (le_of_eq ?_)
    ring
  set E := Fintype.card (Cy w.len n) with hE
  have h2 : ∑ S ∈ fams w.len n, (lam w * y) ^ S.card ≤ Real.exp (lam w * Real.exp 1 ^ (2 * w.len)) := by
    have hly : 0 ≤ lam w * y := mul_nonneg hlam0 hy0
    have hall : ∑ S ∈ fams w.len n, (lam w * y) ^ S.card ≤
        ∑ r ∈ range (E + 1), (E.choose r : ℝ) * (lam w * y) ^ r := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ (fams w.len n))
        fun S _ _ => pow_nonneg hly _).trans_eq ?_
      rw [← powerset_univ, sum_powerset_apply_card (fun r => (lam w * y) ^ r), card_univ]
      simp [hE]
    have hEN : (E : ℝ) ≤ (n : ℝ) ^ (2 * w.len) := by
      have : E ≤ n ^ (2 * w.len) := by
        rw [hE, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, two_mul, pow_add]
        exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
      exact_mod_cast this
    have hEy : (E : ℝ) * (lam w * y) ≤ lam w * Real.exp 1 ^ (2 * w.len) := by
      refine (mul_le_mul_of_nonneg_right hEN hly).trans (le_of_eq ?_)
      have hNm : (n : ℝ) ^ (2 * w.len) ≠ 0 := pow_ne_zero _ hN.ne'
      rw [hy, div_pow]
      field_simp
    refine hall.trans (le_trans (sum_le_sum fun r _ => ?_)
      (Real.sum_le_exp_of_nonneg (mul_nonneg hlam0 (by positivity)) (E + 1)))
    refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r E) (pow_nonneg hly _)).trans ?_
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  refine h1.trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The bound on `E_Q exp Y`. -/
def Mw (w : Word) : ℝ :=
  Real.exp ((w.letters : ℝ) * (w.letters - 1) / 2 + w.letters * (9 * (w.letters * (w.letters + 1)))) *
    Real.exp (lam w * Real.exp 1 ^ (2 * w.len))

theorem sum_qW_exp_le (w : Word) (hw : w.Admissible) (hN : 8 * (w.letters + 1) ≤ n) :
    ∑ τ : Fin w.letters → Perm (Fin n), qW τ * Real.exp (Yc w τ) ≤ Mw w := by
  have hn : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA0 := factorial_pos' n
  set c := Real.exp ((w.letters : ℝ) * (w.letters - 1) / 2 + w.letters * (9 * (w.letters * (w.letters + 1)))) with hc
  have hq : ∀ τ : Fin w.letters → Perm (Fin n), qW τ ≤ ((n.factorial : ℝ) ^ w.letters)⁻¹ * c := by
    intro τ
    by_cases hτ : IsPartial τ
    · refine (qW_upper (K := w.letters) le_rfl hN hτ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hc, Real.exp_le_exp]
      have h1 : er n w.letters ≤ 9 * (w.letters * (w.letters + 1)) := by
        unfold er; exact div_le_self (by positivity) hn1
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) w.letters)
      linarith
    · have : qW τ = 0 := by unfold qW; exact if_neg hτ
      rw [this, hc]; positivity
  refine (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right (hq τ) (Real.exp_pos _).le).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_Yc_le w hw hn) (by positivity)).trans (le_of_eq ?_)
  unfold Mw
  rw [← hc]
  field_simp

/-! ## Exchangeability -/

theorem avgF_Xw (w : Word) {L : ℕ} (hl : w.letters ≤ L) :
    avgF n L (LatinSeq.Xw w) = avgF n L fun F => (Yc w (fun c => F (Fin.castLE hl c)) : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin w.letters ↪ Fin L) := by
    have : Nonempty (Fin w.letters ↪ Fin L) := ⟨Fin.castLEEmb hl⟩
    exact_mod_cast Fintype.card_pos
  have key : ∀ a : Fin w.letters ↪ Fin L, ∑ F ∈ facts n L, (Yc w (fun c => F (a c)) : ℝ) =
        ∑ F ∈ facts n L, (Yc w (fun c => F (Fin.castLE hl c)) : ℝ) := by
    intro a
    obtain ⟨π, hπ⟩ := Perm.exists_extending_pair (Fin.castLE hl) a (Fin.castLE_injective hl) a.injective
    rw [← sum_facts_perm π (fun F => (Yc w (fun c => F (Fin.castLE hl c)) : ℝ))]
    refine sum_congr rfl fun F _ => ?_
    simp only [Function.comp, hπ]
  unfold avgF
  congr 1
  have e : ∀ F : Fin L → Perm (Fin n), LatinSeq.Xw w F =
      (∑ a : Fin w.letters ↪ Fin L, (Yc w (fun c => F (a c)) : ℝ)) / Fintype.card (Fin w.letters ↪ Fin L) := by
    intro F
    unfold LatinSeq.Xw
    congr 1
    refine sum_congr rfl fun a _ => ?_
    unfold Yc Rl cyc
    congr!
  simp only [e]
  rw [← sum_div, sum_comm]
  simp only [key]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']

theorem stepXw : StepXw := by
  intro _ w hw
  refine ⟨Real.log (Mw w), ?_⟩
  filter_upwards [eventually_mul_bsize_le 2, tendsto_bsize.eventually_ge_atTop w.letters,
    eventually_ge_atTop (8 * (w.letters + 1))] with n h2 hlb hn8
  set b := bsize n with hb
  set k := n - b with hk
  have hkm : k + b = n := by omega
  have hlk : w.letters ≤ k := by omega
  have hln : w.letters ≤ n := by omega
  set g : (Fin k → Perm (Fin n)) → ℝ := fun σ => Real.exp (Yc w (fun c => σ (Fin.castLE hlk c))) with hg
  have hQ : ∑ σ : Fin k → Perm (Fin n), qW σ * g σ ≤ Mw w := by
    refine le_trans ?_ (sum_qW_exp_le w hw hn8)
    exact sum_qW_prefix_le (n := n) (l := w.letters) (k := k)
      (fun τ => Real.exp (Yc w τ)) (fun _ => (Real.exp_pos _).le) hlk
  have hent := Epre_log_le (n := n) (Nat.sub_le n b) g (fun _ => (Real.exp_pos _).le) (fun _ _ => Real.exp_pos _) hQ
  have e1 : Epre n k (fun σ => Real.log (g σ)) = avgF n n (LatinSeq.Xw w) := by
    have cast : ∀ (L : ℕ) (hL : L = n) (h1 : w.letters ≤ L),
        avgF n L (fun F => (Yc w (fun c => F (Fin.castLE h1 c)) : ℝ))
          = avgF n n fun F => (Yc w (fun c => F (Fin.castLE hln c)) : ℝ) := by
      intro L hL h1; subst hL; rfl
    rw [Epre_eq_avgF hkm, avgF_Xw w hln, ← cast (k + b) hkm (by omega)]
    unfold avgF
    congr 1
    refine sum_congr rfl fun F _ => ?_
    simp only [hg, Real.log_exp]
    have : (fun c => (F ∘ Fin.castAdd b) (Fin.castLE hlk c)) = fun c => F (Fin.castLE (by omega : w.letters ≤ k + b) c) := by
      funext c
      exact congrArg F (Fin.ext (by simp))
    rw [this]
  rw [e1] at hent
  exact hent

end

end LatinSeq.Xw
