module

public import HamBip.Traj.Basic
public import HamBip.Cmp.Cycle
public import HamBip.Zero.HamCount
public import OneFactorizations.Entropy.Xw

/-!
# `StepXwH`

`Yc w τ` is the number of the cycles with the colours of `w` when the letters are the pairs `τ`. One vertex and `2 len` binary choices determine
such a cycle, so it meets a bounded number of others. A greedy packing bounds `exp (Yc w τ)` by a sum over the families of disjoint cycles,
and `ContainAll` bounds the probability of a family. The plan is that of `LatinSeq/Xw/Main.lean`.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Filter Equiv
open LatinSeq (Bip Word bsize)
open HamBip.Traj
open scoped Classical Topology

noncomputable section

variable {n t L k l m : ℕ}

/-- A cycle: its left and its right vertices. -/
abbrev Cy (m n : ℕ) := (Fin m ↪ Fin n) × (Fin m ↪ Fin n)

/-- `q` is a cycle whose edges have the colours of `w` in `τ`. -/
def Rl (w : Word) (τ : Fin w.letters → Pr n) (q : Cy w.len n) : Prop :=
  ∀ i, edg (τ (w.up i)) (q.1 i) (q.2 i) ∧ edg (τ (w.down i)) (q.1 (finRotate w.len i)) (q.2 i)

def Yc (w : Word) (τ : Fin w.letters → Pr n) : ℕ := (univ.filter fun q : Cy w.len n => Rl w τ q).card

/-- Two cycles with no common vertex. -/
def Dj (q r : Cy m n) : Prop := (∀ s i, q.1 s ≠ r.1 i) ∧ ∀ s i, q.2 s ≠ r.2 i

/-- The families of pairwise vertex-disjoint cycles. -/
def fams (m n : ℕ) : Finset (Finset (Cy m n)) := univ.filter fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dj x y

theorem mem_fams {S : Finset (Cy m n)} : S ∈ fams m n ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dj x y := by simp [fams]

/-! ## The number of the cycles through a vertex -/

/-- The matching of the pair which contains the edge. -/
def pk (p : Pr n) (x y : Fin n) : Fin 2 := if p.1 x = y then 0 else 1
def sel (p : Pr n) (δ : Fin 2) : Perm (Fin n) := if δ = 0 then p.1 else p.2

theorem sel_pk {p : Pr n} {x y : Fin n} (h : edg p x y) : sel p (pk p x y) x = y := by
  unfold sel pk
  by_cases h1 : p.1 x = y
  · rw [if_pos h1, if_pos rfl]; exact h1
  · rw [if_neg h1, if_neg (by decide)]; exact h.resolve_left h1

/-- The choices of a cycle. -/
def cho (w : Word) (τ : Fin w.letters → Pr n) (q : Cy w.len n) : (Fin w.len → Fin 2) × (Fin w.len → Fin 2) :=
  (fun i => pk (τ (w.up i)) (q.1 i) (q.2 i), fun i => pk (τ (w.down i)) (q.1 (finRotate w.len i)) (q.2 i))

/-- A cycle is determined by its choices and one of its left vertices. -/
theorem rl_det (w : Word) (τ : Fin w.letters → Pr n) {q r : Cy w.len n} (hq : Rl w τ q) (hr : Rl w τ r) (hc : cho w τ q = cho w τ r)
    (s : Fin w.len) (h : q.1 s = r.1 s) : q = r := by
  have cu : ∀ i, pk (τ (w.up i)) (q.1 i) (q.2 i) = pk (τ (w.up i)) (r.1 i) (r.2 i) := congrFun (congrArg Prod.fst hc)
  have cd : ∀ i, pk (τ (w.down i)) (q.1 (finRotate w.len i)) (q.2 i) = pk (τ (w.down i)) (r.1 (finRotate w.len i)) (r.2 i) :=
    congrFun (congrArg Prod.snd hc)
  have sy : ∀ i, q.1 i = r.1 i → q.2 i = r.2 i := fun i e => by
    have a := sel_pk (hq i).1
    have b := sel_pk (hr i).1
    rw [← cu i, ← e] at b
    exact a.symm.trans b
  have step : ∀ j, q.1 ((finRotate w.len)^[j] s) = r.1 ((finRotate w.len)^[j] s) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have a := sel_pk (hq ((finRotate w.len)^[j] s)).2
      have b := sel_pk (hr ((finRotate w.len)^[j] s)).2
      rw [← cd _, ← sy _ ih] at b
      exact (sel _ _).injective (a.trans b.symm)
  have all : ∀ i, q.1 i = r.1 i := by
    intro i
    obtain ⟨j, _, hj⟩ := reach_rot s i
    rw [← hj, step]
  exact Prod.ext (DFunLike.ext _ _ all) (DFunLike.ext _ _ fun i => sy i (all i))

theorem rl_det' (w : Word) (τ : Fin w.letters → Pr n) {q r : Cy w.len n} (hq : Rl w τ q) (hr : Rl w τ r) (hc : cho w τ q = cho w τ r)
    (s : Fin w.len) (h : q.2 s = r.2 s) : q = r := by
  refine rl_det w τ hq hr hc s ?_
  have a := sel_pk (hq s).1
  have b := sel_pk (hr s).1
  have c : pk (τ (w.up s)) (q.1 s) (q.2 s) = pk (τ (w.up s)) (r.1 s) (r.2 s) := congrFun (congrArg Prod.fst hc) s
  rw [← c, ← h] at b
  exact (sel _ _).injective (a.trans b.symm)

/-- The number of the choices. -/
theorem card_cho (l : ℕ) : Fintype.card ((Fin l → Fin 2) × (Fin l → Fin 2)) = 4 ^ l := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]; norm_num

/-! ## Greedy packing -/

/-- The bound on the number of the cycles which meet a given one. -/
def mt (w : Word) : ℕ := 2 * w.len ^ 2 * 4 ^ w.len

/-- The constant of the packing. -/
def lam (w : Word) : ℝ := Real.exp (mt w) - 1

theorem lam_nonneg (w : Word) : 0 ≤ lam w := by
  have := Real.one_le_exp (Nat.cast_nonneg (α := ℝ) (mt w))
  unfold lam; linarith

theorem exp_Yc_le (w : Word) (hm : 0 < w.len) (τ : Fin w.letters → Pr n) :
    Real.exp (Yc w τ) ≤ ∑ S ∈ fams w.len n, if ∀ x ∈ S, Rl w τ x then lam w ^ S.card else 0 := by
  set R := univ.filter fun q : Cy w.len n => Rl w τ q with hR
  have hlam0 := lam_nonneg w
  -- a maximal disjoint family
  set F := (fams w.len n).filter fun S => S ⊆ R with hF
  have hFne : F.Nonempty := ⟨∅, by simp [hF, mem_fams]⟩
  obtain ⟨M, hM, hmax⟩ := F.exists_max_image card hFne
  rw [hF, mem_filter, mem_fams] at hM
  obtain ⟨hMd, hMR⟩ := hM
  have hmeet : ∀ x ∈ R, ∃ y ∈ M, ∃ s i, x.1 s = y.1 i ∨ x.2 s = y.2 i := by
    intro x hx
    by_contra hc
    push Not at hc
    have hxM : x ∉ M := fun h => (hc x h ⟨0, hm⟩ ⟨0, hm⟩).1 rfl
    have h1 : insert x M ∈ F := by
      rw [hF, mem_filter, mem_fams]
      refine ⟨fun a ha b hb hab => ?_, insert_subset hx hMR⟩
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact ⟨fun s i => (hc b hb' s i).1, fun s i => (hc b hb' s i).2⟩
      · rw [hb']; exact ⟨fun s i e => (hc a ha' i s).1 e.symm, fun s i e => (hc a ha' i s).2 e.symm⟩
      · exact hMd a ha' b hb' hab
    have := hmax _ h1
    rw [card_insert_of_notMem hxM] at this
    omega
  have hcount : R.card ≤ M.card * mt w := by
    have hcover : R ⊆ M.biUnion fun y => R.filter fun x => ∃ s i, x.1 s = y.1 i ∨ x.2 s = y.2 i := by
      intro x hx
      obtain ⟨y, hy, h⟩ := hmeet x hx
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hx, h⟩⟩
    refine (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
    have hsub : (R.filter fun x => ∃ s i, x.1 s = y.1 i ∨ x.2 s = y.2 i) ⊆
        ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.1 p.1 = y.1 p.2) ∪
        ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.2 p.1 = y.2 p.2) := by
      intro x hx
      obtain ⟨hxR, s, i, h | h⟩ := mem_filter.1 hx
      · exact mem_union_left _ (mem_biUnion.2 ⟨(s, i), mem_univ _, mem_filter.2 ⟨hxR, h⟩⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨(s, i), mem_univ _, mem_filter.2 ⟨hxR, h⟩⟩)
    have cU : (univ : Finset (Fin w.len × Fin w.len)).card * 4 ^ w.len = w.len ^ 2 * 4 ^ w.len := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, _root_.sq]
    have a1 : ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.1 p.1 = y.1 p.2).card
        ≤ w.len ^ 2 * 4 ^ w.len := by
      refine (card_biUnion_le_card_mul _ _ (4 ^ w.len) fun p _ => ?_).trans cU.le
      rw [← card_cho w.len, ← card_univ]
      refine card_le_card_of_injOn (cho w τ) (fun _ _ => mem_univ _) fun a ha b hb e => ?_
      rw [mem_coe, mem_filter, hR, mem_filter] at ha hb
      exact rl_det w τ ha.1.2 hb.1.2 e p.1 (ha.2.trans hb.2.symm)
    have a2 : ((univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x.2 p.1 = y.2 p.2).card
        ≤ w.len ^ 2 * 4 ^ w.len := by
      refine (card_biUnion_le_card_mul _ _ (4 ^ w.len) fun p _ => ?_).trans cU.le
      rw [← card_cho w.len, ← card_univ]
      refine card_le_card_of_injOn (cho w τ) (fun _ _ => mem_univ _) fun a ha b hb e => ?_
      rw [mem_coe, mem_filter, hR, mem_filter] at ha hb
      exact rl_det' w τ ha.1.2 hb.1.2 e p.1 (ha.2.trans hb.2.symm)
    have := (card_le_card hsub).trans (card_union_le _ _)
    refine this.trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    unfold mt; ring
  have h1 : Real.exp (Yc w τ) ≤ (lam w + 1) ^ M.card := by
    have e : lam w + 1 = Real.exp (mt w) := by unfold lam; ring
    rw [e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : Yc w τ ≤ M.card * mt w := hcount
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

/-! ## The number of the lists which realize a family -/

theorem count_family {C : ℝ} (hC : ∀ S : Finset (Fin n × Fin n),
      (((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card : ℝ) ≤ (C / n) ^ S.card * (hp n).card)
    (w : Word) (hw : 2 ≤ w.len) {S : Finset (Cy w.len n)} (hS : S ∈ fams w.len n) :
    (((Fintype.piFinset fun _ : Fin w.letters => hp n).filter fun τ => ∀ x ∈ S, Rl w τ x).card : ℝ) ≤
      ((hp n).card : ℝ) ^ w.letters * (C / n) ^ (S.card * (2 * w.len)) := by
  have hS' := mem_fams.1 hS
  -- the edges with a given letter
  let e : ∀ c : Fin w.letters, {x // x ∈ S} × ({i : Fin w.len // w.up i = c} ⊕ {i : Fin w.len // w.down i = c}) → Fin n × Fin n :=
    fun c a => Sum.elim (fun i => (a.1.1.1 i.1, a.1.1.2 i.1)) (fun i => (a.1.1.1 (finRotate w.len i.1), a.1.1.2 i.1)) a.2
  have rot : ∀ i : Fin w.len, finRotate w.len i ≠ i := fun i h => back_rot i 1 one_pos (by omega) (by simpa using h)
  have same : ∀ (a b : {x // x ∈ S}) (s i : Fin w.len), a.1.2 s = b.1.2 i → a = b ∧ s = i := by
    intro a b s i h
    have h1 : a.1 = b.1 := by
      by_contra hc
      exact (hS' _ a.2 _ b.2 hc).2 s i h
    refine ⟨Subtype.ext h1, b.1.2.injective ?_⟩
    rw [← h1] at h ⊢
    exact h
  have inj : ∀ c, Function.Injective (e c) := by
    rintro c ⟨a, s | s⟩ ⟨b, i | i⟩ h
    · obtain ⟨h1, h2⟩ := same a b _ _ (congrArg Prod.snd h)
      exact Prod.ext h1 (congrArg Sum.inl (Subtype.ext h2))
    · obtain ⟨h1, h2⟩ := same a b _ _ (congrArg Prod.snd h)
      subst h1
      have := a.1.1.injective (congrArg Prod.fst h : a.1.1 s.1 = a.1.1 (finRotate w.len i.1))
      exact absurd (this.symm.trans h2) (rot i.1)
    · obtain ⟨h1, h2⟩ := same a b _ _ (congrArg Prod.snd h)
      subst h1
      have := a.1.1.injective (congrArg Prod.fst h : a.1.1 (finRotate w.len s.1) = a.1.1 i.1)
      exact absurd (this.trans h2.symm) (rot s.1)
    · obtain ⟨h1, h2⟩ := same a b _ _ (congrArg Prod.snd h)
      exact Prod.ext h1 (congrArg Sum.inr (Subtype.ext h2))
  set nc : Fin w.letters → ℕ := fun c =>
    (univ.filter fun i => w.up i = c).card + (univ.filter fun i => w.down i = c).card with hnc
  have hsum : ∑ c, nc c = 2 * w.len := by
    have a1 := card_eq_sum_card_fiberwise (f := w.up) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    have a2 := card_eq_sum_card_fiberwise (f := w.down) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at a1 a2
    rw [hnc, sum_add_distrib, ← a1, ← a2]; ring
  set E : Fin w.letters → Finset (Fin n × Fin n) := fun c => univ.image (e c) with hE
  have hcard : ∀ c, (E c).card = S.card * nc c := by
    intro c
    rw [hE]; dsimp only
    rw [card_image_of_injective _ (inj c), card_univ]
    simp only [hnc, Fintype.card_prod, Fintype.card_coe, Fintype.card_sum, Fintype.card_subtype]
    rw [filter_univ_mem]
  have hpi : ((Fintype.piFinset fun _ : Fin w.letters => hp n).filter fun τ => ∀ x ∈ S, Rl w τ x) =
      Fintype.piFinset fun c => (hp n).filter fun p => ∀ a ∈ E c, edg p a.1 a.2 := by
    ext τ
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ c
      refine ⟨h1 c, fun a ha => ?_⟩
      obtain ⟨⟨x, i | i⟩, _, rfl⟩ := mem_image.1 ha
      · have := (h2 x.1 x.2 i.1).1; rw [i.2] at this; exact this
      · have := (h2 x.1 x.2 i.1).2; rw [i.2] at this; exact this
    · intro h
      refine ⟨fun c => (h c).1, fun x hx i => ⟨?_, ?_⟩⟩
      · exact (h (w.up i)).2 _ (mem_image_of_mem (e (w.up i)) (mem_univ (⟨x, hx⟩, Sum.inl ⟨i, rfl⟩)))
      · exact (h (w.down i)).2 _ (mem_image_of_mem (e (w.down i)) (mem_univ (⟨x, hx⟩, Sum.inr ⟨i, rfl⟩)))
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ => hC (E c)).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_comm, prod_congr rfl fun c _ => by rw [hcard c], prod_pow_eq_pow_sum, ← mul_sum, hsum]

/-! ## The exponential moment -/

theorem sum_exp_Yc_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ S : Finset (Fin n × Fin n),
      (((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card : ℝ) ≤ (C / n) ^ S.card * (hp n).card)
    (w : Word) (hw : 2 ≤ w.len) (hn : 0 < n) :
    ∑ τ ∈ Fintype.piFinset fun _ : Fin w.letters => hp n, Real.exp (Yc w τ) ≤ ((hp n).card : ℝ) ^ w.letters * Real.exp (lam w * C ^ (2 * w.len)) := by
  have hlam0 := lam_nonneg w
  set y := (C / (n : ℝ)) ^ (2 * w.len) with hy
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 ≤ y := by positivity
  have h1 : ∑ τ ∈ Fintype.piFinset fun _ : Fin w.letters => hp n, Real.exp (Yc w τ) ≤
      ∑ S ∈ fams w.len n, ((hp n).card : ℝ) ^ w.letters * (lam w * y) ^ S.card := by
    refine (sum_le_sum fun τ _ => exp_Yc_le w (by omega) τ).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun S hS => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_pow]
    have h := count_family hC w hw hS
    rw [mul_comm S.card, pow_mul] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hlam0 _)).trans (le_of_eq ?_)
    ring
  set E := Fintype.card (Cy w.len n) with hE
  have h2 : ∑ S ∈ fams w.len n, (lam w * y) ^ S.card ≤ Real.exp (lam w * C ^ (2 * w.len)) := by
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
    have hEy : (E : ℝ) * (lam w * y) ≤ lam w * C ^ (2 * w.len) := by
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

/-! ## Exchangeability -/

theorem avgH_XwH (w : Word) (hl : w.letters ≤ L) :
    avgH n t L (fun F => XwH w F.2) = avgH n t L fun F => (Yc w (fun c => F.2 (Fin.castLE hl c)) : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin w.letters ↪ Fin L) := by
    have : Nonempty (Fin w.letters ↪ Fin L) := ⟨Fin.castLEEmb hl⟩
    exact_mod_cast Fintype.card_pos
  have key : ∀ a : Fin w.letters ↪ Fin L, ∑ F ∈ full n t L, (Yc w (fun c => F.2 (a c)) : ℝ) =
        ∑ F ∈ full n t L, (Yc w (fun c => F.2 (Fin.castLE hl c)) : ℝ) := by
    intro a
    obtain ⟨π, hπ⟩ := Perm.exists_extending_pair (Fin.castLE hl) a (Fin.castLE_injective hl) a.injective
    rw [← sum_full_perm π (fun F => (Yc w (fun c => F.2 (Fin.castLE hl c)) : ℝ))]
    refine sum_congr rfl fun F _ => ?_
    simp only [Function.comp, hπ]
  unfold avgH
  congr 1
  have e : ∀ F : Pre n t L, XwH w F.2 = (∑ a : Fin w.letters ↪ Fin L, (Yc w (fun c => F.2 (a c)) : ℝ)) / Fintype.card (Fin w.letters ↪ Fin L) := by
    intro F
    unfold XwH
    congr 1
    refine sum_congr rfl fun a _ => ?_
    unfold Yc Rl cycH
    congr!
  simp only [e]
  rw [← sum_div, sum_comm]
  simp only [key]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']

theorem stepXwH : StepXwH := by
  intro _ av ca w hw
  unfold ContainAll at ca
  obtain ⟨C, hC0, hC⟩ := ca
  obtain ⟨D, A, hD0, hA1, hq⟩ := qU_bounds av
  set l := w.letters with hl
  set M : ℝ := Real.exp (ek 1 l + ek 0 l + 2 * (l : ℝ) + l * (D * (2 * l + 2) ^ 2)) * Real.exp (lam w * C ^ (2 * w.len)) with hM
  have lam0 := lam_nonneg w
  have hM1 : 0 ≤ Real.log (max M 1) := Real.log_nonneg (le_max_right _ _)
  refine ⟨Real.log (max M 1), ?_⟩
  filter_upwards [LatinSeq.eventually_mul_bsize_le 8, eventually_ge_atTop (A * (2 * l + 2) + 8 * l + 20)] with n h8 hn
  set t := n % 2 with ht
  set L := n / 2 with hL
  have h : t + 2 * L = n := by omega
  have t1 : t ≤ 1 := by omega
  have hlk : l ≤ L - bh n := by unfold bh; omega
  have hlL : l ≤ L := by omega
  have H0 : 0 ≤ Hn n := EntU_nonneg h (Nat.sub_le _ _)
  by_cases ne : (full n t L).Nonempty
  swap
  · have : full n t L = ∅ := not_nonempty_iff_eq_empty.1 ne
    unfold avgH
    rw [this, sum_empty, zero_div]
    exact add_nonneg H0 hM1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have f0 : (0 : ℝ) < (n.factorial : ℝ) ^ t := by positivity
  have hpc : ((hp n).card : ℝ) = Hh n := by rw [Zero.hamCount n (by omega)]; unfold Hh; push_cast; rfl
  have Hp := Hh_pos n
  -- the exponential moment under `Q`
  have hQ0 : ∑ τ : Pre n t l, qU τ * Real.exp (Yc w τ.2) ≤ M := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin l → Pr n) → ℝ, ψ = fun P => if P ∈ Fintype.piFinset fun _ : Fin l => hp n then
          (((n.factorial : ℝ) ^ t)⁻¹ * (Hh n ^ l)⁻¹) * Real.exp (ek 1 l + ek 0 l + 2 * (l : ℝ) + l * (D * (2 * l + 2) ^ 2)) * Real.exp (Yc w P) else 0 :=
      ⟨_, rfl⟩
    have each : ∀ τ : Pre n t l, qU τ * Real.exp (Yc w τ.2) ≤ ψ τ.2 := by
      intro τ
      rw [hψ]
      dsimp only
      by_cases hτ : Adm τ
      · rw [if_pos (Fintype.mem_piFinset.2 hτ.2.1.1)]
        refine mul_le_mul_of_nonneg_right ((hq n t l l (by omega) t1 le_rfl (by omega) τ hτ).2.trans ?_) (Real.exp_pos _).le
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have a1 : ek t l ≤ ek 1 l + ek 0 l + 2 * l := by
          unfold ek
          have t1' : (t : ℝ) ≤ 1 := by exact_mod_cast t1
          have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          have l2 : 0 ≤ (l : ℝ) * l := mul_nonneg l0 l0
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right t1' l0]
        have a2 : (l : ℝ) * (D * (2 * l + 2) ^ 2 / n) ≤ l * (D * (2 * l + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_self (by positivity) n1) (Nat.cast_nonneg _)
        linarith
      · have : qU τ = 0 := by unfold qU; exact if_neg hτ
        rw [this, zero_mul]
        split_ifs <;> positivity
    refine (sum_le_sum fun τ _ => each τ).trans ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, hψ, sum_ite_mem, univ_inter, ← mul_sum]
    have s : ∑ τ ∈ Fintype.piFinset fun _ : Fin l => hp n, Real.exp (Yc w τ) ≤ Hh n ^ l * Real.exp (lam w * C ^ (2 * w.len)) := by
      rw [← hpc]; exact sum_exp_Yc_le hC0 (hC n (by omega)) w hw.1 (by omega)
    push_cast
    calc (n.factorial : ℝ) ^ t * ((((n.factorial : ℝ) ^ t)⁻¹ * (Hh n ^ l)⁻¹) * Real.exp (ek 1 l + ek 0 l + 2 * (l : ℝ) + l * (D * (2 * l + 2) ^ 2)) *
          ∑ τ ∈ Fintype.piFinset fun _ : Fin l => hp n, Real.exp (Yc w τ)) ≤
        (n.factorial : ℝ) ^ t * ((((n.factorial : ℝ) ^ t)⁻¹ * (Hh n ^ l)⁻¹) * Real.exp (ek 1 l + ek 0 l + 2 * (l : ℝ) + l * (D * (2 * l + 2) ^ 2)) *
          (Hh n ^ l * Real.exp (lam w * C ^ (2 * w.len)))) := by gcongr
      _ = M := by rw [hM]; field_simp
  set g : Pre n t (L - bh n) → ℝ := fun τ => Real.exp (Yc w (fun c => τ.2 (Fin.castLE hlk c))) with hg
  have hQ : ∑ τ : Pre n t (L - bh n), qU τ * g τ ≤ max M 1 :=
    (sum_qU_prefix_le (fun τ : Pre n t l => Real.exp (Yc w τ.2)) (fun _ => (Real.exp_pos _).le) hlk).trans (hQ0.trans (le_max_left _ _))
  have hent := EU_log_le h (Nat.sub_le L (bh n)) ne g (fun _ => (Real.exp_pos _).le) (fun _ _ => Real.exp_pos _) hQ
  have e1 : EU L (fun τ : Pre n t (L - bh n) => Real.log (g τ)) = avgH n t L fun F => XwH w F.2 := by
    have key : ∀ (k b L' : ℕ) (hkb : k + b = L') (h' : t + 2 * L' = n) (h1 : l ≤ k) (h2 : l ≤ L'),
        EU L' (fun τ : Pre n t k => (Yc w (fun c => τ.2 (Fin.castLE h1 c)) : ℝ)) =
          avgH n t L' fun F => (Yc w (fun c => F.2 (Fin.castLE h2 c)) : ℝ) := by
      intro k b L' hkb h' h1 h2
      subst hkb
      rw [EU_eq_avgH h']
      unfold avgH
      congr 1
    rw [avgH_XwH w hlL, ← key (L - bh n) (bh n) L (by unfold bh; omega) h hlk hlL]
    simp only [hg, Real.log_exp]
  rw [e1] at hent
  exact hent

end

end HamBip.Cmp
