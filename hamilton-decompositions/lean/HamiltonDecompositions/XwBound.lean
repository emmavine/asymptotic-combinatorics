module

public import HamiltonDecompositions.XwEdges
public import HamiltonDecompositions.Gain
public import HamiltonDecompositions.Consistency

/-!
# Cyclic word counts: `E_U X_w ≤ H + O_w(1)`

Port of `Entropy/Xw.lean` of the project `oneFactorizations`. A colour is a graph, so a realization of a word is
determined by one vertex and one bit per edge. Cyclically adjacent letters may be equal.
-/

@[expose] public section

namespace HamiltonDecompositions.XwB

open Finset Filter
open OneFactorizations (regs Word)
open OneFactorizations.Entropy (fams mem_fams finRotate_reach)
open HamiltonDecompositions.SmallDeg
open TwoFactorizations.SmallDeg (LN card_nbr card_darts card_darts' card_sym_pairs)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

variable {N n m l k : ℕ}

/-! ## Realizations of a word -/

/-- `x` is a cycle whose edges have the colours of `w` in `τ`. -/
def RealW (w : Word) (τ : Fin w.letters → SimpleGraph (Fin N)) (x : Fin w.len ↪ Fin N) : Prop :=
  ∀ t, (τ (w.letter t)).Adj (x t) (x (finRotate w.len t))

def Yw (w : Word) (τ : Fin w.letters → SimpleGraph (Fin N)) : ℕ :=
  (univ.filter fun x : Fin w.len ↪ Fin N => RealW w τ x).card

/-- An enumeration of the two neighbours of a vertex. -/
lemma exists_nb {F : SimpleGraph (Fin N)} (hF : F ∈ hams N) (v : Fin N) :
    ∃ g : Fin 2 → Fin N, ∀ u, F.Adj v u → ∃ i, g i = u := by
  have h := card_nbr (hams_sub hF) v
  obtain ⟨a, b, -, hab⟩ := card_eq_two.1 h
  refine ⟨![a, b], fun u hu => ?_⟩
  have : u ∈ univ.filter fun w => F.Adj v w := by simp [hu]
  rw [hab, mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- At most `2^m` realizations with a given vertex at a given place. -/
lemma card_through (w : Word) (hm : 0 < w.len) {τ : Fin w.letters → SimpleGraph (Fin N)}
    (hτ : ∀ c, τ c ∈ hams N) (s : Fin w.len) (v : Fin N) :
    (univ.filter fun x : Fin w.len ↪ Fin N => RealW w τ x ∧ x s = v).card ≤ 2 ^ w.len := by
  choose g hg using fun c v => exists_nb (hτ c) v
  have hb : ∀ x : Fin w.len ↪ Fin N, ∃ β : Fin w.len → Fin 2, RealW w τ x →
      ∀ t, g (w.letter t) (x t) (β t) = x (finRotate w.len t) := by
    intro x
    by_cases hx : RealW w τ x
    · choose β hβ using fun t => hg (w.letter t) (x t) _ (hx t)
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose β hβ using hb
  have h1 : (univ : Finset (Fin w.len → Fin 2)).card = 2 ^ w.len := by simp
  rw [← h1]
  refine card_le_card_of_injOn β (fun _ _ => mem_univ _) fun x hx y hy hxy => ?_
  obtain ⟨hx1, hx2⟩ := (mem_filter.1 hx).2
  obtain ⟨hy1, hy2⟩ := (mem_filter.1 hy).2
  have step : ∀ j, x ((finRotate w.len)^[j] s) = y ((finRotate w.len)^[j] s) := by
    intro j
    induction j with
    | zero => simpa using hx2.trans hy2.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← hβ x hx1, ← hβ y hy1, ih, hxy]
  ext t
  obtain ⟨j, hj⟩ := finRotate_reach hm s t
  rw [← hj, step]

/-- The number of realizations which meet a given one. -/
def Dw (w : Word) : ℝ := (w.len : ℝ) ^ 2 * 2 ^ w.len

/-- Greedy packing and the exponential of the count. -/
theorem exp_Yw_le (w : Word) (hm : 0 < w.len) {τ : Fin w.letters → SimpleGraph (Fin N)}
    (hτ : ∀ c, τ c ∈ hams N) :
    Real.exp (Yw w τ) ≤
      ∑ S ∈ fams w.len N, if ∀ x ∈ S, RealW w τ x then (Real.exp (Dw w) - 1) ^ S.card else 0 := by
  set R := univ.filter fun x : Fin w.len ↪ Fin N => RealW w τ x with hR
  set lam := Real.exp (Dw w) - 1 with hlam
  have hlam0 : 0 ≤ lam := by
    have := Real.one_le_exp (show 0 ≤ Dw w by unfold Dw; positivity)
    linarith
  -- a maximal disjoint family
  set F := (fams w.len N).filter fun S => S ⊆ R with hF
  have hFne : F.Nonempty := ⟨∅, by simp [hF, mem_fams]⟩
  obtain ⟨M, hM, hmax⟩ := F.exists_max_image card hFne
  rw [hF, mem_filter, mem_fams] at hM
  obtain ⟨hMd, hMR⟩ := hM
  have hmeet : ∀ x ∈ R, ∃ y ∈ M, ∃ s t, x s = y t := by
    intro x hx
    by_contra hc
    push Not at hc
    have hxM : x ∉ M := fun h => hc x h ⟨0, hm⟩ ⟨0, hm⟩ rfl
    have h1 : insert x M ∈ F := by
      rw [hF, mem_filter, mem_fams]
      refine ⟨fun a ha b hb hab => ?_, insert_subset hx hMR⟩
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact fun s t => hc b hb' s t
      · rw [hb']; exact fun s t e => hc a ha' t s e.symm
      · exact hMd a ha' b hb' hab
    have := hmax _ h1
    rw [card_insert_of_notMem hxM] at this
    omega
  have hcount : R.card ≤ M.card * (w.len ^ 2 * 2 ^ w.len) := by
    have hcover : R ⊆ M.biUnion fun y => R.filter fun x => ∃ s t, x s = y t := by
      intro x hx
      obtain ⟨y, hy, h⟩ := hmeet x hx
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hx, h⟩⟩
    refine (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
    have hsub : (R.filter fun x => ∃ s t, x s = y t) ⊆
        (univ : Finset (Fin w.len × Fin w.len)).biUnion fun p => R.filter fun x => x p.1 = y p.2 := by
      intro x hx
      obtain ⟨hxR, s, t, h⟩ := mem_filter.1 hx
      exact mem_biUnion.2 ⟨(s, t), mem_univ _, mem_filter.2 ⟨hxR, h⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (2 ^ w.len) fun p _ => ?_).trans
      (le_of_eq ?_))
    · rw [hR, filter_filter]
      exact card_through w hm hτ p.1 (y p.2)
    · rw [card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have h1 : Real.exp (Yw w τ) ≤ (lam + 1) ^ M.card := by
    have e : lam + 1 = Real.exp (Dw w) := by rw [hlam]; ring
    rw [e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : Yw w τ ≤ M.card * (w.len ^ 2 * 2 ^ w.len) := hcount
    unfold Dw
    exact_mod_cast this
  refine h1.trans ?_
  have h2 : (lam + 1) ^ M.card = ∑ S ∈ M.powerset, lam ^ S.card := by
    have := sum_pow_mul_eq_add_pow lam 1 M
    simpa using this.symm
  have h3 : ∀ S ∈ M.powerset, lam ^ S.card = if ∀ x ∈ S, RealW w τ x then lam ^ S.card else 0 := by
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

/-! ## The number of uniform colourings realizing a family -/

lemma finRotate_ne {m : ℕ} (hm : 2 ≤ m) (t : Fin m) : finRotate m t ≠ t := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  intro h
  rw [finRotate_apply] at h
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split_ifs at this with h1
  · rw [h1] at this; simp at this; omega
  · omega

lemma finRotate_two_ne {m : ℕ} (hm : 3 ≤ m) (t : Fin m) : finRotate m (finRotate m t) ≠ t := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  intro h
  rw [finRotate_apply, finRotate_apply] at h
  have h2 := congrArg Fin.val h
  have ht := t.isLt
  rw [Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m' + 1), Nat.mod_add_mod] at h2
  rcases lt_or_ge (t.val + 1 + 1) (m' + 1) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h2; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h2; omega

theorem count_family (w : Word) (hw : 3 ≤ w.len) {S : Finset (Fin w.len ↪ Fin N)}
    (hS : S ∈ fams w.len N) (hN : 16 ≤ N) :
    (((Fintype.piFinset fun _ : Fin w.letters => hams N).filter fun τ => ∀ x ∈ S, RealW w τ x).card : ℝ) ≤
      ((hams N).card : ℝ) ^ w.letters * (Ac / N) ^ (S.card * w.len) := by
  set A := (hams N).card with hA
  set cnt : Fin w.letters → Finset (SimpleGraph (Fin N)) := fun c =>
    (hams N).filter fun F => ∀ x ∈ S, ∀ t, w.letter t = c → F.Adj (x t) (x (finRotate w.len t)) with hcnt
  have hpi : ((Fintype.piFinset fun _ : Fin w.letters => hams N).filter fun τ => ∀ x ∈ S, RealW w τ x)
      = Fintype.piFinset cnt := by
    ext τ
    simp only [mem_filter, Fintype.mem_piFinset, hcnt]
    constructor
    · rintro ⟨h1, h2⟩ c
      refine ⟨h1 c, fun x hx t ht => ?_⟩
      rw [← ht]; exact h2 x hx t
    · intro h
      exact ⟨fun c => (h c).1, fun x hx t => (h _).2 x hx t rfl⟩
  have hS' := mem_fams.1 hS
  set nc : Fin w.letters → ℕ := fun c => (univ.filter fun t => w.letter t = c).card with hnc
  have hsum : ∑ c, nc c = w.len := by
    have := card_eq_sum_card_fiberwise (f := w.letter) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at this
    exact this.symm
  have hone : ∀ c, ((cnt c).card : ℝ) ≤ A * (Ac / N) ^ (S.card * nc c) := by
    intro c
    set I := S ×ˢ (univ.filter fun t => w.letter t = c) with hI
    have same : ∀ x ∈ S, ∀ y ∈ S, ∀ s t : Fin w.len, x s = y t → x = y ∧ s = t := by
      intro x hx y hy s t h
      have h1 : x = y := by
        by_contra hc
        exact hS' _ hx _ hy hc s t h
      subst h1
      exact ⟨rfl, x.injective h⟩
    set ed : (Fin w.len ↪ Fin N) × Fin w.len → Sym2 (Fin N) :=
      fun p => s(p.1 p.2, p.1 (finRotate w.len p.2)) with hed
    have hinj : Set.InjOn ed I := by
      rintro ⟨x, s⟩ hx ⟨y, t⟩ hy h
      have hx' := (mem_product.1 hx).1
      have hy' := (mem_product.1 hy).1
      dsimp only at hx' hy'
      simp only [hed, Sym2.eq_iff] at h
      rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · obtain ⟨a1, a2⟩ := same x hx' y hy' _ _ h1
        exact Prod.ext a1 a2
      · obtain ⟨a1, a2⟩ := same x hx' y hy' _ _ h1
        obtain ⟨-, a3⟩ := same x hx' y hy' _ _ h2
        rw [a2] at a3
        exact absurd a3 (finRotate_two_ne hw t)
    set E := I.image ed with hE
    have hEc : E.card = S.card * nc c := by
      rw [hE, card_image_of_injOn hinj, hI, card_product]
    have hEN : E.card ≤ N := by
      rw [hE, card_image_of_injOn hinj]
      have := card_le_card_of_injOn (s := I) (t := (univ : Finset (Fin N))) (fun p => p.1 p.2)
        (fun _ _ => mem_univ _) (by
          rintro ⟨x, s⟩ hx ⟨y, t⟩ hy h
          obtain ⟨a1, a2⟩ := same x (mem_product.1 hx).1 y (mem_product.1 hy).1 _ _ h
          exact Prod.ext a1 a2)
      rwa [card_univ, Fintype.card_fin] at this
    have hd : ∀ e ∈ E, ¬e.IsDiag := by
      intro e he
      obtain ⟨⟨x, t⟩, -, rfl⟩ := mem_image.1 he
      intro h
      have h' : x t = x (finRotate w.len t) := h
      exact finRotate_ne (by omega) t (x.injective h').symm
    have hsub : cnt c ⊆ X ∅ E := by
      intro F hF
      obtain ⟨h1, h2⟩ := mem_filter.1 hF
      rw [mem_X]
      refine ⟨h1, by simp, fun e he => ?_⟩
      obtain ⟨⟨x, t⟩, hp, rfl⟩ := mem_image.1 he
      exact h2 x (mem_product.1 hp).1 t (mem_filter.1 (mem_product.1 hp).2).2
    rw [← hEc]
    exact (Nat.cast_le.2 (card_le_card hsub)).trans (contain_le hd hN hEN)
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ => hone c).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← mul_sum, hsum]

/-! ## The exponential moment -/

theorem sum_exp_Yw_le (w : Word) (hw : 3 ≤ w.len) (hN : 16 ≤ N) :
    ∑ τ ∈ Fintype.piFinset fun _ : Fin w.letters => hams N, Real.exp (Yw w τ) ≤
      ((hams N).card : ℝ) ^ w.letters * Real.exp ((Real.exp (Dw w) - 1) * Ac ^ w.len) := by
  set lam := Real.exp (Dw w) - 1 with hlam
  have hlam0 : 0 ≤ lam := by
    have := Real.one_le_exp (show 0 ≤ Dw w by unfold Dw; positivity)
    linarith
  have hm : 0 < w.len := by omega
  set P := Fintype.piFinset fun _ : Fin w.letters => hams N with hP
  set A := ((hams N).card : ℝ) with hA
  have hAc := Ac_pos
  set y := (Ac / (N : ℝ)) ^ w.len with hy
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy0 : 0 ≤ y := by positivity
  have h1 : ∑ τ ∈ P, Real.exp (Yw w τ) ≤ ∑ S ∈ fams w.len N, A ^ w.letters * (lam * y) ^ S.card := by
    refine (sum_le_sum fun τ hτ => exp_Yw_le w hm (Fintype.mem_piFinset.1 hτ)).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun S hS => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_pow]
    have h := count_family w hw hS hN
    rw [mul_comm S.card, pow_mul] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hlam0 _)).trans (le_of_eq ?_)
    ring
  set E := Fintype.card (Fin w.len ↪ Fin N) with hE
  have h2 : ∑ S ∈ fams w.len N, (lam * y) ^ S.card ≤ Real.exp (lam * Ac ^ w.len) := by
    have hly : 0 ≤ lam * y := mul_nonneg hlam0 hy0
    have hall : ∑ S ∈ fams w.len N, (lam * y) ^ S.card ≤
        ∑ r ∈ range (E + 1), (E.choose r : ℝ) * (lam * y) ^ r := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ (fams w.len N))
        fun S _ _ => pow_nonneg hly _).trans_eq ?_
      rw [← powerset_univ, sum_powerset_apply_card (fun r => (lam * y) ^ r), card_univ]
      simp [hE]
    have hEN : (E : ℝ) ≤ (N : ℝ) ^ w.len := by
      have : E ≤ N ^ w.len := by
        rw [hE, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact Nat.descFactorial_le_pow _ _
      exact_mod_cast this
    have hEy : (E : ℝ) * (lam * y) ≤ lam * Ac ^ w.len := by
      refine (mul_le_mul_of_nonneg_right hEN hly).trans (le_of_eq ?_)
      have hNm : (N : ℝ) ^ w.len ≠ 0 := pow_ne_zero _ hN0.ne'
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

/-- The loss of one step of the sequential law. -/
def Cq (s : ℕ) : ℝ := Real.exp (2 * s + 61 * (2 * s + 1) ^ 2)

/-- The bound on `E_Q exp Y`. -/
def Mw (w : Word) : ℝ := Cq w.letters ^ w.letters * Real.exp ((Real.exp (Dw w) - 1) * Ac ^ w.len)

/-- The number of Hamilton cycles available for the first `s` colours. -/
lemma Z_pre_lower {s : ℕ} {τ : Fin s → SimpleGraph (Fin N)} (hτ : IsPartial τ) (hN : 100 * (2 * s + 1) ≤ N)
    (t : Fin s) : ((hams N).card : ℝ) ≤ Cq s * Z (rem (pre τ t)) := by
  have h := (reg_avoid t.isLt.le hN (union_mem_regs (isPartial_pre hτ t).two)).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have her : er N s ≤ 61 * (2 * s + 1) ^ 2 := div_le_self (by positivity) hN1
  have hts : (t : ℝ) ≤ s := by exact_mod_cast t.isLt.le
  have h0 : (0 : ℝ) ≤ Z (rem (pre τ t)) := Nat.cast_nonneg _
  have e : ((hams N).card : ℝ) = Real.exp (2 * (t : ℕ) + er N s) *
      (Real.exp (-(2 * ((t : ℕ) : ℝ)) - er N s) * (hams N).card) := by
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right ?_ h0)
  exact Real.exp_le_exp.2 (by linarith)

theorem sum_qW_exp_le (w : Word) (hw : 3 ≤ w.len) (hN : 100 * (2 * w.letters + 1) ≤ 2 * n + 1) :
    ∑ τ : Fin w.letters → SimpleGraph (Fin (2 * n + 1)), qW τ * Real.exp (Yw w τ) ≤ Mw w := by
  set A := ((hams (2 * n + 1)).card : ℝ) with hA
  have hA0 : 0 < A := card_twoFactors_pos (by omega)
  have hC : 0 < Cq w.letters := Real.exp_pos _
  set P := Fintype.piFinset fun _ : Fin w.letters => hams (2 * n + 1) with hP
  have hq : ∀ τ : Fin w.letters → SimpleGraph (Fin (2 * n + 1)), qW τ * Real.exp (Yw w τ) ≤
        if τ ∈ P then (Cq w.letters / A) ^ w.letters * Real.exp (Yw w τ) else 0 := by
    intro τ
    by_cases hτ : IsPartial τ
    · have hm : τ ∈ P := Fintype.mem_piFinset.2 hτ.1
      rw [if_pos hm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have e2 : (Cq w.letters / A) ^ w.letters = ∏ _t : Fin w.letters, Cq w.letters / A := by
        rw [prod_const, card_univ, Fintype.card_fin]
      rw [qW_eq hτ, e2]
      refine prod_le_prod₀ (fun t _ => inv_nonneg.2 (Nat.cast_nonneg _)) fun t _ => ?_
      have hZ : (0 : ℝ) < Z (rem (pre τ t)) := by exact_mod_cast Z_pre_pos hτ t
      have h := Z_pre_lower hτ hN t
      rw [← hA] at h
      rw [inv_eq_one_div, div_le_div_iff₀ hZ hA0]
      linarith
    · rw [qW_eq_zero hτ, zero_mul]
      split
      · exact mul_nonneg (pow_nonneg (div_pos hC hA0).le _) (Real.exp_pos _).le
      · exact le_rfl
  refine (sum_le_sum fun τ _ => hq τ).trans ?_
  rw [sum_ite_mem, univ_inter, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_Yw_le w hw (by omega))
    (pow_nonneg (div_pos hC hA0).le _)).trans (le_of_eq ?_)
  unfold Mw
  rw [← hA, div_pow]
  have : A ^ w.letters ≠ 0 := pow_ne_zero _ hA0.ne'
  field_simp

/-! ## Exchangeability -/

theorem avgF_Xw (w : Word) {L : ℕ} (hl : w.letters ≤ L) :
    avgF N L (Xw w) = avgF N L fun F => (Yw w (fun c => F (Fin.castLE hl c)) : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin w.letters ↪ Fin L) := by
    have : Nonempty (Fin w.letters ↪ Fin L) := ⟨Fin.castLEEmb hl⟩
    exact_mod_cast Fintype.card_pos
  have key : ∀ a : Fin w.letters ↪ Fin L,
      ∑ F ∈ facts N L, (Yw w (fun c => F (a c)) : ℝ) =
        ∑ F ∈ facts N L, (Yw w (fun c => F (Fin.castLE hl c)) : ℝ) := by
    intro a
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hl) a (Fin.castLE_injective hl) a.injective
    rw [← sum_facts_perm π (fun F => (Yw w (fun c => F (Fin.castLE hl c)) : ℝ))]
    refine sum_congr rfl fun F _ => ?_
    simp only [Function.comp, hπ]
  unfold avgF
  congr 1
  have e : ∀ F : Fin L → SimpleGraph (Fin N), Xw w F =
      (∑ a : Fin w.letters ↪ Fin L, (Yw w (fun c => F (a c)) : ℝ)) / Fintype.card (Fin w.letters ↪ Fin L) := by
    intro F
    unfold Xw
    congr 1
    refine sum_congr rfl fun a _ => ?_
    unfold Yw RealW
    congr!
  simp only [e]
  rw [← sum_div, sum_comm]
  simp only [key]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']

theorem xwBound : XwBound := by
  intro w hw
  refine ⟨Real.log (Mw w), ?_⟩
  filter_upwards [mul_bsize_le 2, eventually_ge_atTop (100 * (2 * w.letters + 1)), tendsto_bsize.eventually_ge_atTop
    w.letters] with n hb hn hl
  set b := bsize n with hbdef
  set k := n - b with hk
  have hkm : k + b = n := by omega
  have hlk : w.letters ≤ k := by omega
  have hlL : w.letters ≤ n := by omega
  set g : (Fin k → SimpleGraph (Fin (2 * n + 1))) → ℝ := fun σ =>
    Real.exp (Yw w (fun c => σ (Fin.castLE hlk c))) with hg
  have hQ : ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), qW σ * g σ ≤ Mw w := by
    refine le_trans ?_ (sum_qW_exp_le (n := n) w hw.1 (by omega))
    exact sum_qW_prefix_le (N := 2 * n + 1) (l := w.letters) (k := k)
      (fun τ => Real.exp (Yw w τ)) (fun _ => (Real.exp_pos _).le) hlk
  have hent := Epre_log_le hkm g (fun _ => (Real.exp_pos _).le) (fun _ _ => Real.exp_pos _) hQ
  have e1 : Epre n k (fun σ => Real.log (g σ)) = avgF (2 * n + 1) n (Xw w) := by
    have hlL' : w.letters ≤ k + b := by omega
    have e2 : avgF (2 * n + 1) (k + b) (Xw w) = avgF (2 * n + 1) n (Xw w) := by rw [hkm]
    rw [Epre_eq_avgF hkm, ← e2, avgF_Xw w hlL']
    unfold avgF
    congr 1
    refine sum_congr rfl fun F _ => ?_
    simp only [hg, Real.log_exp]
    have : (fun c => (F ∘ Fin.castAdd b) (Fin.castLE hlk c)) = fun c => F (Fin.castLE hlL' c) := by
      funext c
      exact congrArg F (Fin.ext (by simp))
    rw [this]
  rw [e1] at hent
  exact hent

end

end HamiltonDecompositions.XwB

namespace HamiltonDecompositions

/-- **Cyclic word counts**: the step `StepXw`, proved. -/
theorem stepXw : StepXw := XwB.xwBound

end HamiltonDecompositions
