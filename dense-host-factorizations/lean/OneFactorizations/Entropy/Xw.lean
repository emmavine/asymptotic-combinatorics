module

public import OneFactorizations.Entropy.Inequality
public import OneFactorizations.Entropy.Switching

@[expose] public section

/-!
# Cyclic word counts: `E_* X_w ≤ K + O_w(1)`
-/

namespace OneFactorizations.Entropy

open Finset Filter Equiv OneFactorizations
open scoped Classical Topology Nat

noncomputable section

variable {N n m l k : ℕ}

/-! ## A product bound -/

theorem prod_sub_lower {n e : ℕ} (he : e ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ e ≤ ∏ j ∈ range e, ((n : ℝ) - j) := by
  rcases Nat.eq_zero_or_pos e with h | h
  · simp [h]
  have he' : (0 : ℝ) < e := by exact_mod_cast h
  have hen : (e : ℝ) ≤ n := by exact_mod_cast he
  have hfac : ∏ j ∈ range e, ((e : ℝ) - j) = e.factorial := by
    have : ∀ j ∈ range e, ((e : ℝ) - j) = ((e - j : ℕ) : ℝ) := fun j hj => by
      rw [Nat.cast_sub (mem_range.1 hj).le]
    rw [prod_congr rfl this, ← Nat.cast_prod]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have h1 : ∏ j ∈ range e, ((n : ℝ) / e * ((e : ℝ) - j)) ≤ ∏ j ∈ range e, ((n : ℝ) - j) := by
    refine prod_le_prod₀ (fun j hj => ?_) (fun j _ => ?_)
    · have : (j : ℝ) ≤ e := by exact_mod_cast (mem_range.1 hj).le
      exact mul_nonneg (by positivity) (by linarith)
    · have hx : (1 : ℝ) ≤ n / e := by rw [le_div_iff₀ he']; linarith
      have e1 : (n : ℝ) / e * ((e : ℝ) - j) = n - (n / e) * j := by
        have := he'.ne'
        field_simp
      rw [e1]
      have := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) j)
      linarith
  rw [prod_mul_distrib, prod_const, card_range, hfac] at h1
  refine le_trans ?_ h1
  have h2 := Real.pow_div_factorial_le_exp (e : ℝ) he'.le e
  have h3 : Real.exp (e : ℝ) = Real.exp 1 ^ e := by
    rw [← Real.exp_nat_mul, mul_one]
  have hf : (0 : ℝ) < e.factorial := by exact_mod_cast Nat.factorial_pos e
  rw [h3, div_le_iff₀ hf] at h2
  rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) e)
  nlinarith [this]

theorem prod_odd_lower {n e : ℕ} (he : e ≤ n) :
    (((2 * n : ℕ) : ℝ) / (2 * Real.exp 1)) ^ e ≤
      ∏ j ∈ range e, ((2 * n - (2 * j + 1) : ℕ) : ℝ) := by
  have e1 : ((2 * n : ℕ) : ℝ) / (2 * Real.exp 1) = (n : ℝ) / Real.exp 1 := by
    push_cast; field_simp
  rw [e1]
  refine (prod_sub_lower he).trans (prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_))
  · have : (j : ℝ) ≤ n := by exact_mod_cast ((mem_range.1 hj).le.trans he)
    linarith
  · have hj' := mem_range.1 hj
    have : n - j ≤ 2 * n - (2 * j + 1) := by omega
    rw [← Nat.cast_sub (by omega : j ≤ n)]
    exact_mod_cast this

/-! ## Realizations of a word -/

/-- `x` is a cycle whose edges have the colours of `w` in `τ`. -/
def Real' (w : Word) (τ : Fin w.letters → Perm (Fin N)) (x : Fin w.len ↪ Fin N) : Prop :=
  ∀ t, τ (w.letter t) (x t) = x (finRotate w.len t)

def Yc (w : Word) (τ : Fin w.letters → Perm (Fin N)) : ℕ :=
  (univ.filter fun x : Fin w.len ↪ Fin N => Real' w τ x).card

/-- Two cycles with no common vertex. -/
def Dj (x y : Fin m ↪ Fin N) : Prop := ∀ s t, x s ≠ y t

/-- The families of pairwise vertex-disjoint cycles. -/
def fams (m N : ℕ) : Finset (Finset (Fin m ↪ Fin N)) :=
  univ.filter fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dj x y

theorem mem_fams {S : Finset (Fin m ↪ Fin N)} :
    S ∈ fams m N ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dj x y := by simp [fams]

theorem finRotate_reach (hm : 0 < m) (s t : Fin m) : ∃ j, (finRotate m)^[j] s = t := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h : ∀ j : ℕ, ((finRotate (m' + 1))^[j] s).val = (s.val + j) % (m' + 1) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt s.isLt]
    | succ j ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one',
        ← Nat.add_mod, add_assoc]
  refine ⟨m' + 1 - s.val + t.val, Fin.ext ?_⟩
  have hs := s.isLt
  rw [h, show s.val + (m' + 1 - s.val + t.val) = t.val + (m' + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

theorem real_determined (w : Word) (hm : 0 < w.len) (τ : Fin w.letters → Perm (Fin N))
    {x y : Fin w.len ↪ Fin N} (hx : Real' w τ x) (hy : Real' w τ y) (s : Fin w.len)
    (h : x s = y s) : x = y := by
  have step : ∀ j, x ((finRotate w.len)^[j] s) = y ((finRotate w.len)^[j] s) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih => rw [Function.iterate_succ_apply', ← hx, ← hy, ih]
  ext t
  obtain ⟨j, hj⟩ := finRotate_reach hm s t
  rw [← hj, step]

/-- Greedy packing and the exponential of the count. -/
theorem exp_Yc_le (w : Word) (hm : 0 < w.len) (τ : Fin w.letters → Perm (Fin N)) :
    Real.exp (Yc w τ) ≤
      ∑ S ∈ fams w.len N, if ∀ x ∈ S, Real' w τ x
        then (Real.exp ((w.len : ℝ) ^ 2) - 1) ^ S.card else 0 := by
  set R := univ.filter fun x : Fin w.len ↪ Fin N => Real' w τ x with hR
  set lam := Real.exp ((w.len : ℝ) ^ 2) - 1 with hlam
  have hlam0 : 0 ≤ lam := by
    have := Real.one_le_exp (sq_nonneg (w.len : ℝ))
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
  have hcount : R.card ≤ M.card * w.len ^ 2 := by
    have hcover : R ⊆ M.biUnion fun y => R.filter fun x => ∃ s t, x s = y t := by
      intro x hx
      obtain ⟨y, hy, h⟩ := hmeet x hx
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hx, h⟩⟩
    refine (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
    have hsub : (R.filter fun x => ∃ s t, x s = y t) ⊆
        (univ : Finset (Fin w.len × Fin w.len)).biUnion
          fun p => R.filter fun x => x p.1 = y p.2 := by
      intro x hx
      obtain ⟨hxR, s, t, h⟩ := mem_filter.1 hx
      exact mem_biUnion.2 ⟨(s, t), mem_univ _, mem_filter.2 ⟨hxR, h⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 1 fun p _ => ?_).trans
      (le_of_eq ?_))
    · refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter, hR, mem_filter] at ha hb
      exact real_determined w hm τ ha.1.2 hb.1.2 p.1 (ha.2.trans hb.2.symm)
    · rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_one, sq]
  have h1 : Real.exp (Yc w τ) ≤ (lam + 1) ^ M.card := by
    have e : lam + 1 = Real.exp ((w.len : ℝ) ^ 2) := by rw [hlam]; ring
    rw [e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : Yc w τ ≤ M.card * w.len ^ 2 := hcount
    exact_mod_cast this
  refine h1.trans ?_
  have h2 : (lam + 1) ^ M.card = ∑ S ∈ M.powerset, lam ^ S.card := by
    have := sum_pow_mul_eq_add_pow lam 1 M
    simpa using this.symm
  have h3 : ∀ S ∈ M.powerset, lam ^ S.card =
      if ∀ x ∈ S, Real' w τ x then lam ^ S.card else 0 := by
    intro S hS
    rw [ite_eq_left]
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

theorem count_family (w : Word) (hw : w.Admissible) {S : Finset (Fin w.len ↪ Fin (2 * n))}
    (hS : S ∈ fams w.len (2 * n)) (hn : 0 < n) :
    (((Fintype.piFinset fun _ : Fin w.letters => matchings (2 * n)).filter
        fun τ => ∀ x ∈ S, Real' w τ x).card : ℝ) ≤
      ((matchings (2 * n)).card : ℝ) ^ w.letters *
        (2 * Real.exp 1 / ((2 * n : ℕ) : ℝ)) ^ (S.card * w.len) := by
  set A := (matchings (2 * n)).card with hA
  set cnt : Fin w.letters → Finset (Perm (Fin (2 * n))) := fun c =>
    (matchings (2 * n)).filter fun σ =>
      ∀ x ∈ S, ∀ t, w.letter t = c → σ (x t) = x (finRotate w.len t) with hcnt
  have hpi : ((Fintype.piFinset fun _ : Fin w.letters => matchings (2 * n)).filter
      fun τ => ∀ x ∈ S, Real' w τ x) = Fintype.piFinset cnt := by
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
    have := card_eq_sum_card_fiberwise (f := w.letter) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at this
    exact this.symm
  have hone : ∀ c, ((cnt c).card : ℝ) ≤
      A * (2 * Real.exp 1 / ((2 * n : ℕ) : ℝ)) ^ (S.card * nc c) := by
    intro c
    set I := ↥S × {t : Fin w.len // w.letter t = c} with hI
    set p : I → Fin (2 * n) := fun a => a.1.1 a.2.1 with hp
    set q : I → Fin (2 * n) := fun a => a.1.1 (finRotate w.len a.2.1) with hq
    have same : ∀ (a b : I) (s t : Fin w.len), a.1.1 s = b.1.1 t → a.1 = b.1 ∧ s = t := by
      intro a b s t h
      have h1 : a.1.1 = b.1.1 := by
        by_contra hc
        exact hS' _ a.1.2 _ b.1.2 hc s t h
      refine ⟨Subtype.ext h1, b.1.1.injective ?_⟩
      rw [← h1] at h ⊢
      exact h
    have hinj : Function.Injective (Sum.elim p q) := by
      rintro (a | a) (b | b) h
      · obtain ⟨h1, h2⟩ := same a b _ _ h
        exact congrArg Sum.inl (Prod.ext h1 (Subtype.ext h2))
      · obtain ⟨_, h2⟩ := same a b _ _ h
        refine absurd ?_ (hw.2.1 b.2.1)
        rw [← h2, a.2.2, b.2.2]
      · obtain ⟨_, h2⟩ := same a b _ _ h
        refine absurd ?_ (hw.2.1 a.2.1)
        rw [h2, a.2.2, b.2.2]
      · obtain ⟨h1, h2⟩ := same a b _ _ h
        exact congrArg Sum.inr (Prod.ext h1 (Subtype.ext ((finRotate w.len).injective h2)))
    have hcard : (univ : Finset I).card = S.card * nc c := by
      have h : Fintype.card I = S.card * nc c := by
        simp only [hI, hnc, Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype]
        congr 2
        rw [filter_univ_mem]
      rw [card_univ]; exact h
    have hpm : cnt c = pm p q univ := by
      refine filter_congr fun σ _ => ?_
      constructor
      · intro h a _
        exact h _ a.1.2 _ a.2.2
      · intro h x hx t ht
        exact h (⟨x, hx⟩, ⟨t, ht⟩) (mem_univ _)
    have hb := pm_bound p q hinj univ
    rw [hcard, ← hpm] at hb
    have hle : S.card * nc c ≤ n := by
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_sum, Fintype.card_fin, ← card_univ, hcard] at this
      omega
    have hbR : ((cnt c).card : ℝ) * ∏ j ∈ range (S.card * nc c),
        ((2 * n - (2 * j + 1) : ℕ) : ℝ) ≤ A := by
      exact_mod_cast hb
    have hlow := prod_odd_lower (n := n) (e := S.card * nc c) hle
    have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have hx : (0 : ℝ) < ((2 * n : ℕ) : ℝ) / (2 * Real.exp 1) := div_pos hN (by positivity)
    have h3 := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (cnt c).card)).trans hbR
    rw [← le_div_iff₀ (pow_pos hx _)] at h3
    refine h3.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, ← inv_pow, inv_div]
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ => hone c).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← mul_sum,
    hsum]

/-! ## The exponential moment -/

theorem sum_exp_Yc_le (w : Word) (hw : w.Admissible) (hn : 0 < n) :
    ∑ τ ∈ Fintype.piFinset fun _ : Fin w.letters => matchings (2 * n),
        Real.exp (Yc w τ) ≤
      ((matchings (2 * n)).card : ℝ) ^ w.letters *
        Real.exp ((Real.exp ((w.len : ℝ) ^ 2) - 1) * (2 * Real.exp 1) ^ w.len) := by
  set lam := Real.exp ((w.len : ℝ) ^ 2) - 1 with hlam
  have hlam0 : 0 ≤ lam := by
    have := Real.one_le_exp (sq_nonneg (w.len : ℝ))
    linarith
  have hm : 0 < w.len := by have := hw.1; omega
  set P := Fintype.piFinset fun _ : Fin w.letters => matchings (2 * n) with hP
  set A := ((matchings (2 * n)).card : ℝ) with hA
  set y := (2 * Real.exp 1 / ((2 * n : ℕ) : ℝ)) ^ w.len with hy
  have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hy0 : 0 ≤ y := by positivity
  have h1 : ∑ τ ∈ P, Real.exp (Yc w τ) ≤
      ∑ S ∈ fams w.len (2 * n), A ^ w.letters * (lam * y) ^ S.card := by
    refine (sum_le_sum fun τ _ => exp_Yc_le w hm τ).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun S hS => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_pow]
    have h := count_family w hw hS hn
    rw [mul_comm S.card, pow_mul] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hlam0 _)).trans (le_of_eq ?_)
    ring
  set E := Fintype.card (Fin w.len ↪ Fin (2 * n)) with hE
  have h2 : ∑ S ∈ fams w.len (2 * n), (lam * y) ^ S.card ≤
      Real.exp (lam * (2 * Real.exp 1) ^ w.len) := by
    have hly : 0 ≤ lam * y := mul_nonneg hlam0 hy0
    have hall : ∑ S ∈ fams w.len (2 * n), (lam * y) ^ S.card ≤
        ∑ r ∈ range (E + 1), (E.choose r : ℝ) * (lam * y) ^ r := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ (fams w.len (2 * n)))
        fun S _ _ => pow_nonneg hly _).trans_eq ?_
      rw [← powerset_univ, sum_powerset_apply_card (fun r => (lam * y) ^ r), card_univ]
      simp [hE]
    have hEN : (E : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ w.len := by
      have : E ≤ (2 * n) ^ w.len := by
        rw [hE, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact Nat.descFactorial_le_pow _ _
      exact_mod_cast this
    have hEy : (E : ℝ) * (lam * y) ≤ lam * (2 * Real.exp 1) ^ w.len := by
      refine (mul_le_mul_of_nonneg_right hEN hly).trans (le_of_eq ?_)
      have hNm : ((2 * n : ℕ) : ℝ) ^ w.len ≠ 0 := pow_ne_zero _ hN.ne'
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
  Cav w.letters ^ w.letters *
    Real.exp ((Real.exp ((w.len : ℝ) ^ 2) - 1) * (2 * Real.exp 1) ^ w.len)

theorem sum_qW_exp_le (w : Word) (hw : w.Admissible) (hn : 0 < n)
    (hN : 4 * w.letters + 4 ≤ 2 * n) :
    ∑ τ : Fin w.letters → Perm (Fin (2 * n)), qW τ * Real.exp (Yc w τ) ≤ Mw w := by
  set A := ((matchings (2 * n)).card : ℝ) with hA
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast card_matchings_pos hn
  have hC : 0 < Cav w.letters := by unfold Cav; positivity
  set P := Fintype.piFinset fun _ : Fin w.letters => matchings (2 * n) with hP
  have hq : ∀ τ : Fin w.letters → Perm (Fin (2 * n)),
      qW τ * Real.exp (Yc w τ) ≤
        if τ ∈ P then (Cav w.letters / A) ^ w.letters * Real.exp (Yc w τ) else 0 := by
    intro τ
    by_cases hτ : IsPartial τ
    · have hm : τ ∈ P := Fintype.mem_piFinset.2 fun i => mem_matchings.2 (hτ.1 i)
      rw [ite_eq_left hm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have e : qW τ = ∏ t : Fin w.letters, (Z (rem (pre τ t)) : ℝ)⁻¹ := by
        unfold qW; exact ite_eq_left hτ
      have e2 : (Cav w.letters / A) ^ w.letters = ∏ _t : Fin w.letters, Cav w.letters / A := by
        rw [prod_const, card_univ, Fintype.card_fin]
      rw [e, e2]
      refine prod_le_prod₀ (fun t _ => inv_nonneg.2 (Nat.cast_nonneg _)) fun t _ => ?_
      have hZ : (0 : ℝ) < Z (rem (pre τ t)) := by exact_mod_cast Z_pre_pos hτ t
      have h := Z_pre_lower hτ hN t
      rw [← hA] at h
      rw [inv_eq_one_div, div_le_div_iff₀ hZ hA0]
      linarith
    · have : qW τ = 0 := by unfold qW; exact ite_eq_right hτ
      rw [this, zero_mul]
      split
      · exact mul_nonneg (pow_nonneg (div_pos hC hA0).le _) (Real.exp_pos _).le
      · exact le_rfl
  refine (sum_le_sum fun τ _ => hq τ).trans ?_
  rw [sum_ite_mem, univ_inter, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_Yc_le w hw hn)
    (pow_nonneg (div_pos hC hA0).le _)).trans (le_of_eq ?_)
  unfold Mw
  rw [← hA, div_pow]
  have : A ^ w.letters ≠ 0 := pow_ne_zero _ hA0.ne'
  field_simp

/-! ## Exchangeability -/

theorem avgF_Xw (w : Word) {L : ℕ} (hl : w.letters ≤ L) (hne : (facts N L).Nonempty) :
    avgF N L (Xw w) = avgF N L fun F => (Yc w (fun c => F (Fin.castLE hl c)) : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin w.letters ↪ Fin L) := by
    have : Nonempty (Fin w.letters ↪ Fin L) := ⟨Fin.castLEEmb hl⟩
    exact_mod_cast Fintype.card_pos
  have key : ∀ a : Fin w.letters ↪ Fin L,
      ∑ F ∈ facts N L, (Yc w (fun c => F (a c)) : ℝ) =
        ∑ F ∈ facts N L, (Yc w (fun c => F (Fin.castLE hl c)) : ℝ) := by
    intro a
    obtain ⟨π, hπ⟩ := Perm.exists_extending_pair (Fin.castLE hl) a
      (Fin.castLE_injective hl) a.injective
    rw [← sum_facts_perm π (fun F => (Yc w (fun c => F (Fin.castLE hl c)) : ℝ))]
    refine sum_congr rfl fun F _ => ?_
    simp only [Function.comp, hπ]
  unfold avgF
  congr 1
  have e : ∀ F : Fin L → Perm (Fin N), Xw w F =
      (∑ a : Fin w.letters ↪ Fin L, (Yc w (fun c => F (a c)) : ℝ)) /
        Fintype.card (Fin w.letters ↪ Fin L) := by
    intro F
    unfold Xw
    congr 1
    refine sum_congr rfl fun a _ => ?_
    unfold Yc Real'
    congr!
  simp only [e]
  rw [← sum_div, sum_comm]
  simp only [key]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']

theorem stepXw : StepXw := by
  intro w hw
  refine ⟨Real.log (Mw w), ?_⟩
  set l := w.letters with hl
  have h1 : ∀ᶠ n in atTop, l ≤ dg n - bsize n := by
    have h : ∀ᶠ n in atTop, 2 * bsize n ≤ dg n := by
      have hbig : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
      have h' : ∀ᶠ x : ℝ in atTop, 2 * x ^ ((1 : ℝ) / 200) ≤ x - 1 := by
        filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).eventually_ge_atTop 3,
          eventually_ge_atTop (1 : ℝ)] with x hx h1
        have hle : x ^ ((1 : ℝ) / 200) ≤ x ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        have hsq : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        nlinarith [mul_le_mul_of_nonneg_right hx (le_trans (by norm_num : (0:ℝ) ≤ 3) hx)]
      filter_upwards [hbig.eventually h', eventually_gt_atTop 0] with n hn hn0
      have hfl : (bsize n : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) :=
        Nat.floor_le (by positivity)
      have : ((2 * bsize n : ℕ) : ℝ) ≤ ((dg n : ℕ) : ℝ) := by
        unfold dg
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]
        push_cast at hn hfl ⊢
        linarith
      exact_mod_cast this
    have hb : ∀ᶠ n in atTop, l ≤ bsize n := tendsto_bsize.eventually_ge_atTop l
    filter_upwards [h, hb] with n h2 h3
    omega
  filter_upwards [h1, eventually_ge_atTop (2 * l + 2), tendsto_bsize.eventually_ge_atTop 0,
    eventually_gt_atTop 0] with n hlk hn2 _ hn
  have hbd := bsize_le_dg hn
  set b := bsize n with hb
  set k := dg n - b with hk
  have hkm : k + b = 2 * n - 1 := by unfold dg at *; omega
  have hdg : dg n = k + b := by unfold dg at *; omega
  have hlL : w.letters ≤ k + b := by omega
  have hne0 : (facts (2 * n) (2 * n - 1)).Nonempty := card_pos.1 (card_facts_pos hn)
  have hne : (facts (2 * n) (k + b)).Nonempty := by rw [hkm]; exact hne0
  set g : (Fin k → Perm (Fin (2 * n))) → ℝ := fun σ =>
    Real.exp (Yc w (fun c => σ (Fin.castLE hlk c))) with hg
  have hQ : ∑ σ : Fin k → Perm (Fin (2 * n)), qW σ * g σ ≤ Mw w := by
    refine le_trans ?_ (sum_qW_exp_le w hw hn (by omega))
    exact sum_qW_prefix_le (N := 2 * n) (l := w.letters) (k := k)
      (fun τ => Real.exp (Yc w τ)) (fun _ => (Real.exp_pos _).le) hlk
  have hent := Epre_log_le (N := 2 * n) hkm hne0 g (fun _ => (Real.exp_pos _).le)
    (fun _ _ => Real.exp_pos _) hQ
  have e1 : Epre (2 * n) k (fun σ => Real.log (g σ)) = avgF (2 * n) (k + b) (Xw w) := by
    rw [Epre_eq_avgF hkm, avgF_Xw w hlL hne]
    unfold avgF
    congr 1
    refine sum_congr rfl fun F _ => ?_
    simp only [hg, Real.log_exp]
    have : (fun c => (F ∘ Fin.castAdd b) (Fin.castLE hlk c)) =
        fun c => F (Fin.castLE hlL c) := by
      funext c
      exact congrArg F (Fin.ext (by simp))
    rw [this]
  rw [e1] at hent
  rw [hdg]
  exact hent

end

end OneFactorizations.Entropy
