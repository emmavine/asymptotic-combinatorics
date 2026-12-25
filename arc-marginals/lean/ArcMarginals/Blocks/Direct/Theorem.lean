module

public import ArcMarginals.Blocks.Theorem
public import ArcMarginals.Blocks.Direct.Removal
public import ArcMarginals.Blocks.Direct.Convex
public import ArcMarginals.Blocks.Direct.Chains

@[expose] public section

/-!
# Proof of the criterion

Draw `F` with the law of (NC0), remove from each block the rows, columns and direct arcs governed by `F`
(`removal`), contract the chains and apply the block theorem (`path_law`); this approximately realizes every
matrix `Y` near `W` which agrees with `W` on the direct arcs. Exactness follows from `convex_exact_fix`,
applied to the laws whose *cross entropy* against `W` is large, a concave quantity.
-/

set_option maxHeartbeats 800000

namespace Blocks.Direct

open Finset Filter Topology Realization Blocks Realization.Slicing Toolbox

/-! ## The cross entropy -/

section Gent

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `Ent(π) + ∑ π(x → y) log W x y`. At exact marginals it is `Ent(π) - Ent(W)`. -/
noncomputable def gent (W : V → V → ℝ) (π : Equiv.Perm V → ℝ) : ℝ :=
  (∑ σ, Real.negMulLog (π σ)) + ∑ x, ∑ y, margL π x y * Real.log (W x y)

lemma gent_continuous (W : V → V → ℝ) : Continuous (gent W) := by
  have hm : Continuous (margL (V := V)) := LinearMap.continuous_of_finiteDimensional _
  refine Continuous.add (continuous_finsetSum _ fun σ _ => ?_)
    (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_)
  · exact Real.continuous_negMulLog.comp (continuous_apply σ)
  · exact (((continuous_apply y).comp ((continuous_apply x).comp hm))).mul continuous_const

lemma gent_concave (W : V → V → ℝ) : ConcaveOn ℝ (stdSimplex ℝ (Equiv.Perm V)) (gent W) := by
  refine ⟨convex_stdSimplex ℝ _, fun π hπ π' hπ' s t hs ht hst => ?_⟩
  have h1 : s * (∑ σ, Real.negMulLog (π σ)) + t * (∑ σ, Real.negMulLog (π' σ))
      ≤ ∑ σ, Real.negMulLog ((s • π + t • π') σ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    exact Real.concaveOn_negMulLog.2 (hπ.1 σ) (hπ'.1 σ) hs ht hst
  have h2 : ∑ x, ∑ y, margL (s • π + t • π') x y * Real.log (W x y)
      = s * (∑ x, ∑ y, margL π x y * Real.log (W x y))
        + t * ∑ x, ∑ y, margL π' x y * Real.log (W x y) := by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [gent, smul_eq_mul]
  rw [h2, mul_add, mul_add]
  linarith

end Gent

/-! ## Estimates on one block matrix -/

section Basic

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {a a' B D : ℝ} {nn : ℕ → ℕ} {n : ℕ} {row col : V → S} {W : V → V → ℝ}

lemma entry_le (h : Analytic a B D nn n row col W) (hnn : nn 0 ≤ n) (x y : V) : W x y ≤ (n : ℝ) ^ (-a) := by
  have b0 : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h0 : W x y = 0
  · rw [h0]; exact b0
  have := h.localNorm (row x) 0 hnn {x} {y} (by simp) (by simp [h.support x y h0]) (by simp) (by simp)
    1 1
  simp only [sum_singleton, Pi.one_apply, mul_one, one_pow] at this
  exact (abs_le_of_sq_le_sq' this b0).2

lemma block_large (h : Analytic a B D nn n row col W) (hnn : nn 0 ≤ n) (hn : 1 ≤ n) {x : V} :
    (n : ℝ) ^ a ≤ (univ.filter fun z => row z = row x).card := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos n0 _
  have h1 : (1 : ℝ) ≤ (univ.filter fun y => col y = row x).card * (n : ℝ) ^ (-a) := by
    rw [← h.row_sum x, ← sum_filter_of_ne (p := fun y => col y = row x)
      (fun y _ hy => (h.support x y hy).symm), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y _ => entry_le h hnn x y
  have hc : (univ.filter fun z => row z = row x).card = (univ.filter fun y => col y = row x).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact block_card h (row x)
  rw [hc]
  rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos n0 _), one_mul] at h1
  exact h1

/-- There are as many passage vertices leaving a block as entering it. -/
lemma passage_card (h : Analytic a B D nn n row col W) (s : S) :
    (univ.filter fun y => col y = s ∧ row y ≠ col y).card
      = (univ.filter fun x => row x = s ∧ col x ≠ row x).card := by
  have hc : (univ.filter fun z => row z = s).card = (univ.filter fun y => col y = s).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact block_card h s
  have h1 := card_filter_add_card_filter_not (s := univ.filter fun z => row z = s) (fun z => col z = row z)
  have h2 := card_filter_add_card_filter_not (s := univ.filter fun z => col z = s) (fun z => row z = col z)
  simp only [filter_filter] at h1 h2
  have e : (univ.filter fun z => row z = s ∧ col z = row z) = univ.filter fun z => col z = s ∧ row z = col z := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨h4.trans h3, h4.symm⟩
    · rintro ⟨h3, h4⟩
      exact ⟨h4.trans h3, h4.symm⟩
  rw [e] at h1
  have : (univ.filter fun y => col y = s ∧ ¬ row y = col y).card
      = (univ.filter fun x => row x = s ∧ ¬ col x = row x).card := by omega
  exact this

end Basic

/-! ## Necessity -/

section Necessity

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {a a' B D : ℝ} {nn : ℕ → ℕ} {n : ℕ} {row col : V → S} {W : V → V → ℝ}

lemma necessity (hsys : System a a' B D nn n row col W) (haa : a' < a) (hnn : nn 0 ≤ n) (hn : 2 ≤ n)
    (hW : Realizable W) : DirectCondition row col W := by
  classical
  obtain ⟨ν, hν, hmarg⟩ := hW
  set Fs : Equiv.Perm V → Finset (V × V) := fun σ =>
    univ.filter fun p => p.2 = σ p.1 ∧ col p.1 ≠ row p.1 ∧ row p.2 ≠ col p.2 with hFs
  have arc : ∀ σ x y, Arc (Fs σ) x y ↔ y = σ x ∧ col x ≠ row x ∧ row y ≠ col y := fun σ x y => by
    simp [Arc, hFs]
  refine ⟨push Fs ν, push_nonneg _ hν.nonneg, by rw [sum_push]; exact hν.sum_one, fun F hF => ?_,
    fun x y hx hy => ?_⟩
  swap
  · have : ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), push Fs ν F = prob (push Fs ν) (fun F => (x, y) ∈ F) := by
      rw [sum_filter, sum_ite_eq_prob]
    rw [this, prob_push, ← hmarg x y]
    refine prob_iff _ fun σ => ?_
    simp only [hFs, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hx, hy⟩⟩
  obtain ⟨σ, rfl, hσ⟩ := push_ne_zero hF
  obtain ⟨hcirc, hsupp⟩ := hν.supp σ hσ
  have hrc : ∀ x, row x = col (σ x) := fun x => hsys.support _ _ (hsupp x)
  have matching : ∀ p ∈ Fs σ, ∀ q ∈ Fs σ, (p.1 = q.1 ↔ p.2 = q.2) := by
    intro p hp q hq
    have hp' := ((arc σ p.1 p.2).1 hp).1
    have hq' := ((arc σ q.1 q.2).1 hq).1
    rw [hp', hq']
    exact ⟨fun e => by rw [e], fun e => σ.injective e⟩
  -- an interior vertex in every block
  have interior : ∀ s : S, ∃ w, row w = s ∧ col w = row w := by
    intro s
    obtain ⟨x, hx⟩ := hsys.nonempty s
    by_contra hcon
    push Not at hcon
    have h1 := block_large hsys.toAnalytic hnn (by omega) (x := x)
    have e : (univ.filter fun z => row z = row x) = univ.filter fun z => row z = s ∧ col z ≠ row z := by
      ext z
      simp only [mem_filter, mem_univ, true_and, hx]
      exact ⟨fun h => ⟨h, hcon z h⟩, fun h => h.1⟩
    rw [e] at h1
    have h2 := h1.trans (hsys.passages s)
    exact absurd h2 (not_le.2 (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) haa))
  have acyclic : ∀ x, ¬ Relation.TransGen (Arc (Fs σ)) x x := by
    intro x hx
    set A : V → Prop := fun w => Relation.ReflTransGen (Arc (Fs σ)) x w ∧ Relation.TransGen (Arc (Fs σ)) w x
      with hA
    have closed : ∀ w, A w → Arc (Fs σ) w (σ w) ∧ A (σ w) := by
      rintro w ⟨h1, h2⟩
      obtain ⟨z, hz, hzx⟩ := Relation.TransGen.head'_iff.1 h2
      have hzs : z = σ w := ((arc σ w z).1 hz).1
      subst hzs
      refine ⟨hz, h1.tail hz, ?_⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hzx with e | e
      · rw [← e]; exact hx
      · exact e
    have all : ∀ k : ℕ, A ((σ ^ k) x) := by
      intro k
      induction k with
      | zero => exact ⟨Relation.ReflTransGen.refl, hx⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (closed _ ih).2
    obtain ⟨w, -, hw⟩ := interior (row x)
    obtain ⟨k, hk⟩ := (hcirc x w).exists_nat_pow_eq
    exact ((arc σ _ _).1 (closed w (hk ▸ all k)).1).2.1 hw
  refine
    { direct := fun x y h => ?_
      matching := matching
      acyclic := acyclic
      connected := ?_ }
  · obtain ⟨e, h1, h2⟩ := (arc σ x y).1 h
    exact ⟨h1, h2, e ▸ hrc x⟩
  obtain ⟨c⟩ := exists_contraction (Fs σ) matching acyclic
  rw [c.graph_eq]
  set G := blockGraph (fun x : {x // x ∉ (Fs σ).image Prod.fst} => row x.1)
    (fun y : {y // y ∉ (Fs σ).image Prod.snd} => col y.1) c.τ with hG
  set g : V → S := fun w => col (c.τ.symm (c.exit w)).1 with hg
  have step : ∀ w, G.Reachable (g w) (g (σ w)) := by
    intro w
    by_cases h : Arc (Fs σ) w (σ w)
    · simp only [hg, c.exit_arc _ _ h]
      exact SimpleGraph.Reachable.refl _
    have hw : w ∉ (Fs σ).image Prod.fst := fun hw => by
      obtain ⟨y, hy⟩ := mem_dom.1 hw
      exact h (((arc σ w y).1 hy).1 ▸ hy)
    have hσw : σ w ∉ (Fs σ).image Prod.snd := fun hc => by
      obtain ⟨z, hz⟩ := mem_img.1 hc
      have := σ.injective ((arc σ z (σ w)).1 hz).1
      exact h (this ▸ hz)
    have e1 : (c.exit w).1 = w := c.exit_self w hw
    have e2 : g (σ w) = row w := by
      have : c.exit (σ w) = c.τ ⟨σ w, hσw⟩ := (c.τ_eq ⟨σ w, hσw⟩).symm
      simp only [hg, this, Equiv.symm_apply_apply]
      exact (hrc w).symm
    rw [e2]
    by_cases he : g w = row w
    · rw [he]
    refine SimpleGraph.Adj.reachable ⟨he, Or.inl ⟨c.τ.symm (c.exit w), rfl, ?_⟩⟩
    show row (c.τ (c.τ.symm (c.exit w))).1 = row w
    rw [Equiv.apply_symm_apply, e1]
  have gint : ∀ w, col w = row w → g w = row w := by
    intro w hw
    have h1 : w ∉ (Fs σ).image Prod.fst := fun hc => by
      obtain ⟨y, hy⟩ := mem_dom.1 hc
      exact ((arc σ w y).1 hy).2.1 hw
    have h2 : w ∉ (Fs σ).image Prod.snd := fun hc => by
      obtain ⟨y, hy⟩ := mem_img.1 hc
      exact ((arc σ y w).1 hy).2.2 hw.symm
    have : c.exit w = c.τ ⟨w, h2⟩ := (c.τ_eq ⟨w, h2⟩).symm
    simp only [hg, this, Equiv.symm_apply_apply]
    exact hw
  intro s t
  obtain ⟨w, rfl, hw⟩ := interior s
  obtain ⟨w', rfl, hw'⟩ := interior t
  rw [← gint w hw, ← gint w' hw']
  have : ∀ k : ℕ, G.Reachable (g w) (g ((σ ^ k) w)) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  obtain ⟨k, hk⟩ := (hcirc w w').exists_nat_pow_eq
  exact hk ▸ this k

end Necessity

/-! ## One imposed set `F` -/

section Imposed

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {a a' B D : ℝ} {nn : ℕ → ℕ} {n : ℕ} {row col : V → S} {W : V → V → ℝ}

/-- The matrix `Z` obtained from `Y` by removing what `F` governs. -/
structure Removed (row col : V → S) (F : Finset (V × V)) (η b gapc : ℝ) (Y Z : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ Z x y
  supp : ∀ x y, Z x y ≠ 0 → row x = col y ∧ x ∉ F.image Prod.fst ∧ y ∉ F.image Prod.snd ∧
    ¬ (col x ≠ row x ∧ row y ≠ col y)
  row_sum : ∀ x, x ∉ F.image Prod.fst → ∑ y, Z x y = 1
  col_sum : ∀ y, y ∉ F.image Prod.snd → ∑ x, Z x y = 1
  close : ∀ x y, row x = col y → x ∉ F.image Prod.fst → y ∉ F.image Prod.snd →
    ¬ (col x ≠ row x ∧ row y ≠ col y) → |Z x y - Y x y| ≤ η * Y x y
  gap : ∀ s, HasBlockGap Z (univ.filter fun x => row x = s ∧ x ∉ F.image Prod.fst)
    (univ.filter fun y => col y = s ∧ y ∉ F.image Prod.snd) gapc

/-- The three quantities of the removal at rank `n`, for `j` steps. -/
noncomputable def cD (a' : ℝ) (n : ℕ) : ℕ := 2 * ⌊(n : ℝ) ^ a'⌋₊

noncomputable def bb (a : ℝ) (n : ℕ) : ℝ := 3 / 2 * (n : ℝ) ^ (-a)

noncomputable def F0 (a a' : ℝ) (n : ℕ) : ℝ := cD a' n * bb a n

noncomputable def HH (a a' D : ℝ) (j n : ℕ) : ℝ :=
  bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1)) * F0 a a' n

noncomputable def eta (a a' B D : ℝ) (j n : ℕ) : ℝ :=
  2 * ((j : ℝ) * (2 * F0 a a' n) + 6 * (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) * (n : ℝ) ^ ((B + 1) + 2 * (D + 1)) *
    (2 ^ j * (bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1)) * (2 * F0 a a' n))))

lemma estimates (a a' B D : ℝ) (j n : ℕ) (hn : 1 ≤ n) (ha' : 0 ≤ a') (haa : a' < a) (ha1 : a < 1)
    (hD : 1 ≤ D) (hj : (B + 1) + 3 * (D + 1) ≤ a * j) :
    0 ≤ F0 a a' n ∧ F0 a a' n ≤ 3 * (n : ℝ) ^ (a' - a) ∧
    8 * (j : ℝ) ^ 2 * F0 a a' n + 4 * (n : ℝ) ^ (B + 1) * HH a a' D j n
      ≤ (8 * (j : ℝ) ^ 2 + 8 * (3 / 2) ^ j) * F0 a a' n ∧
    0 ≤ eta a a' B D j n ∧
    eta a a' B D j n ≤ (4 * j + 48 * (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) * 2 ^ j * (3 / 2) ^ j) * F0 a a' n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have bb0 : 0 ≤ bb a n := mul_nonneg (by norm_num) (Real.rpow_nonneg n0.le _)
  have F00 : 0 ≤ F0 a a' n := mul_nonneg (Nat.cast_nonneg _) bb0
  have hcD : (cD a' n : ℝ) ≤ 2 * (n : ℝ) ^ a' := by
    unfold cD
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg n0.le _)) two_pos.le
  have hF : F0 a a' n ≤ 3 * (n : ℝ) ^ (a' - a) := by
    unfold F0
    refine (mul_le_mul_of_nonneg_right hcD bb0).trans_eq ?_
    unfold bb
    rw [sub_eq_add_neg, Real.rpow_add n0]; ring
  have sq : Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1)) ≤ 2 * (n : ℝ) ^ (D + 1) := by
    have h1 : (n : ℝ) ^ a' ≤ (n : ℝ) ^ (D + 1) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
    have h2 : 0 ≤ (n : ℝ) ^ (D + 1) := Real.rpow_nonneg n0.le _
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 := mul_le_mul_of_nonneg_right (hcD.trans (mul_le_mul_of_nonneg_left h1 two_pos.le)) h2
    nlinarith
  have key : (n : ℝ) ^ ((B + 1) + 2 * (D + 1)) *
      (bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1))) ≤ 2 * (3 / 2) ^ j := by
    have pw : bb a n ^ j = (3 / 2) ^ j * (n : ℝ) ^ (-a * j) := by
      unfold bb
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-a)), ← Real.rpow_mul n0.le]
    have h1 : (n : ℝ) ^ ((B + 1) + 2 * (D + 1)) * (n : ℝ) ^ (-a * j) * (n : ℝ) ^ (D + 1) ≤ 1 := by
      rw [← Real.rpow_add n0, ← Real.rpow_add n0]
      exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
    have h2 : (n : ℝ) ^ ((B + 1) + 2 * (D + 1)) * (bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1)))
        ≤ (n : ℝ) ^ ((B + 1) + 2 * (D + 1)) * (bb a n ^ j * (2 * (n : ℝ) ^ (D + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq (pow_nonneg bb0 _)) (Real.rpow_nonneg n0.le _)
    refine h2.trans ?_
    rw [pw]
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (3 / 2) ^ j by positivity)
    rw [mul_one] at h3
    refine le_of_eq_of_le ?_ h3
    ring
  have key' : (n : ℝ) ^ (B + 1) * (bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1)))
      ≤ 2 * (3 / 2) ^ j :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le n1 (by linarith))
      (mul_nonneg (pow_nonneg bb0 _) (Real.sqrt_nonneg _))) key
  refine ⟨F00, hF, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right key' F00
    have e : 4 * (n : ℝ) ^ (B + 1) * HH a a' D j n
        = 4 * ((n : ℝ) ^ (B + 1) * (bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1))) * F0 a a' n) := by
      unfold HH; ring
    rw [e]
    nlinarith [h1]
  · unfold eta
    have : 0 ≤ (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) := Real.rpow_nonneg two_pos.le _
    have h1 : 0 ≤ (n : ℝ) ^ ((B + 1) + 2 * (D + 1)) := Real.rpow_nonneg n0.le _
    have h2 := pow_nonneg bb0 j
    positivity
  · have h1 := mul_le_mul_of_nonneg_right key F00
    have q0 : 0 ≤ (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) := Real.rpow_nonneg two_pos.le _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 24 * (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) * 2 ^ j by positivity)
    have e : eta a a' B D j n = 4 * j * F0 a a' n + 24 * (2 : ℝ) ^ ((B + 1) / (D + 1) + 2) * 2 ^ j *
        ((n : ℝ) ^ ((B + 1) + 2 * (D + 1)) *
          (bb a n ^ j * Real.sqrt (2 * cD a' n * (n : ℝ) ^ (D + 1))) * F0 a a' n) := by
      unfold eta; ring
    rw [e]
    refine (add_le_add le_rfl h2).trans_eq ?_
    ring

/-- What is asked of the rank `n`. -/
structure Large (a a' B D : ℝ) (nn : ℕ → ℕ) (j n : ℕ) : Prop where
  eight : 8 ≤ n
  nn0 : nn 0 ≤ n
  nnC : nn ⌈(D + 1) * j⌉₊ ≤ n
  F0half : F0 a a' n ≤ 1 / 2
  loss : 8 * (j : ℝ) ^ 2 * F0 a a' n + 4 * (n : ℝ) ^ (B + 1) * HH a a' D j n ≤ 1 / 2
  etahalf : eta a a' B D j n ≤ 1 / 2
  norm : 9 / 4 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))

/-- `Y` is near `W`. -/
lemma removed_exists (hsys : System a a' B D nn n row col W) {δ : ℝ} {Y : V → V → ℝ} (hY : Nbhd W Y δ)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {j : ℕ} (hL : Large a a' B D nn j n) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (ha' : 0 ≤ a') (haa : a' < a) (ha1 : a < 1) (hj : (B + 1) + 3 * (D + 1) ≤ a * j)
    {F : Finset (V × V)} (hF : Imposable row col F) :
    ∃ Z, Removed row col F (eta a a' B D j n) (bb a n) ((n : ℝ) ^ (-(B + 2))) Y Z := by
  classical
  have h := hsys.toAnalytic
  have hn8 := hL.eight
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) < n := by linarith
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have W0 := h.nonneg
  have Y0 := hY.bisto.nonneg
  have Ysupp := hY.ne_iff W0 (by linarith)
  have Yle : ∀ x y, Y x y ≤ 3 / 2 * W x y := fun x y =>
    (hY.upper x y).trans (mul_le_mul_of_nonneg_right (by linarith) (W0 x y))
  have Yge : ∀ x y, 1 / 2 * W x y ≤ Y x y := fun x y =>
    (mul_le_mul_of_nonneg_right (by linarith) (W0 x y)).trans (hY.lower x y)
  have Yb : ∀ x y, Y x y ≤ bb a n := fun x y =>
    (Yle x y).trans (mul_le_mul_of_nonneg_left (entry_le h hL.nn0 x y) (by norm_num))
  have est := estimates a a' B D j n (by omega) ha' haa ha1 hD hj
  have bb0 : 0 ≤ bb a n := mul_nonneg (by norm_num) (Real.rpow_nonneg n0.le _)
  have hpow : (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  set d : ℕ := ⌊(n : ℝ) ^ (D + 1)⌋₊ with hd
  have nD1 : (1 : ℝ) ≤ (n : ℝ) ^ (D + 1) := Real.one_le_rpow n1 (by linarith)
  have d1 : 1 ≤ d := Nat.le_floor (by simpa using nD1)
  have dn : (d : ℝ) ≤ (n : ℝ) ^ (D + 1) := Nat.floor_le (by linarith)
  set C : ℕ := ⌈(D + 1) * j⌉₊ with hC
  have dM : d ^ j ≤ n ^ C := by
    have h' : (d : ℝ) ^ j ≤ (n : ℝ) ^ C := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) dn j).trans ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ (D + 1)), ← Real.rpow_mul n0.le, ← Real.rpow_natCast (n : ℝ) C]
      exact Real.rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil _)
    exact_mod_cast h'
  -- degrees
  have degW : ∀ (T : Finset V) (g : V → ℝ), (∀ v ∈ T, (n : ℝ) ^ (-D) ≤ g v) → (∀ v, 0 ≤ g v) →
      ∑ v, g v = 1 → T.card ≤ d := by
    intro T g hg g0 g1
    refine Nat.le_floor (le_trans ?_ hpow)
    have h1 : (T.card : ℝ) * (n : ℝ) ^ (-D) ≤ 1 := by
      rw [← g1, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum hg).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => g0 v)
    rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos n0 _)] at h1
    exact h1
  set e : ℕ := ⌊(n : ℝ) ^ a'⌋₊ with he
  have blk : ∀ s : S, ∃ Z : {x // row x = s} → {y // col y = s} → ℝ,
      (∀ x y, 0 ≤ Z x y) ∧
      (∀ x y, Z x y ≠ 0 → x.1 ∉ F.image Prod.fst ∧ y.1 ∉ F.image Prod.snd ∧
        ¬ (col x.1 ≠ row x.1 ∧ row y.1 ≠ col y.1)) ∧
      (∀ x, x.1 ∉ F.image Prod.fst → ∑ y, Z x y = 1) ∧ (∀ y, y.1 ∉ F.image Prod.snd → ∑ x, Z x y = 1) ∧
      (∀ x y, x.1 ∉ F.image Prod.fst → y.1 ∉ F.image Prod.snd → ¬ (col x.1 ≠ row x.1 ∧ row y.1 ≠ col y.1) →
        |Z x y - Y x.1 y.1| ≤ eta a a' B D j n * Y x.1 y.1) ∧
      HasBlockGap Z (univ \ univ.filter fun x => x.1 ∈ F.image Prod.fst)
        (univ \ univ.filter fun y => y.1 ∈ F.image Prod.snd) ((n : ℝ) ^ (-((B + 1) + 1))) := by
    intro s
    set Ys : {x // row x = s} → {y // col y = s} → ℝ := fun x y => Y x.1 y.1 with hYs
    set Ex : Finset {x // row x = s} := univ.filter fun x => x.1 ∈ F.image Prod.fst with hEx
    set En : Finset {y // col y = s} := univ.filter fun y => y.1 ∈ F.image Prod.snd with hEn
    set Px : Finset {x // row x = s} := univ.filter fun x => col x.1 ≠ row x.1 with hPx
    set Py : Finset {y // col y = s} := univ.filter fun y => row y.1 ≠ col y.1 with hPy
    have suppY : ∀ x y, Y x y ≠ 0 → row x = col y := fun x y hxy => h.support _ _ ((Ysupp x y).1 hxy)
    have rowY : ∀ x : {x // row x = s}, ∑ y, Ys x y = 1 := fun x => by
      rw [← hY.bisto.row x.1]
      exact (sum_eq_sum_subtype (fun y => col y = s) (fun y => Y x.1 y)
        fun y hy => (suppY _ _ hy) ▸ x.2).symm
    have colY : ∀ y : {y // col y = s}, ∑ x, Ys x y = 1 := fun y => by
      rw [← hY.bisto.col y.1]
      exact (sum_eq_sum_subtype (fun x => row x = s) (fun x => Y x y.1)
        fun x hx => (suppY _ _ hx).trans y.2).symm
    have bi : Bistochastic₂ Ys := ⟨fun x y => Y0 _ _, rowY, colY⟩
    have cardαβ : Fintype.card {x // row x = s} = Fintype.card {y // col y = s} := block_card h s
    -- removed rows and columns
    have hExF : Ex.map (Function.Embedding.subtype _) = (F.filter fun p => row p.1 = s).image Prod.fst := by
      ext z
      simp only [hEx, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
        mem_image]
      constructor
      · rintro ⟨x, ⟨p, hp, e1⟩, rfl⟩
        exact ⟨p, ⟨hp, e1 ▸ x.2⟩, e1⟩
      · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
        exact ⟨⟨p.1, hr⟩, ⟨p, hp, rfl⟩, rfl⟩
    have hEnF : En.map (Function.Embedding.subtype _) = (F.filter fun p => row p.1 = s).image Prod.snd := by
      ext z
      simp only [hEn, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
        mem_image]
      constructor
      · rintro ⟨y, ⟨p, hp, e1⟩, rfl⟩
        have := (hF.direct p.1 p.2 hp).2.2
        exact ⟨p, ⟨hp, by rw [this, e1]; exact y.2⟩, e1⟩
      · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
        have := (hF.direct p.1 p.2 hp).2.2
        exact ⟨⟨p.2, this ▸ hr⟩, ⟨p, hp, rfl⟩, rfl⟩
    have cardE : Ex.card = En.card := by
      have c1 : ((F.filter fun p => row p.1 = s).image Prod.fst).card = (F.filter fun p => row p.1 = s).card :=
        card_image_of_injOn fun p hp q hq e1 => Prod.ext e1
          ((hF.matching p (mem_filter.1 hp).1 q (mem_filter.1 hq).1).1 e1)
      have c2 : ((F.filter fun p => row p.1 = s).image Prod.snd).card = (F.filter fun p => row p.1 = s).card :=
        card_image_of_injOn fun p hp q hq e1 => Prod.ext
          ((hF.matching p (mem_filter.1 hp).1 q (mem_filter.1 hq).1).2 e1) e1
      rw [← card_map (Function.Embedding.subtype _), hExF, c1, ← c2, ← hEnF, card_map]
    have hbal : (univ \ Ex).card = (univ \ En).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), card_univ,
        card_univ, cardαβ, cardE]
    have cPx : Px.card ≤ e := by
      refine Nat.le_floor (le_trans (Nat.cast_le.2 ?_) (hsys.passages s))
      refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
      simp only [hPx, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      exact ⟨x.2, hx⟩
    have cPy : Py.card ≤ e := by
      refine Nat.le_floor (le_trans (Nat.cast_le.2 ?_) (hsys.passages s))
      rw [← passage_card h s]
      refine card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
      simp only [hPy, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      exact ⟨y.2, hy⟩
    have ExP : Ex ⊆ Px := fun x hx => by
      obtain ⟨y, hy⟩ := mem_dom.1 (mem_filter.1 hx).2
      exact mem_filter.2 ⟨mem_univ _, (hF.direct _ _ hy).1⟩
    have EnP : En ⊆ Py := fun y hy => by
      obtain ⟨x, hx⟩ := mem_img.1 (mem_filter.1 hy).2
      exact mem_filter.2 ⟨mem_univ _, (hF.direct _ _ hx).2.1⟩
    have cEx : Ex.card ≤ e := (card_le_card ExP).trans cPx
    have cEn : En.card ≤ e := (card_le_card EnP).trans cPy
    have hcD : cD a' n = e + e := by
      show 2 * e = e + e
      omega
    set Rm : {x // row x = s} → {y // col y = s} → Prop := fun x y => col x.1 ≠ row x.1 ∧ row y.1 ≠ col y.1
      with hRm
    have lossx : ∀ x, x ∉ Ex → (univ.filter fun y => (y ∈ En ∨ Rm x y) ∧ Ys x y ≠ 0).card ≤ cD a' n := by
      intro x _
      have sub : (univ.filter fun y => (y ∈ En ∨ Rm x y) ∧ Ys x y ≠ 0) ⊆ En ∪ Py := fun y hy => by
        rcases (mem_filter.1 hy).2.1 with c | c
        · exact mem_union_left _ c
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, c.2⟩)
      refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
      omega
    have lossy : ∀ y, y ∉ En → (univ.filter fun x => (x ∈ Ex ∨ Rm x y) ∧ Ys x y ≠ 0).card ≤ cD a' n := by
      intro y _
      have sub : (univ.filter fun x => (x ∈ Ex ∨ Rm x y) ∧ Ys x y ≠ 0) ⊆ Ex ∪ Px := fun x hx => by
        rcases (mem_filter.1 hx).2.1 with c | c
        · exact mem_union_left _ c
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, c.1⟩)
      refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
      omega
    -- the points which lose weight
    set nx : Finset {x // row x = s} := En.biUnion fun y => univ.filter fun x => Ys x y ≠ 0 with hnx
    set ny : Finset {y // col y = s} := Ex.biUnion fun x => univ.filter fun y => Ys x y ≠ 0 with hny
    have rowdeg : ∀ x : {x // row x = s}, (univ.filter fun y => Ys x y ≠ 0).card ≤ d := by
      intro x
      refine le_trans (card_le_card_of_injOn Subtype.val (t := univ.filter fun v => Y x.1 v ≠ 0)
        (fun y hy => ?_) Subtype.val_injective.injOn) ?_
      · simpa [hYs] using hy
      have : (univ.filter fun v => Y x.1 v ≠ 0) = univ.filter fun v => W x.1 v ≠ 0 :=
        filter_congr fun v _ => Ysupp _ _
      rw [this]
      exact degW _ (W x.1) (fun v hv => h.floor _ _ (mem_filter.1 hv).2) (W0 _) (h.row_sum _)
    have coldeg : ∀ y : {y // col y = s}, (univ.filter fun x => Ys x y ≠ 0).card ≤ d := by
      intro y
      refine le_trans (card_le_card_of_injOn Subtype.val (t := univ.filter fun v => Y v y.1 ≠ 0)
        (fun x hx => ?_) Subtype.val_injective.injOn) ?_
      · simpa [hYs] using hx
      have : (univ.filter fun v => Y v y.1 ≠ 0) = univ.filter fun v => W v y.1 ≠ 0 :=
        filter_congr fun v _ => Ysupp _ _
      rw [this]
      exact degW _ (fun v => W v y.1) (fun v hv => h.floor _ _ (mem_filter.1 hv).2) (fun v => W0 _ _)
        (h.col_sum _)
    have cnx : nx.card ≤ e * d :=
      (card_biUnion_le_card_mul _ _ _ fun y _ => coldeg y).trans (Nat.mul_le_mul_right _ cEn)
    have cny : ny.card ≤ e * d :=
      (card_biUnion_le_card_mul _ _ _ fun x _ => rowdeg x).trans (Nat.mul_le_mul_right _ cEx)
    set Tot := (nx ∪ Px).disjSum (ny ∪ Py) with hTot
    have cTot : Tot.card ≤ 2 * cD a' n * d := by
      rw [hTot, card_disjSum, hcD]
      have h1 := card_union_le nx Px
      have h2 := card_union_le ny Py
      have h3 : e ≤ e * d := Nat.le_mul_of_pos_right _ d1
      have h4 : 2 * (e + e) * d = 4 * (e * d) := by ring
      omega
    have totx : ∀ x y, x ∉ Ex → (y ∈ En ∨ Rm x y) → Ys x y ≠ 0 → Sum.inl x ∈ Tot := by
      intro x y _ hr hne
      rw [hTot, inl_mem_disjSum, mem_union]
      rcases hr with c | c
      · exact Or.inl (mem_biUnion.2 ⟨y, c, mem_filter.2 ⟨mem_univ _, hne⟩⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, c.1⟩)
    have toty : ∀ x y, y ∉ En → (x ∈ Ex ∨ Rm x y) → Ys x y ≠ 0 → Sum.inr y ∈ Tot := by
      intro x y _ hr hne
      rw [hTot, inr_mem_disjSum, mem_union]
      rcases hr with c | c
      · exact Or.inl (mem_biUnion.2 ⟨x, c, mem_filter.2 ⟨mem_univ _, hne⟩⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, c.2⟩)
    have size : (Fintype.card {x // row x = s} : ℝ) + Fintype.card {y // col y = s} ≤
        2 * Real.exp ((n : ℝ) ^ (D + 1)) := by
      have h1 : (Fintype.card {x // row x = s} : ℝ) ≤ Real.exp ((n : ℝ) ^ (D + 1)) := by
        have hs := h.size s
        rw [← Fintype.card_subtype] at hs
        rcases Nat.eq_zero_or_pos (Fintype.card {x // row x = s}) with c | c
        · rw [c, Nat.cast_zero]; exact (Real.exp_pos _).le
        · have c' : (0 : ℝ) < Fintype.card {x // row x = s} := by exact_mod_cast c
          rw [← Real.exp_log c']
          exact Real.exp_le_exp.2 (hs.trans hpow)
      rw [← cardαβ]
      linarith
    have deg : ∀ z, (univ.filter fun w => symW Ys s(z, w) ≠ 0).card ≤ d := by
      rintro (x | y)
      · refine le_trans (card_le_card (t := (univ.filter fun y => Ys x y ≠ 0).map Function.Embedding.inr)
          fun w hw => ?_) ((card_map _).le.trans (rowdeg x))
        rcases w with x' | y'
        · simp at hw
        · simpa using hw
      · refine le_trans (card_le_card (t := (univ.filter fun x => Ys x y ≠ 0).map Function.Embedding.inl)
          fun w hw => ?_) ((card_map _).le.trans (coldeg y))
        rcases w with x' | y'
        · simpa using hw
        · simp at hw
    -- local norm
    set P : V → V → ℝ := fun x y => if row x = s ∧ col y = s then Y x y else 0 with hP
    have locP : ∀ Sx Ty : Finset V, Sx.card ≤ n ^ C → Ty.card ≤ n ^ C → LocalNormLE P Sx Ty (bb a n) := by
      intro Sx Ty hSx hTy f g
      set S' := Sx.filter fun x => row x = s with hS'
      set T' := Ty.filter fun y => col y = s with hT'
      have cS : (S'.card : ℝ) ≤ (n : ℝ) ^ C := by exact_mod_cast (card_filter_le _ _).trans hSx
      have cT : (T'.card : ℝ) ≤ (n : ℝ) ^ C := by exact_mod_cast (card_filter_le _ _).trans hTy
      have h1 := h.localNorm s C hL.nnC S' T' (fun x hx => (mem_filter.1 hx).2)
        (fun y hy => (mem_filter.1 hy).2) cS cT (fun x => |f x|) (fun y => |g y|)
      simp only [sq_abs] at h1
      set X := ∑ x ∈ S', ∑ y ∈ T', W x y * |f x| * |g y| with hX
      have hX0 : 0 ≤ X := sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (W0 x y) (abs_nonneg _)) (abs_nonneg _)
      have eP : ∑ x ∈ Sx, ∑ y ∈ Ty, P x y * f x * g y = ∑ x ∈ S', ∑ y ∈ T', Y x y * f x * g y := by
        rw [hS', sum_filter]
        refine sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rw [hT', sum_filter]
          refine sum_congr rfl fun y _ => ?_
          by_cases hy : col y = s <;> simp [hP, hx, hy]
        · exact sum_eq_zero fun y _ => by simp [hP, hx]
      have habs : |∑ x ∈ S', ∑ y ∈ T', Y x y * f x * g y| ≤ (3 / 2) * X := by
        rw [hX]
        simp only [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (Y0 x y)]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Yle x y) (abs_nonneg (f x)))
          (abs_nonneg (g y))
        exact h3.trans_eq (by ring)
      have mono : (∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2 ≤ (∑ x ∈ Sx, f x ^ 2) * ∑ y ∈ Ty, g y ^ 2 :=
        mul_le_mul (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
          (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      rw [eP]
      calc (∑ x ∈ S', ∑ y ∈ T', Y x y * f x * g y) ^ 2 ≤ ((3 / 2) * X) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (3 / 2) ^ 2 * X ^ 2 := by ring
        _ ≤ (3 / 2) ^ 2 * (((n : ℝ) ^ (-a)) ^ 2 * (∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = bb a n ^ 2 * ((∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2) := by unfold bb; ring
        _ ≤ bb a n ^ 2 * ((∑ x ∈ Sx, f x ^ 2) * ∑ y ∈ Ty, g y ^ 2) :=
            mul_le_mul_of_nonneg_left mono (sq_nonneg _)
        _ = _ := by ring
    have locY : ∀ Sx Ty : Finset ({x // row x = s} ⊕ {y // col y = s}), Sx.card ≤ n ^ C → Ty.card ≤ n ^ C →
        LocalNormLE (fun u v => symW Ys s(u, v)) Sx Ty (bb a n) := by
      have key := Realization.System.local_sym P (Function.Embedding.subtype fun x => row x = s)
        (Function.Embedding.subtype fun y => col y = s) locP
      have e1 : (fun (x : {x // row x = s}) (y : {y // col y = s}) =>
          P ((Function.Embedding.subtype fun x => row x = s) x)
            ((Function.Embedding.subtype fun y => col y = s) y)) = Ys := by
        funext x y
        exact if_pos ⟨x.2, y.2⟩
      rw [e1] at key
      exact key
    have gap : HasGap (symW Ys) ((n : ℝ) ^ (-(B + 1))) := by
      intro g
      set f1 : V → ℝ := fun x => if hx : row x = s then g (Sum.inl ⟨x, hx⟩) else 0 with hf1
      set f2 : V → ℝ := fun y => if hy : col y = s then g (Sum.inr ⟨y, hy⟩) else 0 with hf2
      obtain ⟨m, hm⟩ := h.gap s f1 f2
      refine ⟨m, ?_⟩
      have v1 : ∀ x : {x // row x = s}, f1 x.1 = g (Sum.inl x) := fun x => dif_pos x.2
      have v2 : ∀ y : {y // col y = s}, f2 y.1 = g (Sum.inr y) := fun y => dif_pos y.2
      simp only [sum_filter_subtype (fun x => row x = s), sum_filter_subtype (fun y => col y = s),
        v1, v2] at hm
      have d1' : ∀ x, wdeg (symW Ys) (Sum.inl x) = 1 := fun x => by rw [wdeg_inl]; exact rowY x
      have d2' : ∀ y, wdeg (symW Ys) (Sum.inr y) = 1 := fun y => by rw [wdeg_inr]; exact colY y
      have Yw : IsWeight (univ : Finset (Sym2 ({x // row x = s} ⊕ {y // col y = s}))) (symW Ys) := by
        refine ⟨fun ed => ?_, fun ed hed => absurd (mem_univ ed) hed⟩
        induction ed using Sym2.ind with
        | h u v => rcases u with x | y <;> rcases v with x' | y' <;> simp [hYs, Y0]
      rw [energy_symW Ys Yw, Fintype.sum_sum_type]
      simp only [d1', d2', one_mul]
      have T0 : 0 ≤ ∑ x, (g (Sum.inl x) - m) ^ 2 + ∑ y, (g (Sum.inr y) - m) ^ 2 :=
        add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      have half : (n : ℝ) ^ (-(B + 1)) ≤ 1 / 2 * (n : ℝ) ^ (-B) := by
        rw [neg_add, Real.rpow_add n0, Real.rpow_neg_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos n2)
          (Real.rpow_nonneg n0.le _)
      calc (n : ℝ) ^ (-(B + 1)) * (∑ x, (g (Sum.inl x) - m) ^ 2 + ∑ y, (g (Sum.inr y) - m) ^ 2)
          ≤ (1 / 2 * (n : ℝ) ^ (-B)) * (∑ x, (g (Sum.inl x) - m) ^ 2 + ∑ y, (g (Sum.inr y) - m) ^ 2) :=
            mul_le_mul_of_nonneg_right half T0
        _ = 1 / 2 * ((n : ℝ) ^ (-B) * (∑ x, (g (Sum.inl x) - m) ^ 2 + ∑ y, (g (Sum.inr y) - m) ^ 2)) := by ring
        _ ≤ 1 / 2 * ∑ x : {x // row x = s}, ∑ y : {y // col y = s},
              W x.1 y.1 * (g (Sum.inl x) - g (Sum.inr y)) ^ 2 := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ ≤ _ := by
            simp only [mul_sum]
            refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (Yge _ _) (sq_nonneg _)
    obtain ⟨Z, z0, zs, zr, zc, zb, zg⟩ := removal Ys bi Ex En Rm Tot hbal (n := n) (j := j) (d := d)
      (M := n ^ C) (cD := cD a' n) (B := B + 1) (D := D + 1) (b := bb a n) hn8 (by linarith) (by linarith)
      bb0 size deg d1 dn locY dM (fun x y => Yb _ _)
      (fun x hx => le_of_eq_of_le (by congr) (lossx x hx)) (fun y hy => le_of_eq_of_le (by congr) (lossy y hy))
      totx toty cTot gap
      (F0 := F0 a a' n) (H' := HH a a' D j n) (η := eta a a' B D j n) rfl hL.F0half rfl hL.loss le_rfl
      hL.etahalf
    have mx : ∀ x, x ∈ Ex ↔ x.1 ∈ F.image Prod.fst := fun x => by rw [hEx, mem_filter]; simp
    have my : ∀ y, y ∈ En ↔ y.1 ∈ F.image Prod.snd := fun y => by rw [hEn, mem_filter]; simp
    exact ⟨Z, z0, fun x y hz => ⟨mt (mx x).2 (zs x y hz).1, mt (my y).2 (zs x y hz).2.1, (zs x y hz).2.2⟩,
      fun x hx => zr x (mt (mx x).1 hx), fun y hy => zc y (mt (my y).1 hy),
      fun x y hx hy hr => zb x y (mt (mx x).1 hx) (mt (my y).1 hy) hr, zg⟩
  choose Zs z0 zs zr zc zb zg using blk
  set Z : V → V → ℝ := fun x y => if hxy : col y = row x then Zs (row x) ⟨x, rfl⟩ ⟨y, hxy⟩ else 0 with hZ
  have val : ∀ (s : S) (x : {x // row x = s}) (y : {y // col y = s}), Z x.1 y.1 = Zs s x y := by
    rintro s ⟨x, rfl⟩ ⟨y, hy⟩
    exact dif_pos hy
  have Zne : ∀ x y, Z x y ≠ 0 → col y = row x := fun x y hne => by
    by_contra c
    exact hne (dif_neg c)
  refine ⟨Z, ⟨fun x y => ?_, fun x y hne => ?_, fun x hx => ?_, fun y hy => ?_, fun x y hxy hx hy hr => ?_,
    fun s f g => ?_⟩⟩
  · by_cases c : col y = row x
    · rw [val (row x) ⟨x, rfl⟩ ⟨y, c⟩]; exact z0 _ _ _
    · show (0 : ℝ) ≤ Z x y
      simp only [hZ, dif_neg c, le_refl]
  · have c := Zne x y hne
    rw [val (row x) ⟨x, rfl⟩ ⟨y, c⟩] at hne
    exact ⟨c.symm, zs _ _ _ hne⟩
  · rw [sum_eq_sum_subtype (fun y => col y = row x) (Z x) fun y hy => Zne _ _ hy,
      ← zr (row x) ⟨x, rfl⟩ hx]
    exact sum_congr rfl fun y _ => val (row x) ⟨x, rfl⟩ y
  · rw [sum_eq_sum_subtype (fun x => row x = col y) (fun x => Z x y) fun x hx => (Zne _ _ hx).symm,
      ← zc (col y) ⟨y, rfl⟩ hy]
    exact sum_congr rfl fun x _ => val (col y) x ⟨y, rfl⟩
  · rw [val (row x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩]
    exact zb (row x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩ hx hy hr
  · obtain ⟨m, hm⟩ := zg s (fun x => f x.1) (fun y => g y.1)
    refine ⟨m, ?_⟩
    have l1 : (univ.filter fun x => row x = s ∧ x ∉ F.image Prod.fst) =
        (univ \ univ.filter fun x : {x // row x = s} => x.1 ∈ F.image Prod.fst).map
          (Function.Embedding.subtype _) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_sdiff, mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · intro hz
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
        exact ⟨⟨z, h1⟩, fun c => h2 (mem_filter.1 c).2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact mem_filter.2 ⟨mem_univ _, x.2, fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)⟩
    have l2 : (univ.filter fun y => col y = s ∧ y ∉ F.image Prod.snd) =
        (univ \ univ.filter fun y : {y // col y = s} => y.1 ∈ F.image Prod.snd).map
          (Function.Embedding.subtype _) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_sdiff, mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · intro hz
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
        exact ⟨⟨z, h1⟩, fun c => h2 (mem_filter.1 c).2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact mem_filter.2 ⟨mem_univ _, y.2, fun c => hy (mem_filter.2 ⟨mem_univ _, c⟩)⟩
    have ev : ∀ x y, Zs s x y = Z x.1 y.1 := fun x y => (val s x y).symm
    have ex : (n : ℝ) ^ (-((B + 1) + 1)) = (n : ℝ) ^ (-(B + 2)) := by congr 1; ring
    rw [l1, l2]
    simp only [sum_map, Function.Embedding.coe_subtype]
    simp only [ev, ex] at hm
    exact hm

/-- The law attached to one imposable set `F`. -/
lemma imposed_law {C₀ εm δ : ℝ} {j : ℕ} (hsys : System a a' B D nn n row col W)
    (hmain : MainAt (a / 2) (B + 2) (D + 2) C₀ εm nn n) {Y : V → V → ℝ} (hY : Nbhd W Y δ)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hL : Large a a' B D nn j n) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (ha' : 0 ≤ a') (haa : a' < a) (ha1 : a < 1) (hj : (B + 1) + 3 * (D + 1) ≤ a * j)
    {F : Finset (V × V)} (hF : Imposable row col F) (hFW : ∀ p ∈ F, W p.1 p.2 ≠ 0) :
    ∃ (π : Equiv.Perm V → ℝ) (Z : V → V → ℝ), CircuitLaw W π ∧
      (∀ x y, marg π x y = (if (x, y) ∈ F then 1 else 0) + Z x y) ∧
      (∀ x y, col x ≠ row x → row y ≠ col y → Z x y = 0) ∧
      (∀ x y, x ∈ F.image Prod.fst ∨ y ∈ F.image Prod.snd → Z x y = 0) ∧
      (∀ x y, ¬ (col x ≠ row x ∧ row y ≠ col y) → x ∉ F.image Prod.fst → y ∉ F.image Prod.snd →
        |Z x y - Y x y| ≤ eta a a' B D j n * Y x y) ∧
      -((Fintype.card V : ℝ) * (1 + |εm| + eta a a' B D j n + δ)) - F.card * (D * Real.log n)
        ≤ gent W π := by
  classical
  have h := hsys.toAnalytic
  have hn8 := hL.eight
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) < n := by linarith
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have W0 := h.nonneg
  have Ysupp := hY.ne_iff W0 (by linarith)
  obtain ⟨Z, hZ⟩ := removed_exists hsys hY hδ hδ2 hL hB hD ha' haa ha1 hj hF
  have est := estimates a a' B D j n (by omega) ha' haa ha1 hD hj
  set η := eta a a' B D j n with hη
  have η0 : 0 ≤ η := est.2.2.2.1
  have η2 : η ≤ 1 / 2 := hL.etahalf
  have Zdirect : ∀ x y, col x ≠ row x → row y ≠ col y → Z x y = 0 := fun x y hx hy => by
    by_contra c
    exact (hZ.supp x y c).2.2.2 ⟨hx, hy⟩
  have Zdom : ∀ x y, x ∈ F.image Prod.fst ∨ y ∈ F.image Prod.snd → Z x y = 0 := fun x y hxy => by
    by_contra c
    rcases hxy with c' | c'
    · exact (hZ.supp x y c).2.1 c'
    · exact (hZ.supp x y c).2.2.1 c'
  have Zclose : ∀ x y, Z x y ≠ 0 → |Z x y - Y x y| ≤ η * Y x y := fun x y c => by
    obtain ⟨h1, h2, h3, h4⟩ := hZ.supp x y c
    exact hZ.close x y h1 h2 h3 h4
  have Zup : ∀ x y, Z x y ≤ (1 + η) * ((1 + δ) * W x y) := fun x y => by
    have hbound : 0 ≤ (1 + η) * ((1 + δ) * W x y) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (W0 x y))
    by_cases c : Z x y = 0
    · rw [c]; exact hbound
    have h1 := (abs_le.1 (Zclose x y c)).2
    have h2 := mul_le_mul_of_nonneg_left (hY.upper x y) (show 0 ≤ 1 + η by linarith)
    nlinarith
  have ZW : ∀ x y, Z x y ≠ 0 → W x y ≠ 0 := fun x y c hw => by
    have h1 := Zup x y
    rw [hw, mul_zero, mul_zero] at h1
    exact c (le_antisymm h1 (hZ.nonneg x y))
  have Zlow : ∀ x y, Z x y ≠ 0 → W x y / 4 ≤ Z x y := fun x y c => by
    have h1 := (abs_le.1 (Zclose x y c)).1
    have h2 := mul_le_mul_of_nonneg_right η2 (hY.bisto.nonneg x y)
    have h3 := hY.lower x y
    have h4 := mul_le_mul_of_nonneg_right hδ2 (W0 x y)
    linarith
  have Z94 : ∀ x y, Z x y ≤ 9 / 4 * W x y := fun x y => by
    refine (Zup x y).trans ?_
    have h1 : (1 + η) * (1 + δ) ≤ 9 / 4 := by nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (W0 x y)
  -- contraction
  obtain ⟨c⟩ := exists_contraction F hF.matching hF.acyclic
  set row' : {x // x ∉ F.image Prod.fst} → S := fun x => row x.1 with hrow'
  set col' : {y // y ∉ F.image Prod.snd} → S := fun y => col y.1 with hcol'
  set Z' : {x // x ∉ F.image Prod.fst} → {y // y ∉ F.image Prod.snd} → ℝ := fun x y => Z x.1 y.1 with hZ'
  have sumC : ∀ x : V, ∀ G : V → ℝ, (∀ y, G y ≠ 0 → Z x y ≠ 0) →
      ∑ y, G y = ∑ y : {y // y ∉ F.image Prod.snd}, G y.1 := fun x G hG =>
    sum_eq_sum_subtype _ G fun y hy hc => hG y hy (Zdom x y (Or.inr hc))
  have sumR : ∀ y : V, ∀ G : V → ℝ, (∀ x, G x ≠ 0 → Z x y ≠ 0) →
      ∑ x, G x = ∑ x : {x // x ∉ F.image Prod.fst}, G x.1 := fun y G hG =>
    sum_eq_sum_subtype _ G fun x hx hc => hG x hx (Zdom x y (Or.inl hc))
  have hfR : ∀ (s : S) (G : V → ℝ), ∑ x ∈ univ.filter (fun x => row' x = s), G x.1
      = ∑ x ∈ univ.filter (fun x => row x = s ∧ x ∉ F.image Prod.fst), G x := by
    intro s G
    refine sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ e => Subtype.ext e)
      (fun x hx => ?_) (fun _ _ => rfl)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2, x.2⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      exact ⟨⟨x, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
  have hfC : ∀ (s : S) (G : V → ℝ), ∑ y ∈ univ.filter (fun y => col' y = s), G y.1
      = ∑ y ∈ univ.filter (fun y => col y = s ∧ y ∉ F.image Prod.snd), G y := by
    intro s G
    refine sum_bij (fun y _ => y.1) (fun y hy => ?_) (fun x _ y _ e => Subtype.ext e)
      (fun y hy => ?_) (fun _ _ => rfl)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2, y.2⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
      exact ⟨⟨y, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
  have h' : Analytic (a / 2) (B + 2) (D + 2) nn n row' col' Z' := by
    refine
      { nonneg := fun x y => hZ.nonneg _ _
        row_sum := fun x => ?_
        col_sum := fun y => ?_
        support := fun x y hxy => (hZ.supp _ _ hxy).1
        size := fun s => ?_
        gap := fun s f g => ?_
        floor := fun x y hxy => ?_
        localNorm := fun s E hE P Q hP hQ hPc hQc f g => ?_ }
    · rw [show ∑ y, Z' x y = ∑ y, Z x.1 y from (sumC x.1 (Z x.1) fun _ hy => hy).symm]
      exact hZ.row_sum _ x.2
    · rw [show ∑ x, Z' x y = ∑ x, Z x y.1 from (sumR y.1 (fun x => Z x y.1) fun _ hx => hx).symm]
      exact hZ.col_sum _ y.2
    · have hle : (univ.filter fun x => row' x = s).card ≤ (univ.filter fun x => row x = s).card := by
        refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
        simp only [hrow', coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        exact hx
      have hpow : (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 2) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      rcases Nat.eq_zero_or_pos (univ.filter fun x => row' x = s).card with c0 | c0
      · rw [c0, Nat.cast_zero, Real.log_zero]; exact Real.rpow_nonneg n0.le _
      refine le_trans (Real.log_le_log (by exact_mod_cast c0) (Nat.cast_le.2 hle)) ((h.size s).trans hpow)
    · set f0 : V → ℝ := fun x => if hx : x ∉ F.image Prod.fst then f ⟨x, hx⟩ else 0 with hf0
      set g0 : V → ℝ := fun y => if hy : y ∉ F.image Prod.snd then g ⟨y, hy⟩ else 0 with hg0
      have ef : ∀ x : {x // x ∉ F.image Prod.fst}, f x = f0 x.1 := fun x => by simp only [hf0, dif_pos x.2]
      have eg : ∀ y : {y // y ∉ F.image Prod.snd}, g y = g0 y.1 := fun y => by simp only [hg0, dif_pos y.2]
      obtain ⟨m, hm⟩ := hZ.gap s f0 g0
      refine ⟨m, ?_⟩
      simp only [ef, eg, hZ']
      rw [hfR s fun x => (f0 x - m) ^ 2, hfC s fun y => (g0 y - m) ^ 2,
        hfR s fun x => ∑ y ∈ univ.filter (fun y => col' y = s), Z x y.1 * (f0 x - g0 y.1) ^ 2]
      refine hm.trans_eq (sum_congr rfl fun x _ => ?_)
      exact (hfC s fun y => Z x y * (f0 x - g0 y) ^ 2).symm
    · have c0 : Z x.1 y.1 ≠ 0 := hxy
      have hw := h.floor _ _ (ZW _ _ c0)
      refine le_trans ?_ (Zlow _ _ c0)
      have e : (n : ℝ) ^ (-(D + 2)) = (n : ℝ) ^ (-D) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [neg_add, Real.rpow_add n0, Real.rpow_neg n0.le 2]
      have h4 : ((n : ℝ) ^ (2 : ℝ))⁻¹ ≤ 1 / 4 := by
        rw [Real.rpow_two, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      rw [e]
      refine (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg n0.le _)).trans ?_
      linarith
    · have key := h.localNorm s E hE (P.map (Function.Embedding.subtype _)) (Q.map (Function.Embedding.subtype _))
        (fun x hx => by
          obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
          exact hP z hz)
        (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
          exact hQ z hz)
        (by rwa [card_map]) (by rwa [card_map])
      set f0 : V → ℝ := fun x => if hx : x ∉ F.image Prod.fst then |f ⟨x, hx⟩| else 0 with hf0
      set g0 : V → ℝ := fun y => if hy : y ∉ F.image Prod.snd then |g ⟨y, hy⟩| else 0 with hg0
      have ef : ∀ x : {x // x ∉ F.image Prod.fst}, f0 x.1 = |f x| := fun x => by simp only [hf0, dif_pos x.2]
      have eg : ∀ y : {y // y ∉ F.image Prod.snd}, g0 y.1 = |g y| := fun y => by simp only [hg0, dif_pos y.2]
      have h1 := key f0 g0
      simp only [sum_map, Function.Embedding.coe_subtype, ef, eg, sq_abs] at h1
      set X := ∑ x ∈ P, ∑ y ∈ Q, W x.1 y.1 * |f x| * |g y| with hX
      have hX0 : 0 ≤ X := sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (W0 _ _) (abs_nonneg _)) (abs_nonneg _)
      have habs : |∑ x ∈ P, ∑ y ∈ Q, Z' x y * f x * g y| ≤ 9 / 4 * X := by
        rw [hX]
        simp only [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ Z' x y from hZ.nonneg _ _)]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Z94 x.1 y.1) (abs_nonneg (f x)))
          (abs_nonneg (g y))
        exact h3.trans_eq (by ring)
      have hFG : 0 ≤ (∑ x ∈ P, f x ^ 2) * ∑ y ∈ Q, g y ^ 2 :=
        mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      calc (∑ x ∈ P, ∑ y ∈ Q, Z' x y * f x * g y) ^ 2 ≤ (9 / 4 * X) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (9 / 4) ^ 2 * X ^ 2 := by ring
        _ ≤ (9 / 4) ^ 2 * (((n : ℝ) ^ (-a)) ^ 2 * (∑ x ∈ P, f x ^ 2) * ∑ y ∈ Q, g y ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (9 / 4 * (n : ℝ) ^ (-a)) ^ 2 * ((∑ x ∈ P, f x ^ 2) * ∑ y ∈ Q, g y ^ 2) := by ring
        _ ≤ ((n : ℝ) ^ (-(a / 2))) ^ 2 * ((∑ x ∈ P, f x ^ 2) * ∑ y ∈ Q, g y ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (mul_nonneg (by norm_num) (Real.rpow_nonneg n0.le _)) hL.norm 2) hFG
        _ = _ := by ring
  -- arcs of the matching
  have arcβ : ∀ x y, (x, y) ∈ F → ∃ hx : x ∈ F.image Prod.fst, (c.β ⟨x, hx⟩).1 = y := by
    intro x y hxy
    have hx : x ∈ F.image Prod.fst := mem_dom.2 ⟨y, hxy⟩
    exact ⟨hx, (hF.matching _ (c.arc ⟨x, hx⟩) _ hxy).1 rfl⟩
  have hloop : ∀ y, Z' (c.τ y) y = 0 := by
    intro y
    by_contra hne
    have hne' : Z (c.τ y).1 y.1 ≠ 0 := hne
    have hp := c.path y.1
    rw [← c.τ_eq] at hp
    rcases Relation.ReflTransGen.cases_head hp with e | ⟨z, hz, -⟩
    · rw [← e] at hne'
      exact ZW _ _ hne' (hsys.diag _)
    · rcases Relation.ReflTransGen.cases_tail hp with e | ⟨w, -, hw⟩
      · exact y.2 (mem_img.2 (by
          rcases Relation.ReflTransGen.cases_tail hp with e' | ⟨w, -, hw⟩
          · exact absurd (mem_dom.2 ⟨z, hz⟩) (e' ▸ (c.τ y).2)
          · exact ⟨w, e ▸ hw⟩))
      · exact hne' (Zdirect _ _ (Ne.symm (hF.direct _ _ hw).2.1) (hF.direct _ _ hz).1.symm)
  have hdir : ∀ x y, col' (c.τ.symm x) ≠ row' x → row' (c.τ y) ≠ col' y → Z' x y = 0 := by
    intro x y hx hy
    refine Zdirect x.1 y.1 ?_ ?_
    · have hp := c.path (c.τ.symm x).1
      rw [← c.τ_eq, Equiv.apply_symm_apply] at hp
      rcases Relation.ReflTransGen.cases_tail hp with e | ⟨w, -, hw⟩
      · intro hc
        apply hx
        show col (c.τ.symm x).1 = row x.1
        rw [← e]; exact hc
      · have := hF.direct _ _ hw
        exact Ne.symm this.2.1
    · have hp := c.path y.1
      rw [← c.τ_eq] at hp
      rcases Relation.ReflTransGen.cases_head hp with e | ⟨z, hz, -⟩
      · intro hc
        apply hy
        show row (c.τ y).1 = col y.1
        rw [← e]; exact hc
      · exact Ne.symm (hF.direct _ _ hz).1
  have hconn : (blockGraph row' col' c.τ).Preconnected := by
    rw [← c.graph_eq]
    exact hF.connected
  obtain ⟨ν, hν⟩ := path_law hmain (show 1 ≤ n by omega) (show 1 ≤ D + 2 by linarith) (Fintype.card S)
    _ _ S row' col' Z' c.τ rfl h' hloop hdir hconn
  set G : ({x // x ∉ F.image Prod.fst} ≃ {y // y ∉ F.image Prod.snd}) → Equiv.Perm V :=
    fun σ => glue c.β σ with hG
  have hGinj : Function.Injective G := fun _ _ e => (glue_injective e).2
  have Gpos : ∀ σ x (hx : x ∈ F.image Prod.fst), G σ x = (c.β ⟨x, hx⟩).1 := fun σ x hx =>
    glue_pos (p := fun z => z ∈ F.image Prod.fst) c.β σ hx
  have Gneg : ∀ σ x (hx : x ∉ F.image Prod.fst), G σ x = (σ ⟨x, hx⟩).1 := fun σ x hx =>
    glue_neg (p := fun z => z ∈ F.image Prod.fst) c.β σ hx
  have hcircuit : ∀ σ, IsCircuit (σ.trans c.τ) → IsCircuit (G σ) := by
    intro σ hσ
    set ρ := G σ with hρ
    have reach : ∀ x, ∃ z : {x // x ∉ F.image Prod.fst}, ρ.SameCycle x z.1 ∧ z = c.exit x := by
      intro x
      have : ∀ {u v}, Relation.ReflTransGen (Arc F) u v → ρ.SameCycle u v := by
        intro u v huv
        induction huv with
        | refl => exact Equiv.Perm.SameCycle.refl _ _
        | tail _ harc ih =>
          obtain ⟨hx, e⟩ := arcβ _ _ harc
          refine ih.trans ⟨1, ?_⟩
          rw [zpow_one, hρ, Gpos σ _ hx]
          exact e
      exact ⟨c.exit x, this (c.path x), rfl⟩
    have hnext : ∀ x : {x // x ∉ F.image Prod.fst}, ρ.SameCycle x.1 ((σ.trans c.τ) x).1 := by
      intro x
      have h1 : ρ.SameCycle x.1 (σ x).1 := ⟨1, by rw [zpow_one, hρ, Gneg σ _ x.2]⟩
      obtain ⟨z, h2, rfl⟩ := reach (σ x).1
      have e : (σ.trans c.τ) x = c.exit (σ x).1 := c.τ_eq (σ x)
      rw [e]
      exact h1.trans h2
    have hout : ∀ x y : {x // x ∉ F.image Prod.fst}, ρ.SameCycle x.1 y.1 := by
      intro x y
      obtain ⟨k, hk⟩ := (hσ x y).exists_nat_pow_eq
      have : ∀ k : ℕ, ρ.SameCycle x.1 (((σ.trans c.τ) ^ k : Equiv.Perm _) x).1 := by
        intro k
        induction k with
        | zero => exact Equiv.Perm.SameCycle.refl _ _
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.trans (hnext _)
      exact hk ▸ this k
    intro x y
    obtain ⟨z, hz, -⟩ := reach x
    obtain ⟨w, hw, -⟩ := reach y
    exact (hz.trans (hout z w)).trans hw.symm
  -- the law
  have hlaw : CircuitLaw W (push G ν) := by
    refine ⟨push_nonneg G hν.nonneg, by rw [sum_push]; exact hν.sum_one, fun ρ hρ => ?_⟩
    obtain ⟨σ, rfl, hσ⟩ := push_ne_zero hρ
    obtain ⟨h1, h2⟩ := hν.supp σ hσ
    refine ⟨hcircuit σ h2, fun x => ?_⟩
    by_cases hx : x ∈ F.image Prod.fst
    · rw [Gpos σ x hx]
      have harc : Arc F x (c.β ⟨x, hx⟩).1 := c.arc ⟨x, hx⟩
      exact hFW _ harc
    · rw [Gneg σ x hx]
      exact ZW _ _ (h1 ⟨x, hx⟩)
  have hmarg : ∀ x y, marg (push G ν) x y = (if (x, y) ∈ F then 1 else 0) + Z x y := by
    intro x y
    unfold marg
    rw [prob_push]
    by_cases hx : x ∈ F.image Prod.fst
    · have e : ((x, y) ∈ F) ↔ (c.β ⟨x, hx⟩).1 = y :=
        ⟨fun hxy => (arcβ x y hxy).2, fun e => e ▸ c.arc ⟨x, hx⟩⟩
      rw [Zdom x y (Or.inl hx), add_zero]
      rw [prob_iff ν (F := fun _ => (x, y) ∈ F) fun σ => by rw [Gpos σ x hx]; exact e.symm]
      unfold prob
      split_ifs with hm
      · exact hν.sum_one
      · exact sum_const_zero
    · have hm : (x, y) ∉ F := fun hxy => hx (mem_dom.2 ⟨y, hxy⟩)
      rw [if_neg hm, zero_add, prob_iff ν (F := fun σ => (σ ⟨x, hx⟩).1 = y) fun σ => by rw [Gneg σ x hx]]
      by_cases hy : y ∈ F.image Prod.snd
      · rw [Zdom x y (Or.inr hy)]
        unfold prob
        exact sum_eq_zero fun σ _ => if_neg fun e => (σ _).2 (e ▸ hy)
      · have key := hν.marginal ⟨x, hx⟩ ⟨y, hy⟩
        refine Eq.trans (prob_iff ν fun σ => ?_) key
        exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  refine ⟨push G ν, Z, hlaw, hmarg, Zdirect, Zdom,
    fun x y hr hx hy => ?_, ?_⟩
  · by_cases hxy : row x = col y
    · exact hZ.close x y hxy hx hy hr
    · have z : Z x y = 0 := by
        by_contra c'
        exact hxy (hZ.supp x y c').1
      have y0 : Y x y = 0 := by
        by_contra c'
        exact hxy (h.support _ _ ((Ysupp x y).1 c'))
      rw [z, y0]
      simp
  · have hent := hν.ent
    rw [← sum_negMulLog_push hGinj ν] at hent
    have eM : ∑ x, ∑ y, Real.negMulLog (Z' x y) = ∑ x, ∑ y, Real.negMulLog (Z x y) := by
      have ne : ∀ x y, Real.negMulLog (Z x y) ≠ 0 → Z x y ≠ 0 := fun x y hne h0 => hne (by simp [h0])
      rw [sum_eq_sum_subtype (fun x => x ∉ F.image Prod.fst) (fun x => ∑ y, Real.negMulLog (Z x y))
        fun x hx hc => by
          refine hx (sum_eq_zero fun y _ => ?_)
          rw [Zdom x y (Or.inl hc), Real.negMulLog_zero]]
      refine sum_congr rfl fun x _ => ?_
      exact (sumC x.1 (fun y => Real.negMulLog (Z x.1 y)) fun y hy => ne _ _ hy).symm
    have sumZ : ∑ x, ∑ y, Z x y = Fintype.card {x // x ∉ F.image Prod.fst} := by
      rw [sum_eq_sum_subtype (fun x => x ∉ F.image Prod.fst) (fun x => ∑ y, Z x y) fun x hx hc => by
        exact hx (sum_eq_zero fun y _ => Zdom x y (Or.inl hc))]
      rw [sum_congr rfl fun (x : {x // x ∉ F.image Prod.fst}) _ => hZ.row_sum x.1 x.2]
      simp
    have eF : ∑ x, ∑ y, (if (x, y) ∈ F then (1 : ℝ) else 0) * Real.log (W x y)
        = ∑ p ∈ F, Real.log (W p.1 p.2) := by
      rw [← Fintype.sum_prod_type' fun x y => (if (x, y) ∈ F then (1 : ℝ) else 0) * Real.log (W x y)]
      simp [ite_mul, sum_ite_mem]
    have hFlog : -(F.card * (D * Real.log n)) ≤ ∑ p ∈ F, Real.log (W p.1 p.2) := by
      rw [← mul_neg, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      have hw : W p.1 p.2 ≠ 0 := hFW p hp
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos n0 _) (h.floor _ _ hw)
      rw [Real.log_rpow n0] at h1
      linarith
    have cross : -((Fintype.card V : ℝ) * (η + δ))
        ≤ ∑ x, ∑ y, (Real.negMulLog (Z x y) + Z x y * Real.log (W x y)) := by
      have pt : ∀ x y, -(Z x y * (η + δ)) ≤ Real.negMulLog (Z x y) + Z x y * Real.log (W x y) := by
        intro x y
        by_cases c0 : Z x y = 0
        · simp [c0]
        have zp : 0 < Z x y := lt_of_le_of_ne (hZ.nonneg x y) (Ne.symm c0)
        have wp : 0 < W x y := lt_of_le_of_ne (W0 x y) (Ne.symm (ZW _ _ c0))
        have h1 : Real.log (Z x y) ≤ η + δ + Real.log (W x y) := by
          have h2 := Real.log_le_log zp (Zup x y)
          rw [Real.log_mul (by linarith) (mul_pos (by linarith) wp).ne',
            Real.log_mul (by linarith) wp.ne'] at h2
          have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
          have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
          linarith
        have h5 := mul_le_mul_of_nonneg_left h1 zp.le
        unfold Real.negMulLog
        nlinarith
      refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ => pt x y)
      simp only [sum_neg_distrib, ← sum_mul]
      rw [sumZ]
      refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by linarith))
      exact_mod_cast Fintype.card_subtype_le _
    have hRV : (Fintype.card {x // x ∉ F.image Prod.fst} : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.card_subtype_le _
    have hR : (Fintype.card {x // x ∉ F.image Prod.fst} : ℝ) + εm * Fintype.card {x // x ∉ F.image Prod.fst}
        ≤ Fintype.card V * (1 + |εm|) := by
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self εm)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card {x // x ∉ F.image Prod.fst}))
      have h2 := mul_le_mul_of_nonneg_left hRV (abs_nonneg εm)
      nlinarith
    have eg : gent W (push G ν) = (∑ ρ, Real.negMulLog (push G ν ρ))
        + (∑ p ∈ F, Real.log (W p.1 p.2)) + ∑ x, ∑ y, Z x y * Real.log (W x y) := by
      unfold gent
      rw [add_assoc]
      congr 1
      rw [← eF, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [margL_apply, hmarg]; ring
    rw [eg]
    rw [eM] at hent
    simp only [sum_add_distrib] at cross
    linarith

end Imposed

end Blocks.Direct
