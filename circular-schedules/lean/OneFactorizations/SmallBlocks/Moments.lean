module

public import OneFactorizations.Entropy.Counting
public import OneFactorizations.Common.Cells

@[expose] public section

/-!
# Moments of the number of factorizations with few colours
-/

namespace OneFactorizations.SmallBlocks

open Finset Equiv OneFactorizations OneFactorizations.Common
open scoped Classical

noncomputable section

variable {n k K : ℕ}

lemma mOn_univ (N : ℕ) : mOn (univ : Finset (Fin N)) = matchings N := by
  ext σ
  simp only [mem_mOn, matchings, mem_filter, mem_univ, true_and, iff_true, IsMatching]
  exact and_comm

/-- The error in the exponent of one avoidance factor. -/
def er (n K : ℕ) : ℝ := 5 * (K + 1) ^ 2 / (2 * n : ℕ)

/-- Avoidance estimate for the complement of a regular graph. -/
lemma reg_avoid (hn : 0 < n) {l : ℕ} (hl : l ≤ K) (hK : 8 * (K + 1) ≤ 2 * n)
    {H : SimpleGraph (Fin (2 * n))} (hH : H ∈ regs (2 * n) l) :
    Real.exp (-((l : ℝ) / 2) - er n K) * (matchings (2 * n)).card ≤ (Z Hᶜ : ℝ) ∧
      (Z Hᶜ : ℝ) ≤ Real.exp (-((l : ℝ) / 2) + er n K) * (matchings (2 * n)).card := by
  set E : Finset (Sym2 (Fin (2 * n))) := univ.filter fun e => e ∈ H.edgeSet with hE
  have mE : ∀ v w, s(v, w) ∈ E ↔ H.Adj v w := fun v w => by simp [hE]
  have hdeg : ∀ v, (univ.filter fun w => s(v, w) ∈ E).card = l := by
    intro v
    rw [← (Entropy.mem_regs.1 hH) v]
    unfold Entropy.deg
    congr 1
    ext w
    simp [mE]
  have hd : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    H.not_isDiag_of_mem_edgeSet (mem_filter.1 he).2
  have hZ : Z Hᶜ = (avE univ E).card := by
    unfold Z avE avB
    rw [mOn_univ]
    refine congrArg card ?_
    ext σ
    simp only [mem_filter]
    refine and_congr_right fun hσ => forall_congr' fun v => ?_
    have hm := Entropy.mem_matchings.1 hσ
    rw [SimpleGraph.compl_adj, mE]
    exact ⟨fun h => h.2, fun h => ⟨(hm.1 v).symm, h⟩⟩
  have h2 : 2 * E.card = 2 * n * l := by
    have h1 := H.sum_degrees_eq_twice_card_edges
    have e1 : ∀ v, H.degree v = l := by
      intro v
      rw [← hdeg v, ← H.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [mE]
    have e2 : H.edgeFinset = E := by
      ext e
      simp [hE]
    rw [sum_congr rfl fun v _ => e1 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      e2] at h1
    exact h1.symm
  have a := avoid_estimate (S := (univ : Finset (Fin (2 * n)))) (l := K) E hd
    (fun _ _ _ _ => mem_univ _) (fun v => le_trans (le_of_eq (by convert hdeg v)) hl)
    (by rw [card_univ, Fintype.card_fin]; exact hK)
  have hdiv : (E.card : ℝ) / (2 * n : ℕ) = (l : ℝ) / 2 := by
    have : (2 : ℝ) * E.card = 2 * n * l := by exact_mod_cast h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination this
  rw [card_univ, Fintype.card_fin, hdiv, mOn_univ, ← hZ] at a
  exact a

/-- Products of factors `A exp (-i/2 ± ε)`. -/
lemma sum_half (k : ℕ) : ∑ i ∈ range k, ((i : ℝ) / 2) = (k : ℝ) * (k - 1) / 4 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

lemma step_low {k : ℕ} {a ε P x y : ℝ} (ha : 0 ≤ a)
    (hP : a ^ k * Real.exp (-((k : ℝ) * (k - 1) / 4) - k * ε) ≤ P)
    (hy : P * (Real.exp (-((k : ℝ) / 2) - ε) * a) ≤ y) (hx : x = y) :
    a ^ (k + 1) * Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 4) -
      ((k + 1 : ℕ) : ℝ) * ε) ≤ x := by
  rw [hx]
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hP
    (mul_nonneg (Real.exp_pos _).le ha)) hy)
  have e : -(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 4) - ((k + 1 : ℕ) : ℝ) * ε
      = (-((k : ℝ) * (k - 1) / 4) - k * ε) + (-((k : ℝ) / 2) - ε) := by push_cast; ring
  rw [e, Real.exp_add, pow_succ]
  ring

/-- Sequential counting of the partial factorizations. -/
lemma card_facts_succ (n k : ℕ) : (facts (2 * n) (k + 1)).card
    = ∑ σ ∈ facts (2 * n) k, Z (colourGraph σ)ᶜ := by
  have e : (facts (2 * n) (k + 1)).card = ∑ σ : Fin k → Perm (Fin (2 * n)),
      ∑ x : Perm (Fin (2 * n)),
        if IsPartial (Fin.snoc (α := fun _ => Perm (Fin (2 * n))) σ x) then 1 else 0 := by
    unfold facts
    rw [card_filter, ← (Fin.snocEquiv fun _ => Perm (Fin (2 * n))).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    rfl
  rw [e]
  unfold facts
  rw [sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · unfold Z
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, matchings]
    rw [isPartial_snoc]
    simp only [hσ, true_and]
    refine and_congr_right fun hx => ?_
    change _ ↔ ∀ v, (rem σ).Adj v (x v)
    simp only [rem_adj hσ]
    exact ⟨fun h v => ⟨(hx.1 v).symm, fun i => h i v⟩, fun h i v => (h v).2 i⟩
  · refine sum_eq_zero fun x _ => if_neg fun h => hσ (isPartial_snoc.1 h).1

/-- Lower bound on the number of partial factorizations with `k` colours. -/
lemma facts_lower (hn : 0 < n) (hK : 8 * (K + 1) ≤ 2 * n) : ∀ k ≤ K,
    ((matchings (2 * n)).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 4) - k * er n K)
      ≤ (facts (2 * n) k).card := by
  intro k
  induction k with
  | zero =>
    intro _
    have : facts (2 * n) 0 = {fun i => i.elim0} := by
      ext F
      simp only [mem_facts, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0,
        fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    simp [this]
  | succ k ih =>
    intro hk
    have hk' : k ≤ K := by omega
    have hsum := card_facts_succ n k
    have hstep : ((facts (2 * n) k).card : ℝ) *
        (Real.exp (-((k : ℝ) / 2) - er n K) * (matchings (2 * n)).card)
          ≤ ((facts (2 * n) (k + 1)).card : ℝ) := by
      rw [hsum, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun σ hσ => ?_
      exact (reg_avoid hn hk' hK (colourGraph_mem_regs (mem_facts.1 hσ))).1
    exact step_low (Nat.cast_nonneg _) (ih hk') hstep rfl

/-- Upper bound on the number of partial factorizations with `k` colours. -/
lemma facts_upper (hn : 0 < n) (hK : 8 * (K + 1) ≤ 2 * n) : ∀ k ≤ K,
    ((facts (2 * n) k).card : ℝ)
      ≤ ((matchings (2 * n)).card : ℝ) ^ k *
        Real.exp (-((k : ℝ) * (k - 1) / 4) + k * er n K) := by
  intro k
  induction k with
  | zero =>
    intro _
    have : facts (2 * n) 0 = {fun i => i.elim0} := by
      ext F
      simp only [mem_facts, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0,
        fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    simp [this]
  | succ k ih =>
    intro hk
    have hk' : k ≤ K := by omega
    have hstep : ((facts (2 * n) (k + 1)).card : ℝ) ≤ (facts (2 * n) k).card *
        (Real.exp (-((k : ℝ) / 2) + er n K) * (matchings (2 * n)).card) := by
      rw [card_facts_succ, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun σ hσ => ?_
      exact (reg_avoid hn hk' hK (colourGraph_mem_regs (mem_facts.1 hσ))).2
    refine hstep.trans ((mul_le_mul_of_nonneg_right (ih hk')
      (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))).trans_eq ?_)
    have e : -(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 4) + ((k + 1 : ℕ) : ℝ) * er n K
        = (-((k : ℝ) * (k - 1) / 4) + k * er n K) + (-((k : ℝ) / 2) + er n K) := by
      push_cast; ring
    rw [e, Real.exp_add _ (-((k : ℝ) / 2) + er n K), pow_succ]
    ring

lemma zbar_bounds (hn : 0 < n) (hK : 8 * (K + 1) ≤ 2 * n) {i : ℕ} (hi : i < K) :
    Real.exp (-((i : ℝ) / 2) - er n K) * (matchings (2 * n)).card
        ≤ zbar (2 * n) (2 * n - (i + 1)) ∧
      zbar (2 * n) (2 * n - (i + 1))
        ≤ Real.exp (-((i : ℝ) / 2) + er n K) * (matchings (2 * n)).card := by
  have hid : i ≤ 2 * n - 1 := by omega
  have e : 2 * n - (i + 1) = 2 * n - 1 - i := by omega
  have hpos := Entropy.card_regs_pos hn hid
  have hsum : ∑ G ∈ regs (2 * n) (2 * n - 1 - i), (Z G : ℝ)
      = ∑ H ∈ regs (2 * n) i, (Z Hᶜ : ℝ) := by
    refine sum_nbij' (fun G => Gᶜ) (fun H => Hᶜ) (fun G hG => ?_) (fun H hH => ?_)
      (fun G _ => compl_compl G) (fun H _ => compl_compl H) (fun G _ => by rw [compl_compl])
    · have h := Entropy.compl_mem_regs hG
      rwa [show 2 * n - 1 - (2 * n - 1 - i) = i by omega] at h
    · exact Entropy.compl_mem_regs hH
  have hcard : (regs (2 * n) (2 * n - 1 - i)).card = (regs (2 * n) i).card :=
    (Entropy.card_regs_compl hid).symm
  have hc : (0 : ℝ) < (regs (2 * n) i).card := by exact_mod_cast hpos
  unfold zbar Emu
  rw [e, hsum, hcard, le_div_iff₀ hc, div_le_iff₀ hc, mul_comm _ ((regs (2 * n) i).card : ℝ),
    mul_comm _ ((regs (2 * n) i).card : ℝ), ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const,
    ← sum_const]
  exact ⟨sum_le_sum fun H hH => (reg_avoid hn hi.le hK hH).1,
    sum_le_sum fun H hH => (reg_avoid hn hi.le hK hH).2⟩

/-- The mean: `M_k P_k`. -/
def Xk (n k : ℕ) : ℝ := Pz (2 * n) k * (regs (2 * n) k).card

lemma Xk_lower (hn : 0 < n) (hK : 8 * (K + 1) ≤ 2 * n) (hk : k ≤ K) :
    ((matchings (2 * n)).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 4) - k * er n K)
      ≤ Xk n k := by
  have h : Xk n k = ∏ i ∈ range k, zbar (2 * n) (2 * n - (i + 1)) := by
    unfold Xk
    rw [Entropy.Pz_mul_card hn k (by omega)]
    refine prod_nbij' (fun i => i - 1) (fun i => i + 1) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    · simp only [mem_Icc, mem_range] at ha ⊢; omega
    · simp only [mem_Icc, mem_range] at ha ⊢; omega
    · simp at ha; omega
    · omega
    · simp only [mem_Icc] at ha
      rw [show a - 1 + 1 = a by omega]
  rw [h]
  have e1 : ((matchings (2 * n)).card : ℝ) ^ k *
      Real.exp (-((k : ℝ) * (k - 1) / 4) - k * er n K)
      = ∏ i ∈ range k, (Real.exp (-((i : ℝ) / 2) - er n K) * (matchings (2 * n)).card) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_sub_distrib,
      sum_neg_distrib, sum_half, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [e1]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    fun i hi => ?_
  rw [mem_range] at hi
  exact (zbar_bounds hn hK (by omega)).1

lemma facts_div_Xk (hn : 0 < n) (hK : 8 * (K + 1) ≤ 2 * n) (hk : k ≤ K) :
    Real.exp (-(2 * k * er n K)) ≤ ((facts (2 * n) k).card : ℝ) / Xk n k := by
  have hA : (0 : ℝ) < (matchings (2 * n)).card := by exact_mod_cast Entropy.card_matchings_pos hn
  have hX0 : 0 < Xk n k := lt_of_lt_of_le (mul_pos (pow_pos hA _) (Real.exp_pos _))
    (Xk_lower hn hK hk)
  have up : Xk n k ≤ ((matchings (2 * n)).card : ℝ) ^ k *
      Real.exp (-((k : ℝ) * (k - 1) / 4) + k * er n K) := by
    have h : Xk n k = ∏ i ∈ range k, zbar (2 * n) (2 * n - (i + 1)) := by
      unfold Xk
      rw [Entropy.Pz_mul_card hn k (by omega)]
      refine prod_nbij' (fun i => i - 1) (fun i => i + 1) (fun a ha => ?_) (fun a ha => ?_)
        (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
      · simp only [mem_Icc, mem_range] at ha ⊢; omega
      · simp only [mem_Icc, mem_range] at ha ⊢; omega
      · simp at ha; omega
      · omega
      · simp only [mem_Icc] at ha
        rw [show a - 1 + 1 = a by omega]
    have e1 : ((matchings (2 * n)).card : ℝ) ^ k *
        Real.exp (-((k : ℝ) * (k - 1) / 4) + k * er n K)
        = ∏ i ∈ range k, (Real.exp (-((i : ℝ) / 2) + er n K) * (matchings (2 * n)).card) := by
      rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_add_distrib,
        sum_neg_distrib, sum_half, sum_const, card_range, nsmul_eq_mul, mul_comm]
    rw [h, e1]
    refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
    · rw [mem_range] at hi
      exact le_trans (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (zbar_bounds hn hK (show i < K by omega)).1
    · rw [mem_range] at hi
      exact (zbar_bounds hn hK (by omega)).2
  rw [le_div_iff₀ hX0]
  refine (mul_le_mul_of_nonneg_left up (Real.exp_pos _).le).trans
    (le_trans (le_of_eq ?_) (facts_lower hn hK k hk))
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-! ## The second moment as a count -/

/-- Pairs of partial factorizations with the same union. -/
def twin (N k : ℕ) : Finset ((Fin k → Perm (Fin N)) × (Fin k → Perm (Fin N))) :=
  (facts N k ×ˢ facts N k).filter fun p => colourGraph p.1 = colourGraph p.2

lemma col_eq_fiber {N : ℕ} (G : SimpleGraph (Fin N)) :
    Col k G = ((facts N k).filter fun F => colourGraph F = G).card := by
  unfold Col facts
  rw [filter_filter]
  congr 1
  refine filter_congr fun F _ => and_congr_right fun hF => ?_
  constructor
  · intro h
    ext u v
    rw [colourGraph_adj hF, h]
  · rintro rfl u v
    exact colourGraph_adj hF u v

lemma sum_col {N : ℕ} : ∑ G ∈ regs N k, Col k G = (facts N k).card := by
  simp only [col_eq_fiber]
  exact (card_eq_sum_card_fiberwise fun F hF => colourGraph_mem_regs (mem_facts.1 hF)).symm

lemma sum_col_sq {N : ℕ} : ∑ G ∈ regs N k, Col k G ^ 2 = (twin N k).card := by
  have h : (twin N k).card = ∑ G ∈ regs N k,
      ((twin N k).filter fun p => colourGraph p.1 = G).card := by
    refine card_eq_sum_card_fiberwise fun p hp => ?_
    simp only [twin, mem_coe, mem_filter, mem_product] at hp
    exact colourGraph_mem_regs (mem_facts.1 hp.1.1)
  rw [h]
  refine sum_congr rfl fun G _ => ?_
  have : (twin N k).filter (fun p => colourGraph p.1 = G)
      = ((facts N k).filter fun F => colourGraph F = G) ×ˢ
        ((facts N k).filter fun F => colourGraph F = G) := by
    ext ⟨F, F'⟩
    simp only [twin, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  rw [this, card_product, col_eq_fiber, sq]

/-- The vertex sets of the `k²` cells. -/
def cells {N k : ℕ} (π : Fin N → Perm (Fin k)) (c : Fin k ×ₗ Fin k) : Finset (Fin N) :=
  cell π (ofLex c).1 (ofLex c).2

lemma card_Om_cells {N k : ℕ} (π : Fin N → Perm (Fin k)) :
    ((Om (cells π)).card : ℝ) = gaussW π := by
  unfold Om gaussW
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Fintype.prod_prod_type' (fun i j =>
    if Even (cell π i j).card then (((cell π i j).card - 1).doubleFactorial : ℝ) else 0)]
  refine Fintype.prod_equiv (ofLex : Fin k ×ₗ Fin k ≃ Fin k × Fin k) _ _ fun c => ?_
  change ((mOn (cells π c)).card : ℝ) = _
  rw [card_mOn]
  unfold cells
  split_ifs <;> simp

/-- Tuples of cell matchings without a common edge. -/
def GoodM {N k : ℕ} (π : Fin N → Perm (Fin k)) : Finset (Fin k ×ₗ Fin k → Perm (Fin N)) :=
  (Om (cells π)).filter fun τ =>
    ∀ a c, a < c → ∀ v ∈ cells π a, v ∈ cells π c → τ a v ≠ τ c v

lemma card_twin_le (N k : ℕ) :
    (twin N k).card ≤ ∑ π : Fin N → Perm (Fin k), (GoodM π).card := by
  set Ψ : (_ : Fin N → Perm (Fin k)) × (Fin k ×ₗ Fin k → Perm (Fin N)) →
      (Fin k → Fin N → Fin N) × (Fin k → Fin N → Fin N) := fun z =>
    (fun i v => z.2 (toLex (i, z.1 v i)) v, fun j v => z.2 (toLex ((z.1 v).symm j, j)) v)
  set co : (Fin k → Perm (Fin N)) × (Fin k → Perm (Fin N)) →
      (Fin k → Fin N → Fin N) × (Fin k → Fin N → Fin N) := fun p =>
    (fun i => ⇑(p.1 i), fun j => ⇑(p.2 j))
  have hco : Function.Injective co := by
    rintro ⟨F, F'⟩ ⟨G, G'⟩ h
    simp only [co, Prod.mk.injEq] at h ⊢
    exact ⟨funext fun i => DFunLike.coe_injective (congrFun h.1 i),
      funext fun i => DFunLike.coe_injective (congrFun h.2 i)⟩
  have hsub : (twin N k).image co ⊆ (univ.sigma fun π : Fin N → Perm (Fin k) => GoodM π).image Ψ := by
    intro q hq
    obtain ⟨⟨F, F'⟩, hp, rfl⟩ := mem_image.1 hq
    simp only [twin, mem_filter, mem_product, mem_facts] at hp
    obtain ⟨⟨hF, hF'⟩, hG⟩ := hp
    have ex : ∀ v i, ∃ j, F' j v = F i v := fun v i =>
      (colourGraph_adj hF' _ _).1 (hG ▸ (colourGraph_adj hF _ _).2 ⟨i, rfl⟩)
    choose g hg using ex
    have ginj : ∀ v, Function.Injective (g v) := by
      intro v i i' h
      by_contra hne
      exact hF.2 hne v (by rw [← hg v i, ← hg v i', h])
    set π : Fin N → Perm (Fin k) := fun v =>
      Equiv.ofBijective (g v) (Finite.injective_iff_bijective.1 (ginj v)) with hπ
    have hπa : ∀ v i, π v i = g v i := fun v i => rfl
    have mcell : ∀ c v, v ∈ cells π c ↔ F (ofLex c).1 v = F' (ofLex c).2 v := by
      intro c v
      unfold cells cell
      rw [mem_filter, hπa]
      simp only [mem_univ, true_and]
      constructor
      · intro h; rw [← h, hg]
      · intro h
        by_contra hne
        exact hF'.2 hne v (by rw [hg, h])
    have inv : ∀ c : Fin k ×ₗ Fin k, Function.Involutive fun v =>
        if v ∈ cells π c then F (ofLex c).1 v else v := by
      intro c v
      by_cases h : v ∈ cells π c
      · have h' : F (ofLex c).1 v ∈ cells π c := by
          rw [mcell] at h ⊢
          rw [(hF.1 _).2 v, h, (hF'.1 _).2 v]
        simp only [h, h', if_true]
        exact (hF.1 _).2 v
      · simp only [h, if_false]
    set τ : Fin k ×ₗ Fin k → Perm (Fin N) := fun c => (inv c).toPerm _ with hτ
    have τa : ∀ c v, τ c v = if v ∈ cells π c then F (ofLex c).1 v else v := fun c v => rfl
    refine mem_image.2 ⟨⟨π, τ⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_Om.2 fun c => ?_, ?_⟩⟩,
      ?_⟩
    · rw [mem_mOn]
      refine ⟨fun v => inv c v, fun v => ?_⟩
      rw [τa]
      by_cases h : v ∈ cells π c
      · rw [if_pos h]; exact iff_of_true ((hF.1 _).1 v) h
      · rw [if_neg h]; exact iff_of_false (fun k => k rfl) h
    · intro a c hac v ha hc
      rw [τa, τa, if_pos ha, if_pos hc]
      refine hF.2 (fun h => hac.ne ?_) v
      have h1 := (mcell a v).1 ha
      have h2 := (mcell c v).1 hc
      have h3 : (ofLex a).2 = (ofLex c).2 := by
        by_contra hne
        exact hF'.2 hne v (by rw [← h1, ← h2, h])
      exact ofLex.injective (Prod.ext h h3)
    · refine Prod.ext (funext fun i => funext fun v => ?_) (funext fun j => funext fun v => ?_)
      · have h : v ∈ cells π (toLex (i, π v i)) := by
          exact mem_filter.2 ⟨mem_univ _, rfl⟩
        change τ (toLex (i, π v i)) v = F i v
        rw [τa, if_pos h]; rfl
      · have h : v ∈ cells π (toLex ((π v).symm j, j)) := by
          exact mem_filter.2 ⟨mem_univ _, (π v).apply_symm_apply j⟩
        change τ (toLex ((π v).symm j, j)) v = F' j v
        rw [τa, if_pos h]
        have := (mcell _ _).1 h
        exact this
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hco, card_sigma] at h1
  exact h1

/-! ## Typical cells -/

/-- Ordered pairs of compatible cells, counted once per unordered pair. -/
lemma card_compat (k : ℕ) :
    2 * (((univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card)
      = (k * k - k) ^ 2 := by
  set P := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2 with hP
  have h1 : P.card = (k * k - k) ^ 2 := by
    have e : (k * k - k) ^ 2 = ((univ : Finset (Fin k)).offDiag ×ˢ
        (univ : Finset (Fin k)).offDiag).card := by
      rw [card_product, offDiag_card, card_univ, Fintype.card_fin, sq]
    rw [e]
    refine card_bij' (fun p _ => (((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)))
      (fun q _ => (toLex (q.1.1, q.2.1), toLex (q.1.2, q.2.2)))
      (fun p hp => ?_) (fun q hq => ?_) (fun p _ => rfl) (fun q _ => rfl)
    · rw [hP, mem_filter] at hp
      simpa [mem_offDiag] using hp.2
    · rw [hP, mem_filter]
      simpa [mem_offDiag] using hq
  set Q := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2 with hQ
  have e1 : P.filter (fun p => p.1 < p.2) = Q := by
    rw [hP, hQ, filter_filter]
    exact filter_congr fun p _ => and_comm
  have e2 : (P.filter fun p => ¬ p.1 < p.2).card = Q.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => rfl) (fun p _ => rfl)
    · rw [hP, mem_filter, mem_filter] at hp
      rw [hQ, mem_filter]
      refine ⟨mem_univ _, lt_of_le_of_ne (le_of_not_gt hp.2) fun h => hp.1.2.1 ?_,
        hp.1.2.1.symm, hp.1.2.2.symm⟩
      change p.2 = p.1 at h
      rw [h]
    · rw [hQ, mem_filter] at hp
      rw [hP, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, hp.2.2.1.symm, hp.2.2.2.symm⟩, not_lt.2 hp.2.1.le⟩
  have h2 := card_filter_add_card_filter_not (s := P) (fun p => p.1 < p.2)
  rw [e1, e2, h1] at h2
  omega

set_option maxHeartbeats 1600000 in
-- one long chain of elementary estimates
/-- **The second moment for typical cells.** -/
lemma good_le {N k : ℕ} (π : Fin N → Perm (Fin k)) {δ : ℝ} (hk : 2 ≤ k)
    (hN : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h1 : ∀ i j, |((cell π i j).card : ℝ) - N / k| ≤ δ * (N / k))
    (h2 : ∀ i i' j j', i ≠ i' → j ≠ j' →
      (N : ℝ) / (k * (k - 1)) * (1 - δ) ≤ ((cell π i j ∩ cell π i' j').card : ℝ)) :
    ((GoodM π).card : ℝ) ≤ Real.exp (-((k : ℝ) ^ 2 / 4) + (k : ℝ) ^ 2 *
      (δ + (k : ℝ) ^ 2 / N + 8 * k * (k ^ 2 + 1) / N + 4 * (k : ℝ) ^ 3 / N)) * gaussW π := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hKc : (Fintype.card (Fin k ×ₗ Fin k) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  set μ : ℝ := (N : ℝ) / (2 * k) with hμ
  set η : ℝ := 8 * k * (k ^ 2 + 1) / N with hη
  set θ : ℝ := 4 * (k : ℝ) ^ 3 / N with hθ
  set T : ℝ := (N : ℝ) / (k * (k - 1)) * (1 - δ) with hT
  have hsize : ∀ c : Fin k ×ₗ Fin k, (N : ℝ) / k * (1 - δ) ≤ (cells π c).card ∧
      ((cells π c).card : ℝ) ≤ N / k * (1 + δ) := by
    intro c
    have := abs_le.1 (h1 (ofLex c).1 (ofLex c).2)
    unfold cells
    constructor <;> linarith [this.1, this.2]
  have hμS : ∀ c : Fin k ×ₗ Fin k, μ ≤ (cells π c).card := by
    intro c
    refine le_trans ?_ (hsize c).1
    have e : μ = (N : ℝ) / k * (1 / 2) := by rw [hμ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hμ8 : 8 * ((k : ℝ) ^ 2 + 1) ≤ μ := by
    rw [hμ, le_div_iff₀ (by positivity)]
    linarith
  have hμ2 : 2 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) ≤ μ := by
    rw [hKc]; nlinarith
  have hm : ∀ c : Fin k ×ₗ Fin k, 8 * (Fintype.card (Fin k ×ₗ Fin k) + 1) ≤ (cells π c).card := by
    intro c
    have h := hμ8.trans (hμS c)
    rw [← hKc] at h
    exact_mod_cast h
  have hdis := card_disjoint_le (S := cells π) hm hμ2 hμS (GoodM π) (filter_subset _ _)
    (fun τ hτ => (mem_filter.1 hτ).2)
  rw [card_Om_cells] at hdis
  have hW : 0 ≤ gaussW π := by rw [← card_Om_cells]; positivity
  refine hdis.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW)
  have eθ : 1 - 2 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) / μ = 1 - θ := by
    rw [hKc, hμ, hθ]; field_simp; ring
  rw [eθ]
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hN0]; nlinarith
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hN0]; nlinarith
  have hT1 : 1 ≤ T := by
    have e : (N : ℝ) / (k * (k - 1)) * (1 / 2) ≤ T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine le_trans ?_ e
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    nlinarith
  have hTinv : 1 / T ≤ 2 * ((k : ℝ) ^ 2 / N) := by
    have e : (N : ℝ) / (2 * k ^ 2) ≤ T := by
      have a1 : (N : ℝ) / k ^ 2 ≤ N / (k * (k - 1)) :=
        div_le_div_of_nonneg_left hN0.le (by positivity) (by nlinarith)
      have a2 : (N : ℝ) / (2 * k ^ 2) = N / k ^ 2 * (1 / 2) := by ring
      rw [a2]
      exact mul_le_mul a1 (by linarith) (by norm_num) (by positivity)
    have a3 := one_div_le_one_div_of_le (by positivity) e
    rwa [one_div_div, mul_div_assoc] at a3
  -- one compatible pair
  set w : ℝ := (1 - 1 / T) * ((1 - δ) ^ 2 / (1 + δ) ^ 2) * (1 - η) ^ 2 * (1 - θ) ^ 2 /
    (2 * ((k : ℝ) - 1) ^ 2) with hw
  have hlo : ∀ c : Fin k ×ₗ Fin k, (k : ℝ) / (N * (1 + δ)) * (1 - η) ≤ lo (cells π) c := by
    intro c
    set s : ℝ := ((cells π c).card : ℝ) with hs
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith [sq_nonneg (k : ℝ)]) (hμS c)
    have e : lo (cells π) c = 1 / s * (1 - 4 * ((k : ℝ) ^ 2 + 1) / s) := by
      unfold lo; rw [← hs, hKc]; field_simp
    rw [e]
    have a1 : (k : ℝ) / (N * (1 + δ)) ≤ 1 / s := by
      have e2 : (k : ℝ) / (N * (1 + δ)) = 1 / (N / k * (1 + δ)) := by field_simp
      rw [e2]
      exact one_div_le_one_div_of_le hs0 (hsize c).2
    have a2 : 4 * ((k : ℝ) ^ 2 + 1) / s ≤ η := by
      have e2 : η = 4 * ((k : ℝ) ^ 2 + 1) / μ := by rw [hη, hμ]; field_simp; ring
      rw [e2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hμS c)
    exact mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have hterm : ∀ a c : Fin k ×ₗ Fin k, (ofLex a).1 ≠ (ofLex c).1 → (ofLex a).2 ≠ (ofLex c).2 →
      w ≤ ((cells π a ∩ cells π c).card.choose 2 : ℝ) *
        (lo (cells π) a * lo (cells π) c * (1 - θ) ^ 2) := by
    intro a c hi hj
    have ht : T ≤ ((cells π a ∩ cells π c).card : ℝ) := h2 _ _ _ _ hi hj
    have hchoose : T * (T - 1) / 2 ≤ ((cells π a ∩ cells π c).card.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      have := mul_le_mul ht (show T - 1 ≤ ((cells π a ∩ cells π c).card : ℝ) - 1 by linarith)
        (by linarith) (Nat.cast_nonneg _)
      linarith
    have hl0 : 0 ≤ (k : ℝ) / (N * (1 + δ)) * (1 - η) :=
      mul_nonneg (by positivity) (by linarith)
    have hll := mul_le_mul (hlo a) (hlo c) hl0 (hl0.trans (hlo a))
    have hprod := mul_le_mul hchoose
      (mul_le_mul_of_nonneg_right hll (sq_nonneg (1 - θ)))
      (mul_nonneg (mul_nonneg hl0 hl0) (sq_nonneg _)) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) hprod
    have hT0 : T ≠ 0 := by linarith
    have hd1 : (1 : ℝ) + δ ≠ 0 := by linarith
    have eT : T * (T - 1) / 2 = T ^ 2 * (1 - 1 / T) / 2 := by field_simp
    rw [eT, hw]
    generalize (1 : ℝ) - 1 / T = u
    rw [hT]
    field_simp
  have hw0 : 0 ≤ w := by
    have : 0 ≤ 1 - 1 / T := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hT1
    rw [hw]; positivity
  set Q := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2 with hQ
  have hsum : (Q.card : ℝ) * w ≤ ∑ p ∈ (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter
      (fun p => p.1 < p.2), ((cells π p.1 ∩ cells π p.2).card.choose 2 : ℝ) *
        (lo (cells π) p.1 * lo (cells π) p.2 * (1 - θ) ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun p hp => ?_) fun p _ _ => ?_)
    · have := (mem_filter.1 hp).2
      exact hterm p.1 p.2 this.2.1 this.2.2
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩
    · have l0 : ∀ c, 0 ≤ lo (cells π) c := fun c => lo_nonneg (hm c)
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (l0 _) (l0 _)) (sq_nonneg _))
  have hcard : (Q.card : ℝ) = (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 / 2 := by
    have h := card_compat k
    rw [← hQ] at h
    have hkk : k ≤ k * k := Nat.le_mul_self k
    have : (2 : ℝ) * Q.card = ((k : ℝ) * k - k) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℝ)) h
      simpa [Nat.cast_sub hkk] using this
    linear_combination this / 2
  have hfinal : (k : ℝ) ^ 2 / 4 - (k : ℝ) ^ 2 * (δ + (k : ℝ) ^ 2 / N + η + θ)
      ≤ (Q.card : ℝ) * w := by
    have e : (Q.card : ℝ) * w = (k : ℝ) ^ 2 / 4 *
        ((1 - 1 / T) * ((1 - δ) ^ 2 / (1 + δ) ^ 2) * (1 - η) ^ 2 * (1 - θ) ^ 2) := by
      rw [hcard, hw]; field_simp; ring
    rw [e]
    have b1 : 1 - 4 * δ ≤ (1 - δ) ^ 2 / (1 + δ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) hδ0, sq_nonneg δ]
    have b2 : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith [sq_nonneg η]
    have b3 : 1 - 2 * θ ≤ (1 - θ) ^ 2 := by nlinarith [sq_nonneg θ]
    have b4 : 0 ≤ 1 / T := div_nonneg zero_le_one (by linarith)
    have b5 : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; exact hT1
    have prod2 : ∀ x y a b : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ x → 1 - a ≤ x → 1 - b ≤ y →
        1 - (a + b) ≤ x * y := by
      intro x y a b hx hy0 hy hx0 ha hb
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
    have r1 : (1 - δ) ^ 2 / (1 + δ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have r0 : 0 ≤ (1 - δ) ^ 2 / (1 + δ) ^ 2 := by positivity
    have s1 : (1 - η) ^ 2 ≤ 1 := by nlinarith
    have s2 : (1 - θ) ^ 2 ≤ 1 := by nlinarith
    have p1 := prod2 (1 - 1 / T) _ (1 / T) (4 * δ) (by linarith) r0 r1 (by linarith) le_rfl b1
    have p2 := prod2 _ _ _ (2 * η) (mul_le_one₀ (by linarith) r0 r1) (sq_nonneg _) s1
      (mul_nonneg (by linarith) r0) p1 b2
    have p3 := prod2 _ _ _ (2 * θ) (mul_le_one₀ (mul_le_one₀ (by linarith) r0 r1) (sq_nonneg _) s1)
      (sq_nonneg _) s2 (mul_nonneg (mul_nonneg (by linarith) r0) (sq_nonneg _)) p2 b3
    have p4 := mul_le_mul_of_nonneg_left p3 (show (0 : ℝ) ≤ (k : ℝ) ^ 2 / 4 by positivity)
    refine le_trans ?_ p4
    have b6 : 1 / T + 4 * δ + 2 * η + 2 * θ ≤ 4 * (δ + (k : ℝ) ^ 2 / N + η + θ) := by
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 / N := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left b6 (show (0 : ℝ) ≤ (k : ℝ) ^ 2 / 4 by positivity)
    linarith
  linarith

end

end OneFactorizations.SmallBlocks
