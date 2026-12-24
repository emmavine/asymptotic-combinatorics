module

public import DenseHost.Inclusion.Motif
public import DenseHost.Inclusion.Rooted

@[expose] public section

/-!
# Lemma 9.1: small deviations of the motif counts give a small norm

This is the first of the three statements of `Section9`: `‖A_H/j - J/N‖^(2l) ≤ tr (A_H/j)^(2l) - 1`, and the closed
walks of length `2l` are sorted by the pattern of their repeated vertices.
-/

namespace DenseHost.Reference

open Finset Matrix Filter OneFactorizations DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

variable {N n g j : ℕ}

/-- The closed walks of length `n` of `H`. -/
def cwalks (H : SimpleGraph (Fin N)) (n : ℕ) [NeZero n] : Finset (Fin n → Fin N) :=
  univ.filter fun w => ∀ i, H.Adj (w i) (w (i + 1))

lemma pow_eq_paths (M : Matrix (Fin N) (Fin N) ℝ) : ∀ (n : ℕ) (u v : Fin N),
    (M ^ (n + 1)) u v =
      ∑ z : Fin n → Fin N, ∏ i : Fin (n + 1), M ((Fin.cons u z : Fin (n + 1) → Fin N) i)
        ((Fin.snoc z v : Fin (n + 1) → Fin N) i) := by
  intro n
  induction n with
  | zero =>
    intro u v
    simp [Fin.cons, Fin.snoc]
  | succ n ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, mul_sum]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
    simp only [Fin.consEquiv_apply]
    rw [Fin.prod_univ_succ (n := n + 1), ← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

lemma snoc_cons_next {n : ℕ} (u : Fin N) (z : Fin n → Fin N) (i : Fin (n + 1)) :
    (Fin.snoc z u : Fin (n + 1) → Fin N) i = (Fin.cons u z : Fin (n + 1) → Fin N) (i + 1) := by
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
  | cast i => rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

lemma trace_eq (M : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) :
    (M ^ (n + 1)).trace = ∑ w : Fin (n + 1) → Fin N, ∏ i, M (w i) (w (i + 1)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
  unfold Matrix.trace
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, pow_eq_paths]
  refine sum_congr rfl fun z _ => prod_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply]
  rw [snoc_cons_next]

/-- `tr (A_H/j)^n` counts the closed walks. -/
lemma trace_adj (H : SimpleGraph (Fin N)) (j n : ℕ) :
    (((j : ℝ)⁻¹ • adj H) ^ (n + 1)).trace = ((cwalks H (n + 1)).card : ℝ) / (j : ℝ) ^ (n + 1) := by
  rw [trace_eq, cwalks, card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun w _ => ?_
  have e : ∀ i, ((j : ℝ)⁻¹ • adj H) (w i) (w (i + 1)) =
      (j : ℝ)⁻¹ * (if H.Adj (w i) (w (i + 1)) then 1 else 0) := by
    intro i
    rw [Matrix.smul_apply, smul_eq_mul]
    unfold adj
    rw [Matrix.of_apply]
  simp only [e]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]
  by_cases h : ∀ i, H.Adj (w i) (w (i + 1))
  · rw [if_pos h, prod_eq_one fun i _ => if_pos (h i), mul_one, Nat.cast_one, one_div]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [if_neg h, prod_eq_zero (mem_univ i) (if_neg hi), mul_zero, Nat.cast_zero, zero_div]

/-- For a regular graph, `tr (A/j)^(2l) - 1` is the square of the Frobenius norm of `R^l`. -/
lemma frob_eq {H : SimpleGraph (Fin N)} (hH : IsRegular H j) (hj : 0 < j) (hN : 0 < N) (l m : ℕ) [NeZero m]
    (hm : m = 2 * l + 1 + 1) :
    ∑ u, ∑ v, ((DenseHost.centred H j) ^ (l + 1)) u v ^ 2 = ((cwalks H m).card : ℝ) / (j : ℝ) ^ m - 1 := by
  subst hm
  have hjr : (j : ℝ) ≠ 0 := by positivity
  have hNr : (N : ℝ) ≠ 0 := by positivity
  set B : Matrix (Fin N) (Fin N) ℝ := (j : ℝ)⁻¹ • adj H with hB
  set P : Matrix (Fin N) (Fin N) ℝ := of fun _ _ => (N : ℝ)⁻¹ with hP
  have hrow : ∀ u, ∑ v, B u v = 1 := by
    intro u
    have e : ∀ v, B u v = (j : ℝ)⁻¹ * (if H.Adj u v then 1 else 0) := fun v => by
      rw [hB, Matrix.smul_apply, smul_eq_mul]; unfold adj; rw [Matrix.of_apply]
    simp only [e, ← mul_sum]
    rw [sum_boole, hH u, inv_mul_cancel₀ hjr]
  have hsymB : ∀ u v, B u v = B v u := by
    intro u v
    rw [hB, Matrix.smul_apply, Matrix.smul_apply]
    unfold adj
    simp only [Matrix.of_apply, SimpleGraph.adj_comm]
  have hBP : B * P = P := by
    ext u v
    rw [Matrix.mul_apply, hP]
    simp only [Matrix.of_apply]
    rw [← sum_mul, hrow, one_mul]
  have hPB : P * B = P := by
    ext u v
    rw [Matrix.mul_apply, hP]
    simp only [Matrix.of_apply]
    rw [← mul_sum]
    simp only [hsymB _ v]
    rw [hrow, mul_one]
  have hPP : P * P = P := by
    ext u v
    rw [Matrix.mul_apply, hP]
    simp only [Matrix.of_apply]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNr, one_mul]
  have hBnP : ∀ m, B ^ m * P = P := by
    intro m
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih => rw [pow_succ, mul_assoc, hBP, ih]
  have hR : DenseHost.centred H j = B - P := by
    ext u v
    rw [Matrix.sub_apply, hB, hP, Matrix.smul_apply, smul_eq_mul]
    simp only [DenseHost.centred, Matrix.of_apply]
    ring
  have hpow : ∀ m, (B - P) ^ (m + 1) = B ^ (m + 1) - P := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ, hBnP, hPB, hPP, sub_self, sub_zero]
  have hsym : ∀ u v, ((DenseHost.centred H j) ^ (l + 1)) u v = ((DenseHost.centred H j) ^ (l + 1)) v u := by
    intro u v
    have h : (DenseHost.centred H j)ᵀ = DenseHost.centred H j := by
      ext a b
      rw [transpose_apply]
      unfold DenseHost.centred adj
      simp only [Matrix.of_apply, SimpleGraph.adj_comm]
    have h2 := congrFun (congrFun (Matrix.transpose_pow (DenseHost.centred H j) (l + 1)) v) u
    rw [h, transpose_apply] at h2
    exact h2
  have h1 : ∑ u, ∑ v, ((DenseHost.centred H j) ^ (l + 1)) u v ^ 2 =
      ((DenseHost.centred H j) ^ (l + 1) * (DenseHost.centred H j) ^ (l + 1)).trace := by
    unfold Matrix.trace
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun v _ => by rw [sq, hsym v u]
  rw [h1, ← pow_add, show l + 1 + (l + 1) = 2 * l + 1 + 1 by ring, hR, hpow, trace_sub, hB, trace_adj]
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply, hP, Matrix.of_apply]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNr]

/-- A closed walk in a forest crosses each of its edges at least twice. -/
lemma two_le_fiber {v n : ℕ} [NeZero n] (F : SimpleGraph (Fin v)) (hF : F.IsAcyclic) (π : Fin n → Fin v)
    (hstep : ∀ i, F.Adj (π i) (π (i + 1))) (i0 : Fin n) :
    2 ≤ (univ.filter fun i => s(π i, π (i + 1)) = s(π i0, π (i0 + 1))).card := by
  by_contra hc
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = univ.filter fun i => s(π i, π (i + 1)) = s(π i0, π (i0 + 1)) :=
    ⟨_, rfl⟩
  have hmS : ∀ i, i ∈ S ↔ s(π i, π (i + 1)) = s(π i0, π (i0 + 1)) := fun i => by
    rw [hS, mem_filter, and_iff_right (mem_univ i)]
  have hc1 : S.card ≤ 1 := by
    have : ¬2 ≤ S.card := fun h => hc (by rw [hS] at h; convert h)
    omega
  have honly : ∀ i, s(π i, π (i + 1)) = s(π i0, π (i0 + 1)) → i = i0 := by
    intro i hi
    exact card_le_one.1 hc1 i ((hmS i).2 hi) i0 ((hmS i0).2 rfl)
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hF (hstep i0)
  rw [SimpleGraph.isBridge_iff] at hbr
  set F' := F.deleteEdges {s(π i0, π (i0 + 1))} with hF'
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ k : ℕ, k < n → F'.Reachable (π (i0 + 1)) (π (i0 + 1 + (Fin.ofNat n k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (Fin.ofNat n 0) = 0 := by
        apply Fin.ext; simp
      rw [this, add_zero]
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      have e : i0 + 1 + Fin.ofNat n (k + 1) = i0 + 1 + Fin.ofNat n k + 1 := by
        have h1 : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
          apply Fin.ext
          simp [Fin.val_add]
        rw [h1, add_assoc (i0 + 1)]
      rw [e, hF', SimpleGraph.deleteEdges_adj]
      refine ⟨hstep _, fun hmem => ?_⟩
      have h2 := honly _ (Set.mem_singleton_iff.1 hmem)
      have h3 : (1 : Fin n) + Fin.ofNat n k = 0 := by
        have : i0 + (1 + Fin.ofNat n k) = i0 + 0 := by rw [add_zero, ← add_assoc]; exact h2
        exact add_left_cancel this
      have h4 := congrArg Fin.val h3
      have h5 : (Fin.ofNat n k).val = k := by
        simp [Nat.mod_eq_of_lt (show k < n by omega)]
      rw [Fin.val_add, h5, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 1 + k < n by omega)] at h4
      omega
  have h := key (n - 1) (by omega)
  have e : i0 + 1 + Fin.ofNat n (n - 1) = i0 := by
    have h1 : (1 : Fin n) + Fin.ofNat n (n - 1) = 0 := by
      apply Fin.ext
      have h5 : (Fin.ofNat n (n - 1)).val = n - 1 := by
        simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
      rw [Fin.val_add, h5, Fin.val_one', Fin.val_zero, Nat.mod_add_mod, show 1 + (n - 1) = n by omega,
        Nat.mod_self]
    rw [add_assoc, h1, add_zero]
  rw [e] at h
  exact hbr h.symm

/-- The number of embeddings of a connected graph. -/
lemma card_embs_le {v Δ : ℕ} {F : SimpleGraph (Fin v)} (hF : F.Connected) (H : SimpleGraph (Fin N)) (hΔ : 1 ≤ Δ)
    (hH : ∀ u, (univ.filter (H.Adj u)).card ≤ Δ) : (embs F H).card ≤ N * Δ ^ (v - 1) := by
  have hv : 0 < v := Fin.pos_iff_nonempty.2 hF.nonempty
  have hsub : embs F H ⊆ univ.biUnion fun u => (embs F H).filter fun φ => φ ⟨0, hv⟩ = u :=
    fun φ hφ => mem_biUnion.2 ⟨φ ⟨0, hv⟩, mem_univ _, mem_filter.2 ⟨hφ, rfl⟩⟩
  have h2 : ∀ u : Fin N, ((embs F H).filter fun φ => φ ⟨0, hv⟩ = u).card ≤ Δ ^ (v - 1) := by
    intro u
    refine card_agree hF H hΔ hH {⟨0, hv⟩} (le_of_eq (card_singleton _).symm) one_pos _
      (filter_subset _ _) fun φ hφ φ' hφ' x hx => ?_
    rw [mem_singleton.1 hx, (mem_filter.1 hφ).2, (mem_filter.1 hφ').2]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum fun u _ => h2 u).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- One motif is bounded by the total deviation. -/
lemma abs_le_Dev {v L : ℕ} (F : SimpleGraph (Fin v)) (hv : v < L + 1) (h1 : F.Connected) (h2 : ¬F.IsAcyclic)
    (h3 : F.edgeFinset.card ≤ L) (G H : SimpleGraph (Fin N)) (g j : ℕ) :
    |Tm F j H - tref F G g j| ≤ Dev L G g j H := by
  unfold Dev
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun M : Motif L => |Tm M.1.2 j H - tref M.1.2 G g j|)
    (fun _ _ => abs_nonneg _) (mem_univ ⟨⟨⟨v, hv⟩, F⟩, h1, h2, by convert h3⟩))
  rfl

set_option maxHeartbeats 2000000 in
/-- **Lemma 9.1.** -/
theorem norm_small (c₀ : ℝ) (hc : 0 < c₀) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 10) :
    ∃ l : ℕ, 0 < l ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ / (4 * l) → ∀ L : ℕ, 2 * l ≤ L → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ)
      (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ j, blk δ n ≤ j → j ≤ g → ∀ H ∈ factors G j,
        Dev L G g j H ≤ 1 / j → opNorm (DenseHost.centred H j) ≤ (j : ℝ) ^ (-ρ) := by
  have hκ : 0 < kap δ := by unfold kap; positivity
  obtain ⟨l0, hl0⟩ : ∃ l0 : ℕ, l0 = ⌈2 / kap δ⌉₊ + 1 := ⟨_, rfl⟩
  have hl01 : 1 ≤ l0 := by omega
  have hl0κ : 2 ≤ kap δ * l0 := by
    have h := Nat.le_ceil (2 / kap δ)
    rw [div_le_iff₀ hκ] at h
    rw [hl0]; push_cast; nlinarith
  refine ⟨l0 + 1, Nat.succ_pos _, fun ρ hρ0 hρ L hL => ?_⟩
  set c1 : ℝ := min c₀ 1 with hc1
  have hc10 : 0 < c1 := lt_min hc one_pos
  set nn : ℕ := 2 * l0 + 1 + 1 with hnn
  set B : ℝ := c1⁻¹ + 1 with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (inv_nonneg.2 hc10.le)
  set S : ℝ := (Fintype.card (Fin nn × Fin nn → Bool) : ℝ) with hS
  set K : ℝ := c1⁻¹ + S * B with hK
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ K ≤ (((2 * n : ℕ) : ℝ) ^ kap δ) ^ (3 * δ / 2) := by
    refine (eventually_gt_atTop 0).and ?_
    have h1 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
    have h2 := ((tendsto_rpow_atTop (show 0 < kap δ * (3 * δ / 2) by positivity)).comp h1).eventually_ge_atTop K
    refine h2.mono fun n h => ?_
    rwa [← Real.rpow_mul (Nat.cast_nonneg _)]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn g G hG j hj hjg H hH hDev => ?_⟩
  obtain ⟨hnpos, hKn⟩ := hn₀ n hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  have hblk : blk δ n = ⌈(N : ℝ) ^ kap δ⌉₊ := by unfold blk; rw [hNdef]
  rw [← hNdef] at hKn
  have hgN : g ≤ N := by
    have h1 := hG.regular ⟨0, by omega⟩
    rw [hNdef, ← h1]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hN0 : 0 < N := by omega
  have hRG : opNorm (DenseHost.centred G g) ≤ (N : ℝ) ^ (-δ) := by
    rw [hNdef]; exact hG.norm_le
  have hdense : c₀ * N ≤ g := by
    rw [hNdef]; exact hG.dense
  have hGr := hG.regular
  clear hn hn₀ hG hnpos
  revert hGr hRG G H
  rw [← hNdef]
  intro G H hH hDev hRG hGr
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hb : (N : ℝ) ^ kap δ ≤ j := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast hblk ▸ hj
  have hjr : (0 : ℝ) < j := lt_of_lt_of_le (Real.rpow_pos_of_pos hNr _) hb
  have hj0 : 0 < j := by exact_mod_cast hjr
  have hjr1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hjgr : (j : ℝ) ≤ g := by exact_mod_cast hjg
  have hjN : (j : ℝ) ≤ N := hjgr.trans (by exact_mod_cast hgN)
  have hgc : c1 * N ≤ g := le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNr.le) hdense
  have hNg : (N : ℝ) / g ≤ c1⁻¹ := by
    rw [div_le_iff₀ hgr, inv_mul_eq_div, le_div_iff₀ hc10, mul_comm]; exact hgc
  have hHr : IsRegular H j := isRegular_iff.2 (mem_factors.1 hH).1
  have hHd : ∀ u, (univ.filter (H.Adj u)).card ≤ j := fun u => le_of_eq (by convert hHr u)
  have hGd : ∀ u, (univ.filter (G.Adj u)).card ≤ g := fun u => le_of_eq (by convert hGr u)
  set E : ℝ := c1⁻¹ * (j : ℝ) ^ (-(2 * δ)) with hE
  -- the walks of the host
  have hGw : ((cwalks G nn).card : ℝ) ≤ (g : ℝ) ^ nn * (1 + E) := by
    set R := DenseHost.centred G g with hR
    have h1 := frob_eq hGr hg0 hN0 l0 nn hnn
    rw [← hR] at h1
    have h2 : ∑ u, ∑ v, (R ^ (l0 + 1)) u v ^ 2 ≤ E := by
      have h3 : ∑ u, ∑ v, (R ^ (l0 + 1)) u v ^ 2 ≤ opNorm (R ^ l0) ^ 2 * ∑ u, ∑ v, R u v ^ 2 := by
        rw [sum_comm, sum_comm (f := fun u v => R u v ^ 2), mul_sum]
        refine sum_le_sum fun v _ => ?_
        have h4 := (opNorm_le_iff (R ^ l0) (opNorm_nonneg _)).1 le_rfl fun u => R u v
        refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) h4
        rw [pow_succ R, Matrix.mul_apply]
      have h5 : ∑ u, ∑ v, R u v ^ 2 ≤ c1⁻¹ := by
        have h6 := frob_eq hGr hg0 hN0 0 (1 + 1) (by norm_num)
        rw [← hR] at h6
        simp only [zero_add, pow_one] at h6
        rw [h6]
        have h7 : (cwalks G (1 + 1)).card ≤ N * g := by
          have hsub : cwalks G (1 + 1) ⊆ (univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2).image
              (fun p => ![p.1, p.2]) := by
            intro w hw
            have h := (mem_filter.1 hw).2 0
            refine mem_image.2 ⟨(w 0, w 1), mem_filter.2 ⟨mem_univ _, h⟩, ?_⟩
            ext i; fin_cases i <;> rfl
          refine (card_le_card hsub).trans (card_image_le.trans (le_of_eq ?_))
          rw [card_filter, Fintype.sum_prod_type]
          have e : ∀ u : Fin N, ∑ v, (if G.Adj u v then 1 else 0) = g := fun u => by
            rw [sum_boole]; exact_mod_cast hGr u
          simp only [e]
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        have h8 : ((cwalks G (1 + 1)).card : ℝ) ≤ N * g := by exact_mod_cast h7
        have h9 : ((cwalks G (1 + 1)).card : ℝ) / (g : ℝ) ^ (1 + 1) ≤ N / g := by
          refine (div_le_div_of_nonneg_right h8 (by positivity)).trans_eq ?_
          field_simp
        linarith
      have h10 : opNorm (R ^ l0) ^ 2 ≤ (j : ℝ) ^ (-(2 * δ)) := by
        have h11 : opNorm (R ^ l0) ≤ (N : ℝ) ^ (-δ) := by
          refine (opNorm_pow_le R hl01).trans ?_
          have h12 : (N : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
          exact (pow_le_pow_left₀ (opNorm_nonneg _) hRG _).trans
            (pow_le_of_le_one (Real.rpow_nonneg hNr.le _) h12 (by omega))
        refine (pow_le_pow_left₀ (opNorm_nonneg _) (h11.trans
          (Real.rpow_le_rpow_of_nonpos hjr hjN (by linarith))) 2).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hjr.le]; congr 1; push_cast; ring
      refine h3.trans ((mul_le_mul h10 h5 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (Real.rpow_nonneg hjr.le _)).trans_eq ?_)
      rw [hE, mul_comm]
    rw [h1] at h2
    have h13 : ((cwalks G nn).card : ℝ) / (g : ℝ) ^ nn ≤ 1 + E := by linarith
    exact ((div_le_iff₀ (by positivity)).1 h13).trans_eq (mul_comm _ _)
  -- sorting the walks of `H` by their pattern
  set key : (Fin nn → Fin N) → (Fin nn × Fin nn → Bool) := fun w p => decide (w p.1 = w p.2) with hkey
  set kd : Fin nn × Fin nn → Bool := fun p => decide (p.1 = p.2) with hkd
  have hfib : ∀ k ∈ (cwalks H nn).image key,
      (((cwalks H nn).filter fun w => key w = k).card : ℝ) / (j : ℝ) ^ nn ≤
        (if k = kd then 1 + E else 0) + B / j := by
    intro k hk
    obtain ⟨w0, hw0, hw0k⟩ := mem_image.1 hk
    have hadj0 := (mem_filter.1 hw0).2
    set sd : Setoid (Fin nn) := Setoid.ker w0 with hsd
    set v : ℕ := Fintype.card (Quotient sd) with hv
    set e : Quotient sd ≃ Fin v := Fintype.equivFin _ with he
    set π : Fin nn → Fin v := fun i => e (Quotient.mk sd i) with hπ
    have hπeq : ∀ i i', π i = π i' ↔ w0 i = w0 i' := by
      intro i i'
      rw [hπ]; dsimp only
      rw [e.apply_eq_iff_eq, Quotient.eq]
      exact Iff.rfl
    have hπsurj : Function.Surjective π := by
      intro a
      obtain ⟨i, hi⟩ := Quotient.exists_rep (e.symm a)
      exact ⟨i, by rw [hπ]; dsimp only; rw [hi, e.apply_symm_apply]⟩
    obtain ⟨F, hF⟩ : ∃ F : SimpleGraph (Fin v), F = SimpleGraph.fromRel (fun a b => ∃ i, π i = a ∧ π (i + 1) = b) :=
      ⟨_, rfl⟩
    have hstep : ∀ i, F.Adj (π i) (π (i + 1)) := by
      intro i
      rw [hF, SimpleGraph.fromRel_adj]
      exact ⟨fun h => (hadj0 i).ne ((hπeq _ _).1 h), Or.inl ⟨i, rfl, rfl⟩⟩
    have hFadj : ∀ a b, F.Adj a b → ∃ i, s(π i, π (i + 1)) = s(a, b) := by
      intro a b h
      rw [hF, SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact ⟨i, by rw [h1, h2]⟩
      · exact ⟨i, by rw [h1, h2, Sym2.eq_swap]⟩
    have hfiber : ((cwalks H nn).filter fun w => key w = k) = (embs F H).image fun φ i => φ (π i) := by
      ext w
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hw, hwk⟩
        have hsame : ∀ i i', w i = w i' ↔ π i = π i' := by
          intro i i'
          rw [hπeq]
          have h := congrFun (hwk.trans hw0k.symm) (i, i')
          exact decide_eq_decide.1 h
        choose σ hσ using hπsurj
        have hwσ : ∀ i, w (σ (π i)) = w i := fun i => (hsame _ _).2 (hσ (π i))
        have hinj : Function.Injective fun a => w (σ a) := by
          intro a b h
          have := (hsame _ _).1 h
          rwa [hσ, hσ] at this
        refine ⟨⟨fun a => w (σ a), hinj⟩, mem_embs.2 fun a b hab => ?_, funext hwσ⟩
        obtain ⟨i, hi⟩ := hFadj a b hab
        have h := (mem_filter.1 hw).2 i
        change H.Adj (w (σ a)) (w (σ b))
        rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2, hwσ, hwσ]; exact h
        · rw [← h1, ← h2, hwσ, hwσ]; exact h.symm
      · rintro ⟨φ, hφ, rfl⟩
        refine ⟨mem_filter.2 ⟨mem_univ _, fun i => mem_embs.1 hφ _ _ (hstep i)⟩, ?_⟩
        rw [← hw0k]
        funext p
        exact decide_eq_decide.2 (φ.injective.eq_iff.trans (hπeq _ _))
    have hcard : ((cwalks H nn).filter fun w => key w = k).card = (embs F H).card := by
      rw [hfiber, card_image_of_injective]
      intro φ φ' h
      refine DFunLike.ext _ _ fun a => ?_
      obtain ⟨i, rfl⟩ := hπsurj a
      exact congrFun h i
    have hconn : F.Connected := by
      have h0 : ∀ m : ℕ, ∀ i : Fin nn, i.val = m → F.Reachable (π 0) (π i) := by
        intro m
        induction m with
        | zero =>
          intro i hi
          rw [show i = 0 from Fin.ext hi]
        | succ m ih =>
          intro i hi
          have hm : m < nn := by have := i.isLt; omega
          refine (ih ⟨m, hm⟩ rfl).trans (SimpleGraph.Adj.reachable ?_)
          have e1 : (⟨m, hm⟩ : Fin nn) + 1 = i := by
            apply Fin.ext
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < nn by omega)]
            simp only
            rw [Nat.mod_eq_of_lt (by have := i.isLt; omega), hi]
          rw [← e1]
          exact hstep _
      refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, ⟨π 0⟩⟩
      obtain ⟨i, rfl⟩ := hπsurj a
      obtain ⟨i', rfl⟩ := hπsurj b
      exact (h0 _ i rfl).symm.trans (h0 _ i' rfl)
    have hedges : F.edgeFinset ⊆ univ.image fun i => s(π i, π (i + 1)) := by
      intro x hx
      induction x using Sym2.ind with
      | _ a b =>
        obtain ⟨i, hi⟩ := hFadj a b (by simpa using hx)
        exact mem_image.2 ⟨i, mem_univ _, hi⟩
    have hen : F.edgeFinset.card ≤ nn :=
      (card_le_card hedges).trans (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))
    have hvn : v ≤ nn := by
      have := Fintype.card_le_of_surjective π hπsurj
      simpa using this
    have h0E : 0 ≤ (if k = kd then 1 + E else 0) := by
      have : 0 ≤ E := mul_nonneg (inv_nonneg.2 hc10.le) (Real.rpow_nonneg hjr.le _)
      split_ifs <;> linarith
    have hBj : 1 / (j : ℝ) ≤ B / j := div_le_div_of_nonneg_right hB1 hjr.le
    rw [hcard]
    by_cases hac : F.IsAcyclic
    · -- a tree
      have htree : F.IsTree := ⟨hconn, hac⟩
      have hev : F.edgeFinset.card + 1 = v := by
        have := htree.card_edgeFinset
        rwa [Fintype.card_fin] at this
      have h2e : 2 * F.edgeFinset.card ≤ nn := by
        have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin nn))) (f := fun i => s(π i, π (i + 1)))
          (t := F.edgeFinset) (fun i _ => by simpa using hstep i)
        rw [card_univ, Fintype.card_fin] at h1
        refine le_trans ?_ h1.ge
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun x hx => ?_
        have h2 := hedges hx
        obtain ⟨i0, -, rfl⟩ := mem_image.1 h2
        exact two_le_fiber F hac π hstep i0
      have h3 : (embs F H).card ≤ N * j ^ (l0 + 1) :=
        (card_embs_le hconn H hj0 hHd).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj0 (by omega)))
      have h4 : (N : ℝ) ≤ (j : ℝ) ^ l0 := by
        have h5 : (N : ℝ) ≤ ((N : ℝ) ^ kap δ) ^ l0 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
          have h6 : (1 : ℝ) ≤ kap δ * l0 := by linarith
          exact le_trans (Real.rpow_one _).symm.le (Real.rpow_le_rpow_of_exponent_le hN1 h6)
        exact h5.trans (pow_le_pow_left₀ (Real.rpow_nonneg hNr.le _) hb _)
      have h7 : ((embs F H).card : ℝ) / (j : ℝ) ^ nn ≤ 1 / j := by
        rw [div_le_div_iff₀ (by positivity) hjr, one_mul]
        have h8 : ((embs F H).card : ℝ) ≤ N * (j : ℝ) ^ (l0 + 1) := by exact_mod_cast h3
        have h9 := mul_le_mul h8 (le_refl (j : ℝ)) hjr.le (by positivity)
        refine h9.trans ?_
        have h10 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (j : ℝ) ^ (l0 + 1) * j by positivity)
        refine (mul_assoc _ _ _).le.trans (h10.trans_eq ?_)
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      linarith
    · -- a motif
      have hve := v_le_edges hconn hac
      have heL : F.edgeFinset.card ≤ L := hen.trans (by omega)
      have hvL : v < L + 1 := by omega
      have hdev : |Tm F j H - tref F G g j| ≤ 1 / j := (abs_le_Dev F hvL hconn hac heL G H g j).trans hDev
      obtain ⟨ee, hee⟩ : ∃ ee : ℕ, F.edgeFinset.card = ee := ⟨_, rfl⟩
      rw [hee] at hve heL hen
      have htm : Tm F j H = ((embs F H).card : ℝ) / (j : ℝ) ^ ee := by
        rw [← hee, ← inj_eq]; unfold Tm; congr 2
      have htr : tref F G g j ≤ ((embs F G).card : ℝ) / (g : ℝ) ^ ee := by
        unfold tref
        rw [inj_eq]
        have h2 : 0 ≤ iota F * (1 / (j : ℝ) - 1 / g) := by
          refine mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sub_nonneg.2 ?_)
          exact one_div_le_one_div_of_le hjr hjgr
        have h3 : 0 ≤ ((embs F G).card : ℝ) / (g : ℝ) ^ ee := by positivity
        rw [← hee] at h3 ⊢
        refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right h3 (show 1 - iota F * (1 / (j : ℝ) - 1 / g) ≤ 1 by linarith))
        congr 3
      have hH' : ((embs F H).card : ℝ) / (j : ℝ) ^ ee ≤ ((embs F G).card : ℝ) / (g : ℝ) ^ ee + 1 / j := by
        have := (abs_le.1 hdev).2
        rw [htm] at this
        linarith
      have hsplit : ((embs F H).card : ℝ) / (j : ℝ) ^ nn =
          ((embs F H).card : ℝ) / (j : ℝ) ^ ee / (j : ℝ) ^ (nn - ee) := by
        rw [div_div, ← pow_add, Nat.add_sub_cancel' hen]
      have hG1 : (embs F G).card ≤ N * g ^ (v - 1) := card_embs_le hconn G hg0 hGd
      have hv1 : 0 < v := Fin.pos_iff_nonempty.2 hconn.nonempty
      have hGbound : ∀ r : ℕ, 1 ≤ r → v - 1 + r ≤ ee →
          ((embs F G).card : ℝ) / (g : ℝ) ^ ee ≤ (N : ℝ) / (g : ℝ) ^ r := by
        intro r _ hr
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (embs F G).card * g ^ r ≤ N * g ^ ee := by
          refine (Nat.mul_le_mul_right _ hG1).trans ?_
          rw [mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg0 hr)
        exact_mod_cast h1
      by_cases hvn' : v = nn
      · -- the cycle itself
        have hkk : k = kd := by
          rw [← hw0k]
          funext p
          have hinj : Function.Injective π :=
            ((Fintype.bijective_iff_surjective_and_card π).2 ⟨hπsurj, by simp [hvn']⟩).1
          exact decide_eq_decide.2 ((hπeq _ _).symm.trans hinj.eq_iff)
        have heq : ee = nn := le_antisymm hen (hvn' ▸ hve)
        rw [if_pos hkk]
        have h1 : (embs F G).card ≤ (cwalks G nn).card := by
          refine card_le_card_of_injOn (fun φ i => φ (π i)) (fun φ hφ => ?_) (fun φ _ φ' _ h => ?_)
          · exact mem_filter.2 ⟨mem_univ _, fun i => mem_embs.1 (mem_coe.1 hφ) _ _ (hstep i)⟩
          · refine DFunLike.ext _ _ fun a => ?_
            obtain ⟨i, rfl⟩ := hπsurj a
            exact congrFun h i
        have h2 : ((embs F G).card : ℝ) / (g : ℝ) ^ ee ≤ 1 + E := by
          rw [heq, div_le_iff₀ (by positivity), mul_comm]
          exact le_trans (by exact_mod_cast h1) hGw
        rw [← heq]
        linarith
      have hvlt : v < nn := lt_of_le_of_ne hvn hvn'
      have hfin : ((embs F H).card : ℝ) / (j : ℝ) ^ nn ≤ B / j := by
        rw [hsplit]
        have hB' : ((embs F G).card : ℝ) / (g : ℝ) ^ ee + 1 / j ≤ B / (j : ℝ) ^ (if ee = nn then 1 else 0) := by
          split_ifs with h
          · have h1 := hGbound 2 (by omega) (by omega)
            have h2 : (N : ℝ) / (g : ℝ) ^ 2 ≤ c1⁻¹ / j := by
              rw [sq, ← div_div]
              refine (div_le_div_of_nonneg_right hNg hgr.le).trans ?_
              exact div_le_div_of_nonneg_left (inv_nonneg.2 hc10.le) hjr hjgr
            rw [pow_one, hB, add_div]
            exact add_le_add (h1.trans h2) le_rfl
          · have h1 := hGbound 1 le_rfl (by omega)
            rw [pow_one] at h1
            rw [pow_zero, div_one, hB]
            exact add_le_add (h1.trans hNg) ((div_le_one hjr).2 hjr1)
        refine (div_le_div_of_nonneg_right (hH'.trans hB') (by positivity)).trans ?_
        rw [div_div, ← pow_add]
        refine div_le_div_of_nonneg_left (by linarith) hjr ?_
        refine le_trans (pow_one _).symm.le (pow_le_pow_right₀ hjr1 ?_)
        split_ifs <;> omega
      linarith
  -- conclusion
  have htot : ((cwalks H nn).card : ℝ) / (j : ℝ) ^ nn ≤ 1 + E + S * (B / j) := by
    rw [card_eq_sum_card_image key, Nat.cast_sum, sum_div]
    refine (sum_le_sum hfib).trans ?_
    rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
    have hBj : 0 ≤ B / (j : ℝ) := div_nonneg (by linarith) hjr.le
    have h0E : 0 ≤ E := mul_nonneg (inv_nonneg.2 hc10.le) (Real.rpow_nonneg hjr.le _)
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hBj)
    · split_ifs <;> linarith
    · rw [hS]; exact_mod_cast card_le_univ _
  have hfrob := frob_eq hHr hj0 hN0 l0 nn hnn
  set τ : ℝ := (j : ℝ) ^ (-ρ) with hτ
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg hjr.le _
  have hsmall : ∑ u, ∑ v, ((DenseHost.centred H j) ^ (l0 + 1)) u v ^ 2 ≤ (τ ^ 2) ^ (l0 + 1) := by
    rw [hfrob]
    have h1 : E + S * (B / j) ≤ K * (j : ℝ) ^ (-(2 * δ)) := by
      have h2 : 1 / (j : ℝ) ≤ (j : ℝ) ^ (-(2 * δ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hjr1 (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ S * B from mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have e : S * (B / j) = S * B * (1 / j) := by ring
      rw [e, hE, hK, add_mul]
      exact add_le_add le_rfl h3
    have h4 : K * (j : ℝ) ^ (-(2 * δ)) ≤ (j : ℝ) ^ (-(δ / 2)) := by
      have h5 : K ≤ (j : ℝ) ^ (3 * δ / 2) :=
        hKn.trans (Real.rpow_le_rpow (Real.rpow_nonneg hNr.le _) hb (by positivity))
      refine (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hjr.le _)).trans_eq ?_
      rw [← Real.rpow_add hjr]; congr 1; ring
    have h6 : (j : ℝ) ^ (-(δ / 2)) ≤ (τ ^ 2) ^ (l0 + 1) := by
      rw [← pow_mul, hτ, ← Real.rpow_natCast, ← Real.rpow_mul hjr.le]
      refine Real.rpow_le_rpow_of_exponent_le hjr1 ?_
      have h7 : ρ * (4 * ((l0 + 1 : ℕ) : ℝ)) ≤ δ := (le_div_iff₀ (by positivity)).1 hρ
      push_cast at h7 ⊢
      nlinarith
    linarith
  exact (opNorm_le_iff _ hτ0).2 fun x =>
    sq_norm_mulVec_le _ (by
      ext a b
      rw [transpose_apply]
      unfold DenseHost.centred adj
      simp only [Matrix.of_apply, SimpleGraph.adj_comm]) (l0 + 1) (by omega) τ hsmall x

end

end DenseHost.Reference
