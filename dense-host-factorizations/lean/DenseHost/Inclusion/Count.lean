module

public import DenseHost.Switch.Recursion
public import DenseHost.Inclusion.Motif

@[expose] public section

/-!
# Counting placements, paths and motifs by their number of distinct edges (Lemma 8.2)

`x` is the probability of one edge, `0 < x ≤ 1`, `N x ≤ B k`.

* `motif_sum`: the sum over the embeddings `ψ` of a connected unicyclic graph rooted at an edge of `x` to the number of
  edges not already named is `O(k^(v-1)/N + k^(v-3))`;
* `pairs_sum`: a matching of `t` new edges costs `(N² x + 2m)^t`.
-/

namespace DenseHost.Motifs

open Finset
open scoped Classical

noncomputable section

variable {N v : ℕ}

/-- The edges of `M` other than `pq`, placed by `ψ`. -/
def restIm (M : SimpleGraph (Fin v)) (p q : Fin v) (ψ : Fin v → Fin N) : Finset (Sym2 (Fin N)) :=
  (M.edgeFinset.erase s(p, q)).image (Sym2.map ψ)

/-- Embeddings with `p ↦ u`, `q ↦ w`. -/
def rooted (p q : Fin v) (u w : Fin N) : Finset (Fin v ↪ Fin N) := univ.filter fun ψ => ψ p = u ∧ ψ q = w

/-- The constant of `motif_sum`. -/
def Cm (v m : ℕ) (B : ℝ) : ℝ := 2 ^ v * ((m : ℝ) + 1) ^ v * (B + 1) ^ v

lemma Cm_nonneg (v m : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ Cm v m B := by unfold Cm; positivity

set_option maxHeartbeats 600000 in
theorem motif_sum {M : SimpleGraph (Fin v)} (hM : M.Connected) (hedges : M.edgeFinset.card = v) (hv : 3 ≤ v)
    {p q : Fin v} (hpq : M.Adj p q) {U : Finset (Sym2 (Fin N))} {Y : Finset (Fin N)} (hU : ∀ e ∈ U, ∀ a ∈ e, a ∈ Y)
    {m : ℕ} (hY : Y.card ≤ m) {u w : Fin N} (hu : u ∈ Y) (hw : w ∈ Y) (hN : 0 < N) {x B k : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hB : 0 ≤ B) (hk : 1 ≤ k) (hNx : (N : ℝ) * x ≤ B * k) :
    ∑ ψ ∈ rooted p q u w, x ^ (U ∪ restIm M p q ψ).card ≤
      x ^ U.card * (Cm v m B * (k ^ (v - 1) / N + k ^ (v - 3))) := by
  have hne : p ≠ q := hpq.ne
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) < k := by linarith
  set Z : ℝ := k ^ (v - 1) / N + k ^ (v - 3) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  -- split by the set of vertices sent to named vertices
  set W : (Fin v ↪ Fin N) → Finset (Fin v) := fun ψ => univ.filter fun a => ψ a ∈ Y with hW
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin v)).powerset) (g := W)
    (fun ψ _ => mem_powerset.2 (subset_univ _))]
  have key : ∀ V ∈ (univ : Finset (Fin v)).powerset,
      ∑ ψ ∈ (rooted p q u w).filter (fun ψ => W ψ = V), x ^ (U ∪ restIm M p q ψ).card ≤
        x ^ U.card * (((m : ℝ) + 1) ^ v * (B + 1) ^ v * Z) := by
    intro V _
    set T := (rooted p q u w).filter (fun ψ => W ψ = V) with hT
    rcases T.eq_empty_or_nonempty with h0 | ⟨ψ0, h0⟩
    · rw [h0, sum_empty]; positivity
    have hpV : p ∈ V ∧ q ∈ V := by
      obtain ⟨h1, h2⟩ := mem_filter.1 h0
      obtain ⟨-, e1, e2⟩ := mem_filter.1 h1
      rw [← h2]
      exact ⟨mem_filter.2 ⟨mem_univ _, by rw [e1]; exact hu⟩, mem_filter.2 ⟨mem_univ _, by rw [e2]; exact hw⟩⟩
    have h2V : 2 ≤ V.card := by
      have : ({p, q} : Finset (Fin v)) ⊆ V := by
        intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hpV.1
        · rw [mem_singleton.1 ha]; exact hpV.2
      exact (card_pair hne).symm.le.trans (card_le_card this)
    have hVv : V.card ≤ v := by simpa using card_le_univ V
    set r := V.card with hr
    set O := outer M V with hO
    have hO1 : O ⊆ M.edgeFinset.erase s(p, q) := by
      intro e he
      obtain ⟨he1, a, ha, haV⟩ := mem_filter.1 he
      refine mem_erase.2 ⟨?_, he1⟩
      rintro rfl
      rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact haV hpV.1
      · exact haV hpV.2
    have hOc : v - r ≤ O.card := outer_edges hM (v - r) V (card_pos.1 (by omega)) (by omega)
    have hterm : ∀ ψ ∈ T, x ^ (U ∪ restIm M p q ψ).card ≤ x ^ U.card * x ^ O.card := by
      intro ψ hψ
      have hWψ : W ψ = V := (mem_filter.1 hψ).2
      have hd : Disjoint U (O.image (Sym2.map ψ)) := by
        rw [disjoint_left]
        intro e he h
        obtain ⟨e', he', rfl⟩ := mem_image.1 h
        obtain ⟨-, a, ha, haV⟩ := mem_filter.1 he'
        refine haV (hWψ ▸ mem_filter.2 ⟨mem_univ _, ?_⟩)
        exact hU _ he _ (Sym2.mem_map.2 ⟨a, ha, rfl⟩)
      have hsub : U ∪ O.image (Sym2.map ψ) ⊆ U ∪ restIm M p q ψ :=
        union_subset_union_right (image_subset_image hO1)
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hd, card_image_of_injective _ (Sym2.map.injective ψ.injective)] at h1
      rw [← pow_add]
      exact pow_le_pow_of_le_one hx0 hx1 h1
    have hcard : (T.card : ℝ) ≤ ((m : ℝ) + 1) ^ v * (N : ℝ) ^ (v - r) := by
      set P : Fin v → Finset (Fin N) := fun a =>
        if a = p then {u} else if a = q then {w} else if a ∈ V then Y else univ with hP
      have h1 : T.card ≤ (Fintype.piFinset P).card := by
        refine card_le_card_of_injOn (fun ψ : Fin v ↪ Fin N => ⇑ψ) (fun ψ hψ => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hψ)
        obtain ⟨-, e1, e2⟩ := mem_filter.1 h1
        refine mem_coe.2 (Fintype.mem_piFinset.2 fun a => ?_)
        rw [hP]; dsimp only
        split_ifs with c1 c2 c3
        · rw [c1, e1]; exact mem_singleton_self _
        · rw [c2, e2]; exact mem_singleton_self _
        · rw [← h2] at c3; exact (mem_filter.1 c3).2
        · exact mem_univ _
      rw [Fintype.card_piFinset] at h1
      have h2 : ∏ a, (P a).card ≤ ∏ a, (if a ∈ V then m + 1 else N) := by
        refine prod_le_prod' fun a _ => ?_
        rw [hP]; dsimp only
        split_ifs with c1 c2 c3 c4 c5 c6 <;> first
          | exact le_rfl
          | (rw [card_singleton]; omega)
          | exact hY.trans (Nat.le_succ _)
          | (rw [card_univ, Fintype.card_fin])
          | (exfalso; subst_vars; exact ‹_ ∉ V› (by first | exact hpV.1 | exact hpV.2))
      have h3 : ∏ a : Fin v, (if a ∈ V then m + 1 else N) = (m + 1) ^ r * N ^ (v - r) := by
        rw [prod_ite, prod_const, prod_const]
        congr 2
        · rw [hr]; congr 1; ext a; simp
        · have : univ.filter (fun a => a ∉ V) = Vᶜ := by ext a; simp
          rw [this, card_compl, Fintype.card_fin]
      have h4 := h1.trans (h2.trans_eq h3)
      have h5 : (m + 1) ^ r * N ^ (v - r) ≤ (m + 1) ^ v * N ^ (v - r) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hVv)
      exact_mod_cast h4.trans h5
    have hmain : (N : ℝ) ^ (v - r) * x ^ O.card ≤ (B + 1) ^ v * Z := by
      have hB1 : (1 : ℝ) ≤ B + 1 := by linarith
      have hBk : B * k ≤ (B + 1) * k := mul_le_mul_of_nonneg_right (by linarith) hk0.le
      have hNx' : (N : ℝ) * x ≤ (B + 1) * k := hNx.trans hBk
      rcases h2V.lt_or_eq with h3 | h2
      · have h4 : (N : ℝ) ^ (v - r) * x ^ O.card ≤ ((N : ℝ) * x) ^ (v - r) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hOc) (by positivity)
        refine h4.trans ((pow_le_pow_left₀ (mul_nonneg hNr.le hx0) hNx' _).trans ?_)
        rw [mul_pow]
        refine mul_le_mul (pow_le_pow_right₀ hB1 (by omega)) ?_ (by positivity) (by positivity)
        refine (pow_le_pow_right₀ hk (show v - r ≤ v - 3 by omega)).trans ?_
        exact le_add_of_nonneg_left (by positivity)
      · have hVpq : V = {p, q} := by
          symm
          refine eq_of_subset_of_card_le (fun a ha => ?_) (by rw [card_pair hne]; omega)
          rcases mem_insert.1 ha with rfl | ha
          · exact hpV.1
          · rw [mem_singleton.1 ha]; exact hpV.2
        have hOv : v - 1 ≤ O.card := by
          have h5 : M.edgeFinset.erase s(p, q) ⊆ O := by
            intro e he
            obtain ⟨h6, h7⟩ := mem_erase.1 he
            refine mem_filter.2 ⟨h7, ?_⟩
            by_contra hcon
            push Not at hcon
            induction e using Sym2.ind with
            | _ c d =>
              have hc := hcon c (Sym2.mem_mk_left _ _)
              have hd := hcon d (Sym2.mem_mk_right _ _)
              rw [hVpq, mem_insert, mem_singleton] at hc hd
              have hcd : c ≠ d := (SimpleGraph.mem_edgeFinset.1 h7).ne
              rcases hc with h8 | h8 <;> rcases hd with h9 | h9
              · exact hcd (h8.trans h9.symm)
              · exact h6 (by rw [h8, h9])
              · exact h6 (by rw [h8, h9, Sym2.eq_swap])
              · exact hcd (h8.trans h9.symm)
          have h10 := card_le_card h5
          rw [card_erase_of_mem (SimpleGraph.mem_edgeFinset.2 hpq), hedges] at h10
          exact h10
        have h4 : (N : ℝ) ^ (v - r) * x ^ O.card ≤ ((N : ℝ) * x) ^ (v - 1) / N := by
          rw [le_div_iff₀ hNr, mul_pow]
          have e1 : (N : ℝ) ^ (v - r) * N = (N : ℝ) ^ (v - 1) := by
            rw [← pow_succ]; congr 1; omega
          calc (N : ℝ) ^ (v - r) * x ^ O.card * N = (N : ℝ) ^ (v - 1) * x ^ O.card := by rw [← e1]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hOv) (by positivity)
        refine h4.trans ?_
        have h11 : ((N : ℝ) * x) ^ (v - 1) ≤ (B + 1) ^ v * k ^ (v - 1) := by
          refine (pow_le_pow_left₀ (mul_nonneg hNr.le hx0) hNx' _).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
        refine (div_le_div_of_nonneg_right h11 hNr.le).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    calc _ ≤ ∑ _ψ ∈ T, x ^ U.card * x ^ O.card := sum_le_sum hterm
      _ = (T.card : ℝ) * (x ^ U.card * x ^ O.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) + 1) ^ v * (N : ℝ) ^ (v - r) * (x ^ U.card * x ^ O.card) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = x ^ U.card * (((m : ℝ) + 1) ^ v * ((N : ℝ) ^ (v - r) * x ^ O.card)) := by ring
      _ ≤ x ^ U.card * (((m : ℝ) + 1) ^ v * ((B + 1) ^ v * Z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (by positivity)) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_const, card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Cm
  push_cast
  ring

/-! ## A matching of new edges -/

lemma card_pairs_in (E : Finset (Sym2 (Fin N))) :
    (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ E).card ≤ 2 * E.card := by
  have : (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ E) ⊆
      E.biUnion fun e => univ.filter fun p : Fin N × Fin N => s(p.1, p.2) = e := by
    intro p hp
    exact mem_biUnion.2 ⟨_, (mem_filter.1 hp).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  have h2 : ∀ e ∈ E, (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) = e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have : (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
        intro p hp
        rw [mem_insert, mem_singleton]
        rcases Sym2.eq_iff.1 (mem_filter.1 hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      exact (card_le_card this).trans card_le_two
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const, smul_eq_mul, mul_comm]

/-- The edges of a family of pairs. -/
def pairIm {t : ℕ} (P : Fin t → Fin N × Fin N) : Finset (Sym2 (Fin N)) := univ.image fun i => s((P i).1, (P i).2)

lemma pairs_sum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) : ∀ (t : ℕ) (E : Finset (Sym2 (Fin N))), E.card + t ≤ m →
    ∑ P : Fin t → Fin N × Fin N, x ^ (E ∪ pairIm P).card ≤ x ^ E.card * ((N : ℝ) ^ 2 * x + 2 * m) ^ t := by
  intro t
  induction t with
  | zero =>
    intro E _
    have : ∀ P : Fin 0 → Fin N × Fin N, E ∪ pairIm P = E := fun P => by simp [pairIm]
    simp [this]
  | succ t ih =>
    intro E hE
    have hsplit : ∑ P : Fin (t + 1) → Fin N × Fin N, x ^ (E ∪ pairIm P).card =
        ∑ p : Fin N × Fin N, ∑ P : Fin t → Fin N × Fin N, x ^ (insert s(p.1, p.2) E ∪ pairIm P).card := by
      rw [← (Fin.consEquiv fun _ => Fin N × Fin N).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => sum_congr rfl fun P _ => ?_
      congr 2
      ext e
      simp only [pairIm, Fin.consEquiv_apply, mem_union, mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hsplit]
    set D : ℝ := (N : ℝ) ^ 2 * x + 2 * m with hD
    have hD0 : 0 ≤ D := by positivity
    have h1 : ∀ p : Fin N × Fin N, ∑ P : Fin t → Fin N × Fin N, x ^ (insert s(p.1, p.2) E ∪ pairIm P).card ≤
        x ^ (insert s(p.1, p.2) E).card * D ^ t := fun p =>
      ih _ (by have := card_insert_le s(p.1, p.2) E; omega)
    refine (sum_le_sum fun p _ => h1 p).trans ?_
    rw [← sum_mul, pow_succ' D, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : ∀ p : Fin N × Fin N, x ^ (insert s(p.1, p.2) E).card ≤
        x ^ E.card * (x + if s(p.1, p.2) ∈ E then 1 else 0) := by
      intro p
      split_ifs with h
      · rw [insert_eq_of_mem h]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      · rw [card_insert_of_notMem h, pow_succ, add_zero]
    refine (sum_le_sum fun p _ => h2 p).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sum_boole, hD]
    have h3 := card_pairs_in E
    have h4 : (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ E).card ≤ 2 * m := h3.trans (by omega)
    have h5 : ((univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ E).card : ℝ) ≤ 2 * m := by exact_mod_cast h4
    push_cast
    nlinarith

end

end DenseHost.Motifs
