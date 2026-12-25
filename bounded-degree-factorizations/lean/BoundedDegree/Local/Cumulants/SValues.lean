module

public import BoundedDegree.Local.Cumulants.Estimates

@[expose] public section

/-!
# The values `S_0, …, S_4` of the local polynomial at `0`
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ} {G : SimpleGraph (Fin N)} {K R : ℝ}

/-- The common constant of the term estimates. -/
def CT (K : ℝ) (Δ L : ℕ) : ℝ := L * (2 * L + 1) * (Wm K Δ L * (4 * CL L))

lemma CT_nonneg (hK : 1 ≤ K) (Δ L : ℕ) : 0 ≤ CT K Δ L := by
  have := one_le_Wm (Δ := Δ) (L := L) hK
  have := one_le_CL L
  unfold CT
  have : 0 ≤ Wm K Δ L * (4 * CL L) := by positivity
  positivity

/-! ## `S_0` -/

/-- The main terms of `S_0`. -/
def Z0 (N j a : ℕ) (n v : ℕ) : ℝ :=
  if n = 1 ∧ v = 1 then -(m2 j) / 2
  else if n = 2 ∧ v = 2 then -(m2 j) ^ 2 * (1 + 1 / N) / 2
  else if n = 2 ∧ v = 1 then (m4 j a - m2 j ^ 2) / (4 * N)
  else if n = 3 ∧ v = 2 then ((N : ℝ) - 1) / N ^ 2
    * (16 * m3 j a ^ 2 + 24 * (m4 j a * m2 j - m2 j ^ 3)) / 16
  else if n = 4 ∧ v = 3 then 3 * (((N : ℝ) - 1) * (N - 2) / N ^ 3) * (m4 j a * m2 j ^ 2 - m2 j ^ 4)
  else 0

lemma cf_self_pred (hN : 0 < N) : cf N 2 1 = 1 / N := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold cf
  rw [Nat.descFactorial_one]
  field_simp

lemma cf_32 (hN : 1 ≤ N) : cf N 3 2 = ((N : ℝ) - 1) / N ^ 2 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold cf
  have e : (N.descFactorial 2 : ℝ) = N * (N - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hN]
    push_cast; ring
  rw [e]; field_simp

lemma cf_43 (hN : 2 ≤ N) : cf N 4 3 = ((N : ℝ) - 1) * (N - 2) / N ^ 3 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold cf
  have e : (N.descFactorial 3 : ℝ) = N * (N - 1) * (N - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  rw [e]; field_simp

/-- The exact term with one constant loop. -/
lemma Ev_101 (h : Ctx Δ N j a G K R) : Ev G j a 1 0 1 0 = ((-(m2 j) / 2 : ℝ) : ℂ) := by
  have h0 := mu_zero h.psi0_ne
  have e : Ev G j a 1 0 1 0 = Tv j a N 1 0 1 0 (fun _ _ => 1) := by
    refine Tv_congr 0 fun τ s hs b hk => ?_
    have hl := noLoop_of_kap hk
    have hτ : τ 0 = false := by
      by_contra hc
      exact hl 0 (by simpa using hc) (Subsingleton.elim _ _)
    have hz : (pat τ s).z = 0 := by rw [pat_z]; rfl
    have hm : (pat τ s).m = 0 := by
      rw [pat_m]; unfold ncst
      rw [card_filter, Fin.sum_univ_one, if_pos hτ]
    have hl' : (pat τ s).l = 1 := by
      rw [pat_l]; unfold ncst
      rw [card_filter, Fin.sum_univ_one, if_pos hτ]
    have : NT G j 1 1 τ s = 1 := by
      unfold NT Pattern.T
      rw [if_neg (pat_hasLoop hl)]
      change (N : ℝ) ^ (pat τ s).z * ((∑ f : Fin 1 ↪ Fin N,
        ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod)
          / ((j : ℝ) ^ (pat τ s).m * (N : ℝ) ^ ((pat τ s).l + (pat τ s).z))) = 1
      have hp : ∀ f : Fin 1 ↪ Fin N,
          ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod = 1 := by
        intro f
        rw [prod_adjL G τ s f, if_pos]
        intro i hi
        rw [Subsingleton.elim i 0, hτ] at hi
        exact absurd hi (by simp)
      rw [sum_congr rfl fun f _ => hp f, hz, hm, hl', sum_const, card_univ,
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_one]
      have : (N : ℝ) ≠ 0 := h.Npos.ne'
      simp [this]
    rw [this, Complex.ofReal_one]
  rw [e, Tv_const h.psi0_ne one_pos, E11, h.mu2, Nat.factorial_one]
  push_cast; ring

/-- The number of darts, as a sum over maps. -/
lemma sum_adj2 (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (x y : Fin 2) (hxy : x ≠ y) :
    ∑ f : Fin 2 ↪ Fin N, (if G.Adj (f x) (f y) then (1 : ℝ) else 0) = N * j := by
  have h1 : ∑ f : Fin 2 ↪ Fin N, (if G.Adj (f x) (f y) then (1 : ℝ) else 0)
      = ∑ f : Fin 2 → Fin N, (if G.Adj (f 0) (f 1) then (1 : ℝ) else 0) := by
    have h2 : ∀ f : Fin 2 → Fin N, (if G.Adj (f x) (f y) then (1 : ℝ) else 0)
        = if G.Adj (f 0) (f 1) then 1 else 0 := by
      intro f
      refine if_congr ?_ rfl rfl
      fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | exact Iff.rfl | exact G.adj_comm _ _
    rw [← sum_congr rfl fun f _ => h2 f]
    refine sum_bij_ne_zero (fun f _ _ => ⇑f) (fun _ _ _ => mem_univ _)
      (fun f _ _ g _ _ he => DFunLike.coe_injective he) (fun g _ hg => ?_) fun _ _ _ => rfl
    have ha : G.Adj (g x) (g y) := by
      by_contra hc
      exact hg (if_neg hc)
    have hinj : Function.Injective g := by
      intro p q hpq
      by_contra hne
      have : g x = g y := by
        have : (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hpq, hpq.symm]
      exact ha.ne this
    exact ⟨⟨g, hinj⟩, mem_univ _, hg, rfl⟩
  rw [h1, ← (finTwoArrowEquiv (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  have h3 : ∀ u : Fin N, ∑ w : Fin N, (if G.Adj u w then (1 : ℝ) else 0) = j := by
    intro u
    rw [sum_boole, ← hG u, Set.ncard_eq_toFinset_card']
    congr 2
    ext w; simp
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [sum_congr rfl fun u _ => h3 u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The exact term with a double link. -/
lemma Ev_202 (h : Ctx Δ N j a G K R) :
    Ev G j a 2 0 2 0 = ((-(m2 j) ^ 2 * (1 + 1 / N) / 2 : ℝ) : ℂ) := by
  have h0 := mu_zero h.psi0_ne
  -- support: two parallel non-loop links, not both adjacency
  have sup : ∀ (τ : Fin 2 → Bool) (s : Fin 2 × Fin 2 → Fin 2), Function.Surjective s →
      ∀ b : Fin 0 → Fin 2, kap (mu j a 0) (items τ s b) ≠ 0 →
      (qof s 0 = qof s 1 ∧ ¬(qof s 0).IsDiag) ∧ ¬(τ 0 = true ∧ τ 1 = true) := by
    intro τ s hs b hk
    obtain ⟨_, hc, _, _, _⟩ := supp h hs hk two_pos
    have hdg : ∀ u, dg (items τ s b) univ u = 2 := by
      have a1 : ∀ u, 2 ≤ dg (items τ s b) univ u := fun u => by
        have x1 := dg_pos τ hs b u
        have x2 := kap_dg_ne_one h.mu1 _ hk u
        omega
      have a2 := sum_dg τ s b
      rw [Fin.sum_univ_two] at a2
      intro u
      have := a1 0
      have := a1 1
      fin_cases u
      · change dg (items τ s b) univ 0 = 2; omega
      · change dg (items τ s b) univ 1 = 2; omega
    have hnd : ∀ i, ¬(qof s i).IsDiag := by
      intro i hi
      have he : s (i, 0) = s (i, 1) := Sym2.mk_isDiag_iff.1 hi
      set u := s (i, 0) with hu
      have hclosed : ∀ k, s (k, 0) = u ↔ s (k, 1) = u := by
        intro k
        by_cases hk' : k = i
        · subst hk'; rw [← he]
        have h2 := hdg u
        rw [dg_items τ s b univ] at h2
        have h3 : (univ : Finset (Fin 2)) = {i, k} := by
          ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; omega
        rw [h3, sum_pair (Ne.symm hk'), ← he, ← hu, if_pos rfl] at h2
        constructor
        · intro x
          rw [if_pos x.symm] at h2
          omega
        · intro x
          rw [if_pos x.symm] at h2
          omega
      have hall := hc (fun w => w = u) hclosed ⟨u, rfl⟩
      have h01 := (hall 0).trans (hall 1).symm
      exact absurd h01 (by decide)
    have huniq : ∀ e e' : Sym2 (Fin 2), ¬e.IsDiag → ¬e'.IsDiag → e = e' := by decide
    have hq : qof s 0 = qof s 1 := huniq _ _ (hnd 0) (hnd 1)
    refine ⟨⟨hq, hnd 0⟩, fun hτ => ?_⟩
    have hdup : Dup (items τ s b) univ (qof s 0) := by
      refine ⟨Sum.inl 0, mem_univ _, Sum.inl 1, mem_univ _, by simp, ?_, ?_⟩
      · exact (apair_items τ s b 0 _).2 ⟨hτ.1, rfl⟩
      · exact (apair_items τ s b 1 _).2 ⟨hτ.2, hq⟩
    obtain ⟨_, h4⟩ := kap_dup h.mu1 _ hk hdup
    have := h4 (s (0, 0)) (Sym2.mem_mk_left _ _)
    rw [hdg] at this
    omega
  -- the value of the weight on the support
  have val : ∀ (τ : Fin 2 → Bool) (s : Fin 2 × Fin 2 → Fin 2),
      (qof s 0 = qof s 1 ∧ ¬(qof s 0).IsDiag) → ¬(τ 0 = true ∧ τ 1 = true) →
      NT G j 2 2 τ s = 1 - (if τ = (fun _ => false) then 1 / (N : ℝ) else 0) := by
    intro τ s hq hτ
    have hnl : NoLoop τ s := by
      intro i _ he
      refine hq.2 ?_
      have : qof s i = qof s 0 := by
        fin_cases i
        exacts [rfl, hq.1.symm]
      rw [← this]
      exact Sym2.mk_isDiag_iff.2 he
    have hz : (pat τ s).z = 0 := by rw [pat_z]; rfl
    have hncst : ncst τ = (if τ 0 = false then 1 else 0) + (if τ 1 = false then 1 else 0) := by
      unfold ncst; rw [card_filter, Fin.sum_univ_two]
    have hN := h.Npos.ne'
    have hj := h.jpos.ne'
    have hprod : ∀ f : Fin 2 ↪ Fin N,
        ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod
          = if ∀ i, τ i = true → G.Adj (f (s (i, 0))) (f (s (i, 1))) then 1 else 0 :=
      fun f => prod_adjL G τ s f
    unfold NT Pattern.T
    rw [if_neg (pat_hasLoop hnl)]
    change (N : ℝ) ^ (pat τ s).z * ((∑ f : Fin 2 ↪ Fin N,
      ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod)
        / ((j : ℝ) ^ (pat τ s).m * (N : ℝ) ^ ((pat τ s).l + (pat τ s).z))) = _
    rw [sum_congr rfl fun f _ => hprod f, hz, pat_m, pat_l, hncst, pow_zero, one_mul, add_zero]
    have one : ∀ i : Fin 2, τ i = true → (∀ k, k ≠ i → τ k = false) →
        ∑ f : Fin 2 ↪ Fin N, (if ∀ k, τ k = true → G.Adj (f (s (k, 0))) (f (s (k, 1))) then (1 : ℝ) else 0)
          = N * j := by
      intro i hi ho
      have hne : s (i, 0) ≠ s (i, 1) := hnl i hi
      rw [← sum_adj2 G h.hG _ _ hne]
      refine sum_congr rfl fun f _ => if_congr ⟨fun x => x i hi, fun x k hk => ?_⟩ rfl rfl
      by_cases hki : k = i
      · rwa [hki]
      · rw [ho k hki] at hk; exact absurd hk (by simp)
    cases h0' : τ 0 <;> cases h1' : τ 1
    · have e : τ = fun _ => false := by
        funext i; fin_cases i
        exacts [h0', h1']
      have hsum : ∑ f : Fin 2 ↪ Fin N,
          (if ∀ k, τ k = true → G.Adj (f (s (k, 0))) (f (s (k, 1))) then (1 : ℝ) else 0)
            = N * (N - 1) := by
        rw [sum_congr rfl fun f _ => if_pos fun k hk => by rw [e] at hk; exact absurd hk (by simp),
          sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
          Nat.cast_sub (by have := h.N5; omega)]
        push_cast; ring
      rw [hsum, if_pos e]
      simp
      field_simp
    · rw [one 1 h1' (fun k hk => by
        have : k = 0 := by omega
        rw [this, h0']), if_neg (show τ ≠ fun _ => false from fun e => by rw [e] at h1'; simp at h1')]
      simp
      field_simp
    · rw [one 0 h0' (fun k hk => by
        have : k = 1 := by omega
        rw [this, h1']), if_neg (show τ ≠ fun _ => false from fun e => by rw [e] at h0'; simp at h0')]
      simp
      field_simp
    · exact absurd ⟨h0', h1'⟩ hτ
  set U : (Fin 2 → Bool) → (Fin 2 × Fin 2 → Fin 2) → ℂ :=
    fun τ _ => if τ = (fun _ => false) then 1 / (N : ℂ) else 0 with hU
  have e : Ev G j a 2 0 2 0
      = Tv j a N 2 0 2 0 (fun _ _ => 1) - Tv j a N 2 0 2 0 U := by
    rw [Tv_sub]
    refine Tv_congr 0 fun τ s hs b hk => ?_
    obtain ⟨hq, hτ⟩ := sup τ s hs b hk
    rw [val τ s hq hτ, hU]
    push_cast
    simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
    split_ifs <;> push_cast <;> ring
  have e2 : Tv j a N 2 0 2 0 U = (((m2 j) ^ 2 / 2 / N : ℝ) : ℂ) := by
    rw [Tv_zero h.psi0_ne]
    have key : ∀ s ∈ shapes 2 2, kap (mu j a 0) (fun i => Sum.inl (lk (fun _ => false) s i))
        = if qof s 0 = qof s 1 ∧ ¬(qof s 0).IsDiag then (m2 j : ℂ) ^ 2 else 0 := by
      intro s hs
      have hs' := (mem_filter.1 hs).2
      have eq0 : kap (mu j a 0) (fun i => Sum.inl (lk (fun _ => false) s i))
          = kap (mu j a 0) (items (fun _ => false) s (Fin.elim0 : Fin 0 → Fin 2)) := by
        rw [← kap_equiv h0 (items (fun _ => false) s (Fin.elim0 : Fin 0 → Fin 2))
          (Equiv.sumEmpty (Fin 2) (Fin 0)).symm]
        rfl
      split_ifs with hq
      swap
      · rw [eq0]
        by_contra hk
        exact hq (sup _ s hs' _ hk).1
      have hM : ∀ B : Finset (Fin 2),
          Mf (momS (mu j a 0)) (fun i => Sum.inl (lk (fun _ => false) s i)) B
            = ∏ u, mu j a 0 (dq (qof s) B u) := by
        intro B
        rw [Mf_momS, if_pos, prod_congr rfl fun u _ => by rw [dg_eq_dq]]
        have : (B.val.map fun i => (Sum.inl (lk (fun _ => false) s i) : Item (Fin 2))).bind apair = 0 := by
          rw [Multiset.bind_map]
          refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
          obtain ⟨i, _, hi⟩ := Multiset.mem_bind.1 hx
          simp [apair, lk] at hi
        unfold Valid
        rw [this]
        simp
      have d : ∀ q : Fin 2 → Sym2 (Fin 2), q 0 = q 1 → ¬(q 0).IsDiag →
          (∀ u, dq q univ u = 2) ∧ (∀ i : Fin 2, ∀ u, dq q {i} u = 1) := by decide +kernel
      obtain ⟨d1, d2⟩ := d (qof s) hq.1 hq.2
      unfold kap
      rw [cum_eq_moment _ _ univ_nonempty, hM, prod_congr rfl fun u _ => by rw [d1, h.mu2],
        prod_const, card_univ, Fintype.card_fin]
      intro B _ hne hBu
      have : ∃ i, B = {i} := by
        have h1 : B.card = 1 := by
          have h2 := card_pos.2 hne
          have h3 : B.card < (univ : Finset (Fin 2)).card :=
            card_lt_card (Finset.ssubset_univ_iff.2 hBu)
          rw [card_univ, Fintype.card_fin] at h3
          omega
        exact card_eq_one.1 h1
      obtain ⟨i, rfl⟩ := this
      refine mul_eq_zero_of_right _ ?_
      rw [hM]
      have : (univ : Finset (Fin 2)) \ {i} = {1 - i} := by
        ext x; simp only [mem_sdiff, mem_univ, true_and, mem_singleton]; omega
      rw [this, prod_eq_zero (mem_univ (0 : Fin 2)) (by rw [d2, h.mu1])]
    have hsum : ∀ s ∈ shapes 2 2, ∑ τ : Fin 2 → Bool,
          kap (mu j a 0) (fun i => Sum.inl (lk τ s i)) * cst' τ * U τ s
        = (if qof s 0 = qof s 1 ∧ ¬(qof s 0).IsDiag then (1 : ℂ) else 0) * ((m2 j : ℂ) ^ 2 / 4 / N) := by
      intro s hs
      rw [sum_eq_single (fun _ => false), key s hs]
      · have : cst' (fun _ : Fin 2 => false) = 1 / 4 := by
          unfold cst' ncst
          norm_num
        rw [this, hU]
        simp only [if_true]
        split_ifs <;> ring
      · intro τ _ hτ
        simp only [hU, if_neg hτ, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    rw [sum_comm, sum_congr rfl hsum, ← sum_mul, sum_boole]
    have hc : ((shapes 2 2).filter fun s => qof s 0 = qof s 1 ∧ ¬(qof s 0).IsDiag).card = 4 := by
      unfold shapes qof
      decide +kernel
    rw [show ((shapes 2 2).filter fun s => qof s 0 = qof s 1 ∧ ¬(qof s 0).IsDiag).card = 4 by
      convert hc]
    have : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
    rw [this]
    push_cast; ring
  rw [e, e2, Tv_const h.psi0_ne two_pos, E22 h0, h.mu2]
  have : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [this]
  push_cast; ring

end

end BoundedDegree.Local
