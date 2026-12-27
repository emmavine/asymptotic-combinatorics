module

public import HamBip.Cycles

/-!
# Decompositions and Latin squares

* `numHamPairs_eq`: the number of squares does not depend on the pairs of rows;
* `numHamPairs_std`: `numHamPairs = 2^⌊n/2⌋ ⌊n/2⌋! numHamDecomp`, for every `n`;
* `decomp_of_pairs`: Theorem A implies Corollary B.
-/

@[expose] public section

namespace HamBip

open Finset Equiv LatinSeq Filter
open OneFactorizations (Apart)
open HamiltonDecompositions (IsHamiltonCycle)
open scoped Classical Topology

variable {n : ℕ}

set_option backward.proofsInPublic true in
/-- The pairs `{0, 1}, {2, 3}, …`. -/
def std (n : ℕ) (q : Fin (n / 2) × Fin 2) : Fin n := ⟨2 * q.1 + q.2, by have := q.1.isLt; have := q.2.isLt; omega⟩

theorem std_injective : Function.Injective (std n) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have h : 2 * (i : ℕ) + a = 2 * (j : ℕ) + b := congrArg Fin.val h
  have := a.isLt; have := b.isLt
  exact Prod.ext (Fin.ext (by change (i : ℕ) = j; omega)) (Fin.ext (by change (a : ℕ) = b; omega))

/-- Permuting the rows. -/
theorem numHamPairs_eq {p p' : Fin (n / 2) × Fin 2 → Fin n} (hp : Function.Injective p) (hp' : Function.Injective p') :
    numHamPairs n p = numHamPairs n p' := by
  obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin n), ∀ q, π (p' q) = p q := by
    set e : {x // x ∈ Set.range p'} ≃ {x // x ∈ Set.range p} := (Equiv.ofInjective p' hp').symm.trans (Equiv.ofInjective p hp)
    refine ⟨e.extendSubtype, fun q => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨q, rfl⟩]
    have : e ⟨p' q, ⟨q, rfl⟩⟩ = ⟨p q, ⟨q, rfl⟩⟩ := by
      change Equiv.ofInjective p hp ((Equiv.ofInjective p' hp').symm (Equiv.ofInjective p' hp' q)) = _
      rw [Equiv.symm_apply_apply]; rfl
    exact congrArg Subtype.val this
  unfold numHamPairs
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr π.symm (Equiv.refl _)) fun F => ?_)
  have ap : ∀ i, (Equiv.arrowCongr π.symm (Equiv.refl (Perm (Fin n)))) F i = F (π i) := fun i => rfl
  refine and_congr ?_ (forall_congr' fun i => by rw [ap, ap, hπ, hπ])
  refine forall_congr' fun c => forall_congr' fun s => ?_
  simp only [ap]
  exact (π.bijective.existsUnique_iff (p := fun i => F i c = s))

/-! ## Lists of pairs -/

/-- The ordered lists of `m` Hamiltonian pairs without common edge. -/
noncomputable def lists (n m : ℕ) : Finset (Fin m → Perm (Fin n) × Perm (Fin n)) :=
  univ.filter fun P => (∀ i, IsHam (P i).1 (P i).2) ∧ ∀ i j, i ≠ j → Disjoint (gr (P i).1 (P i).2) (gr (P j).1 (P j).2)

/-- The ordered lists of `m` Hamilton cycles without common edge. -/
noncomputable def cycles (n m : ℕ) : Finset (Fin m → KG n) :=
  univ.filter fun C => (∀ i, IsHamiltonCycle (C i) ∧ C i ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
    ∀ i j, i ≠ j → Disjoint (C i) (C j)

theorem card_lists (hn : 2 ≤ n) (m : ℕ) : (lists n m).card = 2 ^ m * (cycles n m).card := by
  have maps : ∀ P ∈ lists n m, (fun i => gr (P i).1 (P i).2) ∈ cycles n m := fun P hP => by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hP).2
    exact mem_filter.2 ⟨mem_univ _, fun i => ⟨hamCycle_gr hn (h1 i), gr_le _ _⟩, h2⟩
  rw [card_eq_sum_card_fiberwise maps, sum_congr rfl fun C hC => ?_, sum_const, smul_eq_mul, mul_comm]
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hC).2
    have e : (lists n m).filter (fun P => (fun i => gr (P i).1 (P i).2) = C) =
        Fintype.piFinset fun i => univ.filter fun p : Perm (Fin n) × Perm (Fin n) => IsHam p.1 p.2 ∧ gr p.1 p.2 = C i := by
      ext P
      rw [mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hP, e⟩ i
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hP).2.1 i, congrFun e i⟩
      · intro h
        have e : (fun i => gr (P i).1 (P i).2) = C := funext fun i => (mem_filter.1 (h i)).2.2
        refine ⟨mem_filter.2 ⟨mem_univ _, fun i => (mem_filter.1 (h i)).2.1, fun i j ij => ?_⟩, e⟩
        have ei := congrFun e i
        have ej := congrFun e j
        change Disjoint (gr (P i).1 (P i).2) (gr (P j).1 (P j).2)
        rw [show gr (P i).1 (P i).2 = C i from ei, show gr (P j).1 (P j).2 = C j from ej]; exact h2 i j ij
    rw [e, Fintype.card_piFinset, prod_congr rfl fun i _ => card_pairs hn (h1 i).1 (h1 i).2, prod_const, card_univ, Fintype.card_fin]

/-- Numbering the cycles. -/
theorem card_cycles (hn : 2 ≤ n) (m : ℕ) : (cycles n m).card = m.factorial *
    Nat.card {S : Finset (KG n) // S.card = m ∧ (∀ C ∈ S, IsHamiltonCycle C ∧ C ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
      (S : Set (KG n)).Pairwise Disjoint} := by
  set T := {S : Finset (KG n) // S.card = m ∧ (∀ C ∈ S, IsHamiltonCycle C ∧ C ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
      (S : Set (KG n)).Pairwise Disjoint} with hT
  let f : (Σ S : T, Fin m ≃ S.1) → cycles n m := fun x => ⟨fun i => (x.2 i).1, mem_filter.2 ⟨mem_univ _,
    fun i => x.1.2.2.1 _ (x.2 i).2, fun i j ij => x.1.2.2.2 (x.2 i).2 (x.2 j).2 fun e => ij (x.2.injective (Subtype.ext e))⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨S, hS⟩, e⟩ ⟨⟨S', hS'⟩, e'⟩ h
      have h : ∀ i, (e i).1 = (e' i).1 := fun i => congrFun (congrArg Subtype.val h) i
      have : S = S' := by
        ext C
        constructor
        · intro hC
          have := h (e.symm ⟨C, hC⟩)
          rw [e.apply_symm_apply] at this
          rw [show C = (e' (e.symm ⟨C, hC⟩)).1 from this]; exact (e' _).2
        · intro hC
          have := h (e'.symm ⟨C, hC⟩)
          rw [e'.apply_symm_apply] at this
          rw [show C = (e (e'.symm ⟨C, hC⟩)).1 from this.symm]; exact (e _).2
      subst this
      have : e = e' := Equiv.ext fun i => Subtype.ext (h i)
      rw [this]
    · rintro ⟨C, hC⟩
      obtain ⟨h1, h2⟩ := (mem_filter.1 hC).2
      have inj : Function.Injective C := fun i j e => by
        by_contra ij
        have d := h2 i j ij
        rw [e] at d
        have b : C j = ⊥ := disjoint_self.1 d
        have h := (h1 j).1.2 (.inl ⟨0, by omega⟩)
        rw [b] at h
        have : (⊥ : KG n).neighborSet (.inl ⟨0, by omega⟩) = ∅ := by ext x; simp
        rw [this, Set.ncard_empty] at h; omega
      have mem : ∀ i, C i ∈ univ.image C := fun i => mem_image_of_mem _ (mem_univ i)
      refine ⟨⟨⟨univ.image C, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin], fun D hD => ?_,
        fun D hD D' hD' ne => ?_⟩, Equiv.ofBijective (fun i => ⟨C i, mem i⟩) ⟨fun i j e => inj (congrArg Subtype.val e), fun D => ?_⟩⟩, ?_⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hD; exact h1 i
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hD
        obtain ⟨j, -, rfl⟩ := mem_image.1 hD'
        exact h2 i j fun e => ne (by rw [e])
      · obtain ⟨i, -, hi⟩ := mem_image.1 D.2
        exact ⟨i, Subtype.ext hi⟩
      · rfl
  have c := Nat.card_eq_of_bijective f bij
  rw [Nat.card_eq_fintype_card (α := cycles n m), Fintype.card_coe] at c
  rw [← c, Nat.card_sigma, sum_congr rfl fun S _ => ?_, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
  · have : Fintype.card (Fin m) = Fintype.card S.1 := by rw [Fintype.card_fin, Fintype.card_coe]; exact S.2.1.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq this), Fintype.card_fin]

/-! ## Lists of pairs and Latin squares -/

/-- The rows of a list of pairs. -/
def rows {m : ℕ} (P : Fin m → Perm (Fin n) × Perm (Fin n)) (j : Fin (2 * m)) : Perm (Fin n) :=
  if (j : ℕ) % 2 = 0 then (P ⟨j / 2, by have := j.isLt; omega⟩).1 else (P ⟨j / 2, by have := j.isLt; omega⟩).2

theorem rows_partial (hn : 2 ≤ n) {m : ℕ} {P : Fin m → Perm (Fin n) × Perm (Fin n)} (hP : P ∈ lists n m) : IsPartial (rows P) := by
  obtain ⟨h1, h2⟩ := (mem_filter.1 hP).2
  intro i j ij
  unfold rows
  by_cases e : (⟨i / 2, by have := i.isLt; omega⟩ : Fin m) = ⟨j / 2, by have := j.isLt; omega⟩
  · have e' : (i : ℕ) / 2 = j / 2 := congrArg Fin.val e
    have ne : (i : ℕ) ≠ j := fun h => ij (Fin.ext h)
    rw [e]
    split_ifs with a b b
    · omega
    · exact (h1 _).apart hn
    · exact ((h1 _).apart hn).symm
    · omega
  · have d := disjoint_gr.1 (h2 _ _ e)
    split_ifs with a b b
    exacts [d.1.1, d.1.2, d.2.1, d.2.2]

theorem card_lists_latin (hn : 2 ≤ n) : numHamPairs n (std n) = (lists n (n / 2)).card := by
  unfold numHamPairs
  let f : {F : Fin n → Perm (Fin n) // IsLatinSquare F ∧ ∀ i, IsHam (F (std n (i, 0))) (F (std n (i, 1)))} → lists n (n / 2) :=
    fun F => ⟨fun i => (F.1 (std n (i, 0)), F.1 (std n (i, 1))), mem_filter.2 ⟨mem_univ _, F.2.2, fun i j ij => by
      have h := (isLatinSquare_iff F.1).1 F.2.1
      have far : ∀ a b, Apart (F.1 (std n (i, a))) (F.1 (std n (j, b))) := fun a b =>
        h fun e => ij (congrArg Prod.fst (std_injective e))
      exact disjoint_gr.2 ⟨⟨far 0 0, far 0 1⟩, far 1 0, far 1 1⟩⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨F, hF⟩ ⟨F', hF'⟩ h
      have h := congrArg Subtype.val h
      -- the rows of the pairs are the same
      have low : ∀ k : Fin n, (k : ℕ) < 2 * (n / 2) → F k = F' k := by
        intro k hk
        have hi : (k : ℕ) / 2 < n / 2 := by omega
        have h := congrFun h ⟨k / 2, hi⟩
        rcases Nat.mod_two_eq_zero_or_one k with e | e
        · have s : std n (⟨k / 2, hi⟩, 0) = k := Fin.ext (by change 2 * ((k : ℕ) / 2) + 0 = k; omega)
          have := (Prod.mk.inj h).1
          rwa [s] at this
        · have s : std n (⟨k / 2, hi⟩, 1) = k := Fin.ext (by change 2 * ((k : ℕ) / 2) + 1 = k; omega)
          have := (Prod.mk.inj h).2
          rwa [s] at this
      refine Subtype.ext (funext fun k => ?_)
      by_cases hk : (k : ℕ) < 2 * (n / 2)
      · exact low k hk
      · refine Equiv.ext fun c => ?_
        obtain ⟨i, hi, -⟩ := hF'.1 c (F k c)
        have : i = k := by
          by_contra ne
          have il : (i : ℕ) < 2 * (n / 2) := by
            have := i.isLt; have := k.isLt
            have : (i : ℕ) ≠ k := fun h => ne (Fin.ext h)
            omega
          have hi : F' i c = F k c := hi
          rw [← low i il] at hi
          exact (isLatinSquare_iff F).1 hF.1 ne c hi
        rw [this] at hi; exact hi.symm
    · rintro ⟨P, hP⟩
      have part := rows_partial hn hP
      -- the last row, if `n` is odd
      obtain ⟨last, hl⟩ : ∃ last : Perm (Fin n), 2 * (n / 2) < n → ∀ j, Apart (rows P j) last := by
        by_cases h : 2 * (n / 2) < n
        · obtain ⟨last, hl⟩ := card_pos.1 (Z_rem_pos part h)
          exact ⟨last, fun _ j c e => by
            have := (mem_filter.1 hl).2 c
            rw [rem_apply] at this
            exact this j e⟩
        · exact ⟨1, fun h' => absurd h' h⟩
      set F : Fin n → Perm (Fin n) := fun k => if h : (k : ℕ) < 2 * (n / 2) then rows P ⟨k, h⟩ else last with hF
      have Flow : ∀ (k : Fin n) (h : (k : ℕ) < 2 * (n / 2)), F k = rows P ⟨k, h⟩ := fun k h => dif_pos h
      have Fhigh : ∀ k : Fin n, ¬(k : ℕ) < 2 * (n / 2) → F k = last := fun k h => dif_neg h
      have F0 : ∀ i, F (std n (i, 0)) = (P i).1 := fun i => by
        have h : ((std n (i, 0) : Fin n) : ℕ) < 2 * (n / 2) := by change 2 * (i : ℕ) + 0 < _; have := i.isLt; omega
        rw [Flow _ h]; unfold rows
        have e0 : (2 * (i : ℕ) + 0) % 2 = 0 := by omega
        have e1 : (2 * (i : ℕ) + 0) / 2 = i := by omega
        rw [if_pos (show ((std n (i, 0) : Fin n) : ℕ) % 2 = 0 from e0)]
        exact congrArg (fun q => (P q).1) (Fin.ext e1)
      have F1 : ∀ i, F (std n (i, 1)) = (P i).2 := fun i => by
        have h : ((std n (i, 1) : Fin n) : ℕ) < 2 * (n / 2) := by change 2 * (i : ℕ) + 1 < _; have := i.isLt; omega
        rw [Flow _ h]; unfold rows
        have e0 : ¬(2 * (i : ℕ) + 1) % 2 = 0 := by omega
        have e1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
        rw [if_neg (show ¬((std n (i, 1) : Fin n) : ℕ) % 2 = 0 from e0)]
        exact congrArg (fun q => (P q).2) (Fin.ext e1)
      have latin : IsLatinSquare F := by
        rw [isLatinSquare_iff]
        intro i j ij
        have ne : (i : ℕ) ≠ j := fun h => ij (Fin.ext h)
        by_cases hi : (i : ℕ) < 2 * (n / 2) <;> by_cases hj : (j : ℕ) < 2 * (n / 2)
        · rw [Flow i hi, Flow j hj]; exact part fun e => ne (Fin.mk.inj_iff.1 e)
        · rw [Flow i hi, Fhigh j hj]; exact hl (by have := j.isLt; omega) _
        · rw [Fhigh i hi, Flow j hj]; exact (hl (by have := i.isLt; omega) _).symm
        · have := i.isLt; have := j.isLt; omega
      refine ⟨⟨F, latin, fun i => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
      · rw [F0, F1]; exact (mem_filter.1 hP).2.1 i
      · exact Prod.ext (F0 i) (F1 i)
  rw [Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Decompositions and Latin squares**: `2^⌊n/2⌋ ⌊n/2⌋! HD_n` is the number of Latin squares whose given pairs of rows are all
Hamiltonian. -/
theorem numHamPairs_std (hn : 2 ≤ n) : numHamPairs n (std n) = 2 ^ (n / 2) * (n / 2).factorial * numHamDecomp n := by
  rw [card_lists_latin hn, card_lists hn, card_cycles hn, mul_assoc]; rfl

/-- **Theorem A implies Corollary B.** -/
theorem decomp_of_pairs (h : TheoremPairs) : TheoremDecomp := by
  rw [TheoremDecomp, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, h⟩ := h (ε / 2) (by positivity)
  refine ⟨max n₀ 2, fun n hn => ?_⟩
  have h2 : 2 ≤ n := (le_max_right _ _).trans hn
  have := h n ((le_max_left _ _).trans hn) (std n) std_injective
  rw [numHamPairs_std h2] at this
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt this (by linarith))
  congr 2
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L0 : (numLatin n : ℝ) ≠ 0 := by exact_mod_cast (numLatin_pos n).ne'
  have f0 : ((n / 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (n / 2).factorial_ne_zero
  have e : (Real.exp 1 / (2 * n)) ^ (n / 2) = (Real.exp 1 / n) ^ (n / 2) / 2 ^ (n / 2) := by
    rw [← div_pow]; congr 1; field_simp
  rw [e]; push_cast; field_simp

end HamBip
