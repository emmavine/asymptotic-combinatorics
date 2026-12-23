module

public import GrayCodes.Definitions

@[expose] public section

/-!
# Facts on the hypercube, and a combinatorial upper bound
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GrayCodes

open Equiv SimpleGraph CycleLists Splicing

/-! ### Hamming distance on binary words -/

lemma hammingDist_eq_sum {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  unfold hammingDist
  rw [Finset.card_filter]

lemma hammingDist_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      (if a ≠ b then 1 else 0) + hammingDist x y := by
  rw [hammingDist_eq_sum, hammingDist_eq_sum, Fin.sum_univ_succ]
  simp

lemma hammingDist_append {a b : ℕ} (x1 y1 : Fin a → Bool) (x2 y2 : Fin b → Bool) :
    hammingDist (Fin.append x1 x2) (Fin.append y1 y2) = hammingDist x1 y1 + hammingDist x2 y2 := by
  rw [hammingDist_eq_sum, hammingDist_eq_sum, hammingDist_eq_sum, Fin.sum_univ_add]
  simp

lemma Q_adj_iff {n : ℕ} (x y : Fin n → Bool) :
    (Q n).Adj x y ↔ ∃ i, y = Function.update x i (!x i) := by
  change hammingDist x y = 1 ↔ _
  unfold hammingDist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have hj := congrArg (j ∈ ·) hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      eq_iff_iff] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have := hj.2 rfl
      cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [Function.update_of_ne hji]
      by_contra hne
      exact hji (hj.1 (Ne.symm hne))
  · rintro ⟨i, rfl⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hji]

/-- Every vertex of `Q_n` has exactly `n` neighbors. -/
theorem Q_degree (n : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter ((Q n).Adj x)).card = n := by
  have h : Finset.univ.filter ((Q n).Adj x) =
      Finset.univ.image (fun i => Function.update x i (!x i)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Q_adj_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp only at this
  rw [Function.update_self, Function.update_of_ne hne] at this
  cases hx : x i <;> simp_all

/-- "Column" version of the regularity. -/
theorem Q_degree' (n : ℕ) (y : Fin n → Bool) :
    (Finset.univ.filter fun x => (Q n).Adj x y).card = n := by
  have h : (Finset.univ.filter fun x => (Q n).Adj x y) = Finset.univ.filter ((Q n).Adj y) := by
    ext x
    simp [SimpleGraph.adj_comm]
  rw [h, Q_degree]

/-- Number of arcs of `Q_d`. -/
theorem arcs_Q (d : ℕ) : (arcs (Q d)).card = d * 2 ^ d := by
  unfold arcs
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only
  simp_rw [← Finset.card_filter, Q_degree]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, mul_comm]

/-! ### Reflected Gray code -/

/-- Add a leading bit. -/
def cb {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b x

lemma cb_injective {n : ℕ} (b : Bool) : Function.Injective (cb (n := n) b) :=
  Fin.cons_right_injective (α := fun _ => Bool) b

lemma Q_adj_cb {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    (Q (n + 1)).Adj (cb a x) (cb b y) ↔ (if a ≠ b then 1 else 0) + hammingDist x y = 1 := by
  change hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) = 1 ↔ _
  rw [hammingDist_cons]

/-- The reflected Gray code. -/
def grayL : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (grayL n).map (cb false) ++ ((grayL n).reverse).map (cb true)

lemma grayL_length (n : ℕ) : (grayL n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [grayL, ih, pow_succ]; ring

lemma mem_grayL (n : ℕ) (y : Fin n → Bool) : y ∈ grayL n := by
  induction n with
  | zero =>
    simp only [grayL, List.mem_singleton]
    funext i; exact i.elim0
  | succ n ih =>
    have hy : y = cb (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    simp only [grayL, List.mem_append, List.mem_map, List.mem_reverse]
    cases h0 : y 0
    · exact Or.inl ⟨_, ih _, by rw [hy, h0]⟩
    · exact Or.inr ⟨_, ih _, by rw [hy, h0]⟩

lemma grayL_nodup (n : ℕ) : (grayL n).Nodup := by
  induction n with
  | zero => simp [grayL]
  | succ n ih =>
    simp only [grayL]
    rw [List.nodup_append]
    refine ⟨ih.map (cb_injective _), (List.nodup_reverse.2 ih).map (cb_injective _), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    have := congrFun hab 0
    simp [cb] at this

lemma grayL_chain (n : ℕ) : (grayL n).IsChain (Q n).Adj := by
  induction n with
  | zero => simp [grayL]
  | succ n ih =>
    simp only [grayL]
    rw [List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact ih.imp fun a b h => by rw [Q_adj_cb]; simpa using (show hammingDist a b = 1 from h)
    · rw [List.isChain_map, List.isChain_reverse]
      exact ih.imp fun a b h => by
        rw [Q_adj_cb]; simpa using (show hammingDist b a = 1 from h.symm)
    · intro x hx y hy
      rw [List.getLast?_map] at hx
      rw [List.head?_map, List.head?_reverse] at hy
      simp only [Option.mem_def, Option.map_eq_some_iff] at hx hy
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨z', hz', rfl⟩ := hy
      rw [hz] at hz'
      cases hz'
      rw [Q_adj_cb]
      simp

/-- `Q_n` has a Hamiltonian path (reflected Gray code). -/
theorem Q_hamPath (n : ℕ) :
    ∃ t : List (Fin n → Bool), t ≠ [] ∧ t.Nodup ∧ t.IsChain (Q n).Adj ∧ ∀ y, y ∈ t := by
  refine ⟨grayL n, ?_, grayL_nodup n, grayL_chain n, mem_grayL n⟩
  intro h
  have := grayL_length n
  rw [h] at this
  simp at this
  exact absurd this.symm (by positivity)

/-- For `n ≥ 1`, a Hamiltonian path of `Q_n` with at least two vertices, written `y0 :: ty`. -/
theorem Q_hamPath' (n : ℕ) (hn : 1 ≤ n) :
    ∃ (y0 : Fin n → Bool) (ty : List (Fin n → Bool)), ty ≠ [] ∧ (y0 :: ty).Nodup ∧
      (y0 :: ty).IsChain (Q n).Adj ∧ ∀ y, y ∈ y0 :: ty := by
  have hlen := grayL_length n
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rcases hg : grayL n with _ | ⟨y0, _ | ⟨y1, t⟩⟩
  · rw [hg] at hlen; simp at hlen; omega
  · rw [hg] at hlen; simp at hlen; omega
  · refine ⟨y0, y1 :: t, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · rw [← hg]; exact grayL_nodup n
    · rw [← hg]; exact grayL_chain n
    · intro y; rw [← hg]; exact mem_grayL n y

/-- The number of Hamiltonian cycles does not decrease under an isomorphism. -/
theorem ham_le_of_iso {W W' : Type*} [DecidableEq W] [DecidableEq W'] [Fintype W']
    {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    (hamCycleSet G).ncard ≤ (hamCycleSet G').ncard := by
  refine Set.ncard_le_ncard_of_injOn
    (fun E => E.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩) ?_ ?_
  · rintro E ⟨l, hl, rfl⟩
    refine ⟨l.map e, ⟨hl.nodup.map e.injective, fun w => ?_, ?_, by simpa using hl.len⟩, ?_⟩
    · simp only [Set.mem_univ, iff_true, List.mem_map]
      exact ⟨e.symm w, (hl.mem _).2 trivial, e.apply_symm_apply w⟩
    · rw [← List.map_take, ← List.map_append, List.isChain_map]
      exact hl.chain.imp fun a b h => e.map_adj_iff.2 h
    · rw [cE, ← List.map_take, ← List.map_append, pE_map, ← cE]
      ext x
      simp [Finset.mem_map, List.mem_toFinset]
  · intro E _ E' _ h
    exact Finset.map_injective _ h

/-! ### Isomorphisms of Cartesian products -/

/-- The Cartesian product respects isomorphisms. -/
def boxIso {α β α' β' : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {G' : SimpleGraph α'} {H' : SimpleGraph β'} (e₁ : G ≃g G') (e₂ : H ≃g H') :
    G □ H ≃g G' □ H' where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    change G'.Adj (e₁ x1) (e₁ y1) ∧ e₂ x2 = e₂ y2 ∨ H'.Adj (e₂ x2) (e₂ y2) ∧ e₁ x1 = e₁ y1 ↔
      G.Adj x1 y1 ∧ x2 = y2 ∨ H.Adj x2 y2 ∧ x1 = y1
    rw [e₁.map_adj_iff, e₂.map_adj_iff, e₁.injective.eq_iff, e₂.injective.eq_iff]

/-- `Q_a □ Q_b ≃ Q_{a+b}` by concatenation of the coordinates. -/
def appendIso (a b : ℕ) : Q a □ Q b ≃g Q (a + b) where
  toEquiv := Fin.appendEquiv a b
  map_rel_iff' := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    change hammingDist (Fin.append x1 x2) (Fin.append y1 y2) = 1 ↔
      (hammingDist x1 y1 = 1 ∧ x2 = y2 ∨ hammingDist x2 y2 = 1 ∧ x1 = y1)
    rw [hammingDist_append, ← hammingDist_eq_zero (x := x2), ← hammingDist_eq_zero (x := x1)]
    omega

/-- Gray labelling of `C₄`: `0 ↦ 00, 1 ↦ 01, 2 ↦ 11, 3 ↦ 10`. -/
def c4lab : Fin 4 → Fin 2 → Bool :=
  ![![false, false], ![false, true], ![true, true], ![true, false]]

lemma c4lab_injective : Function.Injective c4lab := by
  decide

lemma c4lab_bijective : Function.Bijective c4lab := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨c4lab_injective, by simp⟩

lemma c4lab_adj : ∀ i j : Fin 4, (Q 2).Adj (c4lab i) (c4lab j) ↔ (cycleGraph 4).Adj i j := by
  decide

/-- `C₄ ≃ Q_2`. -/
noncomputable def c4Iso : cycleGraph 4 ≃g Q 2 where
  toEquiv := Equiv.ofBijective c4lab c4lab_bijective
  map_rel_iff' := c4lab_adj _ _

/-- `Q_d □ (Q_b □ C₄) ≃ Q_{d+b+2}`. -/
theorem Q_split (d b : ℕ) : Nonempty (Q d □ (Q b □ cycleGraph 4) ≃g Q (d + b + 2)) := by
  rw [show d + b + 2 = d + (b + 2) by omega]
  exact ⟨(boxIso (RelIso.refl _) ((boxIso (RelIso.refl _) c4Iso).trans (appendIso b 2))).trans
    (appendIso d (b + 2))⟩

/-! ### Cycles and permutations -/

section Cycles

variable {W : Type*}

lemma pE_eq_zipWith (m : List W) : pE m = List.zipWith (fun a b => s(a, b)) m m.tail := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    cases m with
    | nil => rfl
    | cons b m => rw [pE_cons_cons, ih]; rfl

lemma wrap_length (l : List W) (hne : l ≠ []) : (l ++ l.take 1).length = l.length + 1 := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp

lemma wrap_getElem_succ (l : List W) (i : ℕ) (hi : i < l.length)
    (h : i + 1 < (l ++ l.take 1).length) :
    (l ++ l.take 1)[i + 1] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  rcases Nat.lt_or_ge (i + 1) l.length with h' | h'
  · rw [List.getElem_append_left h']
    simp only [Nat.mod_eq_of_lt h']
  · have he : i + 1 = l.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp [he]

lemma perm_apply_inv (π : Perm W) (v : W) : π (π⁻¹ v) = v := π.apply_symm_apply v

lemma perm_inv_apply (π : Perm W) (v : W) : π⁻¹ (π v) = v := π.symm_apply_apply v

variable [DecidableEq W]

lemma mem_cE_iff_formPerm {l : List W} (hl : l.Nodup) (hne : l ≠ []) (e : Sym2 W) :
    e ∈ cE l ↔ ∃ v ∈ l, e = s(v, l.formPerm v) := by
  have hlen := wrap_length l hne
  rw [cE, pE_eq_zipWith, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zipWith, List.length_tail, hlen] at hi
    have hi' : i < l.length := by omega
    refine ⟨l[i], List.getElem_mem _, ?_⟩
    rw [List.getElem_zipWith, List.getElem_tail, List.formPerm_apply_getElem _ hl,
      wrap_getElem_succ l i hi', List.getElem_append_left hi']
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨i, by simp only [List.length_zipWith, List.length_tail, hlen]; omega, ?_⟩
    rw [List.getElem_zipWith, List.getElem_tail, List.formPerm_apply_getElem _ hl,
      wrap_getElem_succ l i hi, List.getElem_append_left hi]

lemma adj_formPerm {G : SimpleGraph W} {l : List W} (hl : l.Nodup)
    (hch : (l ++ l.take 1).IsChain G.Adj) {v : W} (hv : v ∈ l) : G.Adj v (l.formPerm v) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hne : l ≠ [] := List.ne_nil_of_mem hv
  have h := List.isChain_iff_getElem.mp hch i (by rw [wrap_length l hne]; omega)
  rw [List.getElem_append_left hi, wrap_getElem_succ l i hi] at h
  rw [List.formPerm_apply_getElem _ hl]
  exact h

lemma formPerm_ne_inv {l : List W} (hl : l.Nodup) (h3 : 3 ≤ l.length) :
    l.formPerm ≠ l.formPerm⁻¹ := by
  intro h
  have key : l.formPerm (l.formPerm l[0]) = l[0] := by
    calc l.formPerm (l.formPerm l[0]) = l.formPerm⁻¹ (l.formPerm l[0]) := by rw [← h]
      _ = l[0] := perm_inv_apply _ _
  have h0 : l.formPerm l[0] = l[1] := List.formPerm_apply_lt_getElem l hl 0 (by omega)
  have h1 : l.formPerm l[1] = l[2] := List.formPerm_apply_lt_getElem l hl 1 (by omega)
  rw [h0, h1] at key
  have := (hl.getElem_inj_iff).1 key
  omega

variable [Fintype W]

/-- The edges `{v, π v}` of a permutation. -/
def permEdges (π : Perm W) : Finset (Sym2 W) := Finset.univ.image fun v => s(v, π v)

lemma permEdges_inv (π : Perm W) : permEdges π⁻¹ = permEdges π := by
  ext e
  simp only [permEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨π⁻¹ v, by rw [perm_apply_inv, Sym2.eq_swap]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨π v, by rw [perm_inv_apply, Sym2.eq_swap]⟩

lemma permEdges_formPerm {G : SimpleGraph W} {l : List W} (hl : IsCycOn G Set.univ l) :
    permEdges l.formPerm = (cE l).toFinset := by
  have hne : l ≠ [] := by
    intro h; have := hl.len; simp [h] at this
  ext e
  rw [List.mem_toFinset, mem_cE_iff_formPerm hl.nodup hne]
  simp only [permEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v, (hl.mem v).2 trivial, rfl⟩
  · rintro ⟨v, -, rfl⟩; exact ⟨v, rfl⟩

end Cycles

/-- Every Hamiltonian cycle gives two allowed permutations (its two orientations). -/
theorem two_mul_ham_le_allowed {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    2 * (hamCycleSet G).ncard ≤ (allowed G).card := by
  have hfin : (hamCycleSet G).Finite := Set.toFinite _
  have hch : ∀ E, E ∈ hamCycleSet G → ∃ l, IsCycOn G Set.univ l ∧ (cE l).toFinset = E :=
    fun E hE => hE
  choose! L hL using hch
  let f : Finset (Sym2 W) × Bool → Perm W :=
    fun p => if p.2 then (L p.1).formPerm else (L p.1).formPerm⁻¹
  have hmem : ∀ p ∈ hfin.toFinset ×ˢ (Finset.univ : Finset Bool), p.1 ∈ hamCycleSet G := by
    intro p hp
    simpa using (Finset.mem_product.1 hp).1
  have hedges : ∀ p ∈ hfin.toFinset ×ˢ (Finset.univ : Finset Bool), permEdges (f p) = p.1 := by
    rintro ⟨E, b⟩ hp
    obtain ⟨hl, hEl⟩ := hL E (hmem _ hp)
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte]
      rw [permEdges_inv, permEdges_formPerm hl, hEl]
    · simp only [f, ↓reduceIte]
      rw [permEdges_formPerm hl, hEl]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc 2 * hfin.toFinset.card = (hfin.toFinset ×ˢ (Finset.univ : Finset Bool)).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    _ ≤ (allowed G).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · rintro ⟨E, b⟩ hp
        rw [Finset.mem_coe] at hp
        obtain ⟨hl, -⟩ := hL E (hmem _ hp)
        simp only [allowed, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        intro v
        cases b
        · simp only [f, Bool.false_eq_true, ↓reduceIte]
          have := adj_formPerm hl.nodup hl.chain ((hl.mem ((L E).formPerm⁻¹ v)).2 trivial)
          rw [perm_apply_inv] at this
          exact this.symm
        · simp only [f, ↓reduceIte]
          exact adj_formPerm hl.nodup hl.chain ((hl.mem v).2 trivial)
      · rintro ⟨E, b⟩ hp ⟨E', b'⟩ hp' hff
        rw [Finset.mem_coe] at hp hp'
        have h1 := hedges _ hp
        have h2 := hedges _ hp'
        have hEE : E = E' := by
          simp only at h1 h2
          rw [← h1, ← h2]
          exact congrArg permEdges hff
        subst hEE
        obtain ⟨hl, -⟩ := hL E (hmem _ hp)
        have hne := formPerm_ne_inv hl.nodup hl.len
        cases b <;> cases b' <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hff
        · rfl
        · exact absurd hff.symm hne
        · exact absurd hff hne
        · rfl

end GrayCodes
