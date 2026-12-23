module

public import MatchingPositivity.Simple
public import MatchingPositivity.Complete

/-! # From configurations to simple graphs -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {n d : ℕ}

/-- the graph of a configuration -/
def Gr (π : Equiv.Perm (Pt n d)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr w => ∃ a, (π (u, a)).1 = w
    | Sum.inr w, Sum.inl u => ∃ a, (π (u, a)).1 = w
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h⟩

lemma Gr_adj (π : Equiv.Perm (Pt n d)) (u w : Fin n) :
    (Gr π).Adj (Sum.inl u) (Sum.inr w) ↔ ∃ a, (π (u, a)).1 = w := Iff.rfl

lemma Gr_adj' (π : Equiv.Perm (Pt n d)) (u w : Fin n) :
    (Gr π).Adj (Sum.inr w) (Sum.inl u) ↔ ∃ a, (π (u, a)).1 = w := Iff.rfl

/-- the edge of a half-edge -/
def eps (π : Equiv.Perm (Pt n d)) (x : Pt n d) : Sym2 (Fin n ⊕ Fin n) :=
  s(Sum.inl x.1, Sum.inr (π x).1)

lemma eps_injective {π : Equiv.Perm (Pt n d)} (h : Simple π) : Function.Injective (eps π) := by
  rintro ⟨u, a⟩ ⟨u', a'⟩ he
  simp only [eps, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at he
  obtain ⟨rfl, h2⟩ := he
  by_contra hne
  exact h u a a' (fun h' => hne (by rw [h'])) h2

lemma mem_edgeSet_Gr (π : Equiv.Perm (Pt n d)) (e : Sym2 (Fin n ⊕ Fin n)) :
    e ∈ (Gr π).edgeSet ↔ ∃ x, eps π x = e := by
  constructor
  · induction e using Sym2.ind with
    | _ x y =>
    intro h
    rw [SimpleGraph.mem_edgeSet] at h
    rcases x with u | w <;> rcases y with u' | w'
    · exact absurd h (by simp [Gr])
    · obtain ⟨a, rfl⟩ := (Gr_adj π u w').1 h
      exact ⟨(u, a), rfl⟩
    · obtain ⟨a, rfl⟩ := (Gr_adj' π u' w).1 h
      exact ⟨(u', a), Sym2.eq_swap⟩
    · exact absurd h (by simp [Gr])
  · rintro ⟨x, rfl⟩
    exact ⟨x.2, rfl⟩

lemma eps_meet (π : Equiv.Perm (Pt n d)) (x y : Pt n d) :
    (∃ v, v ∈ eps π x ∧ v ∈ eps π y) ↔ x.1 = y.1 ∨ (π x).1 = (π y).1 := by
  simp only [eps, Sym2.mem_iff]
  constructor
  · rintro ⟨v, rfl | rfl, h | h⟩ <;> simp at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨Sum.inl x.1, Or.inl rfl, Or.inl (by rw [h])⟩
    · exact ⟨Sum.inr (π x).1, Or.inr rfl, Or.inr (by rw [h])⟩

/-- matchings of the graph and of the configuration -/
theorem matchingNumber_Gr {π : Equiv.Perm (Pt n d)} (h : Simple π) (i : ℕ) :
    matchingNumber (Gr π) i = mc π i := by
  classical
  have hinj := eps_injective h
  have hset : {M : Finset (Sym2 (Fin n ⊕ Fin n)) | (∀ e ∈ M, e ∈ (Gr π).edgeSet) ∧ #M = i ∧
      ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f} =
      ↑(({S ∈ slice (Pt n d) i | Transversal S ∧ Transversal (S.map π.toEmbedding)} :
        Finset (Finset (Pt n d))).image fun S => S.image (eps π)) := by
    ext M
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_filter, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hM : (univ.filter fun x => eps π x ∈ M).image (eps π) = M := by
        ext e; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro he
          obtain ⟨x, rfl⟩ := (mem_edgeSet_Gr π e).1 (h1 e he)
          exact ⟨x, he, rfl⟩
      have key : ∀ x y : Pt n d, eps π x ∈ M → eps π y ∈ M →
          (x.1 = y.1 ∨ (π x).1 = (π y).1) → x = y := by
        intro x y hx hy hxy
        by_contra hne
        obtain ⟨v, hv1, hv2⟩ := (eps_meet π x y).2 hxy
        exact h3 _ hx _ hy (fun he => hne (hinj he)) v hv1 hv2
      refine ⟨univ.filter fun x => eps π x ∈ M, ⟨?_, ?_, ?_⟩, hM⟩
      · rw [← card_image_of_injective _ hinj, hM, h2]
      · intro x hx y hy hxy
        exact key x y (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 (Or.inl hxy)
      · intro x hx y hy hxy
        obtain ⟨x, hx', rfl⟩ := mem_map.1 (mem_coe.1 hx)
        obtain ⟨y, hy', rfl⟩ := mem_map.1 (mem_coe.1 hy)
        rw [key x y (mem_filter.1 hx').2 (mem_filter.1 hy').2 (Or.inr hxy)]
    · rintro ⟨S, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨fun e he => ?_, by rw [card_image_of_injective _ hinj, h1], ?_⟩
      · obtain ⟨x, -, rfl⟩ := mem_image.1 he
        exact (mem_edgeSet_Gr π _).2 ⟨x, rfl⟩
      · intro e he f hf hef v hve hvf
        obtain ⟨x, hx, rfl⟩ := mem_image.1 he
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
        apply hef
        rcases (eps_meet π x y).1 ⟨v, hve, hvf⟩ with h4 | h4
        · rw [h2 (mem_coe.2 hx) (mem_coe.2 hy) h4]
        · have := h3 (mem_coe.2 (mem_map_of_mem π.toEmbedding hx))
            (mem_coe.2 (mem_map_of_mem π.toEmbedding hy)) h4
          rw [π.injective this]
  rw [matchingNumber, hset, Set.ncard_coe_finset, card_image_of_injective _ (image_injective hinj), mc]

lemma ncard_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = Fintype.card {x // p x} := by
  rw [Fintype.card_subtype, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- the neighbours on the other side -/
abbrev NL (G : SimpleGraph (Fin n ⊕ Fin n)) (u : Fin n) := {w : Fin n // G.Adj (Sum.inl u) (Sum.inr w)}
abbrev NR (G : SimpleGraph (Fin n ⊕ Fin n)) (w : Fin n) := {u : Fin n // G.Adj (Sum.inl u) (Sum.inr w)}

lemma card_NL {G : SimpleGraph (Fin n ⊕ Fin n)} (hG : G ∈ biregular n d) (u : Fin n) :
    Nat.card (NL G u) = d := by
  rw [← hG.2 (Sum.inl u), ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun w => ⟨Sum.inr w.1, w.2⟩) ⟨?_, ?_⟩)
  · intro a b h; exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  · rintro ⟨y | w, hw⟩
    · exact absurd (hG.1 hw) (by simp)
    · exact ⟨⟨w, hw⟩, rfl⟩

lemma card_NR {G : SimpleGraph (Fin n ⊕ Fin n)} (hG : G ∈ biregular n d) (w : Fin n) :
    Nat.card (NR G w) = d := by
  rw [← hG.2 (Sum.inr w), ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨Sum.inl u.1, u.2.symm⟩) ⟨?_, ?_⟩)
  · intro a b h; exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  · rintro ⟨u | y, hw⟩
    · exact ⟨⟨u, SimpleGraph.Adj.symm hw⟩, rfl⟩
    · exact absurd (hG.1 hw) (by simp)

lemma Gr_mem {π : Equiv.Perm (Pt n d)} (h : Simple π) : Gr π ∈ biregular n d := by
  refine ⟨?_, ?_⟩
  · rintro (x | x) (y | y) hxy
    · exact absurd hxy (by simp [Gr])
    · simp
    · simp
    · exact absurd hxy (by simp [Gr])
  · rintro (u | w)
    · rw [← Nat.card_coe_set_eq]
      refine (Nat.card_congr (Equiv.ofBijective
        (fun a : Fin d => (⟨Sum.inr (π (u, a)).1, a, rfl⟩ : (Gr π).neighborSet (Sum.inl u))) ⟨?_, ?_⟩)).symm.trans (Nat.card_fin d)
      · intro a b hab
        by_contra hne
        exact h u a b hne (Sum.inr_injective (congrArg Subtype.val hab))
      · rintro ⟨y | w, hw⟩
        · exact absurd hw (by simp [Gr])
        · obtain ⟨a, rfl⟩ := hw; exact ⟨a, rfl⟩
    · rw [← Nat.card_coe_set_eq]
      refine (Nat.card_congr (Equiv.ofBijective
        (fun b : Fin d => (⟨Sum.inl (π.symm (w, b)).1, (π.symm (w, b)).2, by
          simp⟩ : (Gr π).neighborSet (Sum.inr w))) ⟨?_, ?_⟩)).symm.trans (Nat.card_fin d)
      · intro b b' hab
        have h1 : (π.symm (w, b)).1 = (π.symm (w, b')).1 :=
          Sum.inl_injective (congrArg Subtype.val hab)
        by_contra hne
        have h2 : (π.symm (w, b)).2 ≠ (π.symm (w, b')).2 := fun h2 =>
          hne (congrArg Prod.snd (π.symm.injective (Prod.ext h1 h2)))
        refine h (π.symm (w, b)).1 _ _ h2 ?_
        have e1 : ((π.symm (w, b)).1, (π.symm (w, b)).2) = π.symm (w, b) := rfl
        have e2 : ((π.symm (w, b)).1, (π.symm (w, b')).2) = π.symm (w, b') := by rw [h1]
        rw [e1, e2]; simp
      · rintro ⟨u | y, hw⟩
        · obtain ⟨a, rfl⟩ := hw
          exact ⟨(π (u, a)).2, Subtype.ext (by simp)⟩
        · exact absurd hw (by simp [Gr])

lemma adj_of {π : Equiv.Perm (Pt n d)} {G : SimpleGraph (Fin n ⊕ Fin n)} (h : Gr π = G) (u : Fin n)
    (a : Fin d) : G.Adj (Sum.inl u) (Sum.inr (π (u, a)).1) := by subst h; exact ⟨a, rfl⟩

lemma adj_of' {π : Equiv.Perm (Pt n d)} {G : SimpleGraph (Fin n ⊕ Fin n)} (h : Gr π = G) (w : Fin n)
    (b : Fin d) : G.Adj (Sum.inl (π.symm (w, b)).1) (Sum.inr w) := by
  subst h; exact ⟨(π.symm (w, b)).2, by simp⟩

lemma of_adj {π : Equiv.Perm (Pt n d)} {G : SimpleGraph (Fin n ⊕ Fin n)} (h : Gr π = G) {u w : Fin n}
    (hG : G.Adj (Sum.inl u) (Sum.inr w)) : ∃ a, (π (u, a)).1 = w := by subst h; exact hG

lemma symm_aux {G : SimpleGraph (Fin n ⊕ Fin n)} (e : (u : Fin n) → Fin d ≃ NL G u) {u u₀ : Fin n}
    (h : u₀ = u) (a : Fin d) (hadj : G.Adj (Sum.inl u₀) (Sum.inr (e u a).1)) :
    (e u₀).symm ⟨(e u a).1, hadj⟩ = a := by subst h; simp

lemma symm_aux' {G : SimpleGraph (Fin n ⊕ Fin n)} (f : (w : Fin n) → Fin d ≃ NR G w) {w w₀ : Fin n}
    (h : w₀ = w) (b : Fin d) (hadj : G.Adj (Sum.inl (f w b).1) (Sum.inr w₀)) :
    (f w₀).symm ⟨(f w b).1, hadj⟩ = b := by subst h; simp

/-- the configurations of a given graph -/
noncomputable def fibEquiv {G : SimpleGraph (Fin n ⊕ Fin n)} (hG : G ∈ biregular n d) :
    {π : Equiv.Perm (Pt n d) // Simple π ∧ Gr π = G} ≃
      ((u : Fin n) → Fin d ≃ NL G u) × ((w : Fin n) → Fin d ≃ NR G w) where
  toFun π :=
    (fun u => Equiv.ofBijective
      (fun a => ⟨(π.1 (u, a)).1, adj_of π.2.2 u a⟩) ⟨fun a b hab => by
        by_contra hne; exact π.2.1 u a b hne (congrArg Subtype.val hab), fun ⟨w, hw⟩ => by
        obtain ⟨a, ha⟩ := of_adj π.2.2 hw; exact ⟨a, Subtype.ext ha⟩⟩,
    fun w => Equiv.ofBijective
      (fun b => ⟨(π.1.symm (w, b)).1, adj_of' π.2.2 w b⟩)
      ⟨fun b b' hab => by
        have h1 : (π.1.symm (w, b)).1 = (π.1.symm (w, b')).1 := congrArg Subtype.val hab
        by_contra hne
        have h2 : (π.1.symm (w, b)).2 ≠ (π.1.symm (w, b')).2 := fun h2 =>
          hne (congrArg Prod.snd (π.1.symm.injective (Prod.ext h1 h2)))
        refine π.2.1 (π.1.symm (w, b)).1 _ _ h2 ?_
        have e1 : ((π.1.symm (w, b)).1, (π.1.symm (w, b)).2) = π.1.symm (w, b) := rfl
        have e2 : ((π.1.symm (w, b)).1, (π.1.symm (w, b')).2) = π.1.symm (w, b') := by rw [h1]
        rw [e1, e2]; simp, fun ⟨u, hu⟩ => by
        obtain ⟨a, rfl⟩ := of_adj π.2.2 hu
        exact ⟨(π.1 (u, a)).2, Subtype.ext (by simp)⟩⟩)
  invFun ef := ⟨
    { toFun := fun x => ((ef.1 x.1 x.2).1, (ef.2 (ef.1 x.1 x.2).1).symm ⟨x.1, (ef.1 x.1 x.2).2⟩)
      invFun := fun y => ((ef.2 y.1 y.2).1, (ef.1 (ef.2 y.1 y.2).1).symm ⟨y.1, (ef.2 y.1 y.2).2⟩)
      left_inv := fun ⟨u, a⟩ => Prod.ext (by simp) (symm_aux ef.1 (by simp) a _)
      right_inv := fun ⟨w, b⟩ => Prod.ext (by simp) (symm_aux' ef.2 (by simp) b _) }, by
    constructor
    · intro u a a' hne h
      exact hne ((ef.1 u).injective (Subtype.ext h))
    · ext x y
      have key : ∀ u w, (∃ a, (ef.1 u a).1 = w) ↔ G.Adj (Sum.inl u) (Sum.inr w) := by
        intro u w
        constructor
        · rintro ⟨a, rfl⟩; exact (ef.1 u a).2
        · intro h; exact ⟨(ef.1 u).symm ⟨w, h⟩, by simp⟩
      rcases x with u | w <;> rcases y with u' | w'
      · exact iff_of_false (fun h => h) (fun h => absurd (hG.1 h) (by simp))
      · exact key u w'
      · exact (key u' w).trans (G.adj_comm _ _)
      · exact iff_of_false (fun h => h) (fun h => absurd (hG.1 h) (by simp))⟩
  left_inv := fun ⟨π, h⟩ => by
    apply Subtype.ext
    refine Equiv.ext fun x => Prod.ext rfl ?_
    refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
    change x.1 = (π.symm ((π x).1, (π x).2)).1
    simp
  right_inv := fun ⟨e, f⟩ => by
    refine Prod.ext (funext fun u => Equiv.ext fun a => Subtype.ext rfl)
      (funext fun w => Equiv.ext fun b => Subtype.ext rfl)

lemma card_fiber {G : SimpleGraph (Fin n ⊕ Fin n)} (hG : G ∈ biregular n d) :
    Nat.card {π : Equiv.Perm (Pt n d) // Simple π ∧ Gr π = G} = (d.factorial ^ n) ^ 2 := by
  classical
  rw [Nat.card_congr (fibEquiv hG), Nat.card_prod, Nat.card_pi, Nat.card_pi, sq]
  have h1 : ∀ u, Nat.card (Fin d ≃ NL G u) = d.factorial := by
    intro u
    have e : Fin d ≃ NL G u := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_NL hG, Nat.card_fin])
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]
  have h2 : ∀ w, Nat.card (Fin d ≃ NR G w) = d.factorial := by
    intro w
    have e : Fin d ≃ NR G w := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_NR hG, Nat.card_fin])
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]
  simp only [h1, h2, prod_const, card_univ, Fintype.card_fin]

open Classical in
/-- counting graphs through configurations -/
lemma card_through (P : SimpleGraph (Fin n ⊕ Fin n) → Prop) :
    #{π : Equiv.Perm (Pt n d) | Simple π ∧ P (Gr π)} =
      {G ∈ biregular n d | P G}.ncard * (d.factorial ^ n) ^ 2 := by
  have e : {G ∈ biregular n d | P G}.ncard =
      #{G : SimpleGraph (Fin n ⊕ Fin n) | G ∈ biregular n d ∧ P G} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext G; simp
  rw [e, card_eq_sum_card_fiberwise (f := Gr)
    (t := ({G : SimpleGraph (Fin n ⊕ Fin n) | G ∈ biregular n d ∧ P G} : Finset _))]
  · refine sum_const_nat fun G hG => ?_
    obtain ⟨hG1, hG2⟩ := (mem_filter.1 hG).2
    rw [← card_fiber hG1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext π
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hG2⟩, b⟩
  · intro π hπ
    have hπ := (mem_filter.1 (mem_coe.1 hπ)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, Gr_mem hπ.1, hπ.2⟩)

/-! ### Positivity for a good configuration -/

lemma mc_zero (π : Equiv.Perm (Pt n d)) : mc π 0 = 1 := by
  have : ({S ∈ slice (Pt n d) 0 | Transversal S ∧ Transversal (S.map π.toEmbedding)} :
      Finset (Finset (Pt n d))) = {∅} := by
    ext S
    simp only [mem_filter, mem_powersetCard, card_eq_zero, mem_singleton]
    constructor
    · intro h; exact h.1.2
    · rintro rfl; simp [Transversal]
  rw [mc, this, card_singleton]

lemma mc_one (π : Equiv.Perm (Pt n d)) : mc π 1 = n * d := by
  rw [mc, filter_true_of_mem]
  · simp
  · intro S hS
    obtain ⟨x, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hS).2
    simp [Transversal]

/-- strict positivity of all the differences of order at least two -/
def StrictPositive {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ k i : ℕ, 2 ≤ k → i + k ≤ Fintype.card V / 2 → 0 < (fwdDiff 1)^[k] (logRatio G d) i

theorem positive_of_config (hd : 3 ≤ d) {R K : ℝ} (hR : 1 < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Pt n d), Simple π → failK R K π = 0 →
      GraphPositive (Gr π) d ∧ StrictPositive (Gr π) d := by
  filter_upwards [positive_of_norm hd hR hK, eventually_ge_atTop 1] with n hn hn1 π hs hf
  have hf' : (∀ i ≤ n, 0 < W π i) ∧ nnorm n R (fun i => Real.log (W π i)) ≤ K := by
    by_contra h
    rw [failK, if_neg h] at hf; exact one_ne_zero hf
  obtain ⟨hW, hnorm⟩ := hf'
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; ring
  have hhalf : Fintype.card (Fin n ⊕ Fin n) / 2 = n := by omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have w0 : W π 0 = 1 := by simp [W, mc_zero, mu]
  have w1 : W π 1 = 1 := by simp [W, mc_one, mu]; field_simp
  have hD : ∀ i ≤ n, logRatio (Gr π) d i = D0 n d i + Real.log (W π i) := by
    intro i hi
    have hmu := mu_pos hd hi
    have e1 : (mc π i : ℝ) = mu n d i * W π i := by rw [W]; field_simp
    rw [logRatio, matchingNumber_Gr hs, matchingNumber_complete i (by omega), hcard, D0, e1,
      mul_div_right_comm, Real.log_mul (by positivity) (hW i hi).ne']
    push_cast; ring
  obtain ⟨h1, h2⟩ := hn (fun i => Real.log (W π i)) (logRatio (Gr π) d) hnorm (by simp [w0])
    (by simp [w1]) hD
  refine ⟨⟨fun i hi => ?_, fun k i hik => h1 k i (by omega)⟩, fun k i hk hik => h2 k i hk (by omega)⟩
  rw [hhalf] at hi
  rw [matchingNumber_Gr hs]
  have := hW i hi
  have hmu := mu_pos hd hi
  rw [W, div_pos_iff_of_pos_right hmu] at this
  exact_mod_cast this

/-- Graph positivity, with strict inequalities, for almost all graphs with given parts. -/
theorem given_parts (hd : 3 ≤ d) : Tendsto (fun n : ℕ =>
    ({G ∈ biregular n d | ¬ (GraphPositive G d ∧ StrictPositive G d)}.ncard : ℝ) /
      (biregular n d).ncard) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR, hK⟩ := log_tight hd
  obtain ⟨c, hc, hsimple⟩ := simple_lower hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK0, hfail⟩ := hK (c * (ε / 2)) (by positivity)
  rw [← eventually_atTop]
  filter_upwards [hfail, hsimple, positive_of_config hd hR hK0] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set F := (n * d).factorial with hF
  have hF0 : (0 : ℝ) < F := by positivity
  set T := (d.factorial ^ n) ^ 2 with hT
  have hT0 : (0 : ℝ) < T := by positivity
  have c1 := card_through (n := n) (d := d) (fun _ => True)
  have c2 := card_through (n := n) (d := d) (fun G => ¬ (GraphPositive G d ∧ StrictPositive G d))
  have a1 : avg (n := n) (d := d) (fun π => if Simple π then 1 else 0) =
      (biregular n d).ncard * T / F := by
    have : {G ∈ biregular n d | True} = biregular n d := by ext; simp
    rw [this] at c1
    rw [avg, sum_boole]
    congr 1
    simp only [and_true] at c1
    exact_mod_cast c1
  have a2 : ({G ∈ biregular n d | ¬ (GraphPositive G d ∧ StrictPositive G d)}.ncard : ℝ) * T / F ≤
      avg (n := n) (d := d) (failK R K) := by
    have : ({G ∈ biregular n d | ¬ (GraphPositive G d ∧ StrictPositive G d)}.ncard : ℝ) * T =
        ∑ π : Equiv.Perm (Pt n d), if Simple π ∧ ¬ (GraphPositive (Gr π) d ∧ StrictPositive (Gr π) d)
          then (1 : ℝ) else 0 := by
      rw [sum_boole, ← Nat.cast_mul, hT, ← c2]; congr!
    rw [this, avg]
    refine div_le_div_of_nonneg_right (sum_le_sum fun π _ => ?_) hF0.le
    split_ifs with h
    · unfold failK
      split_ifs with h'
      · exact absurd (h3 π h.1 (by rw [failK, if_pos h'])) h.2
      · exact le_rfl
    · unfold failK; split_ifs <;> norm_num
  rw [a1] at h2
  have hB : 0 < ((biregular n d).ncard : ℝ) := by
    by_contra h
    have : ((biregular n d).ncard : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [this] at h2; simp at h2; linarith
  rw [div_lt_iff₀ hB]
  have h4 := a2.trans h1
  rw [div_le_iff₀ hF0] at h4
  rw [le_div_iff₀ hF0] at h2
  have h5 : ({G ∈ biregular n d | ¬ (GraphPositive G d ∧ StrictPositive G d)}.ncard : ℝ) * T ≤
      (ε / 2 * (biregular n d).ncard) * T := by
    calc _ ≤ c * (ε / 2) * F := h4
      _ = (ε / 2) * (c * F) := by ring
      _ ≤ (ε / 2) * ((biregular n d).ncard * T) := by gcongr
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_right h5 hT0
  have : 0 < ε * ((biregular n d).ncard : ℝ) := by positivity
  linarith

end MatchingPositivity
