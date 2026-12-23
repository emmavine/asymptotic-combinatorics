module

public import Tours.ColorCount

/-!
# Relabelling a permutation (deterministic part of Lemma 5.1)

A partial permutation `P` is given by a permutation `Q` and the set `F` of its free rows: the
arcs of `P` are `u → Q u`, `u ∉ F`. For a permutation `σ`, the columns `v` whose arc is not in
`P` are the new columns. They are of two kinds: heads of omitted arcs of `P`, and free columns.
-/

@[expose] public section

open Finset

namespace Tours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The arcs of the partial permutation. -/
def isP (Q : Equiv.Perm V) (F : Finset V) (u v : V) : Prop := u ∉ F ∧ Q u = v

instance (Q : Equiv.Perm V) (F : Finset V) (u v : V) : Decidable (isP Q F u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The columns whose arc in `σ` is new. -/
def newC (Q : Equiv.Perm V) (F : Finset V) (σ : Equiv.Perm V) : Finset V :=
  {v | ¬ isP Q F (σ.symm v) v}

/-- The number of invariant colourings, `2^{number of cycles}`. -/
def cyc2 (σ : Equiv.Perm V) : ℕ := #{f : V → Bool | ∀ v, f (σ v) = f v}

variable {Q : Equiv.Perm V} {F : Finset V}

/-- The kind of a column: `true` if it is the head of an arc of `P`. -/
def kindC (Q : Equiv.Perm V) (F : Finset V) (S : Finset V) (v : S) : Bool :=
  decide (Q.symm v.1 ∉ F)

/-- The relabelling of the columns. -/
def colK {S : Finset V} (K : Equiv.Perm S) : Equiv.Perm V := Equiv.Perm.ofSubtype K

lemma colK_mem {S : Finset V} (K : Equiv.Perm S) (v : S) : colK K v.1 = (K v).1 :=
  Equiv.Perm.ofSubtype_apply_coe K v

lemma colK_notMem {S : Finset V} (K : Equiv.Perm S) {v : V} (h : v ∉ S) : colK K v = v :=
  Equiv.Perm.ofSubtype_apply_of_not_mem K h

lemma colK_kind {S : Finset V} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S)) (v : V) :
    Q.symm (colK K v) ∈ F ↔ Q.symm v ∈ F := by
  by_cases h : v ∈ S
  · have h1 := (mem_filter.1 hK).2 ⟨v, h⟩
    have h2 := colK_mem K ⟨v, h⟩
    simp only at h2
    rw [h2]
    simp only [kindC, decide_eq_decide] at h1
    exact not_iff_not.1 h1
  · rw [colK_notMem K h]

/-- The relabelling of the rows: it follows that of the heads on the arcs of `P`, and fixes the
free rows. -/
noncomputable def rowR (Q : Equiv.Perm V) (F : Finset V) {S : Finset V} (K : Equiv.Perm S)
    (hK : K ∈ kperm (kindC Q F S)) : Equiv.Perm V :=
  Equiv.ofBijective (fun u => if u ∈ F then u else Q.symm (colK K (Q u))) (by
    refine Finite.injective_iff_bijective.1 fun u u' h => ?_
    have key : ∀ u, u ∉ F → Q.symm (colK K (Q u)) ∉ F := fun u hu => by
      rw [colK_kind hK]; simpa using hu
    by_cases hu : u ∈ F <;> by_cases hu' : u' ∈ F
    · simpa [hu, hu'] using h
    · rw [if_pos hu, if_neg hu'] at h; exact absurd (h ▸ hu) (key u' hu')
    · rw [if_neg hu, if_pos hu'] at h; exact absurd (h ▸ hu') (key u hu)
    · rw [if_neg hu, if_neg hu'] at h
      exact Q.injective ((colK K).injective (Q.symm.injective h)))

lemma rowR_apply {S : Finset V} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S)) (u : V) :
    rowR Q F K hK u = if u ∈ F then u else Q.symm (colK K (Q u)) := rfl

lemma rowR_mem {S : Finset V} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S)) (u : V) :
    rowR Q F K hK u ∈ F ↔ u ∈ F := by
  rw [rowR_apply]
  by_cases hu : u ∈ F
  · simp [hu]
  · rw [if_neg hu, colK_kind hK]; simp

/-- The relabelling preserves `P`. -/
lemma isP_relabel {S : Finset V} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S)) (u v : V) :
    isP Q F (rowR Q F K hK u) (colK K v) ↔ isP Q F u v := by
  unfold isP
  rw [rowR_mem hK]
  refine and_congr_right fun hu => ?_
  rw [rowR_apply, if_neg hu, Equiv.apply_symm_apply]
  exact (colK K).injective.eq_iff

/-- The relabelled permutation. -/
noncomputable def relab (Q : Equiv.Perm V) (F : Finset V) {S : Finset V} (K : Equiv.Perm S)
    (hK : K ∈ kperm (kindC Q F S)) (σ : Equiv.Perm V) : Equiv.Perm V :=
  (rowR Q F K hK).symm.trans (σ.trans (colK K))

lemma relab_apply {S : Finset V} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S))
    (σ : Equiv.Perm V) (u : V) : relab Q F K hK σ (rowR Q F K hK u) = colK K (σ u) := by
  simp [relab]

lemma colK_mem_iff {S : Finset V} (K : Equiv.Perm S) (v : V) : colK K v ∈ S ↔ v ∈ S := by
  by_cases h : v ∈ S
  · have := colK_mem K ⟨v, h⟩
    simp only at this
    rw [this]; exact iff_of_true (K ⟨v, h⟩).2 h
  · rw [colK_notMem K h]

lemma newC_relab {S : Finset V} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S))
    {σ : Equiv.Perm V} : newC Q F (relab Q F K hK σ) = S ↔ newC Q F σ = S := by
  have key : ∀ v, colK K v ∈ newC Q F (relab Q F K hK σ) ↔ v ∈ newC Q F σ := by
    intro v
    simp only [newC, mem_filter, mem_univ, true_and]
    rw [show (relab Q F K hK σ).symm (colK K v) = rowR Q F K hK (σ.symm v) by simp [relab],
      isP_relabel hK]
  constructor
  · intro h; ext v; rw [← key, h, colK_mem_iff]
  · intro h; ext v
    obtain ⟨w, rfl⟩ := (colK K).surjective v
    rw [key, h, colK_mem_iff]

lemma exists_ord {X : Type*} [Fintype X] [LinearOrder X] (g : X → ℤ) :
    ∃ ord : X → ℕ, Function.Injective ord ∧ ∀ x y, g x < g y → ord x < ord y := by
  classical
  let L : X → ℤ ×ₗ X := fun x => toLex (g x, x)
  have hL : Function.Injective L := fun x y h => by
    have := congrArg (fun z => (ofLex z).2) h; exact this
  let ord : X → ℕ := fun x => #{y | L y < L x}
  have hmono : ∀ x y, L x < L y → ord x < ord y := fun x y h =>
    card_lt_card ((ssubset_iff_of_subset fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans h).2
      ⟨x, by simpa using h, by simp⟩)
  refine ⟨ord, fun x y h => ?_, fun x y h => hmono x y (Prod.Lex.left _ _ h)⟩
  rcases lt_trichotomy (L x) (L y) with h1 | h1 | h1
  · exact absurd h (hmono _ _ h1).ne
  · exact hL h1
  · exact absurd h (hmono _ _ h1).ne'

/-- **The average number of cycles after relabelling.** The hypotheses are: `P` has no cycle
(`pos`), and along the lists of new arcs the potential `b` decreases. -/
theorem relab_average {n : ℕ} {Q : Equiv.Perm (Fin n)} {F : Finset (Fin n)}
    (pos : Fin n → ℕ) (hpos : ∀ u, u ∉ F → pos u < pos (Q u))
    {σ : Equiv.Perm (Fin n)} (b : Fin n → ℤ)
    (hb : ∀ u, u ∉ F → Q u ≠ σ u → b (σ u) < b (Q u)) :
    ∑ K ∈ (kperm (kindC Q F (newC Q F σ))).attach, cyc2 (relab Q F K.1 K.2 σ)
      ≤ (n + 1) ^ 2 * #(kperm (kindC Q F (newC Q F σ))) := by
  classical
  set S := newC Q F σ with hS
  set kind := kindC Q F S with hkind
  obtain ⟨ord, hord, hordlt⟩ := exists_ord (X := S) fun x => -b x.1
  -- colourings compatible with the retained arcs
  set F0 : Finset (Fin n → Bool) := {f | ∀ u, isP Q F u (σ u) → f (σ u) = f u} with hF0
  -- the validity condition
  let val : (Fin n → Bool) → Equiv.Perm S → Prop := fun f K =>
    ∃ hK : K ∈ kperm kind, ∀ z, f (colK K (σ z)) = f (rowR Q F K hK z)
  let valid : (S → Bool) → Equiv.Perm S → Prop := fun φ K =>
    ∃ f ∈ F0, (∀ x : S, f x.1 = φ x) ∧ val f K
  have hnotS : ∀ u, isP Q F u (σ u) → σ u ∉ S := fun u h => by
    simp only [hS, newC, mem_filter, mem_univ, true_and, not_not, Equiv.symm_apply_apply]
    exact h
  have hret : ∀ v, v ∉ S → isP Q F (σ.symm v) v := fun v h => by
    simpa only [hS, newC, mem_filter, mem_univ, true_and, not_not] using h
  -- a compatible colouring is determined by its values on the new columns
  have huniq : ∀ f ∈ F0, ∀ f' ∈ F0, (∀ x : S, f x.1 = f' x.1) → f = f' := by
    intro f hf f' hf' h
    have main : ∀ N v, pos v = N → f v = f' v := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro v hv
        by_cases hvS : v ∈ S
        · exact h ⟨v, hvS⟩
        · have h1 := hret v hvS
          have h2 := hpos _ h1.1
          rw [h1.2, hv] at h2
          have h3 := (mem_filter.1 hf).2 (σ.symm v) (by simpa using h1)
          have h4 := (mem_filter.1 hf').2 (σ.symm v) (by simpa using h1)
          rw [Equiv.apply_symm_apply] at h3 h4
          rw [h3, h4]; exact ih _ h2 _ rfl
    exact funext fun v => main _ v rfl
  have hvalF0 : ∀ f K, val f K → f ∈ F0 := by
    rintro f K ⟨hK, h⟩
    refine mem_filter.2 ⟨mem_univ _, fun u hu => ?_⟩
    have h1 := h u
    have h2 := hnotS u hu
    rw [colK_notMem K h2, rowR_apply, if_neg hu.1, hu.2, colK_notMem K h2, ← hu.2,
      Equiv.symm_apply_apply] at h1
    rw [← hu.2]; exact h1
  -- determination of the colours
  have hdet : ∀ φ K K', valid φ K → valid φ K' → K ∈ kperm kind → K' ∈ kperm kind →
      ∀ x, (∀ y, ord y < ord x → K y = K' y) → φ (K x) = φ (K' x) := by
    rintro φ K K' ⟨f, hf, hfφ, hK, hv⟩ ⟨f', hf', hfφ', hK', hv'⟩ _ _ x hprev
    obtain rfl := huniq f hf f' hf' fun x => (hfφ x).trans (hfφ' x).symm
    set z := σ.symm x.1 with hz
    have hσz : σ z = x.1 := by simp [hz]
    have h1 := hv z; have h2 := hv' z
    rw [hσz, colK_mem] at h1 h2
    rw [← hfφ, ← hfφ, h1, h2, rowR_apply, rowR_apply]
    by_cases hzF : z ∈ F
    · rw [if_pos hzF, if_pos hzF]
    · rw [if_neg hzF, if_neg hzF]
      have hne : Q z ≠ σ z := by
        intro h
        have : isP Q F z (σ z) := ⟨hzF, h⟩
        exact hnotS z this (hσz ▸ x.2)
      have hQS : Q z ∈ S := by
        by_contra hc
        have h3 := (hret _ hc).2
        have h4 := Q.injective h3
        exact hne (by rw [← h4, Equiv.apply_symm_apply, h4])
      have h5 : ord ⟨Q z, hQS⟩ < ord x := hordlt _ _ (by
        have := hb z hzF hne
        rw [hσz] at this; simpa using this)
      have h6 := hprev _ h5
      have h7 := colK_mem K ⟨Q z, hQS⟩
      have h8 := colK_mem K' ⟨Q z, hQS⟩
      simp only at h7 h8
      rw [h7, h8, h6]
  have hcount := color_count (kind := kind) hord valid hdet
  -- exchange the sums
  have e1 : ∑ K ∈ (kperm kind).attach, cyc2 (relab Q F K.1 K.2 σ)
      ≤ ∑ φ : S → Bool, #{K ∈ kperm kind | valid φ K} := by
    have e2 : ∀ K : kperm kind, cyc2 (relab Q F K.1 K.2 σ)
        ≤ #{φ : S → Bool | valid φ K.1} := by
      intro K
      refine card_le_card_of_injOn (fun f x => f x.1) (fun f hf => ?_) fun f hf f' hf' h => ?_
      · have hf : ∀ v, f (relab Q F K.1 K.2 σ v) = f v := by simpa using hf
        have hv : val f K.1 := ⟨K.2, fun z => by rw [← relab_apply K.2 σ z]; exact hf _⟩
        exact mem_filter.2 ⟨mem_univ _, f, hvalF0 f _ hv, fun x => rfl, hv⟩
      · have hf : ∀ v, f (relab Q F K.1 K.2 σ v) = f v := by simpa using hf
        have hf' : ∀ v, f' (relab Q F K.1 K.2 σ v) = f' v := by simpa using hf'
        have hv : val f K.1 := ⟨K.2, fun z => by rw [← relab_apply K.2 σ z]; exact hf _⟩
        have hv' : val f' K.1 := ⟨K.2, fun z => by rw [← relab_apply K.2 σ z]; exact hf' _⟩
        exact huniq f (hvalF0 f _ hv) f' (hvalF0 f' _ hv') fun x => congrFun h x
    refine (sum_le_sum fun K _ => e2 K).trans ?_
    rw [sum_attach (kperm kind) fun K => #{φ : S → Bool | valid φ K}]
    simp_rw [card_filter]
    rw [sum_comm]
  refine e1.trans (hcount.trans ?_)
  have hSn : ∀ c, #{y : S | kind y = c} ≤ n := fun c => by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans (by simp)
  have a1 := hSn true
  have a2 := hSn false
  rw [pow_two]
  gcongr

end Tours
