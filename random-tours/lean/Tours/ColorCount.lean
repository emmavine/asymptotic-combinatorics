module

public import Mathlib

/-!
# Counting colourings: the number of cycles after a random relabelling

`2^{number of cycles of σ}` is the number of `Bool`-colourings invariant under `σ`. For a
fixed colouring, the relabellings which leave it invariant are determined by the order in which
each colour is used; this gives the bound `(t+1)(m+1)` of Lemma 5.1 (with base `2` instead
of `e`).
-/

@[expose] public section

open Finset

namespace Tours

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The rank of `x` among the elements of the same kind and colour, in the order of use. -/
def rk (kind : X → Bool) (ord : X → ℕ) (φ : X → Bool) (K : Equiv.Perm X) (x : X) : ℕ :=
  #{y | kind y = kind x ∧ φ (K y) = φ x ∧ ord y < ord (K.symm x)}

/-- The number of elements of kind `b` and colour `true`. -/
def nk (kind : X → Bool) (φ : X → Bool) (b : Bool) : ℕ := #{y | kind y = b ∧ φ y = true}

/-- The code of a pair (colouring, relabelling). -/
def code (kind : X → Bool) (ord : X → ℕ) (φ : X → Bool) (K : Equiv.Perm X) (x : X) : ℕ :=
  rk kind ord φ K x + if φ x then 0 else nk kind φ (kind x)

variable {kind : X → Bool} {ord : X → ℕ}

lemma card_kind_color {φ : X → Bool} {K : Equiv.Perm X} (hK : ∀ x, kind (K x) = kind x)
    (b c : Bool) : #{y | kind y = b ∧ φ (K y) = c} = #{y | kind y = b ∧ φ y = c} := by
  refine card_bij (fun y _ => K y) (fun y hy => ?_) (fun _ _ _ _ h => K.injective h)
    fun y hy => ⟨K.symm y, ?_, by simp⟩
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨by rw [hK]; exact hy.1, hy.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨?_, by simpa using hy.2⟩
    rw [← hK (K.symm y)]; simpa using hy.1

lemma rk_lt {φ : X → Bool} {K : Equiv.Perm X} (hK : ∀ x, kind (K x) = kind x) (x : X) :
    rk kind ord φ K x < #{y | kind y = kind x ∧ φ y = φ x} := by
  rw [← card_kind_color hK]
  refine card_lt_card ((ssubset_iff_of_subset fun y hy => ?_).2 ⟨K.symm x, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hy.1, hy.2.1⟩
  · simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, and_true]
    rw [← hK (K.symm x)]; simp
  · simp

lemma rk_inj {φ : X → Bool} {K : Equiv.Perm X} (hord : Function.Injective ord)
    (hK : ∀ x, kind (K x) = kind x)
    {x y : X} (hk : kind x = kind y) (hφ : φ x = φ y)
    (h : rk kind ord φ K x = rk kind ord φ K y) : x = y := by
  by_contra hne
  have hKs : ∀ z, kind (K.symm z) = kind z := fun z => by rw [← hK (K.symm z)]; simp
  have key : ∀ x y : X, kind x = kind y → φ x = φ y → ord (K.symm x) < ord (K.symm y) →
      rk kind ord φ K x < rk kind ord φ K y := by
    intro x y hk hφ hlt
    refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨K.symm x, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hz.1.trans hk, hz.2.1.trans hφ, hz.2.2.trans hlt⟩
    · simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨(hKs x).trans hk, hφ, hlt⟩
    · simp
  rcases lt_trichotomy (ord (K.symm x)) (ord (K.symm y)) with h1 | h1 | h1
  · exact absurd h (key x y hk hφ h1).ne
  · exact hne (K.symm.injective (hord h1))
  · exact absurd h (key y x hk.symm hφ.symm h1).ne'

lemma nk_le (φ : X → Bool) (b : Bool) : nk kind φ b ≤ #{y | kind y = b} :=
  card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.1

lemma card_split (φ : X → Bool) (b : Bool) :
    nk kind φ b + #{y | kind y = b ∧ φ y = false} = #{y | kind y = b} := by
  unfold nk
  rw [← card_union_of_disjoint]
  · congr 1; ext y; simp only [mem_union, mem_filter, mem_univ, true_and]
    cases φ y <;> simp
  · rw [disjoint_left]; intro y h h'
    simp only [mem_filter, mem_univ, true_and] at h h'
    rw [h.2] at h'; exact absurd h'.2 (by simp)

lemma code_lt {φ : X → Bool} {K : Equiv.Perm X} (hK : ∀ x, kind (K x) = kind x) (x : X) :
    code kind ord φ K x < #{y | kind y = kind x} := by
  have h1 := rk_lt (ord := ord) (φ := φ) hK x
  have h2 := card_split (kind := kind) φ (kind x)
  unfold code
  by_cases h : φ x
  · rw [if_pos h]
    have : #{y | kind y = kind x ∧ φ y = φ x} = nk kind φ (kind x) := by unfold nk; rw [h]
    omega
  · rw [if_neg h]
    rw [Bool.not_eq_true] at h
    rw [h] at h1; omega

/-- The colour can be read from the code. -/
lemma code_lt_iff {φ : X → Bool} {K : Equiv.Perm X} (hK : ∀ x, kind (K x) = kind x) (x : X) :
    code kind ord φ K x < nk kind φ (kind x) ↔ φ x = true := by
  have h1 := rk_lt (ord := ord) (φ := φ) hK x
  unfold code
  constructor
  · intro h; by_contra hc
    rw [if_neg hc] at h; omega
  · intro h
    rw [if_pos h]
    have : #{y | kind y = kind x ∧ φ y = φ x} = nk kind φ (kind x) := by unfold nk; rw [h]
    omega

lemma code_inj {φ : X → Bool} {K : Equiv.Perm X} (hord : Function.Injective ord)
    (hK : ∀ x, kind (K x) = kind x) {x y : X} (hk : kind x = kind y)
    (h : code kind ord φ K x = code kind ord φ K y) : x = y := by
  have h1 := code_lt_iff (ord := ord) (φ := φ) hK x
  have h2 := code_lt_iff (ord := ord) (φ := φ) hK y
  rw [← hk, ← h] at h2
  have hφ : φ x = φ y := Bool.eq_iff_iff.2 (h1.symm.trans h2)
  refine rk_inj hord hK hk hφ ?_
  unfold code at h
  rw [hφ, hk] at h; omega

/-- Two relabellings with the same code are equal, if the colour used at each position is
determined by the previous positions. -/
lemma code_determines {φ : X → Bool} {K K' : Equiv.Perm X} (hord : Function.Injective ord)
    (hK : ∀ x, kind (K x) = kind x) (hK' : ∀ x, kind (K' x) = kind x)
    (hdet : ∀ x, (∀ y, ord y < ord x → K y = K' y) → φ (K x) = φ (K' x))
    (h : code kind ord φ K = code kind ord φ K') : K = K' := by
  have hrk : ∀ x, rk kind ord φ K x = rk kind ord φ K' x := fun x => by
    have := congrFun h x; unfold code at this; omega
  have main : ∀ N x, ord x = N → K x = K' x := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x hx
      have hprev : ∀ y, ord y < ord x → K y = K' y := fun y hy => ih _ (hx ▸ hy) y rfl
      have hc := hdet x hprev
      refine rk_inj hord hK ((hK x).trans (hK' x).symm) hc ?_
      rw [hrk (K' x)]
      unfold rk
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨(a.trans (hK x)).trans (hK' x).symm,
          (congrArg φ (hprev y c)).symm.trans (b.trans hc), c⟩
      · rintro ⟨a, b, c⟩
        exact ⟨(a.trans (hK' x)).trans (hK x).symm,
          (congrArg φ (hprev y c)).trans (b.trans hc.symm), c⟩
  exact Equiv.ext fun x => main _ x rfl

/-- The relabellings preserving the kinds. -/
def kperm (kind : X → Bool) : Finset (Equiv.Perm X) := {K | ∀ x, kind (K x) = kind x}

lemma card_kperm (kind : X → Bool) :
    #(kperm kind) = (#{y | kind y = true}).factorial * (#{y | kind y = false}).factorial := by
  classical
  have h1 := DomMulAct.stabilizer_card kind
  have h2 : #(kperm kind) = Fintype.card {g : Equiv.Perm X // kind ∘ g = kind} := by
    rw [Fintype.card_subtype]
    refine congrArg card (Finset.ext fun K => ?_)
    simp only [kperm, mem_filter, mem_univ, true_and]
    exact ⟨fun h => funext h, fun h x => congrFun h x⟩
  rw [h2, h1, Fintype.prod_bool, Fintype.card_subtype, Fintype.card_subtype]

/-- **The counting bound.** -/
theorem color_count (hord : Function.Injective ord) (valid : (X → Bool) → Equiv.Perm X → Prop)
    [∀ φ K, Decidable (valid φ K)]
    (hdet : ∀ φ K K', valid φ K → valid φ K' → K ∈ kperm kind → K' ∈ kperm kind →
      ∀ x, (∀ y, ord y < ord x → K y = K' y) → φ (K x) = φ (K' x)) :
    ∑ φ : X → Bool, #{K ∈ kperm kind | valid φ K}
      ≤ (#{y | kind y = true} + 1) * (#{y | kind y = false} + 1) * #(kperm kind) := by
  classical
  set t := #{y | kind y = true} with ht
  set m := #{y | kind y = false} with hm
  have hkind : ∀ b, #{y | kind y = b} = if b then t else m := fun b => by cases b <;> rfl
  -- the codes, as pairs of embeddings
  let A := {x // kind x = true}
  let B := {x // kind x = false}
  rw [← card_sigma]
  have hmem : ∀ {φ : X → Bool} {K}, K ∈ kperm kind → ∀ x, kind (K x) = kind x := fun h =>
    (mem_filter.1 h).2
  have hcA : Fintype.card (A ↪ Fin t) = t.factorial := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin, A, Fintype.card_subtype]
    exact Nat.descFactorial_self t
  have hcB : Fintype.card (B ↪ Fin m) = m.factorial := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin, B, Fintype.card_subtype]
    exact Nat.descFactorial_self m
  set S := (univ : Finset (X → Bool)).sigma fun φ => {K ∈ kperm kind | valid φ K} with hS
  have hSk : ∀ z ∈ S, ∀ x, kind (z.2 x) = kind x := fun z hz =>
    (mem_filter.1 (mem_filter.1 (mem_sigma.1 hz).2).1).2
  have hle : Fintype.card S ≤ Fintype.card
      (Fin (t+1) × Fin (m+1) × (A ↪ Fin t) × (B ↪ Fin m)) := by
    refine Fintype.card_le_of_injective (fun z =>
      (⟨nk kind z.1.1 true, by have := nk_le (kind := kind) z.1.1 true; omega⟩,
       ⟨nk kind z.1.1 false, by have := nk_le (kind := kind) z.1.1 false; omega⟩,
       ⟨fun x => ⟨code kind ord z.1.1 z.1.2 x.1, by
          have := code_lt (ord := ord) (φ := z.1.1) (hSk _ z.2) x.1
          rwa [x.2] at this⟩,
        fun x y h => Subtype.ext (code_inj hord (hSk _ z.2) (x.2.trans y.2.symm)
          (by simpa using h))⟩,
       ⟨fun x => ⟨code kind ord z.1.1 z.1.2 x.1, by
          have := code_lt (ord := ord) (φ := z.1.1) (hSk _ z.2) x.1
          rwa [x.2] at this⟩,
        fun x y h => Subtype.ext (code_inj hord (hSk _ z.2) (x.2.trans y.2.symm)
          (by simpa using h))⟩)) ?_
    rintro ⟨⟨φ, K⟩, hz⟩ ⟨⟨φ', K'⟩, hz'⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hK := hSk _ hz; have hK' := hSk _ hz'
    simp only at hK hK'
    have hcode : ∀ x, code kind ord φ K x = code kind ord φ' K' x := by
      intro x
      cases hx : kind x
      · have := congrArg (fun f : B ↪ Fin m => (f ⟨x, hx⟩ : ℕ)) h4
        exact this
      · have := congrArg (fun f : A ↪ Fin t => (f ⟨x, hx⟩ : ℕ)) h3
        exact this
    have hφ : φ = φ' := by
      funext x
      have a := code_lt_iff (ord := ord) (φ := φ) hK x
      have b := code_lt_iff (ord := ord) (φ := φ') hK' x
      have hn : nk kind φ (kind x) = nk kind φ' (kind x) := by cases kind x <;> assumption
      rw [hcode x, hn] at a
      exact Bool.eq_iff_iff.2 (a.symm.trans b)
    subst hφ
    have hv := (mem_filter.1 (mem_sigma.1 hz).2)
    have hv' := (mem_filter.1 (mem_sigma.1 hz').2)
    have : K = K' := code_determines hord hK hK'
      (hdet φ K K' hv.2 hv'.2 hv.1 hv'.1) (funext hcode)
    subst this; rfl
  rw [Fintype.card_coe] at hle
  refine hle.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hcA, hcB, card_kperm]
  simp only [Fintype.card_fin]; ring

end Tours
