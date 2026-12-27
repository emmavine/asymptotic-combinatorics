module

public import LatinSeq.Steps
public import OneFactorizations.ClusterExpansion.RookDisc

@[expose] public section

/-!
# The matching polynomial of `K_{n,n}` and the Gamma identity

`rookB A = ∑_M ∏_{e ∈ M} A_e X` over all (partial) matchings `M` of `K_{n,n}`. It is the matching polynomial of
the dilation `[[0, A], [Aᵀ, 0]]`, and `Wpoly` is a Gamma average of it.

Origin. The Gaussian representation, the passage to perfect matchings by a Gamma variable and the use of the cluster
expansion (`OneFactorizations/ClusterExpansion/`) follow Mira, preprint hexagon:2612.02237v1, Appendix A; the Gaussian and
Gamma identities are those of Divoux and Wang, arXiv:2610.23755, Lemmas 3.4 and 3.5 and proof of Proposition 3.8.
-/

namespace LatinSeq.ZeroFree

open Finset Equiv Polynomial MeasureTheory OneFactorizations.Common OneFactorizations.ClusterExpansion
open Set (Ioi EqOn)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- The two sides. -/
def lft (c : Fin n) : Fin (n + n) := Fin.castAdd n c
def rgt (s : Fin n) : Fin (n + n) := Fin.natAdd n s

@[elab_as_elim]
lemma side_cases {P : Fin (n + n) → Prop} (hl : ∀ c, P (lft c)) (hr : ∀ s, P (rgt s)) (v : Fin (n + n)) :
    P v := Fin.addCases hl hr v

lemma lft_ne_rgt (c s : Fin n) : lft c ≠ rgt s := by
  intro h
  have := congrArg Fin.val h
  simp [lft, rgt] at this
  omega

lemma lft_lt_rgt (c s : Fin n) : lft c < rgt s := by
  rw [Fin.lt_def]; simp [lft, rgt]; omega

lemma lft_inj {c d : Fin n} (h : lft c = lft d) : c = d := Fin.castAdd_injective _ _ h
lemma rgt_inj {c d : Fin n} (h : rgt c = rgt d) : c = d := Fin.natAdd_injective _ _ h

/-- The dilation. -/
def Ad (A : Fin n → Fin n → ℝ) (u v : Fin (n + n)) : ℝ :=
  Fin.addCases (fun c => Fin.addCases (fun _ => 0) (fun s => A c s) v)
    (fun s => Fin.addCases (fun c => A c s) (fun _ => 0) v) u

@[simp] lemma Ad_ll (A : Fin n → Fin n → ℝ) (c d : Fin n) : Ad A (lft c) (lft d) = 0 := by
  simp only [Ad, lft, rgt, Fin.addCases_left, Fin.addCases_right]
@[simp] lemma Ad_lr (A : Fin n → Fin n → ℝ) (c s : Fin n) : Ad A (lft c) (rgt s) = A c s := by
  simp only [Ad, lft, rgt, Fin.addCases_left, Fin.addCases_right]
@[simp] lemma Ad_rl (A : Fin n → Fin n → ℝ) (c s : Fin n) : Ad A (rgt s) (lft c) = A c s := by
  simp only [Ad, lft, rgt, Fin.addCases_left, Fin.addCases_right]
@[simp] lemma Ad_rr (A : Fin n → Fin n → ℝ) (c d : Fin n) : Ad A (rgt c) (rgt d) = 0 := by
  simp only [Ad, lft, rgt, Fin.addCases_left, Fin.addCases_right]

lemma Ad_symm (A : Fin n → Fin n → ℝ) (u v : Fin (n + n)) : Ad A u v = Ad A v u := by
  induction u using side_cases <;> induction v using side_cases <;> simp

/-- A matching of `K_{n,n}`, as a set of edges. -/
def IsM (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧ ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f

def mB (n : ℕ) : Finset (Finset (Fin n × Fin n)) := univ.filter IsM

def rookB (A : Fin n → Fin n → ℝ) : ℝ[X] := ∑ M ∈ mB n, ∏ e ∈ M, C (A e.1 e.2) * X

def rookD (A : Fin n → Fin n → ℝ) : ℝ[X] :=
  ∑ T : Finset (Fin (n + n)), ∑ σ ∈ mOn T, ∏ v ∈ T.filter (fun v => v < σ v), C (Ad A v (σ v)) * X

lemma aeval_rookD (A : Fin n → Fin n → ℝ) (z : ℂ) :
    aeval z (rookD A) = E (fun a b => z * (Ad A a b : ℂ)) (fun _ => one) := by
  have hsym : ∀ a b, z * (Ad A a b : ℂ) = z * (Ad A b a : ℂ) := fun a b => by rw [Ad_symm]
  rw [E_one]
  unfold rookD
  rw [map_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [haf_ind _ hsym, OneFactorizations.ClusterExpansion.mh, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun v _ => ?_
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, mul_comm]

/-! ## Matchings as involutions of the dilation -/

def pfun (M : Finset (Fin n × Fin n)) (v : Fin (n + n)) : Fin (n + n) :=
  Fin.addCases (fun c => if h : ∃ s, (c, s) ∈ M then rgt h.choose else lft c)
    (fun s => if h : ∃ c, (c, s) ∈ M then lft h.choose else rgt s) v

lemma pfun_l {M : Finset (Fin n × Fin n)} (hM : IsM M) {c s : Fin n} (h : (c, s) ∈ M) :
    pfun M (lft c) = rgt s := by
  have h' : ∃ s, (c, s) ∈ M := ⟨s, h⟩
  unfold pfun lft
  rw [Fin.addCases_left, dif_pos h']
  have := hM.1 _ h'.choose_spec _ h rfl
  have h2 : h'.choose = s := (Prod.ext_iff.1 this).2
  rw [h2]

lemma pfun_r {M : Finset (Fin n × Fin n)} (hM : IsM M) {c s : Fin n} (h : (c, s) ∈ M) :
    pfun M (rgt s) = lft c := by
  have h' : ∃ c, (c, s) ∈ M := ⟨c, h⟩
  unfold pfun rgt
  rw [Fin.addCases_right, dif_pos h']
  have := hM.2 _ h'.choose_spec _ h rfl
  have h2 : h'.choose = c := (Prod.ext_iff.1 this).1
  rw [h2]

lemma pfun_l' {M : Finset (Fin n × Fin n)} {c : Fin n} (h : ¬∃ s, (c, s) ∈ M) :
    pfun M (lft c) = lft c := by
  unfold pfun lft
  rw [Fin.addCases_left, dif_neg h]

lemma pfun_r' {M : Finset (Fin n × Fin n)} {s : Fin n} (h : ¬∃ c, (c, s) ∈ M) :
    pfun M (rgt s) = rgt s := by
  unfold pfun rgt
  rw [Fin.addCases_right, dif_neg h]

lemma pfun_invol {M : Finset (Fin n × Fin n)} (hM : IsM M) : Function.Involutive (pfun M) := by
  intro v
  induction v using side_cases with
  | hl c =>
    by_cases h : ∃ s, (c, s) ∈ M
    · obtain ⟨s, hs⟩ := h
      rw [pfun_l hM hs, pfun_r hM hs]
    · rw [pfun_l' h, pfun_l' h]
  | hr s =>
    by_cases h : ∃ c, (c, s) ∈ M
    · obtain ⟨c, hc⟩ := h
      rw [pfun_r hM hc, pfun_l hM hc]
    · rw [pfun_r' h, pfun_r' h]

def pM (M : Finset (Fin n × Fin n)) : Perm (Fin (n + n)) :=
  if h : IsM M then (pfun_invol h).toPerm _ else 1

lemma pM_apply {M : Finset (Fin n × Fin n)} (hM : IsM M) (v) : pM M v = pfun M v := by
  rw [pM, dif_pos hM]; rfl

def TM (M : Finset (Fin n × Fin n)) : Finset (Fin (n + n)) :=
  M.image (fun e => lft e.1) ∪ M.image (fun e => rgt e.2)

lemma lft_mem_TM {M : Finset (Fin n × Fin n)} {c : Fin n} : lft c ∈ TM M ↔ ∃ s, (c, s) ∈ M := by
  simp only [TM, mem_union, mem_image]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, -, h⟩)
    · exact ⟨e.2, by rwa [← lft_inj h]⟩
    · exact absurd h.symm (lft_ne_rgt _ _)
  · rintro ⟨s, hs⟩
    exact Or.inl ⟨_, hs, rfl⟩

lemma rgt_mem_TM {M : Finset (Fin n × Fin n)} {s : Fin n} : rgt s ∈ TM M ↔ ∃ c, (c, s) ∈ M := by
  simp only [TM, mem_union, mem_image]
  constructor
  · rintro (⟨e, -, h⟩ | ⟨e, he, h⟩)
    · exact absurd h (lft_ne_rgt _ _)
    · exact ⟨e.1, by rwa [← rgt_inj h]⟩
  · rintro ⟨c, hc⟩
    exact Or.inr ⟨_, hc, rfl⟩

lemma pM_mem {M : Finset (Fin n × Fin n)} (hM : IsM M) : pM M ∈ mOn (TM M) := by
  refine mem_mOn.2 ⟨fun v => ?_, fun v => ?_⟩
  · rw [pM_apply hM, pM_apply hM]; exact pfun_invol hM v
  · rw [pM_apply hM]
    induction v using side_cases with
    | hl c =>
      rw [lft_mem_TM]
      by_cases h : ∃ s, (c, s) ∈ M
      · obtain ⟨s, hs⟩ := h
        rw [pfun_l hM hs]
        exact iff_of_true (lft_ne_rgt _ _).symm ⟨s, hs⟩
      · rw [pfun_l' h]; simp [h]
    | hr s =>
      rw [rgt_mem_TM]
      by_cases h : ∃ c, (c, s) ∈ M
      · obtain ⟨c, hc⟩ := h
        rw [pfun_r hM hc]
        exact iff_of_true (lft_ne_rgt _ _) ⟨c, hc⟩
      · rw [pfun_r' h]; simp [h]

/-- Every vertex of `T` is matched with a vertex of the other side. -/
def Cross (T : Finset (Fin (n + n))) (σ : Perm (Fin (n + n))) : Prop :=
  (∀ c, lft c ∈ T → ∃ s, σ (lft c) = rgt s) ∧ ∀ s, rgt s ∈ T → ∃ c, σ (rgt s) = lft c

lemma term_eq_zero (A : Fin n → Fin n → ℝ) {T σ} (hσ : σ ∈ mOn T) (h : ¬Cross T σ) :
    ∏ v ∈ T.filter (fun v => v < σ v), C (Ad A v (σ v)) * X = 0 := by
  have key : ∀ v ∈ T, Ad A v (σ v) = 0 →
      ∏ v ∈ T.filter (fun v => v < σ v), C (Ad A v (σ v)) * X = 0 := by
    intro v hv h0
    have hne : σ v ≠ v := ((mem_mOn.1 hσ).2 v).2 hv
    have h2 : σ (σ v) = v := (mem_mOn.1 hσ).1 v
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine prod_eq_zero (i := σ v) (mem_filter.2 ⟨mOn_apply_mem hσ hv, by rwa [h2]⟩) ?_
      rw [h2, Ad_symm, h0, map_zero, zero_mul]
    · refine prod_eq_zero (i := v) (mem_filter.2 ⟨hv, hlt⟩) ?_
      rw [h0, map_zero, zero_mul]
  unfold Cross at h
  rw [not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨c, hc, h⟩ := h
    refine key _ hc ?_
    have : ∀ w : Fin (n + n), (∀ s, w ≠ rgt s) → Ad A (lft c) w = 0 := by
      intro w hw
      induction w using side_cases with
      | hl d => simp
      | hr s => exact absurd rfl (hw s)
    exact this _ h
  · push Not at h
    obtain ⟨s, hs, h⟩ := h
    refine key _ hs ?_
    have : ∀ w : Fin (n + n), (∀ c, w ≠ lft c) → Ad A (rgt s) w = 0 := by
      intro w hw
      induction w using side_cases with
      | hl d => exact absurd rfl (hw d)
      | hr t => simp
    exact this _ h

def Mof (σ : Perm (Fin (n + n))) : Finset (Fin n × Fin n) := univ.filter fun e => σ (lft e.1) = rgt e.2

lemma isM_Mof (σ : Perm (Fin (n + n))) : IsM (Mof σ) := by
  constructor <;> intro e he f hf h <;> simp only [Mof, mem_filter, mem_univ, true_and] at he hf
  · refine Prod.ext h (rgt_inj ?_)
    rw [← he, ← hf, h]
  · refine Prod.ext (lft_inj (σ.injective ?_)) h
    rw [he, hf, h]

theorem rookD_eq (A : Fin n → Fin n → ℝ) : rookD A = rookB A := by
  unfold rookD rookB
  rw [sum_sigma']
  rw [← sum_filter_of_ne (p := fun x : Σ _ : Finset (Fin (n + n)), Perm (Fin (n + n)) => Cross x.1 x.2)]
  swap
  · intro x hx h
    by_contra hc
    exact h (term_eq_zero A (mem_sigma.1 hx).2 hc)
  symm
  have hcross : ∀ M : Finset (Fin n × Fin n), IsM M → Cross (TM M) (pM M) := by
    intro M hM
    constructor
    · intro c hc
      obtain ⟨s, hs⟩ := lft_mem_TM.1 hc
      exact ⟨s, by rw [pM_apply hM, pfun_l hM hs]⟩
    · intro s hs
      obtain ⟨c, hc⟩ := rgt_mem_TM.1 hs
      exact ⟨c, by rw [pM_apply hM, pfun_r hM hc]⟩
  have hMof : ∀ M : Finset (Fin n × Fin n), IsM M → Mof (pM M) = M := by
    intro M hM
    ext ⟨c, s⟩
    simp only [Mof, mem_filter, mem_univ, true_and]
    rw [pM_apply hM]
    constructor
    · intro h
      by_cases hc : ∃ s, (c, s) ∈ M
      · obtain ⟨t, ht⟩ := hc
        rw [pfun_l hM ht] at h
        rwa [← rgt_inj h]
      · rw [pfun_l' hc] at h
        exact absurd h (lft_ne_rgt _ _)
    · exact pfun_l hM
  refine sum_bij' (fun M _ => ⟨TM M, pM M⟩) (fun x _ => Mof x.2) (fun M hM => ?_) (fun x _ => ?_)
    (fun M hM => ?_) (fun x hx => ?_) (fun M hM => ?_)
  · have hM' : IsM M := (mem_filter.1 hM).2
    exact mem_filter.2 ⟨mem_sigma.2 ⟨mem_univ _, pM_mem hM'⟩, hcross M hM'⟩
  · exact mem_filter.2 ⟨mem_univ _, isM_Mof _⟩
  · exact hMof M (mem_filter.1 hM).2
  · obtain ⟨T, σ⟩ := x
    rw [mem_filter, mem_sigma] at hx
    obtain ⟨⟨-, hσ⟩, hcr⟩ := hx
    dsimp only at hσ hcr ⊢
    have h2 := (mem_mOn.1 hσ).1
    have hmv := (mem_mOn.1 hσ).2
    have hin : ∀ c s, σ (lft c) = rgt s → (c, s) ∈ Mof σ := fun c s h => by simp [Mof, h]
    have hpfun : ∀ v, pfun (Mof σ) v = σ v := by
      intro v
      have hM := isM_Mof σ
      by_cases hv : v ∈ T
      · induction v using side_cases with
        | hl c =>
          obtain ⟨s, hs⟩ := hcr.1 c hv
          rw [pfun_l hM (hin c s hs), hs]
        | hr s =>
          obtain ⟨c, hc⟩ := hcr.2 s hv
          have : σ (lft c) = rgt s := by rw [← hc, h2]
          rw [pfun_r hM (hin c s this), hc]
      · have hfix : σ v = v := not_not.1 fun h => hv ((hmv v).1 h)
        rw [hfix]
        induction v using side_cases with
        | hl c =>
          refine pfun_l' ?_
          rintro ⟨s, hs⟩
          simp only [Mof, mem_filter, mem_univ, true_and] at hs
          exact lft_ne_rgt c s (hfix.symm.trans hs)
        | hr s =>
          refine pfun_r' ?_
          rintro ⟨c, hc⟩
          simp only [Mof, mem_filter, mem_univ, true_and] at hc
          have h3 : σ (rgt s) = lft c := by rw [← hc, h2]
          exact lft_ne_rgt c s (h3.symm.trans hfix)
    have e1 : pM (Mof σ) = σ := Equiv.ext fun v => by rw [pM_apply (isM_Mof σ), hpfun]
    have e2 : TM (Mof σ) = T := by
      ext v
      have h := (mem_mOn.1 (pM_mem (isM_Mof σ))).2 v
      rw [e1] at h
      exact h.symm.trans (hmv v)
    rw [e1, e2]
  · have hM' : IsM M := (mem_filter.1 hM).2
    have e : (TM M).filter (fun v => v < pM M v) = M.image (fun e => lft e.1) := by
      ext v
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hv, hlt⟩
        induction v using side_cases with
        | hl c =>
          obtain ⟨s, hs⟩ := lft_mem_TM.1 hv
          exact ⟨_, hs, rfl⟩
        | hr s =>
          obtain ⟨c, hc⟩ := rgt_mem_TM.1 hv
          rw [pM_apply hM', pfun_r hM' hc] at hlt
          exact absurd hlt (not_lt.2 (lft_lt_rgt _ _).le)
      · rintro ⟨⟨c, s⟩, he, rfl⟩
        refine ⟨lft_mem_TM.2 ⟨s, he⟩, ?_⟩
        rw [pM_apply hM', pfun_l hM' he]
        exact lft_lt_rgt _ _
    change ∏ e ∈ M, C (A e.1 e.2) * X = ∏ v ∈ (TM M).filter (fun v => v < pM M v), C (Ad A v (pM M v)) * X
    rw [e, prod_image]
    · refine prod_congr rfl fun x hx => ?_
      rw [pM_apply hM', pfun_l hM' (show (x.1, x.2) ∈ M from hx), Ad_lr]
    · intro x hx y hy h
      exact hM'.1 x hx y hy (lft_inj h)

/-! ## `Wpoly` as a sum over matchings -/

/-- The number of permutations with prescribed values along a matching. -/
lemma card_ext {M : Finset (Fin n × Fin n)} (hM : IsM M) :
    (univ.filter fun σ : Perm (Fin n) => ∀ e ∈ M, σ e.1 = e.2).card = (n - M.card).factorial := by
  set S := M.image Prod.fst with hS
  have hcS : S.card = M.card := card_image_of_injOn fun x hx y hy h => hM.1 x hx y hy h
  -- one extension
  obtain ⟨σ0, h0⟩ : ∃ σ0 : Perm (Fin n), ∀ e ∈ M, σ0 e.1 = e.2 := by
    have key : ∀ c : {c // c ∈ S}, ∃ s, (c.1, s) ∈ M := by
      intro c
      obtain ⟨e, he, h⟩ := mem_image.1 c.2
      exact ⟨e.2, by rw [← h]; exact he⟩
    let f : {c // c ∈ S} → {s // s ∈ M.image Prod.snd} := fun c =>
      ⟨(key c).choose, mem_image.2 ⟨_, (key c).choose_spec, rfl⟩⟩
    have hf : Function.Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card f).2 ⟨fun a b h => ?_, ?_⟩
      · have h1 : (key a).choose = (key b).choose := congrArg Subtype.val h
        have h2 := hM.2 _ (key a).choose_spec _ (key b).choose_spec h1
        exact Subtype.ext (Prod.ext_iff.1 h2).1
      · rw [Fintype.card_coe, Fintype.card_coe, hcS,
          card_image_of_injOn (fun x hx y hy h => hM.2 x hx y hy h)]
    refine ⟨(Equiv.ofBijective f hf).extendSubtype, fun e he => ?_⟩
    have h1 : e.1 ∈ S := mem_image_of_mem _ he
    rw [Equiv.extendSubtype_apply_of_mem _ _ h1]
    change (key ⟨e.1, h1⟩).choose = e.2
    have h2 := hM.1 _ (key ⟨e.1, h1⟩).choose_spec _ he rfl
    exact (Prod.ext_iff.1 h2).2
  have hcard : (univ.filter fun σ : Perm (Fin n) => ∀ e ∈ M, σ e.1 = e.2).card =
      Fintype.card {f : Perm (Fin n) // ∀ a, ¬(a ∉ S) → f a = a} := by
    rw [Fintype.card_subtype]
    refine card_equiv (Equiv.mulLeft σ0⁻¹) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, not_not, Equiv.coe_mulLeft, Perm.mul_apply]
    constructor
    · intro h a ha
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      rw [h e he, ← h0 e he, Perm.coe_inv, Equiv.symm_apply_apply]
    · intro h e he
      have h1 := h e.1 (mem_image_of_mem _ he)
      have h2 := congrArg σ0 h1
      rw [Perm.coe_inv, Equiv.apply_symm_apply] at h2
      rw [h2, h0 e he]
  rw [hcard, ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a => a ∉ S)),
    Fintype.card_perm, Fintype.card_subtype]
  have : (univ.filter fun a => a ∉ S) = Sᶜ := by ext; simp
  rw [this, card_compl, Fintype.card_fin, hcS]

lemma Wpoly_eq (G : Bip n) (p : ℝ) :
    Wpoly G p = C ((n.factorial : ℝ)⁻¹) *
      ∑ M ∈ mB n, C (((n - M.card).factorial : ℕ) : ℝ) * ∏ e ∈ M, C (Ymat G p e.1 e.2) * X := by
  unfold Wpoly
  congr 1
  have h1 : ∀ σ : Perm (Fin n), ∏ c, (1 + C (Ymat G p c (σ c)) * X) =
      ∑ M ∈ (mB n).filter (fun M => ∀ e ∈ M, σ e.1 = e.2), ∏ e ∈ M, C (Ymat G p e.1 e.2) * X := by
    intro σ
    rw [prod_one_add]
    have hinj : ∀ c d : Fin n, (c, σ c) = (d, σ d) → c = d := fun c d h => (Prod.ext_iff.1 h).1
    refine sum_bij' (fun S _ => S.image fun c => (c, σ c)) (fun M _ => M.image Prod.fst)
      (fun S _ => ?_) (fun M _ => mem_powerset.2 (subset_univ _)) (fun S _ => ?_) (fun M hM => ?_)
      (fun S _ => ?_)
    · rw [mem_filter, mB, mem_filter]
      refine ⟨⟨mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
      · intro e he f hf h
        obtain ⟨a, -, rfl⟩ := mem_image.1 he
        obtain ⟨b, -, rfl⟩ := mem_image.1 hf
        dsimp only at h
        rw [h]
      · intro e he f hf h
        obtain ⟨a, -, rfl⟩ := mem_image.1 he
        obtain ⟨b, -, rfl⟩ := mem_image.1 hf
        dsimp only at h
        rw [σ.injective h]
      · intro e he
        obtain ⟨a, -, rfl⟩ := mem_image.1 he
        rfl
    · rw [image_image]
      exact (image_congr fun a _ => rfl).trans image_id
    · rw [mem_filter] at hM
      rw [image_image]
      refine (image_congr fun e he => ?_).trans image_id
      exact Prod.ext rfl (hM.2 e he)
    · rw [prod_image fun a _ b _ h => hinj a b h]
  rw [sum_congr rfl fun σ _ => h1 σ]
  rw [sum_comm' (t' := mB n) (s' := fun M => univ.filter fun σ : Perm (Fin n) => ∀ e ∈ M, σ e.1 = e.2)]
  · refine sum_congr rfl fun M hM => ?_
    rw [sum_const, card_ext (mem_filter.1 hM).2, nsmul_eq_mul, map_natCast]
  · intro σ M
    simp only [mem_univ, true_and, mem_filter]
    exact and_comm

/-! ## Coefficients -/

lemma prod_CX (M : Finset (Fin n × Fin n)) (A : Fin n → Fin n → ℝ) :
    ∏ e ∈ M, C (A e.1 e.2) * X = C (∏ e ∈ M, A e.1 e.2) * X ^ M.card := by
  rw [prod_mul_distrib, prod_const, map_prod]

lemma card_isM_le {M : Finset (Fin n × Fin n)} (hM : IsM M) : M.card ≤ n := by
  have h := card_image_of_injOn (s := M) (f := Prod.fst) fun x hx y hy h => hM.1 x hx y hy h
  rw [← h]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

lemma natDegree_rookB_le (A : Fin n → Fin n → ℝ) : (rookB A).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun M hM => ?_
  rw [prod_CX]
  exact (natDegree_C_mul_X_pow_le _ _).trans (card_isM_le (mem_filter.1 hM).2)

/-- `E X^{-k}` for the Gamma law of shape `n + 1` and rate `n`. -/
def mom (n k : ℕ) : ℝ := (n : ℝ) ^ k * (n - k).factorial / n.factorial

lemma coeff_Wpoly (hn : 0 < n) (G : Bip n) (p : ℝ) (k : ℕ) :
    (Wpoly G p).coeff k = mom n k * (rookB fun u v => Ymat G p u v / n).coeff k := by
  rw [Wpoly_eq, rookB, coeff_C_mul, finsetSum_coeff, finsetSum_coeff, mul_sum, mul_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [coeff_C_mul, prod_CX, prod_CX M fun u v => Ymat G p u v / n, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with h
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : ∏ e ∈ M, Ymat G p e.1 e.2 / n = (∏ e ∈ M, Ymat G p e.1 e.2) / (n : ℝ) ^ k := by
      rw [prod_div_distrib, prod_const, h]
    rw [e, mom, h]
    field_simp
  · ring

lemma natDegree_Wpoly_le (hn : 0 < n) (G : Bip n) (p : ℝ) : (Wpoly G p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  rw [coeff_Wpoly hn, coeff_eq_zero_of_natDegree_lt ((natDegree_rookB_le _).trans_lt hk), mul_zero]

/-! ## The Gamma identity -/

/-- `∫ x^(n - k) e^(-n x)`. -/
def Jint (n k : ℕ) : ℝ := ∫ x in Ioi (0 : ℝ), x ^ (n - k) * Real.exp (-(n * x))

lemma Jint_eq (hn : 0 < n) (k : ℕ) : Jint n k = (n - k).factorial / (n : ℝ) ^ (n - k + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n - k : ℕ) : ℝ) + 1) (r := n)
    (by positivity) hn0
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : Jint n k = ∫ t in Ioi (0 : ℝ), t ^ (((n - k : ℕ) : ℝ) + 1 - 1) * Real.exp (-(n * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [e, h, show ((n - k : ℕ) : ℝ) + 1 = ((n - k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div_pow]
  ring

lemma Jint_integrable (hn : 0 < n) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (n - k) * Real.exp (-(n * x))) (Ioi 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((n - k : ℕ) : ℝ)) (b := n)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) zero_lt_one hn0
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul, Real.rpow_natCast]

lemma Jint_mom (hn : 0 < n) {k : ℕ} (hk : k ≤ n) : Jint n k = Jint n 0 * mom n k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Jint_eq hn, Jint_eq hn, mom, Nat.sub_zero]
  have e : (n : ℝ) ^ (n + 1) = (n : ℝ) ^ (n - k + 1) * (n : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [e]
  field_simp

theorem gamma_identity (hn : 0 < n) (G : Bip n) (p : ℝ) (t : ℂ) :
    IntegrableOn (fun x : ℝ => ((x ^ n * Real.exp (-(n * x)) : ℝ) : ℂ) *
        aeval (t / x) (rookB fun u v => Ymat G p u v / n)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), ((x ^ n * Real.exp (-(n * x)) : ℝ) : ℂ) *
        aeval (t / x) (rookB fun u v => Ymat G p u v / n)) = (Jint n 0 : ℂ) * aeval t (Wpoly G p) := by
  set R := rookB fun u v => Ymat G p u v / n with hR
  have hdR : R.natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_rookB_le _)
  have hdW : (Wpoly G p).natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_Wpoly_le hn G p)
  set f : ℕ → ℝ → ℂ := fun k x => ((R.coeff k : ℂ) * t ^ k) *
    ((x ^ (n - k) * Real.exp (-(n * x)) : ℝ) : ℂ) with hf
  have hpt : EqOn (fun x : ℝ => ((x ^ n * Real.exp (-(n * x)) : ℝ) : ℂ) * aeval (t / x) R)
      (fun x => ∑ k ∈ range (n + 1), f k x) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    simp only
    rw [aeval_eq_sum_range' hdR, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have e : x ^ n = x ^ (n - k) * x ^ k := by rw [← pow_add]; congr 1; omega
    simp only [hf, e, Complex.real_smul, div_pow]
    push_cast
    field_simp
  have hint : ∀ k ∈ range (n + 1), IntegrableOn (f k) (Ioi 0) := fun k _ =>
    ((Jint_integrable hn k).ofReal (𝕜 := ℂ)).const_mul _
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_ hpt.symm measurableSet_Ioi
    exact integrable_finsetSum _ hint
  · rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hint,
      aeval_eq_sum_range' hdW, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : (∫ x in Ioi (0 : ℝ), f k x) = (R.coeff k : ℂ) * t ^ k * (Jint n k : ℂ) := by
      simp only [hf]
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    rw [h1, Jint_mom hn (Nat.le_of_lt_succ hk), coeff_Wpoly hn, ← hR, Complex.real_smul]
    push_cast
    ring

end

end LatinSeq.ZeroFree
