module

public import Marginals.Factor.AbsorptionTools

@[expose] public section

/-! # Absorption of the inside edges, then the regular bipartite rest -/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ}

/-! ## Degrees on each side -/

/-- Number of free edges from `x` to the side `b`. -/
def sideDeg (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (x : Vtx h) (b : Bool) : ℕ := (univ.filter fun j : Fin h => Free σ k x (j, b)).card

theorem card_side (P : Vtx h → Prop) [DecidablePred P] (b : Bool) :
    (univ.filter fun u : Vtx h => u.2 = b ∧ P u).card = (univ.filter fun j : Fin h => P (j, b)).card := by
  refine (card_bij (fun j _ => (j, b)) (fun j hj => ?_) (fun i _ j _ e => (Prod.mk.inj e).1) fun u hu => ?_).symm
  · simpa using hj
  · obtain ⟨j, b'⟩ := u
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨rfl, hu⟩ := hu
    exact ⟨j, by simpa using hu, rfl⟩

theorem sideDeg_add (σ : ℕ → Equiv.Perm (Vtx h)) {k : ℕ} (hσ : Compatible σ k) (x : Vtx h) (b : Bool) :
    sideDeg σ k x b + sideDeg σ k x (!b) = 2 * h - 1 - k := by
  rw [← card_free hσ x, sideDeg, sideDeg, ← card_side (fun u => Free σ k x u) b, ← card_side (fun u => Free σ k x u) (!b),
    ← card_union_of_disjoint]
  · congr 1; ext u
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases u.2 <;> cases b <;> simp
  · refine disjoint_filter.2 fun u _ h1 h2 => ?_
    have := h1.1.symm.trans h2.1
    cases b <;> simp at this

theorem free_comm {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ} (hσ : Compatible σ k) (x u : Vtx h) : Free σ k x u ↔ Free σ k u x :=
  ⟨free_symm hσ, free_symm hσ⟩

theorem sum_cross (σ : ℕ → Equiv.Perm (Vtx h)) {k : ℕ} (hσ : Compatible σ k) :
    ∑ i, sideDeg σ k (i, false) true = ∑ j, sideDeg σ k (j, true) false := by
  simp only [sideDeg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [free_comm hσ (i, false) (j, true)]

theorem sum_inside (σ : ℕ → Equiv.Perm (Vtx h)) {k : ℕ} (hσ : Compatible σ k) :
    ∑ i, sideDeg σ k (i, false) false = ∑ i, sideDeg σ k (i, true) true := by
  have h1 : ∑ i, (sideDeg σ k (i, false) false + sideDeg σ k (i, false) true) =
      ∑ i, (sideDeg σ k (i, true) true + sideDeg σ k (i, true) false) :=
    sum_congr rfl fun i _ => (sideDeg_add σ hσ (i, false) false).trans (sideDeg_add σ hσ (i, true) true).symm
  rw [sum_add_distrib, sum_add_distrib, sum_cross σ hσ] at h1
  omega

/-- The free edges inside the side `b`, as increasing pairs. -/
def ins (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (b : Bool) : Finset (Fin h × Fin h) :=
  univ.filter fun e => e.1 < e.2 ∧ Free σ k (e.1, b) (e.2, b)

theorem two_card_ins (σ : ℕ → Equiv.Perm (Vtx h)) {k : ℕ} (hσ : Compatible σ k) (b : Bool) :
    2 * (ins σ k b).card = ∑ i, sideDeg σ k (i, b) b := by
  have h1 : ∑ i, sideDeg σ k (i, b) b = (univ.filter fun e : Fin h × Fin h => Free σ k (e.1, b) (e.2, b)).card := by
    simp only [sideDeg, card_filter]
    rw [Fintype.sum_prod_type]
  have h2 : (univ.filter fun e : Fin h × Fin h => Free σ k (e.1, b) (e.2, b)) =
      ins σ k b ∪ (ins σ k b).image Prod.swap := by
    ext ⟨i, j⟩
    simp only [ins, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro hf
      have hij : i ≠ j := fun e => hf.1 (by rw [e])
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact Or.inl ⟨hlt, hf⟩
      · exact Or.inr ⟨j, i, ⟨hlt, free_symm hσ hf⟩, rfl, rfl⟩
    · rintro (hf | ⟨a, c, ⟨-, hf⟩, rfl, rfl⟩)
      · exact hf.2
      · exact free_symm hσ hf
  rw [h1, h2, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective]
  · ring
  · refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨e', he2, rfl⟩ := mem_image.1 he'
    have h3 : e'.swap.1 < e'.swap.2 := (mem_filter.1 he).2.1
    have h4 : e'.1 < e'.2 := (mem_filter.1 he2).2.1
    exact lt_asymm h3 h4

theorem free_mono {σ σ' : ℕ → Equiv.Perm (Vtx h)} {m k : ℕ} (hmk : m ≤ k) (hag : ∀ j < m, σ' j = σ j) {x u : Vtx h}
    (hf : Free σ' k x u) : Free σ m x u := ⟨hf.1, fun j hj => by rw [← hag j hj]; exact hf.2 j (hj.trans_le hmk)⟩

/-! ## Last phase: a regular bipartite graph is a union of perfect matchings -/

theorem bipartite_phase (r : ℕ) : ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ), k + r = 2 * h - 1 → Compatible σ k →
    (∀ b i j, ¬ Free σ k (i, b) (j, b)) → ∃ σ' : ℕ → Equiv.Perm (Vtx h), (∀ j < k, σ' j = σ j) ∧ Compatible σ' (2 * h - 1) := by
  induction r with
  | zero => intro σ k hk hσ _; exact ⟨σ, fun _ _ => rfl, by rw [← hk]; exact hσ⟩
  | succ r ih =>
    intro σ k hk hσ hin
    have hdeg : ∀ i b, sideDeg σ k (i, b) (!b) = r + 1 := by
      intro i b
      have h1 := sideDeg_add σ hσ (i, b) b
      have h2 : sideDeg σ k (i, b) b = 0 := by
        rw [sideDeg, card_eq_zero, filter_eq_empty_iff]; exact fun j _ => hin b i j
      omega
    have hr : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    obtain ⟨p, hp0, hp1, hp⟩ := exists_law
      (X := fun i j : Fin h => (if Free σ k (i, false) (j, true) then 1 else 0) / ((r + 1 : ℕ) : ℝ))
      (fun i j => by split_ifs <;> positivity)
      (fun i => by
        have h1 := hdeg i false
        rw [← sum_div, div_eq_one_iff_eq hr.ne', ← h1, sideDeg, card_filter]; push_cast; rfl)
      (fun j => by
        have h1 := hdeg j true
        rw [← sum_div, div_eq_one_iff_eq hr.ne', ← h1, sideDeg, card_filter]; push_cast
        exact sum_congr rfl fun i _ => by simp only [free_comm hσ (i, false) (j, true), Bool.not_true])
    obtain ⟨π, hπ⟩ : ∃ π, p π ≠ 0 := by
      by_contra hc; push Not at hc; simp [hc] at hp1
    have hfree : ∀ i, Free σ k (i, false) (π i, true) := by
      intro i
      by_contra hf
      have h1 := hp i (π i)
      rw [if_neg hf, zero_div] at h1
      exact hπ ((sum_eq_zero_iff_of_nonneg fun π _ => hp0 π).1 h1 π (by simp))
    let τ := matchPerm (fun _ : Fin h => false) π
    have t1 : ∀ i, τ (i, false) = (π i, true) := fun i => matchPerm_row (fun _ => false) π i
    have t2 : ∀ j, τ (j, true) = (π.symm j, false) := fun j => matchPerm_col (fun _ => false) π j
    have hτ : ∀ x, Free σ k x (τ x) := by
      rintro ⟨i, b⟩
      cases b
      · rw [t1]; exact hfree i
      · rw [t2]
        have h1 := hfree (π.symm i)
        rw [Equiv.apply_symm_apply] at h1
        exact free_symm hσ h1
    obtain ⟨σ', h1, h2⟩ := ih (Function.update σ k τ) (k + 1) (by omega) (hσ.update (matchPerm_isMatching _ π) hτ)
      fun b i j hf => hin b i j ((free_succ_update τ _ _).1 hf).1
    exact ⟨σ', fun j hj => by rw [h1 j (by omega), Function.update_of_ne (by omega)], h2⟩

/-! ## Choice of the names of the last colours -/

theorem compatible_reindex {σ : ℕ → Equiv.Perm (Vtx h)} {n : ℕ} (hσ : Compatible σ n) (r : ℕ → ℕ) (hr : ∀ j < n, r j < n)
    (hinj : ∀ i < n, ∀ j < n, r i = r j → i = j) : Compatible (fun j => σ (r j)) n := by
  intro i hi
  refine ⟨(hσ _ (hr i hi)).1, fun x => ⟨((hσ _ (hr i hi)).2 x).1, fun j hj e => ?_⟩⟩
  have hj' := hj.trans hi
  rcases lt_trichotomy (r j) (r i) with hl | he | hl
  · exact ((hσ _ (hr i hi)).2 x).2 _ hl e
  · exact absurd (hinj j hj' i hi he) hj.ne
  · exact ((hσ _ (hr j hj')).2 x).2 _ hl e.symm

theorem best_names {σ' : ℕ → Equiv.Perm (Vtx h)} {m q : ℕ} (hq : 0 < q) (hm : m + q = 2 * h - 1)
    (hσ : Compatible σ' (2 * h - 1)) (l : Vtx h → Vtx h → ℕ → ℝ) : ∃ σ'' : ℕ → Equiv.Perm (Vtx h),
      (∀ j < m, σ'' j = σ' j) ∧ Compatible σ'' (2 * h - 1) ∧
      ∑ j ∈ Ico m (2 * h - 1), ∑ x, ∑ u, (if Free σ' m x u then l x u j else 0) / (q : ℝ) ≤
        ∑ j ∈ Ico m (2 * h - 1), ∑ x, l x (σ'' j x) j := by
  classical
  have hσm : Compatible σ' m := fun i hi => hσ i (by omega)
  -- the free neighbours of `x` at time `m` are its later partners
  have hlater : ∀ x (F : Vtx h → ℝ), ∑ i : Fin q, F (σ' (m + i) x) = ∑ u with Free σ' m x u, F u := by
    intro x F
    have hinj : Function.Injective fun i : Fin q => σ' (m + i) x := by
      intro i i' e
      rcases lt_trichotomy i i' with hl | rfl | hl
      · exact absurd e (((hσ (m + i') (by omega)).2 x).2 (m + i) (by have : i.1 < i'.1 := hl; omega))
      · rfl
      · exact absurd e.symm (((hσ (m + i) (by omega)).2 x).2 (m + i') (by have : i'.1 < i.1 := hl; omega))
    have himg : univ.image (fun i : Fin q => σ' (m + i) x) = univ.filter fun u => Free σ' m x u := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hu
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h1 := (hσ (m + i) (by omega)).2 x
        exact ⟨h1.1, fun j hj => h1.2 j (by omega)⟩
      · rw [card_free hσm, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]; omega
    rw [← himg]
    refine Eq.symm ?_
    rw [sum_image]
    intro i _ j _ e
    exact hinj e
  let r : (Fin q ≃ Fin q) → ℕ → ℕ := fun α j => if hj : m ≤ j ∧ j < m + q then m + α ⟨j - m, by omega⟩ else j
  have r1 : ∀ α j, j < m → r α j = j := fun α j hj => by simp only [r]; rw [dif_neg (by omega)]
  have r2 : ∀ α (i : Fin q), r α (m + i) = m + α i := fun α i => by
    simp only [r]; rw [dif_pos ⟨by omega, by omega⟩]; congr 3; ext; simp
  have hIco : ∀ F : ℕ → ℝ, ∑ j ∈ Ico m (2 * h - 1), F j = ∑ i : Fin q, F (m + i) := by
    intro F
    rw [sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i => F (m + i))]
    congr 2; omega
  obtain ⟨α, hα⟩ := exists_ge_of_mean (fun α : Fin q ≃ Fin q => ∑ j ∈ Ico m (2 * h - 1), ∑ x, l x (σ' (r α j) x) j)
    (∑ j ∈ Ico m (2 * h - 1), ∑ x, ∑ u, (if Free σ' m x u then l x u j else 0) / (q : ℝ)) (by
      refine le_of_eq ?_
      simp only [hIco, r2]
      have hR : ∑ α : Fin q ≃ Fin q, ∑ i : Fin q, ∑ x, l x (σ' (m + α i) x) (m + i) =
          ∑ i : Fin q, ∑ x, ∑ α : Fin q ≃ Fin q, l x (σ' (m + α i) x) (m + i) := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
      rw [hR, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have h1 := sum_equiv_one (I := Fin q) (J := Fin q) i fun i' => l x (σ' (m + i') x) (m + i)
      rw [hlater x fun u => l x u (m + i), Fintype.card_fin] at h1
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      rw [← sum_div, ← sum_filter, mul_div_assoc', ← h1]
      field_simp)
  refine ⟨fun j => σ' (r α j), fun j hj => by simp only [r1 α j hj], compatible_reindex hσ (r α) ?_ ?_, hα⟩
  · intro j hj
    by_cases hj' : j < m
    · rw [r1 α j hj']; exact hj
    · have e : j = m + (⟨j - m, by omega⟩ : Fin q) := by simp; omega
      rw [e, r2]; have := (α ⟨j - m, by omega⟩).2; omega
  · intro i hi j hj e
    by_cases hi' : i < m <;> by_cases hj' : j < m
    · rwa [r1 α i hi', r1 α j hj'] at e
    · have ej : j = m + (⟨j - m, by omega⟩ : Fin q) := by simp; omega
      rw [r1 α i hi', ej, r2] at e; omega
    · have ei : i = m + (⟨i - m, by omega⟩ : Fin q) := by simp; omega
      rw [r1 α j hj', ei, r2] at e; omega
    · have ei : i = m + (⟨i - m, by omega⟩ : Fin q) := by simp; omega
      have ej : j = m + (⟨j - m, by omega⟩ : Fin q) := by simp; omega
      rw [ei, ej, r2, r2] at e
      have h1 : α ⟨i - m, by omega⟩ = α ⟨j - m, by omega⟩ := Fin.ext (by omega)
      have h2 := congrArg Fin.val (α.injective h1)
      simp only at h2; omega

/-! ## Absorption of the inside edges -/

theorem absorb_phase {m q Δ R T κ : ℕ} (hmq : m + q + 1 = 2 * h) (hT : 8 * Δ * R + h * Δ < 2 * T * R)
    (hq : T + Δ + 2 * R < q) (hκ : 2 * T + 4 * R + Δ < κ) {σ : ℕ → Equiv.Perm (Vtx h)} (hσ : Compatible σ m)
    (hΔ : ∀ i b, sideDeg σ m (i, b) b ≤ Δ)
    (hcom : ∀ i i' : Fin h, i ≠ i' →
      κ ≤ (univ.filter fun j : Fin h => Free σ m (i, false) (j, true) ∧ Free σ m (i', false) (j, true)).card) :
    ∃ σ' : ℕ → Equiv.Perm (Vtx h), (∀ j < m, σ' j = σ j) ∧ Compatible σ' (m + T) ∧ ∀ b i j, ¬ Free σ' (m + T) (i, b) (j, b) := by
  classical
  -- the inside edges, in pairs
  have hcard : (ins σ m false).card = (ins σ m true).card := by
    have h1 := two_card_ins σ hσ false
    have h2 := two_card_ins σ hσ true
    have h3 := sum_inside σ hσ
    omega
  let ι := {e // e ∈ ins σ m false}
  let E : ι ≃ {e // e ∈ ins σ m true} := Fintype.equivOfCardEq (by simpa [ι] using hcard)
  let ed : ι → Bool → Fin h × Fin h := fun t b => match b with
    | false => t.1
    | true => (E t).1
  have ed_mem : ∀ t b, ed t b ∈ ins σ m b := fun t b => by cases b; exacts [t.2, (E t).2]
  have ed_inj : ∀ b t t', ed t b = ed t' b → t = t' := fun b t t' e => by
    cases b
    · exact Subtype.ext e
    · exact E.injective (Subtype.ext e)
  have ed_surj : ∀ b, ∀ e ∈ ins σ m b, ∃ t, ed t b = e := fun b e he => by
    cases b
    · exact ⟨⟨e, he⟩, rfl⟩
    · exact ⟨E.symm ⟨e, he⟩, by simp [ed]⟩
  have ed_lt : ∀ t b, (ed t b).1 < (ed t b).2 := fun t b => (mem_filter.1 (ed_mem t b)).2.1
  have ed_free : ∀ t b, Free σ m ((ed t b).1, b) ((ed t b).2, b) := fun t b => (mem_filter.1 (ed_mem t b)).2.2
  -- conflicts
  let conf : ι → ι → Prop := fun t t' => ∃ b, (ed t b).1 = (ed t' b).1 ∨ (ed t b).1 = (ed t' b).2 ∨
    (ed t b).2 = (ed t' b).1 ∨ (ed t b).2 = (ed t' b).2
  have hat : ∀ b (i : Fin h), (univ.filter fun t : ι => i = (ed t b).1 ∨ i = (ed t b).2).card ≤ Δ := by
    intro b i
    refine le_trans ?_ (hΔ i b)
    refine card_le_card_of_injOn (fun t => if i = (ed t b).1 then (ed t b).2 else (ed t b).1) (fun t ht => ?_)
      fun t ht t' ht' e => ?_
    · have ht := (mem_filter.1 ht).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      by_cases h1 : i = (ed t b).1
      · simp only [if_pos h1]; rw [h1]; exact ed_free t b
      · simp only [if_neg h1]; rw [ht.resolve_left h1]; exact free_symm hσ (ed_free t b)
    · have ht := (mem_filter.1 ht).2
      have ht' := (mem_filter.1 ht').2
      have l1 := ed_lt t b
      have l2 := ed_lt t' b
      refine ed_inj b t t' (Prod.ext ?_ ?_) <;>
      · by_cases h1 : i = (ed t b).1 <;> by_cases h2 : i = (ed t' b).1
        · simp only [if_pos h1, if_pos h2] at e
          first | exact h1.symm.trans h2 | exact e
        · simp only [if_pos h1, if_neg h2] at e
          have h3 := ht'.resolve_left h2
          rw [← h1, e] at l1; rw [← h3] at l2
          exact absurd l1 (lt_asymm l2)
        · simp only [if_neg h1, if_pos h2] at e
          have h3 := ht.resolve_left h1
          rw [← h3, e] at l1; rw [← h2] at l2
          exact absurd l1 (lt_asymm l2)
        · simp only [if_neg h1, if_neg h2] at e
          first | exact e | exact (ht.resolve_left h1).symm.trans (ht'.resolve_left h2)
  have hconf : ∀ t, (univ.filter (conf t)).card ≤ 4 * Δ := by
    intro t
    have h1 : univ.filter (conf t) ⊆ univ.biUnion fun b : Bool =>
        (univ.filter fun t' : ι => (ed t b).1 = (ed t' b).1 ∨ (ed t b).1 = (ed t' b).2) ∪
        (univ.filter fun t' : ι => (ed t b).2 = (ed t' b).1 ∨ (ed t b).2 = (ed t' b).2) := by
      intro t' ht'
      obtain ⟨b, hb⟩ := (mem_filter.1 ht').2
      refine mem_biUnion.2 ⟨b, mem_univ _, ?_⟩
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    calc _ ≤ _ := card_le_card h1
      _ ≤ ∑ b : Bool, _ := card_biUnion_le
      _ ≤ ∑ _b : Bool, (Δ + Δ) := sum_le_sum fun b _ => (card_union_le _ _).trans (add_le_add (hat b _) (hat b _))
      _ = 4 * Δ := by simp; ring
  have hM : 2 * Fintype.card ι ≤ h * Δ := by
    have h1 := two_card_ins σ hσ false
    have h2 : ∑ i, sideDeg σ m (i, false) false ≤ ∑ _i : Fin h, Δ := sum_le_sum fun i _ => hΔ i false
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have h3 : Fintype.card ι = (ins σ m false).card := Fintype.card_coe _
    omega
  obtain ⟨col, hcol, hcap⟩ := greedy_colouring conf
    (fun t t' ⟨b, hb⟩ => ⟨b, by rcases hb with hb | hb | hb | hb <;> simp [hb.symm]⟩) (D := 4 * Δ) (R := R) (T := T) hconf (by
      have e1 : 8 * Δ * R = 2 * (4 * Δ * R) := by ring
      have e2 : 2 * T * R = 2 * (T * R) := by ring
      omega)
  -- the induction on the classes
  have key : ∀ c ≤ T, ∃ σ' : ℕ → Equiv.Perm (Vtx h), (∀ j < m, σ' j = σ j) ∧ Compatible σ' (m + c) ∧
      (∀ t, c ≤ (col t).1 → ∀ b, Free σ' (m + c) ((ed t b).1, b) ((ed t b).2, b)) ∧
      ∀ b i j, Free σ' (m + c) (i, b) (j, b) → ∃ t, c ≤ (col t).1 ∧
        ((i = (ed t b).1 ∧ j = (ed t b).2) ∨ (i = (ed t b).2 ∧ j = (ed t b).1)) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨σ, fun _ _ => rfl, hσ, fun t _ b => ed_free t b, fun b i j hf => ?_⟩
      have hij : i ≠ j := fun e => hf.1 (by rw [e])
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨t, ht⟩ := ed_surj b (i, j) (mem_filter.2 ⟨mem_univ _, hl, hf⟩)
        exact ⟨t, Nat.zero_le _, Or.inl (by rw [ht]; exact ⟨rfl, rfl⟩)⟩
      · obtain ⟨t, ht⟩ := ed_surj b (j, i) (mem_filter.2 ⟨mem_univ _, hl, free_symm hσ hf⟩)
        exact ⟨t, Nat.zero_le _, Or.inr (by rw [ht]; exact ⟨rfl, rfl⟩)⟩
    | succ c ih =>
      intro hc
      obtain ⟨σ', hag, hσ', I1, I2⟩ := ih (by omega)
      let s : Finset ι := univ.filter fun t => col t = ⟨c, by omega⟩
      have hs : ∀ t, t ∈ s ↔ (col t).1 = c := fun t => by simp [s, Fin.ext_iff]
      have hsR : s.card ≤ R := hcap _
      -- involutions of the class on both sides
      have hinv := fun b => exists_involution (fun t => ed t b) (fun t => (ed_lt t b).ne) s (fun t ht t' ht' hne => by
        have h1 := hcol t t' hne
        have h2 : col t = col t' := Fin.ext (((hs t).1 ht).trans ((hs t').1 ht').symm)
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
        · exact h1 ⟨b, Or.inl e⟩ h2
        · exact h1 ⟨b, Or.inr (Or.inl e)⟩ h2
        · exact h1 ⟨b, Or.inr (Or.inr (Or.inl e))⟩ h2
        · exact h1 ⟨b, Or.inr (Or.inr (Or.inr e))⟩ h2)
      choose p hpp hps hpm hpc using hinv
      -- the cross matching
      let A : Finset (Fin h) := univ.filter fun i => p false i = i
      let B : Finset (Fin h) := univ.filter fun j => p true j = j
      have hAc : (univ \ A).card = 2 * s.card := by
        rw [← hpc false]; congr 1; ext i; simp [A]
      have hBc : (univ \ B).card = 2 * s.card := by
        rw [← hpc true]; congr 1; ext i; simp [B]
      have hAB : A.card = B.card := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ A)
        have h2 := card_sdiff_add_card_eq_card (subset_univ B)
        omega
      have hmono : ∀ {x u}, Free σ' (m + c) x u → Free σ m x u := fun hf => free_mono (Nat.le_add_right m c) hag hf
      obtain ⟨g, hg⟩ := hall_step (d := 2 * h - 1 - (m + c)) (Δ := Δ) (R := R) (κ := κ - 2 * c)
        (fun i j => Free σ' (m + c) (i, false) (j, true)) A B hAB (by omega) (by omega)
        (fun i => by have := sideDeg_add σ' hσ' (i, false) true; unfold sideDeg at this; omega)
        (fun j => by
          have h1 := sideDeg_add σ' hσ' (j, true) true
          have h2 : sideDeg σ' (m + c) (j, true) true ≤ Δ :=
            (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, hmono (mem_filter.1 hi).2⟩).trans (hΔ j true)
          have h3 : sideDeg σ' (m + c) (j, true) (!true) = (univ.filter fun i => Free σ' (m + c) (i, false) (j, true)).card := by
            unfold sideDeg; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, Bool.not_true]; exact free_comm hσ' _ _
          omega)
        (fun i i' hii => by
          have h1 := hcom i i' hii
          have h2 : (univ.filter fun j : Fin h => Free σ m (i, false) (j, true) ∧ Free σ m (i', false) (j, true)) ⊆
              (univ.filter fun j : Fin h => Free σ' (m + c) (i, false) (j, true) ∧ Free σ' (m + c) (i', false) (j, true)) ∪
              ((range c).image (fun a => (σ' (m + a) (i, false)).1) ∪ (range c).image fun a => (σ' (m + a) (i', false)).1) := by
            intro j hj
            have hj := (mem_filter.1 hj).2
            have lost : ∀ i₀ : Fin h, Free σ m (i₀, false) (j, true) → ¬ Free σ' (m + c) (i₀, false) (j, true) →
                j ∈ (range c).image fun a => (σ' (m + a) (i₀, false)).1 := by
              intro i₀ h3 h4
              have h5 : ∃ a < m + c, σ' a (i₀, false) = (j, true) := by
                by_contra h6; push Not at h6; exact h4 ⟨h3.1, h6⟩
              obtain ⟨a, ha, h6⟩ := h5
              have h7 : m ≤ a := by
                by_contra h8; push Not at h8; rw [hag a h8] at h6; exact h3.2 a h8 h6
              refine mem_image.2 ⟨a - m, mem_range.2 (by omega), ?_⟩
              rw [Nat.add_sub_cancel' h7, h6]
            by_cases h3 : Free σ' (m + c) (i, false) (j, true)
            · by_cases h4 : Free σ' (m + c) (i', false) (j, true)
              · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, h4⟩)
              · exact mem_union_right _ (mem_union_right _ (lost i' hj.2 h4))
            · exact mem_union_right _ (mem_union_left _ (lost i hj.1 h3))
          have h3 := (card_le_card h2).trans (card_union_le _ _)
          have h4 := card_union_le ((range c).image fun a => (σ' (m + a) (i, false)).1)
            ((range c).image fun a => (σ' (m + a) (i', false)).1)
          have h5 : ((range c).image fun a => (σ' (m + a) (i, false)).1).card ≤ c := card_image_le.trans (card_range c).le
          have h6 : ((range c).image fun a => (σ' (m + a) (i', false)).1).card ≤ c := card_image_le.trans (card_range c).le
          omega)
        (by omega) (by omega)
      -- the perfect matching of the class
      let g' : {i // p false i = i} ≃ {j // p true j = j} :=
        (Equiv.subtypeEquivRight fun i => by simp [A]).trans (g.trans (Equiv.subtypeEquivRight fun j => by simp [B]))
      have hg' : ∀ i, Free σ' (m + c) (i.1, false) ((g' i).1, true) :=
        fun i => hg ⟨i.1, by simp [A, i.2]⟩
      obtain ⟨τ, hτ, t1, t2, t3⟩ := exists_mixed p hpp g'
      have hτf : ∀ x, Free σ' (m + c) x (τ x) := by
        rintro ⟨i, b⟩
        by_cases hi : p b i = i
        · cases b
          · rw [t2 ⟨i, hi⟩]; exact hg' ⟨i, hi⟩
          · rw [t3 ⟨i, hi⟩]
            have := hg' (g'.symm ⟨i, hi⟩)
            rw [Equiv.apply_symm_apply] at this
            exact free_symm hσ' this
        · rw [t1 b i hi]
          obtain ⟨t, ht, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hpm b i hi
          · rw [e2, e1]; exact I1 t ((hs t).1 ht).ge b
          · rw [e2, e1]; exact free_symm hσ' (I1 t ((hs t).1 ht).ge b)
      -- an edge inside a side used by `τ` belongs to the class
      have hτin : ∀ b i j, τ (i, b) = (j, b) → p b i ≠ i ∧ p b i = j := by
        intro b i j e
        by_cases hi : p b i = i
        · cases b
          · rw [t2 ⟨i, hi⟩] at e; simp at e
          · rw [t3 ⟨i, hi⟩] at e; simp at e
        · rw [t1 b i hi] at e; exact ⟨hi, (Prod.mk.inj e).1⟩
      refine ⟨Function.update σ' (m + c) τ, fun j hj => by rw [Function.update_of_ne (by omega)]; exact hag j hj,
        hσ'.update hτ hτf, fun t ht b => ?_, fun b i j hf => ?_⟩
      · refine (free_succ_update τ _ _).2 ⟨I1 t (by omega) b, fun e => ?_⟩
        obtain ⟨h1, h2⟩ := hτin b _ _ e
        obtain ⟨t', ht', ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hpm b _ h1
        · have h3 : t = t' := ed_inj b t t' (Prod.ext e1 (h2.symm.trans e2))
          rw [h3, (hs t').1 ht'] at ht; omega
        · have l1 := ed_lt t b
          have l2 := ed_lt t' b
          rw [e1, ← h2, e2] at l1
          exact lt_asymm l1 l2
      · obtain ⟨h1, h2⟩ := (free_succ_update τ _ _).1 hf
        obtain ⟨t, ht, h3⟩ := I2 b i j h1
        refine ⟨t, ?_, h3⟩
        by_contra hlt
        have hts : t ∈ s := (hs t).2 (by omega)
        have e1 := hps b t hts
        have hne := (ed_lt t b).ne
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine h2 ?_
          rw [t1 b _ (by rw [e1]; exact hne.symm), e1]
        · have e2 : p b (ed t b).2 = (ed t b).1 := by rw [← e1, hpp]
          refine h2 ?_
          rw [t1 b _ (by rw [e2]; exact hne), e2]
  obtain ⟨σ', hag, hσ', -, I2⟩ := key T le_rfl
  refine ⟨σ', hag, hσ', fun b i j hf => ?_⟩
  obtain ⟨t, ht, -⟩ := I2 b i j hf
  exact absurd (col t).2 (by omega)

theorem absorption : Absorption := by
  intro h m q Δ R T κ hmq _ hT hq hκ σ hσ hΔ hcom l
  obtain ⟨σ₁, h1, h2, h3⟩ := absorb_phase hmq hT hq hκ hσ
    (fun i b => by have := hΔ (i, b); rwa [card_side (fun u => Free σ m (i, b) u) b] at this)
    (fun i i' hii => by
      have := hcom (i, false) (i', false) rfl rfl fun e => hii (Prod.mk.inj e).1
      rwa [card_side (fun u => Free σ m (i, false) u ∧ Free σ m (i', false) u) true] at this)
  obtain ⟨σ₂, h4, h5⟩ := bipartite_phase (2 * h - 1 - (m + T)) σ₁ (m + T) (by omega) h2 h3
  obtain ⟨σ₃, h6, h7, h8⟩ := best_names (m := m) (q := q) (by omega) (by omega) h5 l
  have hag : ∀ j < m, σ₂ j = σ j := fun j hj => (h4 j (by omega)).trans (h1 j hj)
  refine ⟨σ₃, fun j hj => (h6 j hj).trans (hag j hj), h7, le_trans (le_of_eq ?_) h8⟩
  have e : ∀ x u, Free σ m x u ↔ Free σ₂ m x u := fun x u =>
    and_congr_right fun _ => forall₂_congr fun j hj => by rw [hag j hj]
  simp only [e]

end Marginals.Factor
