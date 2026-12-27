module

public import LatinSeq.Defs

@[expose] public section

/-!
# The exact identities of the argument, proved

* `Z_pos_of_regs`: a regular bipartite graph of positive degree has a perfect matching (Hall);
* `sum_pStar`, `sum_qW`, `Kent_nonneg`: `P_*` and `Q` are probabilities, `K ≥ 0`;
* `zbar_pos`: no division by zero hides in `P_j`;
* `entropy_identity`: `K + log (Col / P_n) = E_* log f_b(G_b) + ∑_{j>b} E_* log (Z(G_j)/z_j)`;
* the exchangeability of the rows, `Epre_rem_eq`.
-/

namespace LatinSeq

open Finset Equiv
open OneFactorizations (Apart)
open scoped Classical

noncomputable section

variable {n k m L j : ℕ}

theorem mem_facts {F : Fin L → Perm (Fin n)} : F ∈ facts n L ↔ IsPartial F := by simp [facts]

theorem mem_regs {G : Bip n} :
    G ∈ regs n j ↔ (∀ c, (univ.filter (G c)).card = j) ∧ ∀ s, (univ.filter fun c => G c s).card = j := by
  simp [regs]

/-- A Latin square is the same thing as `n` permutations which agree nowhere. -/
theorem isLatinSquare_iff (F : Fin n → Perm (Fin n)) : IsLatinSquare F ↔ IsPartial F := by
  constructor
  · intro h i j hij c e
    exact hij ((h c (F i c)).unique rfl e.symm)
  · intro h c s
    have hg : Function.Injective fun i => F i c := by
      intro i j e
      by_contra hij
      exact h hij c e
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hg) s
    exact ⟨i, hi, fun j hj => hg (hj.trans hi.symm)⟩

theorem card_facts_top (n : ℕ) : (facts n n).card = numLatin n := by
  unfold numLatin
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext F
  simp [facts, isLatinSquare_iff]

/-- The cyclic Latin square. -/
theorem exists_latinSquare (n : ℕ) : ∃ F : Fin n → Perm (Fin n), IsPartial F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 1, fun i => i.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun i => Equiv.addLeft i, fun i j hij c h => hij ?_⟩
  simpa using h

theorem card_facts_pos (n : ℕ) : 0 < (facts n n).card := by
  obtain ⟨F, hF⟩ := exists_latinSquare n
  exact card_pos.2 ⟨F, mem_facts.2 hF⟩

theorem facts_nonempty (n : ℕ) : (facts n n).Nonempty := card_pos.1 (card_facts_pos n)

theorem numLatin_pos (n : ℕ) : 0 < numLatin n := by rw [← card_facts_top]; exact card_facts_pos n

/-! ## The row graphs -/

theorem colourGraphOn_apply (F : Fin k → Perm (Fin n)) (S : Finset (Fin k)) (c s : Fin n) :
    colourGraphOn F S c s ↔ ∃ i ∈ S, F i c = s := Iff.rfl

theorem colourGraph_apply (F : Fin k → Perm (Fin n)) (c s : Fin n) :
    colourGraph F c s ↔ ∃ i, F i c = s := by simp [colourGraph, colourGraphOn]

theorem rem_apply (F : Fin k → Perm (Fin n)) (c s : Fin n) : rem F c s ↔ ∀ i, F i c ≠ s := by
  change ¬ colourGraph F c s ↔ _
  rw [colourGraph_apply]; push Not; rfl

theorem colourGraphOn_mem_regs {F : Fin k → Perm (Fin n)} (hF : IsPartial F) (S : Finset (Fin k)) :
    colourGraphOn F S ∈ regs n S.card := by
  rw [mem_regs]
  constructor
  · intro c
    have : univ.filter (colourGraphOn F S c) = S.image fun i => F i c := by
      ext s; simp [colourGraphOn]
    rw [this, card_image_of_injOn]
    intro i _ j _ h
    by_contra hij
    exact hF hij c h
  · intro s
    have : (univ.filter fun c => colourGraphOn F S c s) = S.image fun i => (F i).symm s := by
      ext c
      rw [mem_filter, mem_image]
      simp only [mem_univ, true_and, Equiv.symm_apply_eq, colourGraphOn]
      exact exists_congr fun i => and_congr_right fun _ => eq_comm
    rw [this, card_image_of_injOn]
    intro i _ j _ h
    by_contra hij
    have h' : (F i).symm s = (F j).symm s := h
    refine hF hij ((F i).symm s) ?_
    rw [Equiv.apply_symm_apply, h', Equiv.apply_symm_apply]

theorem colourGraph_mem_regs {F : Fin k → Perm (Fin n)} (hF : IsPartial F) : colourGraph F ∈ regs n k := by
  have := colourGraphOn_mem_regs hF univ
  rwa [card_univ, Fintype.card_fin] at this

/-- The complement of a `j`-regular graph is `(n - j)`-regular. -/
theorem compl_mem_regs {G : Bip n} (hG : G ∈ regs n j) : Gᶜ ∈ regs n (n - j) := by
  rw [mem_regs] at hG ⊢
  constructor
  · intro c
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (G c)
    rw [hG.1 c, card_univ, Fintype.card_fin] at h
    have e : (univ.filter (Gᶜ c)) = univ.filter fun s => ¬ G c s := by ext s; simp
    rw [e]; omega
  · intro s
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun c => G c s)
    rw [hG.2 s, card_univ, Fintype.card_fin] at h
    have e : (univ.filter fun c => Gᶜ c s) = univ.filter fun c => ¬ G c s := by ext c; simp
    rw [e]; omega

theorem isPartial_comp {F : Fin L → Perm (Fin n)} (hF : IsPartial F) (e : Fin k → Fin L)
    (he : Function.Injective e) : IsPartial (F ∘ e) := fun _ _ hij => hF (he.ne hij)

theorem isPartial_pre {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) (i : Fin k) : IsPartial (pre σ i) :=
  isPartial_comp hσ (Fin.castLE i.isLt.le) (Fin.castLE_injective _)

theorem rem_mem_regs {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) : rem σ ∈ regs n (n - k) :=
  compl_mem_regs (colourGraph_mem_regs hσ)

theorem regs_nonempty (hj : j ≤ n) : (regs n j).Nonempty := by
  obtain ⟨F, hF⟩ := exists_latinSquare n
  exact ⟨_, colourGraph_mem_regs (isPartial_comp hF (Fin.castLE hj) (Fin.castLE_injective hj))⟩

/-! ## Hall: a regular graph has a perfect matching -/

theorem Z_pos_of_regs {G : Bip n} (hG : G ∈ regs n j) (hj : 0 < j) : 0 < Z G := by
  rw [mem_regs] at hG
  have hall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion fun c => univ.filter (G c)).card := by
    intro A
    set B := A.biUnion fun c => univ.filter (G c) with hB
    have h1 : ∑ c ∈ A, (univ.filter (G c)).card = A.card * j := by
      rw [sum_congr rfl fun c _ => hG.1 c, sum_const, smul_eq_mul]
    have h2 : ∑ s ∈ B, (univ.filter fun c => G c s).card = B.card * j := by
      rw [sum_congr rfl fun s _ => hG.2 s, sum_const, smul_eq_mul]
    have h3 : ∑ c ∈ A, (univ.filter (G c)).card ≤ ∑ s ∈ B, (univ.filter fun c => G c s).card := by
      have e1 : ∀ c ∈ A, (univ.filter (G c)).card = ∑ s ∈ B, if G c s then 1 else 0 := by
        intro c hc
        rw [← card_filter]
        congr 1
        ext s
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨mem_biUnion.2 ⟨c, hc, by simpa using h⟩, h⟩, fun h => h.2⟩
      have e2 : ∀ s ∈ B, (∑ c ∈ A, if G c s then 1 else 0) ≤ (univ.filter fun c => G c s).card := by
        intro s _
        rw [← card_filter]
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      rw [sum_congr rfl e1, sum_comm]
      exact sum_le_sum e2
    rw [h1, h2] at h3
    exact Nat.le_of_mul_le_mul_right h3 hj
  obtain ⟨f, hf, hfG⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine card_pos.2 ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply]
  exact fun c => by simpa using hfG c

theorem Z_rem_pos {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) (hk : k < n) : 0 < Z (rem σ) :=
  Z_pos_of_regs (rem_mem_regs hσ) (by omega)

theorem Z_pre_pos {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) (i : Fin k) : 0 < Z (rem (pre σ i)) := by
  refine card_pos.2 ⟨σ i, mem_filter.2 ⟨mem_univ _, fun c => ?_⟩⟩
  rw [rem_apply]
  exact fun t => hσ (i := Fin.castLE i.isLt.le t) (j := i) (Fin.ne_of_val_ne t.isLt.ne) c

theorem Z_colourGraphOn_pos (F : Fin k → Perm (Fin n)) {S : Finset (Fin k)} (hS : S.Nonempty) :
    0 < Z (colourGraphOn F S) := by
  obtain ⟨t, ht⟩ := hS
  exact card_pos.2 ⟨F t, mem_filter.2 ⟨mem_univ _, fun c => ⟨t, ht, rfl⟩⟩⟩

/-! ## Completions of a prefix -/

theorem isPartial_append {σ : Fin k → Perm (Fin n)} {τ : Fin m → Perm (Fin n)} :
    IsPartial (Fin.append σ τ) ↔ IsPartial σ ∧ IsPartial τ ∧ ∀ i t, Apart (σ i) (τ t) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i t => ?_⟩
    · simpa using h (i := Fin.castAdd m i) (j := Fin.castAdd m j) ((Fin.castAdd_injective k m).ne hij)
    · simpa using h (i := Fin.natAdd k i) (j := Fin.natAdd k j) ((Fin.natAdd_injective m k).ne hij)
    · have : Fin.castAdd m i ≠ Fin.natAdd k t := by
        refine Fin.ne_of_val_ne ?_
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have := i.isLt
        omega
      simpa using h this
  · rintro ⟨hσ, hτ, h⟩ i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa using hσ (fun e => hij (by rw [e]))
      | right j => simpa using h i j
    | right i =>
      induction j using Fin.addCases with
      | left j => simpa using (h j i).symm
      | right j => simpa using hτ (fun e => hij (by rw [e]))

/-- The completions of a prefix by `m` further rows. -/
def compl (σ : Fin k → Perm (Fin n)) (m : ℕ) : Finset (Fin m → Perm (Fin n)) :=
  univ.filter fun τ => IsPartial (Fin.append σ τ)

/-- In a Latin square every symbol occurs in every column. -/
theorem exists_row (h : L = n) {F : Fin L → Perm (Fin n)} (hF : IsPartial F) (c s : Fin n) : ∃ i, F i c = s := by
  subst h
  exact ((isLatinSquare_iff F).2 hF c s).exists

/-- `Col` of the remaining graph counts the completions of the prefix. -/
theorem Col_rem {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) (h : k + m = n) :
    Col m (rem σ) = (compl σ m).card := by
  unfold Col compl
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, isPartial_append]
  constructor
  · rintro ⟨hτ, hc⟩
    refine ⟨hσ, hτ, fun i t v e => ?_⟩
    exact (rem_apply σ _ _).1 ((hc v (τ t v)).2 ⟨t, rfl⟩) i e
  · rintro ⟨_, hτ, hd⟩
    refine ⟨hτ, fun u v => ?_⟩
    rw [rem_apply]
    constructor
    · intro hn
      obtain ⟨i, hi⟩ := exists_row h (isPartial_append.2 ⟨hσ, hτ, hd⟩) u v
      induction i using Fin.addCases with
      | left i => exact absurd (by simpa using hi) (hn i)
      | right t => exact ⟨t, by simpa using hi⟩
    · rintro ⟨t, ht⟩ i e
      exact hd i t u (e.trans ht.symm)

theorem sum_compl (g : (Fin (k + m) → Perm (Fin n)) → ℝ) :
    ∑ σ : Fin k → Perm (Fin n), ∑ τ ∈ compl σ m, g (Fin.append σ τ) = ∑ F ∈ facts n (k + m), g F := by
  simp only [compl, facts, sum_filter]
  rw [← (Fin.appendEquiv k m).sum_comp (fun F => if IsPartial F then g F else 0), Fintype.sum_prod_type]
  rfl

theorem pStar_eq {σ : Fin k → Perm (Fin n)} (h : k + m = n) :
    pStar σ = ((compl σ m).card : ℝ) / (facts n n).card := by
  unfold pStar
  split
  · rename_i hσ
    have : n - k = m := by omega
    rw [this, Col_rem hσ h]
  · rename_i hσ
    have : compl σ m = ∅ := filter_eq_empty_iff.2 fun τ _ hτ => hσ (isPartial_append.1 hτ).1
    simp [this]

theorem pStar_nonneg (σ : Fin k → Perm (Fin n)) : 0 ≤ pStar σ := by
  unfold pStar; split
  · positivity
  · exact le_rfl

/-- The expectation of a function of the prefix is an average over complete Latin squares. -/
theorem Epre_eq_avgF (h : k + m = n) (g : (Fin k → Perm (Fin n)) → ℝ) :
    Epre n k g = avgF n (k + m) fun F => g (F ∘ Fin.castAdd m) := by
  unfold Epre avgF
  have e : (facts n (k + m)).card = (facts n n).card := by rw [h]
  rw [e, ← sum_compl (k := k) (m := m) (n := n), sum_div]
  refine sum_congr rfl fun σ _ => ?_
  have : ∀ τ : Fin m → Perm (Fin n), Fin.append σ τ ∘ Fin.castAdd m = σ := fun τ => funext fun i => by simp
  simp only [this, sum_const, nsmul_eq_mul]
  rw [pStar_eq h]; ring

theorem avgF_const (h : (facts n L).Nonempty) (c : ℝ) : avgF n L (fun _ => c) = c := by
  unfold avgF
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast h.card_pos.ne'

theorem sum_pStar (hk : k ≤ n) : ∑ σ : Fin k → Perm (Fin n), pStar σ = 1 := by
  obtain ⟨m, h⟩ := Nat.exists_eq_add_of_le hk
  have h1 := Epre_eq_avgF h.symm (fun _ => (1 : ℝ))
  rw [← h, avgF_const (facts_nonempty n)] at h1
  simpa [Epre] using h1

/-! ## `Q` is a probability and `K ≥ 0` -/

theorem qW_nonneg (σ : Fin k → Perm (Fin n)) : 0 ≤ qW σ := by
  unfold qW; split
  · exact prod_nonneg fun _ _ => by positivity
  · exact le_rfl

theorem isPartial_snoc {σ : Fin k → Perm (Fin n)} {x : Perm (Fin n)} :
    IsPartial (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) ↔ IsPartial σ ∧ ∀ i, Apart (σ i) x := by
  have h : Fin.snoc (α := fun _ => Perm (Fin n)) σ x = Fin.append σ fun _ : Fin 1 => x := by
    rw [Fin.append_right_eq_snoc]
  rw [h, isPartial_append]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, fun i => h3 i 0⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i _ => h3 i⟩

theorem pre_snoc_castSucc (σ : Fin k → Perm (Fin n)) (x : Perm (Fin n)) (i : Fin k) :
    pre (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) i.castSucc = pre σ i := by
  funext t
  have e : Fin.castLE (i.castSucc).isLt.le t = (Fin.castLE i.isLt.le t).castSucc := by ext; simp
  unfold pre
  rw [e, Fin.snoc_castSucc]

theorem pre_snoc_last (σ : Fin k → Perm (Fin n)) (x : Perm (Fin n)) :
    pre (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) (Fin.last k) = σ := by
  funext t
  have e : Fin.castLE (Fin.last k).isLt.le t = Fin.castSucc (n := k) t := by ext; simp
  unfold pre
  rw [e, Fin.snoc_castSucc]

theorem qW_snoc (σ : Fin k → Perm (Fin n)) (x : Perm (Fin n)) :
    qW (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) =
      qW σ * (if x ∈ univ.filter (fun s : Perm (Fin n) => ∀ c, rem σ c (s c)) then (Z (rem σ) : ℝ)⁻¹ else 0) := by
  have hiff : IsPartial (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) ↔
      IsPartial σ ∧ x ∈ univ.filter (fun s : Perm (Fin n) => ∀ c, rem σ c (s c)) := by
    rw [isPartial_snoc]
    refine and_congr_right fun _ => ?_
    simp only [mem_filter, mem_univ, true_and, rem_apply]
    exact ⟨fun h v i => h i v, fun h i v => h v i⟩
  by_cases hσ : IsPartial σ
  · by_cases hx : x ∈ univ.filter (fun s : Perm (Fin n) => ∀ c, rem σ c (s c))
    · unfold qW
      rw [ite_cond_eq_true _ _ (eq_true (hiff.2 ⟨hσ, hx⟩)), ite_cond_eq_true _ _ (eq_true hσ),
        ite_cond_eq_true _ _ (eq_true hx), Fin.prod_univ_castSucc]
      congr 1
      · exact prod_congr rfl fun i _ => by rw [pre_snoc_castSucc]
      · rw [pre_snoc_last]
    · unfold qW
      rw [ite_cond_eq_false _ _ (eq_false fun h => hx (hiff.1 h).2), ite_cond_eq_false _ _ (eq_false hx),
        mul_zero]
  · unfold qW
    rw [ite_cond_eq_false _ _ (eq_false fun h => hσ (hiff.1 h).1), ite_cond_eq_false _ _ (eq_false hσ),
      zero_mul]

theorem sum_snoc {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] (f : (Fin (k + 1) → α) → M) :
    ∑ σ, f σ = ∑ σ : Fin k → α, ∑ x : α, f (Fin.snoc (α := fun _ => α) σ x) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- One step of the sequential construction loses no mass: a regular graph has a perfect matching. -/
theorem qW_marginal (hk : k < n) (σ : Fin k → Perm (Fin n)) :
    ∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) = qW σ := by
  simp only [qW_snoc]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  by_cases hσ : IsPartial σ
  · have h : (0 : ℝ) < Z (rem σ) := by exact_mod_cast Z_rem_pos hσ hk
    change qW σ * ((Z (rem σ) : ℝ) * (Z (rem σ) : ℝ)⁻¹) = _
    rw [mul_inv_cancel₀ h.ne', mul_one]
  · simp [qW, hσ]

theorem qW_marginal_le (σ : Fin k → Perm (Fin n)) :
    ∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) ≤ qW σ := by
  simp only [qW_snoc]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_right (qW_nonneg σ) mul_inv_le_one

/-- `Q` is a probability. -/
theorem sum_qW : ∀ k ≤ n, ∑ σ : Fin k → Perm (Fin n), qW σ = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Fintype.sum_unique]
    unfold qW
    split_ifs with h
    · simp
    · exact absurd (fun i => i.elim0) h
  | succ k ih =>
    intro hk
    rw [sum_snoc, sum_congr rfl fun σ _ => qW_marginal (by omega) σ]
    exact ih (by omega)

theorem qW_pos {σ : Fin k → Perm (Fin n)} (hσ : IsPartial σ) : 0 < qW σ := by
  unfold qW
  rw [if_pos hσ]
  exact prod_pos fun i _ => inv_pos.2 (by exact_mod_cast Z_pre_pos hσ i)

theorem qW_pos_of_pStar_pos {σ : Fin k → Perm (Fin n)} (h : 0 < pStar σ) : IsPartial σ ∧ 0 < qW σ := by
  have hσ : IsPartial σ := by
    by_contra hc
    simp [pStar, hc] at h
  exact ⟨hσ, qW_pos hσ⟩

/-- The relative entropy is nonnegative. -/
theorem Kent_nonneg (hk : k ≤ n) : 0 ≤ Kent n k := by
  have h1 : ∑ σ : Fin k → Perm (Fin n), (pStar σ - qW σ) ≤ Kent n k := by
    refine sum_le_sum fun σ _ => ?_
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    · have hq := (qW_pos_of_pStar_pos hp).2
      have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have e : Real.log (pStar σ / qW σ) = -Real.log (qW σ / pStar σ) := by rw [← Real.log_inv, inv_div]
      rw [e]
      have : pStar σ * (qW σ / pStar σ - 1) = qW σ - pStar σ := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
    · rw [← hp]; simpa using qW_nonneg σ
  rwa [sum_sub_distrib, sum_pStar hk, sum_qW k hk, sub_self] at h1

/-! ## Positivity of `z_j` -/

theorem zbar_pos (hj : 1 ≤ j) (hjn : j ≤ n) : 0 < zbar n j := by
  obtain ⟨G, hG⟩ := regs_nonempty hjn
  unfold zbar Emu
  refine div_pos (sum_pos (fun G hG => ?_) ⟨G, hG⟩) (by exact_mod_cast card_pos.2 ⟨G, hG⟩)
  exact_mod_cast Z_pos_of_regs hG hj

theorem Pz_pos (hjn : j ≤ n) : 0 < Pz n j :=
  prod_pos fun i hi => by
    rw [mem_Icc] at hi
    exact zbar_pos hi.1 (hi.2.trans hjn)

theorem Pz_split {b : ℕ} (h : k + b = n) : Pz n n = Pz n b * ∏ i : Fin k, zbar n (n - i) := by
  have e : b + k = n := by omega
  have := OneFactorizations.prod_Icc_split (zbar n) b k
  rw [e] at this
  exact this

/-! ## The entropy identity -/

theorem entropy_identity {b : ℕ} (h : k + b = n) :
    Kent n k + Real.log (numLatin n / Pz n n) =
      Epre n k (fun σ => Real.log (ff n b (rem σ))) +
      ∑ i : Fin k, Epre n k (fun σ => Real.log (Z (rem (pre σ i)) / zbar n (n - i))) := by
  have hcol : (0 : ℝ) < numLatin n := by exact_mod_cast numLatin_pos n
  have hPd : 0 < Pz n n := Pz_pos le_rfl
  have hPb : 0 < Pz n b := Pz_pos (by omega)
  have hz : ∀ i : Fin k, 0 < zbar n (n - i) := fun i => zbar_pos (by have := i.isLt; omega) (by omega)
  have hsplit := Pz_split h
  have hsum := sum_pStar (n := n) (k := k) (by omega)
  unfold Kent Epre
  rw [sum_comm, ← sum_add_distrib]
  set c := Real.log (numLatin n / Pz n n) with hc
  have : c = ∑ σ : Fin k → Perm (Fin n), pStar σ * c := by rw [← sum_mul, hsum, one_mul]
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rcases (pStar_nonneg σ).lt_or_eq with hp | hp
  swap
  · simp [← hp]
  rw [← mul_sum, ← mul_add, ← mul_add]
  congr 1
  obtain ⟨hσ, hq⟩ := qW_pos_of_pStar_pos hp
  have hm : n - k = b := by omega
  have hpS : pStar σ = (Col b (rem σ) : ℝ) / numLatin n := by
    unfold pStar
    rw [ite_cond_eq_true _ _ (eq_true hσ), hm, card_facts_top]
  have hCb : (0 : ℝ) < Col b (rem σ) := by
    rw [hpS] at hp
    rcases div_pos_iff.1 hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hZ : ∀ i : Fin k, (0 : ℝ) < Z (rem (pre σ i)) := fun i => by exact_mod_cast Z_pre_pos hσ i
  have hqW : Real.log (qW σ) = -∑ i : Fin k, Real.log (Z (rem (pre σ i))) := by
    unfold qW
    rw [ite_cond_eq_true _ _ (eq_true hσ), Real.log_prod fun i _ => (inv_pos.2 (hZ i)).ne']
    simp [Real.log_inv]
  have hzsum : ∑ i : Fin k, Real.log (Z (rem (pre σ i)) / zbar n (n - i)) =
      (∑ i : Fin k, Real.log (Z (rem (pre σ i)))) - ∑ i : Fin k, Real.log (zbar n (n - i)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => Real.log_div (hZ i).ne' (hz i).ne'
  unfold ff
  dsimp only
  rw [Real.log_div hp.ne' hq.ne', hqW, hzsum, hc, hpS, Real.log_div hCb.ne' hcol.ne',
    Real.log_div hcol.ne' hPd.ne', Real.log_div hCb.ne' hPb.ne', hsplit,
    Real.log_mul hPb.ne' (prod_pos fun i _ => hz i).ne', Real.log_prod fun i _ => (hz i).ne']
  ring

/-! ## Exchangeability of the rows -/

theorem sum_facts_perm (π : Perm (Fin L)) (g : (Fin L → Perm (Fin n)) → ℝ) :
    ∑ F ∈ facts n L, g (F ∘ π) = ∑ F ∈ facts n L, g F := by
  refine sum_nbij' (fun F => F ∘ π) (fun F => F ∘ π.symm) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => ?_) (fun F _ => ?_) (fun F _ => rfl)
  · exact mem_facts.2 (isPartial_comp (mem_facts.1 hF) _ π.injective)
  · exact mem_facts.2 (isPartial_comp (mem_facts.1 hF) _ π.symm.injective)
  · funext i; simp
  · funext i; simp

theorem colourGraphOn_comp (F : Fin L → Perm (Fin n)) (π : Perm (Fin L)) (S : Finset (Fin L)) :
    colourGraphOn (F ∘ π) S = colourGraphOn F (S.map π.toEmbedding) := by
  funext u v
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨π i, mem_map.2 ⟨i, hi, rfl⟩, h⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact ⟨j, hj, h⟩

theorem sum_colourGraphOn_eq (g : Bip n → ℝ) {S T : Finset (Fin L)} (h : S.card = T.card) :
    ∑ F ∈ facts n L, g (colourGraphOn F S) = ∑ F ∈ facts n L, g (colourGraphOn F T) := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Finset.equivOfCardEq h
  let π : Perm (Fin L) := e.extendSubtype
  have hπ : S.map π.toEmbedding = T := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact e.extendSubtype_mem x hx
  rw [← hπ, ← sum_facts_perm π (fun F => g (colourGraphOn F S))]
  exact sum_congr rfl fun F _ => by rw [colourGraphOn_comp]

theorem avgF_colourGraphOn (g : Bip n → ℝ) (T : Finset (Fin L)) :
    avgF n L (fun F => g (colourGraphOn F T)) = avgF n L fun F => avgSub T.card F g := by
  unfold avgF avgSub
  congr 1
  rw [← sum_div, sum_comm]
  have hT : T ∈ powersetCard T.card (univ : Finset (Fin L)) := mem_powersetCard.2 ⟨subset_univ _, rfl⟩
  have : ∀ S ∈ powersetCard T.card (univ : Finset (Fin L)),
      ∑ F ∈ facts n L, g (colourGraphOn F S) = ∑ F ∈ facts n L, g (colourGraphOn F T) :=
    fun S hS => sum_colourGraphOn_eq g (mem_powersetCard.1 hS).2
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (card_pos.2 ⟨_, hT⟩).ne'

/-- The remaining graph after `i` rows of a Latin square is the union of the other rows. -/
theorem rem_pre_eq (h : L = n) {F : Fin L → Perm (Fin n)} (hF : IsPartial F) (i : ℕ) (hi : i ≤ L) :
    rem (fun t : Fin i => F (Fin.castLE hi t)) = colourGraphOn F (univ.filter fun t : Fin L => i ≤ t.val) := by
  funext u v
  refine propext ?_
  rw [rem_apply, colourGraphOn_apply]
  constructor
  · intro hn
    obtain ⟨t, ht⟩ := exists_row h hF u v
    refine ⟨t, mem_filter.2 ⟨mem_univ _, ?_⟩, ht⟩
    by_contra hc
    exact hn ⟨t.val, by omega⟩ ht
  · rintro ⟨t, ht, htu⟩ s hs
    have hne : Fin.castLE hi s ≠ t := by
      refine Fin.ne_of_val_ne ?_
      have := (mem_filter.1 ht).2
      have := s.isLt
      simp only [Fin.val_castLE]
      omega
    exact hF hne u (hs.trans htu.symm)

/-- `E_* g(G_{n-i}) = E_F E_{|S| = n-i} g(H_S)`. -/
theorem Epre_rem_eq (h : k + m = n) (g : Bip n → ℝ) (i : Fin k) :
    Epre n k (fun σ => g (rem (pre σ i))) = avgF n (k + m) fun F => avgSub (k + m - i) F g := by
  rw [Epre_eq_avgF h, ← OneFactorizations.card_filter_le_val (k + m) i, ← avgF_colourGraphOn]
  unfold avgF
  congr 1
  refine sum_congr rfl fun F hF => ?_
  have hi : i.val ≤ k + m := by have := i.isLt; omega
  have e : pre (F ∘ Fin.castAdd m) i = fun t : Fin i => F (Fin.castLE hi t) := by
    funext t
    exact congrArg F (Fin.ext (by simp))
  dsimp only
  rw [e, rem_pre_eq h (mem_facts.1 hF) i.val hi]

/-! ## Marginals -/

theorem pStar_marginal (hk : k + 1 ≤ n) (σ : Fin k → Perm (Fin n)) :
    pStar σ = ∑ x, pStar (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have h : k + 1 + m = n := hm.symm
  have h' : k + (1 + m) = n := by omega
  have a := Epre_eq_avgF (n := n) h (fun τ => if Fin.init (α := fun _ => Perm (Fin n)) τ = σ then (1 : ℝ) else 0)
  have b := Epre_eq_avgF (n := n) h' (fun τ => if τ = σ then (1 : ℝ) else 0)
  have key : ∀ (L L' : ℕ) (hL' : L' = L) (g : (Fin k → Perm (Fin n)) → ℝ) (h1 : k ≤ L) (h2 : k ≤ L'),
      avgF n L (fun F => g fun i => F (Fin.castLE h1 i)) = avgF n L' (fun F => g fun i => F (Fin.castLE h2 i)) := by
    intro L L' hL' g _ _
    subst hL'; rfl
  have c : Epre n (k + 1) (fun τ => if Fin.init (α := fun _ => Perm (Fin n)) τ = σ then (1 : ℝ) else 0)
      = Epre n k (fun τ => if τ = σ then (1 : ℝ) else 0) := by
    rw [a, b]
    exact key (k + 1 + m) (k + (1 + m)) (by omega) (fun τ => if τ = σ then (1 : ℝ) else 0) (by omega) (by omega)
  unfold Epre at c
  rw [sum_snoc] at c
  simp only [Fin.init_snoc, mul_ite, mul_one, mul_zero] at c
  rw [sum_ite_eq' univ σ, if_pos (mem_univ _)] at c
  rw [← c, sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]

/-- The relative entropy increases with the number of rows. -/
theorem Kent_mono_succ (hk : k + 1 ≤ n) : Kent n k ≤ Kent n (k + 1) := by
  have key : ∀ σ : Fin k → Perm (Fin n),
      pStar σ * Real.log (pStar σ / qW σ) ≤
        ∑ x, pStar (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) *
          Real.log (pStar (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) /
            qW (Fin.snoc (α := fun _ => Perm (Fin n)) σ x)) := by
    intro σ
    set P : Perm (Fin n) → ℝ := fun x => pStar (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) with hP
    set Q : Perm (Fin n) → ℝ := fun x => qW (Fin.snoc (α := fun _ => Perm (Fin n)) σ x) with hQ
    have hPs : pStar σ = ∑ x, P x := pStar_marginal hk σ
    have hQs : ∑ x, Q x = qW σ := qW_marginal (by omega) σ
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    swap
    · have h0 : ∀ x ∈ univ, P x = 0 :=
        (sum_eq_zero_iff_of_nonneg fun x _ => pStar_nonneg _).1 (by rw [← hPs, ← hp])
      rw [← hp, zero_mul]
      refine le_of_eq (sum_eq_zero fun x hx => ?_).symm
      change P x * _ = 0
      rw [h0 x hx, zero_mul]
    have hq := (qW_pos_of_pStar_pos hp).2
    have pt : ∀ x, P x * Real.log (pStar σ / qW σ) + (P x - pStar σ / qW σ * Q x) ≤ P x * Real.log (P x / Q x) := by
      intro x
      rcases (show 0 ≤ P x from pStar_nonneg _).lt_or_eq with hx | hx
      swap
      · rw [← hx]
        have : 0 ≤ pStar σ / qW σ * Q x := mul_nonneg (div_pos hp hq).le (qW_nonneg _)
        simp only [zero_mul, zero_sub, zero_add]; linarith
      have hqx : 0 < Q x := (qW_pos_of_pStar_pos hx).2
      have hy : 0 < pStar σ / qW σ * Q x / P x := div_pos (mul_pos (div_pos hp hq) hqx) hx
      have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hx.le
      have e1 : Real.log (pStar σ / qW σ * Q x / P x) = Real.log (pStar σ / qW σ) - Real.log (P x / Q x) := by
        rw [Real.log_div (mul_pos (div_pos hp hq) hqx).ne' hx.ne', Real.log_mul (div_pos hp hq).ne' hqx.ne',
          Real.log_div hx.ne' hqx.ne']
        ring
      have e2 : P x * (pStar σ / qW σ * Q x / P x - 1) = pStar σ / qW σ * Q x - P x := by
        have := hx.ne'
        field_simp
      rw [e1, e2] at hl
      linarith
    have := sum_le_sum fun x (_ : x ∈ univ) => pt x
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hQs, ← hPs, div_mul_cancel₀ _ hq.ne', sub_self,
      add_zero] at this
    exact this
  unfold Kent
  rw [sum_snoc]
  exact sum_le_sum fun σ _ => key σ

theorem Kent_mono {t : ℕ} (ht : t ≤ k) (hk : k ≤ n) : Kent n t ≤ Kent n k := by
  induction k, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Kent_mono_succ hk)

end

end LatinSeq
