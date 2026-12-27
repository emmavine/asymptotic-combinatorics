module

public import OneFactorizations.Defs

@[expose] public section

/-!
# The exact identities of the argument, proved

* `sum_pStar`, `sum_qW_le`, `Kent_nonneg`: `P_*` is a probability, `Q` a subprobability, `K ≥ 0`;
* `zbar_pos`: no division by zero hides in `P_j`;
* `entropy_identity`: `K + log (Col / P_d) = E_* log f_b(G_b) + ∑_{j>b} E_* log (Z(G_j)/z_j)`;
* the exchangeability of the colours, `Epre_rem_eq`.
-/

namespace OneFactorizations

open Finset Equiv
open scoped Classical

noncomputable section

variable {N k m L : ℕ}

theorem mem_facts {F : Fin L → Perm (Fin N)} : F ∈ facts N L ↔ IsPartial F := by simp [facts]

theorem card_facts_top (N : ℕ) : (facts N (N - 1)).card = numOneFactorizations N := by
  unfold numOneFactorizations
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext F
  simp [facts, IsPartial, isOneFactorization_iff]

theorem card_facts_pos {n : ℕ} (hn : 0 < n) : 0 < (facts (2 * n) (2 * n - 1)).card := by
  rw [card_facts_top]; exact numOneFactorizations_pos hn

/-! ## The colour graphs -/

theorem colourGraphOn_adj {F : Fin k → Perm (Fin N)} (hF : IsPartial F) (S : Finset (Fin k))
    (u v : Fin N) : (colourGraphOn F S).Adj u v ↔ ∃ i ∈ S, F i u = v := by
  simp only [colourGraphOn, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨i, hi, h⟩⟩
    · exact h
    · exact ⟨i, hi, by rw [← h]; exact (hF.1 i).2 v⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨?_, Or.inl ⟨i, hi, h⟩⟩
    rintro rfl
    exact (hF.1 i).1 u h

theorem colourGraph_adj {F : Fin k → Perm (Fin N)} (hF : IsPartial F) (u v : Fin N) :
    (colourGraph F).Adj u v ↔ ∃ i, F i u = v := by
  simp [colourGraph, colourGraphOn_adj hF]

theorem rem_adj {F : Fin k → Perm (Fin N)} (hF : IsPartial F) (u v : Fin N) :
    (rem F).Adj u v ↔ u ≠ v ∧ ∀ i, F i u ≠ v := by
  simp [rem, colourGraph_adj hF]

theorem colourGraph_mem_regs {F : Fin k → Perm (Fin N)} (hF : IsPartial F) :
    colourGraph F ∈ regs N k := by
  simp only [regs, mem_filter, mem_univ, true_and]
  intro v
  have h : univ.filter ((colourGraph F).Adj v) = univ.image fun i => F i v := by
    ext w; simp [colourGraph_adj hF]
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  by_contra h'
  exact hF.2 h' v hij

theorem isPartial_comp {F : Fin k → Perm (Fin N)} (hF : IsPartial F) (f : Fin m → Fin k)
    (hf : Function.Injective f) : IsPartial (F ∘ f) :=
  ⟨fun i => hF.1 (f i), fun _ _ hij => hF.2 (hf.ne hij)⟩

theorem isPartial_pre {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) (i : Fin k) :
    IsPartial (pre σ i) :=
  isPartial_comp hσ (Fin.castLE i.isLt.le) (Fin.castLE_injective _)

theorem Z_pre_pos {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) (i : Fin k) :
    0 < Z (rem (pre σ i)) := by
  refine card_pos.2 ⟨σ i, mem_filter.2 ⟨by simp [matchings, hσ.1 i], fun v => ?_⟩⟩
  rw [rem_adj (isPartial_pre hσ i)]
  refine ⟨((hσ.1 i).1 v).symm, fun t => ?_⟩
  exact hσ.2 (i := Fin.castLE i.isLt.le t) (j := i) (Fin.ne_of_val_ne t.isLt.ne) v

theorem Z_colourGraphOn_pos {F : Fin k → Perm (Fin N)} (hF : IsPartial F) {S : Finset (Fin k)}
    (hS : S.Nonempty) : 0 < Z (colourGraphOn F S) := by
  obtain ⟨t, ht⟩ := hS
  refine card_pos.2 ⟨F t, mem_filter.2 ⟨by simp [matchings, hF.1 t], fun v => ?_⟩⟩
  exact (colourGraphOn_adj hF _ _ _).2 ⟨t, ht, rfl⟩

/-! ## Completions of a prefix -/

theorem isPartial_append {σ : Fin k → Perm (Fin N)} {τ : Fin m → Perm (Fin N)} :
    IsPartial (Fin.append σ τ) ↔
      IsPartial σ ∧ IsPartial τ ∧ ∀ i t, Apart (σ i) (τ t) := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i t => ?_⟩
    · simpa using h.1 (Fin.castAdd m i)
    · simpa using h.2 (i := Fin.castAdd m i) (j := Fin.castAdd m j)
        ((Fin.castAdd_injective k m).ne hij)
    · simpa using h.1 (Fin.natAdd k i)
    · simpa using h.2 (i := Fin.natAdd k i) (j := Fin.natAdd k j)
        ((Fin.natAdd_injective m k).ne hij)
    · have : Fin.castAdd m i ≠ Fin.natAdd k t := by
        refine Fin.ne_of_val_ne ?_
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have := i.isLt
        omega
      simpa using h.2 this
  · rintro ⟨hσ, hτ, h⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hσ.1 i
      · simpa using hτ.1 i
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => simpa using hσ.2 (fun e => hij (by rw [e]))
        | right j => simpa using h i j
      | right i =>
        induction j using Fin.addCases with
        | left j => simpa using (h j i).symm
        | right j => simpa using hτ.2 (fun e => hij (by rw [e]))

/-- The completions of a prefix by `m` further colours. -/
def compl (σ : Fin k → Perm (Fin N)) (m : ℕ) : Finset (Fin m → Perm (Fin N)) :=
  univ.filter fun τ => IsPartial (Fin.append σ τ)

/-- `Col` of the remaining graph counts the completions of the prefix. -/
theorem Col_rem {σ : Fin k → Perm (Fin N)} (hσ : IsPartial σ) (h : k + m = N - 1) :
    Col m (rem σ) = (compl σ m).card := by
  unfold Col compl
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, isPartial_append]
  constructor
  · rintro ⟨hτ, hc⟩
    refine ⟨hσ, hτ, fun i t v e => ?_⟩
    have hadj : (rem σ).Adj v (τ t v) := (hc _ _).2 ⟨t, rfl⟩
    exact ((rem_adj hσ _ _).1 hadj).2 i e
  · rintro ⟨_, hτ, hd⟩
    refine ⟨hτ, fun u v => ?_⟩
    rw [rem_adj hσ]
    constructor
    · rintro ⟨huv, hn⟩
      have happ : IsPartial (Fin.append σ τ) := isPartial_append.2 ⟨hσ, hτ, hd⟩
      have key : ∀ (M : ℕ) (hM : M = N - 1) (G : Fin M → Perm (Fin N)), IsPartial G →
          ∃ i, G i u = v := by
        intro M hM G hG
        subst hM
        exact (((isOneFactorization_iff G).2 hG).2 u v huv).exists
      obtain ⟨i, hi⟩ := key (k + m) h _ happ
      induction i using Fin.addCases with
      | left i => exact absurd (by simpa using hi) (hn i)
      | right t => exact ⟨t, by simpa using hi⟩
    · rintro ⟨t, ht⟩
      refine ⟨?_, fun i e => hd i t u (e.trans ht.symm)⟩
      rintro rfl
      exact (hτ.1 t).1 u ht

theorem sum_compl (g : (Fin (k + m) → Perm (Fin N)) → ℝ) :
    ∑ σ : Fin k → Perm (Fin N), ∑ τ ∈ compl σ m, g (Fin.append σ τ)
      = ∑ F ∈ facts N (k + m), g F := by
  simp only [compl, facts, sum_filter]
  rw [← (Fin.appendEquiv k m).sum_comp (fun F => if IsPartial F then g F else 0),
    Fintype.sum_prod_type]
  rfl

theorem pStar_eq {σ : Fin k → Perm (Fin N)} (h : k + m = N - 1) :
    pStar σ = ((compl σ m).card : ℝ) / (facts N (N - 1)).card := by
  unfold pStar
  split
  · rename_i hσ
    have : N - 1 - k = m := by omega
    rw [this, Col_rem hσ h]
  · rename_i hσ
    have : compl σ m = ∅ := by
      refine filter_eq_empty_iff.2 fun τ _ hτ => hσ (isPartial_append.1 hτ).1
    simp [this]

theorem pStar_nonneg (σ : Fin k → Perm (Fin N)) : 0 ≤ pStar σ := by
  unfold pStar; split
  · positivity
  · exact le_rfl

/-- The expectation of a function of the prefix is an average over complete factorizations. -/
theorem Epre_eq_avgF (h : k + m = N - 1) (g : (Fin k → Perm (Fin N)) → ℝ) :
    Epre N k g = avgF N (k + m) fun F => g (F ∘ Fin.castAdd m) := by
  unfold Epre avgF
  have e : (facts N (k + m)).card = (facts N (N - 1)).card := by rw [h]
  rw [e, ← sum_compl (k := k) (m := m) (N := N), sum_div]
  refine sum_congr rfl fun σ _ => ?_
  have : ∀ τ : Fin m → Perm (Fin N), Fin.append σ τ ∘ Fin.castAdd m = σ :=
    fun τ => funext fun i => by simp
  simp only [this, sum_const, nsmul_eq_mul]
  rw [pStar_eq h]; ring

theorem avgF_const (h : (facts N L).Nonempty) (c : ℝ) : avgF N L (fun _ => c) = c := by
  unfold avgF
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast h.card_pos.ne'

theorem sum_pStar (h : k + m = N - 1) (hne : (facts N (N - 1)).Nonempty) :
    ∑ σ : Fin k → Perm (Fin N), pStar σ = 1 := by
  have h1 := Epre_eq_avgF h (fun _ => (1 : ℝ))
  rw [h, avgF_const hne] at h1
  simpa [Epre] using h1

/-! ## `Q` is a subprobability and `K ≥ 0` -/

theorem qW_nonneg (σ : Fin k → Perm (Fin N)) : 0 ≤ qW σ := by
  unfold qW; split
  · exact prod_nonneg fun _ _ => by positivity
  · exact le_rfl

theorem isPartial_snoc {σ : Fin k → Perm (Fin N)} {x : Perm (Fin N)} :
    IsPartial (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) ↔
      IsPartial σ ∧ IsMatching x ∧ ∀ i, Apart (σ i) x := by
  have h : Fin.snoc (α := fun _ => Perm (Fin N)) σ x = Fin.append σ fun _ : Fin 1 => x := by
    rw [Fin.append_right_eq_snoc]
  rw [h, isPartial_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.1 0, fun i => h3 i 0⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨fun _ => h2, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, fun i _ => h3 i⟩

theorem pre_snoc_castSucc (σ : Fin k → Perm (Fin N)) (x : Perm (Fin N)) (i : Fin k) :
    pre (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) i.castSucc = pre σ i := by
  funext t
  have e : Fin.castLE (i.castSucc).isLt.le t = (Fin.castLE i.isLt.le t).castSucc := by
    ext; simp
  unfold pre
  rw [e, Fin.snoc_castSucc]

theorem pre_snoc_last (σ : Fin k → Perm (Fin N)) (x : Perm (Fin N)) :
    pre (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) (Fin.last k) = σ := by
  funext t
  have e : Fin.castLE (Fin.last k).isLt.le t = Fin.castSucc (n := k) t := by
    ext; simp
  unfold pre
  rw [e, Fin.snoc_castSucc]

theorem qW_snoc (σ : Fin k → Perm (Fin N)) (x : Perm (Fin N)) :
    qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) =
      qW σ * (if x ∈ (matchings N).filter (fun s => ∀ v, (rem σ).Adj v (s v))
        then (Z (rem σ) : ℝ)⁻¹ else 0) := by
  have hiff : IsPartial (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) ↔
      IsPartial σ ∧ x ∈ (matchings N).filter (fun s => ∀ v, (rem σ).Adj v (s v)) := by
    rw [isPartial_snoc]
    refine and_congr_right fun hσ => ?_
    simp only [matchings, mem_filter, mem_univ, true_and]
    refine and_congr_right fun hx => ?_
    simp only [rem_adj hσ]
    constructor
    · exact fun h v => ⟨(hx.1 v).symm, fun i => h i v⟩
    · exact fun h i v => (h v).2 i
  by_cases hσ : IsPartial σ
  · by_cases hx : x ∈ (matchings N).filter (fun s => ∀ v, (rem σ).Adj v (s v))
    · unfold qW
      rw [ite_cond_eq_true _ _ (eq_true (hiff.2 ⟨hσ, hx⟩)), ite_cond_eq_true _ _ (eq_true hσ),
        ite_cond_eq_true _ _ (eq_true hx), Fin.prod_univ_castSucc]
      congr 1
      · exact prod_congr rfl fun i _ => by rw [pre_snoc_castSucc]
      · rw [pre_snoc_last]
    · unfold qW
      rw [ite_cond_eq_false _ _ (eq_false fun h => hx (hiff.1 h).2),
        ite_cond_eq_false _ _ (eq_false hx), mul_zero]
  · unfold qW
    rw [ite_cond_eq_false _ _ (eq_false fun h => hσ (hiff.1 h).1),
      ite_cond_eq_false _ _ (eq_false hσ), zero_mul]

theorem sum_qW_le : ∀ k : ℕ, ∑ σ : Fin k → Perm (Fin N), qW σ ≤ 1 := by
  intro k
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    unfold qW
    split <;> simp
  | succ k ih =>
    rw [← (Fin.snocEquiv fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine le_trans (sum_le_sum fun σ _ => ?_) ih
    change (∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x)) ≤ qW σ
    simp only [qW_snoc]
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_right (qW_nonneg σ) ?_
    exact mul_inv_le_one

theorem qW_pos_of_pStar_pos {σ : Fin k → Perm (Fin N)} (h : 0 < pStar σ) :
    IsPartial σ ∧ 0 < qW σ := by
  have hσ : IsPartial σ := by
    by_contra hc
    simp [pStar, hc] at h
  refine ⟨hσ, ?_⟩
  unfold qW
  rw [ite_cond_eq_true _ _ (eq_true hσ)]
  refine prod_pos fun i _ => inv_pos.2 ?_
  exact_mod_cast Z_pre_pos hσ i

/-- The relative entropy is nonnegative. -/
theorem Kent_nonneg (h : k + m = N - 1) (hne : (facts N (N - 1)).Nonempty) : 0 ≤ Kent N k := by
  have h1 : ∑ σ : Fin k → Perm (Fin N), (pStar σ - qW σ) ≤ Kent N k := by
    refine sum_le_sum fun σ _ => ?_
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    · have hq := (qW_pos_of_pStar_pos hp).2
      have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have e : Real.log (pStar σ / qW σ) = -Real.log (qW σ / pStar σ) := by
        rw [← Real.log_inv, inv_div]
      rw [e]
      have : pStar σ * (qW σ / pStar σ - 1) = qW σ - pStar σ := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
    · rw [← hp]; simpa using qW_nonneg σ
  rw [sum_sub_distrib, sum_pStar h hne] at h1
  have h2 := sum_qW_le (N := N) k
  linarith

/-! ## Positivity of `z_j` -/

theorem zbar_pos {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hjd : j ≤ 2 * n - 1) :
    0 < zbar (2 * n) j := by
  obtain ⟨F, hF⟩ := exists_oneFactorization hn
  rw [isOneFactorization_iff] at hF
  let σ : Fin j → Perm (Fin (2 * n)) := F ∘ Fin.castLE hjd
  have hσ : IsPartial σ := isPartial_comp hF _ (Fin.castLE_injective hjd)
  have hG := colourGraph_mem_regs hσ
  have hZ : 0 < Z (colourGraph σ) := by
    refine card_pos.2 ⟨σ ⟨0, hj⟩, mem_filter.2 ⟨by simp [matchings, hσ.1], fun v => ?_⟩⟩
    exact (colourGraph_adj hσ _ _).2 ⟨_, rfl⟩
  unfold zbar Emu
  refine div_pos ?_ (by exact_mod_cast card_pos.2 ⟨_, hG⟩)
  refine sum_pos' (fun _ _ => by positivity) ⟨_, hG, ?_⟩
  exact_mod_cast hZ

theorem Pz_pos {n j : ℕ} (hn : 0 < n) (hjd : j ≤ 2 * n - 1) : 0 < Pz (2 * n) j :=
  prod_pos fun i hi => by
    rw [mem_Icc] at hi
    exact zbar_pos hn hi.1 (hi.2.trans hjd)

/-- `∏_{i ≤ b+k} h i = (∏_{i ≤ b} h i) * ∏_{i < k} h (b + k - i)`. -/
theorem prod_Icc_split (h : ℕ → ℝ) (b : ℕ) :
    ∀ k, ∏ i ∈ Icc 1 (b + k), h i = (∏ i ∈ Icc 1 b, h i) * ∏ i : Fin k, h (b + k - i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, prod_Icc_succ_top (by omega), ih, Fin.prod_univ_succ]
    have : ∀ i : Fin k, b + k + 1 - (i.succ : ℕ) = b + k - i := fun i => by
      rw [Fin.val_succ]; omega
    simp only [this, Fin.val_zero, Nat.sub_zero]
    ring

/-! ## The entropy identity -/

theorem entropy_identity {n k b : ℕ} (hn : 0 < n) (h : k + b = 2 * n - 1) :
    Kent (2 * n) k + Real.log (numOneFactorizations (2 * n) / Pz (2 * n) (2 * n - 1)) =
      Epre (2 * n) k (fun σ => Real.log (ff (2 * n) b (rem σ))) +
      ∑ i : Fin k, Epre (2 * n) k
        (fun σ => Real.log (Z (rem (pre σ i)) / zbar (2 * n) (2 * n - 1 - i))) := by
  have hne : (facts (2 * n) (2 * n - 1)).Nonempty := card_pos.1 (card_facts_pos hn)
  have hcol : (0 : ℝ) < numOneFactorizations (2 * n) := by
    exact_mod_cast numOneFactorizations_pos hn
  have hPd : 0 < Pz (2 * n) (2 * n - 1) := Pz_pos hn le_rfl
  have hPb : 0 < Pz (2 * n) b := Pz_pos hn (by omega)
  have hz : ∀ i : Fin k, 0 < zbar (2 * n) (2 * n - 1 - i) := fun i =>
    zbar_pos hn (by have := i.isLt; omega) (by omega)
  have hsplit : Pz (2 * n) (2 * n - 1) =
      Pz (2 * n) b * ∏ i : Fin k, zbar (2 * n) (2 * n - 1 - i) := by
    have e : 2 * n - 1 = b + k := by omega
    unfold Pz
    rw [e, prod_Icc_split]
  have hsum := sum_pStar (N := 2 * n) h hne
  unfold Kent Epre
  rw [sum_comm, ← sum_add_distrib]
  set c := Real.log (numOneFactorizations (2 * n) / Pz (2 * n) (2 * n - 1)) with hc
  have : c = ∑ σ : Fin k → Perm (Fin (2 * n)), pStar σ * c := by
    rw [← sum_mul, hsum, one_mul]
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rcases (pStar_nonneg σ).lt_or_eq with hp | hp
  swap
  · simp [← hp]
  rw [← mul_sum, ← mul_add, ← mul_add]
  congr 1
  obtain ⟨hσ, hq⟩ := qW_pos_of_pStar_pos hp
  have hm : 2 * n - 1 - k = b := by omega
  have hpS : pStar σ = (Col b (rem σ) : ℝ) / numOneFactorizations (2 * n) := by
    unfold pStar
    rw [ite_cond_eq_true _ _ (eq_true hσ), hm, card_facts_top]
  have hCb : (0 : ℝ) < Col b (rem σ) := by
    rw [hpS] at hp
    rcases div_pos_iff.1 hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hZ : ∀ i : Fin k, (0 : ℝ) < Z (rem (pre σ i)) := fun i => by
    exact_mod_cast Z_pre_pos hσ i
  have hqW : Real.log (qW σ) = -∑ i : Fin k, Real.log (Z (rem (pre σ i))) := by
    unfold qW
    rw [ite_cond_eq_true _ _ (eq_true hσ), Real.log_prod fun i _ => (inv_pos.2 (hZ i)).ne']
    simp [Real.log_inv]
  have hzsum : ∑ i : Fin k, Real.log (Z (rem (pre σ i)) / zbar (2 * n) (2 * n - 1 - i)) =
      (∑ i : Fin k, Real.log (Z (rem (pre σ i)))) -
        ∑ i : Fin k, Real.log (zbar (2 * n) (2 * n - 1 - i)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => Real.log_div (hZ i).ne' (hz i).ne'
  unfold ff
  dsimp only
  rw [Real.log_div hp.ne' hq.ne', hqW, hzsum, hc, hpS,
    Real.log_div hCb.ne' hcol.ne', Real.log_div hcol.ne' hPd.ne', Real.log_div hCb.ne' hPb.ne',
    hsplit, Real.log_mul hPb.ne' (prod_pos fun i _ => hz i).ne',
    Real.log_prod fun i _ => (hz i).ne']
  ring

/-! ## Exchangeability of the colours -/

theorem sum_facts_perm (π : Perm (Fin L)) (g : (Fin L → Perm (Fin N)) → ℝ) :
    ∑ F ∈ facts N L, g (F ∘ π) = ∑ F ∈ facts N L, g F := by
  refine sum_nbij' (fun F => F ∘ π) (fun F => F ∘ π.symm) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => ?_) (fun F _ => ?_) (fun F _ => rfl)
  · exact mem_facts.2 (isPartial_comp (mem_facts.1 hF) _ π.injective)
  · exact mem_facts.2 (isPartial_comp (mem_facts.1 hF) _ π.symm.injective)
  · funext i; simp
  · funext i; simp

theorem colourGraphOn_comp (F : Fin L → Perm (Fin N)) (π : Perm (Fin L)) (S : Finset (Fin L)) :
    colourGraphOn (F ∘ π) S = colourGraphOn F (S.map π.toEmbedding) := by
  unfold colourGraphOn
  congr 1
  funext u v
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨π i, mem_map.2 ⟨i, hi, rfl⟩, h⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact ⟨j, hj, h⟩

theorem sum_colourGraphOn_eq (g : SimpleGraph (Fin N) → ℝ) {S T : Finset (Fin L)}
    (h : S.card = T.card) :
    ∑ F ∈ facts N L, g (colourGraphOn F S) = ∑ F ∈ facts N L, g (colourGraphOn F T) := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Finset.equivOfCardEq h
  let π : Perm (Fin L) := e.extendSubtype
  have hπ : S.map π.toEmbedding = T := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact e.extendSubtype_mem x hx
  rw [← hπ, ← sum_facts_perm π (fun F => g (colourGraphOn F S))]
  exact sum_congr rfl fun F _ => by rw [colourGraphOn_comp]

theorem avgF_colourGraphOn (g : SimpleGraph (Fin N) → ℝ) (T : Finset (Fin L)) :
    avgF N L (fun F => g (colourGraphOn F T)) = avgF N L fun F => avgSub T.card F g := by
  unfold avgF avgSub
  congr 1
  rw [← sum_div, sum_comm]
  have hT : T ∈ powersetCard T.card (univ : Finset (Fin L)) :=
    mem_powersetCard.2 ⟨subset_univ _, rfl⟩
  have : ∀ S ∈ powersetCard T.card (univ : Finset (Fin L)),
      ∑ F ∈ facts N L, g (colourGraphOn F S) = ∑ F ∈ facts N L, g (colourGraphOn F T) :=
    fun S hS => sum_colourGraphOn_eq g (mem_powersetCard.1 hS).2
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (card_pos.2 ⟨_, hT⟩).ne'

/-- The remaining graph after `i` colours of a factorization is the union of the other colours. -/
theorem rem_pre_eq (h : L = N - 1) {F : Fin L → Perm (Fin N)} (hF : IsPartial F) (i : ℕ)
    (hi : i ≤ L) :
    rem (fun t : Fin i => F (Fin.castLE hi t)) =
      colourGraphOn F (univ.filter fun t : Fin L => i ≤ t.val) := by
  have hpre : IsPartial fun t : Fin i => F (Fin.castLE hi t) :=
    isPartial_comp hF _ (Fin.castLE_injective hi)
  ext u v
  rw [rem_adj hpre, colourGraphOn_adj hF]
  constructor
  · rintro ⟨huv, hn⟩
    subst h
    obtain ⟨t, ht⟩ := (((isOneFactorization_iff F).2 hF).2 u v huv).exists
    refine ⟨t, mem_filter.2 ⟨mem_univ _, ?_⟩, ht⟩
    by_contra hc
    exact hn ⟨t.val, by omega⟩ ht
  · rintro ⟨t, ht, htu⟩
    refine ⟨?_, fun s hs => ?_⟩
    · rintro rfl
      exact (hF.1 t).1 u htu
    · have hne : Fin.castLE hi s ≠ t := by
        refine Fin.ne_of_val_ne ?_
        have := (mem_filter.1 ht).2
        have := s.isLt
        simp only [Fin.val_castLE]
        omega
      exact hF.2 hne u (hs.trans htu.symm)

theorem card_filter_le_val (L i : ℕ) :
    (univ.filter fun t : Fin L => i ≤ t.val).card = L - i := by
  have h : (univ.filter fun t : Fin L => i ≤ t.val).map Fin.valEmbedding = Ico i L := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, t.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico]

/-- `E_* g(G_{d-i}) = E_F E_{|S| = d-i} g(H_S)`. -/
theorem Epre_rem_eq (h : k + m = N - 1) (g : SimpleGraph (Fin N) → ℝ) (i : Fin k) :
    Epre N k (fun σ => g (rem (pre σ i))) =
      avgF N (k + m) fun F => avgSub (k + m - i) F g := by
  rw [Epre_eq_avgF h, ← card_filter_le_val (k + m) i, ← avgF_colourGraphOn]
  unfold avgF
  congr 1
  refine sum_congr rfl fun F hF => ?_
  have hi : i.val ≤ k + m := by have := i.isLt; omega
  have e : pre (F ∘ Fin.castAdd m) i = fun t : Fin i => F (Fin.castLE hi t) := by
    funext t
    exact congrArg F (Fin.ext (by simp))
  dsimp only
  rw [e, rem_pre_eq h (mem_facts.1 hF) i.val hi]

end

end OneFactorizations
