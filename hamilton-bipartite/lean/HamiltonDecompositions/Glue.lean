module

public import HamiltonDecompositions.Walecki

/-!
# The exact identities of the argument, proved

* `card_facts_top`: the Hamilton decompositions are the `n`-tuples of disjoint Hamilton cycles;
* `numHamiltonDecompositions_pos`: there is always one (Walecki);
* `sum_pStar`, `sum_qW_le`, `Kent_nonneg`: `U` is a probability, `Q` a subprobability, `H ≥ 0`;
* `zbar_pos`: no division by zero hides in `P_{2j}`;
* `entropy_identity`: `H + log (HD / P_{2n}) = E_U log f_b(G_b) + ∑_{j>b} E_U log (Z(G_j)/z_{2j})`;
* the exchangeability of the colours, `Epre_rem_eq`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset
open OneFactorizations (regs Emu Ymat Word)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj le_rem_iff
  unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn pre_snoc_castSucc
  pre_snoc_last)
open scoped Classical

noncomputable section

variable {N n k m L : ℕ}

theorem mem_facts {F : Fin L → SimpleGraph (Fin N)} : F ∈ facts N L ↔ IsPartial F := by simp [facts]

/-- A Hamilton decomposition of `K_{2n+1}` is a family of `n` disjoint Hamilton cycles. -/
theorem IsPartial.two {F : Fin k → SimpleGraph (Fin N)} (hF : IsPartial F) : TwoFactorizations.IsPartial F :=
  ⟨fun i => (mem_filter.1 (hF.1 i)).1, hF.2⟩

theorem hams_sub : hams N ⊆ regs N 2 := filter_subset _ _

theorem facts_sub : facts N L ⊆ TwoFactorizations.facts N L := fun _ hF =>
  TwoFactorizations.mem_facts.2 (mem_facts.1 hF).two

theorem isHamiltonCycle_iff {F : SimpleGraph (Fin N)} : IsHamiltonCycle F ↔ F ∈ hams N := by
  rw [hams, mem_filter, ← TwoFactorizations.isTwoFactor_iff, and_comm]; rfl

theorem isHamiltonDecomposition_iff_partial {F : Fin n → SimpleGraph (Fin (2 * n + 1))} :
    IsHamiltonDecomposition F ↔ IsPartial F := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => isHamiltonCycle_iff.1 (h1 i), fun i j hij => SimpleGraph.disjoint_left.2 ?_⟩
    intro u v hi hj
    exact hij ((h2 u v hi.ne).unique hi hj)
  · intro h
    refine ⟨fun i => isHamiltonCycle_iff.2 (h.1 i), fun u v huv => ?_⟩
    have : (union F).Adj u v := by rw [union_eq_top h.two]; exact huv
    obtain ⟨i, hi⟩ := (union_adj F u v).1 this
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hij
    exact SimpleGraph.disjoint_left.1 (h.2 hij) u v hj hi

theorem card_facts_top (n : ℕ) : (facts (2 * n + 1) n).card = numHamiltonDecompositions n := by
  unfold numHamiltonDecompositions
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext F
  simp [facts, isHamiltonDecomposition_iff_partial]

theorem numHamiltonDecompositions_pos (n : ℕ) : 0 < numHamiltonDecompositions n := by
  rw [← card_facts_top]
  exact card_pos.2 ⟨_, mem_facts.2 (wal_isPartial n)⟩

theorem facts_nonempty (n : ℕ) : (facts (2 * n + 1) n).Nonempty := ⟨_, mem_facts.2 (wal_isPartial n)⟩

/-! ## Prefixes -/

theorem isPartial_comp {F : Fin k → SimpleGraph (Fin N)} (hF : IsPartial F) (f : Fin m → Fin k)
    (hf : Function.Injective f) : IsPartial (F ∘ f) :=
  ⟨fun i => hF.1 (f i), fun _ _ hij => hF.2 (hf.ne hij)⟩

theorem isPartial_pre {σ : Fin k → SimpleGraph (Fin N)} (hσ : IsPartial σ) (i : Fin k) :
    IsPartial (pre σ i) :=
  isPartial_comp hσ (Fin.castLE i.isLt.le) (Fin.castLE_injective _)

theorem Z_pos_of_le {G F : SimpleGraph (Fin N)} (hF : F ∈ hams N) (h : F ≤ G) : 0 < Z G :=
  card_pos.2 ⟨F, mem_filter.2 ⟨hF, h⟩⟩

theorem Z_pre_pos {σ : Fin k → SimpleGraph (Fin N)} (hσ : IsPartial σ) (i : Fin k) :
    0 < Z (rem (pre σ i)) := by
  refine Z_pos_of_le (hσ.1 i) (le_rem_iff.2 fun t => ?_)
  exact hσ.2 (i := Fin.castLE i.isLt.le t) (j := i) (Fin.ne_of_val_ne t.isLt.ne)

theorem Z_unionOn_pos {F : Fin k → SimpleGraph (Fin N)} (hF : IsPartial F) {S : Finset (Fin k)}
    (hS : S.Nonempty) : 0 < Z (unionOn F S) := by
  obtain ⟨t, ht⟩ := hS
  exact Z_pos_of_le (hF.1 t) (le_unionOn F ht)

/-! ## Completions of a prefix -/

theorem isPartial_append {σ : Fin k → SimpleGraph (Fin N)} {τ : Fin m → SimpleGraph (Fin N)} :
    IsPartial (Fin.append σ τ) ↔
      IsPartial σ ∧ IsPartial τ ∧ ∀ i t, Disjoint (σ i) (τ t) := by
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
def compl (σ : Fin k → SimpleGraph (Fin N)) (m : ℕ) : Finset (Fin m → SimpleGraph (Fin N)) :=
  univ.filter fun τ => IsPartial (Fin.append σ τ)

/-- `HD` of the remaining graph counts the completions of the prefix. -/
theorem Col_rem {σ : Fin k → SimpleGraph (Fin (2 * n + 1))} (hσ : IsPartial σ) (h : k + m = n) :
    Col m (rem σ) = (compl σ m).card := by
  unfold Col compl
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, isPartial_append]
  constructor
  · rintro ⟨hτ, hc⟩
    refine ⟨hσ, hτ, fun i t => ?_⟩
    have : τ t ≤ rem σ := by rw [← hc]; exact le_unionOn τ (mem_univ t)
    exact le_rem_iff.1 this i
  · rintro ⟨_, hτ, hd⟩
    refine ⟨hτ, ?_⟩
    have happ : IsPartial (Fin.append σ τ) := isPartial_append.2 ⟨hσ, hτ, hd⟩
    have key : ∀ (M : ℕ) (_ : M = n) (G : Fin M → SimpleGraph (Fin (2 * n + 1))), IsPartial G →
        union G = ⊤ := by
      intro M hM G hG
      subst hM
      exact union_eq_top hG.two
    have htop := key (k + m) h _ happ
    ext u v
    rw [rem_adj, union_adj]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨ht.ne, fun i hi => SimpleGraph.disjoint_left.1 (hd i t) u v hi ht⟩
    · rintro ⟨huv, hn⟩
      have hadj : (union (Fin.append σ τ)).Adj u v := by rw [htop]; exact huv
      obtain ⟨i, hi⟩ := (union_adj _ _ _).1 hadj
      induction i using Fin.addCases with
      | left i => exact absurd (by simpa using hi) (hn i)
      | right t => exact ⟨t, by simpa using hi⟩

theorem sum_compl (g : (Fin (k + m) → SimpleGraph (Fin N)) → ℝ) :
    ∑ σ : Fin k → SimpleGraph (Fin N), ∑ τ ∈ compl σ m, g (Fin.append σ τ)
      = ∑ F ∈ facts N (k + m), g F := by
  simp only [compl, facts, sum_filter]
  rw [← (Fin.appendEquiv k m).sum_comp (fun F => if IsPartial F then g F else 0),
    Fintype.sum_prod_type]
  rfl

theorem pStar_eq {σ : Fin k → SimpleGraph (Fin (2 * n + 1))} (h : k + m = n) :
    pStar σ = ((compl σ m).card : ℝ) / (facts (2 * n + 1) n).card := by
  unfold pStar
  split
  · rename_i hσ
    have : n - k = m := by omega
    rw [this, Col_rem hσ h]
  · rename_i hσ
    have : compl σ m = ∅ := by
      refine filter_eq_empty_iff.2 fun τ _ hτ => hσ (isPartial_append.1 hτ).1
    simp [this]

theorem pStar_nonneg (σ : Fin k → SimpleGraph (Fin (2 * n + 1))) : 0 ≤ pStar σ := by
  unfold pStar; split
  · positivity
  · exact le_rfl

/-- The expectation of a function of the prefix is an average over complete factorizations. -/
theorem Epre_eq_avgF (h : k + m = n) (g : (Fin k → SimpleGraph (Fin (2 * n + 1))) → ℝ) :
    Epre n k g = avgF (2 * n + 1) (k + m) fun F => g (F ∘ Fin.castAdd m) := by
  unfold Epre avgF
  have e : (facts (2 * n + 1) (k + m)).card = (facts (2 * n + 1) n).card := by rw [h]
  rw [e, ← sum_compl (k := k) (m := m) (N := 2 * n + 1), sum_div]
  refine sum_congr rfl fun σ _ => ?_
  have : ∀ τ : Fin m → SimpleGraph (Fin (2 * n + 1)), Fin.append σ τ ∘ Fin.castAdd m = σ :=
    fun τ => funext fun i => by simp
  simp only [this, sum_const, nsmul_eq_mul]
  rw [pStar_eq h]; ring

theorem avgF_const (h : (facts N L).Nonempty) (c : ℝ) : avgF N L (fun _ => c) = c := by
  unfold avgF
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast h.card_pos.ne'

theorem sum_pStar (h : k + m = n) :
    ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), pStar σ = 1 := by
  have h1 := Epre_eq_avgF h (fun _ => (1 : ℝ))
  rw [h, avgF_const (facts_nonempty n)] at h1
  simpa [Epre] using h1

/-! ## `Q` is a subprobability and `H ≥ 0` -/

theorem qW_nonneg (σ : Fin k → SimpleGraph (Fin N)) : 0 ≤ qW σ := by
  unfold qW; split
  · exact prod_nonneg fun _ _ => by positivity
  · exact le_rfl

theorem isPartial_snoc {σ : Fin k → SimpleGraph (Fin N)} {x : SimpleGraph (Fin N)} :
    IsPartial (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) ↔
      IsPartial σ ∧ x ∈ hams N ∧ ∀ i, Disjoint (σ i) x := by
  have h : Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x = Fin.append σ fun _ : Fin 1 => x := by
    rw [Fin.append_right_eq_snoc]
  rw [h, isPartial_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.1 0, fun i => h3 i 0⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨fun _ => h2, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, fun i _ => h3 i⟩

theorem qW_eq {σ : Fin k → SimpleGraph (Fin N)} (h : IsPartial σ) :
    qW σ = ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ)⁻¹ := if_pos h

theorem qW_eq_zero {σ : Fin k → SimpleGraph (Fin N)} (h : ¬IsPartial σ) : qW σ = 0 := if_neg h

theorem isPartial_snoc_iff_mem (σ : Fin k → SimpleGraph (Fin N)) (x : SimpleGraph (Fin N)) :
    IsPartial (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) ↔
      IsPartial σ ∧ x ∈ (hams N).filter (fun s => s ≤ rem σ) := by
  refine isPartial_snoc.trans (and_congr_right fun _ => ?_)
  rw [mem_filter, le_rem_iff]

theorem qW_snoc (σ : Fin k → SimpleGraph (Fin N)) (x : SimpleGraph (Fin N)) :
    qW (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) =
      qW σ * (if x ∈ (hams N).filter (fun s => s ≤ rem σ)
        then (Z (rem σ) : ℝ)⁻¹ else 0) := by
  have hiff := isPartial_snoc_iff_mem σ x
  by_cases hσ : IsPartial σ
  · by_cases hx : x ∈ (hams N).filter (fun s => s ≤ rem σ)
    · have h1 := qW_eq (hiff.2 ⟨hσ, hx⟩)
      have h2 : ∏ i : Fin (k + 1), (Z (rem (pre (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) i)) : ℝ)⁻¹ =
          (∏ i : Fin k, (Z (rem (pre σ i)) : ℝ)⁻¹) * (Z (rem σ) : ℝ)⁻¹ := by
        refine (Fin.prod_univ_castSucc _).trans ?_
        refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
        · exact congrArg (fun τ : Fin i → SimpleGraph (Fin N) => (Z (rem τ) : ℝ)⁻¹)
            (pre_snoc_castSucc σ x i)
        · exact congrArg (fun τ : Fin k → SimpleGraph (Fin N) => (Z (rem τ) : ℝ)⁻¹)
            (pre_snoc_last σ x)
      have h3 : (if x ∈ (hams N).filter (fun s => s ≤ rem σ) then (Z (rem σ) : ℝ)⁻¹ else 0) =
        (Z (rem σ) : ℝ)⁻¹ := if_pos hx
      exact h1.trans (h2.trans (by rw [h3, qW_eq hσ]))
    · rw [qW_eq_zero fun h => hx (hiff.1 h).2, if_neg hx, mul_zero]
  · rw [qW_eq_zero fun h => hσ (hiff.1 h).1, qW_eq_zero hσ, zero_mul]

theorem sum_qW_le : ∀ k : ℕ, ∑ σ : Fin k → SimpleGraph (Fin N), qW σ ≤ 1 := by
  intro k
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    unfold qW
    split <;> simp
  | succ k ih =>
    rw [← (Fin.snocEquiv fun _ => SimpleGraph (Fin N)).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine le_trans (sum_le_sum fun σ _ => ?_) ih
    change (∑ x, qW (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x)) ≤ qW σ
    simp only [qW_snoc]
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_right (qW_nonneg σ) ?_
    exact mul_inv_le_one

theorem qW_pos {σ : Fin k → SimpleGraph (Fin N)} (hσ : IsPartial σ) : 0 < qW σ := by
  unfold qW
  rw [ite_cond_eq_true _ _ (eq_true hσ)]
  refine prod_pos fun i _ => inv_pos.2 ?_
  exact_mod_cast Z_pre_pos hσ i

theorem isPartial_of_pStar_pos {σ : Fin k → SimpleGraph (Fin (2 * n + 1))} (h : 0 < pStar σ) :
    IsPartial σ := by
  by_contra hc
  simp [pStar, hc] at h

/-- The relative entropy is nonnegative. -/
theorem Kent_nonneg (h : k ≤ n) : 0 ≤ Kent n k := by
  have h1 : ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), (pStar σ - qW σ) ≤ Kent n k := by
    refine sum_le_sum fun σ _ => ?_
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    · have hq := qW_pos (isPartial_of_pStar_pos hp)
      have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have e : Real.log (pStar σ / qW σ) = -Real.log (qW σ / pStar σ) := by
        rw [← Real.log_inv, inv_div]
      rw [e]
      have : pStar σ * (qW σ / pStar σ - 1) = qW σ - pStar σ := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
    · rw [← hp]; simpa using qW_nonneg σ
  rw [sum_sub_distrib, sum_pStar (Nat.add_sub_cancel' h)] at h1
  have h2 := sum_qW_le (N := 2 * n + 1) k
  linarith

/-! ## Positivity of `z_{2j}` -/

theorem Z_regs_pos {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∃ G ∈ regs (2 * n + 1) (2 * j), 0 < Z G := by
  let σ : Fin j → SimpleGraph (Fin (2 * n + 1)) := wal n ∘ Fin.castLE hjn
  have hσ : IsPartial σ := isPartial_comp (wal_isPartial n) _ (Fin.castLE_injective hjn)
  exact ⟨union σ, union_mem_regs hσ.two, Z_unionOn_pos hσ ⟨⟨0, hj⟩, mem_univ _⟩⟩

/-- There are `2j`-regular graphs on `2n+1` vertices for all `j ≤ n`. -/
theorem regs_nonempty {j : ℕ} (hjn : j ≤ n) : (regs (2 * n + 1) (2 * j)).Nonempty :=
  ⟨_, union_mem_regs (isPartial_comp (wal_isPartial n) _ (Fin.castLE_injective hjn)).two⟩

theorem zbar_pos {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : 0 < zbar (2 * n + 1) j := by
  obtain ⟨G, hG, hZ⟩ := Z_regs_pos hj hjn
  unfold zbar Emu
  refine div_pos ?_ (by exact_mod_cast card_pos.2 ⟨_, hG⟩)
  refine sum_pos' (fun _ _ => by positivity) ⟨_, hG, ?_⟩
  exact_mod_cast hZ

theorem Pz_pos {j : ℕ} (hjn : j ≤ n) : 0 < Pz (2 * n + 1) j :=
  prod_pos fun i hi => by
    rw [mem_Icc] at hi
    exact zbar_pos hi.1 (hi.2.trans hjn)

/-! ## The entropy identity -/

theorem entropy_identity {b : ℕ} (h : k + b = n) :
    Kent n k + Real.log (numHamiltonDecompositions n / Pz (2 * n + 1) n) =
      Epre n k (fun σ => Real.log (ff (2 * n + 1) b (rem σ))) +
      ∑ i : Fin k, Epre n k
        (fun σ => Real.log (Z (rem (pre σ i)) / zbar (2 * n + 1) (n - i))) := by
  have hcol : (0 : ℝ) < numHamiltonDecompositions n := by exact_mod_cast numHamiltonDecompositions_pos n
  have hPd : 0 < Pz (2 * n + 1) n := Pz_pos le_rfl
  have hPb : 0 < Pz (2 * n + 1) b := Pz_pos (by omega)
  have hz : ∀ i : Fin k, 0 < zbar (2 * n + 1) (n - i) := fun i =>
    zbar_pos (by have := i.isLt; omega) (by omega)
  have hsplit : Pz (2 * n + 1) n = Pz (2 * n + 1) b * ∏ i : Fin k, zbar (2 * n + 1) (n - i) := by
    have e : ∀ M, M = b + k → Pz (2 * n + 1) M = Pz (2 * n + 1) b * ∏ i : Fin k, zbar (2 * n + 1) (M - i) := by
      rintro M rfl
      exact OneFactorizations.prod_Icc_split (fun i => zbar (2 * n + 1) i) b k
    exact e n (by omega)
  have hsum := sum_pStar h
  unfold Kent Epre
  rw [sum_comm, ← sum_add_distrib]
  set c := Real.log (numHamiltonDecompositions n / Pz (2 * n + 1) n) with hc
  have : c = ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), pStar σ * c := by
    rw [← sum_mul, hsum, one_mul]
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rcases (pStar_nonneg σ).lt_or_eq with hp | hp
  swap
  · simp [← hp]
  rw [← mul_sum, ← mul_add, ← mul_add]
  congr 1
  have hσ := isPartial_of_pStar_pos hp
  have hq := qW_pos hσ
  have hm : n - k = b := by omega
  have hpS : pStar σ = (Col b (rem σ) : ℝ) / numHamiltonDecompositions n := by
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
  have hzsum : ∑ i : Fin k, Real.log (Z (rem (pre σ i)) / zbar (2 * n + 1) (n - i)) =
      (∑ i : Fin k, Real.log (Z (rem (pre σ i)))) -
        ∑ i : Fin k, Real.log (zbar (2 * n + 1) (n - i)) := by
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

theorem sum_facts_perm (π : Equiv.Perm (Fin L)) (g : (Fin L → SimpleGraph (Fin N)) → ℝ) :
    ∑ F ∈ facts N L, g (F ∘ π) = ∑ F ∈ facts N L, g F := by
  refine sum_nbij' (fun F => F ∘ π) (fun F => F ∘ π.symm) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => ?_) (fun F _ => ?_) (fun F _ => rfl)
  · exact mem_facts.2 (isPartial_comp (mem_facts.1 hF) _ π.injective)
  · exact mem_facts.2 (isPartial_comp (mem_facts.1 hF) _ π.symm.injective)
  · funext i; simp
  · funext i; simp

theorem sum_unionOn_eq (g : SimpleGraph (Fin N) → ℝ) {S T : Finset (Fin L)}
    (h : S.card = T.card) :
    ∑ F ∈ facts N L, g (unionOn F S) = ∑ F ∈ facts N L, g (unionOn F T) := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Finset.equivOfCardEq h
  let π : Equiv.Perm (Fin L) := e.extendSubtype
  have hπ : S.map π.toEmbedding = T := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact e.extendSubtype_mem x hx
  rw [← hπ, ← sum_facts_perm π (fun F => g (unionOn F S))]
  exact sum_congr rfl fun F _ => by rw [unionOn_comp]

theorem avgF_unionOn (g : SimpleGraph (Fin N) → ℝ) (T : Finset (Fin L)) :
    avgF N L (fun F => g (unionOn F T)) = avgF N L fun F => avgSub T.card F g := by
  unfold avgF avgSub
  congr 1
  rw [← sum_div, sum_comm]
  have hT : T ∈ powersetCard T.card (univ : Finset (Fin L)) :=
    mem_powersetCard.2 ⟨subset_univ _, rfl⟩
  have : ∀ S ∈ powersetCard T.card (univ : Finset (Fin L)),
      ∑ F ∈ facts N L, g (unionOn F S) = ∑ F ∈ facts N L, g (unionOn F T) :=
    fun S hS => sum_unionOn_eq g (mem_powersetCard.1 hS).2
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast (card_pos.2 ⟨_, hT⟩).ne'

/-- `E_U g(G_{n-i}) = E_F E_{|S| = n-i} g(F_S)`. -/
theorem Epre_rem_eq (h : k + m = n) (g : SimpleGraph (Fin (2 * n + 1)) → ℝ) (i : Fin k) :
    Epre n k (fun σ => g (rem (pre σ i))) =
      avgF (2 * n + 1) (k + m) fun F => avgSub (k + m - i) F g := by
  rw [Epre_eq_avgF h, ← OneFactorizations.card_filter_le_val (k + m) i, ← avgF_unionOn]
  unfold avgF
  congr 1
  refine sum_congr rfl fun F hF => ?_
  have hi : i.val ≤ k + m := by have := i.isLt; omega
  have e : pre (F ∘ Fin.castAdd m) i = fun t : Fin i => F (Fin.castLE hi t) := by
    funext t
    exact congrArg F (Fin.ext (by simp))
  dsimp only
  rw [e, rem_pre_eq h (mem_facts.1 hF).two i.val hi]

end

end HamiltonDecompositions
