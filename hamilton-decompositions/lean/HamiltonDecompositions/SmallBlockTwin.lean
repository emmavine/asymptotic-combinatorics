module

public import HamiltonDecompositions.AcyclicCells
public import HamiltonDecompositions.Glue
public import TwoFactorizations.SmallBlockTypical

/-!
# The small block: pairs of decompositions and the configuration model

* `card_twinH_le`: `∑_G HD(G)² ≤ ∑_A (∏ a!)⁻¹ #{τ good, all the rows and all the columns are Hamilton cycles}`;
* `cellPr_and`, `cellPr_forall`: events which depend on disjoint sets of cells are independent;
* `cellPr_col`: the columns of `A` are the rows of the transposed profile.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem Om mem_Om)
open TwoFactorizations (union mem_regs union_mem_regs union_adj profiles degMats Atypical cellM gaussW)
open TwoFactorizations.Cell (halfs mem_halfs NoDbl Two Fl mem_Fl Fl_eq Fl_Fl twin mem_twin cellG prof prof_mem LabT LabT_sub LabT_inj
  card_LabT facA facA_pos cellsH cellsH_prof GoodM mem_LabT MatH gaussW_eq)
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-! ## Pairs of Hamilton decompositions of the same graph -/

/-- Pairs of tuples of `k` disjoint Hamilton cycles with the same union. -/
def twinH (N k : ℕ) : Finset ((Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))) :=
  Fl (facts N k ×ˢ facts N k) fun p => union p.1 = union p.2

theorem mem_twinH {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} :
    p ∈ twinH N k ↔ (IsPartial p.1 ∧ IsPartial p.2) ∧ union p.1 = union p.2 := by
  unfold twinH
  rw [mem_Fl, mem_product, mem_facts, mem_facts]

theorem twinH_sub {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twinH N k) :
    p ∈ twin N k := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_twinH.1 hp
  exact mem_twin.2 ⟨⟨h1.two, h2.two⟩, h3⟩

theorem col_eq_fiber (G : SimpleGraph (Fin N)) : Col k G = (Fl (facts N k) fun F => union F = G).card := by
  unfold Col facts
  rw [Fl_eq, Fl_eq, Fl_Fl]

theorem sum_col : ∑ G ∈ regs N (2 * k), Col k G = (facts N k).card := by
  simp only [col_eq_fiber]
  rw [card_eq_sum_card_fiberwise (f := union) (t := regs N (2 * k)) fun F hF => union_mem_regs (mem_facts.1 hF).two]
  exact sum_congr rfl fun G _ => by rw [Fl_eq]

theorem sum_col_sq : ∑ G ∈ regs N (2 * k), Col k G ^ 2 = (twinH N k).card := by
  have h : (twinH N k).card = ∑ G ∈ regs N (2 * k), ((twinH N k).filter fun p => union p.1 = G).card := by
    refine card_eq_sum_card_fiberwise fun p hp => ?_
    exact union_mem_regs (mem_twinH.1 hp).1.1.two
  rw [h]
  refine sum_congr rfl fun G _ => ?_
  have : (twinH N k).filter (fun p => union p.1 = G)
      = (Fl (facts N k) fun F => union F = G) ×ˢ Fl (facts N k) fun F => union F = G := by
    ext ⟨F, F'⟩
    rw [mem_filter, mem_product, mem_Fl, mem_Fl]
    unfold twinH
    rw [mem_Fl, mem_product]
    dsimp only
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  rw [this, card_product, col_eq_fiber, sq]

/-- The graph of the cells of `T`, for the labelled matchings of a pair. -/
theorem projG_LabT {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))}
    {τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)} (hτ : τ ∈ LabT p) (T : Finset (Fin k ×ₗ Fin k)) (u v : Fin N) :
    (projG T τ).Adj u v ↔ ∃ c ∈ T, (cellG p (ofLex c).1 (ofLex c).2).Adj u v := by
  have hc := fun c => mem_Fl.1 (mem_LabT hτ c)
  have one : ∀ c u v, u ≠ v → (∃ ε, (τ c (u, ε)).1 = v) → (cellG p (ofLex c).1 (ofLex c).2).Adj u v := by
    rintro c u v huv ⟨ε, e⟩
    have hx : (u, ε) ∈ halfs (TwoFactorizations.Cell.dgr (cellG p (ofLex c).1 (ofLex c).2)) := by
      by_contra hx
      have := LH.eq_of_notMem (hc c).1 hx
      rw [this] at e
      exact huv e
    have := (hc c).2.1 _ hx
    rwa [e] at this
  unfold projG
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, ⟨c, hcT, h⟩ | ⟨c, hcT, h⟩⟩
    · exact ⟨c, hcT, one c u v huv h⟩
    · exact ⟨c, hcT, (one c v u huv.symm h).symm⟩
  · rintro ⟨c, hcT, h⟩
    refine ⟨h.ne, Or.inl ⟨c, hcT, ?_⟩⟩
    obtain ⟨x, _, rfl, rfl⟩ := (hc c).2.2.2 u v h
    exact ⟨x.2, rfl⟩

theorem LabT_ham {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twinH N k)
    {τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)} (hτ : τ ∈ LabT p) : ERow τ ∧ ECol τ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_twinH.1 hp
  constructor
  · intro i
    have : projG (univ.filter fun c => (ofLex c).1 = i) τ = p.1 i := by
      ext u v
      rw [projG_LabT hτ]
      constructor
      · rintro ⟨c, hc, h⟩
        rw [← (mem_filter.1 hc).2]; exact h.1
      · intro h
        have : (union p.2).Adj u v := h3 ▸ (union_adj p.1 u v).2 ⟨i, h⟩
        obtain ⟨j, hj⟩ := (union_adj p.2 u v).1 this
        exact ⟨toLex (i, j), mem_filter.2 ⟨mem_univ _, rfl⟩, h, hj⟩
    unfold RowHC
    rw [this]; exact h1.1 i
  · intro j
    have : projG (univ.filter fun c => (ofLex c).2 = j) τ = p.2 j := by
      ext u v
      rw [projG_LabT hτ]
      constructor
      · rintro ⟨c, hc, h⟩
        rw [← (mem_filter.1 hc).2]; exact h.2
      · intro h
        have : (union p.1).Adj u v := h3 ▸ (union_adj p.2 u v).2 ⟨j, h⟩
        obtain ⟨i, hi⟩ := (union_adj p.1 u v).1 this
        exact ⟨toLex (i, j), mem_filter.2 ⟨mem_univ _, rfl⟩, hi, h⟩
    unfold ColHC
    rw [this]; exact h2.1 j

/-- The good matchings whose rows and columns are Hamilton cycles. -/
def GoodH (A : Fin N → Fin k → Fin k → Fin 3) : Finset (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) :=
  (GoodM A).filter fun τ => ERow τ ∧ ECol τ

/-- **The second moment and the matchings of half-edges.** -/
theorem card_twinH_le (N k : ℕ) :
    ((twinH N k).card : ℝ) ≤ ∑ A ∈ profiles N k, ((facA A : ℕ) : ℝ)⁻¹ * (GoodH A).card := by
  have h : (twinH N k).card = ∑ A ∈ profiles N k, ((twinH N k).filter fun p => prof p = A).card :=
    card_eq_sum_card_fiberwise fun p hp => prof_mem (twinH_sub hp)
  rw [h, Nat.cast_sum]
  refine sum_le_sum fun A _ => ?_
  have hpos : (0 : ℝ) < facA A := by exact_mod_cast facA_pos A
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  have key : ((twinH N k).filter fun p => prof p = A).card * facA A ≤ (GoodH A).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (g := fun p => (LabT p).card) fun p hp => ?_) ?_
    · obtain ⟨hp', rfl⟩ := mem_filter.1 hp
      exact card_LabT (twinH_sub hp')
    rw [← card_biUnion]
    · refine card_le_card fun τ hτ => ?_
      obtain ⟨p, hp, h⟩ := mem_biUnion.1 hτ
      obtain ⟨hp', rfl⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨LabT_sub (twinH_sub hp') h, LabT_ham hp' h⟩
    · intro p hp q hq hne
      obtain ⟨hp, e⟩ := mem_filter.1 hp
      obtain ⟨hq, e'⟩ := mem_filter.1 hq
      exact Finset.disjoint_left.2 fun τ h h' =>
        hne (LabT_inj (twinH_sub hp) (twinH_sub hq) (e.trans e'.symm) h h')
  exact_mod_cast key

/-! ## Independence -/

variable {A : Fin N → Fin k → Fin k → Fin 3}

theorem cellPr_nonneg (A : Fin N → Fin k → Fin k → Fin 3) (P : (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop) :
    0 ≤ cellPr A P := by unfold cellPr; positivity

theorem cellPr_mono {P Q : (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop} (h : ∀ τ ∈ Om (cellsH A), P τ → Q τ) :
    cellPr A P ≤ cellPr A Q := by
  unfold cellPr
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun τ hτ => mem_Fl.2 ⟨(mem_Fl.1 hτ).1, h τ (mem_Fl.1 hτ).1 (mem_Fl.1 hτ).2⟩

/-- The event `P` depends only on the cells of `T`. -/
def DepOn (T : Finset (Fin k ×ₗ Fin k)) (P : (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop) : Prop :=
  ∀ σ τ, (∀ c ∈ T, σ c = τ c) → (P σ ↔ P τ)

/-- `σ` on `T`, `τ` elsewhere. -/
def mix (T : Finset (Fin k ×ₗ Fin k)) (σ τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) :
    Fin k ×ₗ Fin k → Perm (Fin N × Fin 2) := fun c => if c ∈ T then σ c else τ c

theorem mix_mix (T : Finset (Fin k ×ₗ Fin k)) (σ τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) :
    mix T (mix T σ τ) (mix T τ σ) = σ := by
  funext c; unfold mix; by_cases h : c ∈ T <;> simp [h]

theorem mix_mem {T : Finset (Fin k ×ₗ Fin k)} {σ τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)} (h1 : σ ∈ Om (cellsH A))
    (h2 : τ ∈ Om (cellsH A)) : mix T σ τ ∈ Om (cellsH A) := by
  rw [mem_Om] at h1 h2 ⊢
  intro c; unfold mix; split
  exacts [h1 c, h2 c]

/-- **Two events on disjoint sets of cells are independent.** -/
theorem cellPr_and {T U : Finset (Fin k ×ₗ Fin k)} (hTU : Disjoint T U)
    {P Q : (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop} (hP : DepOn T P) (hQ : DepOn U Q) :
    cellPr A (fun τ => P τ ∧ Q τ) = cellPr A P * cellPr A Q := by
  set Ω := Om (cellsH A) with hΩ
  have key : (Fl Ω fun τ => P τ ∧ Q τ).card * Ω.card = (Fl Ω P).card * (Fl Ω Q).card := by
    rw [← card_product, ← card_product]
    have p1 : ∀ σ τ, P (mix T σ τ) ↔ P σ := fun σ τ => hP _ _ fun c hc => by unfold mix; rw [if_pos hc]
    have q1 : ∀ σ τ, Q (mix T σ τ) ↔ Q τ := fun σ τ => hQ _ _ fun c hc => by
      unfold mix; rw [if_neg (Finset.disjoint_right.1 hTU hc)]
    refine card_bij' (fun x _ => (mix T x.1 x.2, mix T x.2 x.1)) (fun x _ => (mix T x.1 x.2, mix T x.2 x.1))
      (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_) (fun x _ => ?_)
    · obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨h1, hP1, hQ1⟩ := mem_Fl.1 h1
      exact mem_product.2 ⟨mem_Fl.2 ⟨mix_mem h1 h2, (p1 _ _).2 hP1⟩, mem_Fl.2 ⟨mix_mem h2 h1, (q1 _ _).2 hQ1⟩⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨h1, hP1⟩ := mem_Fl.1 h1
      obtain ⟨h2, hQ1⟩ := mem_Fl.1 h2
      exact mem_product.2 ⟨mem_Fl.2 ⟨mix_mem h1 h2, (p1 _ _).2 hP1, (q1 _ _).2 hQ1⟩, mix_mem h2 h1⟩
    · exact Prod.ext (mix_mix T _ _) (mix_mix T _ _)
    · exact Prod.ext (mix_mix T _ _) (mix_mix T _ _)
  unfold cellPr
  rw [← hΩ]
  rcases Nat.eq_zero_or_pos Ω.card with h0 | h0
  · rw [h0]; simp
  · have h0' : (0 : ℝ) < Ω.card := by exact_mod_cast h0
    have key' : ((Fl Ω fun τ => P τ ∧ Q τ).card : ℝ) * Ω.card = (Fl Ω P).card * (Fl Ω Q).card := by exact_mod_cast key
    field_simp
    exact key'

theorem cellPr_forall {κ : Type*} [Fintype κ] (hne : (Om (cellsH A)).Nonempty) (T : κ → Finset (Fin k ×ₗ Fin k))
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (P : κ → (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop)
    (hP : ∀ i, DepOn (T i) (P i)) : cellPr A (fun τ => ∀ i, P i τ) = ∏ i, cellPr A (P i) := by
  have key : ∀ I : Finset κ, cellPr A (fun τ => ∀ i ∈ I, P i τ) = ∏ i ∈ I, cellPr A (P i) := by
    intro I
    induction I using Finset.induction with
    | empty =>
      rw [prod_empty]
      unfold cellPr
      have : Fl (Om (cellsH A)) (fun τ => ∀ i ∈ (∅ : Finset κ), P i τ) = Om (cellsH A) := by
        ext τ; rw [mem_Fl]; simp
      rw [this]
      exact div_self (by exact_mod_cast hne.card_pos.ne')
    | insert i I hi ih =>
      rw [prod_insert hi, ← ih, ← cellPr_and (T := T i) (U := I.biUnion T) ?_ (hP i) ?_]
      · congr 1; funext τ; simp
      · rw [Finset.disjoint_biUnion_right]
        exact fun j hj => hT i j fun e => hi (e ▸ hj)
      · intro σ τ h
        refine forall_congr' fun j => forall_congr' fun hj => hP j σ τ fun c hc => h c (mem_biUnion.2 ⟨j, hj, hc⟩)
  have := key univ
  simpa using this

/-! ## The transposed profile -/

/-- The transposed profile. -/
def trA (A : Fin N → Fin k → Fin k → Fin 3) : Fin N → Fin k → Fin k → Fin 3 := fun v i j => A v j i

/-- The transposition of the cells. -/
def swC (c : Fin k ×ₗ Fin k) : Fin k ×ₗ Fin k := toLex ((ofLex c).2, (ofLex c).1)

theorem swC_swC (c : Fin k ×ₗ Fin k) : swC (swC c) = c := rfl

theorem cellsH_tr (A : Fin N → Fin k → Fin k → Fin 3) (c : Fin k ×ₗ Fin k) : cellsH (trA A) c = cellsH A (swC c) := rfl

theorem cellPr_tr {P : (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) → Prop} :
    cellPr (trA A) (fun τ => P fun c => τ (swC c)) = cellPr A P := by
  have h1 : (Om (cellsH (trA A))).card = (Om (cellsH A)).card := by
    refine card_bij' (fun τ _ c => τ (swC c)) (fun τ _ c => τ (swC c)) (fun τ hτ => ?_) (fun τ hτ => ?_)
      (fun τ _ => rfl) (fun τ _ => rfl)
    · rw [mem_Om] at hτ ⊢; exact fun c => hτ (swC c)
    · rw [mem_Om] at hτ ⊢; exact fun c => hτ (swC c)
  have h2 : (Fl (Om (cellsH (trA A))) fun τ => P fun c => τ (swC c)).card = (Fl (Om (cellsH A)) P).card := by
    refine card_bij' (fun τ _ c => τ (swC c)) (fun τ _ c => τ (swC c)) (fun τ hτ => ?_) (fun τ hτ => ?_)
      (fun τ _ => rfl) (fun τ _ => rfl)
    · obtain ⟨hτ, h⟩ := mem_Fl.1 hτ
      rw [mem_Om] at hτ
      exact mem_Fl.2 ⟨mem_Om.2 fun c => hτ (swC c), h⟩
    · obtain ⟨hτ, h⟩ := mem_Fl.1 hτ
      rw [mem_Om] at hτ
      exact mem_Fl.2 ⟨mem_Om.2 fun c => hτ (swC c), h⟩
  unfold cellPr
  rw [h1, h2]

theorem projG_tr (T : Finset (Fin k ×ₗ Fin k)) (τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) :
    projG T (fun c => τ (swC c)) = projG (univ.filter fun c => swC c ∈ T) τ := by
  unfold projG
  congr 1
  funext u v
  refine propext ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩; exact ⟨swC c, mem_filter.2 ⟨mem_univ _, hc⟩, h⟩
  · rintro ⟨c, hc, h⟩; exact ⟨swC c, (mem_filter.1 hc).2, h⟩

theorem cellPr_col (j : Fin k) : cellPr A (ColHC j) = cellPr (trA A) (RowHC j) := by
  rw [← cellPr_tr (A := A)]
  congr 1
  funext τ
  unfold ColHC RowHC
  rw [projG_tr]
  have : (univ.filter fun c : Fin k ×ₗ Fin k => swC c ∈ univ.filter fun c => (ofLex c).2 = j) =
      univ.filter fun c => (ofLex c).1 = j := by
    ext c; simp [swC]
  rw [this]

theorem profiles_tr (h : A ∈ profiles N k) : trA A ∈ profiles N k := by
  unfold profiles at h ⊢
  rw [Fintype.mem_piFinset] at h ⊢
  intro v
  have := (mem_filter.1 (h v)).2
  exact mem_filter.2 ⟨mem_univ _, this.2, this.1⟩

theorem atypical_tr {C : ℝ} (h : ¬Atypical C A) : ¬Atypical C (trA A) := by
  intro h'
  apply h
  rcases h' with ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, i', j, j', h0, h⟩ | ⟨i, i', j, j', h0, h1, h⟩
  · exact Or.inl ⟨j, i, h⟩
  · exact Or.inr (Or.inl ⟨j, i, h⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨j, j', i, i', ?_, h⟩))
    rcases h0 with ⟨a, b⟩ | ⟨a, b⟩
    exacts [Or.inr ⟨b, a⟩, Or.inl ⟨b, a⟩]
  · exact Or.inr (Or.inr (Or.inr ⟨j, j', i, i', h1, h0, h⟩))

end

end HamiltonDecompositions
