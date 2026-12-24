module

public import HamiltonDecompositions.DecFibre

/-!
# One more shared cell

`nU A U` is the number of the pairs `(τ, τ')` with `ZU U τ' τ`. `dec_step`: sharing one more cell `b` divides `nU` by the
probability `p_κ / p_h` that this cell has no cycle, up to a small relative error.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om)
open TwoFactorizations (profiles)
open TwoFactorizations.Cell (cellsH Fl mem_Fl Fl_eq Fl_Fl halfs mem_halfs)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {U : Finset (Ce k)} {τ τ' : Ce k → Perm (Fin N × Fin 2)}
  {b c : Ce k} {σ σ' : Perm (Fin N × Fin 2)}

/-! ## The common points -/

/-- The accidental common points at the cell `b`. -/
def Xc (hA : A ∈ profiles N k) (U : Finset (Ce k)) (b : Ce k) (τ' τ : Ce k → Perm (Fin N × Fin 2)) : ℕ :=
  ((Bc A b).filter fun p => VL (isLine_row hA (ofLex b).1) p ∉ Bc A b ∧
    Mr A (rL b) b τ p = Mr A (cL b) b (mix U τ τ') p).card

/-- The number of the vertices with two half-edges in the cell. -/
def n2 (A : Fin N → Fin k → Fin k → Fin 3) (b : Ce k) : ℕ :=
  (univ.filter fun v => A v (ofLex b).1 (ofLex b).2 = 2).card

theorem Bc_sub_row : Bc A b ⊆ HL A (rL b) := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_Bc.1 hp
  exact mem_HL.2 ⟨h1 ▸ mem_rL.2 rfl, h1 ▸ h2⟩

theorem Bc_sub_col : Bc A b ⊆ HL A (cL b) := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_Bc.1 hp
  exact mem_HL.2 ⟨h1 ▸ mem_cL.2 rfl, h1 ▸ h2⟩

/-- The half-edges of the vertices of degree two. -/
theorem card_two (hA : A ∈ profiles N k) (b : Ce k) :
    ((Bc A b).filter fun p => VL (isLine_row hA (ofLex b).1) p ∈ Bc A b).card = 2 * n2 A b := by
  set V := VL (isLine_row hA (ofLex b).1) with hV
  have hval : ∀ v, A v (ofLex b).1 (ofLex b).2 = 2 ↔ (v, (1 : Fin 2)) ∈ cellsH A b := by
    intro v
    unfold TwoFactorizations.Cell.cellsH
    rw [mem_halfs]
    dsimp only
    constructor
    · intro h; rw [h]; decide
    · intro h
      have h1 : (1 : ℕ) < (A v (ofLex b).1 (ofLex b).2).val := h
      exact Fin.ext (by have := (A v (ofLex b).1 (ofLex b).2).isLt; show _ = 2; omega)
  have h0 : ∀ v, (v, (1 : Fin 2)) ∈ cellsH A b → ∀ ε : Fin 2, (v, ε) ∈ cellsH A b := by
    intro v h ε
    unfold TwoFactorizations.Cell.cellsH at h ⊢
    rw [mem_halfs] at h ⊢
    dsimp only at h ⊢
    have h1 : (1 : ℕ) < (A v (ofLex b).1 (ofLex b).2).val := h
    omega
  have e : ((Bc A b).filter fun p => V p ∈ Bc A b).card =
      ((univ.filter fun v => A v (ofLex b).1 (ofLex b).2 = 2) ×ˢ (univ : Finset (Fin 2))).card := by
    refine card_bij' (fun p _ => p.2) (fun x _ => (b, x)) (fun p hp => ?_) (fun x hx => ?_) (fun p hp => ?_) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨o1, o2, o3⟩ := oh_spec (isLine_row hA (ofLex b).1) (Bc_sub_row h1)
      rw [hV, VL_apply] at h2
      obtain ⟨p1, p2⟩ := mem_Bc.1 h1
      obtain ⟨q1, q2⟩ := mem_Bc.1 h2
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (hval _).2 ?_⟩, mem_univ _⟩
      -- one of the two half-edges is the second one
      have hne : (oh A (rowL (ofLex b).1) p).2.2 ≠ p.2.2 := fun h => o2 (Prod.ext (q1.trans p1.symm) (Prod.ext o3 h))
      by_cases h3 : p.2.2 = 1
      · have : (p.2.1, (1 : Fin 2)) = p.2 := Prod.ext rfl h3.symm
        rw [this]; exact p2
      · have h4 : (oh A (rowL (ofLex b).1) p).2.2 = 1 := by
          have a1 := (oh A (rowL (ofLex b).1) p).2.2.isLt
          have a2 := p.2.2.isLt
          have a3 : p.2.2.val ≠ 1 := fun h => h3 (Fin.ext h)
          have a4 : (oh A (rowL (ofLex b).1) p).2.2.val ≠ p.2.2.val := fun h => hne (Fin.ext h)
          exact Fin.ext (by show _ = 1; omega)
        have : (p.2.1, (1 : Fin 2)) = (oh A (rowL (ofLex b).1) p).2 := Prod.ext o3.symm h4.symm
        rw [this]; exact q2
    · obtain ⟨h1, _⟩ := mem_product.1 hx
      have h2 := (hval _).1 (mem_filter.1 h1).2
      have h3 : ((b, x) : HE N k) ∈ Bc A b := mem_Bc.2 ⟨rfl, h0 _ h2 x.2⟩
      have h4 : ((b, (x.1, x.2 + 1)) : HE N k) ∈ Bc A b := mem_Bc.2 ⟨rfl, h0 _ h2 _⟩
      refine mem_filter.2 ⟨h3, ?_⟩
      rw [hV, VL_apply]
      rcases oh_unique (isLine_row hA (ofLex b).1) (Bc_sub_row h3) (Bc_sub_row h4) rfl with h5 | h5
      · exfalso
        have h6 : x.2 + 1 = x.2 := congrArg (fun q : HE N k => q.2.2) h5
        have : ∀ ε : Fin 2, ε + 1 ≠ ε := by decide
        exact this _ h6
      · rw [← h5]; exact h4
    · exact Prod.ext (mem_Bc.1 (mem_filter.1 hp).1).1.symm rfl
  rw [e, card_product, card_univ, Fintype.card_fin, mul_comm]; rfl

/-- **The common points of the two matchings.** -/
theorem common_eq (hA : A ∈ profiles N k)
    (h₁ : PM (VL (isLine_row hA (ofLex b).1)) (TL ((rL b).erase b) τ) (Bc A b) (Mr A (rL b) b τ))
    (h₂ : PM (VL (isLine_col hA (ofLex b).2)) (TL ((cL b).erase b) (mix U τ τ')) (Bc A b) (Mr A (cL b) b (mix U τ τ'))) :
    ((Bc A b).filter fun p => Mr A (rL b) b τ p = Mr A (cL b) b (mix U τ τ') p).card = 2 * n2 A b + Xc hA U b τ' τ := by
  rw [← card_two hA b]
  unfold Xc
  rw [← card_union_of_disjoint]
  · refine congrArg card (ext fun p => ?_)
    rw [mem_union, mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : VL (isLine_row hA (ofLex b).1) p ∈ Bc A b
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩)
      · refine ⟨h1, ?_⟩
        have hrow : Mr A (rL b) b τ p = VL (isLine_row hA (ofLex b).1) p := by
          rcases h₁ p h1 with ⟨_, h3⟩ | ⟨h3, _⟩
          exacts [h3, absurd h2 h3]
        -- the other half-edge of the vertex is the same in the column
        have hsame : VL (isLine_row hA (ofLex b).1) p = VL (isLine_col hA (ofLex b).2) p := by
          rw [VL_apply, VL_apply]
          rw [VL_apply] at h2
          obtain ⟨_, o2, o3⟩ := oh_spec (isLine_row hA (ofLex b).1) (Bc_sub_row h1)
          rcases oh_unique (isLine_col hA (ofLex b).2) (Bc_sub_col h1) (Bc_sub_col h2) o3 with h5 | h5
          exacts [absurd h5 o2, h5]
        rcases h₂ p h1 with ⟨_, h3⟩ | ⟨h3, _⟩
        · rw [hrow, h3, hsame]
        · rw [← hsame] at h3; exact absurd h2 h3
      · exact ⟨h1, h2⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2

/-! ## The two counts of the fibre -/

theorem Mr_upd {L : Finset (Ce k)} : Mr A L b (Function.update τ b σ) = Mr A L b τ :=
  Mr_congr fun c hc => Function.update_of_ne (mem_erase.1 hc).1 _ _

theorem Xc_upd (hA : A ∈ profiles N k) (hb : b ∉ U) :
    Xc hA U b (Function.update τ' b σ') (Function.update τ b σ) = Xc hA U b τ' τ := by
  unfold Xc
  rw [mix_right hb, Mr_upd, Mr_upd]

/-- **The fibre of the cell `b` in both tuples.** -/
theorem pair_fibre (hN : 3 ≤ N) (hA : A ∈ profiles N k) (hτ : τ ∈ Om (cellsH A)) (hτ' : τ' ∈ Om (cellsH A)) (hb : b ∉ U)
    (hne : (cellsH A b).Nonempty) :
    ((∀ σ ∈ mOn (cellsH A b), ∀ σ' ∈ mOn (cellsH A b), ¬ZU U (Function.update τ' b σ') (Function.update τ b σ)) ∧
        ∀ σ ∈ mOn (cellsH A b), ∀ σ' ∈ mOn (cellsH A b), ¬ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) ∨
      Mr A (rL b) b τ ∈ mOn (Bc A b) ∧ Mr A (cL b) b (mix U τ τ') ∈ mOn (Bc A b) ∧
        PM (VL (isLine_row hA (ofLex b).1)) (TL ((rL b).erase b) τ) (Bc A b) (Mr A (rL b) b τ) ∧
        PM (VL (isLine_col hA (ofLex b).2)) (TL ((cL b).erase b) (mix U τ τ')) (Bc A b) (Mr A (cL b) b (mix U τ τ')) ∧
        (∀ σ ∈ mOn (cellsH A b), ∀ σ' ∈ mOn (cellsH A b), (ZU U (Function.update τ' b σ') (Function.update τ b σ) ↔
          One (Bc A b) (Mr A (rL b) b τ) (lf b σ) ∧ One (Bc A b) (Mr A (cL b) b (mix U τ τ')) (lf b σ'))) ∧
        ∀ σ ∈ mOn (cellsH A b), ∀ σ' ∈ mOn (cellsH A b), (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ) ↔
          One (Bc A b) (Mr A (rL b) b τ) (lf b σ) ∧ One (Bc A b) (Mr A (cL b) b (mix U τ τ')) (lf b σ)) := by
  have hμ : mix U τ τ' ∈ Om (cellsH A) := mix_mem hτ hτ'
  have d1 : ∀ σ σ', ZU U (Function.update τ' b σ') (Function.update τ b σ) ↔
      (OffR b τ ∧ projG (rL b) (Function.update τ b σ) ∈ hams N) ∧
        OffC b (mix U τ τ') ∧ projG (cL b) (Function.update (mix U τ τ') b σ') ∈ hams N := by
    intro σ σ'; unfold ZU; rw [mix_right hb, erow_update, ecol_update]
  have d2 : ∀ σ σ', ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ) ↔
      (OffR b τ ∧ projG (rL b) (Function.update τ b σ) ∈ hams N) ∧
        OffC b (mix U τ τ') ∧ projG (cL b) (Function.update (mix U τ τ') b σ) ∈ hams N := by
    intro σ σ'; unfold ZU; rw [mix_insert hb, erow_update, ecol_update]
  by_cases h0 : OffR b τ ∧ OffC b (mix U τ τ')
  swap
  · exact Or.inl ⟨fun σ _ σ' _ h => h0 ⟨((d1 _ _).1 h).1.1, ((d1 _ _).1 h).2.1⟩,
      fun σ _ σ' _ h => h0 ⟨((d2 _ _).1 h).1.1, ((d2 _ _).1 h).2.1⟩⟩
  rcases rest_line hN (isLine_row hA _) (mem_rL.2 rfl : b ∈ rL b) hne hτ with h1 | ⟨m1, h1, p1⟩
  · exact Or.inl ⟨fun σ hσ σ' _ h => h1 σ hσ ((d1 _ _).1 h).1.2, fun σ hσ σ' _ h => h1 σ hσ ((d2 _ _).1 h).1.2⟩
  rcases rest_line hN (isLine_col hA _) (mem_cL.2 rfl : b ∈ cL b) hne hμ with h2 | ⟨m2, h2, p2⟩
  · exact Or.inl ⟨fun σ _ σ' hσ' h => h2 σ' hσ' ((d1 _ _).1 h).2.2, fun σ hσ σ' _ h => h2 σ hσ ((d2 _ _).1 h).2.2⟩
  refine Or.inr ⟨m1, m2, p1, p2, fun σ hσ σ' hσ' => ?_, fun σ hσ σ' _ => ?_⟩
  · rw [d1, h1 σ hσ, h2 σ' hσ']
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h0.1, h.1⟩, h0.2, h.2⟩⟩
  · rw [d2, h1 σ hσ, h2 σ hσ]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h0.1, h.1⟩, h0.2, h.2⟩⟩

/-- The indicator. -/
def ch (P : Prop) : ℝ := if P then 1 else 0

theorem ch_nonneg (P : Prop) : 0 ≤ ch P := by unfold ch; split_ifs <;> norm_num

theorem ch_congr {P Q : Prop} (h : P ↔ Q) : ch P = ch Q := by rw [propext h]

theorem sum_ch {β : Type*} (s : Finset β) (P : β → Prop) : ∑ x ∈ s, ch (P x) = ((Fl s P).card : ℝ) := by
  unfold ch TwoFactorizations.Cell.Fl
  rw [card_filter]; push_cast; rfl

/-- The error of the fibre. -/
def wt (C : ℝ) (h X : ℕ) : ℝ := C * (1 + X) / h + if h < X then C * √h else 0

/-- **The comparison in a fibre.** -/
theorem fibre_close : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {U : Finset (Ce k)}
    {τ τ' : Ce k → Perm (Fin N × Fin 2)} {b : Ce k} {h : ℕ} (hA : A ∈ profiles N k), 3 ≤ N → τ ∈ Om (cellsH A) →
      τ' ∈ Om (cellsH A) → b ∉ U → 1 ≤ h → (cellsH A b).card = 2 * (h + n2 A b) →
      |pH (h + n2 A b) / pH h * ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
            ch (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) -
          ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b), ch (ZU U (Function.update τ' b σ') (Function.update τ b σ))| ≤
        wt C h (Xc hA U b τ' τ) *
          ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b), ch (ZU U (Function.update τ' b σ') (Function.update τ b σ)) := by
  obtain ⟨C, hC, hpsi⟩ := psi_extra
  refine ⟨C, hC, ?_⟩
  intro N k A U τ τ' b h hA hN hτ hτ' hb hh hK
  have hne : (cellsH A b).Nonempty := card_pos.1 (by omega)
  rcases pair_fibre hN hA hτ hτ' hb hne with ⟨h1, h2⟩ | ⟨m1, m2, p1, p2, h1, h2⟩
  · have e1 : ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        ch (ZU U (Function.update τ' b σ') (Function.update τ b σ)) = 0 :=
      sum_eq_zero fun σ hσ => sum_eq_zero fun σ' hσ' => if_neg (h1 σ hσ σ' hσ')
    have e2 : ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        ch (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) = 0 :=
      sum_eq_zero fun σ hσ => sum_eq_zero fun σ' hσ' => if_neg (h2 σ hσ σ' hσ')
    rw [e1, e2]; simp
  set M₁ := Mr A (rL b) b τ with hM₁
  set M₂ := Mr A (cL b) b (mix U τ τ') with hM₂
  obtain ⟨j, hj⟩ : ∃ j, h + n2 A b = j + 1 := ⟨h + n2 A b - 1, by omega⟩
  have hBc : (Bc A b).card = 2 * (j + 1) := by rw [card_Bc, hK, hj]
  set m : ℝ := ((mOn (cellsH A b)).card : ℝ) with hm
  have hmB : ((mOn (Bc A b)).card : ℝ) = m := by
    rw [hm]
    refine congrArg _ (Eq.symm (card_bij (fun σ _ => lf b σ) (fun σ hσ => lf_mem hσ) (fun σ _ σ' _ h => lf_inj h) fun G hG => ?_))
    obtain ⟨σ, hσ, h⟩ := lf_surj hG
    exact ⟨σ, hσ, h⟩
  -- one line
  have hline : ∀ M ∈ mOn (Bc A b), ∑ σ ∈ mOn (cellsH A b), ch (One (Bc A b) M (lf b σ)) = pH (j + 1) * m := by
    intro M hM
    rw [sum_ch, ← hmB, ← card_one j hM hBc]
    have := card_lift (A := A) (b := b) fun G => One (Bc A b) M G
    unfold TwoFactorizations.Cell.Fl
    refine congrArg _ (Eq.trans (card_filter_iff fun _ _ => Iff.rfl) (this.trans (card_filter_iff fun _ _ => Iff.rfl)))
  have c1 : ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b), ch (ZU U (Function.update τ' b σ') (Function.update τ b σ)) =
      (pH (j + 1) * m) * (pH (j + 1) * m) := by
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hline M₁ m1) (hline M₂ m2))
    rw [sum_mul_sum]
    refine sum_congr rfl fun σ hσ => sum_congr rfl fun σ' hσ' => ?_
    rw [ch_congr (h1 σ hσ σ' hσ')]
    unfold ch
    by_cases a1 : One (Bc A b) M₁ (lf b σ) <;> by_cases a2 : One (Bc A b) M₂ (lf b σ') <;> simp [a1, a2]
  have c2 : ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
      ch (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) = m * (m * pH (j + 1) * psiT (typ (Bc A b) M₁ M₂)) := by
    have g1 : ∀ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        ch (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) =
        m * ch (One (Bc A b) M₁ (lf b σ) ∧ One (Bc A b) M₂ (lf b σ)) := by
      intro σ hσ
      rw [hm, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun σ' hσ' => ch_congr (h2 σ hσ σ' hσ')
    rw [sum_congr rfl g1, ← mul_sum, sum_ch, ← hmB, ← Q_psi m1 m2 hBc]
    congr 1
    have := card_lift (A := A) (b := b) fun G => One (Bc A b) M₁ G ∧ One (Bc A b) M₂ G
    unfold TwoFactorizations.Cell.Fl Q
    refine congrArg _ (Eq.trans (card_filter_iff fun _ _ => Iff.rfl) (this.trans (card_filter_iff fun _ _ => Iff.rfl)))
  have hcom := common_eq (U := U) (τ := τ) (τ' := τ') hA p1 p2
  have hψ := hpsi m1 m2 (by rw [hBc, hj]) hh ((card_filter_iff fun _ _ => Iff.rfl).trans hcom)
  rw [c1, c2, hj]
  set ψ := psiT (typ (Bc A b) M₁ M₂) with hψd
  have hph := pH_pos h
  have hpj := pH_pos (j + 1)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have e : pH (j + 1) / pH h * (m * (m * pH (j + 1) * ψ)) - pH (j + 1) * m * (pH (j + 1) * m) =
      (pH (j + 1) * m * (pH (j + 1) * m)) / pH h * (ψ - pH h) := by field_simp
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ (pH (j + 1) * m * (pH (j + 1) * m)) / pH h)
  refine h3.trans (le_of_eq ?_)
  unfold wt
  field_simp

end

end HamiltonDecompositions.Crs
