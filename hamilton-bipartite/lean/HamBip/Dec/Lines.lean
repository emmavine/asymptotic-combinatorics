module

public import HamBip.Dec.Fibre

/-!
# The pairs of rows and the pairs of columns; rows of one family, columns of a mixture

`ZU U τ τ'`: the pairs of rows of `τ` and the pairs of columns of `mix U τ τ'` (the cells of `U` from `τ`, the others from `τ'`) are
Hamiltonian. `zu_fibre`: the dependence on one cell of `τ`; `pair_fibre`: the dependence on the cell `β ∉ U` of `τ` and of `τ'`,
for `U` and for `U ∪ {β}`.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open LatinSeq.SmallBlock (cells Tup mem_cells)
open HamiltonDecompositions.Crs (PM)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

theorem ix_ne (a : Fin m) : ix a 0 ≠ ix a 1 := fun h => by
  have : 2 * a.val + 0 = 2 * a.val + 1 := congrArg Fin.val h
  omega

/-- The pair `a` of rows. -/
def RL (a : Fin m) : Line π ψ where
  D ε := univ.filter fun c => (ofLex c).1 = ix a ε
  ln ε x := toLex (ix a ε, ph π ψ x (ix a ε))
  ln_mem ε x := mem_filter.2 ⟨mem_univ _, rfl⟩
  ln_in ε x := rfl
  ln_uniq ε x c hc h := by
    have e : (ofLex c).1 = ix a ε := (mem_filter.1 hc).2
    refine ofLex.injective (Prod.ext e ?_)
    change (ofLex c).2 = ph π ψ x (ix a ε)
    rw [← e]; exact h.symm
  disj := by
    rw [Finset.disjoint_left]
    intro c h0 h1
    exact ix_ne a ((mem_filter.1 h0).2.symm.trans (mem_filter.1 h1).2)

/-- The pair `d` of columns. -/
def CL (d : Fin m) : Line π ψ where
  D ε := univ.filter fun c => (ofLex c).2 = ix d ε
  ln ε x := toLex ((ph π ψ x).symm (ix d ε), ix d ε)
  ln_mem ε x := mem_filter.2 ⟨mem_univ _, rfl⟩
  ln_in ε x := (ph π ψ x).apply_symm_apply _
  ln_uniq ε x c hc h := by
    have e : (ofLex c).2 = ix d ε := (mem_filter.1 hc).2
    refine ofLex.injective (Prod.ext ?_ e)
    change (ofLex c).1 = (ph π ψ x).symm (ix d ε)
    rw [← e, ← h, Equiv.symm_apply_apply]
  disj := by
    rw [Finset.disjoint_left]
    intro c h0 h1
    exact ix_ne d ((mem_filter.1 h0).2.symm.trans (mem_filter.1 h1).2)

theorem mem_RL {a : Fin m} {c : Ce (2 * m)} : c ∈ (RL (π := π) (ψ := ψ) a).all ↔ (ofLex c).1 = ix a 0 ∨ (ofLex c).1 = ix a 1 := by
  rw [Line.mem_all]; simp [RL]

theorem mem_CL {d : Fin m} {c : Ce (2 * m)} : c ∈ (CL (π := π) (ψ := ψ) d).all ↔ (ofLex c).2 = ix d 0 ∨ (ofLex c).2 = ix d 1 := by
  rw [Line.mem_all]; simp [CL]

/-- The pair of an index. -/
def pr (i : Fin (2 * m)) : Fin m := ⟨i / 2, by have := i.isLt; omega⟩

theorem eq_ix {i : Fin (2 * m)} {a : Fin m} : (i = ix a 0 ∨ i = ix a 1) ↔ pr i = a := by
  have h0 : (ix a 0).val = 2 * a := rfl
  have h1 : (ix a 1).val = 2 * a + 1 := rfl
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, h0, h1]
  change _ ↔ i.val / 2 = a.val
  omega

theorem mem_RL' {a : Fin m} {c : Ce (2 * m)} : c ∈ (RL (π := π) (ψ := ψ) a).all ↔ pr (ofLex c).1 = a := mem_RL.trans eq_ix
theorem mem_CL' {d : Fin m} {c : Ce (2 * m)} : c ∈ (CL (π := π) (ψ := ψ) d).all ↔ pr (ofLex c).2 = d := mem_CL.trans eq_ix

theorem ham_congr {k : ℕ} {π ψ : Fin n → Perm (Fin k)} (L : Line π ψ) {g g' : Tup (cells π) (cells ψ)} (h : ∀ c ∈ L.all, g c = g' c) :
    L.Ham g ↔ L.Ham g' := by unfold Line.Ham; rw [TD_congr g h]

variable (g : Tup (cells π) (cells ψ))

theorem row_mat (a : Fin m) (ε : Fin 2) : (RL a).IsMat g ε (rowM g (ix a ε)) := by
  intro u
  have h : (RL (π := π) (ψ := ψ) a).he ε (.inl u) = (((toLex (ix a ε, π u (ix a ε)) : Ce (2 * m)), .inl u) : HE (2 * m) n) := rfl
  have hu : u ∈ cells π (toLex (ix a ε, π u (ix a ε))) := mem_cells.2 rfl
  have hm : (((toLex (ix a ε, π u (ix a ε)) : Ce (2 * m)), .inl u) : HE (2 * m) n).1 ∈ (RL (π := π) (ψ := ψ) a).all :=
    (RL (π := π) (ψ := ψ) a).ln_all ε (.inl u)
  rw [h, TD_apply, if_pos hm, edge_l g hu]
  refine Prod.ext ?_ rfl
  exact (RL (π := π) (ψ := ψ) a).ln_uniq ε _ _ ((RL (π := π) (ψ := ψ) a).ln_mem ε (.inl u)) (in_inr.2 (g _ ⟨u, hu⟩).2)

theorem col_mat (d : Fin m) (ε : Fin 2) : (CL d).IsMat g ε (colM g (ix d ε)) := by
  intro u
  have h : (CL (π := π) (ψ := ψ) d).he ε (.inl u) = (((toLex ((π u).symm (ix d ε), ix d ε) : Ce (2 * m)), .inl u) : HE (2 * m) n) := rfl
  have hu : u ∈ cells π (toLex ((π u).symm (ix d ε), ix d ε)) := mem_cells.2 ((π u).apply_symm_apply _)
  have hm : (((toLex ((π u).symm (ix d ε), ix d ε) : Ce (2 * m)), .inl u) : HE (2 * m) n).1 ∈ (CL (π := π) (ψ := ψ) d).all :=
    (CL (π := π) (ψ := ψ) d).ln_all ε (.inl u)
  rw [h, TD_apply, if_pos hm, edge_l g hu]
  refine Prod.ext ?_ rfl
  exact (CL (π := π) (ψ := ψ) d).ln_uniq ε _ _ ((CL (π := π) (ψ := ψ) d).ln_mem ε (.inl u)) (in_inr.2 (g _ ⟨u, hu⟩).2)

theorem rowH_iff (a : Fin m) : RowH a g ↔ (RL a).Ham g := (RL a).ham_iff g (row_mat g a 0) (row_mat g a 1)
theorem colH_iff (d : Fin m) : ColH d g ↔ (CL d).Ham g := (CL d).ham_iff g (col_mat g d 0) (col_mat g d 1)

/-! ## The mixture -/

variable {g} {U : Finset (Ce (2 * m))} {τ τ' : Tup (cells π) (cells ψ)} {β c : Ce (2 * m)}

/-- The cells of `U` from `τ`, the others from `τ'`. -/
def mix (U : Finset (Ce (2 * m))) (τ τ' : Tup (cells π) (cells ψ)) : Tup (cells π) (cells ψ) := fun c => if c ∈ U then τ c else τ' c

/-- The pairs of rows of `τ`, the pairs of columns of the mixture. -/
def ZU (U : Finset (Ce (2 * m))) (τ τ' : Tup (cells π) (cells ψ)) : Prop := (∀ a, (RL a).Ham τ) ∧ ∀ d, (CL d).Ham (mix U τ τ')

theorem mix_in (hc : c ∈ U) (σ : Forth π ψ c) : mix U (Function.update τ c σ) τ' = Function.update (mix U τ τ') c σ := by
  funext d; unfold mix
  by_cases hd : d = c
  · subst hd; rw [if_pos hc, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd]

theorem mix_out (hc : c ∉ U) (σ : Forth π ψ c) : mix U (Function.update τ c σ) τ' = mix U τ τ' := by
  funext d; unfold mix
  split_ifs with h
  · exact Function.update_of_ne (fun e => hc (by rw [← e]; exact h)) _ _
  · rfl

theorem mix_right (hb : β ∉ U) (σ σ' : Forth π ψ β) :
    mix U (Function.update τ β σ) (Function.update τ' β σ') = Function.update (mix U τ τ') β σ' := by
  rw [mix_out hb]
  funext d; unfold mix
  by_cases hd : d = β
  · subst hd; rw [if_neg hb, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd]

theorem mix_insert (σ σ' : Forth π ψ β) :
    mix (insert β U) (Function.update τ β σ) (Function.update τ' β σ') = Function.update (mix U τ τ') β σ := by
  funext d; unfold mix
  by_cases hd : d = β
  · subst hd; rw [if_pos (mem_insert_self _ _), Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hd, Function.update_of_ne hd, Function.update_of_ne hd]
    simp only [mem_insert, hd, false_or]

/-- The other pairs of rows, of columns. -/
def OffR (c : Ce (2 * m)) (τ : Tup (cells π) (cells ψ)) : Prop := ∀ a, a ≠ pr (ofLex c).1 → (RL a).Ham τ
def OffC (c : Ce (2 * m)) (τ : Tup (cells π) (cells ψ)) : Prop := ∀ d, d ≠ pr (ofLex c).2 → (CL d).Ham τ

theorem rows_upd (c : Ce (2 * m)) (σ : Forth π ψ c) : (∀ a, (RL a).Ham (Function.update τ c σ)) ↔
    OffR c τ ∧ (RL (pr (ofLex c).1)).Ham (Function.update τ c σ) := by
  have hr : ∀ a, a ≠ pr (ofLex c).1 → ((RL a).Ham (Function.update τ c σ) ↔ (RL a).Ham τ) := fun a ha =>
    ham_congr _ fun d hd => Function.update_of_ne (fun e => ha (by rw [← mem_RL'.1 hd, e])) _ _
  constructor
  · exact fun h => ⟨fun a ha => (hr a ha).1 (h a), h _⟩
  · rintro ⟨h1, h2⟩ a
    by_cases ha : a = pr (ofLex c).1
    · subst ha; exact h2
    · exact (hr a ha).2 (h1 a ha)

theorem cols_upd (c : Ce (2 * m)) (σ : Forth π ψ c) : (∀ a, (CL a).Ham (Function.update τ c σ)) ↔
    OffC c τ ∧ (CL (pr (ofLex c).2)).Ham (Function.update τ c σ) := by
  have hr : ∀ a, a ≠ pr (ofLex c).2 → ((CL a).Ham (Function.update τ c σ) ↔ (CL a).Ham τ) := fun a ha =>
    ham_congr _ fun d hd => Function.update_of_ne (fun e => ha (by rw [← mem_CL'.1 hd, e])) _ _
  constructor
  · exact fun h => ⟨fun a ha => (hr a ha).1 (h a), h _⟩
  · rintro ⟨h1, h2⟩ a
    by_cases ha : a = pr (ofLex c).2
    · subst ha; exact h2
    · exact (hr a ha).2 (h1 a ha)

/-- **The fibre of one cell of `τ`.** -/
theorem zu_fibre (hne : (cells π c).Nonempty) (U : Finset (Ce (2 * m))) (τ τ' : Tup (cells π) (cells ψ)) :
    (∀ σ : Forth π ψ c, ¬ZU U (Function.update τ c σ) τ') ∨
      ∃ r₁ r₂ : Back π ψ c, ∀ σ : Forth π ψ c, ZU U (Function.update τ c σ) τ' ↔ Long (σ.trans r₁) ∧ Long (σ.trans r₂) := by
  by_cases h0 : OffR c τ
  swap
  · exact .inl fun σ h => h0 ((rows_upd c σ).1 h.1).1
  rcases (RL (pr (ofLex c).1)).fibre τ (mem_RL'.2 rfl) hne with h1 | ⟨r₁, h1, _⟩
  · exact .inl fun σ h => h1 σ ((rows_upd c σ).1 h.1).2
  by_cases hcU : c ∈ U
  · by_cases h0' : OffC c (mix U τ τ')
    swap
    · refine .inl fun σ h => h0' ?_
      have := h.2; rw [mix_in hcU] at this; exact ((cols_upd c σ).1 this).1
    rcases (CL (pr (ofLex c).2)).fibre (mix U τ τ') (mem_CL'.2 rfl) hne with h2 | ⟨r₂, h2, _⟩
    · refine .inl fun σ h => h2 σ ?_
      have := h.2; rw [mix_in hcU] at this; exact ((cols_upd c σ).1 this).2
    · refine .inr ⟨r₁, r₂, fun σ => ?_⟩
      unfold ZU
      rw [mix_in hcU, rows_upd, cols_upd, h1, h2]
      exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h0, h.1⟩, h0', h.2⟩⟩
  · by_cases h0' : ∀ d, (CL d).Ham (mix U τ τ')
    swap
    · refine .inl fun σ h => h0' ?_
      have := h.2; rwa [mix_out hcU] at this
    · refine .inr ⟨r₁, r₁, fun σ => ?_⟩
      unfold ZU
      rw [mix_out hcU, rows_upd, h1]
      exact ⟨fun h => ⟨h.1.2, h.1.2⟩, fun h => ⟨⟨h0, h.1⟩, h0'⟩⟩

/-- **The fibre of the cell `β` in both families.** -/
theorem pair_fibre (hb : β ∉ U) (hne : (cells π β).Nonempty) (τ τ' : Tup (cells π) (cells ψ)) :
    (∀ σ σ' : Forth π ψ β, ¬ZU U (Function.update τ β σ) (Function.update τ' β σ') ∧
        ¬ZU (insert β U) (Function.update τ β σ) (Function.update τ' β σ')) ∨
      ∃ r₁ r₂ : Back π ψ β,
        PM (RL (π := π) (ψ := ψ) (pr (ofLex β).1)).V ((RL (pr (ofLex β).1)).G τ β) (HD π ψ {β}) (hat r₁) ∧
        PM (CL (π := π) (ψ := ψ) (pr (ofLex β).2)).V ((CL (pr (ofLex β).2)).G (mix U τ τ') β) (HD π ψ {β}) (hat r₂) ∧
        ∀ σ σ' : Forth π ψ β, (ZU U (Function.update τ β σ) (Function.update τ' β σ') ↔ Long (σ.trans r₁) ∧ Long (σ'.trans r₂)) ∧
          (ZU (insert β U) (Function.update τ β σ) (Function.update τ' β σ') ↔ Long (σ.trans r₁) ∧ Long (σ.trans r₂)) := by
  have d1 : ∀ σ σ' : Forth π ψ β, ZU U (Function.update τ β σ) (Function.update τ' β σ') ↔
      (OffR β τ ∧ (RL (pr (ofLex β).1)).Ham (Function.update τ β σ)) ∧
        OffC β (mix U τ τ') ∧ (CL (pr (ofLex β).2)).Ham (Function.update (mix U τ τ') β σ') := by
    intro σ σ'; unfold ZU; rw [mix_right hb, rows_upd, cols_upd]
  have d2 : ∀ σ σ' : Forth π ψ β, ZU (insert β U) (Function.update τ β σ) (Function.update τ' β σ') ↔
      (OffR β τ ∧ (RL (pr (ofLex β).1)).Ham (Function.update τ β σ)) ∧
        OffC β (mix U τ τ') ∧ (CL (pr (ofLex β).2)).Ham (Function.update (mix U τ τ') β σ) := by
    intro σ σ'; unfold ZU; rw [mix_insert, rows_upd, cols_upd]
  by_cases h0 : OffR β τ ∧ OffC β (mix U τ τ')
  swap
  · exact .inl fun σ σ' => ⟨fun h => h0 ⟨((d1 _ _).1 h).1.1, ((d1 _ _).1 h).2.1⟩, fun h => h0 ⟨((d2 _ _).1 h).1.1, ((d2 _ _).1 h).2.1⟩⟩
  rcases (RL (pr (ofLex β).1)).fibre τ (mem_RL'.2 rfl) hne with h1 | ⟨r₁, h1, p1⟩
  · exact .inl fun σ σ' => ⟨fun h => h1 σ ((d1 _ _).1 h).1.2, fun h => h1 σ ((d2 _ _).1 h).1.2⟩
  rcases (CL (pr (ofLex β).2)).fibre (mix U τ τ') (mem_CL'.2 rfl) hne with h2 | ⟨r₂, h2, p2⟩
  · exact .inl fun σ σ' => ⟨fun h => h2 σ' ((d1 _ _).1 h).2.2, fun h => h2 σ ((d2 _ _).1 h).2.2⟩
  refine .inr ⟨r₁, r₂, p1, p2, fun σ σ' => ⟨?_, ?_⟩⟩
  · rw [d1, h1, h2]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h0.1, h.1⟩, h0.2, h.2⟩⟩
  · rw [d2, h1, h2]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h0.1, h.1⟩, h0.2, h.2⟩⟩

end

end HamBip.Dec
