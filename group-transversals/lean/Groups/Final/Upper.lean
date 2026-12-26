module

public import Groups.Upper.Main
public import Groups.Final.Main

/-!
# The upper bound for every Latin square of positive order (`TheoremUpper`)

The empty table is excluded: it has two "decompositions" (`∅` and `{∅}`), see `empty_counterexample`.
-/

@[expose] public section

namespace Groups.UpperCor

open Finset
open scoped Classical

variable {α : Type} [Fintype α] [Nonempty α]

theorem card_decomp (L : α → α → α) (P : Set (Set (α × α))) [Fintype P] (hP : IsDecomposition L P) :
    Fintype.card P = Fintype.card α := by
  obtain ⟨o⟩ := (inferInstance : Nonempty α)
  have row : ∀ T : P, ∃! c, c ∈ T.1 ∧ c.1 = o := fun T => (hP.1 T.1 T.2).1 o
  choose col hc uniq using fun T : P => (row T).exists.imp fun c hc => (⟨hc, fun c' h => (row T).unique h hc⟩ :
    (c ∈ T.1 ∧ c.1 = o) ∧ ∀ c', c' ∈ T.1 ∧ c'.1 = o → c' = c)
  refine Fintype.card_of_bijective (f := fun T : P => (col T).2) ⟨fun a b h => ?_, fun y => ?_⟩
  · have e : col a = col b := Prod.ext (by rw [(hc a).2, (hc b).2]) h
    have u := (hP.2 (col a)).unique (y₁ := a.1) (y₂ := b.1) ⟨a.2, (hc a).1⟩ ⟨b.2, e ▸ (hc b).1⟩
    exact Subtype.ext u
  · obtain ⟨T, ⟨TP, mem⟩, -⟩ := hP.2 (o, y)
    refine ⟨⟨T, TP⟩, ?_⟩
    have := uniq ⟨T, TP⟩ (o, y) ⟨mem, rfl⟩
    exact (congrArg Prod.snd this).symm

theorem count (L : α → α → α) :
    numCompletions L (univ : Finset (α × α)) (fun _ : Fin (Fintype.card α) => ∅) =
      numDecomp L * (Fintype.card α).factorial := by
  set n := Fintype.card α with hn
  set E := (univ : Finset (α × α)) with hE
  set U : Fin n → Finset (Name α) := fun _ => ∅ with hU
  have n0 : 0 < n := Fintype.card_pos
  set cls : (E → Fin n) → Fin n → Set (α × α) := fun f i => {c | f ⟨c, mem_univ _⟩ = i} with hcls
  have trans : ∀ f : E → Fin n, IsCompletion L E U f → ∀ i, IsTransversal L (cls f i) := by
    intro f hf i
    have key : ∀ (k : Fin 3) (x : α), ∃! c, c ∈ cls f i ∧ nm L c k = x := by
      intro k x
      obtain ⟨c, ⟨a, b⟩, u⟩ := (hf i (k, x)).1 (notMem_empty _)
      refine ⟨c.1, ⟨a, b⟩, fun c' h => ?_⟩
      exact congrArg Subtype.val (u ⟨c', mem_univ _⟩ h)
    exact ⟨fun x => key 0 x, fun y => key 1 y, fun s => key 2 s⟩
  have decomp : ∀ f : E → Fin n, IsCompletion L E U f → IsDecomposition L (Set.range (cls f)) := by
    intro f hf
    refine ⟨?_, fun c => ⟨cls f (f ⟨c, mem_univ _⟩), ⟨⟨_, rfl⟩, rfl⟩, ?_⟩⟩
    · rintro T ⟨i, rfl⟩
      exact trans f hf i
    · rintro T ⟨⟨i, rfl⟩, h⟩
      have h : f ⟨c, mem_univ _⟩ = i := h
      rw [h]
  -- the class of a cell in a decomposition
  have which : ∀ P : {P // IsDecomposition L P}, ∀ c : α × α, ∃ T : P.1, c ∈ T.1 ∧ ∀ T' : P.1, c ∈ T'.1 → T' = T := by
    intro P c
    obtain ⟨T, ⟨TP, mem⟩, u⟩ := P.2.2 c
    exact ⟨⟨T, TP⟩, mem, fun T' h => Subtype.ext (u T'.1 ⟨T'.2, h⟩)⟩
  choose wh whm whu using which
  set back : (Σ P : {P // IsDecomposition L P}, (Fin n ≃ P.1)) → (E → Fin n) :=
    fun s c => s.2.symm (wh s.1 c.1) with hback
  have cls_back : ∀ s i, cls (back s) i = (s.2 i).1 := by
    intro s i
    ext c
    show s.2.symm (wh s.1 c) = i ↔ c ∈ (s.2 i).1
    rw [Equiv.symm_apply_eq]
    exact ⟨fun h => h ▸ whm s.1 c, fun h => (whu s.1 c (s.2 i) h).symm⟩
  have comp : ∀ s, IsCompletion L E U (back s) := by
    intro s i v
    refine ⟨fun _ => ?_, fun h => absurd h (notMem_empty _)⟩
    have T : IsTransversal L (s.2 i).1 := s.1.2.1 _ (s.2 i).2
    have key : ∃! c, c ∈ (s.2 i).1 ∧ nm L c v.1 = v.2 := by
      obtain ⟨k, x⟩ := v
      fin_cases k
      · exact T.1 x
      · exact T.2.1 x
      · exact T.2.2 x
    obtain ⟨c, ⟨a, b⟩, u⟩ := key
    have mem : ∀ c : α × α, back s ⟨c, mem_univ _⟩ = i ↔ c ∈ (s.2 i).1 := fun c => by
      have := Set.ext_iff.1 (cls_back s i) c
      exact this
    refine ⟨⟨c, mem_univ _⟩, ⟨(mem c).2 a, b⟩, fun c' h => Subtype.ext (u c'.1 ⟨(mem c'.1).1 h.1, h.2⟩)⟩
  have range_back : ∀ s, Set.range (cls (back s)) = s.1.1 := by
    intro s
    ext T
    constructor
    · rintro ⟨i, rfl⟩
      rw [cls_back]; exact (s.2 i).2
    · intro h
      exact ⟨s.2.symm ⟨T, h⟩, by rw [cls_back, Equiv.apply_symm_apply]⟩
  set g : (Σ P : {P // IsDecomposition L P}, (Fin n ≃ P.1)) → {f : E → Fin n // IsCompletion L E U f} :=
    fun s => ⟨back s, comp s⟩ with hg
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨P, e⟩ ⟨P', e'⟩ h
      have h : back ⟨P, e⟩ = back ⟨P', e'⟩ := congrArg Subtype.val h
      have PP : P = P' := by
        apply Subtype.ext
        rw [← range_back ⟨P, e⟩, ← range_back ⟨P', e'⟩, h]
      subst PP
      have ee : e = e' := by
        refine Equiv.ext fun i => Subtype.ext ?_
        have a := cls_back ⟨P, e⟩ i
        have b := cls_back ⟨P, e'⟩ i
        rw [h] at a
        exact a.symm.trans b
      rw [ee]
    · rintro ⟨f, hf⟩
      set P : {P // IsDecomposition L P} := ⟨Set.range (cls f), decomp f hf⟩ with hP
      have card : Fintype.card P.1 = n := card_decomp L P.1 P.2
      set q : Fin n → P.1 := fun i => ⟨cls f i, i, rfl⟩ with hq
      have surj : Function.Surjective q := by
        rintro ⟨T, i, rfl⟩
        exact ⟨i, rfl⟩
      have qb : Function.Bijective q :=
        (Fintype.bijective_iff_surjective_and_card q).2 ⟨surj, by rw [Fintype.card_fin, card]⟩
      set e := Equiv.ofBijective q qb with he
      refine ⟨⟨P, e⟩, Subtype.ext (funext fun c => ?_)⟩
      show e.symm (wh P c.1) = f c
      rw [Equiv.symm_apply_eq]
      exact (whu P c.1 (e (f c)) (show f ⟨c.1, mem_univ _⟩ = f c from rfl)).symm
  unfold numCompletions numDecomp
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Nat.card_eq_fintype_card]
  have each : ∀ P : {P // IsDecomposition L P}, Fintype.card (Fin n ≃ P.1) = n.factorial := by
    intro P
    have card : Fintype.card P.1 = n := card_decomp L P.1 P.2
    have e : Fin n ≃ P.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [sum_congr rfl fun P _ => each P, sum_const, card_univ, smul_eq_mul]

/-- The upper bound with the exponent `c = 1 / 4`. -/
theorem upper_nonempty : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (α : Type) [Fintype α] [Nonempty α] (L : α → α → α),
    (∀ x, Function.Bijective (L x)) → (∀ y, Function.Bijective fun x => L x y) → 0 < numDecomp L →
      Real.log (numDecomp L) ≤
        (Fintype.card α : ℝ) ^ 2 * (Real.log (Fintype.card α) - 3) + C * (Fintype.card α : ℝ) ^ (2 - c) := by
  obtain ⟨C, h⟩ := UpperProof.upperCompletion 0
  refine ⟨1 / 4, by norm_num, C, fun α _ _ L row col pos => ?_⟩
  set n := Fintype.card α with hn
  let M : Model :=
    { α := α, H := PUnit, L := L, π := fun _ => 0, row := row, col := col, hom := fun _ _ => (add_zero _).symm,
      fib := fun _ => by simp }
  have S : Setting M 0 (univ : Finset (α × α)) (fun _ : Fin n => ∅) := by
    refine ⟨by rw [Fintype.card_fin], fun v => ?_, fun v => ?_, fun i k => by simp, fun i => by simp⟩
    · have z : (univ : Finset M.Cell)ᶜ = ∅ := compl_univ
      have e : M.deg (univ : Finset (α × α))ᶜ v = 0 := by
        unfold Model.deg
        rw [show ((univ : Finset (α × α))ᶜ : Finset M.Cell) = ∅ from z, filter_empty, card_empty]
      rw [e]
      symm
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun _ _ => notMem_empty _
    · have z : (univ : Finset M.Cell)ᶜ = ∅ := compl_univ
      have e : M.deg (univ : Finset (α × α))ᶜ v = 0 := by
        unfold Model.deg
        rw [show ((univ : Finset (α × α))ᶜ : Finset M.Cell) = ∅ from z, filter_empty, card_empty]
      exact e.le
  have e := count L
  rw [← hn] at e
  have num : 0 < numCompletions L (univ : Finset (α × α)) (fun _ : Fin n => ∅) := by
    rw [e]; exact Nat.mul_pos pos (Nat.factorial_pos _)
  have u := h M (Fin n) (univ : Finset (α × α)) (fun _ => ∅) S num
  have u' : Real.log (numCompletions L (univ : Finset (α × α)) (fun _ : Fin n => ∅)) ≤
      (n : ℝ) ^ 2 * (Real.log n - 3) + C * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := u
  refine le_trans (Real.log_le_log (by exact_mod_cast pos) ?_) u'
  exact_mod_cast (show numDecomp L ≤ numCompletions L (univ : Finset (α × α)) (fun _ : Fin n => ∅) by
    rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem theoremUpper : TheoremUpper := upper_nonempty

/-- The empty table has two decompositions, so the inequality fails for it unless `c = 2`. -/
theorem empty_counterexample : numDecomp (fun x _ : Fin 0 => x) = 2 := by
  have all : ∀ P : Set (Set (Fin 0 × Fin 0)), IsDecomposition (fun x _ : Fin 0 => x) P := fun P =>
    ⟨fun T _ => ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩, fun c => c.1.elim0⟩
  unfold numDecomp
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv all), Nat.card_eq_fintype_card]
  simp

end Groups.UpperCor
